// Independent Dual-Engine Exact Verifier (C++20 -O3, Zero Floats) for upgraded
// n = 12 (212,500) and n = 13 (615,017) witnesses.
// Engine A: Multithreaded exhaustive scan of ALL (5^n - 3^n)/2 geometric lines + saturation + NC.
// Engine B: Completely independent parity-bucketed exhaustive pairwise midpoint + strict-submask
//           extension scan + dual NC (midpoint & endpoint) + exact reconciliation with Engine A.

#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

static int64_t ipow(int64_t b, int e) {
    int64_t r = 1;
    for (int i = 0; i < e; ++i) r *= b;
    return r;
}

template <int N>
static std::vector<int> load_strict(const std::string& path, size_t expected_size) {
    const size_t total = static_cast<size_t>(ipow(3, N));
    std::ifstream in(path);
    if (!in) throw std::runtime_error("Cannot open " + path);
    std::vector<uint8_t> seen(total, 0);
    std::vector<int> vals;
    vals.reserve(expected_size);
    std::string line;
    size_t lineno = 0;
    while (std::getline(in, line)) {
        ++lineno;
        if (line.empty() || line.back() == '\r') throw std::runtime_error("Invalid line at " + std::to_string(lineno));
        for (char ch : line) if (ch < '0' || ch > '9') throw std::runtime_error("Non-digit at " + std::to_string(lineno));
        int64_t v = std::stoll(line);
        if (v < 0 || static_cast<size_t>(v) >= total) throw std::runtime_error("Out of range");
        if (seen[static_cast<size_t>(v)]) throw std::runtime_error("Duplicate");
        seen[static_cast<size_t>(v)] = 1;
        vals.push_back(static_cast<int>(v));
    }
    if (vals.size() != expected_size) throw std::runtime_error("Size mismatch: " + std::to_string(vals.size()));
    return vals;
}

struct LineRes {
    uint64_t total_lines = 0;
    uint64_t hist[4] = {0, 0, 0, 0};
    int viol_x = -1, viol_y = -1, viol_z = -1;
    int s2_x = -1, s2_y = -1, s2_z = -1;
    size_t addable = 0;
};

template <int N>
static LineRes engine_a_all_lines(const std::vector<uint8_t>& present, bool check_sat) {
    const size_t total = static_cast<size_t>(ipow(3, N));
    std::array<int, N> pow3{};
    pow3[0] = 1;
    for (int k = 1; k < N; ++k) pow3[k] = pow3[k - 1] * 3;

    struct Task { int pos, x, y, z; bool active; };
    std::vector<Task> tasks;
    auto gen = [&](auto& self, int pos, int x, int y, int z, bool active) -> void {
        if (pos == N - 4) { tasks.push_back({pos, x, y, z, active}); return; }
        int p = pow3[pos];
        self(self, pos - 1, x, y, z, active);
        self(self, pos - 1, x + p, y + p, z + p, active);
        self(self, pos - 1, x + 2 * p, y + 2 * p, z + 2 * p, active);
        self(self, pos - 1, x, y + p, z + 2 * p, true);
        if (active) self(self, pos - 1, x + 2 * p, y + p, z, true);
    };
    gen(gen, N - 1, 0, 0, 0, false);

    unsigned nt = std::min(8u, std::max(1u, std::thread::hardware_concurrency()));
    std::vector<LineRes> locals(nt);
    std::vector<uint8_t> blocked(check_sat ? total : 0, 0);
    std::atomic<size_t> next_t{0};

    auto worker = [&](unsigned tid) {
        auto& loc = locals[tid];
        const uint8_t* pres = present.data();
        uint8_t* blk = check_sat ? blocked.data() : nullptr;
        auto rec = [&](auto& self, int pos, int x, int y, int z, bool active) -> void {
            if (pos == 0) {
                if (active) {
                    static constexpr int dx[5] = {0, 1, 2, 0, 2};
                    static constexpr int dy[5] = {0, 1, 2, 1, 1};
                    static constexpr int dz[5] = {0, 1, 2, 2, 0};
                    for (int t = 0; t < 5; ++t) {
                        int ax = x + dx[t], ay = y + dy[t], az = z + dz[t];
                        int c = pres[ax] + pres[ay] + pres[az];
                        ++loc.total_lines; ++loc.hist[c];
                        if (c == 3 && loc.viol_x == -1) { loc.viol_x = ax; loc.viol_y = ay; loc.viol_z = az; }
                        else if (c == 2) {
                            if (loc.s2_x == -1) { loc.s2_x = ax; loc.s2_y = ay; loc.s2_z = az; }
                            if (blk) { if (!pres[ax]) blk[ax] = 1; else if (!pres[ay]) blk[ay] = 1; else blk[az] = 1; }
                        }
                    }
                } else {
                    int ax = x, ay = y + 1, az = z + 2;
                    int c = pres[ax] + pres[ay] + pres[az];
                    ++loc.total_lines; ++loc.hist[c];
                    if (c == 3 && loc.viol_x == -1) { loc.viol_x = ax; loc.viol_y = ay; loc.viol_z = az; }
                    else if (c == 2) {
                        if (loc.s2_x == -1) { loc.s2_x = ax; loc.s2_y = ay; loc.s2_z = az; }
                        if (blk) { if (!pres[ax]) blk[ax] = 1; else if (!pres[ay]) blk[ay] = 1; else blk[az] = 1; }
                    }
                }
                return;
            }
            int p = pow3[pos];
            self(self, pos - 1, x, y, z, active);
            self(self, pos - 1, x + p, y + p, z + p, active);
            self(self, pos - 1, x + 2 * p, y + 2 * p, z + 2 * p, active);
            self(self, pos - 1, x, y + p, z + 2 * p, true);
            if (active) self(self, pos - 1, x + 2 * p, y + p, z, true);
        };
        while (true) {
            size_t idx = next_t.fetch_add(1, std::memory_order_relaxed);
            if (idx >= tasks.size()) break;
            const auto& t = tasks[idx];
            rec(rec, t.pos, t.x, t.y, t.z, t.active);
        }
    };
    std::vector<std::thread> ths;
    for (unsigned t = 0; t < nt; ++t) ths.emplace_back(worker, t);
    for (auto& th : ths) th.join();

    LineRes res;
    for (const auto& loc : locals) {
        res.total_lines += loc.total_lines;
        for (int c = 0; c < 4; ++c) res.hist[c] += loc.hist[c];
        if (res.viol_x == -1 && loc.viol_x != -1) { res.viol_x = loc.viol_x; res.viol_y = loc.viol_y; res.viol_z = loc.viol_z; }
        if (res.s2_x == -1 && loc.s2_x != -1) { res.s2_x = loc.s2_x; res.s2_y = loc.s2_y; res.s2_z = loc.s2_z; }
    }
    if (check_sat) {
        for (size_t i = 0; i < total; ++i) if (!present[i] && !blocked[i]) ++res.addable;
    }
    return res;
}

struct PairRes {
    uint64_t mid_checks = 0, ext_checks = 0, mid_viols = 0, ext_viols = 0;
    int sm_x = -1, sm_y = -1, sm_z = -1;
    int se_x = -1, se_y = -1, se_z = -1;
};

template <int N>
static PairRes engine_b_bucketed_pairs(const std::vector<int>& vals, const std::vector<uint8_t>& present) {
    constexpr size_t NUM_MASKS = 1u << N;
    std::array<int, N> pow3{};
    pow3[0] = 1;
    for (int k = 1; k < N; ++k) pow3[k] = pow3[k - 1] * 3;
    struct Pt { int idx; std::array<uint8_t, N> c; };
    std::vector<std::vector<Pt>> buckets(NUM_MASKS);
    for (int v : vals) {
        std::array<uint8_t, N> c{};
        int tmp = v;
        uint16_t mask = 0;
        for (int k = 0; k < N; ++k) {
            c[k] = static_cast<uint8_t>(tmp % 3);
            tmp /= 3;
            if (c[k] == 1) mask |= static_cast<uint16_t>(1u << k);
        }
        buckets[mask].push_back({v, c});
    }
    unsigned nt = std::min(8u, std::max(1u, std::thread::hardware_concurrency()));
    std::vector<PairRes> locals(nt);
    std::atomic<size_t> next_m{0};

    auto worker = [&](unsigned tid) {
        auto& loc = locals[tid];
        const uint8_t* pres = present.data();
        while (true) {
            size_t m = next_m.fetch_add(1, std::memory_order_relaxed);
            if (m >= NUM_MASKS) break;
            const auto& bm = buckets[m];
            const size_t sz = bm.size();
            if (sz == 0) continue;
            for (size_t i = 0; i < sz; ++i) {
                const auto& u = bm[i];
                for (size_t j = i + 1; j < sz; ++j) {
                    const auto& v = bm[j];
                    ++loc.mid_checks;
                    int mid_idx = 0;
                    for (int k = 0; k < N; ++k) mid_idx += ((static_cast<int>(u.c[k]) + static_cast<int>(v.c[k])) >> 1) * pow3[k];
                    if (loc.sm_y == -1 && !pres[mid_idx]) { loc.sm_x = u.idx; loc.sm_y = mid_idx; loc.sm_z = v.idx; }
                    if (pres[mid_idx]) ++loc.mid_viols;
                }
            }
            if (m > 0) for (size_t s = (m - 1) & m; ; s = (s - 1) & m) {
                const auto& bs = buckets[s];
                if (!bs.empty()) {
                    for (const auto& u : bm) {
                        for (const auto& v : bs) {
                            bool ok = true;
                            int w_idx = 0;
                            for (int k = 0; k < N; ++k) {
                                int wk = 2 * static_cast<int>(u.c[k]) - static_cast<int>(v.c[k]);
                                if (wk < 0 || wk > 2) { ok = false; break; }
                                w_idx += wk * pow3[k];
                            }
                            if (ok) {
                                ++loc.ext_checks;
                                if (loc.se_z == -1 && !pres[w_idx]) { loc.se_x = v.idx; loc.se_y = u.idx; loc.se_z = w_idx; }
                                if (pres[w_idx]) ++loc.ext_viols;
                            }
                        }
                    }
                }
                if (s == 0) break;
            }
        }
    };
    std::vector<std::thread> ths;
    for (unsigned t = 0; t < nt; ++t) ths.emplace_back(worker, t);
    for (auto& th : ths) th.join();

    PairRes res;
    for (const auto& loc : locals) {
        res.mid_checks += loc.mid_checks;
        res.ext_checks += loc.ext_checks;
        res.mid_viols += loc.mid_viols;
        res.ext_viols += loc.ext_viols;
        if (res.sm_y == -1 && loc.sm_y != -1) { res.sm_x = loc.sm_x; res.sm_y = loc.sm_y; res.sm_z = loc.sm_z; }
        if (res.se_z == -1 && loc.se_z != -1) { res.se_x = loc.se_x; res.se_y = loc.se_y; res.se_z = loc.se_z; }
    }
    return res;
}

template <int N>
static void audit(const std::string& path, size_t expected_size) {
    const size_t total = static_cast<size_t>(ipow(3, N));
    const uint64_t expected_lines = static_cast<uint64_t>((ipow(5, N) - ipow(3, N)) / 2);
    std::cout << "==============================================================================\n";
    std::cout << "DUAL-ENGINE AUDIT (n = " << N << ", expected = " << expected_size << ")\n";
    std::cout << "File: " << path << "\n";
    auto vals = load_strict<N>(path, expected_size);
    std::vector<uint8_t> present(total, 0);
    for (int v : vals) present[static_cast<size_t>(v)] = 1;

    auto t0 = std::chrono::steady_clock::now();
    auto la = engine_a_all_lines<N>(present, true);
    auto t1 = std::chrono::steady_clock::now();
    if (la.total_lines != expected_lines || la.hist[3] != 0) throw std::runtime_error("Engine A failed!");
    std::cout << "[Engine A] All " << la.total_lines << " lines checked in "
              << std::chrono::duration<double>(t1 - t0).count() << "s\n";
    std::cout << "  0-pt=" << la.hist[0] << ", 1-pt=" << la.hist[1] << ", 2-pt=" << la.hist[2] << ", 3-pt=" << la.hist[3] << "\n";
    std::cout << "  Addable points outside S: " << la.addable << "\n";
    int synth_a = !present[la.s2_x] ? la.s2_x : (!present[la.s2_y] ? la.s2_y : la.s2_z);
    present[synth_a] = 1;
    auto la_nc = engine_a_all_lines<N>(present, false);
    present[synth_a] = 0;
    std::cout << "  [Engine A NC] Insert " << synth_a << " -> caught " << la_nc.hist[3] << " violations\n";
    if (la_nc.hist[3] == 0) throw std::runtime_error("Engine A NC failed!");

    auto t2 = std::chrono::steady_clock::now();
    auto pb = engine_b_bucketed_pairs<N>(vals, present);
    auto t3 = std::chrono::steady_clock::now();
    if (pb.mid_viols != 0 || pb.ext_viols != 0) throw std::runtime_error("Engine B failed!");
    if (pb.mid_checks + pb.ext_checks != la.hist[2]) throw std::runtime_error("Engine A vs B 2-pt mismatch!");
    std::cout << "[Engine B] Exhaustive bucketed pairs checked in "
              << std::chrono::duration<double>(t3 - t2).count() << "s\n";
    std::cout << "  mid_checks=" << pb.mid_checks << ", ext_checks=" << pb.ext_checks
              << ", sum=" << (pb.mid_checks + pb.ext_checks) << " (EXACT MATCH to Engine A 2-pt!)\n";
    std::cout << "  mid_viols=" << pb.mid_viols << ", ext_viols=" << pb.ext_viols << "\n";
    {
        auto v1 = vals; v1.push_back(pb.sm_y);
        auto p1 = present; p1[pb.sm_y] = 1;
        auto r1 = engine_b_bucketed_pairs<N>(v1, p1);
        std::cout << "  [Engine B NC1] Insert midpoint " << pb.sm_y << " -> mid_viol=" << r1.mid_viols << ", ext_viol=" << r1.ext_viols << "\n";
        if (r1.mid_viols == 0 || r1.ext_viols != 2 * r1.mid_viols) throw std::runtime_error("NC1 failed!");
    }
    {
        auto v2 = vals; v2.push_back(pb.se_z);
        auto p2 = present; p2[pb.se_z] = 1;
        auto r2 = engine_b_bucketed_pairs<N>(v2, p2);
        std::cout << "  [Engine B NC2] Insert endpoint " << pb.se_z << " -> mid_viol=" << r2.mid_viols << ", ext_viol=" << r2.ext_viols << "\n";
        if (r2.mid_viols == 0 || r2.ext_viols != 2 * r2.mid_viols) throw std::runtime_error("NC2 failed!");
    }
}

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "Usage: verify_n12_n13 <w12.txt> <w13.txt>\n";
        return 1;
    }
    try {
        audit<12>(argv[1], 212500);
        audit<13>(argv[2], 615017);
        std::cout << "==============================================================================\n";
        std::cout << "DUAL-ENGINE AUDIT (n=12: 212500, n=13: 615017): BOTH PASSED WITH 0 VIOLATIONS!\n";
    } catch (const std::exception& e) {
        std::cerr << "ERROR: " << e.what() << "\n";
        return 1;
    }
    return 0;
}
