// Independent Verifier B (C++20, -O3, exact integer arithmetic, zero floats)
// for Moser's 1966 geometric cube problem (OEIS A003142, c'_{n,3}).
//
// Usage: verify_fast <n> <expected_cardinality> <decompressed_witness_path>
//
// Checks, for a single dimension n in {8, 9, 10, 11}:
//   1. Strict parser: digits only, no CR/whitespace, values in [0, 3^n),
//      zero duplicates, exact expected cardinality.
//   2. Exhaustive O(|S|^2) pairwise check over EVERY unordered pair {u, v}:
//        (a) If u_k == v_k (mod 2) for all k: midpoint (u+v)/2 NOT in S.
//        (b) If 2*u - v lies in {0,1,2}^n: it is NOT in S.
//        (c) If 2*v - u lies in {0,1,2}^n: it is NOT in S.
//   3. Independent exhaustive all-lines recursive scan over all
//      L(n) = (5^n - 3^n)/2 geometric lines: asserts 0 full lines and
//      that every point outside S is blocked by a 2-point line (maximality).
//   4. Dual negative controls: insert a synthetic midpoint (NC1) and a
//      synthetic endpoint (NC2), re-run BOTH the full pairwise checker and
//      the full all-lines scanner, and assert positive violations in each.

#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

static int64_t ipow(int64_t base, int exp) {
    int64_t r = 1;
    for (int i = 0; i < exp; ++i) r *= base;
    return r;
}

static std::vector<int> load_strict(const std::string& path, int n, size_t expected) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error("Cannot open " + path);
    const int64_t limit = ipow(3, n);
    std::vector<uint8_t> seen(static_cast<size_t>(limit), 0);
    std::vector<int> vals;
    std::string line;
    size_t lineno = 0;
    while (std::getline(in, line)) {
        ++lineno;
        if (line.empty()) {
            throw std::runtime_error(path + ":" + std::to_string(lineno) + " empty line");
        }
        for (char ch : line) {
            if (ch < '0' || ch > '9') {
                throw std::runtime_error(path + ":" + std::to_string(lineno) +
                                         " non-digit or whitespace char");
            }
        }
        if (line.size() > 1 && line[0] == '0') {
            throw std::runtime_error(path + ":" + std::to_string(lineno) + " leading zero");
        }
        int64_t v = 0;
        for (char ch : line) {
            v = v * 10 + (ch - '0');
            if (v >= limit) {
                throw std::runtime_error(path + ":" + std::to_string(lineno) + " out of range");
            }
        }
        if (seen[static_cast<size_t>(v)]) {
            throw std::runtime_error(path + ":" + std::to_string(lineno) + " duplicate value");
        }
        seen[static_cast<size_t>(v)] = 1;
        vals.push_back(static_cast<int>(v));
    }
    if (vals.size() != expected) {
        throw std::runtime_error("Cardinality mismatch: got " + std::to_string(vals.size()) +
                                 ", expected " + std::to_string(expected));
    }
    for (size_t i = 1; i < vals.size(); ++i) {
        if (vals[i - 1] >= vals[i]) {
            throw std::runtime_error("Witness values are not strictly increasing");
        }
    }
    return vals;
}

template <int N>
static std::array<uint8_t, N> decode_coords(int idx) {
    std::array<uint8_t, N> c{};
    int v = idx;
    for (int k = 0; k < N; ++k) {
        c[k] = static_cast<uint8_t>(v % 3);
        v /= 3;
    }
    if (v != 0) throw std::runtime_error("decode_coords overflow");
    return c;
}

template <int N>
struct PairwiseResult {
    uint64_t total_pairs = 0;
    uint64_t midpoint_checks = 0;
    uint64_t ext_checks = 0;
    uint64_t midpoint_violations = 0;
    uint64_t ext_violations = 0;
    int sample_mid_x = -1, sample_mid_y = -1, sample_mid_z = -1;
    int sample_ext_x = -1, sample_ext_y = -1, sample_ext_z = -1;
    int viol_x = -1, viol_y = -1, viol_z = -1;
};

template <int N>
static PairwiseResult<N> run_pairwise_check(const std::vector<int>& vals,
                                            const std::vector<uint8_t>& present) {
    const size_t M = vals.size();
    std::vector<std::array<uint8_t, N>> pts(M);
    std::vector<uint32_t> parity_mask(M, 0);
    std::array<int, N> pow3{};
    pow3[0] = 1;
    for (int k = 1; k < N; ++k) pow3[k] = pow3[k - 1] * 3;

    for (size_t i = 0; i < M; ++i) {
        pts[i] = decode_coords<N>(vals[i]);
        uint32_t mask = 0;
        for (int k = 0; k < N; ++k) {
            if (pts[i][k] == 1) mask |= (1u << k);
        }
        parity_mask[i] = mask;
    }

    unsigned num_threads = std::thread::hardware_concurrency();
    if (num_threads == 0) num_threads = 4;
    if (num_threads > 8) num_threads = 8;

    std::vector<PairwiseResult<N>> locals(num_threads);
    std::atomic<size_t> next_i{0};
    constexpr size_t CHUNK = 32;

    auto worker = [&](unsigned tid) {
        auto& loc = locals[tid];
        while (true) {
            size_t start = next_i.fetch_add(CHUNK, std::memory_order_relaxed);
            if (start >= M) break;
            size_t end = std::min(start + CHUNK, M);
            for (size_t i = start; i < end; ++i) {
                const auto& u = pts[i];
                const uint32_t pm_u = parity_mask[i];
                const int idx_u = vals[i];
                for (size_t j = i + 1; j < M; ++j) {
                    const auto& v = pts[j];
                    const uint32_t pm_v = parity_mask[j];
                    const int idx_v = vals[j];

                    if (pm_u == pm_v) {
                        ++loc.midpoint_checks;
                        int mid_idx = 0;
                        for (int k = 0; k < N; ++k) {
                            int sum = static_cast<int>(u[k]) + static_cast<int>(v[k]);
                            mid_idx += (sum >> 1) * pow3[k];
                        }
                        // Midpoint of two cube points with identical parity is in the cube.
                        if (present[static_cast<size_t>(mid_idx)]) {
                            ++loc.midpoint_violations;
                            if (loc.viol_x == -1) {
                                loc.viol_x = idx_u;
                                loc.viol_y = mid_idx;
                                loc.viol_z = idx_v;
                            }
                        } else if (loc.sample_mid_y == -1) {
                            loc.sample_mid_x = idx_u;
                            loc.sample_mid_y = mid_idx;
                            loc.sample_mid_z = idx_v;
                        }
                    } else {
                        // 2*u - v in {0,1,2}^N requires pm_v subset of pm_u.
                        if ((pm_v & ~pm_u) == 0) {
                            bool ok_uv = true;
                            int idx_w1 = 0;
                            for (int k = 0; k < N; ++k) {
                                int wk = 2 * static_cast<int>(u[k]) - static_cast<int>(v[k]);
                                if (wk < 0 || wk > 2) {
                                    ok_uv = false;
                                    break;
                                }
                                idx_w1 += wk * pow3[k];
                            }
                            if (ok_uv) {
                                ++loc.ext_checks;
                                if (present[static_cast<size_t>(idx_w1)]) {
                                    ++loc.ext_violations;
                                    if (loc.viol_x == -1) {
                                        loc.viol_x = idx_v;
                                        loc.viol_y = idx_u;
                                        loc.viol_z = idx_w1;
                                    }
                                } else if (loc.sample_ext_z == -1) {
                                    loc.sample_ext_x = idx_v;
                                    loc.sample_ext_y = idx_u;
                                    loc.sample_ext_z = idx_w1;
                                }
                            }
                        }
                        // 2*v - u in {0,1,2}^N requires pm_u subset of pm_v.
                        if ((pm_u & ~pm_v) == 0) {
                            bool ok_vu = true;
                            int idx_w2 = 0;
                            for (int k = 0; k < N; ++k) {
                                int wk = 2 * static_cast<int>(v[k]) - static_cast<int>(u[k]);
                                if (wk < 0 || wk > 2) {
                                    ok_vu = false;
                                    break;
                                }
                                idx_w2 += wk * pow3[k];
                            }
                            if (ok_vu) {
                                ++loc.ext_checks;
                                if (present[static_cast<size_t>(idx_w2)]) {
                                    ++loc.ext_violations;
                                    if (loc.viol_x == -1) {
                                        loc.viol_x = idx_u;
                                        loc.viol_y = idx_v;
                                        loc.viol_z = idx_w2;
                                    }
                                } else if (loc.sample_ext_z == -1) {
                                    loc.sample_ext_x = idx_u;
                                    loc.sample_ext_y = idx_v;
                                    loc.sample_ext_z = idx_w2;
                                }
                            }
                        }
                    }
                }
            }
        }
    };

    std::vector<std::thread> threads;
    threads.reserve(num_threads);
    for (unsigned t = 0; t < num_threads; ++t) threads.emplace_back(worker, t);
    for (auto& th : threads) th.join();

    PairwiseResult<N> res;
    res.total_pairs = static_cast<uint64_t>(M) * static_cast<uint64_t>(M - 1) / 2;
    for (const auto& loc : locals) {
        res.midpoint_checks += loc.midpoint_checks;
        res.ext_checks += loc.ext_checks;
        res.midpoint_violations += loc.midpoint_violations;
        res.ext_violations += loc.ext_violations;
        if (res.sample_mid_y == -1 && loc.sample_mid_y != -1) {
            res.sample_mid_x = loc.sample_mid_x;
            res.sample_mid_y = loc.sample_mid_y;
            res.sample_mid_z = loc.sample_mid_z;
        }
        if (res.sample_ext_z == -1 && loc.sample_ext_z != -1) {
            res.sample_ext_x = loc.sample_ext_x;
            res.sample_ext_y = loc.sample_ext_y;
            res.sample_ext_z = loc.sample_ext_z;
        }
        if (res.viol_x == -1 && loc.viol_x != -1) {
            res.viol_x = loc.viol_x;
            res.viol_y = loc.viol_y;
            res.viol_z = loc.viol_z;
        }
    }
    return res;
}

template <int N>
struct LineScanResult {
    uint64_t lines_checked = 0;
    uint64_t full_lines = 0;
    size_t addable = 0;
};

template <int N>
static LineScanResult<N> run_all_lines_scan(const std::vector<uint8_t>& present) {
    const size_t total = static_cast<size_t>(ipow(3, N));
    std::vector<uint8_t> blocked(total, 0);
    std::array<int, N> pow3{};
    pow3[0] = 1;
    for (int k = 1; k < N; ++k) pow3[k] = pow3[k - 1] * 3;

    LineScanResult<N> res;

    auto rec = [&](auto& self, int pos, int x, int y, int z, bool active) -> void {
        if (pos == 0) {
            if (active) {
                const int dxs[5] = {0, 1, 2, 0, 2};
                const int dys[5] = {0, 1, 2, 1, 1};
                const int dzs[5] = {0, 1, 2, 2, 0};
                for (int t = 0; t < 5; ++t) {
                    int ax = x + dxs[t], ay = y + dys[t], az = z + dzs[t];
                    ++res.lines_checked;
                    int c = present[ax] + present[ay] + present[az];
                    if (c == 3) {
                        ++res.full_lines;
                    } else if (c == 2) {
                        if (!present[ax]) blocked[ax] = 1;
                        else if (!present[ay]) blocked[ay] = 1;
                        else blocked[az] = 1;
                    }
                }
            } else {
                int ax = x, ay = y + 1, az = z + 2;
                ++res.lines_checked;
                int c = present[ax] + present[ay] + present[az];
                if (c == 3) {
                    ++res.full_lines;
                } else if (c == 2) {
                    if (!present[ax]) blocked[ax] = 1;
                    else if (!present[ay]) blocked[ay] = 1;
                    else blocked[az] = 1;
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

    rec(rec, N - 1, 0, 0, 0, false);

    size_t addable = 0;
    for (size_t i = 0; i < total; ++i) {
        if (!present[i] && !blocked[i]) ++addable;
    }
    res.addable = addable;
    return res;
}

template <int N>
static int verify_one(int expected_size, const std::string& path) {
    std::cout << "==============================================================================\n";
    std::cout << "VERIFIER B (C++20 exact pairwise + all-lines) -- n = " << N << "\n";
    std::cout << "Witness: " << path << "\n";

    auto vals = load_strict(path, N, static_cast<size_t>(expected_size));
    const size_t total = static_cast<size_t>(ipow(3, N));
    std::vector<uint8_t> present(total, 0);
    for (int v : vals) present[static_cast<size_t>(v)] = 1;

    auto t0 = std::chrono::steady_clock::now();
    auto res = run_pairwise_check<N>(vals, present);
    auto t1 = std::chrono::steady_clock::now();
    double secs = std::chrono::duration<double>(t1 - t0).count();

    std::cout << "Points verified: " << vals.size() << " (strict, distinct, in [0, 3^" << N << "))\n";
    std::cout << "Pairs checked: " << res.total_pairs << " in " << secs << "s\n";
    std::cout << "  midpoint checks: " << res.midpoint_checks << "\n";
    std::cout << "  extension checks: " << res.ext_checks << "\n";
    std::cout << "  midpoint violations: " << res.midpoint_violations << "\n";
    std::cout << "  extension violations: " << res.ext_violations << "\n";
    if (res.midpoint_violations != 0 || res.ext_violations != 0) {
        std::cerr << "FAIL: collinear triple (" << res.viol_x << ", " << res.viol_y
                  << ", " << res.viol_z << ")\n";
        return 1;
    }

    const uint64_t expected_lines = static_cast<uint64_t>((ipow(5, N) - ipow(3, N)) / 2);
    auto scan = run_all_lines_scan<N>(present);
    std::cout << "All-lines cross-check: " << scan.lines_checked << " / " << expected_lines
              << " lines, full violations: " << scan.full_lines
              << ", addable points: " << scan.addable << "\n";
    if (scan.lines_checked != expected_lines || scan.full_lines != 0 || scan.addable != 0) {
        std::cerr << "FAIL: all-lines / saturation check failed\n";
        return 1;
    }
    std::cout << "Saturation: MAXIMAL (0 addable points outside S)\n";

    // Negative Control 1: insert synthetic midpoint, re-run both checkers.
    if (res.sample_mid_y < 0) throw std::runtime_error("No sample midpoint for NC1");
    {
        auto vals_nc = vals;
        vals_nc.push_back(res.sample_mid_y);
        auto pres_nc = present;
        pres_nc[static_cast<size_t>(res.sample_mid_y)] = 1;
        auto r1 = run_pairwise_check<N>(vals_nc, pres_nc);
        auto s1 = run_all_lines_scan<N>(pres_nc);
        std::cout << "Negative control 1 (insert midpoint " << res.sample_mid_y << " of ("
                  << res.sample_mid_x << ", " << res.sample_mid_z << ")): mid_viol="
                  << r1.midpoint_violations << ", ext_viol=" << r1.ext_violations
                  << ", full_lines=" << s1.full_lines << "\n";
        if (r1.midpoint_violations == 0 || r1.ext_violations != 2 * r1.midpoint_violations ||
            s1.full_lines == 0) {
            std::cerr << "FAIL: NC1 not caught\n";
            return 1;
        }
    }

    // Negative Control 2: insert synthetic endpoint, re-run both checkers.
    if (res.sample_ext_z < 0) throw std::runtime_error("No sample endpoint for NC2");
    {
        auto vals_nc = vals;
        vals_nc.push_back(res.sample_ext_z);
        auto pres_nc = present;
        pres_nc[static_cast<size_t>(res.sample_ext_z)] = 1;
        auto r2 = run_pairwise_check<N>(vals_nc, pres_nc);
        auto s2 = run_all_lines_scan<N>(pres_nc);
        std::cout << "Negative control 2 (insert endpoint " << res.sample_ext_z << " completing ("
                  << res.sample_ext_x << ", " << res.sample_ext_y << ")): mid_viol="
                  << r2.midpoint_violations << ", ext_viol=" << r2.ext_violations
                  << ", full_lines=" << s2.full_lines << "\n";
        if (r2.midpoint_violations == 0 || r2.ext_violations != 2 * r2.midpoint_violations ||
            s2.full_lines == 0) {
            std::cerr << "FAIL: NC2 not caught\n";
            return 1;
        }
    }

    std::cout << "VERIFIER B PASS n=" << N << " (" << vals.size()
              << " points, 0 violations, maximal, NC1+NC2 caught)\n";
    return 0;
}

int main(int argc, char** argv) {
    if (argc != 4) {
        std::cerr << "Usage: verify_fast <n> <expected_size> <witness_path>\n";
        return 2;
    }
    try {
        int n = std::stoi(argv[1]);
        int expected = std::stoi(argv[2]);
        std::string path = argv[3];
        switch (n) {
            case 8: return verify_one<8>(expected, path);
            case 9: return verify_one<9>(expected, path);
            case 10: return verify_one<10>(expected, path);
            case 11: return verify_one<11>(expected, path);
            default:
                std::cerr << "Unsupported n=" << n << " (supported: 8,9,10,11)\n";
                return 2;
        }
    } catch (const std::exception& e) {
        std::cerr << "ERROR: " << e.what() << "\n";
        return 1;
    }
}
