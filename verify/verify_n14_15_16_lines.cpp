// Independent Verifier B (C++20 -O3, Multi-threaded, Exact Integer Arithmetic, Zero Floats)
// Independently materializes the exact raw point set S_n ⊆ {0, 1, 2}^n from the cell & binary
// mask files, asserts exact cardinality, and exhaustively checks EVERY SINGLE ONE of the
// (5^n - 3^n)/2 geometric lines in {0, 1, 2}^n:
//   n = 14:  3,049,366,328 lines (3^14 =  4,782,969 points)
//   n = 15: 15,251,614,609 lines (3^15 = 14,348,907 points)
//   n = 16: 76,272,421,952 lines (3^16 = 43,046,721 points)
// Also runs an independent raw-point Negative Control on each dimension!

#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <regex>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

static int64_t ipow(int64_t b, int e) {
    int64_t r = 1;
    for (int i = 0; i < e; ++i) r *= b;
    return r;
}

static std::vector<std::array<int, 3>> load_cells_bge1(const std::string& path, int n) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error("Cannot open " + path);
    std::string content((std::istreambuf_iterator<char>(in)), std::istreambuf_iterator<char>());
    std::regex re(R"(\(\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*\))");
    std::vector<std::array<int, 3>> cells;
    for (std::sregex_iterator it(content.begin(), content.end(), re), end; it != end; ++it) {
        int a = std::stoi((*it)[1]);
        int b = std::stoi((*it)[2]);
        int c = std::stoi((*it)[3]);
        if (a + b + c != n) throw std::runtime_error("Cell sum != n");
        if (b >= 1) cells.push_back({a, b, c});
    }
    return cells;
}

static std::vector<uint32_t> load_masks(const std::string& path, int n) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error("Cannot open " + path);
    const uint32_t limit = 1u << n;
    std::vector<uint8_t> seen(limit, 0);
    std::vector<uint32_t> masks;
    std::string line;
    while (std::getline(in, line)) {
        if (line.empty()) continue;
        for (char ch : line) if (ch < '0' || ch > '9') throw std::runtime_error("Non-digit in mask file");
        uint32_t m = static_cast<uint32_t>(std::stoul(line));
        if (m >= limit) throw std::runtime_error("Mask out of range");
        if (seen[m]) throw std::runtime_error("Duplicate mask");
        seen[m] = 1;
        masks.push_back(m);
    }
    return masks;
}

template <int N>
static std::vector<uint8_t> materialize_set(const std::vector<std::array<int, 3>>& cells,
                                            const std::vector<uint32_t>& masks,
                                            size_t& out_count) {
    const size_t total = static_cast<size_t>(ipow(3, N));
    std::vector<uint8_t> present(total, 0);

    // Lookup table for cell (a, b) with c = N - a - b
    uint8_t cell_ok[N + 1][N + 1]{};
    for (const auto& t : cells) {
        if (t[1] >= 1) cell_ok[t[0]][t[1]] = 1;
    }

    // Fill b >= 1 points recursively (fast O(3^N))
    size_t count = 0;
    auto fill_rec = [&](auto& self, int pos, size_t idx, int a, int b) -> void {
        if (pos == N) {
            if (b >= 1 && cell_ok[a][b]) {
                present[idx] = 1;
                ++count;
            }
            return;
        }
        size_t base = idx * 3;
        self(self, pos + 1, base + 0, a + 1, b);
        self(self, pos + 1, base + 1, a, b + 1);
        self(self, pos + 1, base + 2, a, b);
    };
    fill_rec(fill_rec, 0, 0, 0, 0);

    // Fill b == 0 binary points (bit k = 1 iff coord k == 2)
    std::array<size_t, N> pow3{};
    pow3[0] = 1;
    for (int k = 1; k < N; ++k) pow3[k] = pow3[k - 1] * 3;
    for (uint32_t m : masks) {
        size_t idx = 0;
        for (int k = 0; k < N; ++k) {
            if ((m >> k) & 1u) idx += 2 * pow3[k];
        }
        if (present[idx]) throw std::runtime_error("Overlap between b>=1 and b==0!");
        present[idx] = 1;
        ++count;
    }
    out_count = count;
    return present;
}

struct LineRes {
    uint64_t total_lines = 0;
    uint64_t hist[4] = {0, 0, 0, 0};
    int64_t viol_x = -1, viol_y = -1, viol_z = -1;
    int64_t s2_x = -1, s2_y = -1, s2_z = -1;
};

template <int N>
static LineRes scan_all_lines_mt(const std::vector<uint8_t>& present, bool stop_on_viol = false) {
    std::array<int64_t, N> pow3{};
    pow3[0] = 1;
    for (int k = 1; k < N; ++k) pow3[k] = pow3[k - 1] * 3;

    struct Task { int pos; int64_t x, y, z; bool active; };
    std::vector<Task> tasks;
    auto gen = [&](auto& self, int pos, int64_t x, int64_t y, int64_t z, bool active) -> void {
        if (pos == N - 4) { tasks.push_back({pos, x, y, z, active}); return; }
        int64_t p = pow3[pos];
        self(self, pos - 1, x, y, z, active);
        self(self, pos - 1, x + p, y + p, z + p, active);
        self(self, pos - 1, x + 2 * p, y + 2 * p, z + 2 * p, active);
        self(self, pos - 1, x, y + p, z + 2 * p, true);
        if (active) self(self, pos - 1, x + 2 * p, y + p, z, true);
    };
    gen(gen, N - 1, 0, 0, 0, false);

    unsigned nt = std::min(8u, std::max(1u, std::thread::hardware_concurrency()));
    std::vector<LineRes> locals(nt);
    std::atomic<size_t> next_t{0};
    std::atomic<bool> found_viol{false};

    auto worker = [&](unsigned tid) {
        auto& loc = locals[tid];
        const uint8_t* pres = present.data();
        auto rec = [&](auto& self, int pos, int64_t x, int64_t y, int64_t z, bool active) -> void {
            if (pos == 0) {
                if (active) {
                    static constexpr int dx[5] = {0, 1, 2, 0, 2};
                    static constexpr int dy[5] = {0, 1, 2, 1, 1};
                    static constexpr int dz[5] = {0, 1, 2, 2, 0};
                    for (int t = 0; t < 5; ++t) {
                        int64_t ax = x + dx[t], ay = y + dy[t], az = z + dz[t];
                        int c = pres[ax] + pres[ay] + pres[az];
                        ++loc.total_lines; ++loc.hist[c];
                        if (c == 3 && loc.viol_x == -1) {
                            loc.viol_x = ax; loc.viol_y = ay; loc.viol_z = az;
                            if (stop_on_viol) found_viol.store(true, std::memory_order_relaxed);
                        } else if (c == 2 && loc.s2_x == -1) {
                            loc.s2_x = ax; loc.s2_y = ay; loc.s2_z = az;
                        }
                    }
                } else {
                    int64_t ax = x, ay = y + 1, az = z + 2;
                    int c = pres[ax] + pres[ay] + pres[az];
                    ++loc.total_lines; ++loc.hist[c];
                    if (c == 3 && loc.viol_x == -1) {
                        loc.viol_x = ax; loc.viol_y = ay; loc.viol_z = az;
                        if (stop_on_viol) found_viol.store(true, std::memory_order_relaxed);
                    } else if (c == 2 && loc.s2_x == -1) {
                        loc.s2_x = ax; loc.s2_y = ay; loc.s2_z = az;
                    }
                }
                return;
            }
            if (stop_on_viol && found_viol.load(std::memory_order_relaxed)) return;
            int64_t p = pow3[pos];
            self(self, pos - 1, x, y, z, active);
            self(self, pos - 1, x + p, y + p, z + p, active);
            self(self, pos - 1, x + 2 * p, y + 2 * p, z + 2 * p, active);
            self(self, pos - 1, x, y + p, z + 2 * p, true);
            if (active) self(self, pos - 1, x + 2 * p, y + p, z, true);
        };
        while (true) {
            if (stop_on_viol && found_viol.load(std::memory_order_relaxed)) break;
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
    return res;
}

template <int N>
static void audit_dim(const std::string& cpath, const std::string& bpath, size_t expected_size) {
    const uint64_t expected_lines = static_cast<uint64_t>((ipow(5, N) - ipow(3, N)) / 2);
    std::cout << "==============================================================================\n";
    std::cout << "VERIFIER B (C++20 -O3 Exhaustive Raw-Point All-Lines Scan) — n = " << N << "\n";
    auto cells = load_cells_bge1(cpath, N);
    auto masks = load_masks(bpath, N);
    size_t mat_count = 0;
    auto present = materialize_set<N>(cells, masks, mat_count);
    std::cout << "Materialized points: " << mat_count << " (expected: " << expected_size
              << ", cells_bge1=" << cells.size() << ", masks=" << masks.size() << ")\n";
    if (mat_count != expected_size) throw std::runtime_error("Materialized size mismatch!");

    auto t0 = std::chrono::steady_clock::now();
    auto res = scan_all_lines_mt<N>(present, false);
    auto t1 = std::chrono::steady_clock::now();
    double secs = std::chrono::duration<double>(t1 - t0).count();

    if (res.total_lines != expected_lines) throw std::runtime_error("Line count mismatch!");
    std::cout << "Total geometric lines checked: " << res.total_lines << " in " << secs << "s\n";
    std::cout << "  0-pt=" << res.hist[0] << ", 1-pt=" << res.hist[1]
              << ", 2-pt=" << res.hist[2] << ", 3-pt=" << res.hist[3] << "\n";
    if (res.hist[3] != 0) {
        std::cerr << "FAIL: 3-point line (" << res.viol_x << ", " << res.viol_y << ", " << res.viol_z << ")\n";
        std::exit(1);
    }

    // Raw-point negative control
    int64_t synth = !present[res.s2_x] ? res.s2_x : (!present[res.s2_y] ? res.s2_y : res.s2_z);
    present[static_cast<size_t>(synth)] = 1;
    auto nc = scan_all_lines_mt<N>(present, true);
    present[static_cast<size_t>(synth)] = 0;
    std::cout << "Raw-point Negative Control (insert " << synth << " completing ("
              << res.s2_x << ", " << res.s2_y << ", " << res.s2_z << ")): caught violation ("
              << nc.viol_x << ", " << nc.viol_y << ", " << nc.viol_z << ")!\n";
    if (nc.viol_x == -1) throw std::runtime_error("Negative control failed!");
}

int main(int argc, char** argv) {
    std::string wdir = (argc > 1) ? std::string(argv[1]) : "witnesses";
    bool run_16 = true;
    for (int i = 1; i < argc; ++i) {
        if (std::string(argv[i]) == "--skip-16") run_16 = false;
    }
    try {
        audit_dim<14>(wdir + "/moser_cube_n14_cells.txt",
                      wdir + "/moser_cube_n14_masks.txt", 1794388);
        audit_dim<15>(wdir + "/moser_cube_n15_cells.txt",
                      wdir + "/moser_cube_n15_masks.txt", 5322050);
        if (run_16) {
            audit_dim<16>(wdir + "/moser_cube_n16_cells.txt",
                          wdir + "/moser_cube_n16_masks.txt", 15455606);
        }
        std::cout << "==============================================================================\n";
        std::cout << "VERIFIER B: ALL REQUESTED DIMENSIONS PASSED WITH 0 VIOLATIONS!\n";
    } catch (const std::exception& e) {
        std::cerr << "ERROR: " << e.what() << "\n";
        return 1;
    }
    return 0;
}
