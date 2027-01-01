// Sizes of smallest infeasible subsets of shared diagonals, for a fixed base [0,n].
// Build with a C++17 compiler supporting __builtin_popcountll.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <utility>
#include <vector>

using namespace std;
using Mask = uint64_t;
using State = pair<Mask, int>;  // diagonal set and depth
constexpr int max_n = 10;
int index_of[max_n + 1][max_n + 1], n;

vector<State> triangulate(int a, int b) {
    if (a + 1 == b) return {{0, 0}};
    vector<State> states;
    Mask base = (a == 0 && b == n) ? 0 : Mask(1) << index_of[a][b];
    for (int j = a + 1; j < b; ++j) {
        auto left = triangulate(a, j), right = triangulate(j, b);
        for (auto [x, i] : left)
            for (auto [y, k] : right)
                states.emplace_back(base | x | y, 1 + max(i, k));
    }
    return states;
}

void scan(int h, const vector<State>& states) {
    vector<Mask> t;
    for (auto [m, depth] : states)
        if (depth <= h) t.push_back(m);
    const int N = int(t.size());
    if (!N) return;

    // A flip swaps exactly one diagonal.
    vector<vector<int>> adj(N);
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < i; ++j) {
            if (__builtin_popcountll(t[i] ^ t[j]) != 2) continue;
            adj[i].push_back(j);
            adj[j].push_back(i);
        }
    }

    // Index each possible set of protected diagonals by its incident states.
    unordered_map<Mask, vector<int>> face;
    for (int i = 0; i < N; ++i) {
        for (Mask sub = t[i]; sub; sub = (sub - 1) & t[i])
            face[sub].push_back(i);
        face[0].push_back(i);
    }
    vector<int> mark(N, -1), cc(N), queue;
    int epoch = 0;
    auto components = [&](Mask mask, const vector<int>& ids) {
        int parts = 0;
        ++epoch;
        for (int i : ids) {
            if (mark[i] == epoch) continue;
            mark[i] = epoch;
            cc[i] = parts;
            queue = {i};
            for (size_t p = 0; p < queue.size(); ++p) {
                for (int j : adj[queue[p]]) {
                    if (mark[j] == epoch || (t[j] & mask) != mask) continue;
                    mark[j] = epoch;
                    cc[j] = parts;
                    queue.push_back(j);
                }
            }
            ++parts;
        }
        return parts;
    };
    components(0, face.at(0));
    const auto global = cc;

    // State IDs in each face are increasing. Store only pairs i > j.
    auto slot = [](int i, int j) { return size_t(i) * (i - 1) / 2 + j; };
    constexpr uint8_t feasible = 255;
    vector<uint8_t> smallest(slot(N, 0), feasible);
    for (const auto& [mask, ids] : face) {
        if (!mask || ids.size() < 2 || components(mask, ids) == 1) continue;
        uint8_t d = __builtin_popcountll(mask);
        for (int i : ids) {
            for (int j : ids) {
                if (j == i) break;
                if (global[i] != global[j] || cc[i] == cc[j]) continue;
                auto& best = smallest[slot(i, j)];
                best = min(best, d);
            }
        }
    }

    // Distinct states with n-3 common diagonals are adjacent. An incompatible
    // subset therefore contains at most n-4 diagonals.
    array<int, max_n - 3> counts{};
    int shared = 0;
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < i; ++j) {
            if (global[i] != global[j] || !(t[i] & t[j])) continue;
            ++shared;
            int d = smallest[slot(i, j)];
            if (d == feasible) d = 0;
            assert(!d || d <= n - 4);
            ++counts.at(d);
        }
    }
    cout << n + 1 << ',' << h << ',' << N << ',' << shared;
    for (int c : counts) cout << ',' << c;
    cout << '\n';
}

int main() {
    cout << "vertices,cap,states,shared_reachable_pairs,all_together";
    for (int j = 1; j <= max_n - 4; ++j) cout << ",min" << j;
    cout << '\n';
    for (n = 2; n <= max_n; ++n) {
        int bits = 0;
        for (int i = 0; i <= n; ++i)
            for (int j = i + 2; j <= n; ++j)
                if (i != 0 || j != n) index_of[i][j] = bits++;
        assert(bits <= 64);
        auto states = triangulate(0, n);
        for (int h = 1; h < n; ++h) scan(h, states);
    }
}
