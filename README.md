# Clique Enlargements, Lemke Products, and the Two-Stage Barrier in Graham's Pebbling Conjecture

**Authors:** Peiwei Wu and Qian Peng (corresponding author: `qianpeng@student.unimelb.edu.au`)

**Preprint (Zenodo DOI):** [10.5281/zenodo.25066983](https://doi.org/10.5281/zenodo.25066983) (Concept DOI: [10.5281/zenodo.25066982](https://doi.org/10.5281/zenodo.25066982))

## Overview

Graham's pebbling conjecture (1989) asserts that for all finite connected graphs $G$ and $H$, the pebbling number of their Cartesian product satisfies $\pi(G \square H) \le \pi(G)\pi(H)$. This repository contains the manuscript and standalone exact-integer verification suite establishing four results:

1. **True-Twin Clique Enlargements and an Infinite Lemke $\times$ Lemke Family (Theorems 4.2 & 4.4, Corollary 4.5):**
   - For any finite connected graphs $G$ ($|V(G)| = m \ge 2$, $\pi(G) = p$) and $H$ ($|V(H)| = h$, $\pi(H) = q$), adding $k \ge 0$ true twins at arbitrary vertices of $G$ produces $G_k$ satisfying
     $$h(m + k) \le \pi(G_k \square H) \le h(k + p - 1) + p(q - 1) + 1.$$
   - Whenever $q > h$, Graham's inequality $\pi(G_k \square H) \le \pi(G_k)\pi(H)$ holds for all $k \ge \frac{(p-m)q + (p-1)(h-1)}{q - h}$ with **no two-pebbling assumption on either factor**.
   - Combining this with an exact all-$t$ formula $\pi_t(A_k) = 8t + k$ and exact two-pebbling defect $\delta(A_k) = 2$ for clique enlargements $A_k$ of the maximal order-eight Lemke graph (`GQjnd[`), together with the ten-vertex non-Class-$0$ Lemke graph $H$ ($\pi(H) = 11 > 10$, $\delta(H) \ge 2$), yields an explicit infinite family $A_k \square H$ ($k \ge 63$) in which **both factors fail the two-pebbling property** yet Graham's conjecture holds unconditionally.
2. **Sharp Factor-Two Barrier for Two-Stage Strategies (Theorem 3.1):**
   - Over all finite connected graphs $G$ and $H$, the worst-case ratio of the two-stage pebbling threshold $T(G, H)$ (allowing at most one switch between coordinates, in either order) to $\pi(G)\pi(H)$ has supremum exactly $2$, realized by explicit boards of mass $2n^2 - 4n + 3$ on $Q_d \square Q_d$ ($n = 2^d$) that are solvable in three stages along a single geodesic.
3. **Unconditional Dense and $2^{36}$-Board Antipodal Theorems Across All 253 Order-Eight Lemke Products (Theorems 5.2 & 5.3, Proposition 5.1):**
   - Every $64$-pebble configuration of support at least $56$ on any of the $253$ unordered products of the $22$ order-eight Lemke graphs reaches every root (certified via all $1{,}235{,}868$ labelled separating sets across the six minimal products, biconnected slide bounds, and $8{,}910$ explicit replays).
   - For every antipodal root-source pair at distance $6$ in any of the $253$ products, all $2^{36} = 68{,}719{,}476{,}736$ interior-singleton placements paired with complementary corner stock reach the root while defeating both two-stage coordinate orders.
   - Exact spanning-subgraph inclusion shows that exactly $8$ of the $22$ order-eight Lemke graphs contain $L_1$, so $\pi(L_1 \square L_1) = 64$ transports to exactly $36$ of the $253$ unordered products, leaving the other five minimal products open.
4. **Standalone Exact Verification:**
   - All finite certificates, including recertification of all $328$ published Lemke graphs of orders eight and nine ($\delta = 2$ throughout) and $79{,}138$ adversarial product checks, are verified offline in pure integer arithmetic by `verification/verify_pebbling.py`.

## Repository Contents

- `paper/main.tex` — Complete LaTeX source of the preprint.
- `paper/graham-pebbling-infinite-lemke-products-and-two-stage-barrier.pdf` — Compiled PDF (15 pages, built with Tectonic with zero warnings).
- `verification/verify_pebbling.py` — Standalone standard-library Python 3.8+ exact-integer verifier (zero `assert` statements; explicit `RuntimeError` guards).
- `CITATION.cff`, `.zenodo.json`, `LICENSE` — Citation, archival metadata, and dual license (CC-BY-4.0 for manuscript / MIT for code).

## Reproducing Verification & Manuscript

```sh
# Run the complete exact-integer verification suite (byte-identical under both flags)
python3 -I -B verification/verify_pebbling.py
python3 -O -I -B verification/verify_pebbling.py

# Optional independent path-transversal cut crosscheck
python3 -I -B verification/verify_pebbling.py --crosscheck-cuts

# Compile the manuscript PDF
cd paper && tectonic main.tex
```

## Author Contributions and Use of AI

Peiwei Wu and Qian Peng conceived the research program, posed the questions, directed the proof strategy, and take responsibility for the content of the paper. AI assistants (Codex and Antigravity) contributed to proof exploration, verification scripting, and manuscript drafting.
