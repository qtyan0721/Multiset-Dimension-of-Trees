# Multiset dimension of subcubic trees and trees with perfect binary ends

**qtyan0721** · Research preprint v1 · 22 December 2026 · Awaiting independent review

[**Read the paper**](MultisetTrees.pdf) · [Download PDF](https://raw.githubusercontent.com/qtyan0721/Multiset-Dimension-of-Trees/main/MultisetTrees.pdf) · [日本語の解説と証明](Notes_JA.md) · [LaTeX source](MultisetTrees.tex) · [Reproduce the checks](checks/README.md)

How many landmarks distinguish the vertices of a tree when a vertex knows its distances to the landmarks but cannot tell which distance belongs to which landmark? Repeated distances count. The least possible number of landmarks is the multiset dimension.

## Main result

Theorem A addresses [Conjecture 2 of Hafidh et al.](https://arxiv.org/pdf/1908.05879#page=7) for all finite trees of maximum degree at most three. The manuscript gives a proof of the following classification.

* No resolving set exists precisely when three identical perfect binary trees are joined by their roots to a new central vertex, with one edge to each root. The first examples have 4, 10 and 22 vertices.
* For every other tree in this class, the construction uses at most $n-\operatorname{diam}(T)+1$ landmarks. This bound is sharp for infinitely many orders.

The proof separates vertices at the same depth by controlling layer counts modulo powers of two. The centre then allows depth to be recovered. Section 5.2 handles the overlap of levels $F-2$ and $2$ when $F=4$.

## Beyond maximum degree three

Theorem B gives a sufficient condition for the diameter bound at higher degrees. Theorems C and D determine exact dimensions for two families with perfect binary trees at their ends. For instance, under the spacing condition of Theorem D, $A$ arms at $P$ supports with end height $h$ give multiset dimension $A2^h-P$. The conjecture for unrestricted trees remains open in this work.

## Evidence and scope

The arguments in the paper do not depend on the computations. The accompanying implementation checks all 96,840 unlabelled subcubic trees of orders 1 through 20. It finds resolving sets within the bound for 96,838 trees. The remaining two have the excluded shape. An independent counting program checks the number of trees of each order.

[Lean 4.33.1](checks/TreeBinary.lean) verifies 23 supporting results. The [axiom audit](checks/lean.log) accompanies the source. The graph-theoretic construction and the full main theorem remain paper proofs. Independent mathematical review is welcome, especially for the three-branch construction in Section 5.

OpenAI Codex assisted with the mathematics, code, testing and writing. This repository is a public preprint. It has not been independently refereed or certified by Left to Solve.

## Citation and source

qtyan0721 (2026). *Multiset dimension of subcubic trees and trees with perfect binary ends*. Preprint v1. [GitHub repository](https://github.com/qtyan0721/Multiset-Dimension-of-Trees).

The paper credits earlier work and discussions in its references. The [original problem](https://lefttosolve.com/p/arxiv-1908.05879) concerns the full class of trees.

To rebuild the paper, run `pdflatex -halt-on-error MultisetTrees.tex` twice in the repository root with a full TeX Live installation. The figures are drawn in TikZ. To verify the files, run `sha256sum -c SHA256SUMS` in the root before regenerating logs or compiling.
