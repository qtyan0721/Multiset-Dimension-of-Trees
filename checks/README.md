# Reproducing the checks

See the [paper](../MultisetTrees.pdf) and the [Japanese notes](../Notes_JA.md). All code here
uses the Python standard library or Lean's standard library. No network,
account, research service or external data is needed for the tests.

## Reproduction

Run from this folder. Use Python 3.12 or later with assertions enabled.
The checks in this folder were run with Python 3.12.16 and Lean 4.33.1
(commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6). The Lean file imports
only Std. The independent count reads binary.log and whole.log.

~~~sh
python binary.py 18 > binary.log
python subcubic.py 20 > whole.log
python independent.py > independent.log
python stress.py > stress.log
python certificates.py > examples.log
python coincident.py > coincident.log
python exact.py > exact.log
python brute.py > brute.log
lean -DautoImplicit=false TreeBinary.lean > lean.log
~~~

## What is checked

* binary.py builds a rooted binary solution. A nested tuple is a tree and
  the empty tuple is a leaf. Every vertex has an address given by the
  indices of children on the path from the root. The comparison in
  horizontal uses distances from common prefixes, independently of the
  layer divisibility. Inputs through nine vertices include all assignments
  of all spare bits. Larger inputs use the default assignment.
* subcubic.py takes a nonempty tree of maximum degree at most three in
  adjacency-list form on 0,...,n-1. Calling solve(G) returns a set of
  vertices, or None in the excluded family. Calling test(G) also checks
  the result. The bounded search at a triple uses the slots proved
  sufficient in Sections 4 and 5 of the paper. A changed last layer is tried separately.
  The code tests candidates by actual distances and can stop on an
  earlier success. It need not follow the same case order as the paper.
  Recursion depth, memory, and enumeration limits apply to this prototype.
* Test generation uses the unique centre or central edge and unordered
  multisets of rooted binary branches, with the height conditions for the
  centre. Every output is checked by breadth-first search from each mark.
  For the excluded family a separate test uses degrees and leaf depths.
* independent.py uses the dissymmetry identity for unrooted trees. With P
  the series for planted binary trees, R for vertex-rooted subcubic trees,
  and M2,M3 the unordered-pair and unordered-triple series, respectively,
  P=x(1+P+M2(P)), R=P+x M3(P), T=R+M2(P)-P^2. Marking a vertex or an
  unoriented edge counts one more object than marking an oriented edge
  after pairing noncentral objects along paths to the centre. No tree is
  constructed in this check.
* stress.py has a fixed seed. Its total includes repeated test inputs.
  certificates.py reads case103.txt with literal_eval, reproduces the bad
  choice of the earlier rule, then checks the repaired choice. It also
  tests the two central layer changes and the arbitrary-degree examples.
* coincident.py tests both parity choices for the overlapping levels in
  Section 5.2 on trees of orders 19 and 23.
* exact.py constructs the arms of Theorems C and D. Size is given by the
  proofs. The program verifies the matching upper bound on listed examples.
  brute.py independently checks 13 small optima by subset enumeration,
  Floyd-Warshall and base-(n+1) distance histograms. None denotes infinity.
* TreeBinary.lean contains 23 results including Centre.coincident. The dependent inductive type
  Perfect.Marked covers arbitrary height and arbitrary Boolean marks.
  Perfect.impossible proves the obstruction under the necessary local
  child comparison. No graph-to-profile correspondence or global Lean
  proof of the diameter conjecture is included. lean.log records the
  dependency audit of every theorem.

From the repository root run `sha256sum -c SHA256SUMS` before rerunning
the examples. Regenerating logs can change formatting or output order.

Research and code prepared with OpenAI Codex. The article awaits
independent review. The files here verify specific lemmas and examples.
