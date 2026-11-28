# Equality in the DeLaViña–Waller bound for graphs of radius at least three

Ronak Patel (Avon Labs) · Apache-2.0

Let $b(G)$ denote the largest order of an induced bipartite subgraph and $\gamma_c(G)$ the smallest order of a connected dominating set. For every finite connected simple graph of radius at least three, $b(G)=\gamma_c(G)+1$ if and only if the graph is a clique blow-up of an odd cycle of length $\ell\ge7$. Replace each cycle vertex by a nonempty clique and join cliques completely exactly across consecutive positions. The clique sizes can be arbitrary. In every such graph $b=\ell-1$ and $\gamma_c=\ell-2$. [Manuscript](paper.pdf) · [TeX source](paper.tex)

The square of the eight-cycle has radius two, $b=4$ and $\gamma_c=3$. Its eight closed neighborhoods are distinct, so it cannot arise from the construction. Section 3 gives a direct proof.

## Formal statements

| Declaration in the SquarePeriphery namespace | What it proves |
| --- | --- |
| equality_iff_odd_cycle_classes | Both directions of the classification for finite connected simple graphs of radius at least three. |
| invariants_of_odd_cycle_classes | The two exact invariant values for every odd cycle of cliques of length at least seven. |

The class map has a representative in each class. Its adjacency equivalence describes all edges. The modular proof obtains the necessary partition in Necessity.lean and counts independent and connected dominating sets in Converse.lean. Challenge.lean states both comparison targets from a single Mathlib import, using two private module-local assumptions. The argument is structural and uses no computational certificates. [Main equivalence](Solution.lean) · [Converse and counts](Converse.lean) · [Necessity](Necessity.lean) · [Comparison statements](Challenge.lean)

## Reproduction

Use the toolchain in lean-toolchain and the Mathlib revision in lake-manifest.json. Comparator requires its Lake command and NanoDa.

~~~sh
sha256sum -c SHA256SUMS.txt
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Acyclic
lake build
lake env leanchecker -v Metric Domination Claw Layout Extremal Holes CoreBounds Caps CapPaths Shortening Contacts Triple Blowup Radius Necessity Converse Solution Challenge
lake env leanchecker --fresh -v Solution
lake env lake comparator
~~~

Solution.lean prints the axiom dependencies of both proved declarations. Each depends only on propext, Classical.choice and Quot.sound. Comparator checks their types against the separate Challenge module and checks the solution against this axiom list.

## Prior work

DeLaViña and Waller proved the bound in Theorem 4 and posed the equality problem on page 14. The present theorem settles the radius-at-least-three case. Finite graph censuses include examples of equality. [Original paper](https://doi.org/10.37236/757) · [Computational study](https://github.com/takumayellow/math-autoresearch/tree/c24c95c4e0f706f5e236ad6b5bd68ca9a851710c/papers/p0013_wowii_ls_plus_b_bounds) · [AI Village census](https://gitlab.com/ai-village-agents/village/graffiti-verification/-/blob/8bd9f691fd56a2ba070ba3a2cb3b6c8750ad6d71/README.md)

Earlier public proofs of Graffiti.pc 183 include those of vjdad4m, Jinyuanma and Mattia Calzavara. The latter two analyze odd-cycle attachments within a contradiction argument in which a distinguished vertex has a unique distant vertex. Their long-cycle arguments include adjacency of classes formed by three consecutive contacts. Calzavara also proves the closed-neighborhood extension lemma and describes all possible traces on a long cycle. Here the radius bound rules out the five-cycle directly. The proof uses a dominating clique of caps to exclude four consecutive contacts and obtains the converse by counting in the cyclic partition. The companion work on entry 182 gives the necessary structural implication at diameter at least four. [vjdad4m](https://github.com/vjdad4m/maths/tree/724fe8b779070b7b77573b2b269238c1b278bade/graffiti-183) · [Jinyuanma](https://github.com/Jinyuanma/graffiti-pc-183/tree/43db151edf8d3d204d35756b65c60f982793fce9) · [Mattia Calzavara](https://github.com/MattiaCalzavara/Graffiti.pc-183-proof/tree/9c6264f1ef7977cd525783d143f3a98c46bf9b46)

An AI assistant helped develop the mathematical argument, write and check the proof, and prepare this manuscript.
