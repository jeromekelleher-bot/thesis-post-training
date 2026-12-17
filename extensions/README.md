# Extensions

Results that go beyond the thesis, as a standalone Lean project. It depends on Mathlib and not
on `../lean`.

Theorem 5.6 of the thesis sums ⌊(x+y)/(x+1)⌋ over the partitions of n, where y is the largest
part and x the second largest. Here it follows from a bijection, which applies to every class of
compositions with a suitable interpart restriction σ.

## Results

Apply the succession rule to a composition l, stop after j of the parts it inserts, and add up
what is left. As l and j vary, this gives every composition in the class except [n] exactly once.

| Result | Declaration |
|---|---|
| The bijection, with its inverse `unfill` | `fillEquiv` |
| It is onto for all n and m exactly when σ(x) ≤ σ(x+1) + 1 | `surjective_iff_dipsByOne` |
| With every inserted part kept, the map is the lexicographic successor (σ nondecreasing) | `fill_isSuccessor` |
| The rule writes 2C(n, m) - 1 parts in total, including the first composition | `sum_written` |
| The general form of Theorem 5.6 | `sum_written_pairs` |

For a class with C(n) members, 2C(n) = 1 + ∑ L(x, y), with x = 0 for a single part:

| Class | σ(x) | L(x, y) | Declaration |
|---|---|---|---|
| All partitions | x | ⌊(x+y)/(x+1)⌋ | `partitions_sum` |
| Distinct parts | x+1 | ⌊(√((2x+1)² + 8(x+y)) - (2x+1))/2⌋ | `distinct_sum` |
| Rogers–Ramanujan | x+2 | ⌊(√(x² + 4(x+y)) - x)/2⌋ | `rogersRamanujan_sum` |
| 2-Hickerson | 2x | ⌊log₂(⌊(x+y)/(x+1)⌋ + 1)⌋ | `hickerson_sum` |

`partitions_pred` is the form p(n) = 1 + ∑ ⌊(y-1)/(x+1)⌋. `table_sum` gives the general identity
for the restrictions in all thirteen rows of the Chapter 3 identity table.

The total 2C - 1 is particular to interpart restrictions. The ten partitions of 10 into odd
parts need 25 writes, not 19, because merging two odd parts leaves the class.

### The tree and terminal compositions

Call l the parent of every composition it gives. This makes the class a rooted tree with root
[n], in which l has μ(l) children, so ∑ μ(l) = C(n, m) - 1 counts its edges. The leaves are as
numerous as the terminal compositions of Definition 4.5, which answers the question left open
after Theorem 4.11 of how T relates to C.

| Result | Declaration |
|---|---|
| The class is a tree, and l has μ(l) children | `graph_isTree`, `card_children` |
| T(n, m) is the number of leaves | `T_eq_leaves` |
| T(n) counts the compositions with y ≤ σ(x+1) | `T_eq_card_last_two` |
| T(n, m) = C(n, m) - C(n-r-1, m) for σ(x) = rx + d | `T_affine` |

## Layout

- `Extensions/SuccessorBijection.lean`: the bijection and the general identities
- `Extensions/SuccessorSums.lean`: the closed forms for each class
- `Extensions/SuccessorTree.lean`: the tree
- `Extensions/TerminalCount.lean`: terminal compositions and leaves
- `Extensions/Background/`: definitions and lemmas copied from `../lean` at commit c2d415c on
  the branch `batch/thesis-continuation`, with the root namespace renamed. Each section names its
  source file. Later changes in `../lean` are not picked up.

## Build

```sh
cd extensions
lake exe cache get
lake build
lake env lean CheckExtensions.lean
```

The last command checks that only Lean's standard axioms are used.
