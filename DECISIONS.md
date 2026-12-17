# Decisions for the thesis author

| Source | Reading used in the formalization | Input requested |
|---|---|---|
| Chapter 4, RuleGen array counts, pp. 91–92 | The two seed assignments are setup under the approved listing model. Count every subsequent indexed access, including reads of the seed and writes that repeat a cell value. Allocation and observing the live prefix at a visit are outside the source cost model. | Review the formal cost statements together with the setup-inclusive write total. |
| Chapter 4, RuleGen proof and read-count proof | The final sentence of the correctness proof refers to elements of the set rather than its cardinality. The read-count proof's final display drops the argument m. A singleton composition of total n must be [n]. | Confirm the two notation corrections for the errata. |
| Chapter 4, two-part minimum and terminal recurrence | Use M(n,m). At n = 2 and m = 1 with unrestricted compositions, M(1,1) is [1]. Apply the recurrence's displayed base case first. The base proof covers three or more parts by bounding the sum of the first three. | Review the typo and proof clarification together. |
| Chapter 4, prose following the terminal recurrence | Chapter 5 assigns p(n) − p(n−2) to the terminal partitions. At n = 3 the terminal count is 2 and the nonterminal count is 1. The unrestricted half-terminal claim requires n ≥ 2. A terminal composition can also produce a two-part successor suffix. | Confirm the forward-reference correction and qualifications. |
| Chapter 3 identity table | Count the two signed repairs over integers and keep bounded checks distinct from universal identities. The odd-no-repeat row has a blank proof cell. | Review the Göllnitz signed repair and the missing proof attribution with the other table annotations. |
