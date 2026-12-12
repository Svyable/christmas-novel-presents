# Novel presents under the tree 🎄

Four Christmas Lean gifts for Sven — Dec 12, 2026. Each is a small
**candidate-novel mechanism** (novelty unaudited, no flagship claimed)
with a PURE finite Lean core: core-only Lean v4.36.0, no Mathlib,
`-DwarningAsError=true` exit 0, zero sorry, axioms ⊆ {propext, Quot.sound}.

| Present | Mechanism | Certified core | Falsifier |
|---|---|---|---|
| 🎁 Secret Santa pair-swap | swap inside consecutive pairs | no self-gift, involution, pair sum `4*(n/2)+1`, injective+surjective | a fixed point |
| 🎀 Ribbon deficit | wrapping as budget ledger | `total ≤ k*r`, deficit `k*r < L` obstructs every arrangement, sharp | covering 13 with ribbons 3+4+5 |
| 🔴 Ornament moment | balance = signed moment charge | mirror negates, shift price `t*totalWeight`, balanced shift ⇒ zero weight | one off-trunk ornament |
| 💡 Garland parity | alternating two-color forced flip | even cycle closes, odd cycle impossible | 25-bulb garland closing |

Labels exact: **PURE finite Lean cores · candidate mechanisms ·
novelty unaudited · computational checker · no flagship theorem.**

QA: `check_presents.py` PASS under `python3` and `python3 -O`
(positive / falsifier / boundary controls, explicit guards).

Next flips: pair-swap → derangement counting; ribbon → interval-cover
geometry; ornament → tree centroid; garland → odd-cycle graph coloring.
