/-
  Present 2 — Ribbon deficit. Core-only Lean 4.36, no imports.
  Mechanism (candidate novelty, unaudited): wrapping is a budget ledger.
  If every ribbon is at most r long, k ribbons cover at most k*r total;
  a present needing L > k*r is unwrappable no matter the arrangement —
  the deficit L - k*r is an exact obstruction certificate, not a search.
-/
namespace RibbonDeficit

def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs

theorem total_le_length_mul (l : List Nat) (r : Nat)
    (h : ∀ x ∈ l, x ≤ r) : total l ≤ l.length * r := by
  induction l with
  | nil => simp [total]
  | cons x xs ih =>
    have hx : x ≤ r := h x (by simp)
    have hxs : total xs ≤ xs.length * r :=
      ih (fun y hy => h y (by simp [hy]))
    simp only [total, List.length_cons, Nat.succ_mul]
    omega

/-- Covering lower bound: need L, ribbons ≤ r ⇒ L ≤ k*r. -/
theorem cover_lower (l : List Nat) (r L : Nat)
    (h : ∀ x ∈ l, x ≤ r) (hcover : L ≤ total l) :
    L ≤ l.length * r :=
  Nat.le_trans hcover (total_le_length_mul l r h)

/-- Deficit obstruction: k*r < L kills every arrangement at once. -/
theorem deficit_obstruction (l : List Nat) (r L : Nat)
    (h : ∀ x ∈ l, x ≤ r) (hdef : l.length * r < L) :
    total l < L :=
  Nat.lt_of_le_of_lt (total_le_length_mul l r h) hdef

theorem total_replicate (k r : Nat) :
    total (List.replicate k r) = k * r := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    simp only [List.replicate_succ, total, ih, Nat.succ_mul]
    omega

/-- Sharpness: k ribbons of exactly r meet the bound with equality. -/
theorem sharp (k r : Nat) :
    total (List.replicate k r) = (List.replicate k r).length * r := by
  rw [total_replicate, List.length_replicate]

-- Falsifier / boundary controls
example : total [3, 4, 5] = 12 := rfl
example : ¬ (13 ≤ total [3, 4, 5]) := by decide
example : total (List.replicate 4 6) = 24 := by decide

end RibbonDeficit

#print axioms RibbonDeficit.total_le_length_mul
#print axioms RibbonDeficit.cover_lower
#print axioms RibbonDeficit.deficit_obstruction
#print axioms RibbonDeficit.sharp
