/-
  Present 3 — Ornament moment. Core-only Lean 4.36, no imports.
  Mechanism (candidate novelty, unaudited): a tree branch balances iff
  its signed moment Σ pos*weight = 0. Mirroring negates the moment;
  shifting the whole tree changes the moment by exactly t * totalWeight,
  so a balanced tree stays balanced under every shift iff its total
  weight is zero — balance is a charge, location is the price.
-/
namespace OrnamentMoment

structure Ornament where
  pos : Int
  weight : Int
deriving DecidableEq

def moment : List Ornament → Int
  | [] => 0
  | o :: os => o.pos * o.weight + moment os

def totalWeight : List Ornament → Int
  | [] => 0
  | o :: os => o.weight + totalWeight os

def Balanced (os : List Ornament) : Prop := moment os = 0

def mirror : List Ornament → List Ornament
  | [] => []
  | o :: os => ⟨-o.pos, o.weight⟩ :: mirror os

def shift (t : Int) : List Ornament → List Ornament
  | [] => []
  | o :: os => ⟨o.pos + t, o.weight⟩ :: shift t os

theorem moment_mirror (os : List Ornament) :
    moment (mirror os) = - moment os := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    simp only [mirror, moment, ih, Int.neg_mul]
    omega

theorem balanced_mirror {os : List Ornament} (h : Balanced os) :
    Balanced (mirror os) := by
  unfold Balanced at *
  rw [moment_mirror, h]
  rfl

theorem totalWeight_shift (t : Int) (os : List Ornament) :
    totalWeight (shift t os) = totalWeight os := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    simp only [shift, totalWeight, ih]

/-- Exact shift price: moment moves by t * totalWeight, nothing hidden. -/
theorem moment_shift (t : Int) (os : List Ornament) :
    moment (shift t os) = moment os + t * totalWeight os := by
  induction os with
  | nil => simp [shift, moment, totalWeight]
  | cons o os ih =>
    simp only [shift, moment, totalWeight, ih, Int.add_mul, Int.mul_add]
    omega

/-- Balanced before and after a nonzero shift forces zero total weight. -/
theorem shift_balance_forces_zero_weight {os : List Ornament} {t : Int}
    (ht : t ≠ 0) (h0 : Balanced os) (h1 : Balanced (shift t os)) :
    totalWeight os = 0 := by
  unfold Balanced at h0 h1
  rw [moment_shift, h0] at h1
  simp at h1
  exact (Int.mul_eq_zero.mp h1).resolve_left ht

/-- Two equal ornaments opposite the trunk cancel exactly. -/
theorem opposite_pair_balanced (p w : Int) :
    Balanced [⟨p, w⟩, ⟨-p, w⟩] := by
  show p * w + (-p * w + 0) = 0
  rw [Int.neg_mul]
  omega

/-- Falsifier: one ornament off-trunk with positive weight never balances. -/
theorem single_off_trunk_not_balanced {p w : Int}
    (hp : 0 < p) (hw : 0 < w) : ¬ Balanced [⟨p, w⟩] := by
  show ¬ (p * w + 0 = 0)
  have hpos : 0 < p * w := Int.mul_pos hp hw
  omega

-- Boundary controls
example : Balanced [⟨0, 5⟩] := by unfold Balanced moment; rfl
example : moment [⟨2, 3⟩, ⟨-1, 6⟩] = 0 := by decide

end OrnamentMoment

#print axioms OrnamentMoment.moment_mirror
#print axioms OrnamentMoment.moment_shift
#print axioms OrnamentMoment.shift_balance_forces_zero_weight
#print axioms OrnamentMoment.single_off_trunk_not_balanced
