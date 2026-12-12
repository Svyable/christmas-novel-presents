/-
  Present 4 — Garland parity. Core-only Lean 4.36, no imports.
  Mechanism (candidate novelty, unaudited): a two-color garland that
  alternates at every bulb is forced to flip after an odd number of
  steps, so an odd cycle can never close in two colors — parity is the
  obstruction certificate. Even cycles close exactly.
-/
namespace GarlandParity

def flipN : Nat → Bool → Bool
  | 0, b => b
  | n + 1, b => !(flipN n b)

theorem flipN_succ (n : Nat) (b : Bool) :
    flipN (n + 1) b = !(flipN n b) := rfl

theorem flipN_two (n : Nat) (b : Bool) :
    flipN (n + 2) b = flipN n b := by
  simp [flipN]

theorem flipN_even (k : Nat) (b : Bool) :
    flipN (2 * k) b = b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h, flipN_two, ih]

theorem flipN_odd (k : Nat) (b : Bool) :
    flipN (2 * k + 1) b = !b := by
  have h : 2 * k + 1 = 2 * k + 1 := rfl
  rw [show flipN (2 * k + 1) b = !(flipN (2 * k) b) from rfl,
    flipN_even]

/-- Any alternating two-coloring is forced: c i = flipN i (c 0). -/
theorem alternating_forced (c : Nat → Bool)
    (halt : ∀ i, c (i + 1) = !(c i)) :
    ∀ i, c i = flipN i (c 0) := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [halt i, ih]
    rfl

/-- Odd garland cannot close: after 2k+1 alternating bulbs the color
    is flipped, so it cannot match the starting bulb. -/
theorem odd_cycle_impossible (c : Nat → Bool) (k : Nat)
    (halt : ∀ i, c (i + 1) = !(c i)) :
    c (2 * k + 1) ≠ c 0 := by
  rw [alternating_forced c halt (2 * k + 1), flipN_odd]
  cases c 0 <;> simp

/-- Even garland closes exactly. -/
theorem even_cycle_closes (c : Nat → Bool) (k : Nat)
    (halt : ∀ i, c (i + 1) = !(c i)) :
    c (2 * k) = c 0 := by
  rw [alternating_forced c halt (2 * k), flipN_even]

-- Boundary / falsifier controls
example : flipN 25 true = false := by decide
example : flipN 26 true = true := by decide
example : ¬ (flipN 1 true = true) := by decide

end GarlandParity

#print axioms GarlandParity.flipN_even
#print axioms GarlandParity.flipN_odd
#print axioms GarlandParity.odd_cycle_impossible
#print axioms GarlandParity.even_cycle_closes
