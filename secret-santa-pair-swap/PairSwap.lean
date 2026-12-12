/-
  Present 1 — Secret Santa pair-swap. Core-only Lean 4.36, no imports.
  Mechanism (candidate novelty, unaudited): pair consecutive givers
  (0,1), (2,3), ... and swap inside each pair. Nobody gifts themselves,
  the assignment is its own inverse, and every pair's labels sum to the
  same odd ledger line 4*(n/2)+1 — a fixed-point-free involution with a
  one-line audit. Falsifier: a fixed point would break ne_self.
-/
namespace PairSwap

def swapPair (n : Nat) : Nat := if n % 2 = 0 then n + 1 else n - 1

theorem swapPair_ne_self (n : Nat) : swapPair n ≠ n := by
  unfold swapPair; split <;> omega

theorem swapPair_involutive (n : Nat) : swapPair (swapPair n) = n := by
  unfold swapPair; split <;> split <;> omega

theorem pair_sum (n : Nat) : n + swapPair n = 4 * (n / 2) + 1 := by
  have h2 : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
  have hlt := Nat.mod_lt n (by decide : 0 < 2)
  unfold swapPair; split <;> omega

theorem swapPair_injective {a b : Nat} (h : swapPair a = swapPair b) :
    a = b := by
  have := congrArg swapPair h
  rwa [swapPair_involutive, swapPair_involutive] at this

theorem swapPair_surjective (y : Nat) : ∃ x, swapPair x = y :=
  ⟨swapPair y, swapPair_involutive y⟩

/-- No fixed-point-free failure hiding anywhere: every giver moves. -/
theorem no_self_gift : ¬ ∃ n, swapPair n = n :=
  fun ⟨n, h⟩ => swapPair_ne_self n h

-- Boundary controls
example : swapPair 0 = 1 := rfl
example : swapPair 1 = 0 := rfl
example : swapPair 24 = 25 ∧ swapPair 25 = 24 := ⟨rfl, rfl⟩

end PairSwap

#print axioms PairSwap.swapPair_ne_self
#print axioms PairSwap.swapPair_involutive
#print axioms PairSwap.pair_sum
#print axioms PairSwap.swapPair_injective
#print axioms PairSwap.swapPair_surjective
