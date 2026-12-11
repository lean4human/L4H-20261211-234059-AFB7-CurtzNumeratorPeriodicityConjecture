import Mathlib

def wishpool_target_prop : Prop :=
  let columns : ℕ → (ℕ → ℚ) × (ℕ → ℚ) :=
    Nat.rec (motive := fun _ => (ℕ → ℚ) × (ℕ → ℚ))
      ((fun _ => 0), fun m => (-1) ^ m / (m + 1))
      (fun _ previous => (previous.2, fun m => previous.2 m + previous.1 (m + 1)))
  let numerator : ℕ → ℤ := fun n => ((columns n).1 0).num
  ∀ k : ℕ,
    (numerator (6 * k), numerator (6 * k + 1), numerator (6 * k + 2),
      numerator (6 * k + 3), numerator (6 * k + 4), numerator (6 * k + 5)) =
    (0, 1, 1, 1, 0, -1)
