-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S1.Recurrence.Residue.OEISA189733DenominatorConjecture

open D5.S1.Recurrence.Residue.OEISA189733DenominatorConjecture (triangle triangle_six)

private def curtzColumns : ℕ → (ℕ → ℚ) × (ℕ → ℚ) :=
  Nat.rec (motive := fun _ => (ℕ → ℚ) × (ℕ → ℚ))
    ((fun _ => 0), fun m => (-1) ^ m / (m + 1))
    (fun _ previous => (previous.2, fun m => previous.2 m + previous.1 (m + 1)))

private def curtzNumerator (n : ℕ) : ℤ := ((curtzColumns n).1 0).num

private theorem curtzColumns_eq (k m : ℕ) : (curtzColumns k).1 m = triangle m k := by
  induction k using Nat.twoStepInduction generalizing m with
  | zero => rw [triangle] <;> rfl
  | one => rw [triangle] <;> rfl
  | more k ih ihNext =>
    change (curtzColumns (k + 1)).1 m + (curtzColumns k).1 (m + 1) = triangle m (k + 2)
    rw [triangle, ihNext, ih]

private theorem num_of_den (q : ℚ) (d : ℕ) (a : ℤ) (hd : 0 < d)
    (hden : q.den = d) (hq : q = (a : ℚ) / (d : ℚ)) : q.num = a := by
  have hparts : (q.num : ℚ) / (q.den : ℚ) = q := by
    first
    | exact Rat.num_div_den q
    | exact?
  have hfrac : (q.num : ℚ) / (d : ℚ) = (a : ℚ) / (d : ℚ) := by
    calc
      (q.num : ℚ) / (d : ℚ) = q := by simpa only [hden] using hparts
      _ = (a : ℚ) / (d : ℚ) := hq
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  have hn : (q.num : ℚ) = (a : ℚ) := by
    calc
      (q.num : ℚ) = ((a : ℚ) / (d : ℚ)) * (d : ℚ) := (div_eq_iff hdq).mp hfrac
      _ = (a : ℚ) := by field_simp [hdq]
  exact_mod_cast hn

private theorem num_one_div (d : ℕ) (hd : 0 < d) : (1 / (d : ℚ)).num = 1 := by
  refine num_of_den _ d 1 hd ?_ ?_
  · simpa only [one_div] using Rat.inv_natCast_den_of_pos hd
  · norm_num

private theorem num_neg_one_div (d : ℕ) (hd : 0 < d) : (-(1 / (d : ℚ))).num = -1 := by
  refine num_of_den _ d (-1) hd ?_ ?_
  · rw [Rat.den_neg_eq_den]
    simpa only [one_div] using Rat.inv_natCast_den_of_pos hd
  · norm_num [neg_div]

theorem wishpool_solution : wishpool_target_prop := by
  change ∀ k : ℕ,
    (curtzNumerator (6 * k), curtzNumerator (6 * k + 1), curtzNumerator (6 * k + 2),
      curtzNumerator (6 * k + 3), curtzNumerator (6 * k + 4), curtzNumerator (6 * k + 5)) =
    (0, 1, 1, 1, 0, -1)
  intro k
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := triangle_six k
  have hn1 := num_one_div (3 * k + 1) (by omega)
  have hn2 := num_one_div (2 * k + 1) (by omega)
  have hn3 := num_one_div (3 * k + 2) (by omega)
  have hn5 := num_neg_one_div (6 * k + 6) (by omega)
  push_cast at hn1 hn2 hn3 hn5
  simp only [curtzNumerator, curtzColumns_eq, h0, h1, h2, h3, h4, h5, hn1, hn2, hn3, hn5] <;> rfl
