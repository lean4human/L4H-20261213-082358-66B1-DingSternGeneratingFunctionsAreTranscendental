import Target
import FinishStern
import Growth

private theorem coefficientMap_eq :
    (Polynomial.aeval (PowerSeries.X : PowerSeries ℚ)).toRingHom =
      Polynomial.coeToPowerSeries.ringHom := by
  apply RingHom.ext
  intro a
  exact Polynomial.eval₂_C_X_eq_coe

theorem wishpool_solution : wishpool_target_prop := by
  change
    (∀ m : ℕ, 2 ≤ m → ∀ a : ℕ → ℕ,
      (a 0 = 0 ∧ a 1 = 1) →
      (∀ n, 1 ≤ n → a (2 * n) = a n ∧
        a (2 * n + 1) = a n + a (n + (if m ∣ a n then 0 else 1))) →
      ∀ p : Polynomial (Polynomial ℚ), p ≠ 0 →
        p.eval₂ (Polynomial.aeval (PowerSeries.X : PowerSeries ℚ)).toRingHom (sternSeries a) ≠ 0) ∧
    (∀ b : ℕ → ℕ, (b 0 = 0 ∧ b 1 = 1) →
      (∀ n, 1 ≤ n → b (2 * n) = b n ∧
        b (2 * n + 1) = b n + b (n + (1 - b n % 2))) →
      ∀ p : Polynomial (Polynomial ℚ), p ≠ 0 →
        p.eval₂ (Polynomial.aeval (PowerSeries.X : PowerSeries ℚ)).toRingHom (sternSeries b) ≠ 0) ∧
    (∀ s : ℕ → ℕ, (s 0 = 0 ∧ s 1 = 1) →
      (∀ n, 1 ≤ n → s (2 * n) = s n ∧
        s (2 * n + 1) = s n + 2 * s (n + s n % 2) + 1) →
      ∀ p : Polynomial (Polynomial ℚ), p ≠ 0 →
        p.eval₂ (Polynomial.aeval (PowerSeries.X : PowerSeries ℚ)).toRingHom (sternSeries s) ≠ 0)
  simp only [coefficientMap_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro m _ a h rec
    obtain ⟨bound, odd, even⟩ := indicator_stern_growth a m h.1 h.2 rec
    exact stern_transcendental bound even odd
  · intro b h rec
    obtain ⟨bound, odd, even⟩ := dual_indicator_stern_growth b h.1 h.2 rec
    exact stern_transcendental bound even odd
  · intro s h rec
    obtain ⟨bound, odd, even⟩ := tm_stern_growth s h.1 h.2 rec
    exact stern_transcendental bound even odd
