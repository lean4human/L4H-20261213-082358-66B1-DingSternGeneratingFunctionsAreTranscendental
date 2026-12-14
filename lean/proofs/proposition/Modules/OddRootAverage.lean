import ConvergentSeries

open scoped BigOperators Polynomial

noncomputable section

def sternSeries (u : ℕ → ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (u n : ℚ)

def sternValue (u : ℕ → ℕ) (z : ℂ) : ℂ :=
  ∑' n, (u n : ℂ) * z ^ n

theorem stern_abs_summable {u : ℕ → ℕ} (hu : ∀ n, u n ≤ n ^ 2) {z : ℂ}
    (hz : ‖z‖ < 1) : Summable (fun n => ‖(u n : ℂ) * z ^ n‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (f := fun n : ℕ => (n : ℝ) ^ 2 * ‖z‖ ^ n)
  · intro n
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    gcongr
    exact_mod_cast hu n
  · apply summable_pow_mul_geometric_of_norm_lt_one
    simpa [abs_of_nonneg (norm_nonneg z)] using hz

theorem stern_at_point {u : ℕ → ℕ} (hu : ∀ n, u n ≤ n ^ 2)
    {p : Polynomial (Polynomial ℚ)}
    (hp : p.eval₂ Polynomial.coeToPowerSeries.ringHom (sternSeries u) = 0)
    {z : ℂ} (hz : ‖z‖ < 1) :
    p.eval₂ (Polynomial.eval₂RingHom (Rat.castHom ℂ) z) (sternValue u z) = 0 := by
  have hf : sternSeries u ∈ sternConvergent z := by
    change Summable (fun n => ‖sternEvalTerm z (sternSeries u) n‖)
    simpa [sternEvalTerm, sternSeries] using stern_abs_summable hu hz
  simpa [sternEvaluate, sternEvalTerm, sternSeries, sternValue] using
    sternEvaluate_algebraic_relation z (sternSeries u) hf p hp

private theorem stern_iterated_double {u : ℕ → ℕ} (hu : ∀ n, u (2 * n) = u n)
    (k n : ℕ) : u (2 ^ k * n) = u n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, hu, ih]

private theorem root_filter {q : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω q) (n : ℕ) :
    (∑ j ∈ Finset.range q, ω ^ (j * n)) = if q ∣ n then (q : ℂ) else 0 := by
  simp_rw [Nat.mul_comm _ n, pow_mul]
  split_ifs with hd
  · simp [(hω.pow_eq_one_iff_dvd n).mpr hd]
  · have hnot : ω ^ n ≠ 1 := fun h => hd ((hω.pow_eq_one_iff_dvd n).mp h)
    have hpow : (ω ^ n) ^ q = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    have h := geom_sum_mul (ω ^ n) q
    rw [hpow, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hnot)

private theorem unit_norm_of_power_eq_one {ζ : ℂ} {k : ℕ} (h : ζ ^ k = 1) (hk : k ≠ 0) :
    ‖ζ‖ = 1 := by
  have hnorm : ‖ζ‖ ^ k = (1 : ℝ) ^ k := by rw [← norm_pow, h, norm_one, one_pow]
  exact (pow_left_inj₀ (norm_nonneg ζ) zero_le_one hk).mp hnorm

/-- Filter a series over the (q) rotations (alphaomega^j).
For the odd roots of order (2q), this selects the series at (-z^q). -/
theorem stern_odd_root_average {u : ℕ → ℕ} (hupper : ∀ n, u n ≤ n ^ 2)
    (hdouble : ∀ n, u (2 * n) = u n) (k : ℕ)
    {α ω z : ℂ} (hα : α ^ (2 ^ k) = -1) (hω : IsPrimitiveRoot ω (2 ^ k))
    (hz : ‖z‖ < 1) :
    (∑ j ∈ Finset.range (2 ^ k), sternValue u (α * ω ^ j * z)) =
      (2 ^ k : ℕ) * sternValue u (-z ^ (2 ^ k)) := by
  let q : ℕ := 2 ^ k
  have hq : q ≠ 0 := by positivity
  have hαunit : ‖α‖ = 1 := by
    apply unit_norm_of_power_eq_one (k := q * 2) _ (by positivity)
    rw [pow_mul, hα]
    norm_num
  have hωunit : ‖ω‖ = 1 := unit_norm_of_power_eq_one hω.pow_eq_one hq
  unfold sternValue
  change (∑ j ∈ Finset.range q, ∑' n, (u n : ℂ) * (α * ω ^ j * z) ^ n) =
    (q : ℂ) * ∑' n, (u n : ℂ) * (-z ^ q) ^ n
  have hsum (j : ℕ) (_ : j ∈ Finset.range q) :
      Summable (fun n => (u n : ℂ) * (α * ω ^ j * z) ^ n) :=
    (stern_abs_summable hupper (by simpa [norm_mul, norm_pow, hαunit, hωunit] using hz)).of_norm
  rw [← Summable.tsum_finsetSum hsum]
  let filtered : ℕ → ℂ := fun n =>
    if q ∣ n then (u n : ℂ) * (α * z) ^ n * (q : ℂ) else 0
  have hterm (n : ℕ) :
      (∑ j ∈ Finset.range q, (u n : ℂ) * (α * ω ^ j * z) ^ n) = filtered n := by
    calc
      _ = ∑ j ∈ Finset.range q, ((u n : ℂ) * (α * z) ^ n) * ω ^ (j * n) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_pow, mul_pow, pow_mul, mul_pow]
        ring
      _ = _ := by
        have hω' : IsPrimitiveRoot ω q := hω
        rw [← Finset.mul_sum, root_filter hω']
        by_cases h : q ∣ n <;> simp [filtered, h]
  simp_rw [hterm]
  have hshift : Function.Injective (fun n : ℕ => q * n) := fun a b h =>
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq) h
  have hsp : Function.support filtered ⊆ Set.range (fun n : ℕ => q * n) := by
    intro n hn
    have hdiv : q ∣ n := by by_contra h; exact hn (by simp [filtered, h])
    obtain ⟨m, hm⟩ := hdiv
    exact ⟨m, hm.symm⟩
  rw [← hshift.tsum_eq hsp, ← tsum_mul_left]
  congr 1
  funext n
  have hdouble' : u (q * n) = u n := stern_iterated_double hdouble k n
  have hα' : α ^ q = -1 := hα
  simp only [filtered, dvd_mul_right, ite_true, hdouble']
  rw [pow_mul, mul_pow, hα', neg_one_mul]
  ring
