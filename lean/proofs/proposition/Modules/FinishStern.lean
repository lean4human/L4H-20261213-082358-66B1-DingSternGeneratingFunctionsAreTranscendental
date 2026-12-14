import RadialBound

open Filter
open scoped BigOperators Polynomial Topology

noncomputable section

private theorem stern_even_average {u : ℕ → ℕ} (hupper : ∀ n, u n ≤ n ^ 2)
    (hdouble : ∀ n, u (2 * n) = u n) {z : ℂ} (hz : ‖z‖ < 1) :
    sternValue u z + sternValue u (-z) = 2 * sternValue u (z ^ 2) := by
  have hpos := (stern_abs_summable hupper hz).of_norm
  have hneg := (stern_abs_summable hupper (z := -z) (by simpa using hz)).of_norm
  let f : ℕ → ℂ := fun n => (u n : ℂ) * z ^ n + (u n : ℂ) * (-z) ^ n
  have hf : Summable f := hpos.add hneg
  have hinjEven : Function.Injective (fun k : ℕ => 2 * k) := by
    intro a b h
    change 2 * a = 2 * b at h
    omega
  have hinjOdd : Function.Injective (fun k : ℕ => 2 * k + 1) := by
    intro a b h
    change 2 * a + 1 = 2 * b + 1 at h
    omega
  have hsum := tsum_even_add_odd (hf.comp_injective hinjEven) (hf.comp_injective hinjOdd)
  have heven (k : ℕ) : f (2 * k) = 2 * ((u k : ℂ) * (z ^ 2) ^ k) := by
    dsimp [f]
    rw [hdouble, pow_mul, pow_mul, neg_sq]
    ring
  have hodd (k : ℕ) : f (2 * k + 1) = 0 := by
    dsimp [f]
    rw [pow_succ (-z), pow_mul (-z), neg_sq, pow_succ z, pow_mul z]
    ring
  simp_rw [heven, hodd, tsum_zero, add_zero, tsum_mul_left] at hsum
  unfold sternValue
  exact (hpos.tsum_add hneg).symm.trans hsum.symm

private theorem sum_pairs (u : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ Finset.range (2 * n), u i) =
      ∑ i ∈ Finset.range n, (u (2 * i) + u (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    omega

private theorem coefficient_sums {u : ℕ → ℕ} (hdouble : ∀ n, u (2 * n) = u n)
    (hodd : ∀ n, u n + 1 ≤ u (2 * n + 1)) (e : ℕ) :
    e * 2 ^ e ≤ 2 * ∑ i ∈ Finset.range (2 ^ e), u i := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ']
    have step : 2 * (∑ i ∈ Finset.range (2 ^ e), u i) + 2 ^ e ≤
        ∑ i ∈ Finset.range (2 * 2 ^ e), u i := by
      rw [sum_pairs]
      simp_rw [hdouble]
      calc
        _ = ∑ i ∈ Finset.range (2 ^ e), (2 * u i + 1) := by
          simp [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum fun i _ => by have := hodd i; omega
    nlinarith [ih, step]

private def radialSeries (u : ℕ → ℕ) (e : ℕ) : ℝ :=
  ∑' n, (u n : ℝ) * (sternRadius e) ^ n

private theorem radialSeries_eq (u : ℕ → ℕ) (e : ℕ) :
    (radialSeries u e : ℂ) = sternValue u (sternRadius e) := by
  rw [radialSeries, Complex.ofReal_tsum]
  simp [sternValue]

private theorem radialSeries_nonneg (u : ℕ → ℕ) (e : ℕ) : 0 ≤ radialSeries u e :=
  tsum_nonneg fun n => mul_nonneg (by positivity) (pow_nonneg (sternRadius_pos _).le _)

private theorem radialSeries_lower {u : ℕ → ℕ}
    (hupper : ∀ n, u n ≤ n ^ 2) (hdouble : ∀ n, u (2 * n) = u n)
    (hodd : ∀ n, u n + 1 ≤ u (2 * n + 1)) (e : ℕ) :
    (e : ℝ) * ((2 : ℝ) ^ e) * Real.exp (-1) ≤ 2 * radialSeries u e := by
  have hs : Summable (fun n => (u n : ℝ) * sternRadius e ^ n) := by
    apply Summable.of_nonneg_of_le
      (f := fun n : ℕ => (n : ℝ) ^ 2 * sternRadius e ^ n)
    · intro n
      exact mul_nonneg (by positivity) (pow_nonneg (sternRadius_pos _).le _)
    · intro n
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hupper n)
        (pow_nonneg (sternRadius_pos _).le _)
    · apply summable_pow_mul_geometric_of_norm_lt_one
      simpa [abs_of_pos (sternRadius_pos _)] using sternRadius_lt_one e
  have hconstant (n : ℕ) (hn : n ∈ Finset.range (2 ^ e)) :
      Real.exp (-1) ≤ sternRadius e ^ n := by
    rw [sternRadius, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hn' : (n : ℝ) ≤ (2 : ℝ) ^ e := by
      exact_mod_cast (Finset.mem_range.mp hn).le
    have hden : 0 < (2 : ℝ) ^ e := by positivity
    have hm := mul_le_mul_of_nonneg_right hn' (inv_nonneg.mpr hden.le)
    rw [mul_inv_cancel₀ hden.ne'] at hm
    linarith only [hm]
  have hlower : (∑ n ∈ Finset.range (2 ^ e), (u n : ℝ)) * Real.exp (-1) ≤ radialSeries u e := by
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left (hconstant n hn)
      (by positivity))).trans (hs.sum_le_tsum _ fun _ _ => by positivity [sternRadius_pos e])
  have hcount : (e : ℝ) * ((2 : ℝ) ^ e) ≤ 2 * ∑ n ∈ Finset.range (2 ^ e), (u n : ℝ) := by
    exact_mod_cast coefficient_sums hdouble hodd e
  nlinarith only [hlower, mul_le_mul_of_nonneg_right hcount (Real.exp_pos (-1)).le]

theorem stern_transcendental {u : ℕ → ℕ} (hupper : ∀ n, u n ≤ n ^ 2)
    (hdouble : ∀ n, u (2 * n) = u n)
    (hodd : ∀ n, u n + 1 ≤ u (2 * n + 1))
    (p : Polynomial (Polynomial ℚ)) (hp : p ≠ 0) :
    p.eval₂ Polynomial.coeToPowerSeries.ringHom (sternSeries u) ≠ 0 := by
  intro ha
  obtain ⟨C, hC⟩ := stern_bounded_negative hupper hdouble hp ha
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  let D := max C 0
  have hD : 0 ≤ D := le_max_right _ _
  have step (e : ℕ) (he : N ≤ e) : radialSeries u (e + 1) ≤ 2 * radialSeries u e + D := by
    have hz : ‖(sternRadius (e + 1) : ℂ)‖ < 1 := by
      simpa [abs_of_pos (sternRadius_pos _)] using sternRadius_lt_one (e + 1)
    have hpow : (sternRadius (e + 1) : ℂ) ^ 2 = (sternRadius e : ℂ) := by
      exact_mod_cast (show sternRadius (e + 1) ^ 2 = sternRadius e from sternRadius_pow e 1)
    have h := stern_even_average hupper hdouble hz
    rw [hpow, ← radialSeries_eq, ← radialSeries_eq] at h
    have hre := congrArg Complex.re h
    simp at hre
    have hbound : |(sternValue u (-(sternRadius (e + 1) : ℂ))).re| ≤ D :=
      (Complex.abs_re_le_norm _).trans ((hN (e + 1) (by omega)).trans (le_max_left C 0))
    linarith [neg_abs_le (sternValue u (-(sternRadius (e + 1) : ℂ))).re]
  let M := radialSeries u N + D
  have hm : 0 ≤ M := add_nonneg (radialSeries_nonneg _ _) hD
  have upper (k : ℕ) : radialSeries u (N + k) + D ≤ (2 : ℝ) ^ k * M := by
    induction k with
    | zero => simp [M]
    | succ k ih =>
      have he := step (N + k) (by omega)
      rw [show N + (k + 1) = N + k + 1 by omega, pow_succ]
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 * M) / Real.exp (-1))
  have hdgt : ((k : ℝ) * Real.exp (-1)) > 2 * M :=
    (div_lt_iff₀ (Real.exp_pos _)).mp hk
  have hl := radialSeries_lower hupper hdouble hodd (N + k)
  have hu := upper k
  have hpower : (2 : ℝ) ^ k ≤ 2 ^ (N + k) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hr := mul_le_mul_of_nonneg_right hpower hm
  have hcoef : (k : ℝ) ≤ (N + k : ℕ) := by exact_mod_cast Nat.le_add_left k N
  have hbig := mul_lt_mul_of_pos_right hdgt
    (show (0 : ℝ) < 2 ^ (N + k) by positivity)
  have hc := mul_le_mul_of_nonneg_right hcoef
    (show (0 : ℝ) ≤ 2 ^ (N + k) * Real.exp (-1) by positivity)
  nlinarith only [hu, hl, hr, hbig, hc, hD]
