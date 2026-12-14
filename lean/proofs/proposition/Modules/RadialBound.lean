import OddRootAverage

open Filter
open scoped BigOperators Polynomial Topology NNReal

noncomputable section

def sternRadius (e : ℕ) : ℝ := Real.exp (-((2 : ℝ) ^ e)⁻¹)

theorem sternRadius_pos (e : ℕ) : 0 < sternRadius e := Real.exp_pos _

theorem sternRadius_lt_one (e : ℕ) : sternRadius e < 1 := by
  rw [sternRadius, Real.exp_lt_one_iff]
  exact neg_lt_zero.mpr (inv_pos.mpr (by positivity))

theorem sternRadius_pow (e k : ℕ) : sternRadius (e + k) ^ (2 ^ k : ℕ) = sternRadius e := by
  rw [sternRadius, sternRadius, ← Real.exp_nat_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  congr 1
  have he : (2 : ℝ) ^ e ≠ 0 := by positivity
  have hk : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp

theorem sternRadius_tendsto : Tendsto sternRadius atTop (𝓝 1) := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).inv_tendsto_atTop.neg
  change Tendsto (fun e : ℕ => Real.exp (-((2 : ℝ) ^ e)⁻¹)) atTop (𝓝 1)
  simp only [neg_zero] at h
  have he : ContinuousAt Real.exp 0 := Real.continuous_exp.continuousAt
  simpa [Function.comp_def] using he.tendsto.comp h

private theorem adequate_dyadic_order (p : ℂ[X]) (hp : p ≠ 0) :
    ∃ k : ℕ, ∀ ζ : ℂ, ζ ^ (2 ^ k : ℕ) = -1 → p.eval ζ ≠ 0 := by
  classical
  let k := p.roots.toFinset.sup orderOf
  refine ⟨k, fun ζ hζ hroot => ?_⟩
  have hmem : ζ ∈ p.roots.toFinset := by
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hroot)
  have hle : orderOf ζ ≤ k := Finset.le_sup hmem
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have horder : orderOf ζ = 2 ^ (k + 1) := by
    apply orderOf_eq_prime_pow
    · rw [hζ]
      norm_num
    · rw [pow_succ, pow_mul, hζ]
      norm_num
  have hlt : k < 2 ^ (k + 1) :=
    (Nat.lt_succ_self k).trans (Nat.lt_pow_self (by decide : 1 < 2))
  rw [horder] at hle
  exact hlt.not_ge hle

private theorem norm_one_of_odd_root {ζ : ℂ} {q : ℕ} (hq : 0 < q)
    (h : ζ ^ q = -1) : ‖ζ‖ = 1 := by
  have hnorm : ‖ζ‖ ^ q = (1 : ℝ) ^ q := by rw [← norm_pow, h, norm_neg, norm_one, one_pow]
  exact (pow_left_inj₀ (norm_nonneg ζ) zero_le_one hq.ne').mp hnorm

private theorem bounded_radial_root {u : ℕ → ℕ} (hupper : ∀ n, u n ≤ n ^ 2)
    {p : Polynomial (Polynomial ℚ)}
    (hp : p.eval₂ Polynomial.coeToPowerSeries.ringHom (sternSeries u) = 0)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hlead : p.leadingCoeff.eval₂ (Rat.castHom ℂ) ζ ≠ 0) :
    ∃ C : ℝ, ∀ᶠ e in atTop, ‖sternValue u (ζ * sternRadius e)‖ ≤ C := by
  let z : ℕ → ℂ := fun e => ζ * sternRadius e
  let pAt : ℕ → ℂ[X] := fun e => p.map (Polynomial.eval₂RingHom (Rat.castHom ℂ) (z e))
  have hnorm (e : ℕ) : ‖z e‖ < 1 := by
    simpa [z, norm_mul, hζ, abs_of_pos (sternRadius_pos e)] using sternRadius_lt_one e
  have hroot (e : ℕ) : (pAt e).IsRoot (sternValue u (z e)) := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map]
    exact stern_at_point hupper hp (hnorm e)
  have hzlim : Tendsto z atTop (𝓝 ζ) := by
    have hr : Tendsto (fun e => (sternRadius e : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp sternRadius_tendsto
    simpa [z] using tendsto_const_nhds.mul hr (f := fun _ : ℕ => ζ)
  have hlim (a : ℚ[X]) :
      Tendsto (fun e => ‖a.eval₂ (Rat.castHom ℂ) (z e)‖₊)
        atTop (𝓝 ‖a.eval₂ (Rat.castHom ℂ) ζ‖₊) := by
    simp_rw [← Polynomial.eval_map]
    exact ((a.map (Rat.castHom ℂ)).continuous.continuousAt.tendsto.comp hzlim).nnnorm
  let d := ‖p.leadingCoeff.eval₂ (Rat.castHom ℂ) ζ‖₊ / 2
  have hd : 0 < d := by simp [d, hlead]
  have hleadLB : ∀ᶠ e in atTop, d < ‖p.leadingCoeff.eval₂ (Rat.castHom ℂ) (z e)‖₊ := by
    apply (hlim _).eventually_const_lt
    exact NNReal.half_lt_self (by simp [hlead])
  let B : ℝ≥0 := (Finset.range p.natDegree).sup fun i => ‖(p.coeff i).eval₂ (Rat.castHom ℂ) ζ‖₊ + 1
  have hcoeffUB : ∀ᶠ e in atTop, ∀ i ∈ Finset.range p.natDegree,
      ‖(p.coeff i).eval₂ (Rat.castHom ℂ) (z e)‖₊ ≤ B := by
    apply (Filter.eventually_all_finite (Finset.range p.natDegree).finite_toSet).mpr
    intro i hi
    have hB : ‖(p.coeff i).eval₂ (Rat.castHom ℂ) ζ‖₊ + 1 ≤ B :=
      Finset.le_sup (f := fun j => ‖(p.coeff j).eval₂ (Rat.castHom ℂ) ζ‖₊ + 1) hi
    filter_upwards [(hlim (p.coeff i)).eventually_lt_const (by exact lt_add_of_pos_right _ zero_lt_one :
      ‖(p.coeff i).eval₂ (Rat.castHom ℂ) ζ‖₊ < ‖(p.coeff i).eval₂ (Rat.castHom ℂ) ζ‖₊ + 1)]
      with e he
    exact he.le.trans hB
  refine ⟨(B / d + 1 : ℝ≥0), ?_⟩
  filter_upwards [hleadLB, hcoeffUB] with e hleadE hcoeffE
  have hne : p.leadingCoeff.eval₂ (Rat.castHom ℂ) (z e) ≠ 0 := by
    exact nnnorm_ne_zero_iff.mp (ne_of_gt (hd.trans hleadE))
  let eval := Polynomial.eval₂RingHom (Rat.castHom ℂ) (z e)
  have hleading : (pAt e).leadingCoeff = p.leadingCoeff.eval₂ (Rat.castHom ℂ) (z e) :=
    Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero eval hne
  have hdgr : (pAt e).natDegree = p.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero eval hne
  have hnePoly : pAt e ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (hleading ▸ hne)
  have hc : (pAt e).cauchyBound ≤ B / d + 1 := by
    rw [Polynomial.cauchyBound, hdgr, hleading]
    have hnum : (Finset.range p.natDegree).sup (fun i => ‖(pAt e).coeff i‖₊) ≤ B := by
      apply Finset.sup_le
      intro i hi
      simpa [pAt, Polynomial.coeff_map] using hcoeffE i hi
    exact add_le_add ((div_le_div_of_nonneg_right hnum zero_le).trans
      (div_le_div_of_nonneg_left bot_le hd hleadE.le)) le_rfl
  exact_mod_cast ((hroot e).norm_lt_cauchyBound hnePoly |>.le.trans hc)

/-- An algebraic series with unchanged even coefficients is bounded along
the negative radii used to compare consecutive dyadic scales. -/
theorem stern_bounded_negative {u : ℕ → ℕ} (hupper : ∀ n, u n ≤ n ^ 2)
    (hdouble : ∀ n, u (2 * n) = u n) {p : Polynomial (Polynomial ℚ)} (hp0 : p ≠ 0)
    (hp : p.eval₂ Polynomial.coeToPowerSeries.ringHom (sternSeries u) = 0) :
    ∃ C : ℝ, ∀ᶠ e in atTop, ‖sternValue u (-(sternRadius e : ℂ))‖ ≤ C := by
  classical
  let lead := p.leadingCoeff.map (Rat.castHom ℂ)
  have hlead : lead ≠ 0 := by
    apply (Polynomial.map_ne_zero_iff (RingHom.injective (Rat.castHom ℂ))).mpr
    exact Polynomial.leadingCoeff_ne_zero.mpr hp0
  obtain ⟨k, hk⟩ := adequate_dyadic_order lead hlead
  let q : ℕ := 2 ^ k
  have hq : 0 < q := by positivity
  let α := Complex.exp (2 * Real.pi * Complex.I / (2 * q : ℕ))
  have hα : IsPrimitiveRoot α (2 * q) := Complex.isPrimitiveRoot_exp _ (by positivity)
  have hαneg : α ^ q = -1 := by
    have hs : (α ^ q) ^ 2 = 1 := by rw [← pow_mul, Nat.mul_comm, hα.pow_eq_one]
    refine (sq_eq_one_iff.mp hs).resolve_left fun h => ?_
    exact (by omega : ¬ 2 * q ≤ q) (Nat.le_of_dvd hq (hα.dvd_of_pow_eq_one _ h))
  let ω := α ^ 2
  have hω : IsPrimitiveRoot ω q := by
    simpa [ω] using hα.pow_of_dvd (by decide : 2 ≠ 0) (dvd_mul_right 2 q)
  let ζ : ℕ → ℂ := fun j => α * ω ^ j
  have hζ (j : ℕ) : ζ j ^ q = -1 := by
    simp [ζ, mul_pow, ← pow_mul ω j q, Nat.mul_comm j q, pow_mul ω q j, hω.pow_eq_one, hαneg]
  have hbound (j : ℕ) :
      ∃ C : ℝ, ∀ᶠ e in atTop, ‖sternValue u (ζ j * sternRadius e)‖ ≤ C := by
    apply bounded_radial_root hupper hp (norm_one_of_odd_root hq (hζ j))
    simpa [lead, Polynomial.eval_map] using hk (ζ j) (hζ j)
  choose C hC using hbound
  have hall : ∀ᶠ e in atTop, ∀ j ∈ Finset.range q,
      ‖sternValue u (ζ j * sternRadius e)‖ ≤ C j :=
    (Filter.eventually_all_finite (Finset.range q).finite_toSet).mpr fun j _ => hC j
  obtain ⟨N, hN⟩ := eventually_atTop.mp hall
  refine ⟨∑ j ∈ Finset.range q, C j, eventually_atTop.mpr ⟨N, fun e he => ?_⟩⟩
  have hz : ‖(sternRadius (e + k) : ℂ)‖ < 1 := by
    simpa [abs_of_pos (sternRadius_pos (e + k))] using sternRadius_lt_one (e + k)
  have hpow : (sternRadius (e + k) : ℂ) ^ q = (sternRadius e : ℂ) := by
    exact_mod_cast sternRadius_pow e k
  have havg := stern_odd_root_average hupper hdouble k hαneg hω hz
  change (∑ j ∈ Finset.range q, sternValue u (ζ j * sternRadius (e + k))) =
    (q : ℂ) * sternValue u (-(sternRadius (e + k) : ℂ) ^ q) at havg
  rw [hpow] at havg
  have hscaled : (q : ℝ) * ‖sternValue u (-(sternRadius e : ℂ))‖ ≤
      ∑ j ∈ Finset.range q, C j := by
    have hn := norm_sum_le (Finset.range q) (fun j => sternValue u (ζ j * sternRadius (e + k)))
    rw [havg, norm_mul, Complex.norm_natCast] at hn
    exact hn.trans (Finset.sum_le_sum (hN (e + k) (by omega)))
  exact (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hq)).trans hscaled
