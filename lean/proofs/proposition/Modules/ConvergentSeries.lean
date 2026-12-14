import Mathlib

open scoped BigOperators Polynomial

noncomputable section

/-- The terms obtained by substituting a fixed complex number into a rational series. -/
def sternEvalTerm (z : ℂ) (f : PowerSeries ℚ) (n : ℕ) : ℂ :=
  (↑(PowerSeries.coeff n f) : ℂ) * z ^ n

private theorem sternEvalTerm_mul (z : ℂ) (f g : PowerSeries ℚ) (n : ℕ) :
    sternEvalTerm z (f * g) n =
      ∑ pair ∈ Finset.HasAntidiagonal.antidiagonal n,
        sternEvalTerm z f pair.1 * sternEvalTerm z g pair.2 := by
  unfold sternEvalTerm
  simp only [PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun pair hp => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, pow_add, Rat.cast_mul]
  ring

/-- The series that converge absolutely at a fixed point. -/
def sternConvergent (z : ℂ) : Subring (PowerSeries ℚ) where
  carrier := {f | Summable (fun n => ‖sternEvalTerm z f n‖)}
  zero_mem' := by change Summable (fun n => ‖sternEvalTerm z 0 n‖); simp [sternEvalTerm]
  one_mem' := by
    change Summable (fun n => ‖sternEvalTerm z 1 n‖)
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp [sternEvalTerm, PowerSeries.coeff_one, show n ≠ 0 by simpa using hn]
  add_mem' := by
    intro f g hf hg
    change Summable (fun n => ‖sternEvalTerm z f n‖) at hf
    change Summable (fun n => ‖sternEvalTerm z g n‖) at hg
    change Summable (fun n => ‖sternEvalTerm z (f + g) n‖)
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hf.add hg)
    intro n
    simpa [sternEvalTerm, add_mul] using norm_add_le (sternEvalTerm z f n) (sternEvalTerm z g n)
  mul_mem' := by
    intro f g hf hg
    change Summable (fun n => ‖sternEvalTerm z f n‖) at hf
    change Summable (fun n => ‖sternEvalTerm z g n‖) at hg
    change Summable (fun n => ‖sternEvalTerm z (f * g) n‖)
    simpa only [sternEvalTerm_mul] using summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg
  neg_mem' := by
    intro f hf
    change Summable (fun n => ‖sternEvalTerm z f n‖) at hf
    change Summable (fun n => ‖sternEvalTerm z (-f) n‖)
    simpa [sternEvalTerm] using hf

/-- Evaluate an absolutely convergent series. -/
def sternEvaluate (z : ℂ) : sternConvergent z →+* ℂ where
  toFun f := ∑' n, sternEvalTerm z f.1 n
  map_zero' := by simp [sternEvalTerm]
  map_one' := by
    change (∑' n, sternEvalTerm z (1 : PowerSeries ℚ) n) = 1
    rw [tsum_eq_sum (s := {0})]
    · simp [sternEvalTerm]
    · intro n hn
      simp [sternEvalTerm, PowerSeries.coeff_one, show n ≠ 0 by simpa using hn]
  map_add' f g := by
    have hf : Summable (fun n => ‖sternEvalTerm z f.1 n‖) := f.2
    have hg : Summable (fun n => ‖sternEvalTerm z g.1 n‖) := g.2
    change (∑' n, sternEvalTerm z (f.1 + g.1) n) = _
    have hterm (n : ℕ) :
        sternEvalTerm z (f.1 + g.1) n = sternEvalTerm z f.1 n + sternEvalTerm z g.1 n := by
      simp [sternEvalTerm, add_mul]
    simp_rw [hterm]
    exact hf.of_norm.tsum_add hg.of_norm
  map_mul' f g := by
    have hf : Summable (fun n => ‖sternEvalTerm z f.1 n‖) := f.2
    have hg : Summable (fun n => ‖sternEvalTerm z g.1 n‖) := g.2
    change (∑' n, sternEvalTerm z (f.1 * g.1) n) = _
    simp_rw [sternEvalTerm_mul]
    exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg).symm

private theorem sternPolyConvergent (z : ℂ) (p : ℚ[X]) : (p : PowerSeries ℚ) ∈ sternConvergent z := by
  change Summable (fun n => ‖sternEvalTerm z p n‖)
  apply summable_of_ne_finset_zero (s := p.support)
  intro n hn
  have hc : p.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
  simp [sternEvalTerm, hc]

def sternPolyAsSeries (z : ℂ) : ℚ[X] →+* sternConvergent z :=
  Polynomial.coeToPowerSeries.ringHom.codRestrict (sternConvergent z) (sternPolyConvergent z)

theorem sternEvaluate_polynomial (z : ℂ) (p : ℚ[X]) :
    sternEvaluate z (sternPolyAsSeries z p) = p.eval₂ (Rat.castHom ℂ) z := by
  change (∑' n, sternEvalTerm z p n) = _
  rw [tsum_eq_sum (s := p.support)]
  · rw [Polynomial.eval₂_eq_sum, Polynomial.sum]
    simp [sternEvalTerm]
  · intro n hn
    have hc : p.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
    simp [sternEvalTerm, hc]

/-- If an absolutely convergent series satisfies a polynomial equation formally,
the same equation holds after evaluating at the point of convergence. -/
theorem sternEvaluate_algebraic_relation (z : ℂ) (f : PowerSeries ℚ)
    (hf : f ∈ sternConvergent z) (p : Polynomial (Polynomial ℚ))
    (hp : p.eval₂ Polynomial.coeToPowerSeries.ringHom f = 0) :
    p.eval₂ (Polynomial.eval₂RingHom (Rat.castHom ℂ) z)
      (sternEvaluate z ⟨f, hf⟩) = 0 := by
  let sat : sternConvergent z := ⟨f, hf⟩
  let coeff : ℚ[X] →+* sternConvergent z := sternPolyAsSeries z
  have relation : p.eval₂ coeff sat = 0 := by
    apply Subtype.ext
    change (sternConvergent z).subtype (p.eval₂ coeff sat) = 0
    rw [Polynomial.hom_eval₂]
    exact hp
  have h := congrArg (sternEvaluate z) relation
  rw [map_zero, Polynomial.hom_eval₂] at h
  have hcoeff : (sternEvaluate z).comp coeff = Polynomial.eval₂RingHom (Rat.castHom ℂ) z := by
    apply RingHom.ext
    intro a
    exact sternEvaluate_polynomial z a
  rwa [hcoeff] at h
