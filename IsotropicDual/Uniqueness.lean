import IsotropicDual.SmoothTests
import IsotropicDual.Power
import IsotropicDual.Variance
import IsotropicDual.Polar

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise
open ConvexBody
open Papers.arxiv_2408_06172 Papers.arxiv_2408_06172.CentroAffine

namespace IsotropicDual

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} {K : ConvexBody (Euc n)} {p q : ℝ}

/-- The passage from Lemma 3.2 to Lemma 3.3, valid at either order of differentiability. -/
private theorem radial_estimate (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) {k : ℕ∞ω} (hk : 1 ≤ k) (hk' : k ≤ 2)
    (estimate : ∀ {f : Sph n → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ) k f → (∀ x, 0 < f x) →
    (∫ x, f x ^ 2 *
        (⟪barGrad (logRatio K) x,support K x • X K x⟫_ℝ * coneVolumeDensity K x -
         r K x ^ 2 * energy K (Real.log ∘ f) (Real.log ∘ f) x) ∂area n) ≤
      (n:ℝ) * ‖∫ x, (f x * coneVolumeDensity K x) • X K x ∂area n‖^2 / coneVolumeTotal K) :
    RadialInequality K k := by
  intro φ hφ hp
  have hf : ContMDiff (𝓡 n) 𝓘(ℝ) k (φ ∘ r K) := by
    intro x
    exact (hφ.contDiffAt (Ioi_mem_nhds (radius_pos hK h0 x))).contMDiffAt.comp x
      ((radius_c2 hK h0).of_le hk' x)
  refine le_trans (le_of_eq ?_) (estimate hf fun x ↦ hp _ (radius_pos hK h0 x))
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  erw [radial_energy hK h0 (hφ.of_le hk) hp x]
  ring


/-- Lemma 3.3 for a C¹ function on the positive half-line. -/
theorem lemma_3_3 (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) : RadialInequality K 1 :=
  radial_estimate hK h0 le_rfl one_le_two (lemma_3_2_c1 hn hK h0)

/-- For the power weight of Theorem 1.1 we use the C² calculation of (3.2) and (3.3). -/
theorem lemma_3_3_c2 (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) : RadialInequality K 2 :=
  radial_estimate hK h0 one_le_two le_rfl (lemma_3_2 hn hK h0)

/-- Inequality (3.4) for α = q − n − 1. -/
theorem eq_3_4 (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (he : Equation K p q)
    (hq : (n:ℝ) ≤ q ∧ q ≤ n+1) :
    let a := q - (n:ℝ) - 1
    ((n:ℝ)+1+p) * (∫ x, r K x ^ (2*a) * ‖G K x‖^2 * coneVolumeDensity K x ∂area n) ≤
      (n:ℝ) * ‖∫ x, (r K x ^ a * coneVolumeDensity K x) • X K x ∂area n‖^2 /
        coneVolumeTotal K :=
  eq_3_4_of_radial hn hK h0 he hq (lemma_3_3_c2 hn hK h0)

/-- The direct range of Theorem 1.1. -/
theorem case_one (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (he : Equation K p q)
    (hp : -(n+1 : ℝ) < p ∧ p ≤ -1) (hq : (n:ℝ) ≤ q ∧ q ≤ n+1) :
    K = ConvexBody.closedBall 0 1 zero_le_one := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc : 0 < (n:ℝ)+1+p := by linarith [hp.1]
  apply unit_of_constant hn hK h0 he (by linarith [hp.2,hq.1])
  apply variance_rigidity hn hK h0 hp.2 (q-(n:ℝ)-1)
  have hb := eq_3_4 hn hK h0 he hq
  dsimp only at hb
  rw [moment hn hK h0 he,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hc hn')] at hb
  apply (mul_le_mul_iff_right₀ hc).mp
  refine le_trans hb (le_of_eq ?_)
  have hv := coneVolumeTotal_pos hK.isC2Plus h0
  field_simp

/-- Theorem 1.1 of Hu and Ivaki. The body enclosed by the hypersurface is the unit ball. -/
theorem theorem_1_1 (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (he : Equation K p q)
    (hrange : (-(n+1 : ℝ) < p ∧ p ≤ -1) ∧ ((n:ℝ) ≤ q ∧ q ≤ n+1) ∨
      (-(n+1 : ℝ) ≤ p ∧ p ≤ -(n:ℝ)) ∧ (1 ≤ q ∧ q < n+1)) :
    K = ConvexBody.closedBall 0 1 zero_le_one := by
  rcases hrange with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · exact case_one hn hK h0 he hp hq
  · exact case_two_of_case_one hn hK h0 he hp hq (case_one hn)

end IsotropicDual
