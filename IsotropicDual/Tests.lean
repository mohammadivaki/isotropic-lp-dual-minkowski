import IsotropicDual.Integration
import IsotropicDual.LocalBM

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise
open ConvexBody
open Papers.arxiv_2408_06172 Papers.arxiv_2408_06172.CentroAffine

namespace IsotropicDual

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} {K : ConvexBody (Euc n)} {p q : ℝ}

variable {f g : Sph n → ℝ}

theorem energy_mul (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f)
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ) 1 g) (u : Sph n → ℝ) (x : Sph n) :
    energy K (f*g) u x = f x * energy K g u x + g x * energy K f u x := by
  unfold CentroAffine.energy
  rw [mgradient_mul (hf.mdifferentiable one_ne_zero) (hg.mdifferentiable one_ne_zero),
    map_add,map_smul,map_smul,map_add,map_smul,map_smul,inner_add_left,
    real_inner_smul_left, real_inner_smul_left]
  ring

theorem energy_log (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) (hp : ∀ x, 0 < f x) (x : Sph n) :
    energy K f f x = f x ^ 2 * energy K (Real.log ∘ f) (Real.log ∘ f) x := by
  unfold CentroAffine.energy
  rw [Function.comp_def,mgradient_log (hf.mdifferentiable one_ne_zero x),
    map_smul,map_smul,real_inner_smul_left,real_inner_smul_right]
  field_simp [(hp x).ne']

theorem test_energy (hK : K.IsSmoothStrictlyConvex)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) (hg : ContMDiff (𝓡 n) 𝓘(ℝ) 1 g) (x : Sph n) :
    energy K (f*g) (f*g) x = energy K g (f*(f*g)) x + g x^2 * energy K f f x := by
  rw [energy_mul hf hg,energy_comm hK.isC2Plus g (f*(f*g)),energy_mul hf (hf.mul hg),
    energy_comm hK.isC2Plus g (f*g),energy_comm hK.isC2Plus f (f*g),energy_mul hf hg,
    energy_mul hf hg,energy_comm hK.isC2Plus f g,Pi.mul_apply]
  ring

/-- The product rule and integration by parts in (3.2)–(3.3), for one test.
Writing the two terms in the Dirichlet form permits C¹ weights. -/
theorem shifted_test (hK : K.IsSmoothStrictlyConvex)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) (hg : ContMDiff (𝓡 n) 𝓘(ℝ) 1 g) :
    shifted K (f*g) (f*g) = shifted K g (f*(f*g)) -
      ∫ x, g x ^ 2 * energy K f f x ∂area n := by
  have he : energy K (f*g) (f*g) = fun x ↦ energy K g (f*(f*g)) x + g x^2 * energy K f f x :=
    funext (test_energy hK hf hg)
  have hc : Integrable (fun x ↦ g x ^ 2 * energy K f f x) (area n) :=
    integrable_of_continuous_toSphere ((hg.continuous.pow 2).mul
      (continuous_energy hK.isC2Plus hf hf))
  have hi : Integrable (energy K g (f*(f*g))) (area n) :=
    integrable_of_continuous_toSphere (continuous_energy hK.isC2Plus hg (hf.mul (hf.mul hg)))
  have ht (x : Sph n) : (f*g) x * (f*g) x = g x * (f*(f*g)) x := by
    simp only [Pi.mul_apply]; ring
  unfold shifted
  simp_rw [ht,he,integral_add hi hc,sub_add_eq_sub_sub]

def component (K : ConvexBody (Euc n)) (f : Sph n → ℝ) (w : Euc n) (x : Sph n) : ℝ :=
  ⟪Z K x,w⟫_ℝ * (f*(f*position K w)) x * coneVolumeDensity K x -
    (position K w x) ^ 2 * energy K f f x

theorem component_integrable (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) (w : Euc n) :
    Integrable (component K f w) (area n) := by
  have hc := (position_c2 hK w).continuous
  exact integrable_of_continuous_toSphere
    ((((Z_cont hK h0).inner (continuous_const (y := w))).mul
      (hf.continuous.mul (hf.continuous.mul hc)) |>.mul
      (continuous_coneVolumeDensity hK.isC2Plus)).sub
        ((hc.pow 2).mul (continuous_energy hK.isC2Plus hf hf)))

theorem component_bound (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) (w : Euc n) :
    (∫ x, component K f w x ∂area n) ≤
      (n:ℝ) * ⟪∫ x, (f x * coneVolumeDensity K x) • X K x ∂area n,w⟫_ℝ^2 /
        coneVolumeTotal K := by
  have hg := (position_c2 hK w).of_le one_le_two
  have hi := local_bm hn hK h0 (hf.mul hg)
  rw [shifted_test hK hf hg, position_ibp hn hK h0 w (hf.mul (hf.mul hg)),
    integral_X_inner hK hf.continuous w] at hi
  unfold component
  rw [integral_sub]
  · exact hi
  · exact integrable_of_continuous_toSphere
      ((((Z_cont hK h0).inner (continuous_const (y := w))).mul
        (hf.mul (hf.mul hg)).continuous).mul (continuous_coneVolumeDensity hK.isC2Plus))
  · exact integrable_of_continuous_toSphere
      ((hg.continuous.pow 2).mul (continuous_energy hK.isC2Plus hf hf))

theorem component_sum (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) (hp : ∀ x, 0 < f x)
    (b : OrthonormalBasis (Fin (n+1)) ℝ (Euc n)) (x : Sph n) :
    ∑ i, component K f (b i) x =
      f x ^ 2 * (⟪barGrad (logRatio K) x,support K x • X K x⟫_ℝ * coneVolumeDensity K x -
        r K x ^ 2 * energy K (Real.log ∘ f) (Real.log ∘ f) x) := by
  have he (i : Fin (n+1)) : component K f (b i) x =
      ⟪Z K x,b i⟫_ℝ * ⟪b i,X K x⟫_ℝ * (f x ^ 2 * coneVolumeDensity K x) -
        ⟪X K x,b i⟫_ℝ ^ 2 * energy K f f x := by
    have hu : position K (b i) x = ⟪X K x,b i⟫_ℝ := rfl
    simp only [component,Pi.mul_apply,hu,real_inner_comm (X K x) (b i)]
    ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,
    b.sum_inner_mul_inner,parseval,energy_log hf hp,Z,real_inner_smul_left,real_inner_smul_right,r]
  ring

/-- Lemma 3.2, including its extension to C¹ weights by the integrated product rule. -/
theorem lemma_3_2_c1 (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) (hp : ∀ x, 0 < f x) :
    (∫ x, f x ^ 2 *
        (⟪barGrad (logRatio K) x,support K x • X K x⟫_ℝ * coneVolumeDensity K x -
         r K x ^ 2 * energy K (Real.log ∘ f) (Real.log ∘ f) x) ∂area n) ≤
      (n:ℝ) * ‖∫ x, (f x * coneVolumeDensity K x) • X K x ∂area n‖^2 / coneVolumeTotal K := by
  let b := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  simp_rw [← component_sum (K := K) hf hp b]
  rw [integral_finsetSum _ (fun i _ ↦ component_integrable hK h0 hf (b i)),
    ← parseval b,Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_le_sum fun i _ ↦ component_bound hn hK h0 hf (b i)

end IsotropicDual
