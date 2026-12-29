import IsotropicDual.Metric
import IsotropicDual.Gauss

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise
open ConvexBody
open Papers.arxiv_2408_06172 Papers.arxiv_2408_06172.CentroAffine

namespace IsotropicDual

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} {K : ConvexBody (Euc n)} {p q : ℝ}

/-- Contract two differentials in the g-orthonormal principal frame. -/
theorem metric_contraction (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (f g : Sph n → ℝ) (x : Sph n) :
    mvfderiv (𝓡 n) f x (centroGrad K g x) =
      ∑ i, ⟪barGrad f x,(gaussFrame hK x i).val⟫_ℝ *
        ⟪barGrad g x,(gaussFrame hK x i).val⟫_ℝ := by
  let V := sphereTangentEquiv (n := n) x
  let b := principalBasis hK x
  let Y := V (centroGrad K g x)
  have hs := tangentialHessian_isSymmetric (isC2Plus_iff.mp hK.isC2Plus).1
    (show x.val ≠ 0 from norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere x]; norm_num))
  rw [← inner_mgradient,← V.inner_map_map,← b.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd := centroGrad_spec hK h0 g x (V.symm (b i))
  rw [centroMetric, ← inner_mgradient,← V.inner_map_map] at hd
  change ⟪tangentialHessian K.innerSupportFun x.val Y, V (V.symm (b i))⟫_ℝ / support K x =
    ⟪_,V (V.symm (b i))⟫_ℝ at hd
  rw [V.apply_symm_apply,hs _ _,principalBasis_apply,real_inner_smul_right] at hd
  change _ * ⟪b i,Y⟫_ℝ = ⟪V (mgradient (𝓡 n) f x),gaussFrame hK x i⟫_ℝ *
    ⟪V (mgradient (𝓡 n) g x),gaussFrame hK x i⟫_ℝ
  dsimp only [b] at hd ⊢
  rw [real_inner_comm Y (principalBasis hK x i),gaussFrame,real_inner_smul_right,real_inner_smul_right,← hd]
  have hh := support_pos h0 x
  have hl := principalRadius_pos hK x i
  rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (div_pos hh hl).le]
  field_simp

theorem frame_position (hK : K.IsSmoothStrictlyConvex)
    (w : Euc n) (x : Sph n) (i : Fin n) :
    ⟪barGrad (position K w) x,(gaussFrame hK x i).val⟫_ℝ =
      principalRadius hK x i * ⟪(gaussFrame hK x i).val,w⟫_ℝ := by
  have hs := tangentialHessian_isSymmetric (isC2Plus_iff.mp hK.isC2Plus).1
    (show x.val ≠ 0 from norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere x]; norm_num))
  change ⟪sphereTangentEquiv x (mgradient (𝓡 n) (position K w) x),gaussFrame hK x i⟫_ℝ = _
  unfold position
  have hev : tangentialHessian K.innerSupportFun x.val (gaussFrame hK x i) =
      principalRadius hK x i • gaussFrame hK x i := by
    rw [gaussFrame,map_smul,principalBasis_apply,smul_comm]
  rw [sphereTangentEquiv_mgradient_inner_gradient_eq hK.isC2Plus,hs _ _,hev,
    real_inner_smul_right,real_inner_comm (gaussFrame hK x i) _,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

theorem frame_contraction (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (f : Sph n → ℝ) (w : Euc n) (x : Sph n) :
    mvfderiv (𝓡 n) f x (centroGrad K (position K w) x) =
      ⟪support K x • barGrad f x,w⟫_ℝ := by
  let W := sphereTangentEquiv x (mgradient (𝓡 n) f x)
  let b := principalBasis hK x
  have he : ⟪barGrad f x,w⟫_ℝ = ⟪W,(GaussPlane x).orthogonalProjectionOnto w⟫_ℝ :=
    (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left W w).symm
  rw [metric_contraction hK h0,real_inner_smul_left,he,← b.sum_inner_mul_inner,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [frame_position hK, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    gaussFrame,Submodule.coe_smul_of_tower, real_inner_smul_left,real_inner_smul_right]
  have hh := support_pos h0 x
  have hl := principalRadius_pos hK x i
  change _ * ⟪W,b i⟫_ℝ * (_ * (_ * ⟪(b i).val,w⟫_ℝ)) = _
  let a := Real.sqrt (support K x / principalRadius hK x i)
  have hc : a ^ 2 * principalRadius hK x i = support K x := by
    rw [show a ^ 2 = _ from Real.sq_sqrt (div_pos hh hl).le,div_mul_cancel₀ _ hl.ne']
  change a * _ * (_ * (a * _)) = _
  linear_combination ⟪W,b i⟫_ℝ * ⟪(b i).val,w⟫_ℝ * hc

end IsotropicDual
