import IsotropicDual.Basic

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise
open ConvexBody
open Papers.arxiv_2408_06172 Papers.arxiv_2408_06172.CentroAffine

namespace IsotropicDual

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} {K : ConvexBody (Euc n)} {p q : ℝ}

def support (K : ConvexBody (Euc n)) (x : Sph n) := K.innerSupportFun x.val

def logRatio (K : ConvexBody (Euc n)) (x : Sph n) :=
  Real.log (K.innerSupportFun x.val ^ (n + 2) / K.gaussCurvature x)

def barGrad (f : Sph n → ℝ) (x : Sph n) : Euc n :=
  sphereTangentEquiv x (mgradient (𝓡 n) f x)

theorem support_c2 (hK : K.IsSmoothStrictlyConvex) :
    ContMDiff (𝓡 n) 𝓘(ℝ) 2 (support K) :=
  contMDiff_innerSupportFun_sphere hK.isC2Plus

theorem support_pos (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n) :
    0 < support K x := innerSupportFun_pos_of_zero_mem_interior h0 x

theorem position_c2 (hK : K.IsSmoothStrictlyConvex) (w : Euc n) :
    ContMDiff (𝓡 n) 𝓘(ℝ) 2 (position K w) :=
  contMDiff_two_inner_gradient_innerSupportFun (hK.contDiffOn_of_le (by simp)) w

theorem G_eq (hK : K.IsSmoothStrictlyConvex) (x : Sph n) :
    G K x = barGrad (support K) x := by
  unfold G X
  rw [gradient_innerSupportFun_eq_add_mgradient hK.isC2Plus,add_sub_cancel_left]
  rfl

theorem barGrad_tangent (f : Sph n → ℝ) (x : Sph n) : ⟪barGrad f x,x.val⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_left.mp (sphereTangentEquiv x _).property

theorem barGrad_inner (f : Sph n → ℝ) (x : Sph n) (w : Euc n) :
    ⟪barGrad f x,w⟫_ℝ =
      ⟪mgradient (𝓡 n) f x,mgradient (𝓡 n) (fun y : Sph n => ⟪w,y.val⟫_ℝ) x⟫_ℝ := by
  rw [← (sphereTangentEquiv x).inner_map_map, Submodule.coe_inner,
    coe_sphereTangentEquiv_mgradient_inner w x]
  change _ = ⟪barGrad f x, w - _⟫_ℝ
  rw [inner_sub_right,real_inner_smul_right,barGrad_tangent,mul_zero,sub_zero]

theorem G_tangent (hK : K.IsSmoothStrictlyConvex) (x : Sph n) : ⟪G K x,x.val⟫_ℝ = 0 := by
  rw [G_eq hK,barGrad_tangent]

theorem X_inner (hK : K.IsSmoothStrictlyConvex) (x : Sph n) :
    ⟪X K x,x.val⟫_ℝ = support K x := by
  have h := G_tangent hK x
  rw [G, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere x, one_pow, mul_one] at h
  exact sub_eq_zero.mp h

theorem radius_pos (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n) :
    0 < r K x := by
  apply norm_pos_iff.mpr
  intro he
  have h := X_inner hK x
  rw [he,inner_zero_left] at h
  exact (support_pos h0 x).ne h

theorem X_cont (hK : K.IsSmoothStrictlyConvex) : Continuous (X K) :=
  continuous_gradient_innerSupportFun_sphere hK.isC2Plus

theorem G_cont (hK : K.IsSmoothStrictlyConvex) : Continuous (G K) :=
  (X_cont hK).sub ((support_c2 hK).continuous.smul continuous_subtypeVal)

theorem ratio_c1 (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) :
    ContMDiff (𝓡 n) 𝓘(ℝ) 1 (logRatio K) := by
  have hd : ContMDiff (𝓡 n) 𝓘(ℝ) 1 (principalRadiiSymm n K) :=
    contMDiff_principalRadiiSymm (hK.contDiffOn_of_le (by simp)) n
  have he : logRatio K = fun x ↦ Real.log (support K x ^ (n+2) * principalRadiiSymm n K x) := by
    funext x
    rw [logRatio,div_eq_mul_inv,inv_gaussCurvature_eq_principalRadiiSymm_top]; rfl
  rw [he]
  refine (((support_c2 hK).of_le one_le_two |>.pow (n+2)).mul hd).log fun x =>
    mul_ne_zero (pow_ne_zero (n+2) (support_pos h0 x).ne')
      (principalRadiiSymm_pos hK.isC2Plus le_rfl x).ne'

theorem proj_X (x : Sph n) (hK : K.IsSmoothStrictlyConvex) :
    ((ℝ ∙ x.val)ᗮ.orthogonalProjectionOnto (X K x) : Euc n) = G K x := by
  rw [Submodule.coe_orthogonalProjectionOnto_apply]
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (G_tangent hK x)) ?_
  rw [G,sub_sub_cancel,Submodule.orthogonal_orthogonal]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x.val)

theorem parseval (b : OrthonormalBasis (Fin (n+1)) ℝ (Euc n)) (v : Euc n) :
    ∑ i, ⟪v,b i⟫_ℝ ^ 2 = ‖v‖^2 := by
  rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner v v]
  exact Finset.sum_congr rfl fun i _ => by rw [pow_two, real_inner_comm (b i)]

end IsotropicDual
