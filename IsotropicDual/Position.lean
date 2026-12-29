import IsotropicDual.Frame

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise
open ConvexBody
open Papers.arxiv_2408_06172 Papers.arxiv_2408_06172.CentroAffine

namespace IsotropicDual

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} {K : ConvexBody (Euc n)} {p q : ℝ}

theorem density_c1 (hK : K.IsSmoothStrictlyConvex) :
    ContMDiff (𝓡 n) 𝓘(ℝ) 1 (coneVolumeDensity K) := by
  have he : coneVolumeDensity K = support K * principalRadiiSymm n K :=
    funext (coneVolumeDensity_eq_mul_principalRadiiSymm_top K)
  rw [he]
  exact ((support_c2 hK).of_le one_le_two).mul
    (contMDiff_principalRadiiSymm (hK.contDiffOn_of_le (by simp)) n)

/-- Divergence for dV = (h / 𝒦) dμ. -/
def lap (K : ConvexBody (Euc n)) (f : Sph n → ℝ) (x : Sph n) : ℝ :=
  divergence (𝓡 n) (centroGrad K f) x +
    ⟪mgradient (𝓡 n) (Real.log ∘ coneVolumeDensity K) x,centroGrad K f x⟫_ℝ

/-- The dual volume has density h^(-(n+1)) with respect to the round measure. -/
def lapStar (K : ConvexBody (Euc n)) (f : Sph n → ℝ) (x : Sph n) : ℝ :=
  divergence (𝓡 n) (centroGrad K f) x -
    (n+1 : ℝ) * ⟪mgradient (𝓡 n) (Real.log ∘ support K) x,centroGrad K f x⟫_ℝ

theorem log_ratio_eq (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) :
    logRatio K = (Real.log ∘ coneVolumeDensity K) + (n+1 : ℝ) • (Real.log ∘ support K) := by
  funext x
  have hh := support_pos h0 x
  have hd := coneVolumeDensity_pos hK.isC2Plus h0 x
  have he : K.innerSupportFun x.val ^ (n + 2) / K.gaussCurvature x =
      coneVolumeDensity K x * support K x ^ (n+1) := by
    rw [support,coneVolumeDensity_def,pow_succ _ (n+1)]
    ring
  simp only [logRatio,he,Real.log_mul hd.ne' (pow_ne_zero _ hh.ne'), Real.log_pow,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,Nat.cast_add,Nat.cast_one]

/-- The difference of the two weighted divergences. -/
theorem divergence_difference (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (f : Sph n → ℝ) (x : Sph n) :
    lap K f x - lapStar K f x = mvfderiv (𝓡 n) (logRatio K) x (centroGrad K f x) := by
  have hd : MDifferentiable (𝓡 n) 𝓘(ℝ) (Real.log ∘ coneVolumeDensity K) :=
    ((density_c1 hK).log fun y => (coneVolumeDensity_pos hK.isC2Plus h0 y).ne').mdifferentiable one_ne_zero
  have hh : MDifferentiable (𝓡 n) 𝓘(ℝ) (Real.log ∘ support K) :=
    ((support_c2 hK).log fun y => (support_pos h0 y).ne').mdifferentiable (by simp)
  rw [← inner_mgradient, log_ratio_eq hK h0,mgradient_add hd (hh.const_smul _),
    Pi.add_apply,mgradient_smul,Pi.smul_apply,inner_add_left,real_inner_smul_left]
  unfold lap lapStar
  ring

end IsotropicDual
