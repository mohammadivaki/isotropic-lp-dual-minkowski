import Mathlib
import Papers.arxiv_2408_06172.PositionDensity
import Papers.arxiv_2408_06172.Conormal
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule


noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise
open ConvexBody
open Papers.arxiv_2408_06172 Papers.arxiv_2408_06172.CentroAffine

namespace IsotropicDual

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} {K : ConvexBody (Euc n)} {p q : ℝ}

/-- The inverse Gauss map in §2.1. -/
def X (K : ConvexBody (Euc n)) (x : Sph n) := gradient K.innerSupportFun x.val

/-- The radial distance as a function of the normal direction. -/
def r (K : ConvexBody (Euc n)) (x : Sph n) := ‖X K x‖

/-- The round gradient of the support function, viewed in ambient space. -/
def G (K : ConvexBody (Euc n)) (x : Sph n) : Euc n :=
  X K x - K.innerSupportFun x.val • x.val

/-- The normalization of (1.1) in Theorem 1.1. -/
def Equation (K : ConvexBody (Euc n)) (p q : ℝ) : Prop :=
  ∀ x : Sph n, K.innerSupportFun x.val ^ (p-1) *
    ‖gradient K.innerSupportFun x.val‖ ^ ((n:ℝ)+1-q) * K.gaussCurvature x = 1

end IsotropicDual
