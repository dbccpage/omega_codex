import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.VarietyTheory
import Gln.GaussianModel.RankTwo.BaseChange.GroundField

noncomputable section
namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety
variable {Ω : Lin} [Tensor Ω] [Complete Ω]

structure Same (V : Hodge.Variety Ω) (A : RankTwoForms.Ground) where
  emb : PartialFieldEmb V.field (RankTwoForms.Fun A.k)
  const {ι : Type} [Finite ι] {X : Ω.Sub ι} : V.field X → (A.S.V.const (emb X) ↔ V.const X)
  field {ι : Type} [Finite ι] {Y : (RankTwoForms.Fun A.k).Sub ι} : A.S.V.field Y ↔ ∃ X, V.field X ∧ emb X = Y
  fixed {X : Sys Ω} : X.Over V.const V.field → (A.S.Fixed (X.map emb.toPPoint) ↔ V.Finite X)
  cl : V.Cl ≃L[ℝ] A.S.SystemClass₂
  cl_cls {X : Sys Ω} : V.Finite X → cl (V.cls X) = A.S.cls (X.map emb.toPPoint)
  dot_cl (a b) : RankTwoForms.Surf.dot (cl a) (cl b) = a ⬝ b
  nef_cl {a} : RankTwoForms.Surf.Nef (cl a) ↔ Nef a

attribute [simp] Same.dot_cl Same.nef_cl

structure Measures {V : Hodge.Variety Ω} (h : Height V.const V.field) (ξ : V.Cl) : Prop where
  bdl {N A} : V.Finite (sys N A) → Bdl (h.emb (N ⊓ A))
  ht {N A} : V.Finite (sys N A) → ht (h.emb (N ⊓ A)) = ξ ⬝ V.chern (sys N A)

end SteinbergRankThree.Descent
