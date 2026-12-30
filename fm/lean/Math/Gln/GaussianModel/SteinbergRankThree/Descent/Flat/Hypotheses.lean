import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Defs
import Gln.GaussianModel.RankTwo.BaseChange.GroundField

noncomputable section

namespace SteinbergRankThree.Descent

open GaussianFoundations GaussianFoundations.Galois Maass Filter RankTwoForms

open scoped RealInnerProductSpace

structure Imitated {K F : RankTwoForms.Ground} (e : K.Hom F) (D : F.S.Prim) where
  u : ℕ → ℕ
  N : ℕ → (Fun F.k).Sub Unit
  (R A : ℕ → (Fun K.k).Sub Unit)
  large : Tendsto u (hyperfilter ℕ) atTop
  mem : ∀ᶠ n in hyperfilter ℕ, F.S.V.const (N n) ∧ K.S.V.const (R n) ∧ K.S.V.field (A n) ∧ N n ≤ Fun.map e.emb (R n)
  sparse : ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, Sparse (K.S.V.field.image (Fun.map e.emb)) (N n) (Fun.map e.emb (A n))
    (exc (N n) (Fun.map e.emb (A n)) / exc (R n) (A n)) (ε * exc (N n) (Fun.map e.emb (A n)))
  full : Full (F.S.V.family.scale u) fun n => sys (N n) (Fun.map e.emb (A n))
  meets : ∃ α : F.S.SystemClass₂, ⟪α.2, D⟫ ≠ 0 ∧ ∀ Y, F.S.Fixed Y → letI 𝓕 := F.S.V.family.scale u
    𝓕.inter ((𝓕.cls fun n => Y ^ u n) * 𝓕.cls fun n => sys (N n) (Fun.map e.emb (A n))) = Surf.dot (F.S.cls Y) α
  twist {M} : Full (K.S.V.family.scale u) M → ∃ B > 0, ∀ Λ ≥ B, (K.S.V.family.scale u).hull (fun n => sys (R n) (A n) * M n) Λ ≤
    (F.S.V.family.scale u).hull (fun n => sys (N n) (Fun.map e.emb (A n)) * Fun.sys e.emb.toPoint (M n)) B

end SteinbergRankThree.Descent
