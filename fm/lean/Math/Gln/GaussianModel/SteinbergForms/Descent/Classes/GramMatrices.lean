import Gln.GaussianModel.SteinbergForms.Descent.Classes.Basic
import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.FlatExtensions

noncomputable section
namespace SteinbergForms.Cyc
open GaussianFoundations GaussianFoundations.Galois Maass Matrix
open Nullstellensatz (FlatExt)

set_option linter.unusedSectionVars false

variable {Ω K K' : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P α β : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {F : S.Ground}
  [Tensor K] [Complete K] [IsRich K] [Tensor K'] [Complete K'] [IsRich K'] {j : PartialFieldEmb F.const K} {j' : PartialFieldEmb F.const K'} {σ : SitedFieldEmbedding K K'} {e : G → ℝ} {r : ℕ}

theorem schur {A : Matrix α β ℝ} (h : ∀ (u : Fin (r + 1) → α) v, (A.submatrix u v).det = 0) {u : Fin r → α} {v} (n : (A.submatrix u v).det ≠ 0) :
    A = A.submatrix id v * (A.submatrix u v)⁻¹ * A.submatrix u id := by
  ext a b
  have := invertibleOfIsUnitDet _ n.isUnit
  have z := h (Sum.elim u (fun _ => a) ∘ finSumFinEquiv.symm) (Sum.elim v (fun _ => b) ∘ finSumFinEquiv.symm)
  rw [← submatrix_submatrix, det_submatrix_equiv_self, ← fromBlocks_toBlocks (A.submatrix (Sum.elim u _) (Sum.elim v _))] at z
  erw [det_fromBlocks₁₁ (A.submatrix u v), mul_eq_zero, det_unique (_ - _), invOf_eq_nonsing_inv] at z
  exact sub_eq_zero.1 (z.resolve_left n)

variable (j) in
def Bundles (y : α → Cyc K F) : Prop := ∀ a, ∃ v, (y a).IsBundle j v

namespace Bundles
variable {y : α → Cyc K F} {z : β → Cyc K F} (b : Bundles j y)
include b

theorem eventually [Finite α] : ∀ᶠ v in .atTop, ∀ a, (y a).IsBundle j v :=
  Filter.eventually_all.2 fun a => (b a).elim fun v b => (Filter.eventually_ge_atTop v).mono fun _ => b.mono

theorem map (h : Agrees j σ j') : Bundles j' (y · |>.map σ) := fun a => (b a).imp fun _ b => b.map h

theorem gram_map (c : Bundles j z) (h : Agrees j σ j') : gram j' e (y · |>.map σ) (z · |>.map σ) = gram j e y z := by
  ext p q; obtain ⟨v, b⟩ := b p; obtain ⟨w, c⟩ := c q
  exact (b.mono (le_max_left v w)).pair_map (c.mono (le_max_right ..)) h

end Bundles

theorem gram_comm (s : ∀ g, e g⁻¹ = e g) (y : α → Cyc K F) (z : β → Cyc K F) : gram j e z y = (gram j e y z)ᵀ := by ext; exact pair_comm s

theorem rankLe_iff : RankLe j e r ↔ ∀ y z : Fin (r + 1) → Cyc K F, Bundles j y → Bundles j z → (gram j e y z).det = 0 :=
  ⟨fun h y z b c => (b.eventually.and c.eventually).exists.elim fun v b => h y z v b.1 b.2, fun h y z v b c => h y z (⟨v, b ·⟩) (⟨v, c ·⟩)⟩

namespace RankLe
variable {y z : Fin r → Cyc K F}

theorem comap (h : RankLe j' e r) (a : Agrees j σ j') : RankLe j e r :=
  rankLe_iff.2 fun _ _ b c => b.gram_map c a ▸ rankLe_iff.1 h _ _ (b.map a) (c.map a)

theorem kunneth (h : RankLe j e r) (b : Bundles j y) (c : Bundles j z) (n : (gram j e y z).det ≠ 0) {p : α → Cyc K F} {q : β → Cyc K F} (hp : Bundles j p)
    (hq : Bundles j q) : gram j e p q = gram j e p z * (gram j e y z)⁻¹ * gram j e y q := by
  ext k l
  exact congrFun₂ (schur (A := gram j e (Subtype.val (p := fun y => ∃ v, IsBundle j y v)) (Subtype.val (p := fun y => ∃ v, IsBundle j y v)))
    (fun u v => rankLe_iff.1 h _ _ (u · |>.2) (v · |>.2)) (u := fun a => ⟨_, b a⟩) (v := fun a => ⟨_, c a⟩) n) ⟨_, hp k⟩ ⟨_, hq l⟩

theorem det_self (h : RankLe j e r) (s : ∀ g, e g⁻¹ = e g) (b : Bundles j y) (c : Bundles j z) (n : (gram j e y z).det ≠ 0) : (gram j e y y).det ≠ 0 :=
  fun k => n (by rw [← det_transpose, ← gram_comm s, h.kunneth b c n c b, det_mul, k, mul_zero])

end RankLe

namespace FlatRankLe

theorem rankLe (h : FlatRankLe j e r) : RankLe j e r := h (.refl K)

theorem flat (h : FlatRankLe j e r) (f : FlatExt σ) : FlatRankLe (σ.compPartialFieldEmb j) e r := fun _ _ _ _ _ k => h (f.trans k)

theorem comap (h : FlatRankLe j' e r) (a : Agrees j σ j') : FlatRankLe j e r := fun N _ _ _ i f => by
  obtain ⟨E, _, _, _, l, u, c, k⟩ := SteinbergRankThree.Descent.exists_amalgam f σ
  exact (h k).comap (σ := l) fun _ _ A m => (Nullstellensatz.fEmb_congr c _).trans (congrArg (u ·) (a m))

end FlatRankLe
end SteinbergForms.Cyc
