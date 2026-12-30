import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Projections.Main
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.SeveralSurfaces
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Main

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Surf Algebraicity₂
open scoped RealInnerProductSpace

section
variable {E k Ω : Lin} [Tensor E] [Tensor k] [Tensor Ω] [Complete E] [Complete k] [Complete Ω] {S : Surf k} {T : Surf Ω} {f : SitedFieldEmbedding k Ω} {α β : T.SystemClass₂} {I : Type}

structure Agree (h : S.IsChange T f) (α β : T.SystemClass₂) : Prop where
  fst : α.1 = β.1
  isTrue : IsTrue (α.2 - β.2)
  orth (V) : ⟪h.prim V, α.2 - β.2⟫ = 0

theorem isTrue_sub {D E : T.Prim} : IsTrue D → IsTrue E → IsTrue (D - E) :=
  fun ⟨a, p, m⟩ ⟨b, q, n⟩ => ⟨a + b, by simpa [sub_eq_add_neg] using p.add n, by simpa [neg_add_eq_sub] using m.add q⟩

theorem isTrue_prim (h : S.IsChange T f) {D} : IsTrue D → IsTrue (h.prim D) := fun ⟨a, p, m⟩ => ⟨a, h.nef p, map_neg h.prim D ▸ h.nef m⟩

namespace Agree
variable {h : S.IsChange T f}

theorem of_eq (e : α = β) : Agree h α β := ⟨by rw [e], ⟨0, by simp [e, Prod.mk_zero_zero]⟩, by simp [e]⟩

theorem dot_eq (a : Agree h α β) (q) : dot α (h.cl q) = dot β (h.cl q) := by
  simp only [dot, a.fst, IsChange.cl_snd, real_inner_comm (h.prim _), sub_eq_zero.1 ((inner_sub_right ..).symm.trans (a.orth _))]

theorem restrict {U : Surf E} {g g'} (a : Agree h α β) (u : U.IsChange S g) (v : U.IsChange T g') (e : f.comp g = g') : Agree v α β :=
  ⟨a.fst, a.isTrue, fun V => u.prim_prim h v e V ▸ a.orth _⟩

theorem upow [IsRich k] [IsRich Ω] (a : Agree h α β) {𝒰 : Ultrafilter I} {S' T'} (u : S.IsChange S' (udiag 𝒰 k)) (v : S'.IsChange T' (f.upow 𝒰))
    (w : T.IsChange T' (udiag 𝒰 Ω)) : Agree v (w.cl α) (w.cl β) := by
  refine ⟨a.fst, by simpa using isTrue_prim w a.isTrue, fun V => ?_⟩
  have s := u.cancel (σ := .id _) (S.isChange (udiag 𝒰 k)) rfl; have t := w.cancel (σ := .id _) (T.isChange (udiag 𝒰 Ω)) rfl
  let i : Ground.Hom ⟨k, S⟩ ⟨Ω, T⟩ := ⟨f, h⟩
  rw [w.cl_snd, w.cl_snd, ← map_sub, ← t.prim.inner_map_map, w.prim_prim t (T.isChange _) rfl, v.prim_prim t (v.trans t) rfl, ← s.prim_prim (i.upow 𝒰).change (v.trans t) rfl]
  exact inner_ultrapower_prim_eq_zero (f := i) a.isTrue a.orth 𝒰 _

end Agree
end

variable {K F : Ground} {e : K.Hom F} {A₀ A : Multi} {base : A₀.Hom A} {j : ℕ} {high : F.Hom (A.ground j)}

variable (e base high) in
structure View where
  I : Type
  𝒰 : Ultrafilter I
  σ₀ : SitedFieldEmbedding A₀.k (FieldUltrapower 𝒰 K.k)
  σ : SitedFieldEmbedding A.k (FieldUltrapower 𝒰 F.k)
  comm : σ.comp base.emb = (e.emb.upow 𝒰).comp σ₀
  diag : σ.comp high.emb = udiag 𝒰 F.k
  low : K.Hom (A₀.ground j)
  low_eq : base.emb.comp low.emb = high.emb.comp e.emb

namespace View
variable (v : View e base high) (Q : Residue e)

theorem square : (Q.near.emb.upow v.𝒰).comp (Q.base.emb.upow v.𝒰) = (Q.far.emb.upow v.𝒰).comp (e.emb.upow v.𝒰) := congrArg (·.emb) (Q.upow v.𝒰).comm

abbrev N : Multi := A₀.map ((Q.base.emb.upow v.𝒰).comp v.σ₀)
abbrev Ω : Multi := A.map ((Q.far.emb.upow v.𝒰).comp v.σ)
abbrev toN : A₀.Hom (v.N Q) := A₀.toMap _
abbrev far : A.Hom (v.Ω Q) := A.toMap _

theorem near_comm : (Q.near.emb.upow v.𝒰).comp (v.toN Q).emb = (v.far Q).emb.comp base.emb :=
  (congrArg (·.comp v.σ₀) (v.square Q)).trans (congrArg (Q.far.emb.upow v.𝒰).comp v.comm).symm

abbrev near : (v.N Q).Hom (v.Ω Q) := ⟨Q.near.emb.upow v.𝒰, fun i => ((v.toN Q).change i).cancel (((v.far Q).comp base).change i) (v.near_comm Q)⟩

theorem changeΩ : Q.Ω.S.IsChange ((v.Ω Q).S j) (udiag v.𝒰 _) :=
  Q.far.change.cancel (high.change.trans ((v.far Q).change j)) (Eq.trans (by simp) (congrArg (Q.far.emb.upow v.𝒰).comp v.diag).symm)

theorem cancel {l h τ} (s : base.emb.comp l = SitedFieldEmbedding.comp h e.emb) (c : v.σ.comp h = (e.emb.upow v.𝒰).comp τ) : τ.comp e.emb = v.σ₀.comp l :=
  SitedFieldEmbedding.ext fun _ _ X => (e.emb.upow v.𝒰).eq_iff.1 <| ((congrArg (v.σ <| · X) s).trans (congrArg (· (e.emb X)) c)).symm.trans (congrArg (· (l X)) v.comm)

theorem changeN : Q.N.S.IsChange ((v.N Q).S j) (udiag v.𝒰 _) :=
  Q.base.change.cancel (v.low.change.trans ((v.toN Q).change j)) <| SitedFieldEmbedding.ext fun _ _ X => by
    have a := congrArg (· (v.low.emb X)) v.comm; have b := congrArg (· X) v.low_eq; have c := congrArg (· (e.emb X)) v.diag
    have : v.σ₀ (v.low.emb X) = udiag v.𝒰 _ X := (e.emb.upow v.𝒰).eq_iff.1 (a.symm.trans ((congrArg (v.σ ·) b).trans (c.trans (by simp))))
    simp [this]

theorem far_high (α) : (v.far Q).cl j (high.cl α) = (v.changeΩ Q).cl (Q.far.cl α) :=
  Prod.ext rfl <| (high.change.prim_prim _ (Q.far.change.trans (v.changeΩ Q)) ((congrArg (Q.far.emb.upow v.𝒰).comp v.diag).trans (by simp)) _).trans
    (IsChange.prim_prim _ _ _ rfl _).symm

theorem near_cl (α) : (v.near Q).cl j ((v.changeN Q).cl α) = (v.changeΩ Q).cl (Q.near.cl α) :=
  Prod.ext rfl <| ((v.changeN Q).prim_prim ((v.near Q).change j) (Q.near.change.trans (v.changeΩ Q)) (by simp) _).trans (IsChange.prim_prim _ _ _ rfl _).symm

variable {Q} {α β : Q.Ω.S.SystemClass₂}

theorem agree_near (a : Agree Q.near.change α β) : Agree ((v.near Q).change j) ((v.changeΩ Q).cl α) ((v.changeΩ Q).cl β) := a.upow (v.changeN Q) ..

theorem agree_far (a : Agree Q.far.change α β) : Agree ((v.far Q).change j) ((v.changeΩ Q).cl α) ((v.changeΩ Q).cl β) := by
  have u := high.change.trans ((A.S j).isChange v.σ)
  rw [v.diag] at u
  exact (a.upow u ((A.S j).along _ rfl) _).restrict ((A.S j).isChange v.σ) _ rfl

variable (Q) in
theorem exists_other {i} (l : K.Hom (A₀.ground i)) (h : F.Hom (A.ground i)) (s : base.emb.comp l.emb = h.emb.comp e.emb) {τ}
    (c : v.σ.comp h.emb = (e.emb.upow v.𝒰).comp τ) : ∃ g : F.Hom ((v.N Q).ground i), ∀ α, (v.near Q).cl i (g.cl α) = (v.far Q).cl i (h.cl α) := by
  refine ⟨⟨(Q.base.emb.upow v.𝒰).comp τ, e.change.cancel (l.change.trans ((v.toN Q).change i)) (congrArg (Q.base.emb.upow v.𝒰).comp (v.cancel s c))⟩, fun α => ?_⟩
  exact Prod.ext rfl <| (IsChange.prim_prim _ _ (h.change.trans ((v.far Q).change i))
    ((congrArg (·.comp τ) (v.square Q)).trans (congrArg (Q.far.emb.upow v.𝒰).comp c).symm) _).trans (IsChange.prim_prim _ _ _ rfl _).symm

end View
end RankTwoForms.Hybrid
