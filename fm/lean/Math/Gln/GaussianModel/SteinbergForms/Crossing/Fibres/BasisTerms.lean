import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.FieldTower
import Gln.GaussianModel.SteinbergForms.Descent.Classes.FinitaryBasis

noncomputable section
namespace SteinbergForms.Crossing.Fibres
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology SteinbergForms.Legs SteinbergForms.Descent SteinbergForms.Cyc MeasureTheory
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E : Lin} [Tensor E] [Complete E] [IsRich E] {𝔰 : Scope C E} {𝓜 : Model 𝔰}
  {e : 𝔾c → ℝ}

variable (𝓜) in
def inside {K : Lin} [Tensor K] (i : SitedFieldEmbedding E K) : PartialFieldEmb 𝓜.v.const K := (𝔰.const.transfer i).restrict 𝓜.const_eq.le

@[simp] theorem inside_const {K : Lin} [Tensor K] (i : SitedFieldEmbedding E K) {ι : Type} [Finite ι] (X : E.Sub ι) : inside 𝓜 i (𝔰.const X) = i X := 𝔰.const.transfer_apply i

theorem agrees_of_const {K K' : Lin} [Tensor K] [Tensor K'] {j : PartialFieldEmb 𝓜.v.const K} {σ : SitedFieldEmbedding K K'} {j' : PartialFieldEmb 𝓜.v.const K'}
    (h : ∀ (ι : Type) [Finite ι] (X : E.Sub ι), σ (j (𝔰.const X)) = j' (𝔰.const X)) : Agrees j σ j' := fun _ _ _ c => by
  obtain ⟨X, rfl⟩ := 𝔰.const.range_apply.1 (𝓜.const_eq.le c); exact h ..

structure Cut (B : Basis 𝓜 e) extends B.toTower.Part where
  le : (B.legs.emb.comp 𝔰.incl).range ≤ field
  term : Fin B.r → ℕ → field.lin.Sub Unit
  ultralimitTerm (a) : ulim B.𝒰 (field.incl <| term a ·) = (B.y a).rel
  isBundle (a) : ∃ v, ((B.y a).at' (ulim B.𝒰 (term a))).IsBundle ((udiag B.𝒰 _).compPartialFieldEmb (inside 𝓜 (toPart.larger le).incl)) v

theorem exists_cut [𝓜.S.Smooth] (abs : LanglandsGroupTheory.IsAbsolute C.N) (fin : ∀ t, finitary (O.codes.Θ.A t)) (int : Integrable e) (symm : ∀ g, e g⁻¹ = e g) (h : FiniteRank 𝓜 e)
    (part : IsPart 𝔰.incl.range) {V} (n : V ∈ 𝓝 (1 : 𝔾c)) : ∃ B : Basis 𝓜 e, (∀ a, (B.y a).cell.supp ⊆ V) ∧ Nonempty (Cut B) := by
  replace part : IsPart (⊤ : SubField E) := .of_image 𝔰.incl part
  obtain ⟨B, small, top⟩ := exists_basis_top abs fin int symm h n
  obtain ⟨T, j, base, m⟩ := B.toTower.exists_merges
  obtain ⟨σ, a⟩ := exists_tower_agrees 𝓜 j base
  obtain ⟨z, terms, c, gram⟩ := Cyc.Bundles.exists_finitary B.le_atTop (fun _ _ A c => by
    obtain ⟨X, rfl⟩ := 𝔰.const.range_apply.1 (𝓜.const_eq.le c)
    rw [atLegs_const]; exact closure_finitary_map (T.legs.emb.comp 𝔰.incl) (closure_finitary_of_part part (X := X) trivial)) a
    (fun _ _ X _ s _ p => let ⟨Θ, Y, o, p, h⟩ := T.exists_turn m (σ X) s p; ⟨Θ, Y, p, o, h⟩) (fun a => ⟨_, B.isBundle a⟩) symm
  choose cell Y terms using terms
  choose d W v fin' descends using (terms · |>.descends)
  obtain ⟨P, le⟩ := T.exists_part m (P := (T.legs.emb.comp 𝔰.incl).range ⊔ ⨆ a, .gen (Y a) ⊔ ⨆ k, .gen (W a k))
    (.sup (Integers.Gauss.isPart_range part ((T.legs.emb.comp 𝔰.incl).toPartialFieldEmb ⊤)) (.iSup fun a => .sup (.gen (terms a).finite) (.iSup fun k => .gen (fin' a k))))
  simp only [sup_le_iff, iSup_le_iff, SubField.gen_le] at le
  obtain ⟨T', j, base, cl, row⟩ := exists_large_tower (𝓜 := 𝓜) abs fin int T
  obtain ⟨f⟩ := Legs.Tower.nonempty_hom j base
  have a : Agrees (atLegs 𝓜 T.legs) f.emb (atLegs 𝓜 T'.legs) := agrees_of_const (by simp [f.emb_legs])
  obtain ⟨v, k⟩ := (c.map (a.upow _)).eventually.exists
  choose t eq using fun a n => (P.map f).field.exists_incl ⟨_, (le.2 a).1 n, rfl⟩
  refine ⟨⟨T', B.𝒰, B.le_atTop, B.r, v, _, k, by rw [c.gram_map c (a.upow _), gram]; exact B.det_ne, cl, top _, row top⟩,
    fun i => (congrArg Cell.supp (cell i)).trans_le (small i), ⟨P.map f, (SitedFieldEmbedding.range_le _).2 fun _ _ X => ⟨_, le.1 (SitedFieldEmbedding.range_self _ X), f.emb_legs _⟩, t,
      fun a => ?_, fun a => ⟨_, descends a f.emb (P.map f).field.incl (agrees_of_const (by simp [f.emb_legs]))
        (fun k n => (P.map f).field.range_incl.ge ⟨_, (le.2 a).2 k n, rfl⟩) (eq a)⟩⟩⟩
  refine (congrArg (ulim _) (funext (eq a))).trans (.trans ?_ (congrArg (f.emb.upow _ ·) (terms a).ultralimitEqRel))
  simp

end SteinbergForms.Crossing.Fibres
