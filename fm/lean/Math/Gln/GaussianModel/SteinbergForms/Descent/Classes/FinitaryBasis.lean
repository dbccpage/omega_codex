import Gln.GaussianModel.SteinbergForms.Descent.Classes.Basis
import Gln.GaussianModel.SteinbergForms.Descent.Classes.Finitary

noncomputable section

namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Topology MeasureTheory Cyc Legs

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E : Lin} [Tensor E] [Complete E] [IsRich E]
  {𝔰 : Scope C E} {𝓜 : Model 𝔰} [𝓜.S.Smooth] {e : 𝔾c → ℝ}

theorem exists_finitary_basis (abs : LanglandsGroupTheory.IsAbsolute C.N) (fin : ∀ t, RankTwoForms.finitary (O.codes.Θ.A t)) (int : Integrable e) (symm : ∀ g, e g⁻¹ = e g)
    (h : FiniteRank 𝓜 e) (part : RankTwoForms.IsPart (⊤ : SubField E))
    (merge : ∀ T : Tower C.N, ∃ (T' : Tower C.N) (σ : SitedFieldEmbedding T.K T'.K), Agrees (atLegs 𝓜 T.legs) σ (atLegs 𝓜 T'.legs) ∧ 
      ∀ ⦃ι : Type⦄ [Finite ι] (X : T.K.Sub ι), Merges (σ X)) {V} (n : V ∈ 𝓝 (1 : 𝔾c)) :
    ∃ B : Basis 𝓜 e, ∀ a, (B.y a).cell.supp ⊆ V ∧ ∃ Y, (B.y a).HasTerms (atLegs 𝓜 B.legs) Y := by
  obtain ⟨B, small, top⟩ := exists_basis_top abs fin int symm h n
  obtain ⟨T, σ, a, m⟩ := merge B.toTower
  obtain ⟨z, terms, c, gram⟩ := Bundles.exists_finitary B.le_atTop (fun _ _ A c => by
    obtain ⟨X, rfl⟩ := 𝔰.const.range_apply.1 (𝓜.const_eq.le c)
    rw [atLegs_const]; exact closure_finitary_map (T.legs.emb.comp 𝔰.incl) (closure_finitary_of_part part (X := X) trivial)) a m (fun a => ⟨_, B.isBundle a⟩) symm
  obtain ⟨T', j, base, cl, row⟩ := exists_large_tower (𝓜 := 𝓜) abs fin int T
  obtain ⟨τ, a⟩ := exists_tower_agrees 𝓜 j base
  obtain ⟨v, k⟩ := (c.map (a.upow _)).eventually.exists
  exact ⟨⟨T', B.𝒰, B.le_atTop, B.r, v, _, k, by rw [c.gram_map c (a.upow _), gram]; exact B.det_ne, cl, top _, row top⟩, fun i =>
    let ⟨e, _, h⟩ := terms i; ⟨(congrArg Cell.supp e).trans_le (small i), _, h.map a⟩⟩

end SteinbergForms.Descent
