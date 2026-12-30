import Gln.GaussianModel.SteinbergForms.Sheets.Valuations.Diagonal

noncomputable section

namespace SteinbergForms.Sheets
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField SteinbergRankThree.Constants Filter Topology
variable {L Ω k K : Lin} [World L] [GaussianFoundations.Integers.Large L] [Tensor Ω] [Tensor k] [Complete k] [IsRich k] [Tensor K] [Complete K] {Z Z' : GaussianFoundations.Flow}
  {Θ : GaussianFoundations.Integers.Theta L} {N : GaussianFoundations.Integers.Cover Θ Z} {ι κ : Type} [Finite ι] [Finite κ] (𝓔 : Enlargement N k K)

theorem Valuations.exists_theta : ∃ (K₀ : Lin) (_ : Tensor K₀) (_ : Complete K₀) (𝓕 : Enlargement Θ.cover k K₀) (h : SitedFieldEmbedding K₀ K), IsGaloisExt h.range ⊤ ∧
    (∀ {ι : Type} [Finite ι] (Y : k.Sub ι), h (𝓕.const Y) = 𝓔.const Y) ∧ ∀ {ι : Type} [Finite ι] {A : L.Sub ι}, Θ.field A → h (𝓕.old A) = 𝓔.old A := by
  obtain ⟨K₀, _, _, 𝓕, e⟩ := exists_enlargement Θ.cover 𝓔.base
  obtain ⟨h, c, -, o⟩ := 𝓕.exists_hom 𝓔 (f := Z.toLine.1) ⟨N.le, Z.toLine.surjective, fun _ => rfl, fun _ _ => Θ.cover.apply_eq N.toAbove rfl⟩ (.id k) (by simp [e])
  replace c {ι : Type} [Finite ι] (Y : k.Sub ι) : h (𝓕.const Y) = 𝓔.const Y := congr($c Y)
  have := 𝓕.isRich_holds
  refine ⟨_, _, ‹_›, 𝓕, h, ?_, c, o _ _⟩
  convert (N.galExt.isGaloisExt.hasRoots (F := h.range) (GaussianFoundations.Integers.rich Θ.constants_le) 𝓔.old fun _ _ X m => o _ X m ▸ h.range_self _).isGaloisExt h.rich_range.1
  exact (top_unique (𝓔.generate.ge.trans (sup_le_sup_right (𝓔.const.range_le.2 fun _ _ Y => c Y ▸ h.range_self _) _))).symm

theorem exists_emb_of_theta [Complete Ω] (e : Maass.PPoint N.field Ω) (j : SitedFieldEmbedding k Ω)
    (emb : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X Y : L.Sub ι⦄, Θ.field X → Θ.field Y → rk (X ⊔ Y) ≤ rk (e X ⊔ e Y))
    (gen : ∀ ⦃ι : Type⦄ [Finite ι] ⦃A : L.Sub ι⦄, Θ.field A → ∀ Y, rk (e A ⊓ j Y) = rk (𝓔.old A ⊓ 𝓔.const Y)) :
    ∃ i : SitedFieldEmbedding K Ω, i.comp 𝓔.const = j ∧ ∀ (ι : Type) [Finite ι] (A : L.Sub ι), N.field A → i (𝓔.old A) = e A := by
  obtain ⟨_, _, _, 𝓕, h, gal, c, o⟩ := Valuations.exists_theta 𝓔
  have := 𝓕.isRich_holds
  obtain ⟨i, rfl, s⟩ := 𝓕.exists_emb (ξ := (e.restrict N.le).toPartialFieldEmb emb) (j := j) fun _ _ A a Y => (gen a Y).trans (by rw [← c, ← o a, ← Hom.map_inf, Emb.rk_eq])
  obtain ⟨r, inv⟩ := h.exists_inverse
  obtain ⟨_, _, _, J, τ, t⟩ := gal.extend h.rich_range (i.compPartialFieldEmb r)
  replace t {ι : Type} [Finite ι] (X : Lin.Sub _ ι) : τ (h X) = J (i X) := by simpa [inv] using t (h.range_self X)
  obtain ⟨g, u⟩ := N.galExt.action.conjugate (τ.total.compPartialFieldEmb 𝓔.old).toSitedFieldEmbedding.toPoint (e.push J).toPoint fun _ _ X m => by
    have m : Θ.field (N.field.incl X) := N.galExt.fixed_action.le m
    change J (e (N.field.incl X)) = τ (𝓔.old (N.field.incl X))
    rw [← o m, t, s _ _ m]; rfl
  have old {ι : Type} [Finite ι] {A : L.Sub ι} (a : N.field A) : τ (𝓔.act g (𝓔.old A)) = J (e A) := by
    obtain ⟨X, rfl⟩ := N.field.exists_incl a; simpa [𝓔.act_original _ a] using (u X).symm
  have const {ι : Type} [Finite ι] (Y : k.Sub ι) : τ (𝓔.act g (𝓔.const Y)) = J (i (𝓕.const Y)) := by rw [𝓔.act_const, ← c, t]
  obtain ⟨x, l⟩ := J.exists_lift (τ.total.comp (𝓔.act g)) fun _ _ X => 𝓔.generate.ge.trans (c := J.range.preimage (τ.total.comp (𝓔.act g)))
    (sup_le (𝓔.const.range_le.2 fun _ _ Y => ⟨_, trivial, (const Y).symm⟩) (by rintro _ _ _ ⟨A, a, rfl⟩; exact ⟨_, trivial, (old a).symm⟩)) trivial
  exact ⟨x, SitedFieldEmbedding.ext fun _ _ Y => J.eq_iff.1 ((l _).trans (const Y)), fun _ _ _ a => J.eq_iff.1 ((l _).trans (old a))⟩

theorem exists_emb_of_point [Complete Ω] (y : Galois.Point K Ω)
    (const : ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) Y, rk (Y.map f) ≤ rk ((y (𝓔.const Y)).map f))
    (keeps : ∀ ⦃ι : Type⦄ [Finite ι] ⦃A : L.Sub ι⦄ Y, Θ.field A → exc (𝓔.old A) (𝓔.const Y) ≤ exc (y (𝓔.old A)) (y (𝓔.const Y))) :
    ∃ i : SitedFieldEmbedding K Ω, ∀ {ι : Type} [Finite ι] (X : K.Sub ι), i X = y X := by
  have emb {F : Lin} [Tensor F] (y : Galois.Point F Ω) (h : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) Y, rk (Y.map f) ≤ rk ((y Y).map f)) :
      ∃ i : SitedFieldEmbedding F Ω, ∀ {ι : Type} [Finite ι] (X : F.Sub ι), i X = y X :=
    ⟨y.toSitedFieldEmbedding fun _ _ X Y => by simpa [← Lin.Sub.sup_eq_map] using h (.fst + .snd) (X.prod Y), fun _ => rfl⟩
  obtain ⟨_, _, _, 𝓕, h, -, c, o⟩ := Valuations.exists_theta 𝓔
  obtain ⟨i, e⟩ := emb (y.after h) (Valuations.rk_map_le 𝓕 _ (by simpa [c] using const) fun _ _ _ Y a => by simpa [c, o a, ← h.excess_hom_eq] using keeps Y a)
  simp only [Point.after_apply] at e
  obtain ⟨x, s, t⟩ := exists_emb_of_theta 𝓔 ((y.toPPoint ⊤).comp 𝓔.old.toPPoint fun _ _ _ _ => trivial) (i.comp 𝓕.const) (fun _ _ X Y a b => by
    change _ ≤ rk (y (𝓔.old X) ⊔ y (𝓔.old Y))
    rw [← o a, ← o b, ← e, ← e, ← Hom.map_sup, Emb.rk_eq, ← 𝓕.old.map_sup a b, 𝓕.old.rk_eq (Θ.field.sup a b)]) fun _ _ A a Y => by
    change rk (y (𝓔.old A) ⊓ i (𝓕.const Y)) = _
    rw [← o a, ← c, ← e, ← Hom.map_inf, ← Hom.map_inf, Emb.rk_eq, Emb.rk_eq]
  refine emb y (Valuations.rk_map_le 𝓔 y const fun _ _ A Y a => ?_)
  rw [← x.excess_hom_eq, t _ _ a, ← SitedFieldEmbedding.comp_apply, s]; simp [e, c]

theorem exists_isDiagonal [ValuedField Ω] {M : GaussianFoundations.Integers.Cover Θ Z'} {f} (r : Legs.Restricts N M f) (ξ : PartialFieldEmb N.field k) {x : SitedFieldEmbedding K Ω}
    (u : IsTrivialValuationOn (x.comp 𝓔.const)) (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃A : L.Sub ι⦄, M.field A → red (x (𝓔.old A)) = red (x (𝓔.const (ξ A)))) :
    ∃ g, f g = 1 ∧ IsDiagonal 𝓔 ξ (x.comp (𝓔.act g)) := by
  obtain ⟨g, e⟩ := N.galExt.conjugate_point 𝓔.old (𝓔.const.compPartialFieldEmb ξ) (red.comp x.toPoint) (red.comp x.toPoint) fun _ _ _ a => (h (M.le a)).symm
  obtain ⟨j, k⟩ := Valuations.exists_residue u
  refine ⟨g, M.faithful _ ((r.pos_eq _).trans g.2) fun _ _ A a => ?_, fun θ p _ _ _ _ f Y => by simpa [𝓔.act_const] using u p f Y,
    fun a => by simpa [𝓔.act_const, 𝓔.act_original _ a] using (e a).symm⟩
  rw [← ξ.eq_iff (r.le (M.act.mem _ a)) (r.le a), ← j.eq_iff, ← k, ← k]
  exact (h (M.act.mem _ a)).symm.trans (r.act_eq _ a ▸ (e (r.le a)).symm)

end SteinbergForms.Sheets
