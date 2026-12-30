import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Monotonicity.SurfaceRestriction
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Monotonicity.TiltedHeight
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Fibre.UltrapowerClasses
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Main

noncomputable section
namespace SteinbergRankThree.Descent.Steps
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter RankTwoForms RankTwoForms.Surf RankTwoForms.Hybrid RankTwoForms.Hybrid.Fibre
variable {A C C' : RankTwoForms.Ground} {f : A.Hom C} {f' : A.Hom C'} {R : Set Site} {I ι : Type} [Finite ι] {𝒰 : Ultrafilter I} (δ : Deg f.emb f'.emb R)

theorem field_map (f : A.Hom C) {Y : (Fun A.k).Sub ι} (y : A.S.V.field Y) : C.S.V.field (Fun.map f.emb Y) := f.change.toChange_apply Y ▸ f.change.toChange.field y

theorem field_deg {Y : (Fun C.k).Sub ι} (r : On Rᶜ Y) (y : C.S.V.field Y) : C'.S.V.field (δ.upow _ Y) := by
  obtain ⟨Y, _, o, rfl⟩ := exists_ultralimit_on r
  rw [δ.degenerationUltrapower_ultralimit _ o]
  exact f'.change.field_eq ▸ A.S.fieldOver_spec _ δ.countable δ.on δ.base o (f.change.field_eq ▸ y)

theorem subsheaf_deg {Y : (Fun C.k).Sub Unit} (r : On Rᶜ Y) (y : C.S.V.Subsheaf Y) : C'.S.V.Subsheaf (δ.upow _ Y) := by
  refine ⟨field_deg δ r y.1, fun i => ((Change.ht_le_iff (c := ht ((C.S.V.height i).emb Y))).2 fun Λ => ?_).1⟩
  have := Change.ht_le_iff.1 ⟨y.2 i, le_rfl⟩ Λ
  obtain rfl | p := Λ.eq_zero_or_pos
  · simpa using this
  · exact (δ.surf_tiltHt_le_of_subsheaf r y (Nat.cast_pos.2 p) i).1.trans this

theorem terms_deg_const {X : (FieldUltrapower 𝒰 C.k).Sub ι} (r : On Rᶜ X) :
    (terms 𝒰 C').toPartialFieldEmb (Fun.const _ (δ.upow 𝒰 X)) = (δ.upow _).upow 𝒰 ((terms 𝒰 C).toPartialFieldEmb (Fun.const _ X)) := by
  obtain ⟨X, _, o, rfl⟩ := exists_ultralimit_on r
  have := δ.hasLim o
  rw [δ.degenerationUltrapower_ultralimit _ o, (terms 𝒰 C').const, (terms 𝒰 C).const, Deg.degenerationUltrapower_ultralimit _ _ fun i => SitedFieldEmbedding.on _ (o i)]
  simp only [δ.degenerationUltrapower_diag _ (o _)]

theorem terms_deg {Y : (Fun (FieldUltrapower 𝒰 C.k)).Sub Unit} (r : On Rᶜ Y) (y : (C.upow 𝒰).S.V.field Y) :
    (terms 𝒰 C').toPartialFieldEmb ((δ.upow 𝒰).upow _ Y) = (δ.upow _).upow 𝒰 ((terms 𝒰 C).toPartialFieldEmb Y) := by
  have y' : (C'.upow 𝒰).S.V.field ((δ.upow 𝒰).upow _ Y) := field_deg (f := f.upow 𝒰) (f' := f'.upow 𝒰) (δ.upow 𝒰) r y
  have const {C : RankTwoForms.Ground} (X : (FieldUltrapower 𝒰 C.k).Sub Unit) : (C.upow 𝒰).S.V.field (Fun.const _ X) := (C.upow 𝒰).S.const_le (SitedFieldEmbedding.range_self _ X)
  have r' : On Rᶜ ((terms 𝒰 C).toPartialFieldEmb Y) := (terms 𝒰 C).toPPoint.on y r
  refine eq_of_le_of_rk_le (excess_eq_zero₂.1 (le_antisymm (Degree.le_of_small (5 * ·) fun ε e => ?_) (exc_nonneg ..)))
    (by rw [PartialRankEmbedding.rk_eq _ y', PSpec.rk_eq _ r]; exact ((PSpec.rk_eq _ r').trans (PartialRankEmbedding.rk_eq _ y)).le)
  obtain ⟨S, c, s⟩ := GaussianFoundations.exists_on Y
  obtain ⟨a, T, m, flat, -, d, oa, p⟩ := (A.upow 𝒰).S.exists_presents (f := f.emb.upow 𝒰) (Y := fun _ : Unit => Y)
    (fun _ => (f.upow 𝒰).change.field_eq.le y) (c.union δ.countable) e
  obtain ⟨X, p, oX⟩ := p ()
  replace oX : On Rᶜ X := On.mono (oX _ r) (by sites)
  have s' := ((δ.upow 𝒰).upow _).on r s
  have m₁ : (C.upow 𝒰).S.V.field (Fun.map (f.emb.upow 𝒰) a) := field_map (f.upow 𝒰) m
  have m' : (C'.upow 𝒰).S.V.field (Fun.map (f'.emb.upow 𝒰) a) := field_map (f'.upow 𝒰) m
  have p₁ := p.1
  rw [Slopes.pow_unit, Emb.rk_eq] at p₁
  have q : Fun.Presents ε (Fun.map (f'.emb.upow 𝒰) a) (δ.upow 𝒰 X) ((δ.upow 𝒰).upow _ Y) := by
    refine ⟨?_, by rw [PSpec.rk_eq _ oX, PSpec.rk_eq _ r]; exact p.2⟩
    rw [Slopes.pow_unit, Emb.rk_eq, ← (δ.upow 𝒰).degenerationUltrapower_diag _ oX]
    exact (Falling.excess_degeneration_sup_le ((δ.upow 𝒰).upow _) (by sites) (SitedFieldEmbedding.on _ oX) r (by sites) oa).trans p₁
  have one := (excess_le_dist₂ ..).trans ((dist_comm ..).trans_le (q.dist_le (flat.map _) (On.indep s' (SitedFieldEmbedding.on _ oa) d)))
  rw [Slopes.pow_unit, Emb.rk_eq, ← (terms 𝒰 C').exc_apply_apply (Class.sup _ y' m') (Class.sup _ (const _) m'), PHom.map_sup _ y' m', PHom.map_sup _ (const _) m',
    terms_map f' m, terms_deg_const δ oX] at one
  rw [← (terms 𝒰 C).exc_apply_apply (const _) (Class.sup _ m₁ y), PHom.map_sup _ m₁ y, terms_map f m] at p₁
  have ob : On T ((terms 𝒰 A).toPartialFieldEmb a) := (terms 𝒰 A).toPPoint.on m oa
  have two := (Falling.excess_degeneration_sup_le ((δ.upow _).upow 𝒰) (X := (terms 𝒰 C).toPartialFieldEmb (Fun.const _ X)) (Y := (terms 𝒰 C).toPartialFieldEmb Y) (by sites)
    ((terms 𝒰 C).toPPoint.on (const _) (SitedFieldEmbedding.on _ oX)) r' ((terms 𝒰 C).toPPoint.on y (by sites)) ob).trans p₁
  have three := excess_inf_sup_of_on_compl₂ (N := (terms 𝒰 C').toPartialFieldEmb ((δ.upow 𝒰).upow _ Y)) (A := (δ.upow _).upow 𝒰 ((terms 𝒰 C).toPartialFieldEmb Y)) ((terms 𝒰 C').toPPoint.on y' s')
    (((δ.upow _).upow _).on r' ((terms 𝒰 C).toPPoint.on y s)) (Class.top _) (((Fun.map f'.emb).upow 𝒰).on (On.compl ob d))
  rw [inf_top_eq, excess_of_ge₂ le_top, Emb.rk_eq, PartialRankEmbedding.rk_eq _ m, sup_comm] at three
  simp only [rk_top, Nat.card_unique, Nat.cast_one] at one three
  have := three.ge.trans ((excess_triangle₄ ..).trans (add_le_add ((excess_mono₃ le_sup_left le_rfl).trans one) (le_of_eq_of_le (by simp [exc, sup_assoc]) two)))
  exact le_of_mul_le_mul_right (by linarith) (sub_pos.2 flat.pos)

end SteinbergRankThree.Descent.Steps
