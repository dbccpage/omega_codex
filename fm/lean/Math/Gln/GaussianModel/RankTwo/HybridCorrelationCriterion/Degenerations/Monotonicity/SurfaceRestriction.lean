import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Degeneration
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.ProductMaps
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.FlatSystems.Main

noncomputable section
namespace RankTwoForms.Hybrid.Falling
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Multi
variable {A C C' : Multi} {f : A.Hom C} {f' : A.Hom C'} {R T : Set Site} {n : ℕ} {ι : Type} [Finite ι]

def slice (A : Multi) (j : Fin n) : PartialFieldEmb (A.field n) (Fun (MultiSurfaceFunctions n A.k)) := (A.exists_slice j).choose

theorem isSlice (A : Multi) (j : Fin n) : IsSlice (A.diag _) j (slice A j) := (A.exists_slice j).choose_spec.1

theorem slice_map (f : A.Hom C) (j : Fin n) {Y : (MultiSurfaceFunctions n A.k).Sub ι} (y : A.field n Y) : slice C j (MultiSurfaceFunctions.map n f.emb Y) = Fun.map (MultiSurfaceFunctions.map n f.emb) (slice A j Y) := by
  let τ := ((MultiSurfaceFunctions.map n f.emb).comp (A.field n).incl).transfer ((Fun.map (MultiSurfaceFunctions.map n f.emb)).comp ((slice A j).after _ fun _ _ => (A.field n).incl_mem))
  have iff {ι : Type} [Finite ι] {Y : (MultiSurfaceFunctions n A.k).Sub ι} (y : A.field n Y) :
      ((slice C j).equalizer τ).preimage (MultiSurfaceFunctions.map n f.emb) Y ↔ slice C j (MultiSurfaceFunctions.map n f.emb Y) = Fun.map (MultiSurfaceFunctions.map n f.emb) (slice A j Y) := by
    obtain ⟨Y, rfl⟩ : ∃ X, (A.field n).incl X = Y := ⟨(A.field n).toLin Y, by simp [y]⟩
    rw [SubField.preimage_apply, PartialFieldEmb.equalizer_apply, and_iff_right ⟨f.field y, SitedFieldEmbedding.range_self _ Y⟩]
    exact Eq.congr_right (SitedFieldEmbedding.transfer_apply (X := Y) ..)
  refine (iff y).1 (field_le (fun _ _ X => (iff (field_const _)).2 ?_) (fun i _ _ Y y => (iff (field_value y)).2 ?_) y)
  · rw [MultiSurfaceFunctions.map_const, (isSlice ..).const, (isSlice ..).const]; simp
  have y' : (C.S i).V.field (Fun.map f.emb Y) := (f.change i).field_eq ▸ Surf.fieldOver_map y
  rw [MultiSurfaceFunctions.map_value]
  obtain rfl | ne := eq_or_ne i j
  · rw [(isSlice ..).same y, (isSlice ..).same y']
    obtain ⟨Y, _, rfl⟩ := exists_ultralimit_eq Y; simp
  rw [slice, slice, (A.exists_slice j).choose_spec.2 ne y, (C.exists_slice j).choose_spec.2 ne y', Fun.map_const, MultiSurfaceFunctions.map_value]

theorem excess_degeneration_sup_le {E k k' : Lin} [Tensor E] [Tensor k] [Tensor k'] {f : SitedFieldEmbedding E k} {f' : SitedFieldEmbedding E k'} (δ : Deg f f' R) {a} {X Y : k.Sub Unit}
    (d : Disjoint T R) (x : On Rᶜ X) (r : On Rᶜ Y) (y : On Tᶜ Y) (o : On T a) : exc (δ X) (f' a ⊔ δ Y) ≤ exc X (f a ⊔ Y) := by
  rw [sup_comm, sup_comm _ Y, ← δ.toDegenerates.map_sup d r y o]
  exact δ.exc_value_le₂ x (Class.sup _ r (f.on (On.compl o d.symm)))

variable (δ : Deg f.emb f'.emb R)

theorem _root_.RankTwoForms.Hybrid.Deg.field {Y : (MultiSurfaceFunctions n C.k).Sub ι} (r : On Rᶜ Y) (y : C.field n Y) : C'.field n (δ.upow _ Y) := by
  obtain ⟨Y, _, o, rfl⟩ := exists_ultralimit_on r
  rw [δ.degenerationUltrapower_ultralimit _ o, ← f'.fieldOver_eq]
  exact (A.isFunctions n).spec _ δ.countable δ.on δ.base o (f.fieldOver_eq n ▸ y)

theorem slice_deg (j : Fin n) {Y : (MultiSurfaceFunctions n C.k).Sub Unit} (r : On Rᶜ Y) (y : C.field n Y) : slice C' j (δ.upow _ Y) = (δ.upow _).upow _ (slice C j Y) := by
  have y' := δ.field r y
  have r' := (slice C j).toPPoint.on y r
  refine eq_of_le_of_rk_le (excess_eq_zero₂.1 (le_antisymm (Degree.le_of_small (5 * ·) fun ε e => ?_) (exc_nonneg ..)))
    (by rw [PartialRankEmbedding.rk_eq _ y', PSpec.rk_eq _ r]; exact ((PSpec.rk_eq _ r').trans (PartialRankEmbedding.rk_eq _ y)).le)
  obtain ⟨S, c, s⟩ := GaussianFoundations.exists_on Y
  obtain ⟨a, T, m, flat, -, d, oa, p⟩ := (A.isFunctions n).exists_presents (fun _ : Unit => (f.fieldOver_eq n).symm ▸ y) (c.union δ.countable) e
  obtain ⟨X, p, oX⟩ := p ()
  replace oX : On Rᶜ X := On.mono (oX _ r) (by sites)
  have s' := (δ.upow _).on r s
  have m' := f'.field m
  have p₁ := p.1
  rw [Slopes.pow_unit, Emb.rk_eq] at p₁
  have q : MultiSurfaceFunctions.Presents ε (MultiSurfaceFunctions.map n f'.emb a) (δ X) (δ.upow _ Y) := by
    refine ⟨?_, by rw [δ.rk_eq oX, PSpec.rk_eq _ r]; exact p.2⟩
    rw [Slopes.pow_unit, Emb.rk_eq, ← δ.degenerationUltrapower_diag _ oX]
    exact (excess_degeneration_sup_le (δ.upow _) (by sites) (SitedFieldEmbedding.on _ oX) r (by sites) oa).trans p₁
  have one := (excess_le_dist₂ ..).trans ((dist_comm ..).trans_le (q.dist_le (flat.map _) (On.indep s' (SitedFieldEmbedding.on _ oa) d)))
  rw [Slopes.pow_unit, Emb.rk_eq, ← (slice C' j).exc_apply_apply (Class.sup _ y' m') (Class.sup _ (field_const _) m'), PHom.map_sup _ y' m', PHom.map_sup _ (field_const _) m',
    slice_map f' j m, (isSlice ..).const] at one
  rw [← (slice C j).exc_apply_apply (field_const _) (Class.sup _ (f.field m) y), PHom.map_sup _ (f.field m) y, slice_map f j m, (isSlice ..).const] at p₁
  have ob : On T (slice A j a) := (slice A j).toPPoint.on m oa
  have two := (excess_degeneration_sup_le ((δ.upow _).upow _) (Y := slice C j Y) (by sites) (SitedFieldEmbedding.on _ (SitedFieldEmbedding.on _ oX)) r' ((slice C j).toPPoint.on y (by sites)) ob).trans p₁
  rw [toMap_emb] at one two
  rw [Deg.degenerationUltrapower_diag _ _ (SitedFieldEmbedding.on _ oX), δ.degenerationUltrapower_diag _ oX] at two
  have three := excess_inf_sup_of_on_compl₂ (N := slice C' j (δ.upow _ Y)) (A := (δ.upow _).upow _ (slice C j Y)) ((slice C' j).toPPoint.on y' s')
    (((δ.upow _).upow _).on r' ((slice C j).toPPoint.on y s)) (Class.top _) ((Fun.map (MultiSurfaceFunctions.map n f'.emb)).on (On.compl ob d))
  rw [inf_top_eq, excess_of_ge₂ le_top, Emb.rk_eq, PartialRankEmbedding.rk_eq _ m, sup_comm] at three
  simp only [rk_top, Nat.card_unique, Nat.cast_one] at one three
  have := three.ge.trans ((excess_triangle₄ ..).trans (add_le_add ((excess_mono₃ le_sup_left le_rfl).trans one) (le_of_eq_of_le (by simp [exc, sup_assoc]) two)))
  exact le_of_mul_le_mul_right (by linarith) (sub_pos.2 flat.pos)

end RankTwoForms.Hybrid.Falling
