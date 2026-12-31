import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.SpannedComplex
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.RoundingRows

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Transport.Rounding
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language GenericFibreTheory.Rational Rate.Roof
open FormsAsCovers.Tests.Mods (covers_ofFn)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {M : GrMod 𝒜 (ModuleCat.{0} R)} {Δ : Set G} (L : Rounding 𝔸 Δ M) {a b : G} {n : ℕ} {T : ModuleCat.{0} R}
  {s : Fin n → Form 𝒜} (deg : ∀ i, (s i).g = b - a) (no : 𝔸.NoZero (.range fun i => (s i).x))
include L deg no

theorem erank_quot (range : ∀ k ≤ n + 1, b - k • (b - a) ∈ Δ) (π : M.obj b ⟶ T) (z : ∀ i, M.act a b (s i).x ≫ π = 0) : erank π = 0 := by
  have ma : a ∈ Δ := by simpa using range 1
  have mb : b ∈ Δ := by simpa using range 0
  obtain ⟨g, rfl⟩ := add_left_surjective a b
  simp only [add_sub_cancel_left] at deg range
  obtain ⟨C, q, t⟩ := IsTri.cone (biproduct.desc fun i => L.cx.obj.times (s i).cen g)
  have k := hrank_add_le_length_mul (a := a - g) (η := 0) (covers_ofFn no _) (List.forall_mem_ofFn_iff.2 deg)
    (fun k l j p => (cohomologyLength_twist₂ ..).trans (L.hl_cx_eq_zero_of_ne (by convert range (k + 1) (by simpa using l) using 1; module) p.ne')) q <| List.forall_mem_ofFn_iff.2 fun i => by
      have := biproduct.ι _ i ≫= t.zero
      rw [biproduct.ι_desc_assoc, comp_zero] at this
      have e : times _ (s i).cen g = (𝔸.twist R g).map (L.cx.obj.times (s i).cen g) :=
        (cancel_mono ((𝔸.twistAdd R g g _ rfl).hom.app L.cx.obj)).1 ((toTwist_twist ..).trans (twist_map_toTwist ..).symm)
      rw [comp_times, e, ← Functor.map_comp, this]; simp
  obtain ⟨e, act⟩ := exists_row_twist L.cx.obj a g 0
  have := serreQuotientRank_add_le (f := (Row 𝔸 R a 0).map (biproduct.desc fun i => L.cx.obj.times (s i).cen g)) (p := e.hom ≫ (L.rowIso mb).inv ≫ (toQuot R).map π) <| by
    rw [biproduct.desc_eq, Functor.map_sum, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Functor.map_comp, Category.assoc, ← Category.assoc _ e.hom, act, (Iso.eq_inv_comp _).2 (L.rowIso_act ma mb _)]
    simp [← Functor.map_comp, z]
  grw [sub_add_cancel] at k
  grw [← hrank_eq, ← Rate.Roof.hl_eq_serreQuotientLength, cohomologyLength_eq_hrank_add t, k, mul_zero, serreQuotientRank_epi_comp, serreQuotientRank_epi_comp, serreQuotientRank_map] at this
  exact le_zero_iff.1 (ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top (cohomologyLength_ne_top₂ ((Shear.tw 𝔸 R g).obj L.cx).2 a 0) (hrank_le_tgt ..)) this)

theorem erank_sub (range : ∀ k ≤ n + 1, a + k • (b - a) ∈ Δ) (ι : T ⟶ M.obj a) (z : ∀ i, ι ≫ M.act a b (s i).x = 0) : erank ι = 0 := by
  have ma : a ∈ Δ := by simpa using range 0
  have mb : b ∈ Δ := by simpa using range 1
  obtain ⟨g, rfl⟩ := add_left_surjective a b
  simp only [add_sub_cancel_left] at deg range
  obtain ⟨C, q, t⟩ := IsTri.cocone (biproduct.lift fun i => L.cx.obj.times (s i).cen g)
  have k := hrank_earlier (a := a) (η := 0) (covers_ofFn no _) (List.forall_mem_ofFn_iff.2 deg) (fun k l j p => L.hl_cx_eq_zero_of_ne (range k (by simpa using l)) p.ne) q <|
    List.forall_mem_ofFn_iff.2 fun i => by
      have := t.zero =≫ biproduct.π _ i
      rw [Category.assoc, biproduct.lift_π, zero_comp] at this
      rw [this]; simp
  obtain ⟨e, act⟩ := exists_row_twist L.cx.obj a g 0
  have := serreQuotientRank_add_le (f := (toQuot R).map ι ≫ (L.rowIso ma).hom) (p := (Row 𝔸 R a 0).map (biproduct.lift fun i => L.cx.obj.times (s i).cen g)) <| by
    rw [biproduct.lift_eq, Functor.map_sum, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Functor.map_comp, e.eq_comp_inv.2 (act _), (Iso.eq_inv_comp _).2 (L.rowIso_act ma mb _)]
    simp [← Functor.map_comp_assoc, z]
  grw [← hrank_eq, ← Rate.Roof.hl_eq_serreQuotientLength, cohomologyLength_eq_hrank_add t, k, mul_zero, serreQuotientRank_comp_mono, serreQuotientRank_map] at this
  exact le_zero_iff.1 (ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top (cohomologyLength_ne_top₂ L.fin a 0) (hrank_le_src ..)) this)

theorem spans (range : ∀ k ≤ n + 1, b - k • (b - a) ∈ Δ) : moduleLength R (M.obj b ⧸ ⨆ i, (M.act a b (s i).x).hom.range) = 0 :=
  (imageLength_of_epi (ModuleCat.ofHom (Submodule.mkQ _))).symm.trans <| L.erank_quot deg no range _ fun i => ConcreteCategory.hom_ext _ _ fun v =>
    (Submodule.Quotient.mk_eq_zero (⨆ i, (M.act a b (s i).x).hom.range)).2 (Submodule.mem_iSup_of_mem i ⟨v, rfl⟩)

theorem separates (range : ∀ k ≤ n + 1, a + k • (b - a) ∈ Δ) : moduleLength R ↥(⨅ i, (M.act a b (s i).x).hom.ker) = 0 :=
  (imageLength_of_mono (ModuleCat.ofHom (Submodule.subtype _))).symm.trans <| L.erank_sub deg no range _ fun i => ConcreteCategory.hom_ext _ _ fun v =>
    (Submodule.mem_iInf _).1 v.2 i

end FormsAsCovers.Summit.Transport.Rounding
