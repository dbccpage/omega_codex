import Gln.GaussianModel.MaassForms.Classes.Product.Heights

noncomputable section
namespace Maass.Product
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι μ : Type} [Finite μ] {A : Ω.Sub μ} {X : Sys Ω} (V : Product Ω ι) {i j : ι}
  {T : Frame Ω (V.curve i).G (V.curve i).P} {T' : Frame Ω (V.curve j).G (V.curve j).P}

theorem val_Γ_le (h : i ≠ j) (m' : T' ∈ V.frames j) (a : V.field A) (o' : On T'.sitesᶜ A) {y} (r : (V.ground i).Rational y) :
    (V.var i).val y ((V.var j).Γ T' A) ≤ (V.var j).Γ T' ((V.var i).val y A) := by
  have := (V.curve i).rich
  have k ψ : (V.var i).const (T'.K (Divisor.about ψ (V.var j).pt)) := V.fieldOn_K m' (R := {i}ᶜ) h.symm ψ
  have z := V.const_le_var i (V.const_K_zero m')
  have f {ν} [Finite ν] {B : Ω.Sub ν} := (V.var i).const_le (X := B)
  have g := (V.var_field i).ge (V.field_Γ T' A)
  have a' := (V.var_field i).ge a
  refine (V.var j).le_Γ (V.fieldOn_mono Set.sdiff_subset (V.fieldOn_val (R := {j}ᶜ) r ((V.var j).const_Γ T' A)))
    ((((V.var i).val y).mono g (f (Class.pow _ z)) ((V.var j).Γ_le T' A)).trans_eq ((V.var i).val_const y (Class.pow _ z))) ?_
  refine squeeze_zero (fun α => div_nonneg (div_nonneg (exc_nonneg ..) T'.unit_pos.le) α.mass_nonneg) (fun α => ?_)
    ((V.var j).tendsto_jets_Γ (V.frames_subset j m') (V.dom_iff.2 ⟨a, o'⟩))
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ T'.unit_pos.le) α.mass_nonneg
  have I E : Indep A (T'.K E) := Indep.symm ⟨_, T'.on_K E, o'⟩
  convert ((V.var i).val y).exc_value_le₂ (Y := T'.mark (α.about (V.var j).pt) A) g (Class.sup _ (Class.pow _ (f (k α))) (Class.inf _ a' (Class.pow _ (f z)))) using 2
  rw [Frame.mark, Frame.mark, PPoint.map_layer_pow _ a' (f z) (f (k α)) (I _) (I _) (T'.K_le _), (V.var i).val_const y z, (V.var i).val_const y (k α)]

theorem Γ_Γ_le (h : i ≠ j) (m : T ∈ V.frames i) (m' : T' ∈ V.frames j) (d : Disjoint T.sites T'.sites) (a : V.field A) (o : On T.sitesᶜ A)
    (o' : On T'.sitesᶜ A) : (V.var i).Γ T ((V.var j).Γ T' A) ≤ (V.var j).Γ T' ((V.var i).Γ T A) := by
  have := (V.curve i).rich
  have t := V.frames_subset i m
  have t' := V.frames_subset j m'
  have a' := (V.var_field i).ge a
  have d₁ : (V.var i).dom T ((V.var j).Γ T' A) :=
    V.dom_iff.2 ⟨V.field_Γ T' A, On.mono ((V.var j).on_Γ T' o) (Set.union_subset d.subset_compl_left le_rfl)⟩
  have d₂ : (V.var j).dom T' ((V.var i).Γ T A) :=
    V.dom_iff.2 ⟨V.field_Γ T A, On.mono ((V.var i).on_Γ T o') (Set.union_subset d.subset_compl_right le_rfl)⟩
  refine excess_eq_zero₂.1 (le_antisymm (le_of_forall_pos_le_add fun ε p => ?_) (exc_nonneg ..))
  obtain ⟨δ, q, near⟩ := (V.var j).excess_sections_le_of_excess t' d₂ (half_pos p)
  obtain ⟨M, c⟩ := (V.var i).dist_inf_mark_sections_le t (V.dom_iff.2 ⟨a, o⟩) q
  obtain ⟨M', c'⟩ := (V.var i).dist_inf_mark_sections_le t d₁ (half_pos p)
  obtain ⟨α, c, c', small, pos⟩ := ((c (max (max M M') 0 + 1)).and ((c' (max (max M M') 0 + 1)).and
    ((tendsto_mass_thin.eventually_le_const one_pos).and thin_mass_pos))).exists
  obtain ⟨s, r, ds, n₁, n₂⟩ := Morphisms.exists_disjoint_finset_orbit (V.ground i).base (max M M') pos small
  let Z (B : Ω.Sub μ) (s : Finset (V.curve i).P) := (T.K 0).pow μ ⊓ s.inf fun y => T.mark (α.about y) ((V.var i).val y B)
  have const {E} (e : (V.ground i).Div E) : (V.var j).dom T' ((T.K E).pow μ) ∧ (V.var j).Γ T' ((T.K E).pow μ) = (T.K E).pow μ ⊓ (T'.K 0).pow μ :=
    have c : V.const ((T.K E).pow μ) := Class.pow _ (Curve.Ground.const_K m e)
    have o : On T'.sitesᶜ ((T.K E).pow μ) := Class.pow _ (On.compl (T.on_K E) d.symm)
    ⟨V.dom_iff.2 ⟨V.const_le c, o⟩, (V.var j).Γ_const t' (V.const_le_var j c) o⟩
  have key (s : Finset _) (r : ∀ y ∈ s, (V.ground i).Rational y) :
      (V.var j).dom T' (Z A s) ∧ Z ((V.var j).Γ T' A) s ⊓ (T'.K 0).pow μ ≤ (V.var j).Γ T' (Z A s) := by
    have z := const (V.ground i).div_zero
    induction s using Finset.cons_induction with
    | empty => simp [Z, z]
    | cons y s _ ih =>
      rw [Finset.forall_mem_cons] at r
      have k := const (r.1.div α)
      have b : (V.var j).dom T' ((V.var i).val y A) := V.dom_iff.2 ⟨V.fieldOn_le _ (V.fieldOn_val r.1 a), PPoint.on _ a' o'⟩
      have mk : (V.var j).dom T' (T.mark (α.about y) ((V.var i).val y A)) := Class.sup _ k.1 (Class.inf _ b z.1)
      simp only [Z, Finset.inf_cons, inf_left_comm ((T.K 0).pow μ)]
      refine ⟨Class.inf _ mk (ih r.2).1, ?_⟩
      rw [(V.var j).Γ_inf t' mk (ih r.2).1, inf_inf_distrib_right]
      refine inf_le_inf ?_ (ih r.2).2
      have v := V.val_Γ_le h m' a o' r.1
      have v' := v.trans ((V.var j).Γ_le ..)
      rw [Frame.mark, sup_comm, sup_inf_assoc_of_le _ (inf_le_of_left_le v'), ← k.2]
      refine sup_le (le_trans ?_ ((V.var j).Γ_mono T' le_sup_right)) ((V.var j).Γ_mono T' le_sup_left)
      rw [(V.var j).Γ_inf t' b z.1, z.2]
      exact le_inf (inf_le_of_left_le v) (le_inf inf_le_right (inf_le_of_left_le v'))
  obtain ⟨k₁, k₂⟩ := key s fun _ m => by obtain ⟨g, rfl⟩ := r m; exact (V.ground i).rational_base.smul g
  have e₁ := near _ k₁ ((excess_le_dist₂ ..).trans (c s ds ⟨le_sup_left.trans n₁, n₂⟩))
  have e₂ := (excess_le_dist₂ ..).trans ((dist_comm ..).trans_le (c' s ds ⟨le_sup_right.trans n₁, n₂⟩))
  have le : (V.var i).Γ T ((V.var j).Γ T' A) ≤ (T'.K 0).pow μ := ((V.var i).Γ_mono T ((V.var j).Γ_le ..)).trans
    (((V.var i).Γ_const t (Class.pow _ (V.const_le_var i (V.const_K_zero m'))) (Class.pow _ (On.compl (T'.on_K 0) d))).trans_le inf_le_left)
  have e₃ : exc ((V.var i).Γ T ((V.var j).Γ T' A)) ((V.var j).Γ T' (Z A s)) ≤ ε / 2 := by
    refine (excess_mono₃ le_rfl k₂).trans (le_of_eq_of_le ?_ e₂)
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_left_comm, inf_of_le_left le, inf_comm]
  linarith [excess_triangle₄ ((V.var i).Γ T ((V.var j).Γ T' A)) ((V.var j).Γ T' (Z A s)) ((V.var j).Γ T' ((V.var i).Γ T A))]

theorem Γ_comm (h : i ≠ j) (m : T ∈ V.frames i) (m' : T' ∈ V.frames j) (d : Disjoint T.sites T'.sites) (a : V.field A) (o : On T.sitesᶜ A)
    (o' : On T'.sitesᶜ A) : (V.var i).Γ T ((V.var j).Γ T' A) = (V.var j).Γ T' ((V.var i).Γ T A) :=
  (V.Γ_Γ_le h m m' d a o o').antisymm (V.Γ_Γ_le h.symm m' m d.symm a o' o)

end Maass.Product
