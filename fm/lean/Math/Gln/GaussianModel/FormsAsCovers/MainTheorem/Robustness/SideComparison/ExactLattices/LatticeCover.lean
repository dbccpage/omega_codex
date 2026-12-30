import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ExactLattices.FreeLattice
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.CoverRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.KoszulHomology

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost)
open scoped ENNReal

section
variable {G B 𝒮 K V : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike 𝒮 B] [AddSubgroupClass 𝒮 B] {𝒜 : G → 𝒮} [GradedRing 𝒜] [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V]
  {φ : B →+* Module.End Kᵐᵒᵖ V} {A C : Sub 𝒜 φ} {r : ℕ} (𝔸 : Axes 𝒜 r) {D β : G}

theorem exists_error {A' C' : Sub 𝒜 φ} (fin : A.IsFinite) (a : A' ≤ A) (c : C' ≤ C) :
    ∃ f : A'.sp C' ⟶ A.sp C, ∀ D, A'.row D = A.row D → A.row D ⊓ C'.row D = A.row D ⊓ C.row D → isoError (f.app D) = 0 := by
  obtain ⟨f, rank⟩ := (fin.mono a).exists_hom (u := .id) (C := C') (C' := C) fin (fun _ _ => rfl) (fun D => (Submodule.map_id _).trans_le (a D)) fun D => (Submodule.map_id _).trans_le (c D)
  refine ⟨f, fun D x y => ?_⟩
  rw [isoError_eq, rank, fin.len_sp_obj_eq_toReal, (fin.mono a).len_sp_obj_eq_toReal, Submodule.map_id, x, ← QuaternionForms.Gauge.self_inf _ _ (C'.row D), y, QuaternionForms.Gauge.self_inf]; ring

theorem koszulHomologyLength_congr_rows {A' C' : Sub 𝒜 φ} (fin : A.IsFinite) (fin' : A'.IsFinite)
    (h : ∀ k < r + 2, letI a := D + k • 𝔸.h; A'.row a = A.row a ∧ A.row a ⊓ C'.row a = A.row a ⊓ C.row a) : Ranks.koszulHomologyLength₃ 𝔸 (A'.sp C') D = Ranks.koszulHomologyLength₃ 𝔸 (A.sp C) D := by
  obtain ⟨f, x⟩ := exists_error fin (inf_le_left (b := A')) (inf_le_left (a := C) (b := C'))
  obtain ⟨g, y⟩ := exists_error fin' (inf_le_right (a := A)) (inf_le_right (a := C) (b := C'))
  have key {M N : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces Kᵐᵒᵖ)} (f : M ⟶ N) (z : ∀ k < r + 2, isoError (f.app (D + k • 𝔸.h)) = 0) : Ranks.koszulHomologyLength₃ 𝔸 M D = Ranks.koszulHomologyLength₃ 𝔸 N D :=
    eq_of_abs_sub_nonpos ((Ranks.abs_koszulHomologyLength_sub_le_sum_isoError f).trans_eq (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k m => z k (Finset.mem_range.1 m))))
  refine (key g fun k l => y _ ?_ ?_).symm.trans (key f fun k l => x _ ?_ ?_)
  all_goals first | rw [Sub.row_inf, (h k l).1, inf_idem] | simp only [(h k l).1]; rw [Sub.row_inf, inf_inf_distrib_left, (h k l).2, inf_idem] | rw [Sub.row_inf, inf_inf_distrib_left, (h k l).2, inf_idem]

theorem koszulDefect_site_eq (γ) {φ' : B →+* Module.End Kᵐᵒᵖ (Sited γ V)} {A' C' : Sub 𝒜 φ'} (fin : A.IsFinite) (same : ∀ x, φ' x = siteEnd γ (φ x)) (a : ∀ D, A'.row D = site γ (A.row (D + β)))
    (c : ∀ D, C'.row D = site γ (C.row (D + β))) : Ranks.koszulHomologyLength₃ 𝔸 (A'.sp C') D = Ranks.koszulHomologyLength₃ 𝔸 (A.sp C) (D + β) := by
  have fin' : A'.IsFinite := fun D => a D ▸ (Rk_site γ _ ⊥).trans_ne (fin _)
  rw [← ENNReal.ofReal_eq_ofReal_iff Ranks.koszulHomologyLength_nonneg₂ Ranks.koszulHomologyLength_nonneg₂, Hodge.koszulHomologyLength_eq_sum_homology, Hodge.koszulHomologyLength_eq_sum_homology]
  refine Finset.sum_congr rfl fun p _ => ?_
  have gauge {V : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] (U W : Submodule Kᵐᵒᵖ V) : ParametrisedFamilies.gauge Kᵐᵒᵖ U W = Rk U W :=
    (Rk.top_bot_subtype (U.map W.mkQ)).trans (by rw [Rk.map_bot, Submodule.ker_mkQ])
  simp only [Inner.homology_subquotient_eq_mod fin, Inner.homology_subquotient_eq_mod fin', Compare.homol_mod, gauge, same, a, c, add_right_comm _ _ β, sub_add_eq_add_sub _ _ β]
  have e (p q) (v : _ → V) : Compare.diff (fun i => siteEnd γ (φ (𝔸.x i))) p q v = Compare.diff (φ <| 𝔸.x ·) p q v := funext fun _ => by
    rw [Compare.diff_apply (V := V)]; exact Compare.diff_apply (V := Sited γ V) ..
  exact (Free.Rk_transport (M := _ → Sited γ V) (N := _ → V) (MulSemiringAction.toRingEquiv 𝔖 K γ) (.refl _) (fun _ _ => rfl)
    (fun _ => by simp only [Submodule.mem_inf, Submodule.mem_comap, e]; rfl) fun _ => by simp only [Submodule.mem_sup, Submodule.mem_map, e]; rfl).symm
end

variable {P : Type} [Divisors P] {d K n : ℕ} {X : Summit.Model P d} {c : Numbers} {η : ℝ}

theorem _root_.FormsAsCovers.Summit.Robustness.Inner.Cover.InNefDegreeRange.cvx {C : Inner.Cover X} {k D} (h : C.InNefDegreeRange 0 k D) : Cvx D ∧ Cvx (k • C.p - D) := ⟨h.nef le_rfl, h.2⟩

abbrev twistCover (C : Inner.Cover X) {β : Deg C.H} (cv : Cvx β) : Inner.Cover X := { C with
  Γ := Inner.shift C.Γ β
  Rel := Inner.shift C.Rel β
  keeps := fun _ _ _ x y k => C.keeps (Cvx.add x cv) (Cvx.add y cv) (k.mono (add_sub_add_right_eq_sub ..).ge)
  keeps' := fun _ _ _ x y k => C.keeps' (Cvx.add x cv) (Cvx.add y cv) (k.mono (add_sub_add_right_eq_sub ..).ge)
  finite := fun _ => C.finite _
  le := fun _ => C.le _ }

def Part.ground {V : Type} {Y : X.Over} {H} [AddCommGroup V] [Module Y.Cᵐᵒᵖ V] {ρ : Y.Fn →+* Module.End Y.Cᵐᵒᵖ V} (N : Part H ρ) (J) :
    Sub (X.self.all.deg H) ((onGround J ρ).comp X.self.all.value) := ⟨N.row, fun _ _ _ m => N.maps (pull_mem Y J (value_mem m))⟩

namespace Level
variable {Y Y' : X.Over} {H : (convex P).Convex} {D : Deg H} {δ : ℝ} {g : Degrees X H} {𝒵 : Set (P → ℝ)} {M : Bool → Y.Mod H} {R : ∀ a, Submodule Y.Cᵐᵒᵖ ((total M).obj a)}
  (S : Level g c δ 𝒵 R Y'.flat n (26 * c.range d) c.ω) (J : Site ↪ Site) (γ : 𝔖) (j : Bool) (w : Window g c.T) (ξ : {β : Deg H // Cvx β ∧ Cvx (g.p - β)})

abbrev trueCover : Values.TrueCover X.self where
  𝕋 := Diagonal.flatGroundFieldEmbedding Y'
  V := Sited γ S.V
  Γ := (S.upper.twist ξ.1).read J γ
  Rel := ((S.lower j).twist ξ.1).read J γ
  p := g.p
  q := w.q
  e := w.e
  ρ := (reading J γ S.ρ).comp X.self.fn
  eq _ := rfl
  keeps _ _ _ _ y k := by
    rw [RingHom.comp_apply, reading_fn_eq_siteEnd]; exact S.broad_upper ((pull_broad J k).mono (add_sub_add_right_eq_sub ..).ge) (w.cvx (Cvx.add y ξ.2.1))
  keeps' _ _ _ _ y k := by
    rw [RingHom.comp_apply, reading_fn_eq_siteEnd]; exact S.broad_lower j ((pull_broad J k).mono (add_sub_add_right_eq_sub ..).ge) (w.cvx (Cvx.add y ξ.2.1))
  finite _ := (Rk_site γ _ ⊥).trans_ne (S.upper.ne_top _ ⊥)
  le _ _ := And.left
  ample := g.ap _
  nonneg := w.nonneg
  e_nef := w.e_nef
  e_le := w.e_le
  q_le := (g.le.add w.q_le).nef

variable {S J γ j w ξ} {k x : ℝ}

theorem mem_interval_twist (J') (h : (S.trueCover J γ j w ξ).cover.InNefDegreeRange 0 k D) {k'} (l : k + 1 ≤ k' := by push_cast; linarith) : (S.cover J' j w).InNefDegreeRange 0 k' (D + ξ.1) :=
  ⟨(h.cvx.1.add ξ.2.1).nef, ((h.cvx.2.add ξ.2.2).add (g.cp.smul (sub_nonneg.2 l))).nef⟩

theorem rows_eq (h : (S.cover J j w).InNefDegreeRange 0 c.K D) : S.upper.row D = (S.lattice J).row D ∧ (S.lower j).row D = (S.kernel J j).row D :=
  have x := w.cvx (h.nef le_rfl)
  ⟨(S.upper_eq x).trans (S.lattice_eq J x).symm, (S.lower_eq j x h.2).trans (S.kernel_eq J j x h.2).symm⟩

theorem image_eq (J') (h : (S.trueCover J γ j w ξ).cover.InNefDegreeRange 0 k D) (pos : 0 ≤ x) (l : k + 1 + x ≤ c.K) :
    (S.trueCover J γ j w ξ).cover.image D x = (S.cover J' j w).image (D + ξ.1) x := congrArg ENNReal.toReal <| (Rk_site γ ..).trans <|
  congrArg₂ _ (rows_eq (mem_interval_twist J' h)).1 ((congrArg (S.lower j).row (add_right_comm ..)).trans (rows_eq (((mem_interval_twist J' h le_rfl).shift pos).mono le_rfl l)).2)

set_option maxHeartbeats 800000 in
theorem fits_true (h : (twistCover (S.cover J j w) ξ.2.1).Fits K η) (long : K + d + 5 ≤ c.K) : (S.trueCover J γ j w ξ).cover.Fits K η := by
  have d0 := d.cast_nonneg (α := ℝ)
  have image {D} (m : (S.trueCover J γ j w ξ).cover.InNefDegreeRange 0 (K + 4) D) : (S.trueCover J γ j w ξ).cover.image D 0 = (twistCover (S.cover J j w) ξ.2.1).image D 0 :=
    (image_eq J m le_rfl (by linarith)).trans (Inner.Cover.image_zero.trans (Inner.Cover.image_zero (C := twistCover (S.cover J j w) ξ.2.1)).symm)
  refine ⟨fun D m => (image m).trans_le (h.le ⟨m.1, m.2⟩), fun D D' x m m' => ?_, fun A D D' le m m' am => ?_, fun D m => le_of_eq_of_le ?_ (h.flaw ⟨m.1, m.2⟩)⟩
  · rw [image m, image m']; exact h.step ⟨m.1, m.2⟩ ⟨m'.1, m'.2⟩
  · let A' : Sub (X.self.all.deg H) (S.act J) := ⟨fun D => (site γ).symm (A.row D), fun a b x i v k => by
      have := A.stable i k
      rwa [RingHom.comp_apply, RingHom.comp_apply, reading_fn_eq_siteEnd] at this⟩
    have eq {D} (m : (S.trueCover J γ j w ξ).cover.InNefDegreeRange 0 (K + 4) D) : Rk (A.row D) ((S.trueCover J γ j w ξ).cover.Rel.row D) =
        Rk ((A' ⊓ Inner.shift (S.lattice J) ξ.1).row D) ((Inner.shift (S.kernel J j) ξ.1).row D) :=
      have e := rows_eq (mem_interval_twist J m)
      (Rk_site γ (A'.row D) _).trans (congrArg₂ _ (inf_of_le_left (le_trans (b := S.upper.row _) (le D) e.1.le)).symm e.2)
    dsimp only
    rw [eq m, eq m']; exact h.later inf_le_right ⟨m.1, m.2⟩ ⟨m'.1, m'.2⟩ am
  have fin : ((S.upper.twist ξ.1).ground J).IsFinite := fun _ => S.upper.ne_top _ ⊥
  refine (koszulDefect_site_eq _ (C := ((S.lower j).twist ξ.1).ground J) (β := 0) γ fin (fun _ => reading_fn_eq_siteEnd J γ _) (fun _ => by rw [add_zero]; rfl) fun _ => by rw [add_zero]; rfl).trans ?_
  rw [add_zero]
  refine koszulHomologyLength_congr_rows _ (fun _ => S.finite J _) fin fun k l => ?_
  have : (k : ℝ) < d + 2 := mod_cast l
  have e := rows_eq (mem_interval_twist J ((m.add ((Inner.Cover.mem_interval_p _).smul k.cast_nonneg)).mono (by simp) le_rfl))
  rw [Nat.cast_smul_eq_nsmul] at e
  rw [IsAmple.axes_h]; exact ⟨e.1, congrArg _ e.2⟩

variable (X K) in
theorem eventually_true [NeZero d] (z : 0 < η) : ∀ᶠ ε in 𝓝[>] 0, ∀ {c : Numbers} {Y} {Y' : X.Over} {H} {g : Degrees X H} {δ 𝒵 n} {M : Bool → Over.Mod Y H}
    {R : ∀ a, Submodule Y.Cᵐᵒᵖ ((total M).obj a)} (S : Level g c δ 𝒵 R Y'.flat n (26 * c.range d) c.ω) (J γ j w ξ), c.η ≤ ε → cost d 1 * c.s ≤ 1 → K + d + 5 ≤ c.K →
    (S.trueCover J γ j w ξ).cover.Fits K η := (Inner.eventually_fits X K z).mono fun ε h c _ _ H g _ _ _ _ _ S J γ j w ξ small one far => by
  have d0 := d.cast_nonneg (α := ℝ)
  obtain ⟨_, k⟩ := (eventually_complex X).exists
  obtain ⟨E, k⟩ := k S J j
  obtain ⟨_, u, v, near⟩ := k.span
  have dom : In 1 g.p ξ.1 := .of ξ.2.1 ξ.2.2.congr
  refine fits_true (h (twistCover (S.cover J j w) _) ((FormsAsCovers.Shear.tw _ _ ξ.1).obj E) ((GrMod.twistF _ _ _).map u ≫ (Inner.nonempty_shift (S.finite J) _ _).some.inv)
    ((GrMod.twistF _ _ _).map v ≫ (Rate.Fast.rows_tw 0 _ E).some.inv) ((Transport.size_tw (A := X.self.all.rich H) (g.ap _).nef dom E).trans
      ((mul_le_mul_of_nonneg_left k.size (Transport.cost_twist_constant_pos ..).le).trans one)) (fun D m => ?_) fun D m => ?_) far
  · exact ((Summit.Products.Rough.irreg_twist E ..).trans (k.regular ((In.add m dom).mono g.cp (by nlinarith)))).trans_le (c.η0.le.trans small)
  have iso {A B C : GrMod (X.self.all.deg H) (GenericFibreTheory.Rational.Spaces (S.cover J j w).Fᵐᵒᵖ)} (f : A ⟶ B) (e : C ≅ B) : isoError ((f ≫ e.inv).app D) ≤ isoError (f.app D) :=
    (isoError_comp_le (f.app D) (e.inv.app D)).trans_eq (by rw [isoError_of_isIso (e.inv.app D), add_zero])
  exact (add_le_add (iso ..) (iso ..)).trans ((near _ (w.cvx (m.cvx.1.add ξ.2.1))
    ((m.cvx.2.add ξ.2.2).add (g.cp.smul (sub_nonneg.2 far))).congr).trans small)

end Level

theorem isInner_true {ι : Type} {𝒰 : Ultrafilter ι} {Y Y' : ι → X.Over} {H : ι → _} {g : ∀ i, Degrees X (H i)} {δ : ι → ℝ} {𝒵 : ι → _} {M : ∀ i, Bool → (Y i).Mod (H i)}
    {R : ∀ i a, Submodule (Y i).Cᵐᵒᵖ ((total (M i)).obj a)} {S : ∀ i, Level (g i) c (δ i) (𝒵 i) (R i) (Y' i).flat n (26 * c.range d) c.ω} {J J' γ j a} {ξ : ∀ _ : ι, _}
    {w : ∀ i, Window (g i) c.T} (h : Inner.IsInner (K + 1) η a 𝒰 fun i => (S i).cover J' j (w i)) (fits : ∀ i, ((S i).trueCover J γ j (w i) (ξ i)).cover.Fits K η) (long : K + 5 ≤ c.K) :
    Inner.IsInner K η a 𝒰 fun i => ((S i).trueCover J γ j (w i) (ξ i)).cover := by
  have := h.nonneg; have := h.le; have := h.small
  refine ⟨⟨h.pos, .of_forall fits, h.edge, (h.steady.and self_mem_nhdsWithin).mono fun θ k => k.1.mono fun i l D m => ?_⟩, h.nonneg, h.le, h.small, h.flat.mono fun i l D m u x v y => ?_⟩
  · have cv := m.cvx.1.add (ξ i).2.1
    have eq {D} (x : Cvx D) := ((S i).upper_eq ((w i).cvx x)).trans ((S i).lattice_eq J' ((w i).cvx x)).symm
    exact ((Rk_site γ ..).trans (congrArg₂ _ ((congrArg (S i).upper.row (add_right_comm ..)).trans (eq (cv.add (Cvx.smul ((S i).cover J' j (w i)).q_nef (le_of_lt k.2))))) (eq cv))).trans_le
      (l _ (Level.mem_interval_twist J' m))
  rw [Level.image_eq J' m (by linarith [x.1]) (by linarith [x.2]), Level.image_eq J' m (by linarith [y.1]) (by linarith [y.2])]
  exact l (Level.mem_interval_twist J' m) u x v y

end FormsAsCovers.Summit.Robustness.Covers
