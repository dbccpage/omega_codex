import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.CentredCondition
import Gln.GaussianModel.FormsAsCovers.ShearedStability.GoodSheaves.Pencil

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Ranks
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw sec)
open Language.Thick (coh len_coh)
open Transport.Frame (irreg IsSharp)
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)
open FormsAsCovers.Shear (twAdd twZero natural_sec)
open Real

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {X Y Z : 𝔸.Mod R} {i : X ⟶ Y} {q : Y ⟶ Z} {g h c : G} {y : Subring.center B}

theorem hrank_sec (X : 𝔸.Mod R) (y g a j) : (hrank (sec y g X).hom a j).toReal = rank ((coh j X).act a (a + g) y) := by
  obtain ⟨e, k⟩ := Rate.Roof.exists_row_twist X.obj a g j
  rw [Rate.Roof.hrank_eq, ← Rate.Roof.serreQuotientRank_comp_mono _ e.hom]
  exact (congrArg _ ((congrArg _ (k y)).trans (Rate.Roof.ofReal_rank ((coh j X).act a (a + g) y)).symm)).trans (ENNReal.toReal_ofReal (rank_nonneg _))

theorem isIso_act [IsIso (sec y g X)] (a j) : IsIso ((coh j X).act a (a + g) y) := by
  have : IsIso (sec y g X).hom := (isFin _).ι.map_isIso (sec y g X)
  rw [isIso_iff_rank, ← hrank_sec, len_coh, len_coh, ← cohomologyLength_twist₂]
  exact ⟨by rw [← Category.id_comp (sec y g X).hom, hrank_comp_iso]; rfl, by rw [← Category.comp_id (sec y g X).hom, hrank_iso_comp]; rfl⟩

theorem isIso_sec : IsIso (sec y g X) ↔ ∀ a : G, lossAt a (a + g) y.1 X ≤ 0 := by
  refine ⟨fun _ a => hasSum_le (fun j => have := isIso_act (X := X) (y := y) (g := g) a j; (isoError_of_isIso _).le) (hasSum_lossAt ..) hasSum_zero, fun z => ?_⟩
  refine (tri_cone _).isIso_left.2 (FinPart.isZero_iff.2 (Large.isZero_iff.2 fun a j => ?_))
  have k j := (isoError_eq _).ge.trans ((isoError_le_lossAt j _ _ _ X).trans (z a))
  rw [cohomologyLength_eq, ENNReal.ofReal_eq_zero, len_coh, Thick.homologyLength_cone_eq_sub_hrank, hrank_sec, hrank_sec, show ((tw 𝔸 R g).obj X).obj.hl a j = _ from cohomologyLength_twist₂ .., ← len_coh]
  erw [← len_coh]
  linarith [k j, k (j + 1), rank_le_src ((coh j X).act a (a + g) y), rank_le_tgt ((coh (j + 1) X).act a (a + g) y)]

theorem isIso_of_split (w : (tw 𝔸 R g).obj X ⟶ X) (e : sec y g X ≫ w = 𝟙 _ ∨ w ≫ sec y g X = 𝟙 _) : IsIso (sec y g X) := by
  have : sec y g X ≫ w = 𝟙 _ ↔ w ≫ sec y g X = 𝟙 _ := by
    rw [← (tw 𝔸 R g).map_injective.eq_iff, Functor.map_comp, (Shear.isCentral_sec R y g).map, ← natural_sec, CategoryTheory.Functor.map_id]
  exact ⟨w, by tauto⟩

variable [Algebra ℚ R] [Module ℝ G] {A : Rich 𝔸} {κ : Kind 𝒜} {a b N : ℕ} {C θ φ ε : ℝ} {η η' : ℝ → ℝ} {σ : Stability (𝔸.Mod R)}

namespace Kind

theorem Small.mono (s : κ.Small A (θ • h)) (nef : h ∈ A.nef) (l : θ ≤ φ) : κ.Small A (φ • h) := ⟨fun y m => (s.1 y m).of_le nef l, s.2⟩

abbrev loose (κ : Kind 𝒜) : Kind 𝒜 := { κ with kill := ∅ }

theorem Has.loose (x : κ.Has h X) : κ.loose.Has h X := ⟨x.1, nofun, x.3⟩

theorem Has.of_le (x : κ.loose.Has h X) (y : κ.loose.Has h Y) (l : ∀ μ : 𝔸.Mod R → ℝ, IsSize μ → μ Z ≤ μ X + μ Y) : κ.loose.Has h Z :=
  ⟨squeeze_zero (fun _ => thin_nonneg ..) (fun _ => l _ (isSize_thin ..)) (by simpa using x.1.add y.1), nofun, fun e m =>
    isIso_sec.2 fun a => (l _ (isSize_lossAt ..)).trans (add_nonpos (isIso_sec.1 (x.3 e m) a) (isIso_sec.1 (y.3 e m) a))⟩

theorem Has.zero (z : IsZero X) : κ.Has h X :=
  ⟨by simp [(isSize_thin ..).iso z.isoZero, (isSize_thin ..).zero], fun _ _ => z.eq_of_src .., fun _ _ => z.isIso ((tw ..).map_isZero z) _⟩

theorem Has.sum (x : κ.Has h X) (y : κ.Has h Y) : κ.Has h (X ⊞ Y) :=
  have k := x.loose.of_le y.loose fun _ m => m.le_add (.biprod X Y)
  ⟨k.1, fun e m => biprod.hom_ext' _ _ (by simp [natural_sec _ _ biprod.inl, x.2 e m]) (by simp [natural_sec _ _ biprod.inr, y.2 e m]), k.3⟩

theorem Has.inverts (x : κ.Has h X) (c) : κ.Inverts (coh 0 X) c := fun y m => by
  have := x.3 y m
  have := isIso_act (X := X) (y := y.cen) (g := y.g) (c - y.g) 0
  rwa [sub_add_cancel] at this

theorem gauge_nonneg (p : 0 ≤ θ) : 0 ≤ κ.gauge h θ X := add_nonneg (thin_nonneg ..) (mul_nonneg p (size_nonneg ..))

theorem gauge_le (p : 0 ≤ θ) (l : ∀ μ : 𝔸.Mod R → ℝ, IsSize μ → μ Z ≤ μ X + μ Y) : κ.gauge h θ Z ≤ κ.gauge h θ X + κ.gauge h θ Y := by
  unfold gauge; grw [l _ (isSize_thin ..), l _ (isSize_size h)]; linarith

theorem gauge_below (m : θ ∈ Set.Icc 0 1) (nef : h ∈ A.nef) (k : Frame.Below A h C 1 X Y) : κ.gauge h θ X ≤ 2 * C * κ.gauge h θ Y := by
  have p := k.nonneg; have := m.1
  have : thin κ.U h (θ • h) X ≤ C * κ.gauge h θ Y := thin_le_of (mul_nonneg p (gauge_nonneg m.1)) fun s u v => by
    grw [(one_mul _).ge.trans (k.loss s m.1 m.2 (.refl (A.nef.smul_mem m.1 nef))), loss_le_thin u v, gauge]
  unfold gauge at *; grw [this, (one_mul _).ge.trans k.size]; linarith [mul_nonneg p (thin_nonneg κ.U h (θ • h) Y)]

theorem Has.thick_below (y : κ.Has h Y) (nef : h ∈ A.nef) (k : Frame.Below A h C 1 X Y) : Tendsto (fun θ : ℝ => thin κ.U h (θ • h) X) (𝓝[>] 0) (𝓝 0) :=
  squeeze_zero' (.of_forall fun _ => thin_nonneg ..) (Eventually.mono (Icc_mem_nhdsGT one_pos) fun θ (m : θ ∈ Set.Icc 0 1) =>
    (le_add_of_nonneg_right (mul_nonneg m.1 (size_nonneg ..))).trans (gauge_below m nef k))
    (by simpa [gauge] using (y.1.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (size h Y))).const_mul (2 * C))

def Under (κ : Kind 𝒜) (h : G) (η : ℝ → ℝ) (X : 𝔸.Mod R) : Prop := ∀ θ ∈ Set.Icc 0 1, κ.gauge h θ X ≤ η θ

def Bounds (κ : Kind 𝒜) (h : G) (t : 𝔸.Mod R → ℝ) (η : ℝ → ℝ) (ε : ℝ) : Prop := ∀ ⦃X⦄, κ.Has h X → κ.Under h η X → |t X| ≤ size h X + ε

theorem Under.mono {c d : ℝ} (u : κ.Under h (c • η) X) (p : 0 < c) (l : c ≤ d) : κ.Under h (d • η) X := fun θ m =>
  (u θ m).trans (mul_le_mul_of_nonneg_right l (nonneg_of_mul_nonneg_right ((gauge_nonneg m.1).trans (u θ m)) p))

theorem Under.of_le (x : κ.Under h η X) (y : κ.Under h η' Y) (l : ∀ μ : 𝔸.Mod R → ℝ, IsSize μ → μ Z ≤ μ X + μ Y) : κ.Under h (η + η') Z := fun θ m =>
  (gauge_le m.1 l).trans (add_le_add (x θ m) (y θ m))

theorem gauge_zero (z : IsZero X) : κ.gauge h θ X = 0 := by
  simp [gauge, (isSize_thin ..).iso z.isoZero, (isSize_thin ..).zero, (isSize_size h).iso z.isoZero, (isSize_size h).zero]

end Kind

namespace IsWindow
variable (w : IsWindow A h a b N C σ)
include w

theorem zero_earlier {M} (v : M ⟶ coh 0 X) (x : σ.above (-2) X) (l : b • h - c ∈ A.nef) (z : v.app c = 0) (m : g ∈ A.nef) : v.app (c - g) = 0 :=
  (w.clean x).zero_earlier w.ample (w.order.1.trans w.order.2.1) v l z (by simpa)

theorem loose_cut (nef : ∀ y ∈ κ.unit, y.g ∈ A.nef) (t : σ.Cuts θ X Y Z) (y : κ.loose.Has h Y) : κ.loose.Has h X ∧ κ.loose.Has h Z := by
  suffices x : κ.loose.Has h X from ⟨x, x.of_le y fun _ m => m.le₃ t.1⟩
  refine ⟨y.thick_below w.ample.nef (w.cut t.1 t.2.mono t.3), nofun, fun e m => ?_⟩
  obtain ⟨i, q, k⟩ := t.1
  have c : σ.IsCut θ i q := ⟨k, t.2, t.3⟩
  have := y.3 e m
  obtain ⟨v, k⟩ := c.lift (w.up (nef e m) t.2) ((tw 𝔸 R e.g).map i ≫ inv (sec e.cen e.g Y))
  exact isIso_of_split v (.inl (c.lo_ext t.2 (by rw [Category.assoc, k, ← Category.assoc, ← natural_sec]; simp)))

theorem under_cut (t : IsExt X Y Z) (x : σ.below (θ + 2) X) (z : σ.above θ Z) (l : κ.Under h η Y) : κ.Under h ((4 * C) • η) X ∧ κ.Under h ((4 * C) • η) Z := by
  have b := w.cut t x z; have := w.one_le
  exact ⟨fun θ m => (Kind.gauge_below m w.ample.nef b).trans (mul_le_mul (by linarith) (l θ m) (Kind.gauge_nonneg m.1) (by linarith)),
    fun θ m => (Kind.gauge_below m w.ample.nef (b.third t)).trans (mul_le_mul (by linarith) (l θ m) (Kind.gauge_nonneg m.1) (by linarith))⟩

variable (small : κ.Small A ((2 * C)⁻¹ • h))
include small

theorem turns_kill {y} (m : y ∈ κ.kill) : σ.Turns σ.toSlicing (tw 𝔸 R y.g).obj (1 / 2) :=
  have := w.one_le
  (w.turns (by positivity) (small.1 y m)).mono (by field_simp; rfl)

theorem has_of_gap (t : IsExt X Y Z) (y : κ.Has h Y) (x : κ.loose.Has h X) (lo : σ.below θ X) (hi : σ.above φ Z) (l : θ + 1 / 2 ≤ φ + π := by linarith [Real.pi_gt_three]) :
    κ.Has h X ∧ κ.Has h Z := by
  have z := x.of_le y.loose fun _ m => m.le₃ t
  obtain ⟨i, q, t⟩ := t
  refine ⟨⟨x.1, fun e m => ?_, x.3⟩, z.1, fun e m => ?_, z.3⟩ <;> have k := (w.turns_kill small m).above hi
  · exact (t.map (tw 𝔸 R e.g)).cancel_left (lo.perp (k.shift (-1) (θ := θ))) (by rw [← natural_sec, y.2 e m]; simp)
  · exact t.cancel_right ((lo.shift 1 (θ := θ - π)).perp k) (by rw [natural_sec, y.2 e m]; simp)

theorem has_cut (t : σ.Cuts θ X Y Z) (y : κ.Has h Y) : κ.Has h X ∧ κ.Has h Z := w.has_of_gap small t.1 y (w.loose_cut small.2 t y.loose).1 t.2 t.3

omit small in
theorem loose_span (nef : ∀ y ∈ κ.unit, y.g ∈ A.nef) {M} {v : M ⟶ coh 0 Y} (T : Sub σ (At 𝔸 R c) (Q := Y) (v.app c))
    (kill : ∀ y ∈ κ.unit, v.app (c - y.g) ≫ (cohMap T.q).app _ = 0) (y : κ.loose.Has h Y)
    (s : Spans σ (At 𝔸 R c) T.w) (onto : ∀ y ∈ κ.unit, Epi (M.act (c - y.g) c y.x)) : κ.loose.Has h T.A := by
  refine ⟨y.thick_below w.ample.nef (w.cut T.tri.isExt T.below.mono T.above), nofun, fun e m => ?_⟩
  have := y.3 e m; have := onto e m; have := pi_gt_three
  have j := twAdd (neg_add_cancel e.g) T.Z ≪≫ twZero rfl T.Z
  obtain ⟨u, k⟩ := (tw 𝔸 R e.g).map_surjective (inv (sec e.cen e.g Y) ≫ T.q ≫ j.inv)
  have z : T.i ≫ u = 0 := s (above_tw (w.up (nef e m)) T.above) _ <| by
    obtain ⟨ι, act⟩ := exists_twist ((tw 𝔸 R (-e.g)).obj T.Z) (sub_add_cancel c e.g)
    have z : u ≫ sec e.cen e.g _ = T.q ≫ j.inv := by rw [natural_sec, k, IsIso.hom_inv_id_assoc]
    rw [Functor.map_comp, reassoc_of% T.fac]
    refine zero_of_epi_comp (M.act (c - e.g) c e.x) (((v ≫ cohMap u).comm ..).trans ((_ ≫= (act e.cen).symm).trans ?_))
    simpa [reassoc_of% kill e m] using congr(v.app _ ≫ (cohMap $z).app (c - e.g) ≫ ι.hom)
  obtain ⟨u, k⟩ := T.tri.lift ((tw 𝔸 R e.g).map T.i ≫ inv (sec e.cen e.g Y)) (zero_of_comp_mono j.inv (by
    rw [Category.assoc, Category.assoc, ← k, ← Functor.map_comp, z, Functor.map_zero]))
  exact isIso_of_split u (.inl (T.tri.cancel_left (T.below.perp (T.above.shift (-1) (θ := 1))) (by rw [Category.assoc, k, ← Category.assoc, ← natural_sec]; simp)))

theorem test_cone {t} (add : κ.IsAdditive h t) (bound : κ.Bounds h t ((4 * C) • (η + η')) ε) (f : X ⟶ Y) (x : κ.Has h X) (y : κ.Has h Y) (u : Band σ X) (v : Band σ Y)
    (p : κ.Under h η X) (q : κ.Under h η' Y) : |t Y - t X| ≤ C * σ.mass (cone f) + 2 * ε := by
  have := pi_gt_three; have := w.one_le
  have c := σ.isCut (-(9 / 4)) (cone f)
  obtain ⟨I, i, first⟩ := IsTri.cocone (toCone f ≫ σ.hiπ (-(9 / 4)) _)
  obtain ⟨_, _, second, -⟩ := (tri_cone f).octahedral_cocone c.1 first
  have lo := (w.loose_cut small.2 c.cuts (x.loose.of_le y.loose fun _ m => m.le₃ (ext_cone f))).1
  obtain ⟨hI, hW⟩ := w.has_of_gap small first.isExt y (x.loose.of_le lo fun _ m => m.le_add second.isExt) (second.isExt.below₂ u.2 c.2.mono) c.3
  obtain ⟨hK, -⟩ := w.has_of_gap small second.isExt.inv x (x.loose.of_le hI.loose fun _ m => m.le₁ second.isExt.inv) (c.2.shift (-1) (θ := π - 9 / 4))
    (first.isExt.above₁ v.1 c.3)
  obtain ⟨k₁, k₂⟩ := w.under_cut c.cuts.1 c.2.mono c.3 (p.of_le q fun _ m => m.le₃ (ext_cone f))
  rw [add first.isExt hI y hW, add second.isExt.inv hK x hI, add_comm, add_sub_add_right_eq_sub]
  grw [abs_sub, bound hW k₂, bound hK (by simpa only [Kind.Under, Kind.gauge, (isSize_size h).shift, (isSize_thin ..).shift] using k₁),
    w.le_mass, w.le_mass, σ.isNorm.shift, σ.mass_cuts c.cuts]
  linarith only

omit small in
theorem restrict {M} {v : M ⟶ coh 0 Y} (T : Sub σ (At 𝔸 R (a • h)) (Q := Y) (v.app (a • h))) : ∃ (M' : _) (j : M' ⟶ M) (u : M' ⟶ coh 0 T.A),
    j ≫ v = u ≫ cohMap T.i ∧ u.app (a • h) = j.app _ ≫ T.w ∧ Mono (j.app (b • h)) ∧ ∀ c, a • h - c ∈ A.nef → v.app c ≫ (cohMap T.q).app c = 0 → IsIso (j.app c) := by
  have le := nef_sub w.ample.nef w.order.2.1
  have p c := (IsPullback.of_hasPullback v (cohMap T.i)).map (GrMod.eval 𝒜 _ c)
  have mono {c} (m : b • h - c ∈ A.nef) : Mono ((GrMod.eval 𝒜 _ c).map (cohMap T.i)) := (w.isRow m).mono T.tri T.above.mono
  have inj {c} m : Mono ((pullback.fst v (cohMap T.i)).app c) := have := @mono c m; (p c).mono_fst_of_mono
  refine ⟨_, pullback.fst v (cohMap T.i), pullback.snd .., pullback.condition, (mono le).1 _ _ ((p _).w.symm.trans ((_ ≫= T.fac.symm).trans (Category.assoc ..).symm)),
    inj (by simp), fun c m z => ?_⟩
  obtain ⟨u, e⟩ := (w.isRow (nef_trans le m)).lift T.tri T.above.mono z
  have := inj (nef_trans le m)
  have : Epi ((pullback.fst v (cohMap T.i)).app c) := epi_of_epi_fac ((p c).lift_fst (𝟙 _) u ((Category.id_comp _).trans e.symm))
  exact isIso_of_mono_of_epi _

end IsWindow

end FormsAsCovers.Summit.Robustness.Ranks
