import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Splitting.NearlyRegularInterior
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Splitting.BoundaryTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.PartialMaps
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.KoszulRegularityIndependence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.ThetaVerticalPoles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.LimitComplex

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Split

open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes Finset Submodule Filter Topology Products GenericFibreTheory.Rational
open Products.Rough (HasLengths ex dm ex_map ex_of_le ex_eq ex_eq' dim_submodule_mono ex_nonneg)
open Grand.Limit (Divisors IsConvex)
open Transport (Same IsAmple Dom injective cost)
open Transport.Frame (rowModuleFunctor liftToModuleHom points toPoints gauge_eq)
open Robustness.Ranks (Kind)
open Generic (spaces)
open FormsAsCovers.Rate.Fast (toSpaces HasRows)

variable {P K : Type} [Divisors P] [OpField K] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}
  {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {U U' A B Z Z' : GradedSubmodules M} {a b e g h x z w : Deg H} {δ η : ℝ} {y : Form (Y.all.deg H)} {κ : Kind (Y.all.deg H)}

theorem spares (c : IsConvex y.g.1) (l : IsConvex (h - (d + 1) • y.g).1) : Spares (Y.all.rich H) h y := fun g k x o => by
  obtain ⟨s, m, rfl⟩ := Tests.Filtration.exists_of o
  obtain ⟨x, chart, mem, -⟩ := Y.all.params c
  have e : (g - (d + 1) • y.g).1 + d • y.g.1 = (g - y.g).1 := congrArg Subtype.val (show g - (d + 1) • y.g + d • y.g = _ by module)
  obtain ⟨b, n, rfl⟩ := FormsAsCovers.Summit.Near.exists_sum_chart chart (Rough.convex_add (a := g - h) (g := g - (d + 1) • y.g) k l) (s := s) (by simpa using m)
  rw [e] at n
  refine ⟨fun i => Y.all.of (g - y.g) (b i), fun i => Y.all.of y.g (x i), fun _ => ⟨Tests.Filtration.of_mem .., Tests.Filtration.of_mem ..⟩, ?_⟩
  have q (i) : (x i).1 * b i ∈ Y.all.sec g := by simpa using Y.all.mul (mem i) (n i)
  simp only [← Y.all.of_mul (n _) (mem _) (sub_add_cancel ..), Subring.mem_center_iff.1 (x _).2 (b _)]
  induction (univ : Finset (Fin (d + 1))) using Finset.induction_on with
  | empty => simpa [eq_comm] using Y.all.of_add (g := g) (zero_mem _) (zero_mem _)
  | insert i t o ih => rw [sum_insert o, sum_insert o, ih, Y.all.of_add (q i) (sum_mem fun i _ => q i)]

def part (Z : GradedSubmodules M) : Generic.Part M := ⟨Z.1, fun _ _ _ _ => Z.2 ..⟩

variable (M) in
def im (w : Deg H) : GradedSubmodules M := (times M w).map ⊤

theorem im_apply (e : a + w = b) : (im M w).1 b = (equation M a b).range := by
  obtain rfl := eq_sub_of_add_eq e
  rw [equation, sub_sub_cancel, ← Submodule.map_top]; rfl

variable (M) in
def IsInverted (y : Form (Y.all.deg H)) : Prop := ∀ ⦃a b⦄, a + y.g = b → Function.Bijective (M.act a b y.x).hom

def IsPure (Z : GradedSubmodules M) (y : Form (Y.all.deg H)) (b : Deg H) : Prop := ∀ ⦃a⦄, a + y.g = b → (Z.1 b).comap (M.act a b y.x).hom = Z.1 a

theorem IsInverted.pure_iff (i : IsInverted M y) : IsPure Z y b ↔ ∀ ⦃a⦄, a + y.g = b → (Z.1 a).map (M.act a b y.x).hom = Z.1 b :=
  forall₂_congr fun _ e => ⟨fun k => k ▸ map_comap_eq_of_surjective (i e).2 _, fun k => k ▸ comap_map_eq_of_injective (i e).1 _⟩

theorem IsInverted.pure_bot (i : IsInverted M y) : IsPure (⊥ : GradedSubmodules M) y b := i.pure_iff.2 fun _ _ => Submodule.map_bot _

theorem IsInverted.pure_im (i : IsInverted M y) : IsPure (im M w) y b := i.pure_iff.2 fun a e => by
  change (Submodule.map ((times M w).app (a - w) a) ⊤).map _ = Submodule.map ((times M w).app (b - w) b) ⊤
  rw [← Submodule.map_comp, ← show (times M w).app (b - w) b ∘ₗ (M.act (a - w) _ y.x).hom = (M.act a b y.x).hom ∘ₗ (times M w).app _ a from
    LinearMap.ext ((times M w).comm (sub_add_cancel ..) (sub_add_cancel ..) _), Submodule.map_comp, Submodule.map_top, LinearMap.range_eq_top.2 (i (by rw [← e]; abel)).2]

theorem IsPure.outer (p : IsPure U y b) (i : IsInverted M y) : IsPure (outer U e) y b := i.pure_iff.2 fun _ k =>
  (Submodule.map_sup ..).trans (congrArg₂ _ (i.pure_iff.1 i.pure_im k) (i.pure_iff.1 p k))

theorem IsPure.inner (p : IsPure U y (b + e)) : IsPure (inner U e) y b := fun a k => Submodule.ext fun v => by
  change (times M e).app b (b + e) (M.act a b y.x v) ∈ U.1 _ ↔ (times M e).app a (a + e) v ∈ U.1 _
  rw [(times M e).comm rfl rfl, ← p (a := a + e) (by rw [← k]; abel)]; rfl

variable [HasLengths M]

variable (M) in
theorem hasRows : HasRows M := fun a => by rw [Generic.elen_eq_top_bot, gauge_eq]; exact (‹HasLengths M› a).1

def sq (Z U : GradedSubmodules M) : GrMod (Y.all.deg H) (Spaces Kᵐᵒᵖ) := (part Z).sp (part U) (hasRows M)

def sqMap (l : Z ≤ Z') (k : U ≤ U') : sq Z U ⟶ sq Z' U' := Generic.Part.spMap _ l k

theorem len_sq : len ((sq Z U).obj a) = ex (Z.1 a) (U.1 a) := (Generic.Part.len_subquotient_eq ..).trans (congrArg _ (gauge_eq ..))

theorem rank_sqMap (l : Z ≤ Z') (k : U ≤ U') : RamanujanBound.rank ((sqMap l k).app a) = ex (Z.1 a) (U'.1 a) := (Generic.Part.rank_spMap ..).trans (congrArg _ (gauge_eq ..))

theorem rank_sq {s} (m : s ∈ Y.all.deg H (b - a)) : RamanujanBound.rank ((sq Z U).act a b s) = ex ((Z.1 a).map (M.act a b s).hom) (U.1 b) :=
  (Generic.Part.rank_act _ m).trans (congrArg _ (gauge_eq ..))

theorem sqMap_comp (l : Z ≤ Z') (k : U ≤ U') (l' : Z' ≤ A) (k' : U' ≤ B) : sqMap l k ≫ sqMap l' k' = sqMap (l.trans l') (k.trans k') :=
  (toSpaces.map_comp ..).symm.trans (congrArg toSpaces.map (ObjectProperty.hom_ext _ (GrMod.hom_ext fun _ => Generic.Part.hom_ext fun _ _ => rfl)))

theorem inverts_sq (k : ∀ y ∈ κ.unit, IsInverted M y ∧ IsPure Z y b ∧ IsPure U y b) : κ.Inverts (sq Z U) b := fun y m => by
  obtain ⟨i, p, q⟩ := k y m
  have e := i.pure_iff.1 p (sub_add_cancel ..)
  have := (epi_iff_rank ((sq Z U).act (b - y.g) b y.x)).2 (by rw [rank_sq (by simpa using y.mem), e, len_sq])
  exact isIso_of_epi_of_len_le _ (by rw [len_sq, len_sq, ← e, ex_map, q (sub_add_cancel ..)])

theorem koszulLength_spaces_le (𝔸 : Axes (Y.all.deg H) d) (fin : HasRows M) (a) : Robustness.Ranks.koszulHomologyLength₃ 𝔸 (spaces fin) a ≤ Rough.submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : GradedSubmodules M) a := by
  let f : M ⟶ (rowModuleFunctor _ _).obj (spaces fin) := liftToModuleHom (N := spaces fin) (𝟙 _)
  have key {N : GrMod (Y.all.deg H) (Spaces Kᵐᵒᵖ)} (u : M.map (toQuot _) ⟶ N.map (isFinite _).ι) (a) (_ : IsIso (u.app a)) : IsIso ((toQuot _).map ((liftToModuleHom u).app a)) :=
    ((toQuot _).map_comp ((toPoints _).app _) ((points _).map (u.app a))).symm ▸ IsIso.comp_isIso' inferInstance ((points _ ⋙ toQuot _).map_isIso (u.app a))
  have null (a) := Rough.lens_of_iso (f.app a) (key _ a (IsIso.id _))
  have x := (le_abs_self _).trans (Rough.abs_submoduleKoszulLength_sub_le_sum (z := 𝔸.cen) (e := 𝔸.h) (le_top : GradedSubmodules.map f ⊤ ≤ _) a)
  have y := (le_abs_self _).trans (Rough.abs_submoduleKoszulLength_sub_le_sum (z := 𝔸.cen) (e := 𝔸.h) (bot_le : _ ≤ Rough.pre f ⊥) a)
  rw [sum_eq_zero fun T _ => by exact (congrArg (ex ⊤) (Submodule.map_top _)).trans (null _).2] at x
  rw [sum_eq_zero fun T _ => by exact (null _).1, Rough.submoduleKoszulLength_bot] at y
  have := (Rough.submoduleKoszulLength_map_two_of_three (z := 𝔸.cen) 𝔸.mem f ⊤ a).2.2
  rw [top_inf_eq] at this
  rw [← Rough.koszulDefect_top_rowModule]; linarith

theorem defect_subquotient_comap_le (𝔸 : Axes (Y.all.deg H) d) (u : Shifted M w) {T : GradedSubmodules (GradedSubmodules.quot U)} (e : ∀ a, ((Z.1 a).map (u.app a (a + w))).map (U.1 _).mkQ = T.1 (a + w)) :
    Robustness.Ranks.koszulHomologyLength₃ 𝔸 (sq Z (u.comap U)) a ≤ Rough.submoduleKoszulLength 𝔸.cen 𝔸.h T (a + w) := by
  have fin := Generic.Part.finite_mod (part Z) (part (u.comap U)) (hasRows M)
  have : HasLengths ((part Z).mod (part (u.comap U))) := fun a => ⟨fin a⟩
  let f : (part Z).mod (part (u.comap U)) ⟶ (GradedSubmodules.quot U).twist w := Generic.Part.ι _ ≫
    GrMod.homMk (fun a => ModuleCat.ofHom (((part (u.comap U)).row a).mapQ (U.1 (a + w)) (u.app a _) le_rfl)) fun _ _ x m => by
      rw [GrMod.mk'_act m]; exact ModuleCat.hom_ext (linearMap_qext _ (LinearMap.ext fun v => congrArg (U.1 _).mkQ (u.comm rfl rfl x v)))
  refine (koszulLength_spaces_le 𝔸 fin a).trans_eq ?_
  rw [← Rough.submoduleKoszulLength_twist, ← Rough.koszulDefect_map_of_injective (z := 𝔸.cen) 𝔸.mem f fun a => .comp (g := mapQ _ _ (u.app a (a + w)) le_rfl)
    (LinearMap.ker_eq_bot.1 ((ker_mapQ ..).trans (mkQ_map_self _))) Subtype.val_injective]
  refine congrArg (Rough.submoduleKoszulLength _ _ · a) (Subtype.ext (funext fun a => .trans (le_antisymm ?_ ?_) (e a)))
  · rintro _ ⟨⟨_, v, m, rfl⟩, -, rfl⟩; exact ⟨_, ⟨v, m, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩; exact ⟨⟨_, v, m, rfl⟩, trivial, rfl⟩

theorem IsFlat.koszulLength_le_of_isFlat (f : IsFlat (whole U) h a δ) (𝔸 : Axes (Y.all.deg H) d) [Same (Y.all.axes H) 𝔸] (e : 𝔸.h = h) : Robustness.Ranks.koszulHomologyLength₃ 𝔸 (sq ⊤ U) a ≤ δ := by
  have one (a b) (e : b = a) : (U.1 b).comap (M.act a b 1).hom = U.1 a ∧ (Submodule.map (M.act a b 1).hom ⊤).map (U.1 b).mkQ = ⊤ := by subst e; simp
  have := defect_subquotient_comap_le (a := a) (Z := ⊤) (T := whole U) 𝔸 (.central M 0 1) fun a => (one a _ (add_zero a)).2
  rw [show (Shifted.central M 0 1).comap U = U from Subtype.ext (funext fun a => (one a _ (add_zero a)).1), add_zero] at this
  exact this.trans (e ▸ f 𝔸 e)

abbrev core (U : GradedSubmodules M) (w : Deg H) := sq (im M w) (inner U w)

variable (pos : 0 ≤ w)
include pos

theorem len_core : len ((core U w).obj a) = bar U (a - w) (a + w) := by
  rw [len_sq, im_apply (sub_add_cancel ..)]; exact bar_inner U (sub_le_self _ pos) (le_add_of_nonneg_right pos)

theorem rank_core (l : a ≤ b) (e : b - a = g) : RamanujanBound.rank ((core U w).act a b (Y.all.of g 1)) = bar U (a - w) (b + w) := by
  subst e
  rw [rank_sq (Tests.Filtration.of_mem ..), im_apply (sub_add_cancel ..), ← LinearMap.range_comp, equation_comp (sub_le_self _ pos) l]
  exact bar_inner U ((sub_le_self _ pos).trans l) (le_add_of_nonneg_right pos)

theorem defect_core_le (𝔸 : Axes (Y.all.deg H) d) : Robustness.Ranks.koszulHomologyLength₃ 𝔸 (core U w) a ≤ Rough.submoduleKoszulLength 𝔸.cen 𝔸.h (im (GradedSubmodules.quot U) (2 • w)) (a + w) := defect_subquotient_comap_le 𝔸 _ fun a => by
  rw [im_apply (sub_add_cancel ..), im_apply (a := a - w) (by module), show (times M w).app a (a + w) = equation M a (a + w) by rw [equation, add_sub_cancel_left]; rfl,
    ← LinearMap.range_comp, equation_comp (sub_le_self _ pos) (le_add_of_nonneg_right pos)]
  exact ((range_liftQ ..).trans (LinearMap.range_comp ..)).symm

omit pos

theorem gauge_change {R : Type} [Ring R] [BigLength R] {k θ : ℝ} (eq : κ.U = injective Y H) (nef : h ∈ (Y.all.rich H).nef) (dom : Dom (Y.all.rich H) (k • h) g) (one : 1 ≤ k)
    (p : 0 ≤ θ) (l : θ * k ≤ 1 / 2) (E : (Y.all.axes H).Mod R) : κ.gauge g θ E ≤ cost d k * (1 + cost d 1) * κ.gauge h (θ * k) E := by
  have := Transport.cost_twist_constant_pos d k; have := Transport.cost_twist_constant_pos d 1; have := (Transport.isSize_size h).1.nonneg E
  unfold Kind.gauge
  grw [Transport.thin_le nef dom, Transport.size_le nef dom, eq, Robustness.Hodge.thin_le_thinOf nef (by simpa only [smul_smul] using dom.smul p) l, mul_add _ (Transport.thin ..)]
  refine add_le_add (mul_assoc ..).ge ?_
  calc _ = cost d k * 1 * (θ * 1 * Transport.size h E) := by ring
    _ ≤ _ := by gcongr; linarith

end FormsAsCovers.Summit.Prime.Split
