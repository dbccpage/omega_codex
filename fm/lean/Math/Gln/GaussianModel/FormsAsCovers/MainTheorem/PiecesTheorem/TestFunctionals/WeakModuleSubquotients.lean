import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.AmbientComplex

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Generic
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks
open Robustness.Hodge (homol steps flawCostConstant)
open Language.Thick (coh)
open Transport.Frame (rowModuleFunctor)
open scoped ENNReal Grand.GradedComplexes

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 𝔹 : Axes 𝒜 r}
  {R : Type} [Ring R] [BigLength R] {A : Rich 𝔸} {κ : Kind 𝒜} {h a b : G} {V M : GrMod 𝒜 (ModuleCat.{0} R)} {W : Set G} {y : Form 𝒜} {X Y : Part V} {j : ℕ}
local notation "𝔤" => Grand.ParametrisedFamilies.gauge R

theorem le_error {M N : ModuleCat.{0} R} (f : M ⟶ N) (x : elen M ≠ ∞) (y : elen N ≠ ∞) : 𝔤 f.hom.ker ⊥ ≤ .ofReal (error f) ∧ 𝔤 ⊤ f.hom.range ≤ .ofReal (error f) := by
  have a := (𝔤).range_add_ker f.hom; have b := (𝔤).add_of_le (le_top (a := f.hom.range)) bot_le
  rw [← elen_eq_top_bot, ← erank_gauge] at a b
  rw [← a, ENNReal.add_ne_top] at x; rw [← b, ENNReal.add_ne_top] at y
  rw [error, ← a, ← b, ENNReal.toReal_add x.1 x.2, ENNReal.toReal_add y.1 y.2]
  exact ⟨(ENNReal.ofReal_toReal x.2).ge.trans (ENNReal.ofReal_le_ofReal (by linarith [(𝔤 ⊤ f.hom.range).toReal_nonneg])),
    (ENNReal.ofReal_toReal y.1).ge.trans (ENNReal.ofReal_le_ofReal (by linarith [(𝔤 f.hom.ker ⊥).toReal_nonneg]))⟩

theorem Shadow.comm' (f : Shadow V M W) (a b : W) (s) : V.act a b s ≫ f.app b = f.app a ≫ M.act a b s := by
  induction s using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add _ _ x y => simp [x, y]
  | @homogeneous g s =>
    obtain rfl | ne := eq_or_ne g (b - a)
    · exact f.comm a b s.2
    simp [GrMod.act_of_ne _ s.2 (mt eq_sub_of_add_eq ne)]

open Robustness.Hodge in
theorem Shadow.homol_le (f : Shadow V M W) (p) (x : b - 𝔸.h ∈ W) (y : b ∈ W) (z : b + 𝔸.h ∈ W) {δ} (ker : 𝔤 (f.app ⟨_, z⟩).hom.ker ⊥ ≤ δ)
    (onto : 𝔤 ⊤ (f.app ⟨b, y⟩).hom.range ≤ δ) : homol 𝔸 M p b ≤ 2 ^ (r + 1) * δ + (2 ^ (r + 1) * δ + homol 𝔸 V p b) := by
  have comm (a b : W) (e : b.1 - a = 𝔸.h) (p q v) : (f.app b).hom.compLeft _ (delta 𝔸 V p q a b v) = delta 𝔸 M p q a b ((f.app a).hom.compLeft _ v) := by
    have k (S T) (v) : (f.app b).hom (V.act a b (Koszul.coef 𝔸.cen S T).1 v) = M.act a b (Koszul.coef 𝔸.cen S T).1 ((f.app a).hom v) := congr($(f.comm' a b _) v)
    ext; simp [delta, k]
  have pi {U : Type} [AddCommGroup U] [Module R U] {C D : Submodule R U} (l : 𝔤 C D ≤ δ) (p) : 𝔤 (.pi .univ fun _ : Idx r p => C) (.pi .univ fun _ => D) ≤ 2 ^ (r + 1) * δ :=
    gauge_le_idx 𝔤 (r := r) (p := p) (X' := C) (Y' := D) .proj (fun T _ m => m T trivial) (fun _ m T _ => m T) fun _ => l
  let F := (f.app ⟨b, y⟩).hom.compLeft (Idx r p)
  refine ((𝔤).triangle _ (F.range ⊓ cycles 𝔸 M p b) _).trans (add_le_add ?_ ?_)
  · exact ((𝔤).inf_self ..).trans_le (((𝔤).mono (by simp) (LinearMap.range_compLeft ..).ge).trans (pi onto p))
  refine ((𝔤).comap_comap F ..).ge.trans (((𝔤).triangle _ (cycles 𝔸 V p b) _).trans (add_le_add ?_ ((𝔤).anti_right ?_)))
  · refine le_trans ?_ (((𝔤).comap_le (delta 𝔸 V p (p + 1) b (b + 𝔸.h)) ..).trans (pi ker (p + 1)))
    exact (𝔤).mono (fun v k T _ => congrFun ((comm ⟨b, y⟩ ⟨_, z⟩ (add_sub_cancel_left ..) p (p + 1) v).trans k) T) fun v k => funext (k · trivial)
  · rintro _ ⟨v, rfl⟩; exact ⟨_, (comm ⟨_, x⟩ ⟨b, y⟩ (sub_sub_cancel ..) _ _ v).symm⟩

variable (𝔸 V) in
def koszul (c : G) : ℝ≥0∞ := ∑ p ∈ range (r + 2), homol 𝔸 V p (c + p • 𝔸.h)

variable (A κ X) in
def Part.IsSteady : Prop := ∀ ⦃y⦄, y ∈ κ.unit → ∀ ⦃a⦄, a ∈ A.nef → (X.row a).map (V.act a (a + y.g) y.x).hom = X.row (a + y.g)

theorem Part.IsSteady.epi (k : Y.IsSteady A κ) (unit : y ∈ κ.unit) (nef : a ∈ A.nef) (e : a + y.g = b) : Epi ((Y.mod X).act a b y.x) := by
  subst e
  rw [Part.act_mod (by rw [add_sub_cancel_left]; exact y.mem), ModuleCat.epi_iff_surjective]
  rintro ⟨_, v, m, rfl⟩
  obtain ⟨u, i, rfl⟩ := (k unit nef).ge m
  exact ⟨⟨_, u, i, rfl⟩, rfl⟩

theorem isIso_pow {C : Type*} [Category C] [Preadditive C] {M : GrMod 𝒜 C} (k : ∀ i < j, IsIso (M.act (a + i • y.g) (a + i • y.g + y.g) y.x)) (e : a + j • y.g = b) :
    IsIso (M.act a b (y.x ^ j)) := by
  induction j generalizing b with
  | zero => rw [zero_smul, add_zero] at e; rw [← e, pow_zero, M.act_one]; infer_instance
  | succ j ih =>
    have := ih (fun i l => k i (by omega)) rfl; have := k j j.lt_succ_self
    rw [← e, succ_nsmul, ← add_assoc, pow_succ', act_comp M (b := a + j • y.g) (by rw [add_sub_cancel_left]; exact SetLike.pow_mem_graded j y.mem)]; infer_instance

variable (w : IsWeak A κ h V) (unit : y ∈ κ.unit) (ny : y.g ∈ A.nef) (na : a ∈ A.nef)
include w unit ny na

theorem IsWeak.gauge_add (x : X.IsSteady A κ) (z : Y.IsSteady A κ) (j : ℕ) : 𝔤 (Y.row (a + j • y.g)) (X.row _) = 𝔤 (Y.row a) (X.row a) := by
  induction j with
  | zero => rw [zero_smul, add_zero]
  | succ j e => have n := add_mem na (nsmul_mem ny j); rw [succ_nsmul, ← add_assoc, ← x unit n, ← z unit n]; exact ((𝔤).map_eq (w.unit n y unit rfl).1 ..).trans e

theorem IsWeak.bijective (e : a + j • y.g = b) : Function.Bijective (V.act a b (y.x ^ j)) := (ConcreteCategory.isIso_iff_bijective _).1 <|
  isIso_pow (fun i _ => (ConcreteCategory.isIso_iff_bijective _).2 (w.unit (add_mem na (nsmul_mem ny i)) y unit rfl)) e

theorem IsWeak.socle_le {ι : Type} {t : ι → B} {g c} (ng : g ∈ A.nef) (m : ∀ i, t i ∈ 𝒜 g) {u v : ℕ} (e : a + u • y.g = b) (k : a + g + (v + u) • y.g = c) :
    𝔤 (⨅ i, (V.act b c (y.x ^ v * t i)).hom.ker) ⊥ ≤ 𝔤 (⨅ i, (V.act a (a + g) (t i)).hom.ker) ⊥ := by
  refine ((𝔤).comap_eq (f := (V.act a b (y.x ^ u)).hom) (w.bijective unit ny na e).2 ..).ge.trans ((𝔤).mono (fun x z => (Submodule.mem_iInf _).2 fun i => ?_) bot_le)
  have : V.act a (a + g) (t i) ≫ V.act _ c (y.x ^ (v + u)) = V.act a b (y.x ^ u) ≫ V.act b c (y.x ^ v * t i) := by
    rw [← act_comp V (by simpa using m i), ← act_comp V (by rw [← e, add_sub_cancel_left]; exact SetLike.pow_mem_graded u y.mem), pow_add, mul_assoc, mul_assoc,
      (Commute.pow_right (show Commute (t i) y.x from Subring.mem_center_iff.1 y.cen.2 (t i)) u).eq]
  exact (map_eq_zero_iff _ (w.bijective unit ny (add_mem na ng) k).1).1 (congr($this x).trans ((Submodule.mem_iInf _).1 z i))

end

variable {r T n j w : ℕ} {l : Stage r} {V : GrMod l.𝒜 (ModuleCat.{0} l.c.R)} {𝔹 : Axes l.𝒜 r} {y : Axes.Form l.𝒜} {X Y : Part V} {δ : ℝ}
local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable (T w l V 𝔹 y) in
structure Embedding where
  F : l.Cx
  f : Shadow V ((rowModuleFunctor _ _).obj (coh 0 F)) {c | T • l.h - c ∈ l.A.nef}
  has : l.κ.Has l.h F
  clean : Clean l.A (T • l.h) 0 F.obj
  weak : IsWeak l.A l.κ l.h V
  unit : y ∈ l.κ.unit
  tiny : ∀ y ∈ l.κ.unit, y.g ∈ l.A.nef ∧ l.h - y.g ∈ l.A.nef
  nef : 𝔹.h ∈ l.A.nef ∧ y.g ∈ l.A.nef
  eq : 𝔹.h + w • y.g = l.h
  pos : 0 < w

def gap (Y X : Part V) (a : l.G) : ℝ := (𝔤 (Y.row a) (X.row a)).toReal

namespace Embedding
variable (E : Embedding T w l V 𝔹 y)
include E

abbrev mod (Y X : Part V) : l.Mod := (E.f.gen Y).sp (E.f.gen X) (hasRows_rowModule _)

theorem exists_short {Z} (x : X ≤ Y) (z : Y ≤ Z) : ∃ (f : E.mod Y X ⟶ E.mod Z X) (g : _ ⟶ E.mod Z Y) (o : _), (ShortComplex.mk f g o).ShortExact :=
  ⟨_, _, Part.exists_short (hasRows_rowModule _) (E.f.gen_mono x) (E.f.gen_mono z)⟩

theorem exists_map {X' Y'} (x : X ≤ X') (z : Y ≤ Y') : ∃ f : E.mod Y X ⟶ E.mod Y' X', ∀ a, rank (f.app a) = len ((E.mod Y X').obj a) :=
  ⟨Part.spMap (hasRows_rowModule _) (E.f.gen_mono z) (E.f.gen_mono x), fun _ => by rw [Part.rank_spMap, Part.len_subquotient_eq]⟩

theorem len_self (X a) : len ((E.mod X X).obj a) = 0 := by simp [Part.len_subquotient_eq]

theorem early {c} (x : n ≤ T) (z : j ≤ T * w) (e : n • 𝔹.h + j • y.g = c) : T • l.h - c ∈ l.A.nef := by
  convert add_mem (nef_sub E.nef.1 x) (nef_sub E.nef.2 z) using 1; rw [← e, ← E.eq]; module

theorem isIso (x : X.IsSteady l.A l.κ) (z : Y.IsSteady l.A l.κ) {a b y} (unit : y ∈ l.κ.unit) (na : a ∈ l.A.nef) (m : T • l.h - b ∈ l.A.nef) (e : a + y.g = b) :
    IsIso ((E.mod Y X).act a b y.x) ∧ IsIso (((E.f.gen Y).sp ⊥ (hasRows_rowModule _)).act a b y.x) := by
  subst e
  have mem : y.x ∈ l.𝒜 (a + y.g - a) := by rw [add_sub_cancel_left]; exact y.mem
  have k : T • l.h - a ∈ l.A.nef := nef_trans m (by simpa using (E.tiny y unit).1)
  have step {X : Part V} (x : X.IsSteady l.A l.κ) : ((E.f.gen X).row a).map (((rowModuleFunctor _ _).obj (coh 0 E.F)).act a (a + y.g) y.x).hom = (E.f.gen X).row (a + y.g) := by
    rw [E.f.row_gen X ⟨a, k⟩, E.f.row_gen X ⟨_, m⟩, ← x unit na, ← Submodule.map_comp, ← Submodule.map_comp]
    exact congr((X.row a).map $(E.f.comm ⟨a, k⟩ ⟨_, m⟩ mem).hom).symm
  have := E.has.unit y unit
  have null := (add_eq_zero.1 ((Robustness.Hodge.shiftDefect_rowModule_eq_isoError (M := coh 0 E.F) (a := a) (b := a + y.g) (s := y.cen)).trans
    (by rw [isoError_eq_zero_iff.2 (isIso_act a 0), ENNReal.ofReal_zero]))).1
  have main {P} (p : (Part.row P a).map (((rowModuleFunctor _ _).obj (coh 0 E.F)).act a (a + y.g) y.x).hom = P.row _) : IsIso (((E.f.gen Y).sp P (hasRows_rowModule _)).act a (a + y.g) y.x) := by
    rw [← isoError_eq_zero_iff, isoError_eq, Part.rank_act _ mem, Part.len_subquotient_eq, Part.len_subquotient_eq, ← step z, ← p]
    erw [Diagonal.PartialClassEmbedding.gauge_map null]; ring
  exact ⟨main (step x), main (Submodule.map_bot _)⟩

theorem window {a} : a ∈ window l.κ l.h j → a ∈ l.A.nef ∧ j • l.h - a ∈ l.A.nef := by
  rintro ⟨n, m, rfl | ⟨s, o, rfl⟩⟩ <;> rw [mem_Icc] at m
  · exact ⟨nsmul_mem l.ample.nef n, nef_sub l.ample.nef m.2⟩
  exact ⟨nef_trans (one_nsmul l.h ▸ nef_sub l.ample.nef m.1 :) (E.tiny s o).2, sub_add (j • l.h) .. ▸ add_mem (nef_sub l.ample.nef m.2) (E.tiny s o).1⟩

theorem inverts (x : X.IsSteady l.A l.κ) (z : Y.IsSteady l.A l.κ) (m : 1 ≤ n ∧ n ≤ T) :
    l.κ.Inverts (E.mod Y X) (n • l.h) ∧ l.κ.Inverts ((E.f.gen Y).sp ⊥ (hasRows_rowModule _)) (n • l.h) := by
  exact forall₂_and.1 fun y o => E.isIso x z o (E.window ⟨n, mem_Icc.2 m, .inr ⟨y, o, rfl⟩⟩).1 (nef_sub l.ample.nef m.2) (sub_add_cancel ..)

theorem gap_eq (x : X.IsSteady l.A l.κ) (z : Y.IsSteady l.A l.κ) (n : ℕ) : gap Y X (n • l.h) = gap Y X (n • 𝔹.h) := by
  rw [← E.eq, smul_add, smul_smul]; exact congrArg ENNReal.toReal (E.weak.gauge_add E.unit E.nef.2 (nsmul_mem E.nef.1 n) x z _)

def Loses (δ : ℝ) : Prop := 0 ≤ δ ∧ ∀ n ∈ Icc 1 T, ∀ a : {c | T • l.h - c ∈ l.A.nef}, a.1 = n • 𝔹.h ∨ a.1 = n • l.h → 𝔤 (E.f.app a).hom.ker ⊥ ≤ .ofReal δ

variable {E}

theorem Loses.len_mod (k : E.Loses δ) (m : 1 ≤ n ∧ n ≤ T) {a} (e : a = n • 𝔹.h ∨ a = n • l.h) (Y X) :
    T • l.h - a ∈ l.A.nef ∧ 𝔤 (Y.row a) (X.row a) ≠ ∞ ∧ len ((E.mod Y X).obj a) ≤ gap Y X a ∧ gap Y X a ≤ len ((E.mod Y X).obj a) + δ := by
  have o : T • l.h - a ∈ l.A.nef := e.elim (fun e => E.early (j := 0) m.2 (by simp) (by simp [e])) (· ▸ nef_sub l.ample.nef m.2)
  have fin (A C : Submodule l.c.R (V.obj a)) : 𝔤 A C ≠ ∞ := ne_top_of_le_ne_top (elen_eq_top_bot (V.obj a) ▸
    E.weak.finite (e.elim (· ▸ nsmul_mem E.nef.1 n) (· ▸ nsmul_mem l.ample.nef n))) (QuaternionForms.Gauge.mono _ le_top bot_le)
  rw [Part.len_subquotient_eq, E.f.row_gen Y ⟨a, o⟩, E.f.row_gen X ⟨a, o⟩, QuaternionForms.Gauge.map_map]
  refine ⟨o, fin _ _, ENNReal.toReal_mono (fin _ _) (QuaternionForms.Gauge.anti_right _ le_sup_left), (ENNReal.toReal_le_add (QuaternionForms.Gauge.triangle ..) (fin _ _) (fin _ _)).trans
    (add_le_add_right (ENNReal.toReal_le_of_le_ofReal k.1 ?_) _)⟩
  exact (QuaternionForms.Gauge.self_sup ..).trans_le ((QuaternionForms.Gauge.anti_right _ bot_le).trans (k.2 n (mem_Icc.2 m) ⟨a, o⟩ e))

end Embedding

variable (r) in
set_option maxHeartbeats 1000000 in
theorem exists_flat [NeZero r] (K : ℕ) : ∃ T ≥ K, ∀ᶠ N : ℕ in atTop, ∀ {w} {l : Stage r} {V 𝔹 y} (E : Embedding T w l V 𝔹 y) {X Y : Part V} {η},
    l.κ.Small l.A ((N : ℝ)⁻¹ • l.h) → X.IsSteady l.A l.κ → Y.IsSteady l.A l.κ → E.Loses η → (∀ n ∈ Icc 1 T, koszul 𝔹 (Y.mod X) (n • 𝔹.h) ≤ .ofReal η) →
      Casts (Y.mod X) ((rowModuleFunctor _ _).obj (E.mod Y X)) l.κ l.h K (N * η) ∧
      ∃ Q : l.Cx, IsNear l.κ l.h K (E.mod Y X) Q (N * η) ∧ ∀ θ ∈ Set.Icc 0 1, l.κ.gauge l.h θ Q ≤ N * l.κ.gauge l.h θ E.F := by
  obtain ⟨P, near, big⟩ := ((eventually_isNear r K).and (eventually_gt_atTop K)).exists
  obtain ⟨T, hT⟩ : ∃ T, T = P + 4 * steps r + r + 3 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = (r + 2) * (2 * 2 ^ (r + 1)) + 1 := ⟨_, rfl⟩
  refine ⟨T, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop P, tendsto_natCast_atTop_atTop.eventually_ge_atTop (P * (flawCostConstant r (r + 1) * (C + 2 ^ (r + 1) * ((r + 2) * C))) : ℝ)]
    with N le large w l V 𝔹 y E X Y η small x z lose reg
  have nef := l.ample.nef; have pos := lose.1
  obtain ⟨g, null⟩ := exists_through (W := {c | T • l.h - c ∈ l.A.nef}) ((E.f.gen Y).finite_mod (E.f.gen X) (hasRows_rowModule _)) (𝟙 _) (𝟙 _) fun _ => ⟨IsIso.id _, inferInstance⟩
  have err {n} (m : 1 ≤ n ∧ n ≤ T) (a : {c | T • l.h - c ∈ l.A.nef}) (e : a = n • 𝔹.h ∨ a = n • l.h) : error (((E.f.mod Y X).comp g).app a) ≤ η := by
    have : erank (((E.f.mod Y X).comp g).app a) = 𝔤 ((E.f.gen Y).row a) ((E.f.gen X).row a) := by
      rw [E.f.row_gen Y a, ← Part.erank_step _ (E.f.le_gen Y a) (E.f.le_gen X a), erank_gauge, erank_gauge, ← Diagonal.PartialClassEmbedding.gauge_map (null a), Submodule.map_bot]
      exact congrArg (𝔤 · ⊥) (LinearMap.range_comp ..)
    have k := (lose.len_mod m e Y X).2.2.2
    rw [error, this, Part.elen_mod_obj, Frame.length_gradedPoints_obj, ENNReal.toReal_ofReal (len_nonneg _), ← Part.len_subquotient_eq (hasRows_rowModule _)]
    change gap Y X a + len ((E.mod Y X).obj a) - 2 * len ((E.mod Y X).obj a) ≤ η; linarith only [k]
  have flat {n u j : ℕ} {a b} (e : n • 𝔹.h + u • y.g = a) (k : a + j • y.g = b) (m : n ≤ T) (o : u + j ≤ T * w) : isoError ((E.mod Y X).act a b (y.x ^ j)) = 0 :=
    isoError_eq_zero_iff.2 <| isIso_pow (fun i _ => (E.isIso x z E.unit (e ▸ add_mem (add_mem (nsmul_mem E.nef.1 n) (nsmul_mem E.nef.2 u)) (nsmul_mem E.nef.2 i))
      (E.early (j := u + i + 1) m (by omega) (by rw [← e]; module)) rfl).1) k
  have first {n} (m : 1 ≤ n ∧ n + r + 2 ≤ T) : koszulHomologyLength₃ 𝔹 (E.mod Y X) (n • 𝔹.h) ≤ C * η := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), Robustness.Hodge.koszulHomologyLength_eq_sum_homology]
    have row {k} {a : {c | T • l.h - c ∈ l.A.nef}} (m : 1 ≤ k ∧ k ≤ T) (e : a = k • 𝔹.h) :
        𝔤 (((E.f.mod Y X).comp g).app a).hom.ker ⊥ ≤ .ofReal η ∧ 𝔤 ⊤ (((E.f.mod Y X).comp g).app a).hom.range ≤ .ofReal η := by
      obtain ⟨x, y⟩ := le_error (((E.f.mod Y X).comp g).app a) ((Part.elen_mod_obj ..).trans_ne (lose.len_mod m (.inl e) Y X).2.1) (hasRows_rowModule _ _)
      have := ENNReal.ofReal_le_ofReal (err m a (.inl e))
      exact ⟨x.trans this, y.trans this⟩
    refine (sum_le_sum fun (p : ℕ) i => have := mem_range.1 i; ((E.f.mod Y X).comp g).homol_le (𝔸 := 𝔹) (b := n • 𝔹.h + p • 𝔹.h) p
      (nef_trans (lose.len_mod (n := n + p) (by omega) (.inl (add_smul ..).symm) Y X).1 (by simpa using E.nef.1))
      (E.early (n := n + p) (j := 0) (by omega) (by simp) (by module)) (E.early (n := n + p + 1) (j := 0) (by omega) (by simp) (by module)) (row (k := n + p + 1) (by omega) (by module)).1
        (row (k := n + p) (by omega) (by module)).2).trans ?_
    simp only [sum_add_distrib]
    grw [← koszul, reg n (mem_Icc.2 (by omega)), ENNReal.ofReal_mul' pos, ENNReal.ofReal_natCast, hC]
    apply le_of_eq; simp; ring
  obtain ⟨φ, _⟩ := (E.f.gen Y).exists_mono (hasRows_rowModule _) (pointRowsModuleIso (coh 0 E.F))
  let p := Part.spMap (hasRows_rowModule _) (le_refl (E.f.gen Y)) (show ⊥ ≤ E.f.gen X from fun _ => bot_le)
  have : Epi p := (GrMod.epi_iff _).2 fun a => (epi_iff_rank _).2 ((Part.rank_spMap ..).trans (Part.len_subquotient_eq ..).symm)
  obtain ⟨Q, n, gauge⟩ := near l l.ample.axes rfl (small.mono nef (inv_anti₀ (mod_cast by omega) (mod_cast le))) φ p E.has fun n m => by
    rw [mem_Icc] at m
    refine ⟨E.clean (nef_sub nef), (E.inverts x z (by omega)).symm, Robustness.Hodge.koszulDefect_larger_polarisation_le (A := l.A) (𝔸₁ := 𝔹) (e := y ^ w) (η := C * η) nef (by simpa using! E.eq)
      (fun k _ i _ j _ => ?_) fun k _ => ?_⟩
    · rw [show (y ^ w).x ^ j = y.x ^ (w * j) from (pow_mul y.x w j).symm, show l.ample.axes.h = l.h from rfl]
      exact (flat (n := n + k + i + j) (u := (n + i) * w) (by rw [← E.eq]; module) (by rw [← E.eq]; module) (by omega)
        (by rw [mul_comm w, ← add_mul]; exact Nat.mul_le_mul_right w (by omega))).trans_le (by positivity)
    have := Robustness.Hodge.abs_koszulHomologyLength_sub_le_of_scalar (𝔸 := 𝔹) (M := E.mod Y X) (a := (n + k) • 𝔹.h) (b := n • l.h + k • 𝔹.h) (y.cen ^ (n * w)) fun i _ =>
      (flat (n := n + k + i) (u := 0) (j := n * w) (by module) (by rw [← E.eq]; module) (by omega) (by rw [zero_add]; exact Nat.mul_le_mul_right w (by omega))).le
    linarith only [(abs_le.1 this).1, first (n := n + k) (by omega)]
  have bound := mul_le_mul_of_nonneg_right large pos
  refine ⟨⟨?_, ((E.f.mod Y X).comp g).mono ?_, fun n m => (err (by rw [mem_Icc] at m; omega) _ (.inr rfl)).trans (le_mul_of_one_le_left pos (mod_cast by omega))⟩,
    Q, ⟨n.has, n.roof.mono (by linarith only [bound]), fun k m => (n.irreg k m).trans (by linarith only [bound])⟩,
    fun θ m => (gauge θ m).trans (mul_le_mul_of_nonneg_right (mod_cast le) (Kind.gauge_nonneg m.1))⟩
  · exact fun m => (Part.elen_mod_obj ..).trans_ne (ne_top_of_le_ne_top (elen_eq_top_bot (V.obj _) ▸ E.weak.finite (E.window m).1) (QuaternionForms.Gauge.mono _ le_top bot_le))
  · exact fun _ m => nef_trans (nef_sub nef) (E.window m).2

end FormsAsCovers.Summit.Generic
