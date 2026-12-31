import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.RankFromBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.IntervalRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.HilbertPolynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Finset Filter Topology Transport Transport.Frame Products
open GenericFibreTheory.Rational hiding pre
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open Language.Thick (coh)
open Products.Rough (HasLengths ex dm constants sharp isSharp_sharp)
open Rate.Fast (toSpaces)

variable {P K : Type} [Divisors P] [GaussianFoundations.Laurent.OpField K] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h a : Deg H}

section
variable {M M' : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] [HasLengths M']

instance hasLengths_quot {S : Products.GradedSubmodules M} : HasLengths (Products.GradedSubmodules.quot S) := fun a => inferInstanceAs (Rough.Finite' K (M.obj a ⧸ S.1 a))

instance hasLengths_flat (E : Y.flat.Sheaf H) : HasLengths E.M := fun a => ⟨E.finite a⟩

variable (M) in
def spaces : GrMod (Y.all.deg H) (Spaces Kᵐᵒᵖ) := toSpaces.obj ⟨M, fun _ => QuaternionForms.Rk.ne_top _ _⟩

theorem len_spaces : len ((spaces M).obj a) = dm (⊤ : Submodule Kᵐᵒᵖ (M.obj a)) := Rate.Fast.len_toSpaces ..

def onSpaces (f : M ⟶ M') : spaces M ⟶ spaces M' := toSpaces.map ⟨f⟩

theorem rank_onSpaces (f : M ⟶ M') : rank ((onSpaces f).app a) = dm (f.app a).hom.range := (Rate.Fast.rank_toSpaces ..).trans (congrArg _ (Sub.erank_eq _))

variable (M) in
def ofWhole : sp (⊤ : Products.GradedSubmodules M) ⊥ ⟶ spaces M := onSpaces (M := Products.GradedSubmodules.step (⊥ : Products.GradedSubmodules M) ⊤) (Products.GradedSubmodules.incl _ ≫ ⟨fun _ => ModuleCat.ofHom (Submodule.liftQ ⊥ .id bot_le), fun _ _ _ => by ext; rfl⟩)

theorem isIso_ofWhole (a) : IsIso ((ofWhole M).app a) :=
  have := (epi_iff_rank ((ofWhole M).app a)).2 ((rank_onSpaces _).trans ((congrArg dm (LinearMap.range_eq_top.2 fun v => by exact ⟨⟨_, v, trivial, rfl⟩, rfl⟩)).trans len_spaces.symm))
  isIso_of_epi_of_len_le _ (len_sp_obj_eq_ex.trans len_spaces.symm).le

theorem flaw_spaces_le_flaw_top (𝔸 : Axes (Y.all.deg H) d) (a) : Robustness.Ranks.koszulHomologyLength₃ 𝔸 (spaces M) a ≤ Rough.submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : Products.GradedSubmodules M) a := by
  let f : M ⟶ (rowModuleFunctor _ _).obj (spaces M) := liftToModuleHom (N := spaces M) (𝟙 _)
  have key {N : GrMod (Y.all.deg H) (Spaces Kᵐᵒᵖ)} (u : M.map (toQuot _) ⟶ N.map (isFinite _).ι) (a) (_ : IsIso (u.app a)) : IsIso ((toQuot _).map ((liftToModuleHom u).app a)) :=
    ((toQuot _).map_comp ((toPoints _).app _) ((points _).map (u.app a))).symm ▸ IsIso.comp_isIso' inferInstance ((points _ ⋙ toQuot _).map_isIso (u.app a))
  have null (a) := Rough.lens_of_iso (f.app a) (key _ a (IsIso.id _))
  have x := (le_abs_self _).trans (Rough.abs_submoduleKoszulLength_sub_le_sum (z := 𝔸.cen) (e := 𝔸.h) (le_top : Products.GradedSubmodules.map f ⊤ ≤ _) a)
  have y := (le_abs_self _).trans (Rough.abs_submoduleKoszulLength_sub_le_sum (z := 𝔸.cen) (e := 𝔸.h) (bot_le : _ ≤ Rough.pre f ⊥) a)
  rw [sum_eq_zero fun T _ => by exact (congrArg (ex ⊤) (Submodule.map_top _)).trans (null _).2] at x
  rw [sum_eq_zero fun T _ => by exact (null _).1, Rough.submoduleKoszulLength_bot] at y
  have := (Rough.submoduleKoszulLength_map_two_of_three (z := 𝔸.cen) 𝔸.mem f ⊤ a).2.2
  rw [top_inf_eq] at this
  rw [← Rough.koszulDefect_top_rowModule]; linarith

end

variable {η : ℝ}

def IsClose (h : Deg H) (K : ℕ) (η : ℝ) (M : Y.Mod H) [HasLengths M] (Q : Y.Cx H) : Prop := ∃ (T : _) (u : spaces M ⟶ T) (v : coh 0 Q ⟶ T),
  ∀ n ∈ Icc 1 K, isoError (u.app (n • h)) ≤ η ∧ isoError (v.app (n • h)) ≤ η ∧ irreg Q (n • h) ≤ η

theorem IsClose.mono {k n} {M : Y.Mod H} [HasLengths M] {Q} : IsClose h k η M Q → n ≤ k → IsClose h n η M Q
  | ⟨_, u, v, c⟩, l => ⟨_, u, v, fun i m => c i (Icc_subset_Icc_right l m)⟩

theorem IsClose.choose (h : Deg H) (K η) (M : Y.Mod H) [HasLengths M] (Q : Y.Cx H) : ∃ (T : _) (u : spaces M ⟶ T) (v : coh 0 Q ⟶ T), IsClose h K η M Q →
    ∀ n ∈ Icc 1 K, isoError (u.app (n • h)) ≤ η ∧ isoError (v.app (n • h)) ≤ η ∧ irreg Q (n • h) ≤ η :=
  (em (IsClose h K η M Q)).elim (fun ⟨T, u, v, l⟩ => ⟨T, u, v, fun _ => l⟩) fun n => ⟨spaces M, 0, 0, (absurd · n)⟩

theorem IsClose.row_le {k n} {M : Y.Mod H} [HasLengths M] {Q} (c : IsClose h k η M Q) (m : n ∈ Icc 1 k) :
    Tests.Mods.row Q (n • h) ≤ dm (⊤ : Submodule Y.Cᵐᵒᵖ (M.obj (n • h))) + 3 * η := by
  obtain ⟨T, u, v, l⟩ := c
  obtain ⟨x, y, z⟩ := l n m
  unfold irreg at z
  rw [← len_spaces]
  linarith only [z, abs_le.1 ((abs_len_sub_le _).trans x), abs_le.1 ((abs_len_sub_le _).trans y)]

structure Framing (d : ℕ) (C₀ : ℝ) where
  (b o N : ℕ)
  C : ℝ
  two : 2 ≤ o
  one : 1 ≤ C
  window {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H h z} {σ : Stability (Y.Cx H)} : IsSharp (Y.all.rich H) h C₀ z σ →
    Ranks.IsWindow (Y.all.rich H) h (3 * d + 2 + 2) b N C (σ.comap (tw _ _ (o • h)))

theorem nonempty_framing (d C₀) [NeZero d] : Nonempty (Framing d C₀) := by
  obtain ⟨b, o, N, two, -, w⟩ := Ranks.exists_window d (a := 3 * d + 2 + 2) (by omega)
  obtain ⟨C, l, w⟩ := ((eventually_ge_atTop 1).and (w C₀)).exists
  exact ⟨b, o, N, C, two, l, fun {_ _ _ Y H _ _ _} => w ⟨Y.all.rich H, ⟨Y.Cᵐᵒᵖ⟩⟩ (moves Y H)⟩

def IsFull (h : Deg H) (K : ℕ) (η : ℝ) (M : Y.Mod H) [HasLengths M] (Q : Y.Cx H) : Prop := ∀ n ∈ Icc 1 K, ∀ a s,
  len ((coh 0 Q).obj (n • h)) - rank ((coh 0 Q).act a (n • h) s) ≤ len ((spaces M).obj (n • h)) - rank ((spaces M).act a (n • h) s) + η

theorem coker_cospan {F M₀ M N T : GrMod (Y.all.deg H) (Spaces Kᵐᵒᵖ)} {p : F ⟶ M} {g : F ⟶ N} {u : M ⟶ T} {v} (e : p ≫ u = g ≫ v) (j : M₀ ⟶ M) {b} (_ : Epi (p.app a)) (_ : IsIso (j.app b))
    (x : isoError (u.app b) ≤ η) (y : isoError (v.app b) ≤ η) (s) : len (N.obj b) - rank (N.act a b s) ≤ len (M₀.obj b) - rank (M₀.act a b s) + 2 * η := by
  have h₁ : rank (M.act a b s ≫ u.app b) ≤ rank (N.act a b s) := by
    rw [← rank_epi_comp (p.app a), u.comm, ← Category.assoc, ← GrMod.comp_app, e, GrMod.comp_app, Category.assoc, ← v.comm]
    exact (rank_comp_le_right ..).trans (rank_comp_le_left ..)
  have h₂ : rank (M₀.act a b s) ≤ rank (M.act a b s) := by rw [← rank_comp_mono _ (j.app b), j.comm]; exact rank_comp_le_right ..
  rw [isoError_eq] at x y
  linarith only [x, y, h₁, h₂, rank_sylvester (M.act a b s) (u.app b), len_congr (asIso (j.app b)), rank_le_src (u.app b), rank_le_tgt (v.app b)]

set_option maxHeartbeats 800000 in
theorem exists_rounding_isClose [NeZero d] {C₀ C : ℝ} {n₀ o : ℕ} (big : d ≤ n₀) (two : 2 ≤ o) (one : 1 ≤ C) (b N₀ K : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H h z} {σ : Stability (Y.Cx H)}
    (f : IsSharp (Y.all.rich H) h C₀ z σ) (_ : Ranks.IsWindow (Y.all.rich H) h (n₀ + 1) b N₀ C (σ.comap (tw _ _ (o • h))))
    (E : Y.Sheaf H) {M} [HasLengths M] (π : E.M ⟶ M) {D η}, (∀ a, Function.Surjective (π.app a)) → IsThick E.cx → AreSmall Y D ((N : ℝ)⁻¹ • h) → 0 ≤ η →
    (∀ n ∈ Icc 1 (K + N), Rough.submoduleKoszulLength f.ample.axes.cen h (⊤ : Products.GradedSubmodules M) (n • h) ≤ η ∧ ∀ g : Deg H, g.1 ∈ D → M.act (n • h) (n • h + g) (Y.all.of g 1) = 0) →
    ∃ Q, IsFull h K (2 * (N * η)) M Q ∧ (kind Y H D).Has h Q ∧ IsTestObject C₀ h σ ((tw _ _ (o • h)).obj Q) ∧ (∀ θ ∈ Set.Icc 0 1, gauge h θ Q ≤ 2 * N * gauge h θ E.cx) ∧ IsClose h K (N * η) M Q ∧
      letI τ := σ.comap (tw _ _ (o • h)); ∃ A, IsExt A E.cx Q ∧ τ.below (1 / 5) A ∧ τ.Between (-(1 / 2)) (1 / 5) Q := by
  filter_upwards [exists_rounded d (N₀ + K) big one, eventually_ge_atTop n₀, tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * C)]
    with N round l₀ l₁ P _ X Y H h z σ f window E M _ π D η onto thick small _ l
  have am := f.ample; have := NeZero.pos d
  let u := (GrMod.mapCoefficientsFunctor _ (toQuot Y.Cᵐᵒᵖ)).map ((HomologicalComplex.homologyFunctorSingleIso _ (.up ℤ) 0).inv.app E.M) ≫ (Rate.Roof.toRows (Y.all.axes H) _ 0).app _
  let w : spaces E.M ⟶ coh 0 E.cx := ⟨fun a => ObjectProperty.homMk (u.app a), fun a b x => ObjectProperty.hom_ext _ (u.comm a b x)⟩
  have square a := (IsPushout.of_hasPushout (onSpaces π) w).map (GrMod.eval _ _ a)
  have iso (n : ℕ) : IsIso ((pushout.inl (onSpaces π) w).app (n • h)) :=
    have : IsIso ((isFinite _).ι.map (w.app (n • h))) := IsIso.comp_isIso' ((GrMod.eval _ _ (n • h) ⋙ toQuot _).mapIso
      ((HomologicalComplex.homologyFunctorSingleIso _ (.up ℤ) 0).app E.M)).isIso_inv (Rate.Roof.isIso_toRows (E.regular _ (Rough.convex_nsmul am.nef n)) 0)
    (square (n • h)).isIso_inl_of_isIso (inst := isIso_of_reflects_iso (w.app (n • h)) (isFinite _).ι)
  have epi a : Epi ((pushout.inr (onSpaces π) w).app a) := (square a).epi_inr_of_epi (inst := (epi_iff_rank ((onSpaces π).app a)).2 (by
    rw [rank_onSpaces, len_spaces, LinearMap.range_eq_top.2 (onto a)]))
  have flaw n (m : n ∈ Icc 1 (K + N)) : Ranks.koszulHomologyLength₃ am.axes (pushout (onSpaces π) w) (n • h) ≤ η :=
    (Ranks.defect_le_add_of_isoError_le (η := 0) (pushout.inl (onSpaces π) w) fun k _ => by
      rw [am.axes_h, ← add_smul]; exact (isoError_of_isIso _).le).2.trans (by simpa using (flaw_spaces_le_flaw_top am.axes _).trans (l n m).1)
  obtain ⟨A, Q, t, low, band, kill, T, x, y, ⟨_, comm⟩, near⟩ := round am.axes (pushout.inr (onSpaces π) w) (window.grow le_self_add le_rfl) epi (fun _ => Rough.irregularity_sheafComplex_eq_zero E)
    fun n m => flaw n (Icc_subset_Icc_right le_add_self m)
  have below : Below (Y.all.rich H) h N 1 Q E.cx := ((window.cut t low.mono band.1).third t).mono (by linarith only [l₁, one])
  have := Real.pi_gt_three
  refine ⟨Q, fun n m a => have k := near n (Icc_subset_Icc_right le_add_self m); coker_cospan comm _ (epi a) (iso n) k.1 k.2.1,
    ⟨Ranks.Kind.Has.thick_below (κ := kind Y H ∅) ⟨(isThick_iff am).1 thick, fun _ m => m.1.elim, nofun⟩ am.nef below, fun y ⟨m, e⟩ =>
      kill y ((small.dom m).of_le am.nef (inv_anti₀ (by positivity) l₁)) ?_, nofun⟩,
    isProbe_of_isFine_of_isPart f (Rough.isFine_twist_of_two_le am E nofun two)
      ⟨.quot .base (t.map (tw _ _ (o • h))) (low.mono (θ := Real.pi / 6)), band.1.mono (θ := -(2 * Real.pi / 3)), band.2.mono (θ := Real.pi / 6)⟩,
    fun θ m => Ranks.Kind.gauge_below (κ := kind Y H D) m am.nef below, ⟨T, pushout.inl _ _ ≫ x, y, fun n m => (near n (Icc_subset_Icc_right le_add_self m)).imp_left
      (le_trans ((isoError_comp_le ..).trans (add_le_of_nonpos_left (isoError_of_isIso _).le)))⟩, A, t, low, band⟩
  have z : (spaces M).act (n₀ • h) (n₀ • h + y.g) y.x = 0 := ObjectProperty.hom_ext _
    (((toQuot _).congr_map ((congrArg _ (congrArg Subtype.val e)).trans ((l _ (mem_Icc.2 (by omega))).2 _ m))).trans (Functor.map_zero ..))
  exact zero_of_epi_comp ((pushout.inl (onSpaces π) w).app (n₀ • h)) ((GrMod.Hom.comm ..).symm.trans ((z =≫ _).trans zero_comp))

theorem exists_full [NeZero d] {C₀} (k : Framing d C₀) (K : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H h z} {σ : Stability (Y.Cx H)}
    (f : IsSharp (Y.all.rich H) h C₀ z σ) (E : Y.Sheaf H) {M} [HasLengths M] (π : E.M ⟶ M) {D η}, (∀ a, Function.Surjective (π.app a)) → IsThick E.cx → AreSmall Y D ((N : ℝ)⁻¹ • h) → 0 ≤ η →
    (∀ n ∈ Icc 1 (K + N), Rough.submoduleKoszulLength f.ample.axes.cen h (⊤ : Products.GradedSubmodules M) (n • h) ≤ η ∧ ∀ g : Deg H, g.1 ∈ D → M.act (n • h) (n • h + g) (Y.all.of g 1) = 0) →
    ∃ Q, IsFull h K (2 * (N * η)) M Q ∧ (kind Y H D).Has h Q ∧ IsTestObject C₀ h σ ((tw _ _ (k.o • h)).obj Q) ∧ (∀ θ ∈ Set.Icc 0 1, gauge h θ Q ≤ 2 * N * gauge h θ E.cx) ∧ IsClose h K (N * η) M Q ∧
      letI τ := σ.comap (tw _ _ (k.o • h)); ∃ A, IsExt A E.cx Q ∧ τ.below (1 / 5) A ∧ τ.Between (-(1 / 2)) (1 / 5) Q :=
  (exists_rounding_isClose (d := d) (C₀ := C₀) (n₀ := 3 * d + 3) (by omega) k.two k.one k.b k.N K).mono fun _ l _ _ _ _ _ _ _ _ f => l f (k.window f)

theorem exists_close [NeZero d] {C₀} (k : Framing d C₀) (K : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H h z} {σ : Stability (Y.Cx H)}
    (f : IsSharp (Y.all.rich H) h C₀ z σ) (E : Y.Sheaf H) {M} [HasLengths M] (π : E.M ⟶ M) {D η}, (∀ a, Function.Surjective (π.app a)) → IsThick E.cx → AreSmall Y D ((N : ℝ)⁻¹ • h) → 0 ≤ η →
    (∀ n ∈ Icc 1 (K + N), Rough.submoduleKoszulLength f.ample.axes.cen h (⊤ : Products.GradedSubmodules M) (n • h) ≤ η ∧ ∀ g : Deg H, g.1 ∈ D → M.act (n • h) (n • h + g) (Y.all.of g 1) = 0) →
    ∃ Q, (kind Y H D).Has h Q ∧ IsTestObject C₀ h σ ((tw _ _ (k.o • h)).obj Q) ∧ (∀ θ ∈ Set.Icc 0 1, gauge h θ Q ≤ 2 * N * gauge h θ E.cx) ∧ IsClose h K (N * η) M Q ∧
      letI τ := σ.comap (tw _ _ (k.o • h)); ∃ A, IsExt A E.cx Q ∧ τ.below (1 / 5) A ∧ τ.Between (-(1 / 2)) (1 / 5) Q :=
  (exists_full k K).mono fun _ l _ _ _ _ _ _ _ _ f E _ _ π _ _ a b c p e => (l f E π a b c p e).imp fun _ => And.right

theorem rank_close {ι : Type} {𝒰 : Ultrafilter ι} {Y : ι → X.Over} {H} (μ : ModuleRankFunction 𝒰 Y H) {M : ∀ i, (Y i).Mod (H i)} [∀ i, HasLengths (M i)] {Q}
    (q : Ranks.IsDeep 𝒰 (L := fun i => own (μ.am i) (μ.κ i)) Q) {S : ∀ i, (own (μ.am i) (μ.κ i)).Mod} (fit : Ranks.IsFit 𝒰 μ.N S) (f : ∀ i, S i ⟶ spaces (M i))
    (iso : ∀ i a, IsIso ((f i).app a)) (c : ∀ᶠ i in 𝒰, IsClose (μ.h i) μ.N η (M i) (Q i)) : |μ.σ S - μ.σ fun i => coh 0 (Q i)| ≤ 2 * μ.N ^ 2 * η := by
  choose T u v l using fun i => IsClose.choose (μ.h i) μ.N η (M i) (Q i)
  have k i (c : IsClose (μ.h i) μ.N η (M i) (Q i)) n (m : n ∈ Icc 1 μ.N) : isoError ((f i ≫ u i).app (n • μ.h i)) ≤ η := ((isoError_comp_le ..).trans (add_le_of_nonpos_left (isoError_of_isIso _).le)).trans (l i c n m).1
  have b : Ranks.IsFit 𝒰 (L := fun i => own (μ.am i) (μ.κ i)) μ.N T := fit.elim fun m a => ⟨η + m, (a.and c).mono fun i a n p =>
    ⟨(sub_le_iff_le_add.1 (abs_sub_le_iff.1 ((abs_len_sub_le _).trans (k i a.2 n p))).2).trans (add_le_add le_rfl (a.1 n p).1), fun _ m => (μ.unit i ▸ m).elim⟩⟩
  have x := μ.rank.near (fun i => f i ≫ u i) fit b (c.mono fun i c => sum_le_card_nsmul _ _ _ (k i c))
  have y := μ.rank.near v (q.isFit _).1 b (c.mono fun i c => sum_le_card_nsmul _ _ _ fun n m => (l i c n m).2.1)
  rw [abs_sub_comm] at y
  exact (abs_sub_le ..).trans ((add_le_add x y).trans_eq (by simp; ring))

end FormsAsCovers.Summit.Robustness.Values
