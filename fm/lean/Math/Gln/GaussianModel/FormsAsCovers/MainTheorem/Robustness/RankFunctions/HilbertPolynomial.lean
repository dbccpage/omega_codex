import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Finset Filter Topology Transport Transport.Frame Products ZeroObject
open GenericFibreTheory.Rational hiding pre
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open Language.Thick (coh)
open Products.Rough (HasLengths ex dm constants sharp isSharp_sharp)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over}

section
variable {H : (convex P).Convex} {h : Deg H} {K : ℕ} {η : ℝ}

theorem isClose_of {M : Y.Mod H} [HasLengths M] {Q : Y.Cx H} (f : M ⟶ rowsOf Q) (S : Products.GradedSubmodules M) (l : ∀ n ∈ Icc 1 K, letI a := n • h
    ex ⊤ (S.1 a) + len ((coh 0 Q).obj a) - 2 * dm (f.app a).hom.range + dm ((S.1 a).map (f.app a).hom) ≤ η ∧ dm ((S.1 a).map (f.app a).hom) ≤ η ∧ irreg Q a ≤ η) :
    IsClose h K η (Products.GradedSubmodules.quot S) Q := by
  let T := Products.GradedSubmodules.map f S
  let u : Products.GradedSubmodules.quot S ⟶ Products.GradedSubmodules.quot T := ⟨fun a => ModuleCat.ofHom (Submodule.mapQ _ _ (f.app a).hom (Submodule.le_comap_map ..)), fun a b x =>
    ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun v => congrArg (T.1 b).mkQ (Rough.hom_act f x v)))⟩
  let j : coh 0 Q ⟶ spaces (rowsOf Q) := ⟨fun a => ObjectProperty.homMk ((pointsIso _).hom.app _), fun _ _ _ => ObjectProperty.hom_ext _ ((pointsIso _).hom.naturality _)⟩
  refine ⟨_, onSpaces u, j ≫ onSpaces (Products.GradedSubmodules.proj T), fun n m => ?_⟩
  obtain ⟨x, y, z⟩ := l n m
  generalize n • h = a at x y z ⊢
  have quot {V : Type} [AddCommGroup V] [Module Y.Cᵐᵒᵖ V] (U : Submodule Y.Cᵐᵒᵖ V) : dm (⊤ : Submodule Y.Cᵐᵒᵖ (V ⧸ U)) = ex ⊤ U := congrArg ENNReal.toReal (QuaternionForms.Rk.top_bot_quotient U)
  have h₁ : len ((spaces (Products.GradedSubmodules.quot T)).obj a) = len ((coh 0 Q).obj a) - dm ((S.1 a).map (f.app a).hom) :=
    len_spaces.trans ((quot _).trans ((Rough.ex_of_le le_top).trans (congrArg (· - _) (Rough.length_top_rowModule ..))))
  have : IsIso (j.app a) := (ObjectProperty.isoMk (isFinite _) (X := (coh 0 Q).obj a) (Y := (spaces (rowsOf Q)).obj a) ((pointsIso _).app _)).isIso_hom
  refine ⟨?_, ((isoError_comp_le ..).trans (add_le_of_nonpos_left (isoError_of_isIso (j.app a)).le)).trans ?_, z⟩ <;> rw [isoError_eq, h₁, len_spaces, rank_onSpaces]
  · have h₂ : ex (f.app a).hom.range (T.1 a) ≤ dm (u.app a).hom.range := (dm_map_mkQ _).ge.trans (Rough.dim_submodule_mono (by rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨(S.1 a).mkQ v, rfl⟩))
    linarith only [x, h₂, quot (S.1 a), show dm (f.app a).hom.range ≤ ex (f.app a).hom.range (T.1 a) + dm ((S.1 a).map (f.app a).hom) from Rough.ex_triangle ..]
  rw [LinearMap.range_eq_top.2 (show Function.Surjective ((Products.GradedSubmodules.proj T).app a).hom from Submodule.mkQ_surjective _), ← len_spaces (M := Products.GradedSubmodules.quot T), h₁]
  linarith only [y, show dm (⊤ : Submodule Y.Cᵐᵒᵖ ((rowsOf Q).obj a)) = len ((coh 0 Q).obj a) from Rough.length_top_rowModule ..]

open Ranks in
theorem exists_spanned (d N₀ K : ℕ) [NeZero d] {C₀ : ℝ} (one : 1 ≤ C₀) : ∀ᶠ N : ℕ in atTop, ∀ {G B S L : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B]
    {𝒜 : G → S} [GradedRing 𝒜] [GaussianFoundations.Laurent.OpField L] [Module ℝ G] [Algebra ℚ Lᵐᵒᵖ] {𝔹 : Axes 𝒜 d} {R : Language.Rich 𝔹} (𝔸) [Same 𝔹 𝔸] {h a b η} {σ : Stability (𝔹.Mod Lᵐᵒᵖ)}
    {F : 𝔹.Mod Lᵐᵒᵖ} {Z : Products.GradedSubmodules (rowsOf F)} (z : Rough.Spanned σ (a • h) Z), IsWindow R h a b N₀ C₀ σ → 𝔸.h = h → d < a → (∀ n : ℕ, irreg F (n • h) = 0) →
    (∀ n ∈ Icc 1 N, Rough.submoduleKoszulLength 𝔸.cen h Z (n • h) ≤ η) → ∀ n ∈ Icc 1 K, letI c := n • h
      len ((coh 0 F).obj c) - dm (Z.1 c) + len ((coh 0 z.T.Z).obj c) - 2 * rank ((cohMap z.T.q).app c) + z.escape c ≤ N * η ∧ z.escape c ≤ N * η ∧ irreg z.T.Z c ≤ N * η := by
  obtain ⟨q, C₁, near⟩ := exists_third d (N₀ + K) one
  obtain ⟨C, e₁, e₂⟩ := exists_ge_ge C₁ ((d + 2) ^ K)
  filter_upwards [eventually_ge_atTop (q + K + 1), tendsto_natCast_atTop_atTop.eventually_ge_atTop (3 * C)] with N l₀ l₁ G B S L _ _ _ _ _ 𝒜 _ _ _ _ 𝔹 R 𝔸 _ h a b η σ F Z z w e big ray reg n m
  subst e
  have := z.s.mono
  replace reg n m := (z.s.koszulLength_span_le 𝔸 _).trans (reg n m)
  have pos := Ranks.koszulHomologyLength_nonneg₂.trans (reg 1 (mem_Icc.2 (by omega)))
  obtain ⟨a₁, a₂⟩ : irreg z.T.A (n • 𝔸.h) ≤ C₁ * η ∧ len ((coh 0 z.T.A).obj (n • 𝔸.h)) ≤ rank (z.s.φ.app (n • 𝔸.h)) + C₁ * η :=
    near ⟨R, ⟨Lᵐᵒᵖ⟩⟩ 𝔸 z.s.φ (w.grow le_self_add le_rfl) ray z.T z.spans (.id_zero _ (isZero_zero _))
      ((Stability.mass_zero _ (isZero_zero _)).trans_le (Stability.mass_nonneg ..)) pos (fun n m => reg n (Icc_subset_Icc_right (by omega) m)) n (Icc_subset_Icc_right le_add_self m)
  grw [e₁] at a₁ a₂
  have a₃ : rank (z.s.φ.app (n • 𝔸.h) ≫ (cohMap z.T.q).app _) ≤ C * η := (escape_le 𝔸 (z.s.φ ≫ cohMap z.T.q) pos (fun _ l =>
    (w.clean z.T.above.mono).zero_earlier w.ample (by have := w.order; omega) (z.s.φ ≫ cohMap z.T.q) (nef_sub w.ample.nef w.order.2.1) z.T.kill
      (nef_sub w.ample.nef (l.trans big))) (fun n m => reg n (Icc_subset_Icc_right (by omega) m)) (mem_Icc.1 m).2).trans (mul_le_mul_of_nonneg_right e₂ pos)
  specialize ray n
  generalize n • 𝔸.h = c at ray a₁ a₂ a₃ ⊢
  rw [Rough.Spanned.escape, z.s.rank, ← z.s.len, ← rank_of_mono (z.s.φ.app c)]
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [mul_le_mul_of_nonneg_right l₁ pos, a₁, a₂, a₃, len_tri z.T.tri c, Ranks.coker_le z.T.tri c, irreg_third z.T.tri ray,
    rank_le_src ((cohMap z.T.i).app c), irreg_nonneg z.T.A c, len_le_irreg (X := z.T.A) (a := c) one_ne_zero, rank_sylvester (z.s.φ.app c) ((cohMap z.T.q).app c)]

open Ranks (cohMap) in
theorem isClose_sheaf (nef : IsConvex h.1) {E : Y.Sheaf H} {Q : Y.Cx H} (q : E.cx ⟶ Q) (S : Products.GradedSubmodules E.M) (l : ∀ n ∈ Icc 1 K, letI c := n • h
    letI Z := (Products.GradedSubmodules.map (Rough.unit E) S).1 c; letI e := ex Z (((Rough.rows _ _).map q).app c).hom.ker
    len ((coh 0 E.cx).obj c) - dm Z + len ((coh 0 Q).obj c) - 2 * rank ((cohMap q).app c) + e ≤ η ∧ e ≤ η ∧ irreg Q c ≤ η) : IsClose h K η (Products.GradedSubmodules.quot S) Q := by
  refine isClose_of (Rough.unit E ≫ (Rough.rows _ _).map q) S fun n m => ?_
  obtain ⟨⟨x, y, z⟩, unit⟩ := And.intro (l n m) (Rough.lens_unit E (Rough.convex_nsmul nef n))
  generalize n • h = c at x y z unit ⊢
  let u := ((Rough.unit E).app c).hom; let v := (((Rough.rows _ _).map q).app c).hom
  have h₁ : dm ((S.1 c).map (v ∘ₗ u)) = ex ((Products.GradedSubmodules.map (Rough.unit E) S).1 c) (((Rough.rows _ _).map q).app c).hom.ker := by rw [Submodule.map_comp, dm, Rough.ex_map]; rfl
  have h₃ : rank ((cohMap q).app c) ≤ dm (v ∘ₗ u).range := by
    rw [LinearMap.range_comp, ← Rough.length_range_rowModule_map, ← Submodule.map_top]
    exact (Rough.ex_triangle _ (u.range.map v) ⊥).trans (add_le_of_nonpos_left ((Rough.ex_map_le v ..).trans_eq unit.2))
  have h₄ : len ((coh 0 E.cx).obj c) = ex ⊤ (S.1 c) + dm (S.1 c) := by
    linarith only [Rough.ex_of_le (le_top (a := S.1 c)), Rough.dim_range_eq_sub_dim_ker u, Rough.ex_of_le (le_top (a := u.range)), show dm u.ker = 0 from unit.1, show ex ⊤ u.range = 0 from unit.2,
      show dm (⊤ : Submodule Y.Cᵐᵒᵖ ((rowsOf E.cx).obj c)) = len ((coh 0 E.cx).obj c) from Rough.length_top_rowModule ..]
  change _ - 2 * dm (v ∘ₗ u).range + dm ((S.1 c).map (v ∘ₗ u)) ≤ _ ∧ dm ((S.1 c).map (v ∘ₗ u)) ≤ _ ∧ _
  exact ⟨by linarith only [x, h₁, h₃, h₄, Rough.dim_map_eq_of_kerLen_eq_zero unit.1 S], h₁.trans_le y, z⟩

open Ranks in
theorem isProbe_twist_quotient_and_gauge_le [NeZero d] {σ : Stability (Y.Cx H)} {C₀ C z a b N D} {o : ℕ} (f : IsSharp (Y.all.rich H) h C₀ z σ) (w : IsWindow (Y.all.rich H) h a b N C (σ.comap (tw _ _ (o • h))))
    (two : 2 ≤ o) {E : Y.Sheaf H} {A Q : Y.Cx H} (t : IsExt A E.cx Q) (low : (σ.comap (tw _ _ (o • h))).below (1 / 5) A) (high : (σ.comap (tw _ _ (o • h))).above (-(7 / 4)) Q)
    (thick : IsThick E.cx) (small : AreSmall Y D ((K : ℝ)⁻¹ • h)) (kills : ∀ Z ∈ D, Summit.Model.Over.Kills E.M Z) (l₂ : 2 * C ≤ K) (l₃ : (tiny d C₀)⁻¹ ≤ K) :
    (kind Y H D).Has h Q ∧ IsTestObject C₀ h σ ((tw _ _ (o • h)).obj Q) ∧ ∀ θ ∈ Set.Icc 0 1, gauge h θ Q ≤ 2 * K * gauge h θ E.cx := by
  have am := f.ample; have fine := Rough.isFine_twist_of_two_le am E kills two; have one := w.one_le; have := Real.pi_gt_three
  have cut := w.cut t (low.mono (θ := -(7 / 4) + 2)) high
  have has : (kind Y H D).Has h E.cx := ⟨(isThick_iff am).1 thick, fun y m => by
    rw [m.2]; exact (sec_twist (o • h)).1 (f.kills (small_of_le small am.nef (inv_le_of_inv_le₀ (tiny_spec f.one_le).1 l₃)) fine m.1), fun _ => False.elim⟩
  have top : (σ.comap (tw _ _ (o • h))).below (Real.pi / 6) E.cx := (f.narrow fine.1).2.mono (θ := Real.pi / 6)
  exact ⟨(w.has_of_gap (small_kind (small_of_le small am.nef (inv_anti₀ (by positivity) l₂))) t has ⟨has.thick_below am.nef cut, fun _ => False.elim, fun _ => False.elim⟩ low high).2,
    isProbe_of_isFine_of_isPart f (Rough.isFine_twist_of_two_le am E (fun _ => False.elim) two) ⟨.quot .base (t.map (tw _ _ (o • h))) (low.mono (θ := Real.pi / 6)), high.mono (θ := -(2 * Real.pi / 3)),
      t.below₃ (low.mono (θ := Real.pi / 6)) top⟩, fun θ m => Kind.gauge_below (κ := kind Y H D) m am.nef ((cut.third t).mono (by linarith only [l₂, one]))⟩

theorem exists_hilbert (d K : ℕ) [NeZero d] : ∀ᶠ N : ℕ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H h} (am : IsAmple (Y.all.rich H) h) (E : Y.Sheaf H)
    (S : Products.GradedSubmodules E.M) {D η}, IsThick E.cx → AreSmall Y D ((N : ℝ)⁻¹ • h) → (∀ Z ∈ D, Summit.Model.Over.Kills E.M Z) → (∀ n ∈ Icc 1 N, Rough.submoduleKoszulLength am.axes.cen h S (n • h) ≤ η) →
    ∃ Q : Y.Cx H, E.cx.obj.chi = (Rough.span am E S).T.A.obj.chi + Q.obj.chi ∧ (kind Y H D).Has h Q ∧ IsTestObject (constants d).C₀ h (sharp am) ((tw _ _ ((constants d).o • h)).obj Q) ∧
      (∀ θ ∈ Set.Icc 0 1, gauge h θ Q ≤ 2 * N * gauge h θ E.cx) ∧ IsClose h K (N * η) (Products.GradedSubmodules.quot S) Q := by
  have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  filter_upwards [exists_spanned d (constants d).N K (constants d).one.2, large (2 * (constants d).C), large (tiny d (constants d).C₀)⁻¹]
    with N near l₂ l₃ P _ X Y H h am E S D η thick small kills reg
  generalize Rough.span am E S = z
  have w := (constants d).window (isSharp_sharp am)
  obtain ⟨has, probe, below⟩ := isProbe_twist_quotient_and_gauge_le (isSharp_sharp am) w (constants d).two z.T.tri.isExt z.T.below z.T.above thick small kills l₂ l₃
  exact ⟨z.T.Z, funext fun _ => chi_additive _ _ _ z.T.tri.isExt, has, probe, below, isClose_sheaf am.nef z.T.q S <|
    near am.axes z w rfl (Rough.exists_near d (d + 2)).choose_spec.1 (fun n => Rough.irregularity_sheafComplex_eq_zero E (Rough.convex_nsmul am.nef n)) fun n m =>
      (Rough.koszulDefect_map_le_of_kerLen_eq_zero am.axes (fun k => (Rough.lens_unit (a := n • h + k • h) E (Divisors.add_mem (Rough.convex_nsmul am.nef n) (Rough.convex_nsmul am.nef k))).1) S).trans (reg n m)⟩

theorem gauge_iso {A B : Y.Cx H} {θ} (e : A ≅ B) : gauge h θ A = gauge h θ B := by
  unfold Transport.gauge thinAt; rw [(isSize_size h).iso e, (isSize_thin _ _ _).iso e]

theorem kills_twist {M : Y.Mod H} {Z} (k : Summit.Model.Over.Kills M Z) (g) : Summit.Model.Over.Kills (M.twist g) Z := fun a b l =>
  (congrArg (fun v => M.act (a + g) (b + g) (Y.all.of v 1)) (add_sub_add_right_eq_sub b a g).symm).trans (k (a + g) (b + g) ((add_right_comm ..).trans_le (add_le_add_left l g.1)))

theorem chi_hilbert [NeZero d] (am : IsAmple (Y.all.rich H) h) {E : Y.Sheaf H} (s : Rough.IsSheaf E.M) {S : Products.GradedSubmodules E.M} {Q : Y.Cx H} {g c v : Deg H} {p : IsConvex g.1} (e : c - h = g)
    (eq : (E.twist g p).cx.obj.chi = (Rough.span am (E.twist g p) (Rough.twist S g)).T.A.obj.chi + Q.obj.chi) (sum : v + g = -c) :
    ((tw _ _ v).obj Q).obj.chi = Rough.shift (-c) (Rough.hilbert h c (⊤ : Products.GradedSubmodules E.M) - Rough.hilbert h c S) := funext fun a => by
  subst e
  have k := (chi_additive _ _ (a + v)).iso (Rough.complexTwistIso E p)
  rw [(Rough.hilbert_ends am E p).2, Rough.hilbert_eq am s p]
  simp only [chi_shift, Rough.shift_apply, Pi.sub_apply, eq, add_assoc, sum] at k ⊢
  rw [k, show -c + (h - c) = v by rw [← sum]; abel]; exact (add_sub_cancel_left ..).symm

end

set_option maxHeartbeats 800000 in
theorem final_hilbert (d n : ℕ) [NeZero d] : ∀ᶠ N : ℕ in atTop, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex}
    {𝕋 : ι → Summit.Near.EvenSiteBaseChange Y} [∀ i, Fact (X.IsBig (H i))] (μ : ModuleRankFunction 𝒰 (fun i => (𝕋 i).base.flat) H) {D : ι → Set (P → ℝ)} {t η m} {E : ∀ i, (𝕋 i).base.flat.Sheaf (H i)}
    {S : ∀ i, Products.GradedSubmodules (E i).M} {M : Ground H 𝕋}, μ.N = n → (∀ i, μ.κ i = kind _ (H i) (D i)) → μ.Reads (constants d).C₀ (constants d).o (sharp <| μ.am ·) t → 0 < η →
    Hodge.HasDeepSizeBound (Y := fun i => (𝕋 i).base.flat) 𝒰 μ.h (E · |>.cx) →
    (∀ᶠ i in 𝒰, Rough.IsSheaf (E i).M ∧ IsThick (E i).cx ∧ AreSmall (𝕋 i).base.flat (D i) ((N : ℝ)⁻¹ • μ.h i) ∧ (∀ Z ∈ D i, Summit.Model.Over.Kills (E i).M Z) ∧
      (∀ j ∈ Icc 1 N, Rough.submoduleKoszulLength (μ.am i).axes.cen (μ.h i) (S i) (j • μ.h i) ≤ η) ∧
      Linked (μ.h i) (last d n) η ((((rowModuleFunctor _ _).obj (M i)).twist ((d + 1) • μ.h i)).twist (1 • μ.h i)) (S i) ∧ ∀ j ≤ last d n, len ((M i).obj (j • μ.h i + 1 • μ.h i + (d + 1) • μ.h i)) ≤ m) →
    ∀ᶠ i in 𝒰, letI c := (d + 2) • μ.h i
      |μ.final M - t i (Rough.shift (-c) (Rough.hilbert (μ.h i) c (⊤ : Products.GradedSubmodules (E i).M) - Rough.hilbert (μ.h i) c (S i)))| ≤ N * η := by
  obtain ⟨k, round, k0⟩ := ((exists_hilbert d n).and (eventually_gt_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (k + (d + 1)), tendsto_natCast_atTop_atTop.eventually_ge_atTop (10 * n ^ 2 + 2 * reward d n + 2 * n ^ 2 * k + n * k + 1 : ℝ)]
    with N l₀ l₁ P ι _ X Y 𝒰 H 𝕋 _ μ D t η m E S M eq same rows pos deep all
  subst eq
  obtain ⟨U, good : ∀ᶠ i in 𝒰, i ∈ U, each⟩ := all.exists_mem
  choose sheaf thick small kills reg link bdd using each
  have cv i := Rough.convex_nsmul (μ.am i).nef (d + 1)
  have wide i {θ} (p : 0 ≤ θ) : gauge (μ.h i) θ ((E i).twist _ (cv i)).cx ≤ cost d (d + 1 : ℕ) * gauge (μ.h i) θ (E i).cx :=
    (gauge_iso (Rough.complexTwistIso (E i) (cv i))).ge.trans (gauge_tw (μ.am i).nef (dom_nsmul (μ.am i).nef _).1 p _)
  choose! Q chi has probe below close using fun i u => round (μ.am i) ((E i).twist _ (cv i)) (Rough.twist (S i) _) (η := η) (((thick i u).twist _).iso (Rough.complexTwistIso (E i) (cv i)))
    (small_of_le (small i u) (μ.am i).nef (inv_anti₀ (Nat.cast_pos.2 k0) (Nat.cast_le.2 (le_self_add.trans l₀)))) (fun Z m => kills_twist (kills i u Z m) _)
    fun j m => Rough.submoduleKoszulLength_twist.trans_le (add_smul j (d + 1) (μ.h i) ▸ reg i u _ (by rw [mem_Icc] at m ⊢; omega))
  have : Ranks.IsDeep 𝒰 (L := fun i => own (μ.am i) (μ.κ i)) Q := fun ε p => by
    obtain ⟨δ, z, lt⟩ := exists_pos_mul_lt p (2 * k * cost d (d + 1 : ℕ))
    filter_upwards [deep δ z, Icc_mem_nhdsGT one_pos] with θ l m
    filter_upwards [l, good] with i (l : gauge (μ.h i) θ (E i).cx ≤ δ) u
    rw [same]
    have := cost_twist_constant_pos d (d + 1 : ℕ)
    exact ⟨has i u, (below i u θ m).trans (by grw [wide i m.1, l, ← mul_assoc, lt])⟩
  filter_upwards [μ.final_near rows (S := S) (M := M) this pos (good.mono fun i u => ⟨link i u, close i u, probe i u, bdd i u⟩), good] with i l u
  rw [← chi_hilbert (v := -((2 * d + 3) • μ.h i)) (μ.am i) (sheaf i u) (by module) (chi i u) (by module)]
  exact l.trans (by grw [← l₁]; linarith only)

end FormsAsCovers.Summit.Robustness.Values
