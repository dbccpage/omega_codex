import Gln.GaussianModel.FormsAsCovers.NearClass.Thick.InfiniteDepth
import Gln.GaussianModel.FormsAsCovers.NearClass.Archimedean.Defs

noncomputable section

namespace FormsAsCovers.Near

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Tests Mods Cox Real Finset Filter Topology
open Infinity.Thickness (Thick isTriClass_thick ext_of cos_maximalWidth mass_res_le subtheory)
open scoped ZeroObject

variable {P : Type} {T : Sheaves P} {E E' : P → ℝ} {a b c L L' : ℝ}

theorem Shallow.mono (h : Shallow T E L) (e : E' ≤ E) (l : L ≤ L') : Shallow T E' L' := fun A M t c a n n' on test p near => by
  have := T.mass_nonneg M
  grw [← l]
  exact h n n' on test p fun l => let ⟨ι, _, D, d, s, rest, le⟩ := near l; ⟨ι, _, D, d, s, rest.trans e, le⟩

theorem Rules.shallow {C K} (r : Rules T C K) (pL : 0 ≤ L)
    (layers : ∀ {A M}, -A ∈ T.Nef → -A ⊔ 0 ∈ T.Nef → T.LiesOn A M → T.Built (fun N => T.Kills A N ∧ Inherits T M N) (T.cost 1 * T.mass M) M)
    (deep : ∀ {Z M t c a}, 0 ≤ Z → T.Dom 4⁻¹ Z → T.Kills Z M → T.IsTest (fun _ => True) c t → 0 ≤ a → (∀ l : ℕ, ∃ D, T.Eff D ∧ D ≤ Z ∧ (l : ℝ) • (Z - D) ≤ E ∧
      ∀ᶠ k : ℕ in atTop, ∀ N, Inherits T M N → T.Kills ((k : ℝ)⁻¹ • D) N → |t N| ≤ a * T.mass N) → |t M| ≤ L * a * T.mass M) :
    Shallow T E (L * K * T.cost 1) := fun A M t c a nef nef' on test pa near => by
  have := r.one_le
  obtain ⟨n, pn, dom⟩ := (eventually_dom_inv (T := T) (a := 4⁻¹) (u := A ⊔ 0) (by simp)
    (by convert sub_mem (Sheaves.mem_div nef') (Sheaves.mem_div nef) using 1; ext; dsimp; grind)).exists
  have ps : 0 < (n : ℝ)⁻¹ := by positivity
  refine ((layers (A := (n : ℝ)⁻¹ • A) (by simpa using T.Nef.smul_mem ps.le nef)
    (by convert T.Nef.smul_mem ps.le nef' using 1; ext; simp [mul_max_of_nonneg]) (on.of_le n (by simp [pn.ne']))).abs_le (a := L * (a * K))
      Sheaves.thick_top (by simp) test.additive (by positivity) fun N ⟨k, i⟩ => ?_).trans_eq (by ring)
  refine deep (smul_nonneg ps.le le_sup_right) dom (T.kills_mono k fun p _ => mul_le_mul_of_nonneg_left (le_max_left ..) ps.le) test (by positivity) fun l => ?_
  obtain ⟨ι, _, D, e, sum, rest, le⟩ := near l
  have div (s : Finset ι) := T.Div.smul_mem (n : ℝ)⁻¹ (sum_mem fun i (_ : i ∈ s) => (e i).1)
  refine ⟨_, ⟨div univ, smul_nonneg ps.le (sum_nonneg fun i _ => (e i).2)⟩, by gcongr, le_trans ?_ rest, ?_⟩
  · rw [← smul_sub]; gcongr; exact smul_le_of_le_one_left (sub_nonneg.2 sum) (Nat.cast_inv_le_one n)
  filter_upwards [eventually_all.2 fun s => eventually_dom_inv (a := 2⁻¹) (by simp) (div s)] with k d X j kill
  simp only [smul_sum] at d kill
  exact ((r.cut (fun i => smul_nonneg (by positivity) (smul_nonneg ps.le (e i).2)) (d · |>.2) kill).abs_le Sheaves.thick_top (by simp) test.additive pa
    fun Y ⟨y, x, k⟩ => le x Y k.liesOn.of_smul.of_smul fun _ p d k => y p d (j p d (i p d k))).trans_eq (by ring)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {M N : 𝔸.Mod R} {σ : Stability (𝔸.Mod R)} [NeZero r] [Module ℝ G] [Algebra ℚ R] (K : Cox 𝔸 P) {n₀ : ℕ}
  (reg : RegularFrom 𝔸 n₀) (γ : G)

abbrev ThickOn (M : 𝔸.Mod R) : Prop := Thick (fun δ => K.form (δ • γ)) M

variable (R) in
abbrev thickSheaves : Sheaves P := (subtheory R K reg γ).sheaves

variable {K γ}

abbrev thickObject (h : ThickOn K γ M) : (thickSheaves R K reg γ).Ob := ⟨ob M, isTriClass_thick.iso (outIso M).symm h⟩

variable {reg}

theorem exists_thickObject (X : (thickSheaves R K reg γ).Ob) : ∃ (M : 𝔸.Mod R) (h : ThickOn K γ M), thickObject reg h = X := ⟨_, X.2, Subtype.ext (isoClass_out _)⟩

theorem mass_thickObject (h : ThickOn K γ M) : (thickSheaves R K reg γ).mass (thickObject reg h) = ‖M‖ := mass_isoClass

theorem thickAlong (p : 0 ≤ K.ord γ) (l : E ≤ K.ord γ) : Infinity.Norm.ThickAlong E (thickSheaves R K reg γ) := fun M on x ε e =>
  (Infinity.Thickness.thickAlong K reg γ p M (on.mono fun _ _ => l _) x ε e).imp fun _ ⟨d, h⟩ =>
    ⟨d, fun D dom p le => h D dom p (le.trans (smul_le_smul_of_nonneg_left l d.le))⟩

theorem exists_addsOn (m : IsMild σ) (pc : 0 ≤ c) (comp : ∀ M, σ.mass M ≤ c * ‖M‖ ∧ ‖M‖ ≤ c * σ.mass M) {t}
    (add : (thickSheaves R K reg γ).Additive (fun _ => True) t) : ∃ s, AddsOn σ (ThickOn K γ) s ∧ ∀ {M} (h : ThickOn K γ M), t (thickObject reg h) = s M := by
  classical
  exact ⟨fun M => if h : ThickOn K γ M then t (thickObject reg h) else 0, ⟨isTriClass_thick, Thick.sub K.toAmple (fun _ => rfl) m pc comp, fun e x y w => by
    simpa only [x, y, w, ↓reduceDIte] using @add (thickObject reg x) (thickObject reg y) (thickObject reg w) (ext_ob_iff_isExt.2 e) trivial trivial trivial⟩, fun h => by simp [h]⟩

theorem thick_built {ι : Type} [Fintype ι] {D : ι → P → ℝ} (h : ThickOn K γ M) (p : ∀ i, 0 ≤ D i) (d : ∀ s : Finset ι, (K.sheaves reg R).Dom 2⁻¹ (∑ i ∈ s, D i))
    (k : K.Killed (∑ i, D i) (ob M)) : (K.sheaves reg R).Built (fun N => ThickOn K γ (IsomorphismClass.out N) ∧ Inherits (K.sheaves reg R) (ob M) N ∧ ∃ i, K.Killed (D i) N)
      (2 * cutGrowthConstantCost r n₀ ^ 2 * ‖M‖) (ob M) := by
  classical
  choose g pos e using fun i => K.of_eff (D := D i) ⟨sum_singleton D i ▸ (d {i}).div, p i⟩
  let f := Fintype.equivFin ι
  let s (n : ℕ) := ∑ i with f i < n, g i
  have ps (t : Finset ι) : 0 ≤ K.ord (∑ i ∈ t, g i) := by rw [map_sum]; exact sum_nonneg fun i _ => pos i
  have succ n (l : n < Fintype.card ι) : s (n + 1) = s n + g (f.symm ⟨n, l⟩) := by
    rw [add_comm (s n), ← sum_insert (by simp)]
    exact sum_congr (by ext i; simp [f.eq_symm_apply, Fin.ext_iff]; omega) fun _ _ => rfl
  have prod n (l : n ≤ Fintype.card ι) : ∏ j ∈ range n, K.form (s (j + 1) - s j) = K.form (s n) := by
    induction n with
    | zero => simp [s, form_zero]
    | succ n i => rw [prod_range_succ, i (by omega), succ n l, add_sub_cancel_left, K.form_add (ps _) (pos _)]
  simp only [← e, ← map_sum, K.killed_ord (ps _)] at k d
  refine K.built (Infinity.Thickness.of_mild (ξ := fun δ => K.form (δ • γ)) reg (fun _ => rfl) K.toAmple zero_le_two fun σ m kept =>
    Infinity.Thickness.cut (respects K m M) kept (y := fun j => K.form (s (j + 1) - s j)) (d := s) (k := Fintype.card ι) (fun _ => rfl)
      (fun i j _ _ => sub_eq_add_neg (s j) _ ▸ (Dominated.add (d _) (Dominated.neg (d _))).slight m) M h ⟨avoids_one _, fun _ => And.right⟩
      (by rw [prod _ le_rfl]; simpa [s] using k)) fun N ⟨q, n, l, k⟩ => ⟨isTriClass_thick.iso (outIso N).symm q.1, inherits K reg q.2, f.symm ⟨n, l⟩, ?_⟩
  rwa [succ n l, add_sub_cancel_left, ← K.killed_ord (pos _), e] at k

theorem eventually_rules (r n₀ : ℕ) [NeZero r] : ∀ᶠ L in atTop, ∀ {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B]
    {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r} [Module ℝ G] {P : Type} (K : Cox 𝔸 P) (reg : RegularFrom 𝔸 n₀) (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (γ : G),
    Rules (thickSheaves R K reg γ) (const r n₀) L := by
  obtain ⟨c, pc, mild⟩ := exists_mild r n₀
  obtain ⟨A, pA, lip⟩ := exists_proj_res_le r n₀ pc
  obtain ⟨L₀, all⟩ := exists_rules r n₀
  filter_upwards [eventually_ge_atTop L₀, eventually_ge_atTop (2 * cutGrowthConstantCost r n₀ ^ 2),
    eventually_ge_atTop ((5 + (2 * A + 3) / cos (7 * π / 16)) * 2 ^ const r n₀ * c * c)] with L l₁ l₂ l₃ G B S _ _ _ _ _ 𝒜 _ 𝔸 _ P K reg R _ _ _ γ
  refine ⟨rfl, (all K reg R).one_le.trans l₁, fun {u v M x} hu hv le => ?_, fun e k => (all K reg R).summand e k, fun {ι _ D M} p d k => ?_,
    fun {Z t M a n} p d pn pa add near off => ?_⟩
  · exact ((all K reg R).segre hu hv fun n l => le n (l.trans l₁)).trans (mul_le_mul_of_nonneg_right l₁
      ((Sheaves.mass_nonneg ..).trans (le 0 (by push_cast; linarith [(all K reg R).one_le]))))
  all_goals obtain ⟨M, h, rfl⟩ := exists_thickObject M
  · have z := (mass_thickObject (K := K) (γ := γ) (reg := reg) (isTriClass_thick.zero (isZero_zero (𝔸.Mod R)))).trans (FinPart.isNorm.zero (isZero_zero _))
    exact .ext ((Sheaves.ext_zero _ z).2 rfl) ((subtheory R K reg γ).built (thick_built h p d k)).2 (.zero z le_rfl)
      (by rw [mass_thickObject, add_zero]; exact mul_le_mul_of_nonneg_right l₂ (by simp))
  obtain ⟨σ, m, comp⟩ := mild reg R
  obtain ⟨s, on, e⟩ := exists_addsOn m pc comp add
  obtain ⟨g, p, rfl⟩ := K.of_eff (R := R) (C := const r n₀) ⟨d.div, p⟩
  replace d : Dominated R K reg 1 g := d
  have two : (1 : ℝ) ≤ 2 ^ const r n₀ := one_le_pow₀ one_le_two
  have mass N := (mul_le_mul_of_nonneg_left (comp N).2 pa).trans (le_mul_of_one_le_right (mul_nonneg pa (mul_nonneg pc (σ.mass_nonneg N))) two)
  have := on.even (y := K.form ((n : ℝ)⁻¹ • g)) (respects K m M) (a := a * 2 ^ const r n₀ * c) (by positivity) pA pn ((d.inv pn).raises m) (lip comp d pn)
    (fun N x q k => ?_) (fun N x q => ?_) (fun j l => (d.part l).slight m) M h ⟨avoids_one _, fun _ => And.right⟩
  · have := cos_wide; have := FinPart.norm_nonneg M
    grw [e, ‹|s M| ≤ _›, (comp M).1, mass_thickObject, ← l₃]; apply le_of_eq; ring
  · rw [← K.form_smul (by rw [map_smul]; exact smul_nonneg (by positivity) p), smul_inv_smul₀ (by positivity)] at k
    have := near (thickObject reg x) (inherits K reg q) (Objects.Kills.liesOn (T := K.sheaves reg R) ((K.killed_ord p).2 k))
    rw [e, mass_thickObject] at this; linarith [mass N]
  · have cone : (thickSheaves R K reg γ).mass ((thickSheaves R K reg γ).cone ((n : ℝ)⁻¹ • K.ord g) (thickObject reg x)) ≤
        2 ^ const r n₀ * ‖res (K.form ((n : ℝ)⁻¹ • g)) N‖ := by
      have : ((ob _).twist (K.deg _)).mass ≤ (2 * 1) ^ const r n₀ * (ob _).mass := Objects.Dom.mass_le (d.inv pn).neg le_rfl (ob (res (K.form ((n : ℝ)⁻¹ • g)) N))
      change ((ob N).cone (K.form (K.deg _))).mass ≤ _
      rw [map_smul, deg_ord, cone_isoClass]; rwa [deg_ord, mass_isoClass, mul_one] at this
    grw [← e x, off (thickObject reg x) (inherits K reg q), cone, mass_thickObject, (comp (res _ N)).2]; linarith [mass N]

theorem exists_thick (r n₀ : ℕ) [NeZero r] : ∃ L, ∀ {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B]
    {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r} [Module ℝ G] {P : Type} (K : Cox 𝔸 P) (reg : RegularFrom 𝔸 n₀) (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (γ : G),
    0 ≤ K.ord γ → Rules (thickSheaves R K reg γ) (const r n₀) L ∧
      ∀ E ≤ K.ord γ, Infinity.Norm.ThickAlong E (thickSheaves R K reg γ) ∧ Shallow (thickSheaves R K reg γ) E L := by
  obtain ⟨c, pc, mild⟩ := exists_mild r n₀
  obtain ⟨L₀, first⟩ := (eventually_rules r n₀).exists
  obtain ⟨L, rules, big⟩ := ((eventually_rules r n₀).and (eventually_ge_atTop (4 * c * c * L₀ * (2 * 1) ^ const r n₀))).exists
  refine ⟨L, fun {G B S _ _ _ _ _ 𝒜 _ 𝔸 _ P} K reg R _ _ _ γ pγ => ⟨rules K reg R γ, fun E l => ⟨thickAlong pγ l,
    ((first K reg R γ).shallow (L := 4 * c * c) (by positivity) (fun {A M} n n' on => ?_) fun {Z M t b a} p d k test pa near => ?_).mono l big⟩⟩⟩
  all_goals obtain ⟨M, h, rfl⟩ := exists_thickObject M
  · rw [mass_thickObject]
    exact ((subtheory R K reg γ).built (Q' := fun N => K.Killed A N ∧ Inherits (K.sheaves reg R) (ob M) N)
      (Objects.Built.mono (T := K.sheaves reg R) (Infinity.Thickness.thick_layers reg (fun _ => rfl) h K n n' on)
        fun N q => ⟨q.1, q.2.1, isoClass_out N ▸ inherits K reg ⟨avoids_one _, q.2.2⟩⟩)).2
  obtain ⟨σ, m, comp⟩ := mild reg R
  obtain ⟨s, on, e⟩ := exists_addsOn m pc comp test.additive
  obtain ⟨z, p, rfl⟩ := K.of_eff (R := R) (C := const r n₀) ⟨d.div, p⟩
  have pb := test.nonneg
  have := on.deep (reg := reg) (z := z) m (respects K m M) (mul_nonneg pa pc) (mul_nonneg pb pc) pc comp pγ d
    ⟨Dominated.nef (R := R) (reg := reg) (d.mono (by norm_num)), (K.killed_ord p).1 k⟩
    (fun N x => by grw [← e x, test.le trivial, mass_thickObject, (comp N).2, mul_assoc]) (fun l => ?_) M h ⟨avoids_one _, fun _ => And.right⟩
  · grw [e, this, (comp M).1, mass_thickObject]; apply le_of_eq; ring
  obtain ⟨D, eff, le, rest, near⟩ := near l
  obtain ⟨g, p, rfl⟩ := K.of_eff (R := R) (C := const r n₀) eff
  refine ⟨z - g, by simpa, by simpa, by simpa, near.mono fun k near N x q kill => ?_⟩
  rw [sub_sub_cancel, ← K.killed_ord (by rw [map_smul]; exact smul_nonneg (by positivity) p), map_smul] at kill
  grw [← e x, near (thickObject reg x) (inherits K reg q) kill, mass_thickObject, (comp N).2, mul_assoc]

end FormsAsCovers.Near
