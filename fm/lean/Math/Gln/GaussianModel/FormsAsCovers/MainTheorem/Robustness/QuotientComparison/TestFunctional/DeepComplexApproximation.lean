import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.Bertini

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Generic
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks
open Language.Thick (coh len_coh)
open Transport.Frame (rowModuleFunctor irreg)
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)
open scoped ENNReal
local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

set_option maxHeartbeats 600000 in
theorem exists_spanned_clean (r K : ℕ) [NeZero r] : ∀ᶠ a : ℕ in atTop, ∀ (N : ℕ) (C : ℝ), 1 ≤ C → ∃ q, ∃ D ≥ 0, ∀ (i : Frame.Case r) (𝔸) [Same i.𝔸 𝔸] {b} {σ : Stability (i.𝔸.Mod i.c.R)},
    IsWindow i.A 𝔸.h a b N C σ → ∀ {F : i.𝔸.Mod i.c.R} {M} (φ : M ⟶ coh 0 F) [Mono φ], (∀ n ∈ Icc 1 q, ∀ j < 0, F.obj.hl (n • 𝔸.h) j = 0) →
    ∀ T : Sub σ (At _ _ (a • 𝔸.h)) (Q := F) (φ.app (a • 𝔸.h)), Spans σ (At _ _ (a • 𝔸.h)) T.w → ∀ η, (∀ n ∈ Icc 1 q, koszulHomologyLength₃ 𝔸 M (n • 𝔸.h) ≤ η) →
      σ.mass (σ.lo (-(1 / 2)) T.Z) ≤ D * η ∧ ∀ c ∈ i.A.nef, K • 𝔸.h - c ∈ i.A.nef → (∀ n ≤ q, koszulHomologyLength₃ 𝔸 M (c + n • 𝔸.h) ≤ η) →
        irreg T.A c ≤ D * η ∧ len ((coh 0 T.A).obj c) ≤ len (M.obj c) + D * η := by
  obtain ⟨p, C₂, one₂, convex⟩ := exists_convex r K
  filter_upwards [eventually_ge_atTop (K + p + r + 2)] with a big N C one
  obtain ⟨_, -, q₁, C₁, one₁, near⟩ := exists_near r N.succ_pos
  obtain ⟨q₂, clean⟩ := exists_clean r q₁
  have := cost_twist_constant_pos r N
  obtain ⟨E, hE⟩ : ∃ E, E = 8002 * (cost r N * C * (C * C₁)) + C₁ := ⟨_, rfl⟩
  have E1 : 1 ≤ E := hE ▸ le_add_of_nonneg_of_le (by positivity) one₁
  refine ⟨q₁ + q₂ + p + 1, max (4000 * (C * C₁)) (C₂ * E), by positivity, fun i 𝔸 _ b σ w F M φ _ f T s η reg => ?_⟩
  have nef := w.ample.nef; have := w.order; have pos := koszulHomologyLength_nonneg₂.trans (reg 1 (by simp))
  obtain ⟨O, j, o, q, inside, -, near⟩ := near i 𝔸 w.ample φ (clean i w.ample fun n m => f n (Icc_subset_Icc_right (by omega) m))
  replace near n (m : n ∈ Icc 1 N) := near η (fun n m => ⟨reg n (Icc_subset_Icc_right (by omega) m), by simpa [rank_of_mono]⟩) n (Icc_subset_Icc_right N.le_succ m)
  have above {X : i.𝔸.Mod i.c.R} (x : Clean i.A (N.succ • 𝔸.h) 0 X.obj) := w.above_of fun n m => x (nef_sub nef ((mem_Icc.1 m).2.trans N.le_succ))
  obtain ⟨P, x, y, first, second⟩ := w.span_near T s j (inside _ (nef_sub nef)) (above o).mono (above q) (fun n m => (near n m).1) (near a (mem_Icc.2 (by omega))).2
  refine ⟨by grw [← le_max_left]; linarith only [second, σ.mass_nonneg (cone y)], fun c u v ray => ?_⟩
  obtain ⟨M', ι, ψ, -, part⟩ := exists_part T.tri φ
  replace part {c} (m : a • 𝔸.h - c ∈ i.A.nef) := part c (w.clean T.above.mono (nef_trans (by
    rw [smul_smul]; exact nef_sub nef (this.2.1.trans (Nat.le_mul_of_pos_left _ (by omega)))) m) _ (by simp))
    ((w.clean T.above.mono).zero_earlier w.ample (by omega) (φ ≫ cohMap T.q) (nef_sub nef this.2.1) T.kill m)
  have le {k} (l : K + k ≤ a) : a • 𝔸.h - (c + k • 𝔸.h) ∈ i.A.nef := by convert add_mem v (nef_sub nef l) using 1; module
  have k := convex i 𝔸 w.ample (η := E * η) ψ ((w.clean (T.tri.isExt.above₁ ((ext_cone j).above₂ (above o) (above q)).mono T.above)).mono (by
    rw [smul_smul]; exact nef_sub nef (le_trans (by omega) (Nat.le_mul_of_pos_left b (by omega))))) u v (fun n m => ?_) fun n l => ⟨?_, ?_⟩
  · rw [(part (nef_trans (nef_sub nef) v)).2, rank_of_mono] at k
    exact ⟨by grw [← le_max_right, k.1, mul_assoc], by grw [← le_max_right, k.2, mul_assoc]⟩
  · rw [mem_Icc] at m
    have h₁ := w.row_le (n := n) (by omega) (cone x); have h₂ := w.row_le (n := n) (by omega) (cone y)
    grw [first] at h₁; grw [(le_add_of_nonneg_right (σ.mass_nonneg _)).trans second] at h₂
    obtain ⟨k₁, k₂⟩ := near n (mem_Icc.2 (by omega))
    rw [(part (nef_sub nef)).2, hE]
    exact ⟨by linarith only [h₁, h₂, k₁, (irreg_near (ext_cone x) (n • 𝔸.h)).2, (irreg_near (ext_cone y) (n • 𝔸.h)).1, show 0 ≤ cost r N * C * (C * (C₁ * η)) by positivity],
      by linarith only [h₁, h₂, k₂, (abs_le.1 (len_near (ext_cone x) (n • 𝔸.h))).2, (abs_le.1 (len_near (ext_cone y) (n • 𝔸.h))).1]⟩
  · grw [(defect_le_add_of_isoError_le (η := 0) ι fun k _ => by rw [add_assoc, ← add_smul]; have := (part (le (k := n + k) (by omega))).1; exact (isoError_of_isIso _).le).1, 
      ray n (by omega), ← E1]; simp
  · obtain ⟨_, e⟩ := part (le (k := n) (by omega))
    rw [e, rank_of_mono, len_congr (asIso (ι.app (c + n • 𝔸.h)))]; exact le_add_of_nonneg_right (by positivity)

theorem error_comp {R : Type} [Ring R] [BigLength R] {A B C : ModuleCat.{0} R} {e : A ⟶ B} {g : B ⟶ C} {δ ε : ℝ} (onto : Function.Surjective e.hom) (null : 𝔤 g.hom.ker ⊥ = 0) (pos : 0 ≤ δ)
    (ker : 𝔤 e.hom.ker ⊥ ≤ .ofReal δ) (le : (elen C).toReal ≤ (elen B).toReal + ε) : error (e ≫ g) ≤ δ + ε := by
  have top := LinearMap.range_eq_top.2 onto
  have eq : erank (e ≫ g) = elen B := by
    rw [erank_gauge, ModuleCat.hom_comp, LinearMap.range_comp_of_range_eq_top _ top, elen_eq_top_bot, ← QuaternionForms.Gauge.range_add_ker _ g.hom, null, add_zero]
  have : (elen A).toReal ≤ (elen B).toReal + δ := by
    rw [elen_eq_top_bot, elen_eq_top_bot, ← QuaternionForms.Gauge.range_add_ker _ e.hom, top]
    exact ENNReal.toReal_add_le.trans (add_le_add le_rfl (ENNReal.toReal_le_of_le_ofReal pos ker))
  rw [error, eq]; linarith

variable {r : ℕ}

theorem Shadow.irregularity_le_of_nearIso {l : Stage r} {V W} {M : l.Mod} (f : Shadow V ((rowModuleFunctor _ _).obj M) W) {𝔸 : Axes l.𝒜 r} {c} {η : ℝ} (pos : 0 ≤ η) (reg : koszul 𝔸 V c ≤ .ofReal η)
    (k : ∀ j ≤ r + 2, ∀ a, c + j • 𝔸.h = a → a - 𝔸.h ∈ W ∧ elen (V.obj a) ≠ ∞ ∧ ∃ m, error (f.app ⟨a, m⟩) ≤ η) : koszulHomologyLength₃ 𝔸 M c ≤ ((r + 2) * (2 * 2 ^ (r + 1)) + 1 : ℕ) * η := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), Robustness.Hodge.koszulHomologyLength_eq_sum_homology]
  choose low fin mem err using k
  have row j l a e := (le_error (f.app ⟨a, mem j l a e⟩) (fin j l a e) (hasRows_rowModule _ _)).imp (·.trans (ENNReal.ofReal_le_ofReal (err j l a e))) (·.trans (ENNReal.ofReal_le_ofReal (err j l a e)))
  refine (sum_le_sum fun (p : ℕ) i => have := mem_range.1 i; f.homol_le (𝔸 := 𝔸) (b := c + p • 𝔸.h) p (low p (by omega) _ rfl) _ _ (row (p + 1) (by omega) _ (by module)).1
    (row p (by omega) _ rfl).2).trans ?_
  simp only [sum_add_distrib]
  grw [← koszul, reg, ENNReal.ofReal_mul' pos, ENNReal.ofReal_natCast]
  apply le_of_eq; simp; ring

theorem Shadow.exists_image {l : Stage r} {V W} {M : l.Mod} (f : Shadow V ((rowModuleFunctor _ _).obj M) W) : ∃ (U : _) (p : Rate.Fast.HasRows U) (e : Shadow V U W) (φ : spaces p ⟶ M), Mono φ ∧
    (∀ a, Function.Surjective (e.app a).hom) ∧ ∀ a, 𝔤 (e.app a).hom.ker ⊥ ≤ 𝔤 (f.app a).hom.ker ⊥ := by
  have fin := hasRows_rowModule M
  have sub := (f.gen ⊤).finite_sub fin
  obtain ⟨e, epi, val⟩ := f.exists_onto
  have : Mono (spacesMap sub fin (Part.ι _)) := Part.mono_ι ..
  exact ⟨_, sub, e, spacesMap sub fin (Part.ι _) ≫ (pointRowsModuleIso M).inv, mono_comp .., epi, fun a => QuaternionForms.Gauge.mono_left _ fun v z => (val a v).symm.trans (congrArg Subtype.val z)⟩

theorem Shadow.error_le {l : Stage r} {V U W} {M : l.Mod} (p : Rate.Fast.HasRows U) (e : Shadow V U W) (g : Shadow U ((rowModuleFunctor _ _).obj M) W) (a : W) {δ ε : ℝ}
    (onto : Function.Surjective (e.app a).hom) (null : 𝔤 (g.app a).hom.ker ⊥ = 0) (pos : 0 ≤ δ) (ker : 𝔤 (e.app a).hom.ker ⊥ ≤ .ofReal δ)
    (le : len (M.obj a) ≤ len ((spaces p).obj a) + ε) : error ((e.comp g).app a) ≤ δ + ε :=
  error_comp (e := e.app a) (g := g.app a) onto null pos ker (by
    rw [Frame.length_gradedPoints_obj, ENNReal.toReal_ofReal (len_nonneg _)]; exact le.trans (add_le_add (Rate.Fast.len_toSpaces ..).le le_rfl))

variable (r) [NeZero r] (K : ℕ)

set_option maxHeartbeats 500000 in
theorem exists_rows : ∃ T ≥ K, ∃ C ≥ (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ (l : Stage r) (𝔸) [Same l.𝔸 𝔸], 𝔸.h = l.h → l.κ.Small l.A ((N : ℝ)⁻¹ • l.h) → (∀ y ∈ l.κ.unit, l.h - y.g ∈ l.A.nef) →
    ∀ {V} {F : l.Cx} (f : Shadow V ((rowModuleFunctor _ _).obj (coh 0 F)) {c | T • l.h - c ∈ l.A.nef}), IsWeak l.A l.κ l.h V → l.κ.Has l.h F → Clean l.A (T • l.h) 0 F.obj →
    ∃ (Q : l.Cx) (g : Shadow V ((rowModuleFunctor _ _).obj (coh 0 Q)) {c | K • l.h - c ∈ l.A.nef}), l.κ.Has l.h Q ∧ (∀ θ ∈ Set.Icc 0 1, l.κ.gauge l.h θ Q ≤ C * l.κ.gauge l.h θ F) ∧
      ∀ (c : {c | K • l.h - c ∈ l.A.nef}) (η : ℝ), c.1 ∈ l.A.nef → 0 ≤ η → (∀ b ∈ [l.h, c.1], ∀ n ≤ T, ∀ a : {c | T • l.h - c ∈ l.A.nef}, b + n • l.h = a →
        koszul 𝔸 V a ≤ .ofReal η ∧ 𝔤 (f.app a).hom.ker ⊥ ≤ .ofReal η) → error (g.app c) ≤ C * η ∧ irreg Q c ≤ C * η := by
  obtain ⟨a, spanned, big⟩ := ((exists_spanned_clean r K).and (eventually_gt_atTop (r + 4 + K))).exists
  obtain ⟨b, N₀, C, one, window⟩ := exists_windows r (a := a) (by omega)
  obtain ⟨q, D, D0, spanned⟩ := spanned N₀ C one
  obtain ⟨T, hT⟩ := exists_gt (a + N₀ + q + K + r + 3)
  obtain ⟨B, hB⟩ : ∃ B : ℕ, (r + 2) * (2 * 2 ^ (r + 1)) + 1 = B := ⟨_, rfl⟩
  refine ⟨T, by omega, max (2 * (2 * C)) (1 + D * B), by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * C)] with N l₁ l 𝔸 _ eq small tiny V F f weak has clean
  obtain ⟨σ, w⟩ := window l
  have nef := l.ample.nef; have order := w.order; have := Real.pi_gt_three
  obtain ⟨U, sub, e, φ, _, epi, ker⟩ := f.exists_image
  obtain ⟨S, s⟩ := exists_span w (w.above_of fun n m => clean (nef_sub nef (by rw [mem_Icc] at m; omega))) (φ.app (a • l.h))
  have zero {c} (m : a • l.h - c ∈ l.A.nef) : φ.app c ≫ (cohMap S.q).app c = 0 :=
    (w.clean S.above.mono).zero_earlier l.ample (by omega) (φ ≫ cohMap S.q) (nef_sub nef order.2.1) S.kill m
  have onto (y) (o : y ∈ l.κ.unit) : Epi ((spaces sub).act (a • l.h - y.g) (a • l.h) y.x) := (epi_iff_rank _).2 <| by
    have row : T • l.h - a • l.h ∈ l.A.nef := nef_sub nef
    have := (ModuleCat.epi_iff_surjective _).2 (epi ⟨_, row⟩)
    have := (ModuleCat.epi_iff_surjective _).2 (weak.unit (nef_trans (one_nsmul l.h ▸ nef_sub (m := 1) (n := a) nef :) (tiny y o) : a • l.h - y.g ∈ _) y o (sub_add_cancel ..)).2
    have : Epi (U.act (a • l.h - y.g) (a • l.h) y.x) := epi_of_epi_fac (e.comm ⟨a • l.h - y.g, show _ - _ ∈ l.A.nef from
      sub_add (T • l.h) .. ▸ add_mem row (small.2 y o)⟩ ⟨_, row⟩ (by rw [sub_sub_cancel]; exact y.mem)).symm
    rw [rank_spaces, imageLength_of_epi, Rate.Fast.len_toSpaces]
  obtain ⟨Z, j, u, fac, -, -, iso⟩ := w.restrict S
  obtain ⟨g, null⟩ := exists_through sub j u (W := {c | K • l.h - c ∈ l.A.nef}) fun c => by
    have le : a • l.h - c ∈ l.A.nef := nef_trans (nef_sub nef) c.2
    have := iso _ le (zero le)
    exact ⟨this, mono_of_mono_fac (h := j.app c ≫ φ.app _) congr(($fac).app c).symm⟩
  obtain ⟨g₀, null₀⟩ := exists_through (W := {c | T • l.h - c ∈ l.A.nef}) sub (𝟙 _) (𝟙 _) fun _ => ⟨IsIso.id _, inferInstance⟩
  have part : {c | K • l.h - c ∈ l.A.nef} ⊆ {c | T • l.h - c ∈ l.A.nef} := fun _ => nef_trans (nef_sub nef)
  refine ⟨S.A, (e.mono part).comp g, (w.has_of_gap (small.mono nef (inv_anti₀ (by positivity) l₁)) S.tri.isExt has (w.loose_span (κ := l.κ) small.2 S
    (fun y m => zero (by simpa using small.2 y m)) has.loose s onto) S.below S.above).1, fun θ m => (Kind.gauge_below (C := 2 * C) m nef
      ((w.cut S.tri.isExt S.below.mono S.above).mono (by linarith))).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Kind.gauge_nonneg m.1)), fun c η cv pos k => ?_⟩
  have flaws (b) (m : b ∈ [l.h, c.1]) (n) (le : n ≤ q) : koszulHomologyLength₃ 𝔸 (spaces sub) (b + n • l.h) ≤ B * η := by
    obtain ⟨x, y⟩ : b ∈ l.A.nef ∧ (K + 1) • l.h - b ∈ l.A.nef := by
      obtain rfl | rfl := List.mem_pair.1 m
      exacts [⟨nef, by simpa [add_smul] using nsmul_mem nef K⟩, ⟨cv, nef_trans (nef_sub nef) c.2⟩]
    have row {j a} (le : j ≤ r + 2) (e : b + (n + j) • l.h = a) : T • l.h - a ∈ l.A.nef := by
      convert add_mem y (nef_sub (m := K + 1 + n + j) (n := T) nef) using 1; rw [← e]; module
    rw [← hB]
    refine (e.comp g₀).irregularity_le_of_nearIso pos (k b m n (by omega) ⟨b + n • l.h, row (j := 0) (by omega) rfl⟩ rfl).1 fun j o d z => ?_
    rw [eq, add_assoc, ← add_smul] at z
    exact ⟨show _ - _ ∈ l.A.nef by rw [← sub_add, eq]; exact add_mem (row o z) nef, weak.finite (z ▸ add_mem x (nsmul_mem nef _)), row o z,
      (e.error_le sub g₀ ⟨d, row o z⟩ (epi _) (null₀ _) pos ((ker _).trans (k b m (n + j) (by omega) ⟨d, row o z⟩ z).2) (add_zero _).ge).trans (add_zero _).le⟩
  replace spanned := @spanned l.toCase 𝔸 _ b σ
  rw [eq] at spanned
  obtain ⟨x, y⟩ := (spanned w φ (fun n m => clean (nef_sub nef (by rw [mem_Icc] at m; omega))) S s (B * η) fun n m => by
    rw [mem_Icc] at m
    rw [← Nat.sub_add_cancel m.1, succ_nsmul']; exact flaws _ (.head _) _ (by omega)).2 c cv c.2 (flaws _ (.tail _ (.head _)))
  have large := mul_le_mul_of_nonneg_right (le_max_right (2 * (2 * C)) (1 + D * B)) pos
  exact ⟨((e.mono part).error_le sub g c (epi ⟨c, part c.2⟩) (null c) pos ((ker ⟨c, part c.2⟩).trans (k c (.tail _ (.head _)) 0 T.zero_le ⟨c, part c.2⟩ (by simp)).2)
    y).trans (by linarith only [large]), by linarith only [x, pos, large]⟩

theorem exists_deep : ∀ᶠ N : ℕ in atTop, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {L : ι → Stage r} {V}, AreBoundedNearlySurjective (L := L) N 𝒰 V → ∀ (𝔸 : ∀ i, Axes (L i).𝒜 r) [∀ i, Same (L i).𝔸 (𝔸 i)],
    (∀ i, (𝔸 i).h = (L i).h) → ∃ (Q : ∀ i, (L i).Cx) (g : ∀ i, Shadow (V i) ((rowModuleFunctor _ _).obj (coh 0 (Q i))) {c | K • (L i).h - c ∈ (L i).A.nef}), IsDeep 𝒰 Q ∧
      ∀ i (c : {c | K • (L i).h - c ∈ (L i).A.nef}) (η : ℝ), c.1 ∈ (L i).A.nef → 0 ≤ η → (∀ b ∈ [(L i).h, c.1], ∀ n ≤ N, koszul (𝔸 i) (V i) (b + n • (L i).h) ≤ .ofReal η) →
        error ((g i).app c) ≤ N * η ∧ irreg (Q i) c ≤ N * η := by
  obtain ⟨T, -, C, C0, rows⟩ := exists_rows r K
  obtain ⟨q, stout⟩ := exists_stout r T
  filter_upwards [rows, stout, eventually_ge_atTop (T + q), tendsto_natCast_atTop_atTop.eventually_ge_atTop (C * (r + 2) ^ q)] with N rows stout big large ι 𝒰 L V h 𝔸 _ eq
  obtain ⟨F, f, deep, k⟩ := stout h
  choose Q g has gauge near using fun i => rows (L i) (𝔸 i) (eq i) (h.small i) (h.tiny i) (f i) (h.weak i) (k i).1 (k i).2.1
  refine ⟨Q, g, fun ε p => ?_, fun i c η cv pos reg => ?_⟩
  · obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt p C
    filter_upwards [deep δ p, Icc_mem_nhdsGT one_pos] with θ l m using l.mono fun i l => ⟨has i, by grw [gauge i θ m, l.2, lt]⟩
  have nef := (L i).ample.nef
  grw [← large, mul_assoc]
  refine near i c _ cv (by positivity) fun b m n le a e => ⟨e ▸ (reg b m n (by omega)).trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left pos (one_le_pow₀ (by linarith)))),
    ((k i).2.2 a).trans ((gauge_torsion (𝔹 := 𝔸 i) (η := .ofReal η) q ?_ fun j l => ?_).trans_eq ?_)⟩
  · rw [eq, add_sub_cancel_right, ← e]; exact add_mem ((List.mem_pair.1 m).elim (· ▸ nef) (· ▸ cv)) (nsmul_mem nef n)
  · rw [← e, eq, add_assoc, ← add_smul]; exact reg b m _ (by omega)
  rw [ENNReal.ofReal_mul' pos]; norm_cast

end FormsAsCovers.Summit.Generic
