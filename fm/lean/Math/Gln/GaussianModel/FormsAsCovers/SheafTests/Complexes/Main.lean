import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.IsomorphismClasses
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.CutPolynomialGrowth

noncomputable section
namespace FormsAsCovers.Tests.Cox
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp nine)
open Mods Filter Finset

theorem cost_eventually_mul_pow_le_two_mul_pow (a b : ℝ) (e : ℕ) : ∀ᶠ C : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → a * (b * x) ^ e ≤ (2 * x) ^ C := by
  obtain ⟨n, h⟩ := pow_unbounded_of_one_lt (a * b ^ e) one_lt_two
  filter_upwards [eventually_ge_atTop (n + e)] with C l x p
  refine le_trans ?_ (pow_le_pow_right₀ (by linarith) l)
  grw [mul_pow, ← mul_assoc, pow_add, h]
  gcongr <;> linarith

theorem exists_const (r n₀ : ℕ) [NeZero r] : ∃ C : ℕ, r + 1 ≤ C ∧ (∀ x : ℝ, 1 ≤ x → 1 * (4 * x) ^ twistCostConstant r ≤ (2 * x) ^ C) ∧
    (∀ x : ℝ, 1 ≤ x → (r + 1) ^ 2 * (2 * (r + 1)) ^ twistCostConstant r * (2 * cutGrowthConstantCost r n₀ ^ 2) * ((r + 1) * 4 * x) ^ growth r ≤ (2 * x) ^ C) ∧
    ∀ x : ℝ, 1 ≤ x → 2 ^ (r + 1) * cutGrowthConstantCost r n₀ ^ 2 * (1 * x) ^ 0 ≤ (2 * x) ^ C :=
  ((eventually_ge_atTop _).and ((cost_eventually_mul_pow_le_two_mul_pow ..).and ((cost_eventually_mul_pow_le_two_mul_pow ..).and (cost_eventually_mul_pow_le_two_mul_pow ..)))).exists

def const (r n₀ : ℕ) [NeZero r] : ℕ := (exists_const r n₀).choose

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} [NeZero r] [Module ℝ G] {P : Type} (K : Cox 𝔸 P) {n₀ : ℕ} (reg : RegularFrom 𝔸 n₀) {R : Type} [Ring R] [Algebra ℚ R] [BigLength R]
  {g k : G} {M : 𝔸.Mod R}
include K reg

theorem splits {y z : Form 𝒜} (h : Nil (y * z) M.obj) : Splits (fun M : 𝔸.Mod R => Nil y M.obj) (fun M => Nil z M.obj) M := by
  rw [nil_iff] at h
  obtain ⟨n, h⟩ := h
  let f (i : ℕ) := if i = 0 then y ^ n else z ^ n
  let d i := ∑ j ∈ range i, (f j).g
  have ev g : ∀ᶠ m : ℕ in atTop, (m + 1) • 𝔸.h - g ∈ K.nef := let ⟨c, h⟩ := K.absorbs g
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop c).mono fun m l => Nat.cast_smul_eq_nsmul ℝ (m + 1) 𝔸.h ▸ K.mono h (by push_cast; linarith)
  obtain ⟨m, s⟩ := ((Set.finite_Iic 2).eventually_all.2 fun i _ => (Set.finite_Iic 2).eventually_all.2 fun j _ => ev (d j - d i)).exists
  obtain ⟨c, p⟩ : ∃ c, Pieces _ _ c M :=
    ⟨_, cut_large K.toAmple reg (y := f) (d := d) (k := 2) (by simp [d, sum_range_succ]) (by simpa [prod_range_succ, f, mul_pow] using h) m s⟩
  have o := overlap (𝔸 := 𝔸) (R := R) y z
  clear h
  induction p with
  | zero z => exact ⟨_, _, .id_zero _ z, o.left.zero z, o.right.zero z⟩
  | of q =>
    obtain ⟨_ | _, -, k⟩ := q
    · exact ⟨_, _, .id_zero _ (isZero_zero _), nil_iff.2 ⟨n, k⟩, o.right.zero (isZero_zero _)⟩
    · exact ⟨_, _, .zero_id (isZero_zero _) _, o.left.zero (isZero_zero _), nil_iff.2 ⟨n, k⟩⟩
  | ext t _ _ _ a c => exact o.splits_ext t a c

theorem layers (h : k ∈ K.nef) (h' : k - g ∈ K.nef) (s : 𝔸.h - k ∈ K.nef) (a : K.ord k ⊓ K.ord g = 0) (n : Nil (K.form g) M.obj) :
    Pieces (‖·‖) (fun N => Kills (K.form g ^ 3 ^ (r + 1)) (𝟙 N.obj)) (2 ^ (r + 1) * cutGrowthConstantCost r n₀ ^ 2 * ‖M‖) M := by
  refine pieces_of_mild reg (by positivity) fun σ m => ?_
  obtain ⟨f, d, z⟩ := K.sections h'
  obtain ⟨b, e⟩ := nil_iff.1 n
  have : Respects σ (K.form k) (.range fun i => (K.form g * f i) ^ b) :=
    ⟨K.avoids_cuts m h s, Set.forall_mem_range.2 fun i => by simpa [d] using slight_nsmul (σ := σ) (K := K.form k) b⟩
  have := this.layers (X := M) (.ofFn fun i => K.form g * f i) (List.forall_mem_ofFn_iff.2 fun i => ⟨by simp [d], b, i, rfl⟩)
    ⟨avoids_of_nil (K.noZero a) n, Set.forall_mem_range.2 fun i => e.of_dvd (pow_dvd_pow_of_dvd (dvd_mul_right ..) b)⟩
  rw [List.length_ofFn] at this
  refine this.imp fun N q => ?_
  simpa only [List.length_ofFn] using (covers_ofFn z N.obj).kills (w := K.form g)
    (List.forall_mem_ofFn_iff.2 fun i => ⟨1, q.2 _ (.inr (List.mem_ofFn.2 ⟨i, by simp⟩))⟩)

theorem built_layers {A : P → ℝ} (h : -A ∈ K.nef.map K.ord) (h' : -A ⊔ 0 ∈ K.nef.map K.ord) (l : (K.objects R (const r n₀)).LiesOn A (ob M)) :
    (K.objects R (const r n₀)).Built (K.Killed A) ((2 * 1) ^ const r n₀ * ‖M‖) (ob M) := by
  obtain ⟨a, ha, ea : K.ord a = _⟩ := h
  obtain ⟨k, hk, ek : K.ord k = _⟩ := h'
  obtain ⟨c, s⟩ := K.absorbs k
  obtain ⟨x, lc, lx⟩ := exists_ge_ge c (3 ^ (r + 1))
  have px : 0 < x := lt_of_lt_of_le (by positivity) lx
  have e : K.ord (k - a) = A ⊔ 0 := by rw [map_sub, ea, ek]; ext p; dsimp; grind
  have pos : 0 ≤ K.ord (x⁻¹ • (k - a)) := by rw [map_smul, e]; exact smul_nonneg (by positivity) le_sup_right
  refine K.built ((K.layers reg (k := x⁻¹ • k) (g := x⁻¹ • (k - a)) (K.nef.smul_mem (by positivity) hk) ?_ ?_ ?_ ((K.liesOn_ord (C := 0) pos).1 ?_)).mono ?_) fun N q => ?_
  · rw [← smul_sub, sub_sub_cancel]; exact K.nef.smul_mem (by positivity) ha
  · simpa only [smul_sub, inv_smul_smul₀ px.ne'] using K.nef.smul_mem (inv_pos.2 px).le (K.mono s lc)
  · rw [map_smul, map_smul, e, ek]; ext p; dsimp
    rw [← mul_min_of_nonneg _ _ (by positivity)]; grind
  · obtain ⟨n, l⟩ := l
    refine ⟨⌈n * x⌉₊, Killed.mono l fun p _ => ?_⟩
    rw [map_smul, e]; dsimp
    grw [← Nat.le_ceil, ← le_max_left]; apply le_of_eq; field_simp
  · exact mul_le_mul_of_nonneg_right (by simpa [const] using (exists_const r n₀).choose_spec.2.2.2 1 le_rfl) (by simp)
  · rw [← K.form_smul pos] at q
    refine K.killed_ob_iff.2 ⟨_, by rw [map_smul]; exact smul_nonneg (by positivity) pos, fun p => ?_, q⟩
    rw [smul_smul, map_smul, e]
    exact mul_le_of_le_one_left (le_max_right ..) (mul_inv_le_one_of_le₀ (by simpa) px.le)

theorem built_cut {x : ℝ} {n : ℕ} {D : ℕ → P → ℝ} (p : 1 ≤ x) (z : D 0 = 0) (m : Monotone D) (d : ∀ i ≤ n, (K.objects R (const r n₀)).Dom x (D i))
    (h : K.Killed (D n) (ob M)) : (K.objects R (const r n₀)).Built (fun N => ∃ i < n, K.Killed (D (i + 1) - D i) N) ((2 * x) ^ const r n₀ * ‖M‖) (ob M) := by
  have e i (l : i ≤ n) : K.ord (K.deg (D i)) = D i := by
    obtain ⟨g, -, e : K.ord g = x • K.ord 𝔸.h + _⟩ := (d i l).1
    rw [show D i = K.ord (g - x • 𝔸.h) by simp [e], deg_ord]
  have pos i (l : i ≤ n) : 0 ≤ K.ord (K.deg (D i)) := by rw [e i l, ← z]; exact m i.zero_le
  have le i (l : i < n) : K.ord (K.deg (D i)) ≤ K.ord (K.deg (D (i + 1))) := by rw [e i l.le, e _ l]; exact m i.le_succ
  have prod i (l : i ≤ n) : ∏ j ∈ range i, K.form (K.deg (D (j + 1)) - K.deg (D j)) = K.form (K.deg (D i)) := by
    induction i with
    | zero => simp [z, form_zero]
    | succ i ih => rw [prod_range_succ, ih (by omega), K.form_sub (pos i (by omega)) (le i l)]
  rw [← e n le_rfl, K.killed_ord (pos n le_rfl), ← prod n le_rfl] at h
  refine K.built ((cut_large K.toAmple reg (d := fun i => K.deg (D i)) (fun _ => rfl) h ⌊2 * x⌋₊ fun i a j b => ?_).mono ?_) fun N ⟨i, l, k⟩ => ⟨i, l, ?_⟩
  · rw [← Nat.cast_smul_eq_nsmul ℝ]
    refine K.mono (c := 2 * x) ?_ (by simpa using (Nat.lt_floor_add_one _).le)
    convert add_mem (K.deg_mem (d i a).1) (K.deg_mem (d j b).2) using 1
    simp only [map_add, map_sub, map_smul, deg_ord]; module
  · refine mul_le_mul_of_nonneg_right (le_trans ?_ ((exists_const r n₀).choose_spec.2.2.1 x p)) (by simp)
    rw [mul_assoc _ 4]; gcongr; linarith [Nat.floor_le (show 0 ≤ 2 * x by positivity)]
  · rwa [← K.killed_ord (by simpa using le i l), map_sub, e i l.le, e _ l] at k

omit reg [Algebra ℚ R] in
theorem mass_twist {x : ℝ} {u v : G} (p : 1 ≤ x) (h : x • 𝔸.h + u ∈ K.nef) (h' : x • 𝔸.h - v ∈ K.nef) (e : (tw u).obj M ≅ (tw v).obj M) :
    ‖(tw u).obj M‖ ≤ (2 * x) ^ const r n₀ * ‖M‖ := by
  have m {g} (h : x • 𝔸.h - g ∈ K.nef) := K.mono h (Nat.le_ceil x)
  simp only [Nat.cast_smul_eq_nsmul] at m
  refine (norm_tw_le K.toAmple (Nat.ceil_pos.2 (by positivity)) (by simpa using m (g := -u) (by simpa)) (m h') e).trans
    (mul_le_mul_of_nonneg_right (le_trans ?_ ((exists_const r n₀).choose_spec.2.1 x p)) (by simp))
  rw [one_mul]; gcongr ?_ ^ _; linarith [Nat.ceil_lt_add_one (show 0 ≤ x by positivity)]

variable (R) in
def sheaves : Sheaves P where
  T := K.objects R (const r n₀)
  one_le := (Nat.le_add_left ..).trans (exists_const r n₀).choose_spec.1
  nef := ⟨_, K.mem, rfl⟩
  absorbs := by rintro _ ⟨g, -, rfl⟩; exact (K.absorbs g).imp fun c h => ⟨_, h, by simp⟩
  rotate {A B C} t := by
    induction A using IsomorphismClass.ind with | _ A => induction B using IsomorphismClass.ind with | _ B => induction C using IsomorphismClass.ind with | _ C =>
    refine ⟨_, ext_ob_iff_isExt.2 (ext_ob_iff_isExt.1 t).rot, by simp, fun D => ?_⟩
    simp only [killed_ob_iff, ← kills_shift (E := A.obj) 1]
    exact exists_congr fun _ => and_congr_right' <| and_congr_right' ⟨kills_iso (FinPart.shiftIso ..), kills_iso (FinPart.shiftIso ..).symm⟩
  mass_nonneg _ := FinPart.norm_nonneg _
  mass_ext t := FinPart.isNorm.le_add t
  ext_zero {A B Z} z := (ext_zero_iff (FinPart.isNorm.eq_zero.1 z)).trans (by rw [← ob_eq_ob_iff_nonempty_iso, isoClass_out, isoClass_out])
  kills_zero {M} := by
    induction M using IsomorphismClass.ind with | _ M =>
    have := K.killed_ord (M := M) (g := 0) (by simp)
    rw [map_zero, form_zero] at this
    simp only [this, mass_isoClass, FinPart.isNorm.eq_zero, FinPart.isZero_iff]
    exact ⟨fun k => (avoids_one _).isZero (nil_of_kills k), fun z => z.eq_of_src ..⟩
  kills_mono := Killed.mono
  kills_ext t p p' := fun ⟨g, a, l, k⟩ ⟨g', a', l', k'⟩ => ⟨g + g', by simpa using add_nonneg a a',
    by rw [sup_of_le_left ‹_›] at l l'; grw [map_add, l, l']; exact le_sup_left, K.form_add a a' ▸ Mods.kills_ext (FinPart.isExt_iff.1 t) k k'⟩
  kills_inf {D D' M} e e' d k k' := by
    obtain ⟨g, p, rfl⟩ := K.of_eff e
    obtain ⟨g', p', rfl⟩ := K.of_eff e'
    obtain ⟨c, e⟩ := K.mem_div.1 d
    have q := (le_inf p p').trans e.ge
    induction M using IsomorphismClass.ind with | _ M =>
    dsimp only at k k' ⊢
    rw [K.killed_ord p, ← K.form_sub q (e.trans_le inf_le_left)] at k
    rw [K.killed_ord p', ← K.form_sub q (e.trans_le inf_le_right)] at k'
    rw [← e, two_smul, ← map_add, K.killed_ord (by rw [map_add]; exact add_nonneg q q), K.form_add q q]
    exact kills_sq (K.noZero (by rw [map_sub, map_sub, ← inf_sub, e, sub_self])) k k'
  twist_zero M := by induction M using IsomorphismClass.ind with | _ M => exact twist_isoClass.trans (ob_eq_ob_iff_nonempty_iso.2 ⟨twZero M (map_zero _)⟩)
  twist_add _ _ M := by simp [IsomorphismClass.twist_twist]
  ext_twist _ t := ext_ob_iff_isExt.2 (IsExt.map t _)
  kills_twist _ := fun ⟨g, a, l, k⟩ => K.killed_ob_iff.2 ⟨g, a, l, kills_twist_obj.2 k⟩
  koszul h M := by
    obtain ⟨N, e, z, t⟩ := K.toAmple.koszul (K.deg_mem h) M.out
    exact ⟨fun k => ob (N k), by simp [e, isoClass_out], mass_isoClass.trans (FinPart.isNorm.zero (z _ (exists_const r n₀).choose_spec.1)),
      by simpa only [twist_isoClass, ext_ob_iff_isExt, map_neg] using t⟩
  mass_twist p h h' e := mass_isoClass.trans_le (K.mass_twist p (by simpa using K.deg_mem h) (by simpa using K.deg_mem h') (ob_eq_ob_iff_nonempty_iso.1 e).some)
  ext_cone _ M := by induction M using IsomorphismClass.ind with | _ M => simpa only [cone_isoClass, twist_isoClass, ext_ob_iff_isExt, map_neg, form_g] using ext_res' (K.form _) M
  kills_cone e M := by
    obtain ⟨g, p, rfl⟩ := K.of_eff e
    simp only [IsomorphismClass.cone, twist_isoClass, deg_ord]
    rw [two_smul, ← map_add, K.killed_ord (by rw [map_add]; exact add_nonneg p p), K.form_add p p]
    exact kills_twist_obj.2 (Mods.kills_cone ..)
  cone_add e e' M := by
    obtain ⟨g, p, rfl⟩ := K.of_eff e
    obtain ⟨g', p', rfl⟩ := K.of_eff e'
    simp only [IsomorphismClass.cone, twist_isoClass, deg_ord, map_add, map_neg, K.form_add p p', ext_ob_iff_isExt]
    exact ((ext_res_mul ..).map _).of_iso (twAdd _ (neg_add ..).symm).symm (.refl _) (twAdd _ (by simp))
  cone_twist _ _ M := M.cone_twist _
  cone_comm _ _ M := by
    induction M using IsomorphismClass.ind with | _ M =>
    simp only [cone_isoClass, IsomorphismClass.cone_twist, IsomorphismClass.twist_twist]
    exact congrArg₂ _ (add_comm ..) (ob_eq_ob_iff_nonempty_iso.2 ⟨ObjectProperty.isoMk _ (timesComm ..)⟩)
  cone_ext _ t := by
    simp only [IsomorphismClass.cone, twist_isoClass, ext_ob_iff_isExt]
    exact (FinPart.isExt_iff.2 (ext_times _ (FinPart.isExt_iff.1 t))).map _
  cut {x M n D} p z m d h := by induction M using IsomorphismClass.ind with | _ M => simpa only [mass_isoClass, Objects.cost] using K.built_cut reg p z m d h
  layers {A M} h h' l := by induction M using IsomorphismClass.ind with | _ M => simpa only [mass_isoClass, Objects.cost] using K.built_layers reg h h' l
  glue {D D' t t'} e e' a a' same := by
    obtain ⟨g, p, rfl⟩ := K.of_eff e
    obtain ⟨g', p', rfl⟩ := K.of_eff e'
    have l {g} {M : 𝔸.Mod R} (p : 0 ≤ K.ord g) := K.liesOn_ord (C := const r n₀) (M := M) p
    obtain ⟨s, add, u, u'⟩ := (overlap (K.form g) (K.form g')).glue (t := fun M => t (ob M)) (t' := fun M => t' (ob M))
      (fun _ _ _ e x y z => a (ext_ob_iff_isExt.2 e) ((l p).2 x) ((l p).2 y) ((l p).2 z))
      (fun _ _ _ e x y z => a' (ext_ob_iff_isExt.2 e) ((l p').2 x) ((l p').2 y) ((l p').2 z)) fun _ x y => same _ ((l p).2 x) ((l p').2 y)
    have sp {M : IsomorphismClass 𝔸 R} (h : (K.objects R (const r n₀)).LiesOn (K.ord g + K.ord g') M) :=
      K.splits reg (M := M.out) (K.form_add p p' ▸ (l (by simpa using add_nonneg p p')).1 (by rwa [map_add, isoClass_out]))
    exact ⟨fun M => s M.out, fun _ _ _ e x y _ => add e (sp x) (sp y), fun M h => (u _ ((l p).1 (by rwa [isoClass_out]))).trans (by rw [isoClass_out]),
      fun M h => (u' _ ((l p').1 (by rwa [isoClass_out]))).trans (by rw [isoClass_out])⟩

theorem isTest_chi (Q) : (K.sheaves reg R).IsTest Q 1 fun M => (IsomorphismClass.out M).obj.chi 0 := by
  refine ⟨fun _ _ _ t _ _ _ => 𝔸.chi_additive R 0 t, zero_le_one, fun {M} _ => le_trans ?_ ((row_le_norm (M := IsomorphismClass.out M) r.zero_le).trans (one_mul _).ge)⟩
  obtain ⟨N, z⟩ := exists_degrees (IsomorphismClass.out M).property 0
  rw [chi, finsum_eq_sum_of_support_subset (s := Icc (-N : ℤ) N) _ fun j h => by have := z j; simp at h ⊢; grind [ENNReal.toReal_zero], zero_smul]
  grw [abs_sum_le_sum_abs]
  simp only [abs_mul, abs_neg_one_zpow, one_mul, ENNReal.abs_toReal]
  rw [← ENNReal.toReal_sum fun _ _ => cohomologyLength_ne_top₂ (IsomorphismClass.out M).property _ _]
  exact ENNReal.toReal_mono (esum_cohomologyLength_lt_top (IsomorphismClass.out M).property _).ne ((ENNReal.sum_le_tsum _).trans tsum_le_finiteSupportSum)

end FormsAsCovers.Tests.Cox
