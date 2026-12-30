import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.TestExtension
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.LocallyDivisibleEquation

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Slicing Grand.GradedComplexes FormsAsCovers.Bound.Layers Finset FormsAsCovers.Language Transport Robustness.Hodge Filter
open FormsAsCovers.Boundary.Hodge (mulBy rank_slice)
open FormsAsCovers.Tests.Mods (row res nilClass)
open FormsAsCovers.Tests.Cox (IsomorphismClass ob ob_eq_ob_iff_nonempty_iso ext_ob_iff_isExt)
open FormsAsCovers.Language.Thick (coh)
open FormsAsCovers.Shear (tw)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {y z w e j : Form 𝒜} {M E : 𝔸.Mod R} {h g : G} [Module ℝ G]

theorem made_lo (σ : Stability (𝔸.Mod R)) {N I : ℤ → 𝔸.Mod R} (e : ∀ k, IsExt (N k) (quarter σ k E) (I k)) {i j : ℤ} (l : i ≤ j) {s t : Multiset (𝔸.Mod R)}
    (m : Made IsomorphismClass.Ext (s.map ob) (t.map ob) (ob (σ.lo (i * (π / 4)) E))) :
    Made IsomorphismClass.Ext ((s + (Ico i j).1.map N).map ob) ((t + (Ico i j).1.map I).map ob) (ob (σ.lo (j * (π / 4)) E)) := by
  induction j, l using Int.leInduction with
  | base => simpa
  | succ j l ih =>
    rw [← insert_Ico_right_eq_Ico_add_one l, insert_val_of_notMem (by simp), Int.cast_add, Int.cast_one, add_one_mul]
    convert ih.ext (ext_ob_iff_isExt.2 (σ.cuts_lo (le_add_of_nonneg_right (by positivity)) E).1) (.ext (ext_ob_iff_isExt.2 (e j)) (.good _) (.bad _)) using 1 <;>
      simp only [← Multiset.singleton_add, Multiset.map_add, Multiset.map_singleton] <;> abel

theorem mass_quarterKernelsImages (σ : Stability (𝔸.Mod R)) (E) {i j : ℤ} (l : i ≤ j) :
    σ.mass (σ.lo (j * (π / 4)) E) = σ.mass (σ.lo (i * (π / 4)) E) + ∑ k ∈ Ico i j, σ.mass (quarter σ k E) := by
  induction j, l using Int.leInduction with
  | base => simp
  | succ j l ih =>
    rw [← insert_Ico_right_eq_Ico_add_one l, sum_insert (by simp), Int.cast_add, Int.cast_one, add_one_mul, σ.mass_cuts (σ.cuts_lo (le_add_of_nonneg_right (by positivity)) E), ih]
    exact (add_assoc ..).trans (congrArg _ (add_comm ..))

def rk (y : Form 𝒜) (M : 𝔸.Mod R) (g : G) : ℝ := ∑' k, rank ((coh k M).act g (g + y.g) y.x)

theorem hasSum_rk : HasSum (fun k => rank ((coh k M).act g (g + y.g) y.x)) (rk y M g) :=
  ((hasSum_row M g).summable.of_nonneg_of_le (fun _ => rank_nonneg _) fun _ => rank_le_src _).hasSum

variable (M) in
def dead : Ideal B where
  carrier := {x | ∀ k a b, (coh k M).act a b x = 0}
  zero_mem' := by simp
  add_mem' x y k a b := by rw [map_add, x, y, add_zero]
  smul_mem' c x m k a b := by
    induction c using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add _ _ x y => rw [add_smul, map_add, x, y, add_zero]
    | @homogeneous g c => rw [smul_eq_mul, ← (coh k M).act_comp' (b := b - g) (by simp), m, zero_comp]

theorem rk_eq_zero_of_mem_nullForms (m : y.x ∈ dead M) : rk y M g = 0 := by simp [rk, m _ _ _]

theorem mem_nullForms_of_rk_nonpos (h : ∀ g, rk y M g ≤ 0) : y.x ∈ dead M := fun k a b => by
  have := (le_hasSum hasSum_rk k fun _ _ => rank_nonneg _).trans (h a)
  rw [← one_mul y.x, (coh k M).act_mul b 1 y.mem (add_comm y.g a), rank_eq_zero_iff.1 (this.antisymm (rank_nonneg _)), zero_comp]

theorem mem_annihilated (m : Kills y (𝟙 M.obj)) : y.x ∈ dead M := mem_nullForms_of_rk_nonpos fun a => hasSum_rk.nonpos fun k => by
  rw [← ENNReal.ofReal_eq_zero, ← hrank_eq, kills_id.1 m, hrank_zero]

theorem rk_le_loss (e : Form 𝒜) : rk w M g ≤ lossAt (g - e.g) g e.x M + rk (w * e) M (g - e.g) := by
  refine hasSum_le (fun k => ?_) hasSum_rk ((hasSum_lossAt ..).add hasSum_rk)
  rw [show g - e.g + (w * e).g = g + w.g by rw [mul_g]; abel, mul_x, (coh k M).act_mul _ _ e.mem (add_sub_cancel e.g g)]
  set u := (coh k M).act (g - e.g) g e.x
  linarith [isoError_eq u, rank_le_src u, Rate.Fast.sylvester u ((coh k M).act g (g + w.g) w.x)]

theorem rk_ext {X Y} (t : IsExt X M Y) : rk w M g ≤ rk w Y g + row X (g + w.g) := by
  rw [← Tests.Mods.row_tw]
  refine hasSum_le (fun k => ?_) hasSum_rk (hasSum_rk.add (hasSum_row ..))
  obtain ⟨i, p, t⟩ := FinPart.isExt_iff.1 t
  have : hrank _ g k ≤ hrank _ g k + hrank _ g k := (rankFn 𝔸 R g k).ghost (t.map (𝔸.twist R w.g)) (M.obj.times w.cen w.g) (𝟙 _)
  rw [Category.comp_id, ← comp_times] at this
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (rank_nonneg _) (len_nonneg _)), ENNReal.ofReal_add (rank_nonneg _) (len_nonneg _), ← hrank_eq, ← hrank_eq]
  exact this.trans (add_le_add (hrank_comp_le_right ..) ((hrank_le_src ..).trans_eq (by
    rw [Thick.len_coh]; exact (ENNReal.ofReal_toReal (Large.cohomologyLength_ne_top₂ ((Tests.Mods.tw w.g).obj X).property g k)).symm)))

variable [NeZero r] [Algebra ℚ R] (A : Rich 𝔸)

omit [NeZero r] in
theorem eventually_between (σ : Stability (𝔸.Mod R)) (E) : ∀ᶠ n : ℤ in atTop, σ.Between ((-n : ℤ) * (π / 4)) (n * (π / 4)) E := by
  obtain ⟨⟨a, x⟩, b, y⟩ := And.intro (σ.exists_above E) (σ.exists_below E)
  filter_upwards [tendsto_intCast_atTop_atTop.eventually_gt_atTop (max (-a) b / (π / 4))] with n l
  rw [div_lt_iff₀ (by positivity), max_lt_iff] at l
  exact ⟨x.mono (by push_cast; linarith), y.mono l.2.le⟩

variable (r) in
def cutConstantCost : ℝ := |(scale r).C * (6 * (ghostCostConstant r * (factors r * (reach r + 1))))| ⊔ (1 + imageCostMassFactor r) * sliceCostConst r

theorem cutConstantCost_nonneg : 0 ≤ cutConstantCost r := le_sup_of_le_left (abs_nonneg _)

structure QuarterKernelsImages (σ : Stability (𝔸.Mod R)) (h : G) (y : Form 𝒜) (E : 𝔸.Mod R) (m : ℝ) where
  (N I : ℤ → 𝔸.Mod R)
  ext (k : ℤ) : IsExt (N k) (quarter σ k E) (I k)
  like (k : ℤ) : Like A h h (N k) E ∧ Like A h h (I k) E
  kills (k : ℤ) : Kills y (𝟙 (N k).obj)
  under (k : ℤ) : Robustness.Hodge.Under A h (cutConstantCost r) (I k) E
  le (k : ℤ) : size h (N k) ≤ (1 + imageCostMassFactor r) * size h (quarter σ k E)
  small (J : Finset ℤ) : ∑ k ∈ J, size h (I k) ≤ cutConstantCost r * m
  gauge (J : Finset ℤ) ⦃μ⦄ : IsGauge h A μ → ∑ k ∈ J, μ (N k) ≤ cutConstantCost r * μ E

variable {A} in
theorem nonempty_quarterKernelsImages {m σ} (pos : 0 ≤ m) (am : IsAmple A h) (f : IsPlain am.axes A σ) (small : Dom A h (factors r • y.g))
    (bound : ∀ k ∈ range (factors r), ∀ n ∈ range (reach r + 1), rk y E (n • h + k • y.g) ≤ m) : Nonempty (QuarterKernelsImages A σ h (y ^ factors r) E m) := by
  choose I N ext i n kills under le using fun k : ℤ => f.exists_kernel (y := y ^ factors r) small (σ.between_slice (k * (π / 4)) _ E)
  have := (f.under_slice 0 E).1; have := (under 0).1; have := (scale r).one_le_C
  have sub {μ} (m : IsGauge h A μ) (k) : μ (N k) ≤ (1 + imageCostMassFactor r) * μ (quarter σ k E) := by grw [m.semi.le₁ (ext k), (under k).2 m, one_add_mul]
  refine ⟨N, I, ext, fun k => ⟨(n k).trans (f.like_slice ..), (i k).trans (f.like_slice ..)⟩, kills,
    fun k => ((under k).trans (f.under_slice ..)).mono (le_sup_of_le_right (by linarith)), sub .size, fun J => ?_, fun J μ m => ?_⟩ <;> unfold cutConstantCost
  · have low : σ.Lowers σ.toSlicing (tw 𝔸 R (y ^ factors r).g).obj (π / 8) := ((f.turns small).mono (by linarith [two_le_pi])).above
    have ranks := sum_ranks_le_of (y := y) (m := ⟨m, pos⟩) am.axes J E fun k a n b => by
      simp only [hrank_eq]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => rank_nonneg _) hasSum_rk.summable]
      exact ENNReal.ofReal_le_ofReal (bound k a n b)
    rw [IsAmple.axes_h] at le
    grw [← le_sup_left, ← le_abs_self]
    refine le_trans (b := (scale r).C * (6 * _)) ?_ ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ranks (by norm_num)) (by linarith)).trans_eq (by
      simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add_one]; change _ * (_ * (_ * (_ * (_ * m)))) = _; ring))
    rw [mul_sum, mul_sum]
    exact sum_le_sum fun k _ => by grw [le, rank_slice f.sees low (y := mulBy (y ^ factors r)) fun _ => ObjectProperty.hom_ext _ (comp_times _)]
  have := m.semi.nonneg E
  obtain ⟨q, b, pos, l⟩ := ((eventually_between σ E).and ((eventually_ge_atTop 0).and (J.eventually_all.2 fun k _ => eventually_gt_atTop |k|))).exists
  have mass := mass_quarterKernelsImages σ E (neg_le_self pos)
  rw [σ.mass_iso b.2.loIso, σ.mass_zero (isZero_lo.2 b.1), zero_add] at mass
  grw [← le_sup_right, mul_assoc, ← f.sum_le m mass, mul_sum]
  exact (sum_le_sum_of_subset_of_nonneg (fun k o => mem_Ico.2 ((abs_lt.1 (l k o)).imp_left le_of_lt)) fun _ _ _ => m.semi.nonneg _).trans (sum_le_sum fun k _ => sub m k)

variable (R) in
theorem exists_made : ∃ C ≥ 0, ∀ ⦃h⦄ ⦃y : Form 𝒜⦄ ⦃E : 𝔸.Mod R⦄ ⦃m⦄, 0 ≤ m → IsAmple A h → Dom A h (factors r • y.g) →
    (∀ k ∈ range (factors r), ∀ n ∈ range (reach r + 1), rk y E (n • h + k • y.g) ≤ m) → ∃ s t, Made IsomorphismClass.Ext (s.map ob) (t.map ob) (ob E) ∧
      (∀ N ∈ s, Like A h h N E ∧ Nil y N.obj) ∧ (∀ N ∈ t, Like A h h N E) ∧ tot t (size h) ≤ C * m ∧ ∀ ⦃μ⦄, IsGauge h A μ → tot s μ ≤ C * μ E := by
  refine ⟨cutConstantCost r, cutConstantCost_nonneg, fun h y E m pos am small bound => ?_⟩
  obtain ⟨σ, f⟩ := exists_plain (𝔸' := am.axes) R am
  obtain ⟨⟨k⟩, q, b, pos⟩ := And.intro (nonempty_quarterKernelsImages pos am f small bound) ((eventually_between σ E).and (eventually_ge_atTop 0)).exists
  have z := isZero_lo.2 b.1
  have made := made_lo σ k.ext (neg_le_self pos) (s := 0) (t := {_}) (.bad _)
  rw [zero_add, Multiset.singleton_add, ob_eq_ob_iff_nonempty_iso.2 ⟨b.2.loIso⟩] at made
  exact ⟨_, _, made, Multiset.forall_mem_map_iff.2 fun j _ => ⟨(k.like j).1, nil_iff.2 ⟨_, k.kills j⟩⟩,
    (Multiset.forall_mem_cons (p := (Like A h h · E))).2 ⟨Like.zero z, Multiset.forall_mem_map_iff.2 fun j _ => (k.like j).2⟩, by
      rw [← Multiset.singleton_add, tot_add, tot_one, (isSize_size h).iso z.isoZero, (isSize_size h).zero, zero_add, tot_map]; exact k.small (Ico (-q) q), fun _ m => (tot_map ..).trans_le (k.gauge (Ico (-q) q) m)⟩

omit [NeZero r] in
theorem eventually_dom (g : G) : ∀ᶠ c : ℝ in atTop, IsAmple A (c • 𝔸.h) ∧ Dom A (c • 𝔸.h) g := by
  obtain ⟨⟨a, x⟩, b, y⟩ := And.intro (A.absorbs (-g)) (A.absorbs g)
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop b, eventually_gt_atTop 0] with c p q z
  exact ⟨⟨c, z, by simp⟩, by simpa using A.toAmple.mono x p, A.toAmple.mono y q⟩

include A

theorem nil_of_mem_nullForms (m : w.x ∈ dead M) : Nil w M.obj := by
  obtain ⟨c, ⟨am, d⟩, -, d'⟩ := ((eventually_dom A (factors r • w.g)).and (eventually_dom A 𝔸.h)).exists
  obtain ⟨s, t, made, good, -, small, -⟩ := (exists_made R A).choose_spec.2 (E := M) le_rfl am d (by simp [rk_eq_zero_of_mem_nullForms m])
  have iso {N : 𝔸.Mod R} : Nil w (ob N).out.obj ↔ Nil w N.obj := ⟨(nilClass w).fin.iso (Tests.Cox.outIso N), (nilClass w).fin.iso (Tests.Cox.outIso N).symm⟩
  refine iso.1 (made.mem (Q := fun N => Nil w N.out.obj) (fun _ _ _ => (nilClass w).fin.ext₂) (Multiset.forall_mem_map_iff.2 fun N m => iso.2 (good N m).2) <|
    Multiset.forall_mem_map_iff.2 fun N m => iso.2 <| (nilClass w).fin.zero <| FinPart.isNorm.eq_zero.1 <| (FinPart.norm_nonneg N).antisymm' ?_)
  have z : size (c • 𝔸.h) N = 0 := (size_nonneg ..).antisymm' ((Multiset.single_le_sum (s := t.map (size (c • 𝔸.h))) (Multiset.forall_mem_map_iff.2 fun _ _ => size_nonneg ..) _
    (Multiset.mem_map_of_mem _ m)).trans (small.trans_eq (mul_zero _)))
  simpa [z, size_polar] using Transport.size_le (K := 1) (a := 𝔸.h) am.nef (by rwa [one_smul]) N

open FormsAsCovers.Tests.Mods in
theorem cover {𝓡 : Set (Form 𝒜)} (fin : 𝓡.Finite) {p : 𝔸.Mod R → Prop} (zero : ∀ N, IsZero N → p N)
    (ext : ∀ ⦃X Y Z⦄, IsExt X Y Z → (∀ ρ ∈ 𝓡, Nil ρ X.obj) → (∀ ρ ∈ 𝓡, Nil ρ Y.obj) → (∀ ρ ∈ 𝓡, Nil ρ Z.obj) → p X → p Z → p Y) {ι : Type} [Fintype ι] (y : ι → Form 𝒜)
    (h : ∀ i N, (∀ ρ ∈ 𝓡, Nil ρ N.obj) → Nil (y i) N.obj → p N) : ∀ N, (∀ ρ ∈ 𝓡, Nil ρ N.obj) → Nil (∏ i, y i) N.obj → p N := by
  refine prod_induction y (fun y => ∀ N : 𝔸.Mod R, (∀ ρ ∈ 𝓡, Nil ρ N.obj) → Nil y N.obj → p N) (fun y z a b N q k => ?_)
    (fun N _ k => zero N (FinPart.isZero_iff.2 ((avoids_one _).isZero k))) fun i _ => h i
  simp only [nil_iff] at q k
  choose! m q using q
  obtain ⟨n, k⟩ := k
  let f (i : ℕ) := if i = 0 then y ^ n else z ^ n
  let d i := ∑ j ∈ range i, (f j).g
  obtain ⟨c, ⟨am, -⟩, s, s'⟩ := ((eventually_dom A 0).and <| ((Set.finite_Iic 2).eventually_all.2 fun i _ => (Set.finite_Iic 2).eventually_all.2 fun j _ =>
    eventually_dom A (d j - d i)).and <| fin.eventually_all.2 fun ρ _ => eventually_dom A (ρ ^ m ρ).g).exists
  obtain ⟨σ, plain⟩ := exists_plain (𝔸' := am.axes) R am
  have slight {g} (d : Dom A (c • 𝔸.h) g) : Tests.Mods.Slight σ 1 g := fun _ _ _ x => ((plain.turns d).mono (ε' := π / 8) (by linarith [two_le_pi])).above x
  obtain ⟨c, pieces⟩ : ∃ c, Tests.Pieces _ _ c N := ⟨_, Respects.cut (σ := σ) (K := 1) (Z := (fun ρ => ρ ^ m ρ) '' 𝓡) (y := f) (d := d) (k := 2)
    ⟨fun _ _ => ⟨avoids_one _, avoids_one _⟩, Set.forall_mem_image.2 fun ρ m => slight (s' ρ m).2⟩ (by simp [d, sum_range_succ])
    (fun i j l u => slight (s i (l.trans u) j u).2) N ⟨avoids_one _, Set.forall_mem_image.2 q⟩ (by simpa [prod_range_succ, f, mul_pow] using k)⟩
  clear k q
  refine And.right (a := ∀ ρ ∈ 𝓡, Nil ρ N.obj) ?_
  induction pieces with
  | zero z => exact ⟨fun ρ _ => (nilClass ρ).fin.zero z, zero _ z⟩
  | @of _ N x =>
    have q (ρ) (k : ρ ∈ 𝓡) : Nil ρ N.obj := nil_iff.2 ⟨_, x.1.2 _ ⟨ρ, k, rfl⟩⟩
    obtain ⟨_ | _, -, k⟩ := x.2
    exacts [⟨q, a N q (nil_iff.2 ⟨n, k⟩)⟩, ⟨q, b N q (nil_iff.2 ⟨n, k⟩)⟩]
  | ext t _ _ _ x z => exact have y ρ m := (nilClass ρ).fin.ext₂ t (x.1 ρ m) (z.1 ρ m); ⟨y, ext t x.1 y z.1 x.2 z.2⟩

end FormsAsCovers.Summit.Fibres.Finer
