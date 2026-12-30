import Gln.GaussianModel.SteinbergForms.Cycles.Graphs.ComponentSeries
import Gln.GaussianModel.SteinbergForms.Cycles.Graphs.IdentityTheorem

namespace SteinbergForms.Lam.Graphs
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ Bop)
open scoped NNReal Pointwise
open Finset
open SteinbergRankThree.Picard (IsTimes IsNet Line)
open Minors (canonicalPowerProduct₂ PiLine spare isMetric_spare)

noncomputable section

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V E : Type}

def pull (e : Edge V) (γ : V → Γ) (δ : D'ˣ) : D'ˣ := (γ e.tip).1⁻¹ * δ * (e.start.elim γ 1 : Γ)

theorem dist_pull (e : Edge V) (γ δ) : e.dist (pull e γ δ) = fun j z => e.dist δ j (γ • z) := funext₂ fun j z => by
  rw [Edge.dist, ← gap_smul (unitMat (γ e.tip).1 j)]; unfold Edge.dist Edge.base pull
  cases e.start <;> simp [smul_eq_unitMat, mul_smul]

theorem addr_pull (e : Edge V) (γ δ g) : e.addr (pull e γ δ) g = e.addr δ (γ • g) := by
  unfold Edge.addr pull; cases e.start <;> simp [shift, smul_G, mul_assoc]

variable [Fintype V] {L : Label K (V → Hs₂) (V → Γ) (V → LeafGroup)} {j j' : Cocycle σ (V → Hs₂) (V → Γ)} {s : L.Fun} {Y : Set (V → LeafGroup)} {t : Width} {δ δ₀ : D'ˣ}
  {Ψ q f : σ → (V → LeafGroup) → (V → Hs₂) → Cl} {μ : PiLine V} {u η : ℝ} {w : V → Width} {p : Fin 2 → ℕ} {A : V → Fin 2 → ℕ} {ψ : Cell 𝔾}

theorem only_act (y : MeasurableSet Y) (γ s) : L.only Y (L.act j γ s) = L.act j γ (L.only (γ⁻¹ • Y) s) := by
  rw [Label.act_only γ (L.measurable_smul y _), smul_inv_smul]

theorem act_mem_box {e : Edge V} {γ} (m : s ∈ L.boxIdeal (e.dist (pull e γ δ)) t) : L.act j γ s ∈ L.boxIdeal (e.dist δ) t := by
  rw [dist_pull] at m
  exact (iSup_le fun k _ l => vanishTo_le_boxIdeal _ _ k (act_mem_vanishTo j γ (by simp) l) : _ ≤ (L.boxIdeal (e.dist δ) t).comap (L.act j γ)) m

theorem Seed.decays {e U} (h : Seed L e U p A μ u δ Ψ q) (o : 0 < u) (same : j'.Same (bundle w * μ.cocycle u)) (m : s ∈ tame w A u L.toCuts) :
    L.Decays j' (L.times Ψ s) := by
  obtain ⟨⟨c, l⟩, B, b⟩ := And.intro (mem_span_le.1 m) h.decay
  have W := (IsMetric.size c).1.mul ((isMetric_spare (σ := σ) w).1.mul (μ.isNef u).1)
  refine Label.decays_of_le (h.isTimes.le_times l ((IsMetric.size c).1.mul (isNef_grown w A u).1) fun R g => Eventually.mono (b R g) fun i b z r => ?_)
    (((((keeps_bundle w).mul (μ.keeps_weight u)).same same.symm).mul_left (.const (size c ·))).decays_of_ratio W
      (W.mul ((IsWeight.of_bounded fun _ => ⟨B, fun z _ => div_le_self zero_le (one_le_height z)⟩).power (.expo u))) fun t => ?_)
  · have : B / height z = B / (tower A z * height z) * tower A z := by have := one_pos.trans_le (one_le_tower A z); field_simp
    grw [b z r, this]; simp only [grown, Line.weight, mul_pow]; exact le_of_eq (by ring)
  obtain ⟨η, p, small⟩ := exists_pos_pow_exponent_le_size (σ := σ) o t
  refine (pow_unbounded_of_one_lt (B / η) one_lt_ell).imp fun R l _ => small.mono fun i small g z n => ?_
  grw [← small, mul_comm]; gcongr
  exact (div_le_comm₀ p (height_pos z)).1 (l.le.trans (le_of_not_ge (mt mem_region_iff_height.2 n.2)))

variable [DecidableEq V]

theorem isClosed_box {e : Edge V} (n : e.start ≠ .inl e.tip) (y : MeasurableSet Y) (δ t) : IsClosed ((L.boxIdeal (e.dist δ) t).comap (L.only Y) : Set L.Fun) := by
  rw [(Diag.isBox n δ).comap_eq y]; exact isClosed_eq ((continuous_only Y).comp (Jets.continuous_app ((Diag.isBox n δ).isOper ..))) continuous_const

theorem Seed.extend {e} (h : Seed L e ψ.supp p A μ u δ₀ Ψ q) (n : e.start ≠ .inl e.tip) (o : 0 < u) (pos : ∀ j, 0 < p j) (peak : ∀ j, 2 * ψ.peak j ≤ p j * u)
    (same : j'.Same (bundle w * μ.cocycle u)) {x} (m : x ∈ tame w A u L.toCuts) (y : MeasurableSet Y) (mem : ∀ g ∈ Y, (e.addr δ g, t) ∈ ψ)
    (k : ∀ γ, pull e γ δ = δ₀ → L.only Y (L.act (bundle w) γ x - L.only (γ • L.window) s) ∈ L.boxIdeal (e.dist δ) t) :
    L.only Y (L.series j' (L.times Ψ x) - L.times q s) ∈ L.boxIdeal (e.dist δ) t := by
  obtain rfl | ⟨g₀, y₀⟩ := Y.eq_empty_or_nonempty; simp
  refine h.series_sub same (h.decays o same m) (isClosed_box n y δ t) fun γ => ?_
  have fn := isTimes_orb (μ := μ) (w := u) h.isTimes γ
  rw [Submodule.mem_comap, only_times fn y]
  by_cases eq : pull e γ δ = δ₀; exact times_mem_box fn (k γ eq)
  generalize L.act _ γ x - _ = x
  obtain ⟨b, l⟩ := exists_le (only_univ_cut y x)
  have p₀ (j) : (0 : ℝ) < p j := mod_cast pos j
  have lt (j) : t j / p j < u / 2 := (div_lt_iff₀ (p₀ j)).2 (by linarith [peak j, Cell.lt_peak (mem _ y₀) j])
  refine (vanishTo_sup (t := fun j => t j / p j) (fun j => (e.isIdeal δ j).pow (p j)) o.le (by rw [Fin.sum_univ_two]; linarith [lt 0, lt 1])).trans
    (iSup_mono fun j => by rw [vanishTo_pow, mul_div_cancel₀ _ (p₀ j).ne']) ⟨_, (isMetric_stair b).1.mul (μ.isNef u).1, ?_⟩
  classical
  rw [← Y.inter_self, ← only_only y y]
  refine fn.le_times (ρ := fun i g z => if g ∈ Y then stair b i g z else 0) (l.only y fun _ => .of_forall (by simp +contextual))
    (.ite y (isMetric_stair b).1 (.const 0)) fun R g => ?_
  by_cases m : g ∈ Y; swap; · simp [m]
  obtain ⟨R', maps⟩ := exists_region_smul (V → Hs₂) γ⁻¹ R
  filter_upwards [h.vanish R' (γ⁻¹ • g) _ eq (by rw [addr_pull, smul_inv_smul]; exact Cell.mem_supp (mem g m))] with i l z r
  replace l := l _ (maps z r)
  simp only [dist_pull, smul_inv_smul, mul_comm (μ.ω _ _)] at l
  grw [orb, μ.factor_le l]; simp only [m, ite_true, Line.weight]; exact le_of_eq (by ring)

variable (L) in
def square (e : Edge V) (δ : D'ˣ) (η : ℝ) (a b : ℕ) : L.End := letI T (a b : ℕ) := jets L.toCuts e δ ![a * η, b * η]
  T (a + 1) (b + 1) - T a (b + 1) - (T (a + 1) b - T a b)

variable (L) in
def stairs (e : Edge V) (δ : D'ˣ) (ψ : Cell 𝔾) (η : ℝ) (n : ℕ) : L.End :=
  ∑ a ∈ range n, ∑ b ∈ range n, L.only {g | (e.addr δ g, ![(a + 1 : ℕ) * η, (b + 1 : ℕ) * η]) ∈ ψ} * square L e δ η a b

omit [DecidableEq V] in
theorem measurable_holds (e : Edge V) (δ) (ψ : Cell 𝔾) (t) : MeasurableSet {g | (e.addr δ g, t) ∈ ψ} :=
  (ψ.isOpen.preimage ((e.continuous_addr δ).prodMk continuous_const)).measurableSet

theorem stairs_mem {e : Edge V} (o : 0 < η) {I : L.Sub} (h : ∀ t c, t ≤ c → c ≤ ψ.peak → L.only {g | (e.addr δ g, c) ∈ ψ} (jets L.toCuts e δ t s) ∈ I) (n) :
    stairs L e δ ψ η n s ∈ I := by
  simp only [stairs, square, LinearMap.sum_apply, Module.End.mul_apply, LinearMap.sub_apply, map_sub]
  refine sum_mem fun a _ => sum_mem fun b _ => ?_
  obtain k | ⟨g, m⟩ := {g | (e.addr δ g, ![(a + 1 : ℕ) * η, (b + 1 : ℕ) * η]) ∈ ψ}.eq_empty_or_nonempty; · rw [k]; simp
  refine sub_mem (sub_mem ?_ ?_) (sub_mem ?_ ?_) <;> exact h _ _ (by simp [Pi.le_def, Fin.forall_fin_two, o]) (Cell.le_peak m)

theorem stairs_sub {e : Edge V} (ne : e.start ≠ .inl e.tip) (o : 0 < η) {n : ℕ} (big : ∀ j, ψ.peak j ≤ n * η) (eq : L.only .univ s = s) (y : MeasurableSet Y)
    (mem : ∀ g ∈ Y, (e.addr δ g, t) ∈ ψ.lower η) : L.only Y (stairs L e δ ψ η n s - s) ∈ L.boxIdeal (e.dist δ) t := by
  obtain rfl | ⟨g₀, y₀⟩ := Y.eq_empty_or_nonempty; simp
  have box := Diag.isBox ne δ
  have ax := e.isAxis ne δ
  have zero {t : Width} (j) (z : t j = 0) : jets L.toCuts e δ t s = 0 := box.app_eq_zero (vanishTo_le_boxIdeal _ _ j (mem_vanishTo_of_nonpos z.le eq)) 0
  have all : ∑ a ∈ range n, ∑ b ∈ range n, square L e δ η a b s = jets L.toCuts e δ ![n * η, n * η] s := by
    simp only [square, LinearMap.sub_apply, fun a : ℕ => sum_range_sub fun b => jets L.toCuts e δ ![(a + 1 : ℕ) * η, b * η] s - jets L.toCuts e δ ![a * η, b * η] s]
    simp only [Nat.cast_zero, zero_mul, zero (t := ![_, 0]) 1 rfl, sub_zero, sum_range_sub fun a => jets L.toCuts e δ ![a * η, n * η] s, zero (t := ![0, _]) 0 rfl]
  have diff {x} (j a) (eq : L.only .univ x = x) (l : t j ≤ a) := vanishTo_anti (by simp) l ((ax j).sub_along_mem eq a)
  have step {x} (j) (a : ℕ) (eq : L.only .univ x = x) (l : t j ≤ a * η) := sub_mem (diff j _ eq l) (diff j ((a + 1 : ℕ) * η) eq (l.trans (by gcongr; simp)))
  simp only [sub_sub_sub_cancel_left] at step
  rw [← sub_sub_sub_cancel_right _ _ (jets L.toCuts e δ ![n * η, n * η] s), map_sub]
  refine sub_mem ?_ (only_mem_boxIdeal y ?_)
  · simp only [← all, stairs, LinearMap.sum_apply, ← sum_sub_distrib, map_sum, map_sub, Module.End.mul_apply]
    refine sum_mem fun a _ => sum_mem fun b _ => ?_
    by_cases! l : t 0 ≤ a * η ∨ t 1 ≤ b * η
    · suffices square L e δ η a b s ∈ _ from sub_mem (only_mem_boxIdeal y (only_mem_boxIdeal (measurable_holds ..) this)) (only_mem_boxIdeal y this)
      simp only [square, LinearMap.sub_apply, jets, box.app_eq, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, ← map_sub]
      obtain l | l := l
      · have := (ax 1).along_mem_vanishTo (step 0 a eq l) (by simp) (box.indep (by decide))
        exact vanishTo_le_boxIdeal _ _ 0 (sub_mem (this _) (this _))
      · exact vanishTo_le_boxIdeal _ _ 1 (step 1 b (by simp only [map_sub, (ax 0).only_along, eq]) l)
    rw [only_only y (measurable_holds ..), Set.inter_eq_left.2 fun g m => ?_, sub_self]; exact zero_mem _
    exact Cell.mem_of_le (mem g m).2 (fun j => by fin_cases j <;> simp <;> positivity) fun j => by fin_cases j <;> simp [o.le] <;> linarith
  have le (j) : t j ≤ n * η := (Cell.le_peak (ψ.lower_le_self η (mem _ y₀)) j).trans (big j)
  rw [box.app_eq, ← sub_add_sub_cancel _ ((e.slot 0).along L.toCuts (e.base δ · 0) (n * η) s)]
  exact add_mem (vanishTo_le_boxIdeal _ _ 0 (diff 0 _ eq (le 0))) (vanishTo_le_boxIdeal _ _ 1 (diff 1 _ (by rw [(ax 0).only_along, eq]) (le 1)))

variable [Fintype E] {e : E → Edge V} {α : E → Cell 𝔾}

theorem series_mem_jointKer (h : IsForest e) (m : s ∈ jointKer L.toCuts e (α ·)) : L.series j s ∈ jointKer L.toCuts e (α ·) := mem_jointKer.2 fun δ t Z z k => by
  refine tsum_mem (s := (⨆ k, L.boxIdeal ((e k).dist (δ k)) (t k)).comap (L.only Z)) ((isClosed_boxes h δ t).preimage (continuous_only Z)) fun γ => ?_
  rw [Submodule.mem_comap, only_act z, ← Submodule.mem_comap]
  refine (iSup_le fun k _ l => ?_ : _ ≤ Submodule.comap _ _) (mem_jointKer.1 m (fun k => pull (e k) γ (δ k)) t _
    (L.measurable_smul z γ⁻¹) fun g m x => addr_pull (e x) .. ▸ k _ (Set.mem_inv_smul_set_iff.1 m) x)
  exact Submodule.mem_iSup_of_mem k (act_mem_box l)

omit [Fintype E] in
theorem jets_mem_jointKer (h : IsForest e) {k c} (leaf : ∀ x, (e x).start ≠ .inl (e k).tip) (l : t ≤ c) (m : s ∈ jointKer L.toCuts e (α ·)) :
    L.only {g | ((e k).addr δ g, c) ∈ α k} (jets L.toCuts (e k) δ t s) ∈ jointKer L.toCuts (fun x : {x // x ≠ k} => e x) (α ·) := mem_jointKer.2 fun ε a Z z mem => by
  classical
  have box := Diag.isBox (h.ne k) δ
  rw [only_only z (measurable_holds ..), only_app _ (box.isOper ..), ← Submodule.mem_comap]
  refine (iSup_le fun x s m => ?_ : _ ≤ Submodule.comap _ _) (mem_jointKer.1 m (fun x => if n : x = k then δ else ε ⟨x, n⟩) (fun x => if n : x = k then c else a ⟨x, n⟩) _
    (z.inter (measurable_holds ..)) fun g m x => by split_ifs with n; exacts [n ▸ m.2, mem g m.1 ⟨x, n⟩])
  split_ifs at m with n
  · subst n; rw [Submodule.mem_comap, box.app_eq_zero (boxIdeal_anti (by simp) l m)]; exact zero_mem _
  · exact Submodule.mem_iSup_of_mem ⟨x, n⟩ (box.app_mem m (by simp) (fun _ _ => (e k).dist_slot _ (leaf x) (absurd · (h.injective.ne n)) _) _ _)

omit [DecidableEq V] in
theorem series_times (h : IsTimes f) {j₀ : Cocycle σ _ (V → Γ)} (same : j'.Same (j * j₀))
    (null : ∀ γ g, IsNull fun i z => f i g z - j₀ γ i z * f i (γ⁻¹ • g) (γ⁻¹ • z)) (d : L.Decays j s) : L.series j' (L.times f s) = L.times f (L.series j s) := by
  refine .trans (tsum_congr fun γ => h.act_times (fun g R t => ?_) s) (d.hasSum.map _ h.continuous_times).tsum_eq
  obtain ⟨c, l⟩ := (j.isMult γ).le R
  filter_upwards [l, null γ g R (t - c), same γ] with i a b e z r
  rw [show j' γ i z = j γ i z * j₀ γ i z from congrFun e z]
  grw [mul_assoc, ← mul_sub, nnnorm_mul, a z r, b z r, ← size_add, add_sub_cancel]

def liftCostConstant : ℕ := 4 * (peakDeg m * (4 * (m + 3) + graphTwist) + graphTwist) + 1

variable (L) in
theorem Roomy.exists_lift (h : Roomy w e α) {k a b} (ends : e k = ⟨.inl a, b⟩) (leaf : ∀ k, (e k).start ≠ .inl b) {κ : ℝ} (κ₀ : 0 < κ) :
    ∃ (n : V → Fin 2 → ℕ) (u : ℝ) (l : ℕ) (q : Fin l → σ → _), 0 < u ∧ IsNet (canonicalPowerProduct₂ V n).1 u q ∧
      (∀ v j, n v j * u ≤ if v = a ∨ v = b then liftCostConstant * w b j else κ) ∧ ∀ c, ∀ η > 0, ∃ Φ : ∀ w', L.sections (bundle w') →ₗ[(Bop K)ᵐᵒᵖ] L.Fun,
        ∀ w' ≥ w, w' b = w b → ∀ s, Φ w' s ∈ L.sections (bundle (w' + fun a j => n a j * u)) ∧
          Φ w' s - L.times (q c) s ∈ (e k).ker L.toCuts (SetLike.coe ((α k).lower η)) ∧
          (s.1 ∈ jointKer L.toCuts e (α ·) → Φ w' s ∈ jointKer L.toCuts (fun x : {x // x ≠ k} => e x) (α ·)) ∧
          ∀ v ≥ 0, ∀ f t, IsTimes f → (∀ γ g, IsNull fun i z => f i g z - bundle v γ i z * f i (γ⁻¹ • g) (γ⁻¹ • z)) →
            (∀ i g z y, f i g (update z b y) = f i g z) → v b = 0 → Subtype.val t = L.times f s → Φ (w' + v) t = L.times f (Φ w' s) := by
  classical
  have start : (e k).start = .inl a := by rw [ends]
  obtain rfl : (e k).tip = b := by rw [ends]
  have ne := h.forest.ne k
  have w₀ := h.pos (e k).tip
  obtain ⟨u, o, small⟩ := (eventually_all.2 fun j =>
    ((continuous_const_mul (3 * peakDeg m + 1 : ℝ)).tendsto' 0 0 (by simp)).eventually_le_const (lt_min κ₀ (w₀ j))).exists_gt
  obtain ⟨p, pos, lo, hi⟩ := exists_round (fun _ : Unit => w (e k).tip) (fun _ j => (w₀ j).le) o
  have peak (j) : 2 * (α k).peak j ≤ p () j * u := by
    refine le_trans ?_ ((h.lt _ j).le.trans (lo () j))
    have := (α k).peak_nonneg j
    grw [← single_le_sum (fun k _ => mul_nonneg (Nat.cast_nonneg _) ((α k).peak_nonneg j)) (mem_univ k), ← mul_assoc]; gcongr
    exact mod_cast Nat.mul_le_mul (show 2 ≤ unitThicknessEdgeWidthCost by unfold unitThicknessEdgeWidthCost graphTwist; omega) (show 1 ≤ _ by simp [Edge.deg])
  obtain ⟨l, q, net, seed⟩ := exists_seeds L (degrees (e k) (p ())) start (pos ()) o ne (α k).isCompact_supp (h.sparse k)
  refine ⟨_, u, l, q, o, net, fun v j => ?_, fun c η η₀ => ?_⟩
  · have ⟨x, y⟩ := le_min_iff.1 (small j)
    refine le_trans (le_of_eq (b := (peakDeg m * (4 * (m + 3) + graphTwist) + graphTwist : ℝ) * ((e k).deg v * (p () j * u)) + (3 * peakDeg m + 1) * u)
      (by simp [twists, degrees]; ring)) ?_
    split_ifs with n
    · have : u ≤ w (e k).tip j := (le_mul_of_one_le_left o.le (by simp)).trans y
      grw [y, show (e k).deg v ≤ 2 by simp only [Edge.deg, start, Sum.elim_inl]; split_ifs <;> simp, hi, this]; simp only [liftCostConstant]; push_cast; linarith
    · simpa [Edge.deg, start, Ne.symm (not_or.1 n).1, Ne.symm (not_or.1 n).2] using x
  obtain ⟨δ, Ψ, seed⟩ := seed c
  generalize peakDeg m • (2 • (degrees (e k) (p ()) + 1) + twists (e k) (p ())) + twists (e k) (p ()) = n at *
  obtain ⟨N, big⟩ := (eventually_all.2 fun j => (tendsto_natCast_atTop_atTop.atTop_mul_const η₀).eventually_ge_atTop ((α k).peak j)).exists
  let T := stairs L (e k) δ (α k) η N
  have same {w'} (l : w ≤ w') := bundle_canons (σ := σ) (h.nonneg.trans l) n o.le
  have tame {w' s} (eq : w' (e k).tip = w (e k).tip) (m : s ∈ L.sections (bundle w')) : T s ∈ tame w' (degrees (e k) (p ())) u L.toCuts :=
    stairs_mem η₀ (fun t c x y => jets_mem_tame start ne (eq ▸ lo ()) (fun j => by linarith [x j, y j, peak j, (α k).peak_nonneg j]) m (measurable_holds ..)) N
  have this (w') : ∃ Φ : L.sections (bundle w') →ₗ[(Bop K)ᵐᵒᵖ] L.Fun, w ≤ w' ∧ w' (e k).tip = w (e k).tip →
      ∀ s, Φ s = L.series (bundle (w' + fun a j => n a j * u)) (L.times Ψ (T s)) := by
    refine (_root_.em _).elim (fun k => ?_) fun n => ⟨0, (absurd · n)⟩
    have d (s : L.sections (bundle w')) := seed.decays o (same k.1) (tame k.2 s.2)
    exact ⟨⟨⟨fun s => L.series (bundle (w' + fun a j => n a j * u)) (L.times Ψ (T s)), fun s t => by simpa using (d s).series_add (d t)⟩,
      fun c s => by simpa using (d s).series_smul c⟩, fun _ _ => rfl⟩
  choose Φ spec using this
  refine ⟨Φ, fun w' l eq s => ?_⟩
  rw [spec w' ⟨l, eq⟩]
  have ⟨one, inv⟩ := Label.mem_sections.1 s.2
  refine ⟨L.series_mem _, Edge.mem_ker.2 fun ε t Y y mem => seed.extend ne o (pos ()) peak (same l) (tame eq s.2) y (fun g m => (α k).lower_le_self η (mem g m)) ?_,
    fun m => ?_, fun v v₀ f t fn null off z val => ?_⟩
  · rintro γ rfl
    rw [← inv, ← map_sub, only_act y]
    exact act_mem_box (stairs_sub ne η₀ big one (L.measurable_smul y _) fun g m => addr_pull (e k) .. ▸ mem _ (Set.mem_inv_smul_set_iff.1 m))
  · have f : IsForest fun x : {x // x ≠ k} => e x := ⟨h.forest.1.comp Subtype.val_injective, h.forest.2.imp fun _ h _ => h _⟩
    exact series_mem_jointKer f (times_mem_jointKer seed.isTimes f (stairs_mem η₀ (fun t c l _ => jets_mem_jointKer h.forest leaf l m) N))
  rw [spec _ ⟨le_add_of_le_of_nonneg l v₀, by simp [z, eq]⟩, val, show T (L.times f s) = L.times f (T s) by
    simp only [T, stairs, square, LinearMap.sum_apply, Module.End.mul_apply, LinearMap.sub_apply, map_sub, map_sum, jets_times ne fn off,
      only_times fn (measurable_holds ..)], ← Module.End.mul_apply, seed.isTimes.commute_times fn, add_right_comm]
  exact series_times fn (bundle_add (add_nonneg (h.nonneg.trans l) fun _ _ => by dsimp; positivity) v₀) null (seed.decays o (same l) (tame eq s.2))

end

end SteinbergForms.Lam.Graphs
