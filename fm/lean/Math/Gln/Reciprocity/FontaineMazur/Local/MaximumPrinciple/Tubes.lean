import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.CurveCount

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice

namespace FontaineMazurTheory.Local.Principle

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {T : Sites K Λ} {g : Gauge K}
  {𝒱 : Set T.Place} {D : Pt K → ℝ} {B Ψ : Set (Pt K)} {s r τ Δ : ℝ} {S : ℝ → (Pt K → ℝ) → G.Sub} {H : Subgroup (Pt K)}

def tube (g : Gauge K) (H : Subgroup (Pt K)) (ρ : ℝ) (k : K) : Set (Pt K) := {w | ∃ h ∈ H, g.dist (h * ⟨0, k⟩) w < ρ}

theorem tube_mono {ρ : ℝ} (le : ρ ≤ r) (k : K) : tube g H ρ k ⊆ tube g H r k := fun _ ⟨h, mem, lt⟩ => ⟨h, mem, lt.trans_le le⟩

theorem isOpen_mem_tube (ρ : ℝ) (w : Pt K) : IsOpen {k | w ∈ tube g H ρ k} := by
  simp only [tube, mem_setOf_eq]
  rw [setOf_exists]
  exact isOpen_iUnion fun h => isOpen_const.and (isOpen_lt (by fun_prop) continuous_const)

theorem volume_mem_tube (all : ∀ t, ∃ h ∈ H, h.u = t) (ρ : ℝ) (w : Pt K) :
    volume {k | w ∈ tube g H ρ k} = volume {k | 1 ∈ tube g H ρ k} := by
  obtain ⟨a, ha, eq⟩ := all w.u
  have e h k : g.dist (a * h * ⟨0, k * (a.sheet⁻¹ * w.sheet)⟩) w = g.dist (h * ⟨0, k⟩) 1 := by
    rw [← g.dist_mul_left _ 1 a, ← g.dist_mul_right _ (a * 1) ⟨0, a.sheet⁻¹ * w.sheet⟩]
    congr 1 <;> ext <;> simp [mul_assoc, eq]
  rw [← measure_preimage_mul_right volume (a.sheet⁻¹ * w.sheet)]
  exact congrArg _ (Set.ext fun k => ⟨fun ⟨h, mem, lt⟩ => ⟨a⁻¹ * h, mul_mem (inv_mem ha) mem, by rwa [← e, mul_inv_cancel_left]⟩,
    fun ⟨h, mem, lt⟩ => ⟨a * h, mul_mem ha mem, (e h k).trans_lt lt⟩⟩)

open Classical in
variable (g) in
theorem exists_margin (r0 : 0 < r) (τ0 : 0 < τ) : ∃ ϱ > 0, ∀ {H : Subgroup (Pt K)}, (∀ t, ∃ h ∈ H, h.u = t) →
    ∀ {u v : Finset ℕ} {a b : ℕ → ℝ} (x z : ℕ → Pt K), 0 ≤ ∑ j ∈ u, a j → (1 + τ) * ∑ j ∈ u, a j < ∑ l ∈ v, b l →
    ∃ ρ k, ρ + ϱ ≤ r ∧ ∑ j ∈ u with x j ∈ tube g H (ρ + ϱ) k, a j < ∑ l ∈ v with z l ∈ tube g H ρ k, b l := by
  have least : 0 < volume.real {k : K | g.dist ⟨0, k⟩ 1 < r / 2} := ENNReal.toReal_pos
    ((isOpen_lt (by fun_prop) continuous_const).measure_ne_zero _ ⟨1, (g.dist_self 1).trans_lt (half_pos r0)⟩) (measure_ne_top _ _)
  obtain ⟨N, large, N0⟩ := (((tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos τ0 least)).eventually_ge_atTop 1).and
    (eventually_gt_atTop 0)).exists
  refine ⟨r / 2 / N, by positivity, fun {H} all u v a b x z nonneg lt => ?_⟩
  let share (ρ : ℝ) := volume.real {k | 1 ∈ tube g H ρ k}
  obtain ⟨i, hi, thin⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 N0.ne')
    (g := fun _ => τ * volume.real {k : K | g.dist ⟨0, k⟩ 1 < r / 2})
    ((Finset.sum_range_sub (fun i => share (r / 2 + i * (r / 2 / N))) N).trans_le
      (((sub_le_self _ measureReal_nonneg).trans measureReal_le_one).trans (by simpa using large)))
  rw [Nat.cast_succ, add_one_mul, ← add_assoc] at thin
  have inside : r / 2 + i * (r / 2 / N) + r / 2 / N ≤ r := by
    have : (i : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hi
    field_simp; linarith
  have ge : r / 2 ≤ r / 2 + i * (r / 2 / N) := le_add_of_nonneg_right (by positivity)
  generalize r / 2 + i * (r / 2 / N) = ρ at *
  have big : volume.real {k : K | g.dist ⟨0, k⟩ 1 < r / 2} ≤ share ρ :=
    measureReal_mono fun k hk => tube_mono ge k ⟨1, H.one_mem, by simpa using hk⟩
  have mean ρ (u : Finset ℕ) (a : ℕ → ℝ) (x : ℕ → Pt K) : (Integrable fun k => ∑ j ∈ u with x j ∈ tube g H ρ k, a j) ∧
      ∫ k, ∑ j ∈ u with x j ∈ tube g H ρ k, a j = share ρ * ∑ j ∈ u, a j := by
    have e k : ∑ j ∈ u with x j ∈ tube g H ρ k, a j = ∑ j ∈ u, {k | x j ∈ tube g H ρ k}.indicator (fun _ => a j) k :=
      Finset.sum_filter ..
    have m j := (isOpen_mem_tube (g := g) (H := H) ρ (x j)).measurableSet
    have int j (_ : j ∈ u) := (integrable_const (μ := volume) (a j)).indicator (m j)
    simp only [e]
    refine ⟨integrable_finsetSum _ int, ?_⟩
    rw [integral_finsetSum _ int, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_indicator_const _ (m j), Measure.real, volume_mem_tube all]; rfl
  by_contra! none
  have := integral_mono (mean ρ v b z).1 (mean _ u a x).1 fun k => none ρ k inside
  rw [(mean ..).2, (mean ..).2] at this
  grw [big] at thin
  linarith [mul_le_mul_of_nonneg_right thin nonneg, mul_lt_mul_of_pos_left lt (least.trans_le big)]

theorem Source.count (P : Source g B Ψ s r) (hS : HasMeasures T g S) (band : IsBand 𝒱) (hD : g.IsDivisor D) (Δ0 : 0 < Δ)
    (apart : Disjoint (tsupport D) (tsupport P.total))
    (schwarz : ∀ᶠ d in atTop, (S d D).red (Δ • T.depth 𝒱) ≤ (S d P.total).red (Δ • T.depth 𝒱))
    {u : Finset ℕ} (sub : u ⊆ Finset.range P.length) (A : ℝ) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ d in atTop, ∀ᶠ θ in 𝓝[>] 0, ∀ p : Path g A θ D, ∀ t ⊆ Finset.range p.length,
      (∀ j < p.length, ∀ v ∈ 𝒱, ∀ φ ∈ (T.kernel v).support, ∀ l ∈ u, φ * p.point j ∈ tsupport (P.piece l) → j ∈ t) →
      ∀ (Y Y' : ℕ → G.Sub) (V U : G.Sub), (∀ l < P.length, V ≤ G.tensor.left (S d (P.piece l)) ⊔ G.tensor.right (Y l)) →
      ∑ l ∈ u, (∫ w, P.piece l w) * (1 - val (U ⊔ Y l)) ≤ ∑ j ∈ t,
        ((∫ w, (p.divisor (j + 1) - p.divisor j) w) * (covol ((Y' j).red (Δ • T.depth 𝒱)) U / size (Δ • T.depth 𝒱)) +
          d * shortfall G (Δ • T.depth 𝒱) (S d (p.divisor j)) (S d (p.divisor (j + 1))) (Y' j)
            (V ⊓ G.tensor.left (S d (p.divisor j))) / size (Δ • T.depth 𝒱)) + ε := by
  have inside {l w} (h : w ∈ tsupport (if l ∈ u then P.piece l else 0)) : l ∈ u ∧ w ∈ tsupport (P.piece l) := by
    split_ifs at h with mem
    exacts [⟨mem, h⟩, by simp at h]
  let Q : Source g B Ψ s r := ⟨P.length, fun l => if l ∈ u then P.piece l else 0, P.centre, P.nonneg,
    fun l hl => by split_ifs; exacts [P.isDivisor l hl, .zero], fun l hl w => by split_ifs; exacts [P.le l hl w, P.nonneg],
    fun l hl w hw => P.near l hl w (inside hw).2, P.mem, P.one_notMem,
    fun l hl i hi w hw w' hw' => P.apart l hl i hi w (inside hw).2 w' (inside hw').2⟩
  have piece l : Q.piece l = if l ∈ u then P.piece l else 0 := rfl
  have hE := Q.isDivisor_sum le_rfl
  have below : Q.total ≤ P.total := Finset.sum_le_sum fun l hl => by
    rw [piece]; split_ifs
    exacts [le_rfl, (P.isDivisor l (Finset.mem_range.1 hl)).nonneg]
  have depth := smul_depth_pos Δ0 band.depth_pos
  have pos := size_pos depth
  filter_upwards [hS.above hD hE (apart.mono_right (tsupport_mono hE.nonneg below)) A, schwarz, eventually_gt_atTop 0,
    eventually_ge_atTop (∫ w, D w), (finite_Iic P.length).eventually_all.2 fun l _ => eventually_ge_atTop (∫ w, Q.sum l w)]
    with d above schwarz d0 dD dE
  filter_upwards [above (size (Δ • T.depth 𝒱) / d * ε) (by positivity)] with θ above p t ht moves Y Y' V U values
  have upper := above p band (fun j => if j ∈ t then Δ else 0) Δ0.le (fun j hj => by
    split_ifs with mem
    · exact ⟨⟨Δ0.le, le_rfl⟩, .inl rfl⟩
    refine ⟨⟨le_rfl, Δ0.le⟩, .inr fun v hv => (mul_eq_zero_of_right _ (integral_eq_zero_of_ae ?_)).le⟩
    filter_upwards [Measure.support_mem_ae] with φ hφ
    exact image_eq_zero_of_notMem_tsupport (f := Q.total) fun h => (Q.exists_piece h).elim fun l hl =>
      mem (moves j hj v hv φ hφ l (inside hl.2).1 (inside hl.2).2)) Y' V U
  rw [sup_of_le_left (le_sup_of_le_right (G.tensor.red_left_le
    (schwarz.trans (Bundle.Sub.red_mono (hS.anti d0 hE (P.isDivisor_sum le_rfl) below) _))))] at upper
  have count := (sum_le_covol (E := fun l => S d (Q.sum l)) (Y := Y) depth.le (Q.next hS d0) (fun l hl => by
    rw [piece]; split_ifs
    exacts [values l hl, by simp [hS.zero d0]]) U).trans upper
  refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ (count.trans_eq ?_)) (div_pos pos d0)
  · rw [← Finset.sum_subset (s₂ := Finset.range Q.length) sub fun l _ out => by simp [Q.sum_succ, piece, out], Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l mem => ?_
    have hl : l < Q.length := Finset.mem_range.1 (sub mem)
    rw [hS.val d0 (Q.isDivisor_sum hl.le) (dE l hl.le), hS.val d0 (Q.isDivisor_sum hl) (dE _ hl), Q.sum_succ,
      integral_add' (Q.isDivisor_sum hl.le).integrable (Q.isDivisor l hl).integrable, piece, if_pos mem]
    ring
  · rw [← Finset.sum_subset ht fun j _ out => by simp [out, shortfall, relVal], mul_add, Finset.mul_sum]
    refine congrArg (· + _) (Finset.sum_congr rfl fun j mem => ?_)
    rw [hS.val_step d0 hD dD p (Finset.mem_range.1 (ht mem)), if_pos mem]
    field_simp

theorem exists_means {X : Type} {Y Z : Set X} {u t : Finset ℕ} {a b err : ℕ → ℝ} {x z : ℕ → X} (τ0 : 0 < τ) (τ1 : τ ≤ 1 / 10)
    (hb : ∀ l ∈ u, 0 ≤ b l ∧ z l ∈ Z) (ha : ∀ j ∈ t, 0 ≤ a j ∧ 0 ≤ err j) (pos : 0 < ∑ l ∈ u, b l)
    (upper : ∑ j ∈ t, (a j + 2 * (a j * Yᶜ.indicator 1 (x j) + err j)) ≤ (1 + 7 * τ) * ∑ l ∈ u, b l)
    (lower : ∑ l ∈ u, b l ≤ ∑ j ∈ t, a j + τ * ∑ l ∈ u, b l) :
    ∃ m n, IsMean Z m ∧ IsMean (Y ∩ x '' t) n ∧ ∀ f k : X → ℝ, (∀ y, k y ∈ Icc 0 1) →
      ∑ l ∈ u, b l * f (z l) ≤ ∑ j ∈ t, (a j * k (x j) + err j) + τ * ∑ l ∈ u, b l → m f ≤ n k + 12 * τ := by
  classical
  have e : ∑ j ∈ t, a j * Yᶜ.indicator 1 (x j) = ∑ j ∈ t with x j ∉ Y, a j := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ => by by_cases h : x j ∈ Y <;> simp [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, e] at upper
  have split := t.sum_filter_add_sum_filter_not (x · ∈ Y) a
  have err0 := Finset.sum_nonneg fun j hj => (ha j hj).2
  have bad0 : 0 ≤ ∑ j ∈ t with x j ∉ Y, a j := Finset.sum_nonneg fun j hj => (ha j (Finset.mem_filter.1 hj).1).1
  have good : 0 < ∑ j ∈ t with x j ∈ Y, a j := by nlinarith
  have hn := isMean_div (s := Y ∩ x '' t) (x := x) good (fun j hj => by
    rw [Finset.mem_filter] at hj
    exact ⟨(ha j hj.1).1, hj.2, j, hj.1, rfl⟩) rfl
  refine ⟨_, _, isMean_div pos hb rfl, hn, fun f k range le => (div_le_iff₀ pos).2 ?_⟩
  have bad : ∑ j ∈ t with x j ∉ Y, a j * k (x j) ≤ ∑ j ∈ t with x j ∉ Y, a j :=
    Finset.sum_le_sum fun j hj => mul_le_of_le_one_right (ha j (Finset.mem_filter.1 hj).1).1 (range _).2
  have h₁ := mul_le_mul_of_nonneg_left (show ∑ j ∈ t with x j ∈ Y, a j ≤ (1 + 7 * τ) * ∑ l ∈ u, b l by linarith)
    (hn.const_le fun y _ => (range y).1)
  have h₂ := mul_le_mul_of_nonneg_left (hn.le_const fun y _ => (range y).2) (mul_pos τ0 pos).le
  rw [div_mul_cancel₀ _ good.ne'] at h₁
  rw [Finset.sum_add_distrib, ← t.sum_filter_add_sum_filter_not (x · ∈ Y)] at le
  linarith

theorem covol_red_mem {δ : Λ} (hδ : 0 < δ) (Y U : G.Sub) : covol (Y.red δ) U / size δ ∈ Icc 0 1 := by
  have h := isLength_covol U
  have mem := G.tensor.o_lat_mem (Y.red_mem_Icc hδ.le)
  exact ⟨div_nonneg (by simpa [covol_lat_right] using h.nonneg_of_le mem.2) (size_pos hδ).le,
    (div_le_one (size_pos hδ)).2 (by simpa [covol_lat_right] using h.le_size hδ.le mem.1)⟩

theorem Path.sum_integral {A θ : ℝ} (p : Path g A θ D) (Z : Set (Pt K)) :
    ∑ j ∈ Finset.range p.length, ∫ w in Z, (p.divisor (j + 1) - p.divisor j) w = ∫ w in Z, D w := by
  rw [← integral_finsetSum _ fun j hj => (p.isThin j (Finset.mem_range.1 hj)).isDivisor.integrable.restrict]
  simp only [← Finset.sum_apply, Finset.sum_range_sub, p.first, p.last, sub_zero]

def HasLevels (η : Pt K → RealFiltration G.Sub) (δ : Λ) (ω e : ℝ) (B A : Set (Pt K)) : Prop :=
  ∃ m n, IsMean B m ∧ IsMean A n ∧ ∀ U c, (m fun z => 1 - val (U ⊔ (η z).step (c - ω))) ≤
    (n fun y => covol (((η y).step (c + ω)).red δ) U / size δ) + e

theorem HasMeasures.exists_tube (hS : HasMeasures T g S) (r0 : 0 < r) (τ0 : 0 < τ) (τ1 : τ ≤ 1 / 10) : ∀ᶠ ϱ in 𝓝[>] 0,
    ∀ {Ψ} (P : Source g B Ψ s ϱ) {𝒱 : Set T.Place} {H : Subgroup (Pt K)} {Z : Set (Pt K)}, IsBand 𝒱 → g.IsDivisor D → 0 < Δ →
    Disjoint (tsupport D) (tsupport P.total) →
    (∀ᶠ d in atTop, (S d D).red (Δ • T.depth 𝒱) ≤ (S d P.total).red (Δ • T.depth 𝒱)) → (∀ t, ∃ h ∈ H, h.u = t) →
    (∀ v ∈ 𝒱, ∀ φ ∈ (T.kernel v).support, ∀ x ∈ tsupport D, ∀ z ∈ B, g.dist z (φ * x) < ϱ → ∃ h ∈ H, g.dist h φ < ϱ) →
    0 < ∫ w, P.total w → ∫ w, D w ≤ (1 + τ) * ∫ w, P.total w → ∫ w in Zᶜ, D w ≤ τ * ∫ w, P.total w → ∀ A,
    ∀ᶠ d in atTop, ∀ᶠ θ in 𝓝[>] 0, ∀ (p : Path g A θ D) (η : Pt K → RealFiltration G.Sub) (ω : ℝ) (err : ℕ → ℝ),
    ∑ j ∈ Finset.range p.length, err j ≤ τ * ∫ w, P.total w →
    (∀ c, ∃ V, (∀ l < P.length, V ≤ G.tensor.left (S d (P.piece l)) ⊔ G.tensor.right ((η (P.centre l)).step (c - ω))) ∧
      ∀ j, d * shortfall G (Δ • T.depth 𝒱) (S d (p.divisor j)) (S d (p.divisor (j + 1))) ((η (p.point j)).step (c + ω))
        (V ⊓ G.tensor.left (S d (p.divisor j))) / size (Δ • T.depth 𝒱) ≤ err j) →
    ∃ k, HasLevels η (Δ • T.depth 𝒱) ω (12 * τ) (B ∩ tube g H r k) ({x | ∃ w ∈ Z, g.dist x w < r} ∩ tube g H r k) := by
  classical
  obtain ⟨ϱ₀, pos, margin⟩ := exists_margin g r0 τ0
  filter_upwards [Ioc_mem_nhdsGT (half_pos pos)] with ϱ ⟨_, small⟩ Ψ P 𝒱 H Z band hD Δ0 apart schwarz all close E0 degrees bad A
  have depth := smul_depth_pos Δ0 band.depth_pos
  filter_upwards [(eventually_all_finset {u ∈ (Finset.range P.length).powerset | 0 < ∑ l ∈ u, ∫ w, P.piece l w}).2 fun u hu =>
    P.count hS band hD Δ0 apart schwarz (Finset.mem_powerset.1 (Finset.mem_filter.1 hu).1) A (mul_pos τ0 (Finset.mem_filter.1 hu).2),
    eventually_ge_atTop 0] with d count d0
  filter_upwards [(eventually_all_finset _).2 count, Ioc_mem_nhdsGT r0] with θ count ⟨_, θr⟩ p η ω err total sections
  set Y := {x | ∃ w ∈ Z, g.dist x w < r}
  let a j := ∫ w, (p.divisor (j + 1) - p.divisor j) w
  have thin j (hj : j ∈ Finset.range p.length) := p.isThin j (Finset.mem_range.1 hj)
  have a0 j hj : 0 ≤ a j := integral_nonneg (thin j hj).nonneg
  have err0 j : 0 ≤ err j := (sections 0).elim fun _ h =>
    (div_nonneg (mul_nonneg d0 (shortfall_nonneg ..)) (size_pos depth).le).trans (h.2 j)
  have nonneg j (hj : j ∈ Finset.range p.length) : 0 ≤ a j + 2 * (a j * Yᶜ.indicator 1 (p.point j) + err j) := by
    have : (0 : ℝ) ≤ Yᶜ.indicator 1 (p.point j) := indicator_nonneg (by simp) _
    linarith [a0 j hj, err0 j, mul_nonneg (a0 j hj) this]
  obtain ⟨ρ, k, inside, lt⟩ := margin all (v := Finset.range P.length) (b := fun l => (1 + 7 * τ) * ∫ w, P.piece l w) p.point P.centre
    (Finset.sum_nonneg nonneg) (by
      have h₁ : ∑ j ∈ Finset.range p.length, a j = ∫ w, D w := by simpa only [Measure.restrict_univ] using p.sum_integral univ
      have h₂ : ∑ j ∈ Finset.range p.length, a j * Yᶜ.indicator 1 (p.point j) ≤ ∫ w in Zᶜ, D w := by
        refine (Finset.sum_le_sum fun j hj => ?_).trans (p.sum_integral _).le
        by_cases h : p.point j ∈ Yᶜ
        · rw [indicator_of_mem h, Pi.one_apply, mul_one, setIntegral_eq_integral_of_forall_compl_eq_zero (s := Zᶜ) fun w hw =>
            by_contra fun ne => h ⟨w, not_not.1 hw, lt_of_lt_of_le ((thin j hj).support_subset ne) θr⟩]
        · rw [indicator_of_notMem h, mul_zero]; exact integral_nonneg (thin j hj).nonneg
      grw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, h₁, h₂, total, bad, degrees, ← P.integral_total]
      nlinarith [mul_pos τ0 E0])
  rw [← Finset.mul_sum] at lt
  have W0 := pos_of_mul_pos_right ((Finset.sum_nonneg fun j hj => nonneg j (Finset.mem_filter.1 hj).1).trans_lt lt) (by positivity)
  replace count := count _ (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), W0⟩) p
    {j ∈ Finset.range p.length | p.point j ∈ tube g H (ρ + ϱ₀) k} (Finset.filter_subset _ _) fun j hj v hv φ hφ l hl mem => by
      rw [Finset.mem_filter, Finset.mem_range] at hl ⊢
      obtain ⟨hl, h, hh, d₁⟩ := hl
      have d₂ := P.near l hl _ mem
      obtain ⟨h', hh', d₃⟩ := close v hv φ hφ _ (p.point_mem j hj) _ (P.mem l hl) d₂
      refine ⟨hj, h'⁻¹ * h, mul_mem (inv_mem hh') hh, ?_⟩
      grw [mul_assoc, ← inv_mul_cancel_left φ (p.point j), dist_mul_le, dist_inv, g.dist_triangle (h * _) (P.centre l)]
      linarith
  obtain ⟨m, n, hm, hn, means⟩ := exists_means (Z := B ∩ tube g H r k) (z := P.centre) τ0 τ1 (fun l hl => by
      rw [Finset.mem_filter, Finset.mem_range] at hl
      exact ⟨integral_nonneg (P.isDivisor l hl.1).nonneg, P.mem l hl.1, tube_mono (by linarith) k hl.2⟩)
    (fun j hj => ⟨a0 j (Finset.mem_filter.1 hj).1, err0 j⟩) W0 lt.le (by
      refine le_trans (by simp) ((count (fun _ => ⊥) (fun _ => ⊥) ⊥ ⊥ fun _ _ => bot_le).trans
        (add_le_add (Finset.sum_le_sum fun j hj => ?_) le_rfl))
      rw [shortfall, relVal_eq_zero_iff.2 (by simp), mul_zero, zero_div, add_zero]
      exact mul_le_of_le_one_right (a0 j (Finset.mem_filter.1 hj).1) (covol_red_mem depth _ _).2)
  refine ⟨k, m, n, hm, hn.map id ?_, fun U c => means _ _ (fun _ => covol_red_mem depth _ _) ?_⟩
  · rintro - ⟨mem, j, hj, rfl⟩
    exact ⟨mem, tube_mono inside k (Finset.mem_filter.1 hj).2⟩
  obtain ⟨V, values, short⟩ := sections c
  exact (count _ _ V U values).trans (add_le_add (Finset.sum_le_sum fun j _ => add_le_add le_rfl (short j)) le_rfl)

end FontaineMazurTheory.Local.Principle
