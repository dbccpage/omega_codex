import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.Tubes
import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.OnePoint

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice

namespace FontaineMazurTheory.Local.Principle

open Bundle

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {T : Sites K Λ} {g : Gauge K}
  {𝒱 : Set T.Place} {D : Pt K → ℝ} {B : Set (Pt K)} {s r τ Δ ε : ℝ} {S : ℝ → (Pt K → ℝ) → G.Sub} {K₀ : Subgroup K}
  {Q Q' : Set T.Place → Prop}

def MostPlaces (𝒱 : Set T.Place) (ε : ℝ) (Q : Set T.Place → Prop) : Prop :=
  ∃ (ι : Type) (u : Finset ι) (B : ι → Set T.Place), (u : Set ι).PairwiseDisjoint B ∧
    (∀ i ∈ u, IsBand (B i) ∧ B i ⊆ 𝒱 ∧ Q (B i)) ∧ volume.real 𝒱 ≤ ∑ i ∈ u, volume.real (B i) + ε

theorem MostPlaces.mono (h : MostPlaces 𝒱 ε Q) (le : ∀ 𝒲 ⊆ 𝒱, IsBand 𝒲 → Q 𝒲 → Q' 𝒲) : MostPlaces 𝒱 ε Q' :=
  let ⟨ι, u, B, apart, each, total⟩ := h
  ⟨ι, u, B, apart, fun i hi => let ⟨band, sub, q⟩ := each i hi; ⟨band, sub, le _ sub band q⟩, total⟩

def IsAdditive (F : Set T.Place → ℝ) : Prop :=
  ∀ {𝒲 U}, MeasurableSet 𝒲 → volume 𝒲 ≠ ⊤ → MeasurableSet U → F 𝒲 = F (𝒲 ∩ U) + F (𝒲 \ U)

theorem isAdditive_volume : IsAdditive (T := T) volume.real := fun _ fin mU => (measureReal_inter_add_diff mU fin).symm

theorem IsAdditive.sum {F : Set T.Place → ℝ} (h : IsAdditive F) (band : IsBand 𝒱) {ι : Type} {u : Finset ι} {B : ι → Set T.Place}
    (apart : (u : Set ι).PairwiseDisjoint B) (each : ∀ i ∈ u, MeasurableSet (B i) ∧ B i ⊆ 𝒱) :
    F 𝒱 = ∑ i ∈ u, F (B i) + F (𝒱 \ ⋃ i ∈ u, B i) := by
  classical
  induction u using Finset.induction with
  | empty => simp
  | insert i u out ih =>
    rw [Finset.forall_mem_insert] at each
    rw [Finset.coe_insert, pairwiseDisjoint_insert_of_notMem (by simpa)] at apart
    rw [ih apart.1 each.2, h (band.measurable.diff (u.measurableSet_biUnion fun j hj => (each.2 j hj).1))
      (measure_ne_top_of_subset diff_subset band.ne_top) each.1.1,
      inter_eq_right.2 (subset_diff.2 ⟨each.1.2, by simpa using apart.2⟩), Finset.sum_insert out, Finset.set_biUnion_insert,
      diff_diff, union_comm]
    ring

theorem MostPlaces.le {F : Set T.Place → ℝ} {a b : ℝ} (h : MostPlaces 𝒱 ε fun 𝒲 => a * volume.real 𝒲 ≤ F 𝒲) (band : IsBand 𝒱)
    (add : IsAdditive F) (b0 : 0 ≤ b) (all : ∀ 𝒲 ⊆ 𝒱, MeasurableSet 𝒲 → (a - b) * volume.real 𝒲 ≤ F 𝒲) :
    a * volume.real 𝒱 - b * ε ≤ F 𝒱 := by
  obtain ⟨ι, u, B, apart, each, total⟩ := h
  have parts i hi := And.intro (each i hi).1.measurable (each i hi).2.1
  rw [IsAdditive.sum isAdditive_volume band apart parts] at total ⊢
  rw [add.sum band apart parts, mul_add, Finset.mul_sum]
  linarith [Finset.sum_le_sum fun i hi => (each i hi).2.2, mul_le_mul_of_nonneg_left (le_of_add_le_add_left total) b0,
    all _ diff_subset (band.measurable.diff (u.measurableSet_biUnion fun i hi => (parts i hi).1))]

theorem shortfall_add {δ δ' : Λ} (h : δ ⊓ δ' = 0) (X X' Y V : G.Sub) :
    shortfall G (δ + δ') X X' Y V = shortfall G δ X X' Y V + shortfall G δ' X X' Y V := by
  suffices ∃ M N : G.Lat, ∀ η ≤ δ ⊔ δ', shortfall G η X X' Y V = val (M ⊔ (-η +ᵥ G.o)) - val (N ⊔ (-η +ᵥ G.o)) by
    obtain ⟨M, N, e⟩ := this
    have zero : shortfall G (δ ⊓ δ') X X' Y V = 0 := by simp [h, shortfall, relVal]
    rw [e _ inf_le_sup, neg_inf] at zero
    rw [← inf_add_sup δ δ', h, zero_add, e _ le_rfl, e _ le_sup_left, e _ le_sup_right, neg_sup]
    linarith [M.val_sup_vadd_modular G.o (-δ) (-δ'), N.val_sup_vadd_modular G.o (-δ) (-δ')]
  refine ⟨(G.tensor.left X ⊓ G.tensor.right Y).red (δ ⊔ δ') ⊔ (V.red (δ ⊔ δ') ⊔ (G.tensor.left X').red (δ ⊔ δ')),
    V.red (δ ⊔ δ') ⊔ (G.tensor.left X').red (δ ⊔ δ'), fun η le => ?_⟩
  simp only [shortfall, relVal_eq_val_sup_sub, ← Sub.red_sup_vadd le, ← sup_sup_distrib_right]

def onSheets (K₀ : Subgroup K) : Subgroup (Pt K) := K₀.comap (MonoidHom.mk' Pt.sheet fun _ _ => rfl)

def localGroup (K₀ : Subgroup K) (v : T.Place) : Subgroup (Pt K) := (T.isLocalKernel v).group ⊓ onSheets K₀

def HasGap (g : Gauge K) (K₀ : Subgroup K) : Prop := ∀ x : Pt K, g.len x < 1 → x.sheet ∈ K₀

theorem HasGap.mem (gap : HasGap g K₀) {x y : Pt K} (near : g.dist x y < 1) : x.sheet ∈ K₀ ↔ y.sheet ∈ K₀ := by
  simpa using (K₀.mul_mem_cancel_right (y := x.sheet) (gap _ near)).symm

variable (T g) in
theorem exists_pattern (a b : ℝ) (pos : 0 < r) : ∃ (ι : Type) (f : SimpleFunc T.Place ι), ∀ v v', f v = f v' →
    ∀ φ ∈ (T.kernel v).support, φ.u ∈ Icc a b → ∃ h ∈ (T.kernel v').support, g.dist h φ < r := by
  obtain ⟨u, -, net⟩ := exists_net g (Z := {φ | φ.u ∈ Icc a b}) (fun _ h => h) (half_pos pos)
  have m : Measurable fun v (i : u) => T.kernel v (g.ball i (r / 2)) = 0 := measurable_pi_iff.2 fun i =>
    ((Measure.measurable_coe (g.isOpen_ball ..).measurableSet).comp T.measurable_kernel).eq_const 0
  refine ⟨_, ⟨_, fun i => m (.singleton i), toFinite _⟩, fun v v' same φ hφ range => ?_⟩
  obtain ⟨i, hi, lt⟩ := net φ range
  obtain ⟨h, (near : g.dist i h < _), mem⟩ := Measure.nonempty_inter_support_of_pos (μ := T.kernel v') (s := g.ball i (r / 2))
    (pos_iff_ne_zero.2 (mt (congrFun same ⟨i, hi⟩).mpr ((Measure.mem_support_iff_forall φ).1 hφ _ ((g.isOpen_ball ..).mem_nhds lt)).ne'))
  exact ⟨h, mem, by linarith [g.dist_triangle h i φ, g.dist_comm h i]⟩

theorem HasSections.mostPlaces {η : Pt K → RealFiltration G.Sub} {B' Z : Set (Pt K)} {R ω₀ ω r₁ e a b : ℝ} {ι : Type}
    (sections : HasSections g S η ω₀ r₁ B' D (Δ • T.depth 𝒱) e) (hS : HasMeasures T g S) (band : IsBand 𝒱) (gap : HasGap g K₀)
    (cell : SimpleFunc T.Place ι) (bounded : ∀ x, (η x).IsBounded R) (ω0 : 0 < ω₀) (hω : 2 * ω₀ ≤ ω) (r0 : 0 < r) (r₁0 : 0 < r₁)
    (τ0 : 0 < τ) (τ1 : τ ≤ 1 / 10) (Δ0 : 0 < Δ) (hs : s ≤ r₁) (sub : B ⊆ B') (hD : g.IsDivisor D)
    (source : ∀ z ∈ B, z.sheet ∈ K₀ ∧ z.u ∈ Icc a b) (target : ∀ x ∈ tsupport D, x.sheet ∈ K₀)
    (all : ∀ v ∈ 𝒱, ∀ t, ∃ h ∈ localGroup K₀ v, h.u = t) : ∀ᶠ ϱ in 𝓝[>] 0, ∀ {Ψ} (P : Source g B Ψ s ϱ),
    Disjoint (tsupport D) (tsupport P.total) → (∀ᶠ d in atTop, (S d D).red (Δ • T.depth 𝒱) ≤ (S d P.total).red (Δ • T.depth 𝒱)) →
    0 < ∫ w, P.total w → ∫ w, D w ≤ (1 + τ) * ∫ w, P.total w → ∫ w in Zᶜ, D w ≤ τ * ∫ w, P.total w →
    (⌊2 * R / ω₀⌋₊ + 1) * e ≤ ε * (τ * Δ * ∫ w, P.total w) →
    MostPlaces 𝒱 ε fun 𝒲 => ∃ v ∈ 𝒲, (∀ v' ∈ 𝒲, cell v' = cell v) ∧ ∃ k, HasLevels η (Δ • T.depth 𝒲) ω (12 * τ)
      (B ∩ tube g (localGroup K₀ v) r k) ({x | ∃ w ∈ Z, g.dist x w < r} ∩ tube g (localGroup K₀ v) r k) := by
  classical
  filter_upwards [hS.exists_tube (B := B) (s := s) (D := D) (Δ := Δ) r0 τ0 τ1, Ioc_mem_nhdsGT r₁0, Ioo_mem_nhdsGT one_pos]
    with ϱ tubes ⟨ϱ0, ϱr⟩ ⟨_, ϱ1⟩ Ψ P apart schwarz E0 degrees bad error
  obtain ⟨A, sections⟩ := sections
  obtain ⟨a', b', range⟩ := exists_u_bounds hD.hasCompactSupport
  obtain ⟨κ, pattern, close⟩ := exists_pattern T g (a - b' - ϱ) (b - a' + ϱ) ϱ0
  let f := cell.pair pattern
  let W i := 𝒱 ∩ f ⁻¹' {i}
  have parts i (_ : i ∈ f.range) : MeasurableSet (W i) ∧ W i ⊆ 𝒱 := ⟨band.measurable.inter (f.measurableSet_fiber i), inter_subset_left⟩
  have disjoint (u : Set (ι × κ)) : u.PairwiseDisjoint W := (pairwiseDisjoint_fiber f u).mono fun _ => inter_subset_right
  have bands i (hi : i ∈ {i ∈ f.range | IsBand (W i)}) : IsBand (W i) := (Finset.mem_filter.1 hi).2
  have : Nonempty T.Place := (nonempty_of_measureReal_ne_zero band.pos.ne').to_type
  choose! v hv using fun i hi => nonempty_of_measureReal_ne_zero (bands i hi).pos.ne'
  have each := (eventually_all_finset _).2 fun i hi => tubes P (bands i hi) hD Δ0 apart
    (schwarz.mono fun d h => Sub.red_le_of_depth_le h (((bands i hi).le_chart (band.integrable Δ)
      (indicator_nonneg fun _ _ => Δ0.le) fun w hw => by rw [indicator_of_mem hw.1]).trans (band.smul_depth Δ).ge))
    (all (v i) (hv i hi).1) (fun w hw φ hφ x hx z hz near => by
      have h₁ := Gauge.u_mem_of_dist_le near.le
      obtain ⟨h, mem, lt⟩ := close w (v i) (congrArg Prod.snd (hw.2.trans (hv i hi).2.symm)) φ hφ (by
        rw [Pt.mul_u] at h₁
        constructor <;> linarith [h₁.1, h₁.2, (range x hx).1, (range x hx).2, (source z hz).2.1, (source z hz).2.2])
      exact ⟨h, ⟨.inr mem, (gap.mem (lt.trans ϱ1)).2 ((K₀.mul_mem_cancel_right (target x hx)).1
        ((gap.mem (near.trans ϱ1)).1 (source z hz).1))⟩, lt⟩) E0 degrees bad A
  obtain ⟨d, sections, each, d0⟩ := (sections.and_eventually (each.and (eventually_ge_atTop 0))).exists
  obtain ⟨θ, each, θ0⟩ := (((eventually_all_finset _).2 each).and eventually_mem_nhdsWithin).exists
  obtain ⟨p, sections⟩ := sections θ θ0
  choose V values short using fun n : ℕ => sections (n * ω₀ - R)
  let loss (𝒲 : Set T.Place) (j n : ℕ) := d * shortfall G (Δ • T.depth 𝒲) (S d (p.divisor j)) (S d (p.divisor (j + 1)))
    ((η (p.point j)).step (n * ω₀ - R + ω₀)) (V n ⊓ G.tensor.left (S d (p.divisor j)))
  let F 𝒲 := ∑ j ∈ Finset.range p.length, ∑ n ∈ Finset.range (⌊2 * R / ω₀⌋₊ + 1), loss 𝒲 j n
  have loss0 𝒲 j n (_ : n ∈ Finset.range (⌊2 * R / ω₀⌋₊ + 1)) : 0 ≤ loss 𝒲 j n := mul_nonneg d0 (shortfall_nonneg ..)
  have F0 𝒲 : 0 ≤ F 𝒲 := Finset.sum_nonneg fun j _ => Finset.sum_nonneg (loss0 𝒲 j)
  have add : IsAdditive F := fun m fin mU => by
    obtain ⟨h₁, h₂⟩ := smul_depth_split m fin mU Δ0.le
    simp only [F, loss, h₁, shortfall_add h₂, mul_add, Finset.sum_add_distrib]
  have total : F 𝒱 ≤ ε * (τ * Δ * ∫ w, P.total w) := Finset.sum_comm.trans_le
    ((Finset.sum_le_sum fun n _ => (Finset.mul_sum ..).ge.trans (short n)).trans (le_trans (by simp) error))
  have c0 : 0 < τ * Δ * ∫ w, P.total w := by positivity
  refine ⟨_, {i ∈ f.range | F (W i) < volume.real (W i) * (τ * Δ * ∫ w, P.total w)}, W, disjoint _, fun i hi => ?_, ?_⟩
  swap
  · have mass := IsAdditive.sum isAdditive_volume band (disjoint _) parts
    have cover : 𝒱 ⊆ ⋃ i ∈ f.range, W i := fun w hw => mem_iUnion₂.2 ⟨_, f.mem_range_self w, hw, rfl⟩
    rw [diff_eq_empty.2 cover, measureReal_empty, add_zero] at mass
    rw [add.sum band (disjoint _) parts] at total
    refine le_of_mul_le_mul_right ?_ c0
    grw [mass, add_mul, ← total, ← F0 (𝒱 \ _), add_zero, Finset.sum_filter, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by split_ifs <;> linarith [F0 (W i)]
  obtain ⟨mem, few⟩ := Finset.mem_filter.1 hi
  have good : IsBand (W i) := ⟨(parts i mem).1, pos_of_mul_pos_left ((F0 _).trans_lt few) c0.le⟩
  replace hi : i ∈ {i ∈ f.range | IsBand (W i)} := Finset.mem_filter.2 ⟨mem, good⟩
  have pos := size_pos (smul_depth_pos Δ0 good.depth_pos)
  refine ⟨good, inter_subset_left, v i, hv i hi, fun w hw => congrArg Prod.fst (hw.2.trans (hv i hi).2.symm),
    each i hi p η ω (fun j => (∑ n ∈ Finset.range (⌊2 * R / ω₀⌋₊ + 1), loss (W i) j n) / size (Δ • T.depth (W i))) ?_ fun c => ?_⟩
  · rw [← Finset.sum_div, div_le_iff₀ pos, size_smul, good.size_depth]
    exact few.le.trans_eq (by ring)
  simp only [div_le_div_iff_of_pos_right pos]
  have none j {X X' Y V : G.Sub} (le : G.tensor.left X ⊓ G.tensor.right Y ≤ V) :
      d * shortfall G (Δ • T.depth (W i)) X X' Y V ≤ ∑ n ∈ Finset.range (⌊2 * R / ω₀⌋₊ + 1), loss (W i) j n := by
    rw [shortfall, relVal_eq_zero_iff.2 (le_sup_of_le_left (Sub.red_mono le _)), mul_zero]
    exact Finset.sum_nonneg (loss0 _ j)
  obtain low | low := lt_or_ge c (-R)
  · exact ⟨⊤, fun l _ => by simp [(bounded _).top (c - ω) (by linarith)], fun j => none j (by simp)⟩
  obtain high | high := lt_or_ge R c
  · exact ⟨⊥, fun l _ => bot_le, fun j => none j (by simp [(bounded _).bot (c + ω) (by linarith)])⟩
  have h₁ := (le_div_iff₀ ω0).1 (Nat.floor_le (div_nonneg (by linarith : 0 ≤ c + R) ω0.le))
  have h₂ := (div_lt_iff₀ ω0).1 (Nat.lt_floor_add_one ((c + R) / ω₀))
  refine ⟨V ⌊(c + R) / ω₀⌋₊, fun l hl => (P.values sub hs ϱr (values _) l hl).trans
    (sup_le_sup_left (OrderHomClass.mono _ ((η _).antitone_step (by linarith))) _), fun j => le_trans ?_
    (Finset.single_le_sum (loss0 _ j) (a := ⌊(c + R) / ω₀⌋₊) (Finset.mem_range_succ_iff.2 (by gcongr; linarith)))⟩
  exact mul_le_mul_of_nonneg_left (relVal_mono (Sub.red_mono
    (inf_le_inf_left _ (OrderHomClass.mono _ ((η _).antitone_step (by linarith)))) _) le_rfl) d0

end FontaineMazurTheory.Local.Principle
