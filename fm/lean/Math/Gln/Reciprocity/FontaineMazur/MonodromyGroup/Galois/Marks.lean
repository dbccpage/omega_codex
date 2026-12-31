import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.DirectSum
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Entropy.AlgebraicFamilyApproximation
import Gln.Reciprocity.FontaineMazur.Cover.Marks
import Gln.Reciprocity.FontaineMazur.Cover.SheetGroup
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Chart

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace Galois

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {𝓠 : Filter ℕ} {Γ : Type} [Group Γ] [Fintype Γ] [SheetGroup Γ]
  {law : Cover.FrobeniusLaw Γ} {W : Cover.Places P law} {p n : ℕ} {ε e h u : ℝ} {δ : Λ}

variable {Q : Set ℕ} {s : Set ℝ} {M S : Γ → ℝ → G.Sub}

variable (Γ) in
theorem one_le_card : (1 : ℝ) ≤ Fintype.card Γ := by exact_mod_cast Fintype.card_pos

variable (W) in
theorem apart_places (p : ℕ) : Depth.Apart Finset.univ fun g => W.above p {g} :=
  (W.chart p).apart (fun _ _ => .of_finite) (fun _ _ => indicator_nonneg fun _ _ => zero_le_one)
    fun i _ j _ ne x => by by_cases h : x = i <;> simp_all

variable (W) in
theorem place_nonneg (p : ℕ) (g : Γ) : 0 ≤ W.above p {g} := (apart_places W p).1 g (Finset.mem_univ _)

variable (W) in
theorem sum_places (good : law.Good p) : ∑ g, W.above p {g} = P p := by
  classical
  simp only [Cover.Places.above]
  rw [← (W.chart p).map_sum fun _ _ => .of_finite, ← W.chart_one good]
  congr 1
  ext x
  simp [Pi.single_apply]

variable (W) in
theorem place_le (good : law.Good p) (g : Γ) : W.above p {g} ≤ P p :=
  sum_places W good ▸ Finset.single_le_sum (fun g _ => place_nonneg W p g) (Finset.mem_univ g)

variable (W) in
theorem sum_size_places (good : law.Good p) (t : ℝ) : ∑ g, size (t • W.above p {g}) = t * log p := by
  rw [← size_sum, ← Finset.smul_sum, sum_places W good, size_depth good.1]

variable (law) in
theorem eventually_good : ∀ᶠ p : ℕ in atTop, p.Prime → law.Good p :=
  (Nat.cofinite_eq_atTop ▸ law.bad.eventually_cofinite_notMem).mono fun _ h hp => ⟨hp, h⟩

theorem eventually_le_mul_log (pos : 0 < e) (C : ℝ) : ∀ᶠ p : ℕ in atTop, C ≤ e * log p :=
  ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop pos).eventually_ge_atTop C

def gap (δ : Λ) (S T : G.Sub) : ℝ := lengthMod δ S T + lengthMod δ T S

theorem gap_nonneg {S T : G.Sub} : 0 ≤ gap δ S T := add_nonneg (lengthMod_nonneg ..) (lengthMod_nonneg ..)

theorem gap_smul_le {a : ℝ} (hδ : 0 ≤ δ) (ha : a ∈ Icc 0 1) (S T : G.Sub) : gap (a • δ) S T ≤ a * gap δ S T := by
  simp only [gap]
  linarith [lengthMod_smul_le hδ ha.1 ha.2 S T, lengthMod_smul_le hδ ha.1 ha.2 T S]

theorem invariant_of_gap {A : ℝ → G.Sub} {θ : ℝ} (tame : Invariant P atTop ∅ ε A) (pos : 0 < θ)
    (h : ∀ᶠ p : ℕ in atTop, p ∈ Q → law.Good p → ∀ u ≥ (0 : ℝ),
      gap ((θ * exp u) • P p) (A u) (A (u + log p)) ≤ ε * (θ * exp u * log p)) : Invariant P atTop Q ε A := by
  obtain ⟨N, h⟩ := eventually_atTop.1 (h.and (eventually_good law))
  refine tame.of_congruent (N := N) pos ((eventually_ge_atTop 0).mono fun u hu p mem hp large => ?_)
  have h := h p (by exact_mod_cast large)
  have := log_prime_pos hp
  rw [distAt, relAt, relAt, ← add_div, div_le_iff₀ (by positivity)]
  exact h.1 mem (h.2 hp) u hu

variable (W) in
structure IsTwisted (Q : Set ℕ) (ε : ℝ) (S : Γ → ℝ → G.Sub) : Prop where
  tame : ∀ γ, Invariant P atTop ∅ ε (S γ)
  gap_le : ∃ θ > (0 : ℝ), ∀ᶠ p : ℕ in atTop, p ∈ Q → law.Good p → ∀ γ, ∀ u ≥ (0 : ℝ),
    ∑ g, gap ((θ * exp u) • W.above p {g}) (S γ u) (S (g * γ) (u + log p)) ≤ ε * (θ * exp u * log p)

theorem IsTwisted.eventually (h : IsTwisted W Q ε S) : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ p : ℕ in atTop, p ∈ Q → law.Good p →
    ∀ γ, ∀ u ≥ (0 : ℝ), ∑ g, gap ((θ * exp u) • W.above p {g}) (S γ u) (S (g * γ) (u + log p)) ≤ ε * (θ * exp u * log p) := by
  obtain ⟨θ, pos, h⟩ := h.gap_le
  filter_upwards [Ioo_mem_nhdsGT pos] with t ht
  refine h.mono fun p h mem good γ u hu => ?_
  have ha : t / θ ∈ Icc 0 1 := ⟨(div_pos ht.1 pos).le, (div_le_one pos).2 ht.2.le⟩
  have eq : t * exp u = t / θ * (θ * exp u) := by field_simp
  simp only [eq, mul_smul (t / θ)]
  refine (Finset.sum_le_sum fun g _ => gap_smul_le (smul_nonneg (by positivity) (place_nonneg W p g)) ha _ _).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (h mem good γ u hu) ha.1).trans_eq (by ring)

theorem IsTwisted.invariant (h : IsTwisted W Q ε S) (γ : Γ) :
    Invariant P atTop (Q ∩ {p | law.measure p {1}ᶜ = 0}) ε (S γ) := by
  obtain ⟨θ, pos, k⟩ := h.gap_le
  refine invariant_of_gap (law := law) (h.tame γ) pos (k.mono fun p k mem good u hu => ?_)
  have := law.isProbabilityMeasure good
  have eq : W.above p {1} = P p := Depth.eq_of_le_of_size_le (place_le W good 1) (by
    rw [W.size_above p (measurableSet_singleton _), P.size_eq good.1, Measure.real,
      (prob_compl_eq_zero_iff (measurableSet_singleton _)).1 mem.2]; simp)
  simpa only [eq, one_mul] using (Finset.single_le_sum (fun _ _ => gap_nonneg) (Finset.mem_univ 1)).trans (k mem.1 good γ u hu)

theorem val_inf_erase_le {κ : Type*} [DecidableEq κ] {s : Finset κ} {k : κ} (mem : k ∈ s) (Z : κ → G.Sub) :
    val (Z k ⊓ (s.erase k).sup Z) ≤ overlap s Z := by
  have eq : s.sup Z = Z k ⊔ (s.erase k).sup Z := by rw [← Finset.sup_insert, Finset.insert_erase mem]
  rw [overlap, eq, ← Finset.add_sum_erase _ _ mem]
  linarith [val_sup_add_val_inf (Z k) ((s.erase k).sup Z), Overlap.val_le (s.erase k) Z]

theorem contact_le_overlapMod {κ : Type*} [Fintype κ] (hδ : 0 ≤ δ) (Z : κ → G.Sub) {i j : κ} (ne : i ≠ j) :
    contact δ (Z i) (Z j) ≤ overlapMod δ Finset.univ Z := by
  classical
  have sup (i : κ) : (Finset.univ.sup fun k => if k = i then Z k else ⊥) = Z i := by
    exact le_antisymm (Finset.sup_le fun k _ => by split_ifs with h <;> simp [h]) (Finset.le_sup_of_le (Finset.mem_univ i) (by simp))
  have le (i : κ) : ∀ k ∈ Finset.univ, (if k = i then Z k else ⊥) ≤ Z k := fun k _ => by split_ifs <;> simp
  have a := Overlap.le_lengthMod hδ (le i) (le j)
  rw [sup, sup, Finset.sum_eq_single i (fun k _ h => by simp [h, lengthMod_of_le]) (by simp), if_pos rfl, if_neg ne,
    lengthMod_of_ge hδ bot_le, CompleteMetricLattice.val_bot] at a
  rw [contact, overlapMod, relVal]
  linarith [mul_nonneg (size_nonneg hδ) (CompleteMetricLattice.val_nonneg (Z i ⊓ Z j))]

variable (W) in
structure IsFiniteMarks (s : Set ℝ) (ε : ℝ) (n : ℕ) (h : ℝ) (M : Γ → ℝ → G.Sub) : Prop where
  one_le : 1 ≤ h
  abs_val : ∀ u ∈ s, ∀ γ, |val (M γ u) - (Fintype.card Γ : ℝ)⁻¹| ≤ ε
  overlap_le : ∀ u ∈ s, overlap Finset.univ (M · u) ≤ ε
  degGE : ∀ u ∈ s, ∀ γ, (M γ u).DegGE (-(h * exp u))
  dist_le : ∀ u ∈ s, ∀ v ∈ s, |u - v| ≤ h⁻¹ → ∀ γ, dist (M γ u) (M γ v) ≤ ε
  gap_le : ∀ p, law.Good p → p ≤ n ∨ h ≤ p → ∀ u ∈ s, ∀ γ,
    ∑ g, gap (exp u • W.above p {g}) (M γ u) (M (g * γ) (u + log p)) ≤ ε * (exp u * log p)
  contact_le : ∀ p, law.Good p → p ≤ n → ∀ u ∈ s, ∀ t > (0 : ℝ), ∀ γ γ', γ ≠ γ' →
    contact (t • P p) (M γ u) (M γ' u) ≤ ε * (t * log p)

theorem isFiniteMarks {r : ℝ} {N : Cover.Net Γ r} {M : ℝ → Γ → G.Sub} (small : ∀ a b : Γ, dist a b ≤ 4 * r → a = b)
    (marks : Cover.IsMarks W s N e n h M) (upper : IsUpperSet s) (he : 0 ≤ e) (le : 5 * Fintype.card Γ * e ≤ ε) :
    IsFiniteMarks W s ε n h fun γ u => M u γ := by
  have hr : 0 ≤ r := dist_nonneg.trans (N.dist_le 1)
  have round (γ : Γ) : N.round γ = γ := small _ _ (by linarith [N.dist_le γ])
  have mem (γ : Γ) : γ ∈ N.points := round γ ▸ N.round_mem γ
  have points : N.points = .univ := Finset.eq_univ_of_forall mem
  have cell (γ : Γ) : N.cell γ = {γ} := by ext; simp [Cover.Net.cell, round]
  have one := one_le_card Γ
  have ee := mul_le_mul_of_nonneg_right one he
  have upp (u) (hu : u ∈ s) (γ) : val (M u γ) ≤ (Fintype.card Γ : ℝ)⁻¹ + e := by
    simpa only [cell, SheetGroup.volume_real_singleton] using marks.val_le u hu γ (mem γ)
  have const : ∑ _ : Γ, ((Fintype.card Γ : ℝ)⁻¹ + e) = 1 + Fintype.card Γ * e := by simp [mul_add]
  have sum (u) (hu : u ∈ s) : ∑ γ, val (M u γ) ≤ 1 + Fintype.card Γ * e := const ▸ Finset.sum_le_sum fun γ _ => upp u hu γ
  have span (u) (hu : u ∈ s) : 1 - e ≤ val (Finset.univ.sup (M u)) := points ▸ marks.span u hu
  have low (u) (hu : u ∈ s) (γ) : (Fintype.card Γ : ℝ)⁻¹ - Fintype.card Γ * e ≤ val (M u γ) := by
    have := Finset.single_le_sum (fun γ _ => sub_nonneg.2 (upp u hu γ)) (Finset.mem_univ γ)
    rw [Finset.sum_sub_distrib, const] at this
    linarith [span u hu, Overlap.val_le Finset.univ (M u)]
  refine ⟨marks.one_le, fun u hu γ => abs_le.2 ⟨by linarith [low u hu γ], by linarith [upp u hu γ]⟩,
    fun u hu => (sub_le_sub (sum u hu) (span u hu)).trans (by linarith), fun u hu γ => marks.degGE u hu γ (mem γ),
    fun u hu v hv near γ => (marks.dist_le u hu v hv near γ (mem γ)).trans (by linarith),
    fun p good range u hu γ => ?_, fun p good range u hu t ht γ γ' ne => ?_⟩
  · have lp := log_prime_pos good.1
    have each (g : Γ) : gap (exp u • W.above p {g}) (M u γ) (M (u + log p) (g * γ)) ≤
        2 * (e * (exp u * log p)) + size (exp u • W.above p {g}) * (2 * Fintype.card Γ * e) := by
      have hδ := smul_nonneg (exp_pos u).le (place_nonneg W p g)
      have a := marks.frobenius p good range u hu g (mem g) γ (mem γ)
      rw [cell] at a
      have a := (lengthMod_mono le_rfl le_rfl (Finset.sup_le fun κ hκ =>
        (congrArg (M (u + log p)) (small _ _ (Finset.mem_filter.1 hκ).2)).le)).trans a
      have b : val (M (u + log p) (g * γ)) - val (M u γ) ≤ 2 * Fintype.card Γ * e := by
        linarith [low u hu γ, upp _ (upper (le_add_log u p) hu) (g * γ)]
      rw [gap]
      linarith [lengthMod_sub_lengthMod hδ (M u γ) (M (u + log p) (g * γ)), mul_le_mul_of_nonneg_left b (size_nonneg hδ)]
    refine (Finset.sum_le_sum fun g _ => each g).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul _ (fun g => size _), sum_size_places W good, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right (show 4 * Fintype.card Γ * e ≤ ε by linarith) (by positivity : 0 ≤ exp u * log p)]
  · have lp := log_prime_pos good.1
    refine (contact_le_overlapMod (depth_nonneg P p ht.le) (M u) ne).trans ?_
    have a := marks.separated p good range u hu t ht (Overlap.redSum (t • P p) .univ (M u))
      fun κ _ => le_supOver (Y := fun κ => (M u κ).red (t • P p)) (Finset.mem_univ κ)
    have b := val_sub_val G.o (Overlap.redSum (t • P p) .univ (M u))
    rw [G.val_o] at b
    rw [overlapMod, Overlap.spanMod, size_depth good.1, G.dim_eq]
    linarith [relVal_nonneg (Overlap.redSum (t • P p) .univ (M u)) G.o,
      mul_le_mul_of_nonneg_left (show ∑ γ, val (M u γ) - 1 + e ≤ ε by linarith [sum u hu]) (by positivity : 0 ≤ t * log p)]

namespace IsFiniteMarks

theorem map (k : IsFiniteMarks W s ε n h M) (f : Embedding G.toBundle G.toBundle) :
    IsFiniteMarks W s ε n h fun γ u => f.sub (M γ u) :=
  ⟨k.1, by simpa only [f.val_sub] using k.2, by simpa only [overlap_map] using k.3, fun u hu γ => f.degGE_sub (k.4 u hu γ),
    by simpa only [f.dist_sub] using k.5, by simpa only [gap, f.lengthMod_sub] using k.6,
    by simpa only [f.contact_sub] using k.7⟩

theorem mono (k : IsFiniteMarks W s e n h M) (le : e ≤ ε) : IsFiniteMarks W s ε n h M :=
  ⟨k.1, fun u hu γ => (k.2 u hu γ).trans le, fun u hu => (k.3 u hu).trans le, k.4, fun u hu v hv a γ => (k.5 u hu v hv a γ).trans le,
    fun p a b u hu γ => (k.6 p a b u hu γ).trans (by gcongr), fun p a b u hu t ht γ γ' ne => (k.7 p a b u hu t ht γ γ' ne).trans (by gcongr)⟩

theorem nonneg (k : IsFiniteMarks W s ε n h M) (hu : u ∈ s) : 0 ≤ ε := overlap_nonneg.trans (k.overlap_le u hu)

theorem le_relVal (k : IsFiniteMarks W s ε n h M) (hu : u ∈ s) {γ γ' : Γ} (ne : γ ≠ γ') :
    (Fintype.card Γ : ℝ)⁻¹ - 2 * ε ≤ relVal (M γ u) (M γ' u) := by
  classical
  have := (val_mono (inf_le_inf_left (M γ u) (Finset.le_sup (f := (M · u)) (Finset.mem_erase.2 ⟨ne.symm, Finset.mem_univ _⟩)))).trans
    ((val_inf_erase_le (Finset.mem_univ γ) (M · u)).trans (k.overlap_le u hu))
  rw [relVal]
  linarith [(abs_le.1 (k.abs_val u hu γ)).1]

theorem isTwisted (k : IsFiniteMarks W (Ici 0) ε n h M) : IsTwisted W univ ε M where
  tame γ := .of_bounds (k := h) (N := 0) (inv_pos.2 (one_pos.trans_le k.one_le)) one_pos <| (eventually_ge_atTop 0).mono fun u hu =>
    ⟨fun v hv => k.dist_le u hu v (hu.trans hv.1) (by rw [abs_of_nonpos (sub_nonpos.2 hv.1)]; linarith [hv.2]) γ,
      .of_degGE (k.degGE u hu γ) (k.nonneg hu), by simp⟩
  gap_le := ⟨1, one_pos, (tendsto_natCast_atTop_atTop.eventually_ge_atTop h).mono fun p large _ good γ u hu => by
    simpa only [one_mul] using k.gap_le p good (.inr large) u hu γ⟩

end IsFiniteMarks

theorem exists_marks [IsThick 𝓠] (base : G.HasBaseCurve P) (marks : G.HasMarks W (Ici 0))
    (split : ∀ᶠ p in 𝓠, law.measure p {1}ᶜ = 0) (pos : 0 < ε) (n : ℕ) :
    ∃ (r : ℝ) (N : Cover.Net Γ r) (e h : ℝ) (M : ℝ → Γ → G.Sub), (∀ a b : Γ, dist a b ≤ 4 * r → a = b) ∧ 0 ≤ e ∧
      5 * Fintype.card Γ * e ≤ ε ∧ Cover.IsMarks W (Ici 0) N e n h M ∧
      ∀ γ, ∃ A : ℝ → G.Sub, Algebraic P atTop 𝓠 A ∧ ∀ᶠ u in atTop, dist (A u) (G.tensor.left (M u γ)) ≤ ε := by
  have : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a b : Γ, dist a b ≤ 4 * r → a = b := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    rcases eq_or_ne a b with rfl | ne
    · simp
    · filter_upwards [Ioo_mem_nhdsGT (div_pos (dist_pos.2 ne) four_pos)] with r hr le using by linarith [hr.2]
  obtain ⟨r, hr, small⟩ := (eventually_mem_nhdsWithin.and this).exists
  obtain ⟨N, marks⟩ := marks r hr
  choose h M marks using fun m : ℕ => marks (1 / (m + 1)) (by positivity) n
  have late {η : ℝ} (pos : 0 < η) : ∀ᶠ m : ℕ in atTop, 5 * Fintype.card Γ * (1 / (m + 1 : ℝ)) ≤ η :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _).eventually_le_const (by simpa)
  have fine (γ : Γ) : Fine P atTop 𝓠 atTop fun m u => M m u γ := fun η pos => ⟨_, inter_mem univ_mem split,
    (late pos).mono fun m le => (isFiniteMarks small (marks m) (isUpperSet_Ici _) (by positivity) le).isTwisted.invariant γ⟩
  obtain ⟨m, le, near⟩ := ((late pos).and (eventually_all.2 fun γ => (fine γ).exists_algebraic base pos)).exists
  exact ⟨r, N, _, _, _, small, by positivity, le, marks m, near⟩

end Galois

end FontaineMazurTheory.Monodromy
