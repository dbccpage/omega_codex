import Gln.Motives.AbelianVarieties.Shtukas.Average.Flags
import Gln.Motives.AbelianVarieties.Shtukas.Average.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Chart.ReadingFlags
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Size
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Set
open scoped ENNReal
namespace Average

theorem dist_clip_le_two_mul_dist {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] (y : GaussianFoundations.Flag L) {z : GaussianFoundations.Flag L} {a b : ℝ} (h : z ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) :
    dist y (clip y a b) ≤ 2 * dist y z := by
  have := dist_truncation_le y z a b
  rw [FiniteCoverTheory.Flags.InCap.clip_eq_self_of_mem_Icc h] at this
  linarith [dist_triangle_right y (clip y a b) z]

theorem inCap_mono {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {z : GaussianFoundations.Flag L} {b b' u : ℝ} (h : z ∈ Set.Icc (GaussianFoundations.Flag.const (-(b * √u))) (GaussianFoundations.Flag.const (b * √u))) (le : b ≤ b') :
    z ∈ Set.Icc (GaussianFoundations.Flag.const (-(b' * √u))) (GaussianFoundations.Flag.const (b' * √u)) := FiniteCoverTheory.Flags.InCap.mono h (by gcongr) (by gcongr)

theorem inCap_clip' {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] (y : GaussianFoundations.Flag L) {b : ℝ} (h : 0 < b) (u : ℝ) :
    clip y (-(b * √u)) (b * √u) ∈ Set.Icc (GaussianFoundations.Flag.const (-(b * √u))) (GaussianFoundations.Flag.const (b * √u)) := clip_mem_Icc_const y (neg_le_self (by positivity))

section
variable {I : Index} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)] {y : ∀ i, GaussianFoundations.Flag (L i)}

theorem tame_of_cap (h : ∀ ε > 0, ∃ b, ∀ᶠ i in I.𝒰, ∃ z, (z ∈ Set.Icc (GaussianFoundations.Flag.const (-(b * √(I.U i)))) (GaussianFoundations.Flag.const (b * √(I.U i)))) ∧ dist (y i) z ≤ ε * √(I.U i)) :
    I.Tame y := fun ε hε =>
  let ⟨b, k⟩ := h _ (half_pos hε)
  ⟨max b 1, by positivity, k.mono fun i ⟨z, c, d⟩ => (dist_clip_le_two_mul_dist _ (inCap_mono c (le_max_left _ _))).trans (by linarith)⟩

theorem tame_large (h : I.Tame y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ᶠ i in I.𝒰, dist (y i) (clip (y i) (-(b * √(I.U i))) (b * √(I.U i))) ≤ ε * √(I.U i) :=
  let ⟨b, p, k⟩ := h _ (half_pos hε)
  (eventually_ge_atTop b).mono fun _ le => k.mono fun i d =>
    (dist_clip_le_two_mul_dist _ (inCap_mono (inCap_clip' (y i) p _) le)).trans (by linarith)

end

theorem tame_of_inCap {I : Index} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)] {y : ∀ i, GaussianFoundations.Flag (L i)} {b : ℝ} :
    (∀ᶠ i in I.𝒰, (y i ∈ Set.Icc (GaussianFoundations.Flag.const (-(b * √(I.U i)))) (GaussianFoundations.Flag.const (b * √(I.U i))))) → I.Tame y := fun h =>
  tame_of_cap fun ε hε => ⟨b, h.mono fun i c => ⟨_, c, by rw [dist_self]; positivity⟩⟩

theorem tame_zero {I : Index} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)] :
    I.Tame fun i => (0 : GaussianFoundations.Flag (L i)) := tame_of_inCap (b := 0) (.of_forall fun _ => by simp [Set.mem_Icc])

theorem tame_add₂ {I : Index} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)] {y z : ∀ i, GaussianFoundations.Flag (L i)} :
    I.Tame y → I.Tame z → I.Tame fun i => (y i + z i) := fun h k => tame_of_cap fun ε hε => by
  obtain ⟨a, ha, h⟩ := h _ (half_pos hε)
  obtain ⟨b, hb, k⟩ := k _ (half_pos hε)
  refine ⟨a + b, ?_⟩
  filter_upwards [h, k] with i h k
  exact ⟨_, FiniteCoverTheory.Flags.InCap.mono (add_mem_Icc_const₂ (inCap_clip' (y i) ha (I.U i)) (inCap_clip' (z i) hb (I.U i))) (by linarith) (by linarith),
    (dist_coneAdd_le₂ _ _ _ _).trans (by linarith)⟩

theorem tame_dil {I : Index} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)] {y : ∀ i, GaussianFoundations.Flag (L i)} {t : I → ℝ} {B : ℝ} :
    I.Tame y → (∀ᶠ i in I.𝒰, t i ≤ B) → I.Tame fun i => ((t i : ℝ) • y i) := fun h k => tame_of_cap fun ε hε => by
  have hB : 0 < max B 1 := by positivity
  obtain ⟨a, ha, h⟩ := h _ (div_pos hε hB)
  refine ⟨max B 1 * a, ?_⟩
  filter_upwards [h, k] with i h k
  have le : max (t i) 0 ≤ max B 1 := max_le_max k zero_le_one
  have l := mul_le_mul_of_nonneg_right le (mul_pos ha (I.sqrt_pos i)).le
  refine ⟨_, FiniteCoverTheory.Flags.InCap.mono (FiniteCoverTheory.Flags.InCap.dil (inCap_clip' (y i) ha (I.U i)) (le_max_right (t i) 0)) (by linarith) (by linarith), ?_⟩
  rw [GaussianFoundations.Flag.smul_max, dist_dil_all]
  exact (mul_le_mul le h dist_nonneg hB.le).trans (le_of_eq (by field_simp))

theorem tame_push {I : Index} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)] {L' : I → Type} [∀ i, CompleteLattice (L' i)] [∀ i, GaussianFoundations.RankLattice (L' i)] [∀ i, CompleteSpace (L' i)] {y : ∀ i, GaussianFoundations.Flag (L i)} {f : ∀ i, GaussianFoundations.Flag.Map (L i) (L' i)} :
    I.Tame y → (∀ i, GaussianFoundations.Flag.Map.IsSpec (f i)) → I.Tame fun i => GaussianFoundations.Flag.map (y i) (f i) := fun h k => tame_of_cap fun ε hε => by
  obtain ⟨a, ha, h⟩ := h ε hε
  exact ⟨a, h.mono fun i h => ⟨_, inCap_push (k i) (inCap_clip' (y i) ha _), ((k i).dist_map_le _ _).trans h⟩⟩

theorem tame_of_approx {I : Index} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)] {y : ∀ i, GaussianFoundations.Flag (L i)} :
    (∀ ε > 0, ∃ z, I.Tame z ∧ ∀ᶠ i in I.𝒰, dist (y i) (z i) ≤ ε * √(I.U i)) → I.Tame y := fun h => tame_of_cap fun ε hε => by
  obtain ⟨z, t, k⟩ := h _ (half_pos hε)
  obtain ⟨a, ha, h⟩ := t _ (half_pos hε)
  refine ⟨a, ?_⟩
  filter_upwards [h, k] with i h k
  exact ⟨_, inCap_clip' (z i) ha _, (dist_triangle _ (z i) _).trans (by linarith)⟩

theorem dist_le_of_d1 {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {y z : GaussianFoundations.Flag L} {b ε u : ℝ} (hb : 0 < b) (hε : 0 < ε)
    (hy : dist y (clip y (-(b * √u)) (b * √u)) ≤ ε * √u) (hz : dist z (clip z (-(b * √u)) (b * √u)) ≤ ε * √u)
    (h : dist₁ y z ≤ ε ^ 2 / (2 * b) * √u) : dist y z ≤ 3 * ε * √u := by
  have p := inCap_clip' y hb u
  have q := inCap_clip' z hb u
  have n : 0 ≤ b * √u := by positivity
  have := (dist_sq_le_d1 (FiniteCoverTheory.Flags.InCap.le_shift p q) (FiniteCoverTheory.Flags.InCap.le_shift q p)).trans (mul_le_mul_of_nonneg_left ((distOne_clip_le _ _ _ _).trans h) (by linarith))
  have := le_of_sq_le_sq (b := ε * √u) (this.trans (le_of_eq (by field_simp; ring))) (by positivity)
  rw [dist_comm] at hz
  linarith [dist_triangle4 y (clip y (-(b * √u)) (b * √u)) (clip z (-(b * √u)) (b * √u)) z]

theorem tame_dist_of_d1 {I : Index} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)] {y z : ∀ i, GaussianFoundations.Flag (L i)} :
    I.Tame y → I.Tame z →
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in I.𝒰, dist₁ (y i) (z i) ≤ δ * √(I.U i) → dist (y i) (z i) ≤ ε * √(I.U i) := fun h k ε hε => by
  have e : 0 < ε / 3 := by positivity
  obtain ⟨b, hb, h, k⟩ := ((eventually_gt_atTop 0).and ((tame_large h e).and (tame_large k e))).exists
  refine ⟨(ε / 3) ^ 2 / (2 * b), by positivity, ?_⟩
  filter_upwards [h, k] with i h k d using (dist_le_of_d1 hb e h k d).trans (by linarith)

theorem tame_move {I : Index} {S : I → System} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {Ω' : I → Type} {y : ∀ i, (S i).Flag (Ω i)} :
    I.Tame y → ∀ e : ∀ i, Ω i ≃ Ω' i, I.Tame fun i => (S i).move (e i) (y i) := fun h e => by
  simp only [System.move_eq]
  exact tame_push h fun i => ((S i).embed_map (e i)).toIsSpec

theorem tame_oplus {I : Index} {S : I → System} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {Ω' : I → Type} [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)]
    {y : ∀ i, (S i).Flag (Ω i)} {z : ∀ i, (S i).Flag (Ω' i)} :
    I.Tame y → I.Tame z → I.Tame fun i => (S i).oplus (y i) (z i) := fun h k => by
  simp only [System.oplus_eq_map]
  exact tame_add₂ (tame_push h fun i => ((S i).embed_inl (Ω i) (Ω' i)).toIsSpec) (tame_push k fun i => ((S i).embed_inr (Ω i) (Ω' i)).toIsSpec)

open Classical in
theorem exists_along (S : System) {X X' : Type} [AddCommGroup X] [Finite X] [AddCommGroup X'] [Finite X'] (j : X →+ X') :
    (∃ f : GaussianFoundations.Flag.Map (S.L X) (S.L X'), GaussianFoundations.Flag.Map.IsSpec f ∧ ∀ y, S.along j y = GaussianFoundations.Flag.map y f) ∨ ∀ y, S.along j y = 0 := by
  unfold Spaces.along
  split_ifs with h
  · have a := (S.embed_inl X (X' ⧸ j.range)).toIsSpec
    have b := (S.embed_map h.choose.toEquiv).toIsSpec
    exact .inl ⟨_, b.comp a, fun y => by rw [S.move_eq, S.pushforward_inl_eq_map_inlFlagMap]; exact GaussianFoundations.Flag.map_map y _ _⟩
  · exact .inr fun _ => rfl

theorem dist_along_le (S : System) {X X' : Type} [AddCommGroup X] [Finite X] [AddCommGroup X'] [Finite X'] (j : X →+ X')
    (y z : S.Flag X) : dist (S.along j y) (S.along j z) ≤ dist y z := by
  rcases exists_along S j with ⟨f, g, e⟩ | e <;> rw [e, e]
  · exact g.dist_map_le _ _
  · simp

theorem tame_along {I : Index} {S : I → System} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)]
    {y : ∀ i, (S i).Flag (X i)} :
    I.Tame y → ∀ j : ∀ i, X i →+ X' i, I.Tame fun i => (S i).along (j i) (y i) := fun h j => tame_of_cap fun ε hε => by
  obtain ⟨a, ha, h⟩ := h ε hε
  refine ⟨a, h.mono fun i h => ⟨_, ?_, (dist_along_le (S i) (j i) _ _).trans h⟩⟩
  rcases exists_along (S i) (j i) with ⟨f, g, e⟩ | e <;> rw [e]
  · exact inCap_push g (inCap_clip' _ ha _)
  · exact inCap_mono (b := 0) (by simp [Set.mem_Icc]) ha.le

open ProbabilityTheory in
theorem dist_clip_le_of_gaussian : ∃ K > 0, ∀ {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {y : GaussianFoundations.Flag L} {B : ℝ},
    y.law = gaussianReal 0 (‖(y : GaussianFoundations.Flag _)‖ ^ 2).toNNReal → 0 < B → dist y (clip y (-B) B) ≤ K * ‖(y : GaussianFoundations.Flag _)‖ ^ 2 / B := by
  set m := ∫ t, t ^ 4 ∂gaussianReal 0 1
  have hm : 0 ≤ m := integral_nonneg fun t => by positivity
  refine ⟨m + 1, by positivity, fun {L} _ _ _ {y B} h hB => le_of_sq_le_sq ?_ (by positivity)⟩
  have e : gaussianReal 0 (‖(y : GaussianFoundations.Flag _)‖ ^ 2).toNNReal = (gaussianReal 0 1).map (‖(y : GaussianFoundations.Flag _)‖ * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one, Real.toNNReal_of_nonneg]
  rw [AbelianMotives.Flags.dist_clip_sq_eq_integral₂, h, e, integral_map (by fun_prop) (by fun_prop)]
  have i : Integrable (fun t : ℝ => t ^ 4) (gaussianReal 0 1) := by
    simpa [Even.pow_abs (by decide : Even 4)] using (memLp_id_gaussianReal' (μ := 0) (v := 1) (4 : ℕ) (by simp)).integrable_norm_pow (by simp)
  have le (t : ℝ) : (max (min t B) (-B) - t) ^ 2 ≤ t ^ 4 / B ^ 2 := by
    rw [le_div_iff₀ (by positivity), ← mul_pow, show t ^ 4 = (t ^ 2) ^ 2 by ring]
    apply sq_le_sq' <;> rcases min_cases t B with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases max_cases (min t B) (-B) with ⟨b, _⟩ | ⟨b, _⟩ <;>
      rw [b] <;> nlinarith
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (i.const_mul (‖(y : GaussianFoundations.Flag _)‖ ^ 4 / B ^ 2))
    (.of_forall fun t => (le _).trans (le_of_eq (by ring)))).trans ?_
  rw [integral_const_mul]
  calc _ ≤ ‖(y : GaussianFoundations.Flag _)‖ ^ 4 / B ^ 2 * (m + 1) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = _ := by ring

theorem tame_chart {I : Index} {S : I → System} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {ι : I → Type} [∀ i, Finite (ι i)]
    {q : ∀ i, ι i → Setoid (Ω i)} {c : ∀ i, ι i → ℝ} {B : ℝ} :
    (∀ᶠ i in I.𝒰, IsChart (q i)) →
    (∀ᶠ i in I.𝒰, ‖(S i).chart (q i) (c i)‖ ^ 2 ≤ B * I.U i) → I.Tame fun i => (S i).chart (q i) (c i) := fun h k ε hε => by
  obtain ⟨K, hK, g⟩ := dist_clip_le_of_gaussian
  refine ⟨K * max B 1 / ε, by positivity, ?_⟩
  filter_upwards [h, k] with i h k
  have := Fintype.ofFinite (ι i)
  have := I.sqrt_pos i
  refine (g ((S i).displ_zero_chart h (c i)) (by positivity)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ K * (max B 1 * √(I.U i) ^ 2) := by
        rw [I.sq_sqrt]; exact mul_le_mul_of_nonneg_left (k.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (I.U_nonneg i))) hK.le
    _ = _ := by field_simp

end Average

instance tameFlagLaws₂ : TameFlagLaws where
  Index_tame_of_inCap := @Average.tame_of_inCap
  Index_tame_zero := @Average.tame_zero
  Tame_add₄ := @Average.tame_add₂
  Index_Tame_dil := @Average.tame_dil
  Index_Tame_push := @Average.tame_push
  Index_tame_of_approx := @Average.tame_of_approx
  Index_Tame_dist_of_d1 := @Average.tame_dist_of_d1
  Index_Tame_move := @Average.tame_move
  Index_Tame_oplus := @Average.tame_oplus
  Index_Tame_along := @Average.tame_along
  Index_tame_chart := @Average.tame_chart

end ShtukaTheory
