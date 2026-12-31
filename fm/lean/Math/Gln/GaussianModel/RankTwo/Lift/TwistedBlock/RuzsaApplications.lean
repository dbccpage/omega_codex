import Gln.GaussianModel.RankTwo.Lift.TwistedBlock.Defs
import Gln.GaussianModel.RankTwo.Lift.Basic.PetridisRuzsa
import Gln.GaussianModel.RankTwo.Lift.Basic.Layers

noncomputable section

namespace RankTwoForms.Lift.Kit.Block

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝒦 : Kit K P} {B C D F N : Amb K P} {U : Set Site} {W X Y : K.Mod Unit}
  {E : Bool → K.Mod Unit} {Θ ε a s : ℝ} {i : Bool} (b : 𝒦.Block Θ ε a B U W)

include b

theorem mul_ε_le : 999 * Θ * ε ≤ 1 := by
  have := b.ε_pos
  exact le_trans (by gcongr; exact le_self_pow₀ (by linarith [b.two_le]) (by norm_num)) b.ε_le

theorem ε_small : 999 * ε ≤ 1 := by nlinarith [b.mul_ε_le, b.ε_pos, b.two_le]

theorem a_pos : 0 < a := by linarith [b.scale.large]

theorem less (i j k l : ℕ) (h : i ≤ k ∧ l < j + 10 * (k - i) := by omega) : 999 * (a ^ i * ε ^ j) ≤ a ^ k * ε ^ l ∧ 0 < a ^ i * ε ^ j := by
  have := b.ε_pos
  have := b.a_pos
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.1
  refine ⟨?_, by positivity⟩
  calc _ ≤ 999 * (a ^ i * ε ^ j) * (ε ^ 10 * a) ^ k := le_mul_of_one_le_right (by positivity) (one_le_pow₀ b.le_a)
    _ = 999 * a ^ (i + k) * ε ^ (j + 10 * k) := by ring
    _ ≤ 999 * a ^ (i + k) * ε ^ (l + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one b.ε_pos.le (by linarith [b.ε_small]) (by omega)) (by positivity)
    _ = a ^ (i + k) * ε ^ l * (999 * ε) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) b.ε_small

theorem tiny (k : ℕ) (l : k ≤ 98 := by norm_num) : 𝒦.H ^ k * 𝒦.η ≤ ε ^ 10 :=
  (b.scale.error_le k l).trans ((inv_le_iff_one_le_mul₀ b.a_pos).2 b.le_a)

theorem room : 0 < ε ^ 3 ∧ 9 * ε ^ 3 ≤ 1 ∧ 2 ≤ Θ ∧ 99 * Θ ≤ a ∧ 99 * a ≤ a ^ 2 ∧ 99 * a ^ 2 ≤ 𝒦.H :=
  ⟨pow_pos b.ε_pos 3, by linarith [b.less 0 3 0 0], b.two_le, le_of_mul_le_mul_right (by linarith [b.less 0 0 1 1, b.mul_ε_le]) b.ε_pos,
    by simpa using b.scale.mul_pow_le 1 2, (b.scale.mul_pow_le 2 3).trans (b.scale.pow_le_H 3)⟩

theorem facts : 𝒦.Late B ∧ B.gen = 2 ∧ B.size ≤ 3 * a ∧ U.Countable ∧ B.sites ⊆ U ∧ Lies U W ∧ W ≤ B.source :=
  ⟨b.late, b.gen, b.size, b.countable, b.subset, b.lies, b.le⟩

theorem depth_mem : ε ^ 3 ∈ Set.Icc 𝒦.H⁻¹ 𝒦.H :=
  ⟨(inv_anti₀ b.a_pos b.scale.le_H).trans ((inv_le_iff_one_le_mul₀ b.a_pos).2 (by linarith [b.less 0 0 1 3])), by linarith [b.room]⟩

theorem dim_le_twistedBlock_component (f : 𝒦.Outer F) (y : Y ≤ F.source * W) (off : (F * B).share (𝒦.page !i) s Y ≤ 𝒦.η) (d : Disjoint F.sites U := by sites)
    (size : F.size ≤ 2 * a ^ 2 := by degs) (hs : s ∈ Set.Icc 0 Θ := by degs) :
    𝒦.dim (F * B) s Y ≤ (a + F.deg i) * (ε + F.deg !i) * (F * B).share (𝒦.page i) s Y + ε ^ 10 * (a + F.tot + 1) := by
  have key := b.narrow F s Y f d size hs y
  have := b.room
  have := f.plain
  have := b.ε_pos
  have := b.ε_small
  have : (a + F.deg !i) * (ε + F.deg i) * (F * B).share (𝒦.page !i) s Y ≤ ε ^ 10 := by
    refine (mul_le_mul_of_nonneg_left off (mul_nonneg (by degs) (by degs))).trans (le_trans (mul_le_mul_of_nonneg_right ?_ 𝒦.η_pos.le) (b.tiny 2))
    rw [sq]; apply mul_le_mul <;> degs
  cases i <;> simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false] at key this ⊢ <;> linarith only [key, this]

theorem le_dim (hs : s ∈ Set.Icc 0 Θ) : a * (ε * s - 3 * ε ^ 10) ≤ 𝒦.dim B s W := by
  obtain ⟨_, _, _, _, _, _, _⟩ := b.facts
  have := b.room
  have f : 𝒦.Frame B := by amb
  have key := b.narrow 1 Θ (W ⊓ 𝒦.zero B s) .one (by simp) (by degs) (by degs) (by simp)
  simp only [one_mul, Amb.one_deg, Amb.one_tot, add_zero, Fintype.sum_bool, ← mul_add] at key
  have u := B.share_add_le 𝒦.w s (Θ - s) (W ⊓ 𝒦.zero B s)
  grw [add_sub_cancel, B.share_le_share 𝒦.w s (inf_le_right : W ⊓ 𝒦.zero B s ≤ _), f.share_zero s, ← 𝒦.share_page_add_share_page_not true, Bool.not_true,
    show 𝒦.w.mass = 1 by simp] at u
  have := b.a_pos
  have := b.ε_pos
  grw [u, (𝒦.η_le 0).trans (b.tiny 0)] at key
  have : 𝒦.dim B Θ W ≤ 𝒦.dim B s W + 𝒦.dim B Θ (W ⊓ 𝒦.zero B s) := 𝒦.length_le_add_inf B W (𝒦.zero B s) (𝒦.zero B Θ)
  linarith only [key, this, b.large, b.less 1 11 1 10]

variable (sep : 𝒦.Separator (ε ^ 3) D E) (o : Disjoint U D.sites) (hs : s ∈ Set.Icc 0 (ε ^ 3))

include hs

section

include sep o

theorem share_off (y : Y ≤ E i * W) : (D * B).share (𝒦.page !i) s Y ≤ 𝒦.η := by
  obtain ⟨_, _, _, _, _, _, _⟩ := b.facts
  have := sep.plain
  have := sep.le i
  have := sep.lies i
  grw [(D * B).share_le_share _ s y, D.share_mul_le_left _ B s (E i) W, hs.2, sep.share i]

theorem dim_part_le (y : Y ≤ E i * W) : 𝒦.dim (D * B) s Y ≤ a * ε * (D * B).share (𝒦.page i) s Y + 2 * a * ε ^ 6 := by
  obtain ⟨_, _, _, _, _, _, _⟩ := b.facts
  have := b.room
  have := sep.plain
  have := sep.le i
  have := sep.lies i
  have := sep.size
  have key := b.dim_le_twistedBlock_component (.of_gen sep.plain sep.gen) (y.trans (by gcongr)) (b.share_off sep o hs y)
  simp only [Amb.tot_def, sep.deg] at key
  have y' : Y ≤ (D * B).source := y.trans (by amb)
  have u : (D * B).share (𝒦.page i) s Y ≤ ε ^ 3 := by grw [𝒦.proportion_part_le i (D * B) s Y, (D * B).share_le_depth 𝒦.w s Y, hs.2]
  have := b.a_pos
  have := b.ε_pos
  have := mul_le_mul_of_nonneg_left u (show 0 ≤ a * ε ^ 3 + ε ^ 4 + ε ^ 6 by positivity)
  linarith only [key, this, b.less 0 7 1 6, b.less 0 9 1 6, b.less 1 10 1 6, b.less 0 10 1 6, b.less 0 13 1 6]

theorem le_dim_part (i) : a * (ε * (s * (𝒦.page i).mass) - 3 * ε ^ 6) ≤ 𝒦.dim (D * B) s (E i * W) := by
  obtain ⟨_, _, _, _, _, _, _⟩ := b.facts
  have := b.room
  have := sep.plain
  have := sep.le !i
  have := sep.lies !i
  have := sep.size
  have := sep.gen
  have sum := sep.dim_le B s W
  simp only [mul_comm B D, mul_comm W, Fintype.sum_bool] at sum
  have up := b.dim_part_le sep o hs (le_refl (E (!i) * W))
  have := b.a_pos
  have := b.ε_pos
  grw [(D * B).share_le _ s (E (!i) * W), eq_sub_of_add_eq' (𝒦.mass_add i)] at up
  have low := b.le_dim (s := s) (by degs)
  cases i <;> simp only [Bool.not_true, Bool.not_false] at up <;> linarith only [sum, up, low, b.tiny 2, b.less 0 10 1 6, b.less 1 10 1 6]

theorem fills (c : 𝒦.Late C) (d : Disjoint (U ∪ D.sites) C.sites) (g : C.gen = 5) (deg : C.deg i = 0) (deg' : C.deg (!i) = a ^ 2)
    (size : C.size ≤ 2 * a ^ 2) : a ^ 3 * (s * (𝒦.page i).mass - 9 * ε ^ 5) ≤ 𝒦.dim (D * B * C) s (E i * W * C.source) := by
  obtain ⟨_, _, _, _, _, _, _⟩ := b.facts
  have := b.room
  have := sep.plain
  have := sep.le i
  have := sep.lies i
  have := sep.size
  have := sep.gen
  have a0 := b.a_pos
  have ε0 := b.ε_pos
  obtain ⟨V, v, _, _, hV, hV'⟩ := 𝒦.exists_rod i (a := a ^ 2) (S := U ∪ D.sites ∪ C.sites) (by degs) (by amb)
  have tot : V.tot = a ^ 2 := by degs
  have c0 : 0 ≤ a ^ 2 * (1 - 3 * ε ^ 2) / ε := div_nonneg (by linarith only [b.less 2 2 2 0]) ε0.le
  have x : E i * W ≤ (D * B).source := by amb
  obtain ⟨Y, y, -, small, key⟩ := 𝒦.ruzsa (μ := a ^ 2 * (ε + 2 * ε ^ 3)) (μ' := a ^ 4) (e := 2 * a ^ 2 * ε ^ 10) (e' := 1) (D * B) C V s (E i * W)
    C.source V.source (U ∪ D.sites) C.sites _ ((D * B).share (𝒦.page i) s) (k := c0) (fun Y y _ => by
      have y' := y.trans x
      have l : Y * V.source ≤ (D * V).source * W := by
        rw [Amb.mul_source, mul_right_comm]; exact mul_le_mul_of_apart (y.trans (by gcongr)) le_rfl
      have key := b.dim_le_twistedBlock_component (i := i) (s := s) .of_gen l
        (by rw [mul_right_comm, (D * B).share_mul_source _ V s Y]; exact b.share_off sep o hs y)
      rw [mul_right_comm D, (D * B).share_mul_source _ V s Y, Amb.mul_tot, tot] at key
      simp only [Amb.mul_deg, Amb.tot_def, sep.deg, hV, hV'] at key
      refine key.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ ((D * B).share_nonneg _ s Y)) ?_)
      · linarith only [b.less 1 1 2 3, b.less 1 3 2 3, b.less 0 4 2 3, b.less 0 6 2 3]
      · linarith only [b.less 1 10 2 10, b.less 0 10 2 10, b.less 0 13 2 10])
    fun Y y _ => by
      have y' := y.trans x
      have key := 𝒦.share_le_dim (C * V) (D * B) s Y
      rw [Amb.mul_vol C V i, deg, deg', hV, hV', mul_comm (C * V), mul_comm _ Y, Amb.mul_source, ← mul_assoc Y, ← mul_assoc (D * B)] at key
      grw [𝒦.proportion_part_le i (D * B) s Y]
      linarith only [key, b.scale.tiny 2]
  have y' := y.trans x
  have u0 := (D * B).share_nonneg (𝒦.page i) s Y
  have u : (D * B).share (𝒦.page i) s Y ≤ ε ^ 5 := by
    rw [show a ^ 4 - a ^ 2 * (1 - 3 * ε ^ 2) / ε * (a ^ 2 * (ε + 2 * ε ^ 3)) = a ^ 4 * ε ^ 2 + 6 * (a ^ 4 * ε ^ 4) by field_simp; ring,
      show a ^ 2 * (1 - 3 * ε ^ 2) / ε * (2 * a ^ 2 * ε ^ 10) = 2 * a ^ 4 * ε ^ 9 * (1 - 3 * ε ^ 2) by field_simp] at small
    refine le_of_mul_le_mul_left (a := a ^ 4 * ε ^ 2) ?_ (by positivity)
    linarith only [small, b.scale.tiny 2, b.less 4 9 4 7, b.less 4 11 4 7, b.less 0 0 4 7, mul_nonneg (b.less 4 4 4 0).2.le u0]
  grw [← b.le_dim_part sep o hs i, b.dim_part_le sep o hs y, u] at key
  rw [show a ^ 2 * (1 - 3 * ε ^ 2) / ε * (a * (ε * (s * (𝒦.page i).mass) - 3 * ε ^ 6) - (a * ε * ε ^ 5 + 2 * a * ε ^ 6)) =
    a ^ 3 * (1 - 3 * ε ^ 2) * (s * (𝒦.page i).mass - 6 * ε ^ 5) by field_simp; ring] at key
  have := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hs.1 (𝒦.mass_le i)).trans hs.2) (b.less 3 2 3 0).2.le
  linarith only [key, this, (b.less 3 7 3 0).2]

variable (c : 𝒦.Late C) (d : Disjoint (U ∪ D.sites) C.sites) (g : C.gen = 5) (hC : C.deg i = 0) (hC' : C.deg (!i) = a ^ 2) (size : C.size ≤ 2 * a ^ 2)
  (n : 𝒦.Plain N) (g' : N.gen ≤ 4) (size' : N.size ≤ a) {S : Set Site} (sub : N.sites ⊆ S) (d' : Disjoint S (U ∪ D.sites ∪ C.sites))
  (y : Y ≤ N.source) (lies : Lies S Y)

include c d g hC hC' size n g' size' sub d' y lies

theorem measures : a ^ 3 * N.share (𝒦.page i) s Y ≤ 𝒦.dim (N * B * (D * C)) s (Y * W * (E i * C.source)) + 11 * a ^ 3 * ε ^ 5 := by
  obtain ⟨_, _, _, _, _, _, _⟩ := b.facts
  have := b.room
  have := sep.plain
  have := sep.le i
  have := sep.lies i
  have := sep.size
  have := sep.gen
  have a0 := b.a_pos
  have ε0 := b.ε_pos
  have f : 𝒦.Frame (D * B * C) := by amb
  have x : E i * W * C.source ≤ (D * B * C).source := by amb
  have vol : (D * B * C).vol ≤ a ^ 3 * (1 + ε ^ 2) := by
    rw [Amb.vol_eq _ i]
    refine (mul_le_mul (show _ ≤ a + 1 by degs [sep.deg i, b.deg_le i]) (show _ ≤ 2 * a + a ^ 2 by degs [sep.deg !i, b.deg_le !i])
      (f.valid.deg_nonneg _) (by positivity)).trans ?_
    linarith only [b.less 1 0 3 2, b.less 2 0 3 2]
  have key := 𝒦.dim_le_dim_mul_lattice i (D * B * C) N s (E i * W * C.source) Y
  have := N.deficit_nonneg (𝒦.page i) s Y
  have := (D * B * C).share_nonneg (𝒦.page !i) s (E i * W * C.source)
  grw [vol, (D * B).share_mul_source _ C s (E i * W), b.share_off sep o hs le_rfl, b.tiny 2, (𝒦.η_le 0).trans (b.tiny 0)] at key
  rw [show D * B * C * N = N * B * (D * C) by ac_rfl, show E i * W * C.source * Y = Y * W * (E i * C.source) by ac_rfl, Amb.deficit_def] at key
  have u : s * (𝒦.page i).mass - N.share (𝒦.page i) s Y ≤ ε ^ 3 := by
    linarith only [mul_le_of_le_one_right hs.1 (𝒦.mass_le i), hs.2, N.share_nonneg (𝒦.page i) s Y]
  linarith only [key, b.fills sep o hs c d g hC hC' size, mul_le_mul_of_nonneg_left u (b.less 3 2 3 0).2.le, b.less 3 10 3 5, b.less 3 12 3 5,
    b.less 0 10 3 5]

theorem dim_mul_block_le_share (deg : N.deg i ≤ 1 + 2 * ε ^ 3) (off : N.share (𝒦.page !i) s Y ≤ 𝒦.η) :
    𝒦.dim (N * (D * C)) s (Y * (E i * C.source)) ≤ a ^ 2 * (1 + ε) * N.share (𝒦.page i) s Y + a ^ 2 * ε ^ 5 := by
  have := b.room
  have := sep.plain
  have := sep.le i
  have := sep.lies i
  have := sep.size
  have := sep.gen
  have ε0 := b.ε_pos
  have f : 𝒦.Frame (N * (D * C)) := by amb
  have x : Y * (E i * C.source) ≤ (N * (D * C)).source := by amb
  have vol : (N * (D * C)).vol ≤ a ^ 2 * (1 + ε) := by
    rw [Amb.vol_eq _ i]
    refine (mul_le_mul (show _ ≤ 1 + 3 * ε ^ 3 by degs [sep.deg i]) (show _ ≤ 2 * a + a ^ 2 by degs [sep.deg !i]) (f.valid.deg_nonneg _)
      (by positivity)).trans ?_
    linarith only [b.less 1 0 2 1, b.less 1 3 2 1, b.less 2 3 2 1]
  have := (N * (D * C)).share_nonneg 𝒦.w s (Y * (E i * C.source))
  grw [𝒦.dim_le_share (N * (D * C)) s (Y * (E i * C.source)), vol, N.share_mul_le_left _ (D * C) s Y (E i * C.source), ← 𝒦.share_page_add_share_page_not i, off,
    (𝒦.η_le 0).trans (b.tiny 0)]
  linarith only [b.less 2 10 2 5, b.less 2 11 2 5, b.less 0 10 2 5]

end

variable (n : 𝒦.Late N) (g : N.gen ∈ Set.Icc 3 4) (d : Disjoint N.sites U) (deg : N.deg i ≤ 1 + 2 * ε ^ 3) (deg' : N.deg (!i) ≤ Θ + 1)
  (size : N.size ≤ a) (x : X ≤ N.source) (lies : Lies Uᶜ X) (off : N.share (𝒦.page !i) s X ≤ 𝒦.η)

include n g d deg size x lies off

theorem exists_exception : ∃ Y ≤ X, N.share (𝒦.page i) s Y ≤ 13 * ε ^ 4 ∧ a * (1 - 2 * ε) * (𝒦.dim N s X - 𝒦.dim N s Y) ≤ 𝒦.dim (N * B) s (X * W) := by
  obtain ⟨_, _, _, _, _, _, w⟩ := b.facts
  have room := b.room
  obtain ⟨S, _, _, _⟩ := Lies.exists_countable lies
  obtain ⟨D, E, sep, _⟩ := 𝒦.exists_separator' _ (U ∪ N.sites ∪ S) b.depth_mem
  have := sep.plain
  have := sep.le i
  have := sep.lies i
  have := sep.size
  have := sep.gen
  obtain ⟨C, c, _, gen, hC, hC', _⟩ := 𝒦.exists_system_of_generation 5 i 0 (a ^ 2) (U ∪ N.sites ∪ S ∪ D.sites)
  obtain ⟨o, o', o'', l⟩ : Disjoint U D.sites ∧ Disjoint (U ∪ D.sites) C.sites ∧ Disjoint (N.sites ∪ S) (U ∪ D.sites ∪ C.sites) ∧ C.size ≤ 2 * a ^ 2 := by amb
  obtain ⟨Y, y, -, small, key⟩ := 𝒦.ruzsa N B (D * C) s X W (E i * C.source) (N.sites ∪ S) U (a * (1 - 2 * ε)) (N.share (𝒦.page i) s)
    (fun Y y h => b.dim_mul_block_le_share sep o hs c o' gen hC hC' l n.plain g.2 size Set.subset_union_left o'' (y.trans x) h deg
      ((N.share_le_share _ s y).trans off))
    (fun Y y => b.measures sep o hs c o' gen hC hC' l n.plain g.2 size Set.subset_union_left o'' (y.trans x)) (by linarith only [b.less 1 1 1 0])
  refine ⟨Y, y, le_of_mul_le_mul_left ?_ (b.less 3 1 3 0).2, key⟩
  linarith only [small, b.tiny 2, b.less 0 10 3 5, b.less 3 6 3 5, mul_nonneg (b.less 3 2 3 0).2.le (N.share_nonneg (𝒦.page i) s Y)]

include deg' in
theorem enlarges : a * 𝒦.dim N s X ≤ 𝒦.dim (N * B) s (X * W) + 50 * a * (Θ * ε ^ 4) := by
  obtain ⟨Y, y, u, key⟩ := b.exists_exception hs n g d deg size x lies off
  have room := b.room
  have a0 := b.a_pos
  have ε0 := b.ε_pos
  have η := (𝒦.η_le 0).trans (b.tiny 0)
  have vol : N.vol ≤ 3 * Θ := by
    rw [Amb.vol_eq _ i]
    exact (mul_le_mul (show N.deg i ≤ 2 by degs) deg' (by degs) (by positivity)).trans (by linarith only [room])
  have Θ2 := b.two_le
  have hY := 𝒦.dim_le_share N s Y
  have := N.share_nonneg 𝒦.w s Y
  grw [vol, ← 𝒦.share_page_add_share_page_not i, N.share_le_share (𝒦.page !i) s y, off, u, η] at hY
  have hX := 𝒦.dim_le N s X
  have := hs.1
  grw [vol, mul_le_mul_of_nonneg_right hs.2 (by positivity), η] at hX
  have : 2 * ε * 𝒦.dim N s X + (1 - 2 * ε) * 𝒦.dim N s Y ≤ 50 * (Θ * ε ^ 4) := by
    linarith only [hY, mul_le_mul_of_nonneg_left hX ε0.le, mul_nonneg ε0.le (𝒦.dim_nonneg N s Y), b.less 0 10 0 4, b.less 0 11 0 4,
      mul_le_mul_of_nonneg_left (b.less 0 10 0 4).1 (show 0 ≤ Θ by positivity), mul_le_mul_of_nonneg_right Θ2 (pow_pos ε0 4).le]
  linarith only [key, mul_le_mul_of_nonneg_left this a0.le]

end RankTwoForms.Lift.Kit.Block
