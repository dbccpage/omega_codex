import Gln.GaussianModel.RankTwo.Congruence.Counting.SequenceOfPrimes
import Gln.GaussianModel.RankTwo.Congruence.Counting.FrameTypes
import Gln.GaussianModel.RankTwo.Congruence.Rows.Main

noncomputable section
namespace RankTwoForms.Congruence.Count
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology MeasureTheory Leaf Leaf.Column Rows Finset
open Lattices hiding move Lat
variable {n₁ n₂ : ℝ}
section
variable {I : Type} {τ : I → Scale} {F K : I → Lin} [∀ i, Tensor (F i)] [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {𝒜 : ∀ i, Leaf.Line (τ i) (F i)}
  {𝓛 : ∀ i, Leaf (𝒜 i)} {l : Filter I} {S : Primes K 𝓛 l n₁ n₂} {V : Near K} {θ η e Λ w : ℝ} {U : Set Lattices.Lat}

structure Primes.IsCopy (S : Primes K 𝓛 l n₁ n₂) (V : Near K) (θ e : ℝ) (i) (Y : Congruence.Block (K i) (G × Pt)) : Prop where
  kernel : ∃ σ, Y.kernel = fun z => perm σ (V.kernel i z)
  rank : Y.rank = V.rank
  degree : Y.degree = V.degree
  le : Y.θ ≤ θ
  depth : Y.e = e

theorem Primes.IsCopy.exists_witness {i Y M A r a} {n : ℝ} (c : S.IsCopy V θ e i Y) (r0 : 0 < r) (n0 : 0 < n) (wide : n * (Λ + 1) ≤ w)
    (g : Y.Gains (S.part i U) Λ r M A a) : ∃ Z : Witness M A (V.kernel i) θ, Z.length ≤ Λ / (V.degree * V.rank) + 1 ∧
      Z.length * (n * V.degree * V.rank) ≤ w ∧ n * a ≤ (S.T i).above U (Z.degree ((S.T i).S.point (S.T i).ρ) (n * V.degree) r e) := by
  obtain ⟨σ, k⟩ := c.kernel
  rw [Congruence.Block.Gains, Congruence.Block.steps, k, c.rank, c.degree, c.depth] at g
  obtain ⟨W, m, g⟩ := witnessed_of_perm g
  have := V.rank_pos; have := V.degree_pos
  refine ⟨{ W with le j := (W.le j).trans (twist_le_twist (neg_le_neg c.le) le_rfl) }, m, ?_, ?_⟩
  · dsimp only; grw [m, ← wide]; field_simp; linarith [V.le]
  · rw [Primes.part, restrict_tubes] at g
    refine le_of_le_of_eq ?_ (Weight.const_mul ..).symm
    exact le_of_eq_of_le (by field_simp) (mul_le_mul_of_nonneg_left g (by positivity))

theorem Primes.IsRow.exists_chain_witness_degree_bound (h : S.IsRow V θ η) (n0 : 0 < n₁) (θ0 : 0 < θ) (e0 : 0 < e) (wide : n₁ * (Λ + 1) ≤ w) :
    ∀ᶠ n in atTop, ∀ᶠ ϱ in 𝓝[>] 0, ∀ᶠ i in l, ∀ {Y M A r a U}, S.IsCopy V θ e i Y → 0 < r → Y.Gains (S.part i U) Λ r M A a →
      ∃ P : RowWitness (S.T i).V.p (S.T i).𝒰 ((S.T i).S.point (S.T i).ρ) (S.𝓕 i) ⟨ϱ, S.sites i, S.R i ϱ, θ⟩ A M w θ n,
        n₁ * a ≤ (S.T i).above U (P.Z.degree ((S.T i).S.point (S.T i).ρ) P.D r P.e) := by
  have t := tendsto_const_div_atTop_nhds_zero_nat (n₁ * V.degree)
  filter_upwards [h.block, t.eventually (ge_mem_nhds θ0), t.eventually (ge_mem_nhds e0)] with n b l₁ l₂
  filter_upwards [b] with ϱ b
  filter_upwards [b, h.sized] with i b ⟨_, k, s⟩ Y M A r a U c r0 g
  obtain ⟨Z, -, m, g⟩ := c.exists_witness r0 n0 wide g
  exact ⟨⟨_, _, _, e, Z, k ▸ isSystem_of_sized s, b, mul_pos n0 V.degree_pos, l₁, l₂, m⟩, g⟩

theorem Primes.IsColumn.mono {U'} (h : S.IsColumn V U η) (le : U' ⊆ U) : S.IsColumn V U' η := by
  refine ⟨h.1, h.2.mono fun δ h => h.mono fun i h t o => ?_⟩
  obtain ⟨R, ϱ, Λ, Q, E, a, Y, y, h⟩ := h t o
  have l : (S.T i).above U' ≤ (S.T i).above U := Weight.restrict_le_restrict _ fun _ h => le h
  have := o.pos; have := V.rank_pos; have := E.system.pos
  exact ⟨R, ϱ, Λ, Q, E, a, Y, y, le_trans (add_le_add (Weight.apply_le l (fun g => le_min (tubeLen_mem _ _ g).1 (by rw [← mul_assoc _ _ δ, ← sq]; positivity))
    ((bdd_tubeLen _ _).min (.const _))) (Weight.apply_le l (fun g => (tubeLen_mem _ _ g).1) (bdd_tubeLen _ _))) h⟩

theorem Primes.IsColumn.exists_chain_witness_gain_bound (h : S.IsColumn V U η) (u : Splits U) (n0 : 0 < n₂) (e0 : 0 < e) (wide : n₂ * (Λ + 1) ≤ w) :
    ∀ᶠ B in atTop, ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ i in l, ∀ {Y M X r a}, S.IsCopy V η e i Y → 0 < r → Y.Gains (S.part i U) Λ r M ((S.T i).V.tube X) a →
      ∃ P : (S.T i).Probe X M U w η B ε, n₂ * a ≤ (S.T i).above U (P.gain · / r) := by
  obtain ⟨⟨B₀, s⟩, h⟩ := h
  have t {x : ℝ} (p : 0 < x) := tendsto_inv_atTop_zero.eventually (ge_mem_nhds p)
  filter_upwards [t e0, t u.pos, t (sub_pos.2 u.lt), t (mul_pos n0 V.degree_pos), eventually_ge_atTop (n₂ * V.degree), eventually_ge_atTop B₀,
    eventually_ge_atTop (Λ / (V.degree * V.rank) + 1)] with B l₁ l₃ l₄ l₅ l₆ l₇ l₈
  filter_upwards [tendsto_reach.eventually h] with ε h
  filter_upwards [s, h] with i s h Y M X r a c r0 g
  obtain ⟨Z, n, m, g⟩ := c.exists_witness r0 n0 wide g
  exact ⟨⟨_, _, _, e, Z, s.mono l₇, h, m, n.trans l₈, ⟨l₅, l₆⟩, ⟨l₃, le_sub_comm.1 l₄⟩, l₁⟩,
    g.trans_eq (Weight.congr _ fun _ => div_mul_eq_mul_div ..)⟩

end

theorem compares [ColumnsHalf] {B Λ γ : ℝ} {c : ℕ} (p₁ : 0 < n₁) (p₂ : 0 < n₂) (B0 : 0 ≤ B) (Λ0 : 0 ≤ Λ) (γ0 : 0 < γ) (c0 : 0 < c) :
    ∀ᶠ η in 𝓝[>] 0, ∀ᶠ θ in 𝓝[>] 0, ∀ {I : Type} {τ : I → Scale} {F K : I → Lin} [∀ i, Tensor (F i)] [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)]
      {𝒜 : ∀ i, Leaf.Line (τ i) (F i)} {𝓛 : ∀ i, Leaf (𝒜 i)} {l : Filter I} {S : Primes K 𝓛 l n₁ n₂} {V : Bool → Near K} {C : Bool → Fin c → Near K}
      {cell : Lattices.Lat → Fin c} {X r h e₁ e₂}, (∀ j, Splits (cell ⁻¹' {j})) → (∀ k, S.IsRow (V k) θ η) → (∀ k j, S.IsColumn (C k j) (cell ⁻¹' {j}) η) →
      S.Rule X r h → 0 < e₁ → 0 < e₂ → ∀ᶠ i in l, ∀ {M d} {s : Lattices.Lat → ℝ} (W : Bool → Marked (𝓛 i)) 𝓑, Measurable s →
        (∀ x, |(S.T i).κ * s x| ≤ h i) → (S.T i).Types (X i) (r i) M (s ·) d (n₂ + η) B η → mean (S.T i).𝒰 d ≤ γ * n₂ →
        (∀ k, (S.T i).Sized (W k) (V k).rank (fun _ => η) ∧ Disjoint (X i).sites (W k).sites ∧ ∀ j, Lies (W k).sitesᶜ (M j)) →
        Disjoint (W true).sites (W false).sites →
        (∀ j, ∀ Y ∈ 𝓑 j, ∃ k, S.IsCopy (V k) θ e₁ i Y.1 ∧ S.IsCopy (C k j) η e₂ i Y.2 ∧ Y.1.kernel = (S.T i).V.tube (W k)) →
        Compares (S.w i) (fun z => cell (neighbour (S.T i).V.p z.1)) Λ 𝓑 (r i) M (S.tube X i) (fun j => (S.T i).above (cell ⁻¹' {j}) d / (n₁ + n₂)) γ := by
  obtain ⟨h₀, cmp⟩ := comparison (n₁ := n₁ + n₁ * γ / 2) (C := B + 2) (w := max n₁ n₂ * (Λ + 1)) (γ := min n₁ n₂ * γ / 2) (by positivity) (by positivity)
    (by positivity) (by positivity) c0
  filter_upwards [cmp, Ioc_mem_nhdsGT one_pos, Ioc_mem_nhdsGT (by positivity : 0 < n₂ * γ / 6)] with η cmp ⟨_, η1⟩ ⟨_, ηγ⟩
  filter_upwards [cmp, self_mem_nhdsWithin] with θ cmp θ0 I τ F K _ _ _ 𝒜 𝓛 l S V C cell X r h e₁ e₂ sp row col rule q₁ q₂
  have w₁ : n₁ * (Λ + 1) ≤ max n₁ n₂ * (Λ + 1) := by gcongr; simp
  have w₂ : n₂ * (Λ + 1) ≤ max n₁ n₂ * (Λ + 1) := by gcongr; simp
  replace row k := (row k).exists_chain_witness_degree_bound p₁ θ0 q₁ w₁
  replace col k j := (col k j).exists_chain_witness_gain_bound (sp j) p₂ q₂ w₂
  obtain ⟨B', B1, col⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun k : _ × _ => col k.1 k.2)).exists
  obtain ⟨ε, ε0, cmp, col⟩ := (eventually_mem_nhdsWithin.and ((cmp B' B1).and (eventually_all.2 col))).exists
  obtain ⟨n, cmp, row⟩ := (cmp.and (eventually_all.2 row)).exists
  obtain ⟨ϱ, row⟩ := (eventually_all.2 row).exists
  obtain ⟨η', cmp, rule⟩ := (cmp.and (rule (n₁ + n₁ * γ / 2) (lt_add_of_pos_right _ (by positivity)) h₀)).exists
  filter_upwards [S.tendsto_p.eventually cmp, S.tendsto_κ.eventually (ge_mem_nhds ε0), rule, eventually_all.2 row, eventually_all.2 col]
    with i cmp κ rule row col M d s W 𝓑 ms bs t md hW dj copy
  choose sz off lies using hW
  obtain ⟨_, _, -, ⟨r0, -⟩, ⟨b₁, -⟩, ⟨b₂, -⟩, -⟩ := t.typed
  have both := ((sz true).mul (sz false) dj)
  have d' : Disjoint (X i).sites ((W true).mul (W false) dj).sites := (off _).union_right (off _)
  have l' (j) : Lies ((W true).mul (W false) dj).sitesᶜ (M j) := by rw [Marked.mul_sites, Set.compl_union]; exact Lies.inter (lies ..) (lies ..)
  obtain ⟨_, ct, ot⟩ := ((V true).hasLim i).out
  obtain ⟨P₀, -⟩ := row true (Y := ⟨(V true).kernel i, _, _, θ, e₁⟩) (M := M false) (A := S.tube X i) (a := 0) (U := ∅) ⟨⟨1, by simp⟩, rfl, rfl, le_rfl, rfl⟩ r0
    ⟨⟨0, ![], nofun, _, ct, ot, ![], nofun, nofun, nofun⟩,
      by have := (V true).rank_pos; have := (V true).degree_pos; simp only [Congruence.Block.steps, Nat.cast_zero]; positivity, by simp [Witness.gain]⟩
  obtain ⟨u, zero, rows, columns⟩ := cmp (S.T i) rfl κ ms bs ⟨t.typed, by linarith [t.le], fun g => by linarith [t.abs_le g], t.near⟩
    (types_mul both d' t l' (by linarith)) (tubeExp_mul both d' l' (Bool.rec b₂ b₁)) rule P₀ cell (measurable_to_countable' fun j => (sp j).measurable)
  let D (j) := (S.T i).above (cell ⁻¹' {j}) d
  refine ⟨fun j => u j / n₁ + D j / (n₁ + n₂), fun j => (u j + D j) / n₂ - D j / (n₁ + n₂), fun j => ?_, ?_, fun χ a g => ?_, fun χ a g => ?_⟩
  · exact le_of_le_of_eq (by positivity : 0 ≤ n₁ / n₂ * (u j / n₁ + D j / (n₁ + n₂)) ^ 2) (by field_simp; ring)
  · simp only [add_add_sub_cancel, sum_add_distrib, ← sum_div, zero, zero_div, zero_add]
    exact (div_le_iff₀ p₂).2 (((mean (S.T i).𝒰).sum_cells_apply (fun g => cell (neighbour (S.T i).V.p g)) d).trans_le md)
  · choose Y m g using g
    choose k c _ using fun j => copy j _ (m j)
    choose P le using fun j => row _ (U := cell ⁻¹' {j}) (c j) r0 (g j)
    have := (sum_le_sum fun j _ => le j).trans (rows χ P)
    grw [← mul_sum, min_le_left] at this
    simp only [Pi.sub_apply, D, add_sub_cancel_right, ← sum_div]
    linear_combination (norm := (apply le_of_eq; field_simp; ring)) this / n₁
  · choose Y m g using g
    choose k c c' e using fun j => copy j _ (m j)
    choose P le using fun j => col (k j, j) (M := M (χ j)) (X := (X i).mul _ d') (a := a j) (c' j) (mul_pos r0 both.pos) (by
      have o : Congruence.Block.Off ⟨(S.T i).V.tube (W !k j), 0, 0, 0, 0⟩ (M (χ j)) fun z => S.tube X i z ⊔ (Y j).1.kernel z :=
        .of_compl (lies (!k j) _) (fun z => Class.sup _ (On.compl ((S.T i).V.on_tube _ z) (off _).symm)
          (e j ▸ On.compl ((S.T i).V.on_tube _ z) (by cases k j; exacts [dj, dj.symm]))) (by simpa only [compl_compl] using (S.T i).V.on_tube _)
      have := o.witnessed ((hasRank_tube (sz _)).restrict _) (sz _).pos.le (g j)
      rw [(c j).rank, e] at this
      unfold Congruence.Block.Gains
      convert this using 1
      · rfl
      · funext z; cases k j <;> simp [sup_assoc, sup_comm ((S.T i).V.tube (W true) z)]
      · cases k j <;> simp only [Bool.not_true, Bool.not_false] <;> ring)
    have := (sum_le_sum fun j _ => le j).trans (columns χ P)
    grw [← mul_sum, min_le_right, ηγ] at this
    simp only [Pi.add_apply, D, sub_add_cancel, ← sum_div]
    linear_combination (norm := (apply le_of_eq; field_simp; ring)) this / n₂

end RankTwoForms.Congruence.Count
