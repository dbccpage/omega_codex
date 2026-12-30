import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradingMonotone
import Gln.GaussianModel.RationalPoints.Construction.Poincare.WidthBounds

noncomputable section
namespace GaussianFoundations.Points.Construction.Poincare.Pair
open Lin.Sub MeasureTheory Galois Finset Topology FlatSheaf.Untwisted
open Filter hiding mem_bot mem_top mem_map mem_comap mem_sup map comap pi ker
open Zeros (Spectrum)
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] [Ground k] {ι E Ω Ω₀ : Type} [Finite ι] [MeasurableSpace Ω] [MeasurableSpace Ω₀] [AddCommGroup E]
  [Module ℝ E] [ShiftRightModule S E] {K K₀ K₁ : Lin} [Ranked K] [Module k K.M] [Linear k K] [Ranked K₀] [Module k K₀.M] [Linear k K₀] [Ranked K₁] [Module k K₁.M]
  [Linear k K₁] {W : FlatSheaf k (Fin 2 → E) K} {W₀ : FlatSheaf k (Fin 2 → E) K₀} {W₁ : FlatSheaf k (Fin 2 → E) K₁} {e : S.N} (P : Pair W e Ω)
  {B O : Set Ω} {B₀ O₀ : Set Ω₀} {g : Ω → Chern} {γ : Ω₀ → Chern} {ν ν₀ : Measure Chern} {δ ε : ℝ}

def area (B : Set Ω) (g : Ω → Chern) (t : Params) (κ : ℝ) (C : Cells ν δ) : ℝ :=
  ∑ r ∈ C.names, P.missed (B ∩ g ⁻¹' C.cell r) (t.shift (‖e‖ ^ 2) r) κ + 2 * t.ℓ ^ 2 * ∑ r ∈ C.names, (t.a + r (0, 0)) * P.Λ.law.real (g ⁻¹' C.cell r)

variable {P} {P₀ : Pair W₀ e Ω₀} {m : Measurable g} {m₀ : Measurable γ} {G₁ : W₁.AllSections (P.axis 0) P.N} {g₁ : Label K₁ Chern} {gr : Spec K₀ K₁}
  {gr₂ : Spec K₁ K}

theorem Degenerates.le (h : P.Degenerates P₀ B B₀ m m₀ G₁ g₁ gr gr₂) {t : Params} (pos : 0 < t.A) {μ w c κ R R₀ ξ δ' : ℝ} {gr' a}
    (cmp : Compares (P₀.sections.on t.A pos).toValues (G₁.on t.A pos).toValues t.A μ (P.axis 1) P₀.mem P.mem (P₀.Λ.map γ m₀) g₁ gr gr')
    (b : MeasurableSet B) (b₀ : MeasurableSet B₀) (o : MeasurableSet O) (o₀ : MeasurableSet O₀) (ha : 0 < t.a) (hs : 0 < t.s) (hb : 0 ≤ t.b) (hR : 0 ≤ R₀)
    (p : 0 < δ) (l : δ ≤ 1) (l' : δ ≤ δ') {Y₀ : Fin 2 → K₀.Sub (ι × Fin 2)} {Y : Fin 2 → _} {C₀ : Cells (P₀.Λ.map γ m₀).law δ} {C : Cells g₁.law δ}
    (hw : 0 < w) (card : w * Nat.card ι = t.ℓ ^ 2) (tail : ∀ i, w * exc (Y i) (gr (Y₀ i)) ≤ ξ) (cover : ∀ ω ∈ O, g ω ∉ C.rest) (cover₀ : ∀ ω ∈ O₀, γ ω ∉ C₀.rest)
    (room : ∀ r, r ∈ C₀.names ∨ r ∈ C.names → (0 ≤ t.a + r (0, 0) ∧ t.a + r (0, 0) + δ ≤ t.A) ∧ |r (0, 1)| ≤ t.s)
    (cell₀ : ∀ r ∈ C₀.names, P₀.Rounded W₀ (Emb.id K₀).toSpec (P₀.Λ.map γ m₀ (C₀.cell r)) B₀ (γ ⁻¹' C₀.cell r) Y₀ (t.shift (‖e‖ ^ 2) r) a w c δ ∧
      P₀.Attains (B₀ ∩ O₀ ∩ γ ⁻¹' C₀.cell r) (t.shift (‖e‖ ^ 2) r) a c κ R₀)
    (cell : ∀ r ∈ C.names, P.Rounded W₁ gr₂ (g₁ (C.cell r)) B (g ⁻¹' C.cell r) Y (t.shift (‖e‖ ^ 2) r) a w c δ ∧
      P.Attains (B ∩ O ∩ g ⁻¹' C.cell r) (t.shift (‖e‖ ^ 2) r) a c κ R) :
    ∃ β β₀, P.IsTotal (B ∩ O) g δ' t a c β ∧ P₀.IsTotal (B₀ ∩ O₀) γ δ' t a c β₀ ∧
      β₀ ≤ β + (t.A * (3 + 200 / ‖e‖ ^ 4) * R₀ + 4 * t.A * t.ℓ ^ 2 * (t.s + 2) + 12 * t.b * (t.A + 4 * t.ℓ ^ 2)) * δ +
        t.A * t.b * (t.ℓ ^ 2 * (26 * P.Λ.law.real Oᶜ + 24 * P₀.Λ.law.real O₀ᶜ) + 2 * ξ) + t.ℓ ^ 2 * μ * (4 * t.A / t.s ^ 3 + 2 * t.b / t.a ^ 3) +
        t.b * (P₀.area (B₀ ∩ O₀) γ t κ C₀ - P.area (B ∩ O) g t κ C) := by
  obtain ⟨gr₂', ref⟩ := h.refines t.A pos
  obtain ⟨T₀, T, u₀, u, close⟩ := cmp.sections ha
  have hμ : 0 ≤ μ := by simpa using (le_div_iff₀ (pow_pos ha 3)).1 ((mul_nonneg pos.le (exc_nonneg ..)).trans close)
  choose! β₀ term₀ c₀ using fun r i => (cell₀ r i).1.cell₀ b₀ o₀ (m₀ (C₀.measurable r)) (cell₀ r i).2 pos hw card
  choose! β term c₁ using fun r i => (cell r i).1.cell (G₁ := (G₁.on t.A pos).toUntwisted) b o (m (C.measurable r)) (cell r i).2 pos hw card ref
    ((le_add_of_nonneg_right p.le).trans (room r (.inr i)).1.2) hb
  have law {V} (v : MeasurableSet V) : g₁.law.real V = P.Λ.law.real (g ⁻¹' V) := h.law ▸ map_measureReal_apply m v
  have law₀ {V} (v : MeasurableSet V) : (P₀.Λ.map γ m₀).law.real V = P₀.Λ.law.real (γ ⁻¹' V) := map_measureReal_apply m₀ v
  obtain ⟨Q₀, Q₀', n₀, n₀', opt, rank₀⟩ := exists_near (G := (P₀.sections.on t.A pos).toUntwisted)
    (d := δ / w + Nat.card (ι × Fin 2) * (2 * δ / t.A + 2 * P₀.Λ.law.real O₀ᶜ)) (Label.In.map fun V => (P₀.invariant V).neutral _) u₀ p.le
    (C₀.splits cmp.whole₀) (fun r i => (room r (.inl i)).1) c₀ (by
      grw [sum_add_distrib, ← mul_sum, ← mul_sum, C₀.sum_le _ m₀, C₀.sum_le _ m₀, law₀ C₀.measurable_rest,
        measureReal_mono (μ := P₀.Λ.law) (show γ ⁻¹' C₀.rest ⊆ O₀ᶜ from fun ω i j => cover₀ ω j i)]
      rw [measureReal_restrict_apply_univ, probReal_univ]; linarith)
  obtain ⟨Q, Q', n, n', test, rank⟩ := exists_near (G := (G₁.on t.A pos).toUntwisted)
    (d := δ / w + Nat.card (ι × Fin 2) * (2 * δ / t.A + 2 * P.Λ.law.real Oᶜ)) h.neutral u p.le (C.splits cmp.whole) (fun r i => (room r (.inr i)).1) c₁ (by
      grw [sum_add_distrib, ← mul_sum, ← mul_sum, C.sum_le _ m, C.sum_le _ m, law C.measurable_rest,
        measureReal_mono (μ := P.Λ.law) (show g ⁻¹' C.rest ⊆ Oᶜ from fun ω i j => cover ω j i)]
      rw [measureReal_restrict_apply_univ, probReal_univ]; linarith)
  refine ⟨_, _, P.isTotal m C l' (fun ω i => cover ω i.2) term, P₀.isTotal m₀ C₀ l' (fun ω i => cover₀ ω i.2) term₀, ?_⟩
  rw [show P₀.axis 1 = P.axis 1 from congrArg _ h.u] at opt
  have main := cmp.le (φ := t.φ) (b := t.b) (ρ := R₀ / w) (β := fun r => β r + t.b * (Nat.card (ι × Fin 2) * (P.Λ.law.restrict Oᶜ).real (g ⁻¹' C.cell r)))
    n n' n₀ n₀' test opt (by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (by positivity) ((sum_le_sum fun r _ => measureReal_mono Set.inter_subset_right).trans (by simpa using C₀.sum_le P₀.Λ.law m₀)))
    (fun r i => (room r (.inl i)).2) hs hb hμ p l
  have side (i) : exc ((G₁.on t.A pos).Φ (Y i)) (gr' ((P₀.sections.on t.A pos).Φ (Y₀ i))) ≤ ξ / w := by rw [cmp.Φ, Emb.excess_hom_eq, le_div_iff₀' hw]; exact tail i
  have pows : exc (T.pow (ι × Fin 2)) (gr' (T₀.pow _)) ≤ Nat.card (ι × Fin 2) * (μ / t.a ^ 3 / t.A) := by
    grw [← (le_div_iff₀' pos).2 close, Lax.map_pow, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, mul_sub, ← rk_pow, ← rk_pow]
    exact sub_le_sub_left (rk_mono fun _ i => ⟨mem_pow.2 fun j => (mem_pow.1 i j).1, mem_pow.2 fun j => (mem_pow.1 i j).2⟩) _
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at main
  grw [C.sum_le _ m, measureReal_restrict_apply_univ, excess_inf_grading_le, side, side, pows] at main
  have size : (Nat.card (ι × Fin 2) : ℝ) = 2 * t.ℓ ^ 2 / w := by rw [← card]; simp [field]
  simp only [law (C.measurable _), law₀ (C₀.measurable _), abs_le, show ∀ r, (t.shift (‖e‖ ^ 2) r).A = t.A from fun _ => rfl,
    ← sum_div] at rank rank₀ ⊢
  have := mul_le_mul_of_nonneg_left (add_le_add main (mul_le_mul_of_nonneg_left (add_le_add rank.1 rank₀.2) hb)) (mul_pos hw pos).le
  rw [← sub_nonneg, size] at this
  rw [← sub_nonneg, ← mul_sum, ← mul_sum, area, area]
  refine this.trans_eq ?_
  generalize 3 + 200 / ‖e‖ ^ 4 = x
  field_simp; ring

def areas (C : ℝ) (v : ℂ) (κ : ℝ) : Area × Area := (⟨1, C, κ, -1, (1, 1), (0, 0)⟩, ⟨C, 2 * (⌈‖v‖⌉₊ + 2) ^ 2, 0, 0, (0, 0), (0, 0)⟩)

theorem eventually_area (h : Tame (P.Λ.law.restrict B) g (P.η 0) (P.η 1)) (h' : Tame P.Λ.law g (P.η 0) fun _ => 0) (C φ κ ε : ℝ) (v : ℂ) (n : ℕ) {ξ : ℝ} (p : 0 < ξ)
    (z : 0 ≤ C) : let t := params C φ v n; let O := good g (P.η 0) ε n
    ∀ᶠ δ in 𝓝[>] 0, ∀ D : Cells ν δ, (∀ r ∈ D.rest, ε * n ^ 2 < ‖r‖) → (∀ r ∈ D.names, |t.a + r (0, 0)| ≤ t.A) →
      |P.area (B ∩ O) g t (n ^ 2 * κ) D - t.ℓ * (∫ ω in O, (areas C v κ).1.at n (g ω) (P.η 1 ω) ∂P.Λ.law.restrict B + ∫ ω in O, (areas C v κ).2.at n (g ω) 0 ∂P.Λ.law)| ≤
        2 * t.ℓ * ξ + 2 * t.ℓ ^ 2 * (t.A * P.Λ.law.real Oᶜ) := by
  intro t O
  filter_upwards [h.eventually_sum (ν := ν) (areas C v κ).1 ε n p, h'.eventually_sum (ν := ν) (areas C v κ).2 ε n p] with δ a b D cover room
  have o : MeasurableSet O := h.measurableSet ε n
  have m (r) := h.chern (D.measurable r)
  have c : |∑ r ∈ D.names, (t.a + r (0, 0)) * (P.Λ.law.restrict Oᶜ).real (g ⁻¹' D.cell r)| ≤ t.A * P.Λ.law.real Oᶜ := by
    have : 0 ≤ t.A := by simp only [t, params]; positivity
    grw [← measureReal_restrict_apply_univ Oᶜ, ← D.sum_le _ h.chern, mul_sum, abs_sum_le_sum_abs]
    exact sum_le_sum fun r i => by grw [abs_mul, room r i, abs_of_nonneg measureReal_nonneg]
  have l : 0 ≤ t.ℓ := by simp only [t, params]; positivity
  have : P.area (B ∩ O) g t (n ^ 2 * κ) D = t.ℓ * ∑ r ∈ D.names, ∫ ω in O ∩ g ⁻¹' D.cell r, (areas C v κ).1.at n r (P.η 1 ω) ∂P.Λ.law.restrict B +
      t.ℓ * ∑ r ∈ D.names, ∫ _ in O ∩ g ⁻¹' D.cell r, (areas C v κ).2.at n r 0 ∂P.Λ.law +
      2 * t.ℓ ^ 2 * ∑ r ∈ D.names, (t.a + r (0, 0)) * (P.Λ.law.restrict Oᶜ).real (g ⁻¹' D.cell r) := by
    simp only [area, mul_sum, ← sum_add_distrib, add_assoc]
    refine sum_congr rfl fun r _ => congrArg₂ _ ?_ ?_
    · obtain ⟨s, -, s'⟩ := h.bounded
      have i := (Integrable.of_bound h.other.aestronglyMeasurable s s').restrict (s := O ∩ g ⁻¹' D.cell r)
      rw [Measure.restrict_restrict (o.inter (m r)), Set.inter_comm _ B, ← Set.inter_assoc] at i ⊢
      rw [missed, mul_comm _ (P.Λ.law.real _), ← smul_eq_mul (P.Λ.law.real _), ← setIntegral_const, ← integral_sub (by fun_prop) (by fun_prop),
        ← integral_const_mul, ← integral_const_mul]
      congr; ext ω; simp only [t, params, Params.shift, Area.at, areas]; ring
    · rw [setIntegral_const, measureReal_restrict_apply (m r), ← measureReal_inter_add_sdiff o, Set.inter_comm, Set.sdiff_eq]
      simp only [t, params, Area.at, areas, smul_eq_mul]; ring
  replace a := a D cover; replace b := b D cover
  rw [abs_le] at a b c ⊢
  exact ⟨by linear_combination t.ℓ * (a.1 + b.1) + 2 * t.ℓ ^ 2 * c.1 - this, by linear_combination t.ℓ * (a.2 + b.2) + 2 * t.ℓ ^ 2 * c.2 + this⟩

variable [Uncountable k] [S.Growth] [Complete K]

theorem HasLaw.eventually_attains {ν'} (h : P.HasLaw B g ν ν') (a : Fin 2 → GaussianInt) (φ : ℝ) :
    ∀ᶠ C : ℝ in atTop, ∀ (v : ℂ) (c : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop, ∃ R ≥ 0, ∀ V, MeasurableSet (B ∩ good g (P.η 0) ε n ∩ V) → ∀ r : Chern,
      ‖r‖ ≤ ε * n ^ 2 + 1 → |r (0, 1)| ≤ C * n ^ 2 →
        P.Attains (B ∩ good g (P.η 0) ε n ∩ V) ((params C φ v n).shift (‖e‖ ^ 2) r) (n • a) (c / n ^ 2) (n ^ 2 * Complex.normSq (a 0)) R := by
  filter_upwards [P.eventually_attained h.bounded a φ] with C h v c
  refine (h v c).mono fun ε h => h.mono fun n ⟨R, z, h⟩ => ⟨R, z, fun V m r l u pos ι _ P₁ P₂ H w p b card => ?_⟩
  obtain ⟨sec, fin, eq, left, right, ranks⟩ := h _ m (fun _ i => i.1.1) (fun _ i => i.1.2.2) r l _ rfl pos ι P₁ P₂ H w p b card
  rw [← le_div_iff₀' p, ← div_mul_eq_mul_div] at left right
  exact ⟨⟨fin, eq, fun Y y => le_test (fin _) (y _) (sub_nonneg.2 (le_of_abs_le u)) (show 0 ≤ 2 * C * n ^ 2 by linarith [abs_nonneg (r (0, 1))]), left, right⟩, sec, ranks 0⟩

theorem HasLaw.tame {ν'} (h : P.HasLaw B g ν ν') (l : P.Λ.law.map g = ν) (m : MemLp id 2 ν) :
    Tame (P.Λ.law.restrict B) g (P.η 0) (P.η 1) ∧ (Tame P.Λ.law g (P.η 0) fun _ => 0) ∧ P.Λ.law.map (fun ω => (g ω, (0 : ℝ))) = ν.prod (.dirac 0) := by
  subst l
  have s : MemLp g 2 P.Λ.law := m.comp_of_map h.measurable.aemeasurable
  have n (j) : Measurable (P.η j) := Complex.measurable_re.comp ((measurable_pi_apply j).comp ((measurable_pi_apply j).comp P.measurable))
  have i : Integrable (P.η 0) P.Λ.law := ((P.labelled.integrable 0 0).comp_measurable P.measurable).re
  obtain ⟨b, l⟩ := h.bounded
  refine ⟨⟨inferInstance, h.measurable, n 0, n 1, s.restrict B, i.restrict, |b|, abs_nonneg b, ?_⟩,
    ⟨inferInstance, h.measurable, n 0, measurable_const, s, i, 0, by simp⟩, by rw [Measure.prod_dirac, Measure.map_map (by fun_prop) h.measurable]; rfl⟩
  filter_upwards [ae_restrict_mem h.event, ae_restrict_of_ae (ae_of_ae_map P.measurable.aemeasurable P.labelled.posSemidef)] with ω o p
  exact abs_le_abs_of_nonneg (open scoped ComplexOrder in (Complex.nonneg_iff.1 p.diag_nonneg).1) (l ⟨ω, o, rfl⟩)

theorem Degenerates.bell [Complete K₀] {ν' D} (h : P.Degenerates P₀ B B₀ m m₀ G₁ g₁ gr gr₂) (l : P.HasLaw B g ν ν') (l₀ : P₀.HasLaw B₀ γ ν₀ ν')
    (moments : Moments ν ν₀ D) (law : P.Λ.law.map g = ν) (law₀ : P₀.Λ.law.map γ = ν₀) : P.Bell P₀ B B₀ g γ := fun a φ => by
  obtain ⟨μ, cmp⟩ := h.compares
  obtain ⟨t, t', d⟩ := l.tame law moments.memLp
  obtain ⟨t₀, t₀', d₀⟩ := l₀.tame law₀ moments.memLp₀
  have := l.finite
  refine Eventually.frequently ?_
  filter_upwards [l.eventually_attains a φ, l₀.eventually_attains a φ, eventually_ge_atTop 3] with C att att₀ big v
  have hC : 0 < C := by linarith
  obtain ⟨c, μ', round⟩ := h.rounded v
  refine ⟨c, Eventually.frequently ?_⟩
  filter_upwards [att v c, att₀ v c, round, Ioc_mem_nhdsGT one_pos] with ε att att₀ round ⟨p, small⟩
  let κ := Complex.normSq (a 0)
  let ℓ : ℝ := (⌈‖(v : ℂ)‖⌉₊ + 2) ^ 2
  have lim := (((((t.tendsto_area t₀ moments l.law l₀.law p (areas C v κ).1 (by simp [areas])).add
    (t'.tendsto_area t₀' moments d d₀ p (areas C v κ).2 (by simp [areas]))).const_mul (2 * C * ℓ)).add
    ((((t'.tendsto_rank p).const_mul 28).add ((t₀'.tendsto_rank p).const_mul 26)).const_mul (4 * C ^ 2 * ℓ ^ 2))).add
    ((tendsto_const_div_atTop_nhds_zero_nat μ').const_mul (8 * C ^ 2))).eventually_le_const (u := 1 / 4) (by simp)
  refine round.mp ?_
  filter_upwards [att, att₀, lim, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 1,
    ((tendsto_pow_atTop four_ne_zero).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (48 * ℓ ^ 2 * μ / C ^ 2)] with n ⟨R, _, att⟩ ⟨R₀, hR, att₀⟩ lim one large round
  let T := params C φ v n
  have hn : (0 : ℝ) < n := by linarith
  have pos : 0 < T.A := by simp only [T, params]; positivity
  have ha : 0 < T.a := by simp only [T, params]; positivity
  obtain ⟨ξ, hξ, tiny⟩ := exists_pos_mul_lt (a := (1 / 4 : ℝ)) (by simp) (8 * C * ℓ)
  obtain ⟨δ, ⟨z, le⟩, ⟨-, le'⟩, err, area, area₀⟩ := (Eventually.and (Ioc_mem_nhdsGT one_pos) <| Eventually.and (Ioc_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / n ^ 3)) <|
    ((((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (T.A * (3 + 200 / ‖e‖ ^ 4) * R₀ + 4 * T.A * T.ℓ ^ 2 * (T.s + 2) + 12 * T.b * (T.A + 4 * T.ℓ ^ 2))).eventually_le_const
      (u := (n : ℝ) ^ 4 / 4) (by rw [mul_zero]; positivity)).filter_mono nhdsWithin_le_nhds).and <|
    (eventually_area (ν := g₁.law) t t' C φ κ ε v n hξ hC.le).and (eventually_area (ν := (P₀.Λ.map γ m₀).law) t₀ t₀' C φ κ ε v n hξ hC.le)).exists
  obtain ⟨ι, _, w, Y₀, Y, C₀, C₁, hw, card, tail, cover, cell₀, cell⟩ := round C φ (n • a) δ z
  have room (r : Chern) (i : r ∈ C₀.names ∨ r ∈ C₁.names) : (0 ≤ T.a + r (0, 0) ∧ T.a + r (0, 0) + δ ≤ T.A) ∧ |r (0, 1)| ≤ T.s := by
    have b (j) := abs_le.1 ((norm_le_pi_norm r j).trans (i.elim (fun i => (cell₀ r i).1) fun i => (cell r i).1))
    have : ε * n ^ 2 + 2 ≤ C * n ^ 2 := by linear_combination n ^ 2 * (small + big) + 2 * one_le_pow₀ (n := 2) one
    simp only [T, params, abs_le]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith only [b (0, 0), b (0, 1), this, le]
  have width (r : Chern) (i : r ∈ C₀.names ∨ r ∈ C₁.names) : |T.a + r (0, 0)| ≤ T.A := by rw [abs_of_nonneg (room r i).1.1]; linarith only [(room r i).1.2, z]
  obtain ⟨β, β₀, total, total₀, main⟩ := h.le (t := T) pos (cmp _ pos).choose_spec l.event l₀.event (t.measurableSet ε n) (t₀.measurableSet ε n) ha ha pos.le hR z le le'
    hw card tail (fun ω i j => (cover _ (.inr j)).not_ge i.1) (fun ω i j => (cover _ (.inl j)).not_ge i.1) room
    (fun r i => ⟨(cell₀ r i).2, att₀ _ ((l₀.event.inter (t₀.measurableSet ε n)).inter (m₀ (C₀.measurable r))) r (by grw [← le, (cell₀ r i).1]) (room r (.inl i)).2⟩)
    fun r i => ⟨(cell r i).2, att _ ((l.event.inter (t.measurableSet ε n)).inter (m (C₁.measurable r))) r (by grw [← le, (cell r i).1]) (room r (.inr i)).2⟩
  replace area := (abs_le.1 (area C₁ (fun r i => cover r (.inr i)) fun r i => width r (.inr i))).1
  replace area₀ := (abs_le.1 (area₀ C₀ (fun r i => cover r (.inl i)) fun r i => width r (.inl i))).2
  rw [show T.ℓ ^ 2 * μ * (4 * T.A / T.s ^ 3 + 2 * T.b / T.a ^ 3) = 12 * ℓ ^ 2 * μ / C ^ 2 by simp only [T, params, ℓ]; field_simp; ring] at main
  refine ⟨β, β₀, total, total₀, ?_⟩
  simp only [T, params, ℓ, κ, id, Function.comp] at main area area₀ err lim large tiny
  linear_combination main + 2 * C * n ^ 2 * (area + area₀) + err + n ^ 4 * (lim + tiny.le) + large / 4

end GaussianFoundations.Points.Construction.Poincare.Pair
