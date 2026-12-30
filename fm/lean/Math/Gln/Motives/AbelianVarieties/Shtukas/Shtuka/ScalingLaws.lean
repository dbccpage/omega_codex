import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.RescaledMarks
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.RepresentationVirtualLattice
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AlmostAll
import Gln.Motives.AbelianVarieties.Shtukas.State.Basic
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Shtuka.Laws
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Scaling Filter Topology Real

theorem exists_le_of_integral {f : GalQ → ℝ} {H G : Subgroup GalQ} (oH : IsOpen (H : Set GalQ)) (oG : IsOpen (G : Set GalQ))
    (inv : ∀ σ, ∀ g ∈ H, f (σ * g) = f σ) (pos : ∀ σ, 0 ≤ f σ) : ∃ σ ∈ G, f σ ≤ G.index * ∫ σ, f σ ∂haar := by
  have c : Continuous f := IsLocallyConstant.continuous <| (IsLocallyConstant.iff_exists_open f).2 fun σ =>
    ⟨(σ⁻¹ * ·) ⁻¹' H, oH.preimage (by fun_prop), by simp, fun τ h => by simpa using inv σ _ h⟩
  have int : Integrable f haar := c.integrable_of_hasCompactSupport (.of_compactSpace f)
  obtain ⟨σ, h, le⟩ := exists_le_setAverage (oG.measure_ne_zero haar ⟨1, G.one_mem⟩) (measure_ne_top _ _) int.integrableOn
  refine ⟨σ, h, le.trans ?_⟩
  rw [setAverage_eq, haar_subgroup oG, inv_inv, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral int (.of_forall pos)) (Nat.cast_nonneg _)

section One
variable {W : HeightedPlaceSystem} {Ω : Type} [Finite Ω] [Nonempty Ω] {K : Level} {κ p j : ℕ} {B M H s x : ℝ} {w w' : Weight}

theorem exists_colour {y z : GalQ → W.Flag Ω} {ω : W.Place} {Δ : ℝ} {G : Subgroup GalQ} (oG : IsOpen (G : Set GalQ))
    (hB : 0 < B) (hM : 0 < M) (le : 4 * B ^ 2 * G.index ≤ M) (cy : ∀ σ, (y σ ∈ Set.Icc (GaussianFoundations.Flag.const (-B)) (GaussianFoundations.Flag.const B))) (cz : ∀ σ, (z σ ∈ Set.Icc (GaussianFoundations.Flag.const (-B)) (GaussianFoundations.Flag.const B)))
    (iy : ∀ σ, ∀ g ∈ K.H, y (σ * g) = y σ) (iz : ∀ σ, ∀ g ∈ K.H, z (σ * g) = z σ)
    (h : ∫ σ, distOneAt W ω Δ (aff B (y σ)) (aff B (z σ)) ∂haar ≤ M⁻¹) :
    ∃ σ ∈ G, dist ((W.red ω Δ).flag (y σ)) ((W.red ω Δ).flag (z σ)) ≤ 1 := by
  obtain ⟨σ, hσ, e⟩ := exists_le_of_integral (f := fun σ => distOneAt W ω Δ (aff B (y σ)) (aff B (z σ)))
    (H := K.H.toSubgroup) K.H.isOpen oG (fun σ g hg => by simp only [iy σ g hg, iz σ g hg]) fun _ => d1_nonneg _ _
  refine ⟨σ, hσ, (sq_le_one_iff₀ dist_nonneg).1 ?_⟩
  have cap {y : W.Flag Ω} (h : y ∈ Set.Icc (GaussianFoundations.Flag.const (-B)) (GaussianFoundations.Flag.const B)) : ((W.red ω Δ).flag y) ∈ Set.Icc (GaussianFoundations.Flag.const (-B)) (GaussianFoundations.Flag.const B) := by
    rw [← FiniteCoverTheory.Flags.InCap.clip_eq_self_of_mem_Icc h, System.Hom.flag_truncate]; exact clip_mem_Icc_const _ (by linarith)
  replace e := e.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  rw [distOneAt_aff W hB, inv_mul_le_iff₀ (by positivity)] at e
  calc _ ≤ (B - -B) * distOneAt W ω Δ (y σ) (z σ) := dist_sq_cap (cap (cy σ)) (cap (cz σ))
    _ ≤ (B - -B) * (2 * B * (G.index * M⁻¹)) := mul_le_mul_of_nonneg_left e (by linarith)
    _ = 4 * B ^ 2 * G.index / M := by ring
    _ ≤ 1 := (div_le_one hM).2 le

omit [Finite Ω] [Nonempty Ω] in
theorem graph_eq {C : GalQ → W.Flag Ω} (e : w.d = K.density x) (σ : GalQ) :
    graph W K C x s σ = W.avg w s fun v => C (v.frob * σ) := by
  rw [graph, ← e]; rfl

theorem good_of_density {v : AlgebraicPrime} (h : K.density x v ≠ 0) : K.Good v.p := by
  classical
  unfold Level.density at h
  split_ifs at h with m
  · exact (Finset.mem_filter.1 m).2
  · exact (h rfl).elim

theorem marks_frob {α : Sort*} {C : GalQ → α} (e : w.d = K.density x) (inv : ∀ σ, ∀ g ∈ K.H, C (σ * g) = C σ) (σ : GalQ) :
    w.Marks fun v => C (v.frob * σ) := by
  have left (τ g : GalQ) (hg : g ∈ K.H) (τ') : C (τ * g * τ') = C (τ * τ') := by
    simpa [mul_assoc] using inv (τ * τ') _ (K.H.isNormal'.conj_mem' g hg τ')
  refine ⟨K.H.toOpenSubgroup, fun g hg v hv => ?_⟩
  have gd := good_of_density (e ▸ hv)
  refine (Galois.Unram.frob_smul (S := K.S) (H := K.H.toSubgroup) (fun v h σ => K.unram v σ h) (f := fun τ => C (τ * σ))
    (fun τ k hk => left τ k hk σ) gd.1 gd.2.2 g).trans ?_
  rw [left _ _ (inv_mem hg), mul_assoc]
  simpa using left 1 g hg (v.frob * σ)

variable [HeightAverageLaws]

theorem exists_dist_horizontal_frob_le_one (law : Scaling.Laws W κ) {C : AlgebraicPrime → W.Flag Ω} (hB : 0 < B) (hs : 0 < s) (sees : K.Sees C)
    (cap : ∀ v, (C v ∈ Set.Icc (GaussianFoundations.Flag.const (-B)) (GaussianFoundations.Flag.const B))) (m : Scaling.Marks W K p M H w fun v => aff B (C v)) (hH : H ≤ 2 * B * s / M ^ κ) :
    Mostly W p M H fun ω => ∀ (j : ℕ), ∀ Δ ≤ 2 * B * s / M ^ κ, ∀ G : Subgroup GalQ, IsOpen (G : Set GalQ) →
      4 * B ^ 2 * G.index ≤ M → ∃ σ ∈ G, dist ((W.red ω Δ).flag (horizontal W w C s σ))
        ((W.red ω Δ).flag (horizontal W w C (p ^ j * s) ((W.frob ω ^ j)⁻¹ * σ))) ≤ 1 := by
  obtain ⟨E, a, b, c, h⟩ := law.hor m (s := 2 * B * s) (by positivity) hH
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 m.good.1.pos
  have loc := locConst_of_sees sees
  refine ⟨E, a, b, c, fun ω hω hc j Δ hΔ G o le => exists_colour (K := K) o hB (by linarith [m.two]) le
    (inCap_horizontal W hs loc cap) (fun _ => inCap_horizontal W (by positivity) loc cap _)
    (fun σ g hg => horizontal_mul W m.sees_d sees σ hg)
    (fun σ g hg => by rw [← mul_assoc]; exact horizontal_mul W m.sees_d sees _ hg) ?_⟩
  have := h ω hω hc j Δ hΔ
  rw [mul_left_comm] at this
  simpa only [horizontal_aff W hB hs loc, horizontal_aff W hB (s := p ^ j * s) (by positivity) loc] using this

theorem exists_dist_graph_frob_le_one (law : Scaling.Laws W κ) {C : GalQ → W.Flag Ω} (hB : 1 ≤ B) (hs : 0 < s) (two : 2 ≤ M) (cost : K.cost ≤ M)
    (good : K.Good p) (lp : log p ≤ M) (hx : M ^ κ ≤ x) (lx : log (p ^ j * x) ≤ M)
    (e : w.d = K.density x) (e' : w'.d = K.density (p ^ j * x)) (inv : ∀ σ, ∀ g ∈ K.H, C (σ * g) = C σ)
    (cap : ∀ σ, (C σ ∈ Set.Icc (GaussianFoundations.Flag.const (-B)) (GaussianFoundations.Flag.const B))) (ht : ∀ σ, W.height (C σ) ≤ .ofReal (s / M ^ κ)) :
    Mostly W p M 1 fun ω => ∀ Δ ≤ s / M ^ κ, ∀ G : Subgroup GalQ, IsOpen (G : Set GalQ) →
      4 * B ^ 2 * G.index ≤ M → ∃ σ ∈ G, dist ((W.red ω Δ).flag (graph W K C x s σ))
        ((W.red ω Δ).flag (graph W K C (p ^ j * x) (p ^ j * s) ((W.frob ω ^ j)⁻¹ * σ))) ≤ 1 := by
  have B0 : 0 < B := by linarith
  have big : s / M ^ κ ≤ 2 * B * s / M ^ κ := by gcongr; nlinarith
  obtain ⟨E, a, b, c, h⟩ := law.gra (C := fun σ => aff B (C σ)) (s := 2 * B * s) two cost good lp hx lx (by positivity)
    (fun g hg σ => congrArg (aff B) (by simpa [mul_assoc] using inv σ _ (K.H.isNormal'.conj_mem' g hg σ)))
    (fun σ => inCap_aff B0 (cap σ)) fun σ => (height_aff W B0 (ht σ)).trans <| ENNReal.ofReal_le_ofReal <|
      (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (by linarith))).trans big
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 good.1.pos
  have hs' : 0 < (p : ℝ) ^ j * s := by positivity
  refine ⟨E, a, b, c, fun ω hω hc Δ hΔ G o le => exists_colour (K := K) o B0 (by linarith) le
    (fun σ => by rw [graph_eq e]; exact W.inCap_avg hs (marks_frob e inv _) fun _ _ => cap _)
    (fun σ => by rw [graph_eq e']; exact W.inCap_avg hs' (marks_frob e' inv _) fun _ _ => cap _)
    (fun σ g hg => by simp only [graph, ← mul_assoc, inv _ g hg])
    (fun σ g hg => by simp only [graph, ← mul_assoc, inv _ g hg]) ?_⟩
  have := h ω hω hc Δ (hΔ.trans big)
  rw [mul_left_comm _ (2 * B)] at this
  simpa only [graph_eq e, graph_eq e', avg_aff W B0 hs (marks_frob e inv _), avg_aff W B0 hs' (marks_frob e' inv _)] using this

end One

variable {W : HeightedPlaceSystem} {I : Index}

theorem above_le_of {p : ℕ} {E : Set W.Place} {P : W.Place → Prop} (h : ∀ ω ∉ E, W.char ω = p → P ω) :
    W.above p {ω | ¬ P ω} ≤ W.above p E := by
  refine measure_mono_ae ?_
  have m : MeasurableSet {ω | W.char ω = p} := (measurable_fst.comp W.law.measurable) (measurableSet_singleton p)
  filter_upwards [(ae_restrict_mem m : ∀ᵐ ω ∂W.above p, _)] with ω c n
  by_contra e
  exact n (h ω e c)

theorem nearly_of_le {α : Type*} [MeasurableSpace α] [Nonempty α] {μ : I → Measure α} {P : I → α → Prop} (c : ℝ)
    (h : ∀ᶠ i in I.𝒰, μ i {ω | ¬ P i ω} ≤ .ofReal (c / I.U i)) : ∀ᶠ ω in I.nearly μ, ∀ᶠ i in I.𝒰, P i (ω i) := by
  refine Index.nearly_eventually_iff_le.2 fun ε hε => ?_
  filter_upwards [h, (I.tendsto_div c).eventually_le_const hε] with i a b using a.trans (ENNReal.ofReal_le_ofReal b)

theorem eventually_le_sqrt (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in I.𝒰, c ≤ ε * √(I.U i) :=
  (I.tendsto_sqrt.const_mul_atTop hε).eventually_ge_atTop c

theorem nonempty_place (W : HeightedPlaceSystem) : Nonempty W.Place := by
  by_contra! h
  have := W.law.measure_preimage (s := {0} ×ˢ .univ) ((measurableSet_singleton 0).prod .univ).nullMeasurableSet
  rw [Set.eq_empty_of_isEmpty (_ ⁻¹' _), Measure.prod_prod] at this
  simp [countPrimes] at this

variable [HeightAverageLaws] {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]

theorem eventually_dist_clip_le_of_tame {y z : ∀ i, W.Flag (Ω i)} (t : I.Tame y) (h : ∀ ε > 0, ∀ᶠ i in I.𝒰, dist (y i) (z i) ≤ ε * √(I.U i)) :
    ∀ ε > 0, ∀ᶠ i in I.𝒰, dist (y i) (clip (z i) (-I.U i) (I.U i)) ≤ ε * √(I.U i) := by
  intro ε hε
  obtain ⟨b, hb, e⟩ := t (ε / 3) (by positivity)
  filter_upwards [e, h (ε / 3) (by positivity), I.tendsto_sqrt.eventually_ge_atTop b] with i e h le
  have p := I.sqrt_pos i
  have l : b * √(I.U i) ≤ I.U i := by nlinarith [I.sq_sqrt i]
  have c : clip (y i) (-(b * √(I.U i))) (b * √(I.U i)) ∈ Set.Icc (GaussianFoundations.Flag.const (-I.U i)) (GaussianFoundations.Flag.const (I.U i)) :=
    FiniteCoverTheory.Flags.InCap.mono (clip_mem_Icc_const _ (by nlinarith)) (neg_le_neg l) l
  generalize clip (y i) (-(b * √(I.U i))) (b * √(I.U i)) = u at e c
  have := dist_truncation_le u (z i) (-I.U i) (I.U i)
  rw [FiniteCoverTheory.Flags.InCap.clip_eq_self_of_mem_Icc c] at this
  linarith [dist_triangle (y i) u (clip (z i) (-I.U i) (I.U i)), dist_triangle_left u (z i) (y i)]

omit [HeightAverageLaws] in
theorem dist_of_same {y z : ∀ i, W.Flag (Ω i)} (h : (W.generic I).Same y z) :
    ∀ ε > 0, ∀ᶠ i in I.𝒰, dist (y i) (z i) ≤ ε * √(I.U i) := by
  intro ε hε
  obtain ⟨c, e⟩ := (h ε hε).exists
  have id (i) (y : W.Flag (Ω i)) : ((W.generic I).red c i).flag y = y := push_id y
  filter_upwards [e] with i e
  rwa [id, id] at e

theorem exists_capped {y : ∀ i, W.Flag (Ω i)} {H : I → ℝ} (t : I.Tame y) (h : W.HeightLE y H) :
    ∃ z : ∀ i, W.Flag (Ω i), (∀ ε > 0, ∀ᶠ i in I.𝒰, dist (y i) (z i) ≤ ε * √(I.U i)) ∧
      (∀ i, (z i ∈ Set.Icc (GaussianFoundations.Flag.const (-I.U i)) (GaussianFoundations.Flag.const (I.U i)))) ∧ ∀ᶠ i in I.𝒰, W.height (z i) ≤ .ofReal (H i * √(I.U i)) := by
  obtain ⟨z, e, h⟩ := h
  exact ⟨_, eventually_dist_clip_le_of_tame t (dist_of_same e), fun i => clip_mem_Icc_const _ (by linarith [I.U_pos i]),
    h.mono fun i => (W.height_clip_le₂ _ _ _).trans⟩

theorem poly_log {m : I → ℝ} (h : I.Moderate m) : ∃ M : I → ℝ, I.Poly M ∧ (∀ i, 0 ≤ M i) ∧ ∀ᶠ i in I.𝒰, log (m i) ≤ M i := by
  obtain ⟨a, ha, e⟩ := h.exists_log_le
  exact ⟨_, (Index.Poly.const a).mul .unit, fun i => mul_nonneg ha.le (I.U_nonneg i), e⟩

theorem graph_law [hW : W.HasScaling] {K : I → Level} {p j : I → ℕ} {x s Δ B : I → ℝ} {C : ∀ i, GalQ → W.Flag (Ω i)}
    {G : I → Subgroup GalQ} {c : ℕ} (cost : I.Poly fun i => (K i).cost) (good : ∀ᶠ i in I.𝒰, (K i).Good (p i))
    (mp : I.Moderate fun i => p i) (mj : I.Moderate fun i => (p i : ℝ) ^ j i) (hx : I.Admissible x) (hs : ∀ i, 0 < s i)
    (hw : ∀ᶠ i in I.𝒰, ∃ w : Weight, w.d = (K i).density (x i))
    (hw' : ∀ᶠ i in I.𝒰, ∃ w : Weight, w.d = (K i).density (p i ^ j i * x i))
    (inv : ∀ᶠ i in I.𝒰, ∀ σ, ∀ g ∈ (K i).H, C i (σ * g) = C i σ) (pB : I.Poly B) (hB : ∀ i, 1 ≤ B i)
    (cap : ∀ᶠ i in I.𝒰, ∀ σ, (C i σ ∈ Set.Icc (GaussianFoundations.Flag.const (-B i)) (GaussianFoundations.Flag.const (B i))))
    (ht : ∀ k : ℕ, ∀ᶠ i in I.𝒰, ∀ σ, W.height (C i σ) ≤ .ofReal (s i / I.U i ^ k))
    (hΔ : ∀ k : ℕ, ∀ᶠ i in I.𝒰, Δ i * I.U i ^ k ≤ s i)
    (hG : ∀ᶠ i in I.𝒰, IsOpen (G i : Set GalQ) ∧ (G i).index ≤ c) :
    ∀ᶠ ω in I.nearly fun i => W.above (p i), ∃ σ : I → GalQ, (∀ᶠ i in I.𝒰, σ i ∈ G i) ∧
      (W.fibre I ω Δ).Same (fun i => graph W (K i) (C i) (x i) (s i) (σ i))
        fun i => graph W (K i) (C i) (p i ^ j i * x i) (p i ^ j i * s i) ((W.frob (ω i) ^ j i)⁻¹ * σ i) := by
  have := nonempty_place W
  obtain ⟨κ, law⟩ := hW.laws
  obtain ⟨M₁, p₁, n₁, l₁⟩ := poly_log mp
  obtain ⟨M₂, p₂, n₂, l₂⟩ := poly_log (mj.mul hx.negligible.moderate)
  obtain ⟨k₀, l₀⟩ := cost
  obtain ⟨k, hk⟩ := ((((p₁.add p₂).add (Index.Poly.unit.pow k₀)).add
    (((Index.Poly.const 4).mul (pB.pow 2)).mul (.const c))).add .unit).add (.const 2)
  have key := nearly_of_le (μ := fun i => W.above (p i)) (P := fun i ω => ∃ σ ∈ G i,
      dist ((W.red ω (Δ i)).flag (graph W (K i) (C i) (x i) (s i) σ)) ((W.red ω (Δ i)).flag
        (graph W (K i) (C i) (p i ^ j i * x i) (p i ^ j i * s i) ((W.frob ω ^ j i)⁻¹ * σ))) ≤ 1) 1 <| by
    filter_upwards [hk, l₀, l₁, l₂, good, hw, hw', inv, cap, ht (k * κ), hΔ (k * κ), hG, hx.large (k * κ)]
      with i hk l₀ l₁ l₂ good ⟨w, e⟩ ⟨w', e'⟩ inv cap ht hΔ hG hx
    rw [pow_mul] at ht hΔ hx
    replace hk := le_of_abs_le hk
    replace l₀ := le_of_abs_le l₀
    have U := I.U_pos i
    have := n₁ i
    have := n₂ i
    have : 0 ≤ I.U i ^ k₀ := by positivity
    have : 0 ≤ 4 * B i ^ 2 * c := by positivity
    have : 4 * B i ^ 2 * (G i).index ≤ 4 * B i ^ 2 * c := by gcongr; exact hG.2
    obtain ⟨E, -, le, -, h⟩ := exists_dist_graph_frob_le_one (M := I.U i ^ k) law (hB i) (hs i) (by linarith) (by linarith) good (by linarith) hx
      (by linarith) e e' inv cap ht
    refine (above_le_of fun ω a b => h ω a b _ ((le_div_iff₀ (by positivity)).2 hΔ) _ hG.1 (by linarith)).trans
      (le.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [one_div]; exact inv_anti₀ U (by linarith)
  filter_upwards [key] with ω h
  obtain ⟨σ, h⟩ := I.skolem h
  refine ⟨σ, h.mono fun _ h => h.1, HeightedPlaceSystem.SameAt.same fun ε hε => ?_⟩
  filter_upwards [h, eventually_le_sqrt (I := I) 1 hε] with i a b using a.2.trans b

end ShtukaTheory.Shtuka.Laws
