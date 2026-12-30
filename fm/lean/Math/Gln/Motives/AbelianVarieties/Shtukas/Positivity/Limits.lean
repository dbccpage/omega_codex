import Gln.Motives.AbelianVarieties.Shtukas.Noise.Basic
import Gln.Motives.AbelianVarieties.Shtukas.Average.Defs
import Gln.Motives.AbelianVarieties.Shtukas.State.TameFlags
import Gln.Motives.AbelianVarieties.Shtukas.Chart.Product
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AlmostAll
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Positive.Limits
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology Fibre Index MeasureTheory
variable [NoisesExist] [StateTheory] [HeightAverageLaws] {W : HeightedPlaceSystem} {I : Index}

local instance : ((𝓝[>] (0 : ℝ)).curry (I.𝒰 : Filter I)).NeBot :=
  ⟨fun h => by simpa using eventually_curry_iff.1 (eventually_false_iff_eq_bot.2 h) |>.exists.choose_spec.exists⟩

theorem size_quot {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] (h : I.Sample X) (D : ∀ i, AddSubgroup (X i)) :
    I.Normed fun i => W.quot (D i) := (ShtukaTheory.State.tame_quot (S := fun _ => W.toSystem) h D).normed

theorem egorov {X : Type} [AddCommGroup X] [Finite X] (μ : Measure W.Place) [IsFiniteMeasure μ] (y : W.Flag X) :
    Tendsto (fun δ => μ {ω | ∃ D, GaussianFoundations.Flag.pair ((W.red ω δ).flag y) ((W.red ω δ).flag (W.quot D)) + 1 <
      GaussianFoundations.Flag.pair ((W.red ω 0).flag y) ((W.red ω 0).flag (W.quot D))}) (𝓝[>] 0) (𝓝 0) := by
  rw [← measure_empty (μ := μ)]
  refine tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure _ μ (fun δ => ?_) fun ω => ?_
  · rw [Set.ofPred_exists]
    exact .iUnion fun D => measurableSet_lt ((W.measurable_pair _ _ measurable_const).add_const _)
      (W.measurable_pair _ _ measurable_const)
  · filter_upwards [eventually_all.2 fun D => (W.tendsto_pair ω y (W.quot D)).eventually_const_lt (sub_one_lt _)] with δ h
    exact iff_false_intro fun ⟨D, k⟩ => by linarith [h D]

theorem exists_depth {κ : Type} [Countable κ] {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    (μ : Measure W.Place) [IsFiniteMeasure μ] (Y : κ → ∀ i, W.Flag (X i)) (st : ∀ k, (W.generic I).State (Y k)) :
    ∃ δ₀ : I → ℝ, (∀ i, 0 < δ₀ i) ∧ ∀ δ : I → ℝ, δ ≤ δ₀ → ∀ᶠ ω in I.nearly fun _ => μ, ∀ k (X' : I → Type)
      [∀ i, AddCommGroup (X' i)] (f : ∀ i, X i →+ X' i), (W.fibre I ω δ).rk (Y k) f = (W.fibre I ω 0).rk (Y k) f := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat κ
  let T (i : I) : Finset κ := (Finset.range ⌈I.U i⌉₊).preimage e he.injOn
  have (i : I) := (((tendsto_finsetSum (T i) fun k _ => egorov μ (Y k i)).eventually_le_const
    (u := .ofReal (I.U i)⁻¹) (by have := I.one_le i; simp; linarith)).and self_mem_nhdsWithin).exists
  choose δ₀ small pos using this
  refine ⟨δ₀, pos, fun δ le => ⟨_, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.tendsto_ofReal I.tendsto.inv_tendsto_atTop) (fun _ => bot_le)
    fun i => (measure_biUnion_finset_le _ _).trans (small i), fun ω good k X' _ f => ?_⟩⟩
  have nY := (st k).tame.normed
  have nq := size_quot (W := W) (st k).sample fun i => (f i).ker
  have key : (W.fibre I ω δ₀).rk (Y k) f ≤ (W.fibre I ω 0).rk (Y k) f := by
    refine neg_le_neg (le_of_forall_pos_le_add fun ε hε => le_of_tendsto_of_tendsto
      ((W.fibre I ω 0).tendsto_curry nY nq) (((W.fibre I ω δ₀).tendsto_curry nY nq).add_const ε) ?_)
    refine eventually_curry_iff.2 ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with c hc
    filter_upwards [good, I.tendsto.eventually_gt_atTop (e k), I.tendsto.eventually_ge_atTop ε⁻¹] with i g hk hU
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at g
    have g := g k (by simpa [T, Nat.lt_ceil] using hk) (f i).ker
    have a := W.antitone_pair (ω i) (Y k i) (W.quot (f i).ker) (mul_le_of_le_one_left (le_of_lt (pos i)) hc.2.le)
    have U : 0 < I.U i := by linarith [I.one_le i]
    rw [div_add' _ _ _ U.ne', div_le_div_iff_of_pos_right U]
    rw [inv_le_iff_one_le_mul₀' hε] at hU
    change GaussianFoundations.Flag.pair ((W.red (ω i) (c * 0)).flag _) ((W.red (ω i) (c * 0)).flag _) ≤
      GaussianFoundations.Flag.pair ((W.red (ω i) (c * δ₀ i)).flag _) ((W.red (ω i) (c * δ₀ i)).flag _) + _
    rw [mul_zero]
    dsimp only at a ⊢
    linarith
  have fin {Δ Δ' : I → ℝ} (C) (h0 : 0 ≤ C) (l : ∀ i, Δ' i ≤ C * Δ i) :=
    (W.fibre_finer ω C h0 (.of_forall l)).rk_le ((W.generic_finer _).state (st k)) f
  exact le_antisymm ((fin 1 zero_le_one fun i => by simpa using le i).trans key) (fin 0 le_rfl (by simp))

section
variable {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {φ : W.Fibre I}
  {Y : ∀ i, W.Flag (X i)}

theorem rk_close (h : φ.State Y) (f : ∀ i, X i →+ X' i) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ η in 𝓝[>] 0, ∀ Z, φ.State Z →
    (∀ᶠ i in I.𝒰, dist (Y i) (Z i) ≤ η * √(I.U i)) → |φ.rk Z f - φ.rk Y f| ≤ ε := by
  have := h.finite
  have nq := size_quot (W := W) h.sample fun i => (f i).ker
  obtain ⟨C, hC⟩ := id nq
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (((continuous_mul_const C).tendsto' 0 0 (zero_mul _)).eventually_le_const hε)] with η (h0 : 0 < η) (le : η * C ≤ ε) Z k d
  rw [Fibre.rk, Fibre.rk, neg_sub_neg]
  refine le_of_tendsto ((φ.tendsto_curry h.tame.normed nq).sub (φ.tendsto_curry k.tame.normed nq)).abs
    (eventually_curry_iff.2 (.of_forall fun c => ?_))
  filter_upwards [d, hC] with i d hC
  have U : 0 < I.U i := by linarith [I.one_le i]
  rw [← sub_div, abs_div, abs_of_pos U, div_le_iff₀ U]
  refine (abs_pair_sub_left _ _ _).trans ?_
  rw [System.Hom.size_flag]
  calc _ ≤ η * √(I.U i) * (C * √(I.U i)) :=
        mul_le_mul (((φ.red c i).dist_flag_le _ _).trans d) hC (GaussianFoundations.Flag.norm_nonneg _) (by positivity)
    _ = η * C * I.U i := by linear_combination η * C * Real.mul_self_sqrt U.le
    _ ≤ _ := by gcongr

theorem inf_ker_eq (h : φ.State Y) (g : ∀ i, X i →+ X' i) {C : AddSubgroup (φ.E X)}
    (near : ∀ η > 0, ∃ Z, φ.State Z ∧ (∀ᶠ i in I.𝒰, dist (Y i) (Z i) ≤ η * √(I.U i)) ∧ φ.N Z ⊓ (φ.hom g).ker = C) :
    φ.N Y ⊓ (φ.hom g).ker = C := by
  have := h.finite
  have dA := h.def_N.inf_ker g
  have dC : Def C := by obtain ⟨Z, k, -, rfl⟩ := near 1 one_pos; exact k.def_N.inf_ker g
  have key (ε : ℝ) (hε : 0 < ε) : max (dim (φ.N Y ⊓ (φ.hom g).ker)) (dim C) ≤ dim (φ.N Y ⊓ (φ.hom g).ker ⊓ C) + ε := by
    obtain ⟨η, h0, a, b⟩ := (eventually_mem_nhdsWithin.and ((rk_close h (fun i => .id (X i)) (half_pos hε)).and
      (rk_close (h.oplus h) (fun i => (AddMonoidHom.id (X i)).coprod (.id _)) (half_pos hε)))).exists
    obtain ⟨Z, k, d, rfl⟩ := near η h0
    have a := abs_le.1 (a Z k d)
    have b := abs_le.1 (b _ (h.oplus k) (d.mono fun i d => (W.dist_oplus_le _ _ _ _).trans (by simpa using d)))
    rw [← h.dim_N, ← k.dim_N] at a
    rw [← h.dim_sup k, ← h.dim_sup h, sup_idem] at b
    have dI := h.def_N.inf k.def_N
    have m := HasDim.modular h.def_N k.def_N
    have m₁ := HasDim.modular dA dI
    have m₂ := HasDim.modular dC dI
    have l₁ := (dA.sup dI).dim_mono h.def_N (sup_le inf_le_left inf_le_left)
    have l₂ := (dC.sup dI).dim_mono k.def_N (sup_le inf_le_left inf_le_right)
    have i₁ := (dA.inf dI).dim_mono (dA.inf dC) fun y a => ⟨a.1, a.2.2, a.1.2⟩
    have i₂ := (dC.inf dI).dim_mono (dA.inf dC) fun y a => ⟨⟨a.2.1, a.1.2⟩, a.1⟩
    exact max_le (by linarith [a.1, b.2]) (by linarith [a.1, b.2])
  have le := max_le_iff.1 (le_of_forall_pos_le_add key)
  exact ((dA.inf dC).eq_of_dim_le dA inf_le_left le.1).symm.trans ((dA.inf dC).eq_of_dim_le dC inf_le_right le.2)

end
end ShtukaTheory.Positive.Limits
