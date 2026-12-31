import Mathlib

noncomputable section
namespace GaussianFoundations.Galois.Example
open MeasureTheory ProbabilityTheory Filter Topology Set
variable {C A T J : Type}

def share (s : Set C) : ℝ := s.ncard / Nat.card C

theorem share_mono [Finite C] {s t : Set C} (l : s ⊆ t) : share s ≤ share t := by unfold share; gcongr; exact toFinite _

theorem share_fst [Finite A] [Nonempty A] (s : Set C) : share (Prod.fst ⁻¹' s : Set (C × A)) = share s := by
  simp [share, ← prod_univ, mul_div_mul_right, Nat.card_pos.ne']

theorem exists_matching [Finite C] [Fintype A] (a b : C → A) :
    ∃ π : Equiv.Perm C, share {x | a (π x) ≠ b x} ≤ ∑ k, |share (a ⁻¹' {k}) - share (b ⁻¹' {k})| := by
  classical
  obtain ⟨π, best⟩ := Finite.exists_min fun π : Equiv.Perm C => {x | a (π x) ≠ b x}.ncard
  let D := {x | a (π x) ≠ b x}
  have key {x y} (p : x ∈ D) (q : y ∈ D) : a (π y) ≠ b x := fun e =>
    (best (π * .swap x y)).not_gt (ncard_lt_ncard ⟨fun z => by simp only [mem_ofPred_eq, Equiv.Perm.mul_apply, D] at *; grind,
      fun h => h p (by simpa)⟩)
  have h k : ((D ∩ b ⁻¹' {k}).ncard : ℝ) ≤ |((a ⁻¹' {k}).ncard : ℝ) - (b ⁻¹' {k}).ncard| := by
    obtain e | ⟨x, p, rfl⟩ := (D ∩ b ⁻¹' {k}).eq_empty_or_nonempty
    · simp [e]
    have l : (a ⁻¹' {b x}).ncard ≤ (b ⁻¹' {b x} \ D).ncard := ncard_le_ncard_of_injOn π.symm
      (fun y (e : a y = b x) => by have := @key x (π.symm y) p; simp_all [D]) π.symm.injective.injOn
    rw [abs_sub_comm, ← ncard_inter_add_ncard_sdiff_eq_ncard (b ⁻¹' _) D, inter_comm]
    exact le_trans (by push_cast; linarith [(Nat.cast_le (α := ℝ)).2 l]) (le_abs_self _)
  refine ⟨π, ?_⟩
  simp only [share, ← sub_div, abs_div, Nat.abs_cast, ← Finset.sum_div]; gcongr
  refine le_trans ?_ (Finset.sum_le_sum fun k _ => h k)
  norm_cast; convert ncard_iUnion_le_of_fintype fun k => D ∩ b ⁻¹' {k}; ext; simp [D]

variable [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]

theorem ae_tendsto_share {V : Set T} (m : MeasurableSet V) :
    ∀ᵐ t ∂Measure.infinitePi fun _ : ℕ => μ, Tendsto (fun n => share {x : Fin n | t x ∈ V}) atTop (𝓝 (μ.real V)) := by
  classical
  have p := measurePreserving_eval_infinitePi fun _ : ℕ => μ
  have f : Measurable (V.indicator (1 : T → ℝ)) := measurable_one.indicator m
  filter_upwards [strong_law_ae_real (μ := .infinitePi fun _ : ℕ => μ) (fun n t => V.indicator 1 (t n))
    ((p 0).integrable_comp_of_integrable ((integrable_const (1 : ℝ)).indicator m))
    (fun _ _ => (iIndepFun_infinitePi fun _ => f).indepFun)
    fun n => IdentDistrib.comp ⟨(p n).aemeasurable, (p 0).aemeasurable, (p n).map_eq.trans (p 0).map_eq.symm⟩ f] with t h
  convert h using 2 with n
  · rw [Finset.sum_range]; simp [share, indicator_apply, ncard_eq_toFinset_card']
  · rw [← integral_indicator_one m, ← integral_map (p 0).aemeasurable f.aestronglyMeasurable, (p 0).map_eq]

theorem exists_sample (𝒱 : Finset {V : Set T // MeasurableSet V}) (s : Finset J) {f : J → T → T} (h : ∀ j, MeasurePreserving (f j) μ μ)
    {ε : ℝ} (e : 0 < ε) : ∃ (n : ℕ) (t : Fin (n + 1) → T), (∀ V ∈ 𝒱, |share (t ⁻¹' V) - μ.real V| ≤ ε) ∧
      ∀ j, ∃ π : Equiv.Perm (Fin (n + 1)), j ∈ s → share {x | ¬∀ V ∈ 𝒱, t (π x) ∈ V.1 ↔ f j (t x) ∈ V.1} ≤ ε := by
  classical
  let c (x : T) (V : 𝒱) := x ∈ V.1.1
  have m k : MeasurableSet (c ⁻¹' {k}) := (Measurable.of_eval fun V : 𝒱 => V.1.2.mem : Measurable c) (.singleton k)
  obtain ⟨t, t1, t2, t3⟩ := ((𝒱.eventually_all.2 fun V _ => ae_tendsto_share μ V.2).and <|
    (eventually_all.2 fun k => ae_tendsto_share μ (m k)).and <|
    s.eventually_all.2 fun j _ => eventually_all.2 fun k => ae_tendsto_share μ ((h j).measurable (m k))).exists
  obtain ⟨n, a, b⟩ := ((tendsto_add_atTop_nat 1).eventually <|
    (𝒱.eventually_all.2 fun V v => (t1 V v).eventually (Metric.closedBall_mem_nhds _ e)).and <|
    s.eventually_all.2 fun j i => (tendsto_finsetSum .univ fun k _ => ((t2 k).sub (t3 j i k)).abs).eventually_le_const (u := ε)
      (by simpa [(h j).measureReal_preimage (m _).nullMeasurableSet])).exists
  refine ⟨n, fun x => t x, a, fun j => ?_⟩
  obtain ⟨π, l⟩ := exists_matching (fun x : Fin (n + 1) => c (t x)) fun x => c (f j (t x))
  exact ⟨π, fun i => by simpa [c, funext_iff] using l.trans (b j i)⟩

end GaussianFoundations.Galois.Example
