import Gln.GaussianModel.RankTwo.Points.Cuts.RowDegree

namespace RankTwoForms.Component.Grids
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Points.Knives Topology
open Finset hiding pi
open Filter hiding pi
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} [w.IsMean] {G : Grids K w} {V : Samp K P} {a b x τ η Θ : ℝ}

theorem FillsRow.wears_of_len {N : K.Sub Unit} {A : P → K.Sub Unit} [HasLim A] (f : G.FillsRow V a τ η) (le : ∀ z, A z ≤ N) (rank : ∀ z, exc N (A z) = x)
    (size : V.size = 1) (a0 : 0 < a) (lt : τ < Θ) (x0 : 0 ≤ x) (h : ∀ ζ > 0, ∃ᶠ C in G.filter, ∃ r t, C.γ.mass t ∈ Set.Icc (a - ζ) a ∧
      (G.mean fun ω => C.len (lat N) (C.van A ω {r} t Θ)) ≤ x * b + ζ) : ((sampledSystem₂ N A).map red).SampledCutSharesBounded w (V.map red) (b / (Θ - τ) / a) (η / a) := by
  obtain ⟨S, cS, oN, oA⟩ := exists_common_sites N A
  obtain ⟨U, cU, -, oV⟩ := exists_common_sites ⊤ V.kernel
  have e : V.map red = sampledSystem₂ ⊤ fun z => red (V.kernel z) := by rw [Samp.map, Samp.source_eq_top size, Lax.map_top]
  rw [Samp.map_sampled_of_le _ le, e, Samp.cutBound_samp_iff fun z => red.mono (le z), ← e, ← Samp.map_sampled_of_le _ le]
  simp only [Samp.rank_mul', Samp.rank_map, show (sampledSystem₂ N A).rank = fun _ => x by simp [funext_iff, rank], w.const_mul, w.const, Weight.IsMean.mass_eq, one_mul]
  refine ⟨S, U, cS, cU, fun n Y g c => ?_⟩
  let gain l z := exc (Y l) (Y (l + 1) ⊔ (red (A z) ⊔ perm (g l) (red (V.kernel z))))
  have gap := sub_pos.2 lt
  suffices main : ∀ ζ > 0, (a - ζ) * ∑ l ∈ range n, w (gain l) ≤ (x * b + ζ) / (Θ - τ) + n * (x * (η * w V.rank)) by
    have := le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ)) (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto ?_ _))
      (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto ?_ _)) (eventually_nhdsWithin_of_forall main)
    · refine le_of_mul_le_mul_left (le_trans (by simpa only [sub_zero, add_zero] using this) (le_of_eq ?_)) a0; field_simp
    all_goals fun_prop
  intro ζ z0
  choose T cT oY oB using fun l => exists_common_sites (Y l) fun z => perm (g l) (red (V.kernel z))
  have fill l := f (fun z => perm (g l) (V.kernel z)) (by simpa only [Lax.map_top, Samp.samp_top_kernel size] using sampled_perm (g l) ⊤ V.kernel)
  obtain ⟨C, ⟨r, t, mass, bound⟩, law, off, fill⟩ := ((h ζ z0).and_eventually <| G.law.and <|
    (G.off (cS.union (Set.countable_iUnion cT))).and ((range n).eventually_all.2 fun l _ => fill l)).exists
  obtain ⟨iS, iT⟩ := Set.union_subset_iff.1 off.subset_compl_left
  replace iT := Set.iUnion_subset_iff.1 iT
  let Q ω := leadValues τ fun c : t => (C.cone ω).ker r c
  let Φ l ω := exc (Q ω ⊓ (Y l).pow _) (pi fun c : t => red ((C.cone ω).ker r c) ⊔ red (A (C.pt ω r c)))
  have unit := div_pos C.γ.pos C.pos
  have step (l) (m : l ∈ range n) :
      (a - ζ) * w (gain l) ≤ C.γ.ε / C.μ * G.mean (Φ l) - C.γ.ε / C.μ * G.mean (Φ (l + 1)) + x * (η * w V.rank) := by
    obtain ⟨apart, y⟩ := c.sites l (mem_range.1 m)
    have k (z) := red.on (On.mono (oA z) apart.subset_compl_right)
    have b (z) := On.image (red.on (oV z)) (g l)
    have one (ω) : C.μ * ∑ c : t, gain l (C.pt ω r c) ≤ Φ l ω - Φ (l + 1) ω +
        (x * exc ⊤ (Q ω ⊔ pi fun c : t => perm (g l) (red (V.kernel (C.pt ω r c)))) + ∑ _c : t, 0) := by
      have y' (l) := On.mono (oY l) (iT l)
      have k' (z) := red.on (On.mono (oA z) iS)
      refine (code_step (S := (g l '' U)ᶜ ∩ C.sitesᶜ) (T := C.sitesᶜ) (c.anti l.le_succ) (On.inter y (y' l)) (fun _ => On.inter (k _) (k' _))
        (on_leadValues (τ := τ) fun c : t => On.mono ((C.cone ω).on_ker r c) fun _ h k => k.2 h) (fun _ => On.mono (b _) fun _ h k => k.1 h) x0 (y' l)
        (fun _ => (On _).sup (y' _) ((On _).sup (k' _) (On.mono (oB l _) (iT l))))
        (fun c : t => red.on (by simpa using (C.cone ω).on_ker r c)) fun c => by simpa [excess_of_ge₂ le_top] using (C.cone ω).exc_ker r c).trans ?_
      refine add_le_add le_rfl (add_le_add le_rfl (sum_le_sum fun j _ => max_le (sub_nonpos.2 (le_of_le_of_eq ?_ (rank (C.pt ω r j)))) le_rfl))
      exact (excess_mono₃ ((c.anti l.zero_le).trans c.le) le_rfl).trans (red.excess_spec_le ..)
    have := G.mean.mono one (by unfold gain; fun_prop) (by unfold Φ; fun_prop)
    have fill := fill l m r t mass.2
    simp only [Weight.map_add, Weight.map_sub, Weight.const_mul, Weight.map_sum, law r _ (gain l) (by unfold gain; fun_prop),
      sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul,
      red.map_perm, Weight.const] at this fill
    have e : C.γ.mass t = C.γ.ε / C.μ * C.μ * #t := by rw [div_mul_cancel₀ _ C.pos.ne', Axis.mass, mul_comm]
    have k := mul_le_mul_of_nonneg_right (e ▸ mass.1) (show 0 ≤ w (gain l) from w.share_nonneg ..)
    linear_combination k + mul_le_mul_of_nonneg_left this unit.le + mul_le_mul_of_nonneg_left fill x0
  have start : C.γ.ε / C.μ * G.mean (Φ 0) ≤ (x * b + ζ) / (Θ - τ) := by
    rw [le_div_iff₀ gap]; refine le_trans ?_ bound
    simp only [Grid.len, Weight.const_mul]; rw [mul_assoc, ← Weight.mul_const]
    refine mul_le_mul_of_nonneg_left (G.mean.mono (fun ω => ?_) (by unfold Φ; fun_prop) (bdd_len_van ..)) unit.le
    have := mul_rank_le_len (fun c : t => (C.cone ω).on_ker r c) (On.mono oN iS) (fun c : t => On.mono (oA (C.pt ω r c)) iS) lt
    rw [Grid.van, Cone.van, inf_singleton, ← inf_attach, mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left (excess_mono₃ (inf_le_inf_left _ ?_) le_rfl) gap.le) this
    rw [pow_eq_pi, pow_eq_pi]; exact pi_le_pi fun _ => c.le
  have := sum_le_sum step
  rw [sum_add_distrib, sum_range_sub' fun l => C.γ.ε / C.μ * G.mean (Φ l), ← mul_sum, sum_const, card_range, nsmul_eq_mul] at this
  linarith [mul_nonneg unit.le (G.mean.nonneg (f := Φ n) (fun _ => exc_nonneg ..) (by unfold Φ; fun_prop))]

end RankTwoForms.Component.Grids
