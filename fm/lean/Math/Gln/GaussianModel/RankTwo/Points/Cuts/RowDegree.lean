import Gln.GaussianModel.RankTwo.Points.Cuts.EvaluationCode
import Gln.GaussianModel.RankTwo.Points.Cuts.RowFibreFilling
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Rank
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.ArtinReesKrull

namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Points.Knives Topology
open Finset hiding pi
open Filter hiding pi
variable {K : Lin} [Tensor K] [ValuedField K] {P α : Type} [Fintype α] {w : Weight P} {S : Set Site} {N : K.Sub Unit} {A E : α → K.Sub Unit}
  {a b x τ η Θ : ℝ}

theorem on_leadValues (e : ∀ c, On S (E c)) : On S (leadValues τ E) := by
  have : On S (pi E) := (On _).pi e
  unfold leadValues; sites

theorem mul_rank_le_len (e : ∀ c, On S (E c)) (n : On Sᶜ N) (a : ∀ c, On Sᶜ (A c)) (l : τ < Θ) :
    (Θ - τ) * exc (leadValues τ E ⊓ (red N).pow _) (pi fun c => red (E c) ⊔ red (A c)) ≤
      len (lat N) (univ.inf fun c => ball Θ ⊔ sub (E c ⊔ A c)) := by
  let D := pi fun c => E c ⊔ A c
  let I : K.Mod (α × Unit) := (lat N).map (.pull Prod.snd)
  have oe : On S (pi E) := (On _).pi e
  have i : leadValues τ E ⊓ (red N).pow _ ≤ lead τ (I ⊔ sub D) := by
    rw [leadValues, ← lead_lat_smul, smul_sup_eq, smul_map, smul_ball_eq, twist_zero, pow_unit, smul_sub_eq]
    exact lead_mono le_rfl (sup_le_sup_left (sub.mono (inf_le_of_left_le (pi_le_pi fun _ => le_sup_left))) _)
  have r : red D = pi fun c => red (E c) ⊔ red (A c) := by
    simp only [D, Lax.map_pi]; congr; funext c
    have := e c; have := a c; rw [red.map_sup_of_indep (by sites)]
  have k : len (I ⊔ sub D) (sub D ⊔ ball Θ) = len (lat N) (univ.inf fun c => ball Θ ⊔ sub (E c ⊔ A c)) := by
    rw [len_sup_of_le le_sup_left, len_map _ (lat N) (sub D ⊔ ball Θ), sup_comm, Lax.map_pi, ← pi_ball, ← pi_sup]
    congr 1; ext; simp [-pi_ball, -Hom.map_sup]
  refine le_of_tendsto (x := 𝓝[<] Θ) (tendsto_nhdsWithin_of_tendsto_nhds (((continuous_sub_right τ).tendsto Θ).mul_const _)) ?_
  filter_upwards [Ioo_mem_nhdsLT l] with t m
  have := mul_excess_lead_le (I ⊔ sub D) (sub D ⊔ ball Θ) m.1.le (by unfold I; within)
  rw [k, lead_sup_ball _ m.2, lead_sub, r] at this
  exact (mul_le_mul_of_nonneg_left (excess_mono₃ i le_rfl) (sub_nonneg.2 m.1.le)).trans this

namespace Grids
variable {G : Grids K w} {X V : Samp K P}

def OftenRowBound (G : Grids K w) (X : Samp K P) (b : ℝ) : Prop := ∀ Θ ≥ 0, ∀ m ≥ 0, ∀ η > 0, ∃ᶠ C in G.filter, ∃ r t, C.γ.mass t ∈ Set.Icc (m - η) m ∧
  (G.mean fun ω => C.len (lat X.source) (C.van X.kernel ω {r} t Θ)) ≤ w X.rank * (Θ ^ 2 / 2 + b * Θ) + η

theorem bdd_len_van {Ω} (C : Grid K P Ω) (N : K.Sub Unit) (A s t Θ) : Bdd fun ω => len (lat N) (C.van A ω s t Θ) :=
  .of_mem fun _ => ⟨len_nonneg .., len_mono_right (Z := ball Θ) (lat N) (Finset.le_inf fun _ _ => Finset.le_inf fun _ _ => le_sup_left)⟩

theorem RowBound.often (h : G.RowBound X b) : G.OftenRowBound X b := fun Θ p m q η e => Eventually.frequently <| by
  filter_upwards [h Θ p η e, G.fine e, G.long (m + 1)] with C h fine long
  obtain ⟨r, -⟩ : (univ : Finset C.ρ).Nonempty := nonempty_iff_ne_empty.2 fun e => by
    have := long.1; rw [e, Axis.mass, card_empty] at this; push_cast at this; linarith
  have pos := C.γ.pos
  have le := (le_div_iff₀ pos).1 (Nat.floor_le (div_nonneg q pos.le))
  have lt := (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one (m / C.γ.ε))
  obtain ⟨t, i, c⟩ := exists_subset_card_eq (s := (univ : Finset C.γ)) (n := ⌊m / C.γ.ε⌋₊) <| Nat.cast_le (α := ℝ).1 <|
    le_of_mul_le_mul_right (le_trans (by linarith) long.2) pos
  refine ⟨r, t, by rw [Axis.mass, c]; exact ⟨by linarith, le⟩, le_trans ?_ (h r)⟩
  refine G.mean.mono (fun ω => mul_le_mul_of_nonneg_left ?_ (div_pos pos C.pos).le) ((Bdd.const _).mul (bdd_len_van ..)) ((Bdd.const _).mul (bdd_len_van ..))
  unfold Grid.van Cone.van
  exact len_mono_right _ (inf_mono_fun fun _ _ => inf_mono i) ⟨Θ, Finset.le_inf fun _ _ => Finset.le_inf fun _ _ =>
    le_sup_of_le_left (by simpa using (twist Θ).mono (lat_le_ball X.source))⟩

theorem OftenRowBound.wears' (h : G.OftenRowBound X b) (rank : X.HasRank w x) (f : G.FillsRow V a τ η) (size : V.size = 1)
    (a0 : 0 < a) (t0 : 0 ≤ Θ) (lt : τ < Θ) (x0 : 0 ≤ x) [w.IsMean] :
    (X.map red).SampledCutSharesBounded w (V.map red) ((Θ ^ 2 / 2 + b * Θ) / (Θ - τ) / a) (η / a) := by
  have mean : w X.rank = x := by simp [rank.mean_eq]
  have mean' : w (X * V).rank = x * w V.rank := by
    rw [← w.const_mul, Samp.rank_mul']; refine sub_eq_zero.1 (abs_nonpos_iff.1 ?_)
    rw [← w.map_sub, ← Samp.hasRank_iff.1 rank]
    refine w.abs_le.trans (w.mono fun z => ?_)
    rw [← sub_mul, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) ((abs_of_nonneg (exc_nonneg ..)).trans_le ((excess_le_rk₂ ..).trans size.le))
  obtain ⟨S, cS, oN, oA⟩ := exists_common_sites X.source X.kernel
  obtain ⟨U, cU, -, oV⟩ := exists_common_sites ⊤ V.kernel
  refine Samp.sampledCutSharesBounded_map red size ⟨S, U, cS, cU, fun n Y g c => ?_⟩
  rw [mean, mean']
  let gain l z := exc (Y l) (Y (l + 1) ⊔ (red (X.kernel z) ⊔ perm (g l) (red (V.kernel z))))
  have gap := sub_pos.2 lt
  suffices main : ∀ ζ > 0, (a - ζ) * ∑ l ∈ range n, w (gain l) ≤ (x * (Θ ^ 2 / 2 + b * Θ) + ζ) / (Θ - τ) + n * (x * (η * w V.rank)) by
    have := le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ)) (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto ?_ _))
      (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto ?_ _)) (eventually_nhdsWithin_of_forall main)
    · refine le_of_mul_le_mul_left (le_trans (by simpa only [sub_zero, add_zero] using this) (le_of_eq ?_)) a0; field_simp
    all_goals fun_prop
  intro ζ z0
  choose T cT oY oB using fun l => exists_common_sites (Y l) fun z => perm (g l) (red (V.kernel z))
  have fill l := f (fun z => perm (g l) (V.kernel z)) (by simpa only [Lax.map_top, Samp.samp_top_kernel size] using sampled_perm (g l) ⊤ V.kernel)
  obtain ⟨C, ⟨r, t, mass, bound⟩, law, off, fill⟩ := ((h Θ t0 a a0.le ζ z0).and_eventually <| G.law.and <|
    (G.off (cS.union (Set.countable_iUnion cT))).and ((range n).eventually_all.2 fun l _ => fill l)).exists
  obtain ⟨iS, iT⟩ := Set.union_subset_iff.1 off.subset_compl_left
  replace iT := Set.iUnion_subset_iff.1 iT
  let Q ω := leadValues τ fun c : t => (C.cone ω).ker r c
  let Φ l ω := exc (Q ω ⊓ (Y l).pow _) (pi fun c : t => red ((C.cone ω).ker r c) ⊔ red (X.kernel (C.pt ω r c)))
  have unit := div_pos C.γ.pos C.pos
  have step (l) (m : l ∈ range n) :
      (a - ζ) * w (gain l) ≤ C.γ.ε / C.μ * G.mean (Φ l) - C.γ.ε / C.μ * G.mean (Φ (l + 1)) + x * (η * w V.rank) := by
    obtain ⟨apart, y⟩ := c.sites l (mem_range.1 m)
    have k (z) := red.on (On.mono (oA z) apart.subset_compl_right)
    have b (z) := On.image (red.on (oV z)) (g l)
    have one (ω) : C.μ * ∑ c : t, gain l (C.pt ω r c) ≤ Φ l ω - Φ (l + 1) ω +
        (x * exc ⊤ (Q ω ⊔ pi fun c : t => perm (g l) (red (V.kernel (C.pt ω r c)))) + ∑ c : t, |X.rank (C.pt ω r c) - x|) := by
      have y' (l) := On.mono (oY l) (iT l)
      have k' (z) := red.on (On.mono (oA z) iS)
      refine (code_step (S := (g l '' U)ᶜ ∩ C.sitesᶜ) (T := C.sitesᶜ) (c.anti l.le_succ) (On.inter y (y' l)) (fun _ => On.inter (k _) (k' _))
        (on_leadValues (τ := τ) fun c : t => On.mono ((C.cone ω).on_ker r c) fun _ h k => k.2 h) (fun _ => On.mono (b _) fun _ h k => k.1 h) x0 (y' l)
        (fun _ => (On _).sup (y' _) ((On _).sup (k' _) (On.mono (oB l _) (iT l))))
        (fun c : t => red.on (by simpa using (C.cone ω).on_ker r c)) fun c => by simpa [excess_of_ge₂ le_top] using (C.cone ω).exc_ker r c).trans ?_
      refine add_le_add le_rfl (add_le_add le_rfl (sum_le_sum fun j _ => max_le (le_trans (sub_le_sub_right ?_ _) (le_abs_self _)) (abs_nonneg _)))
      exact (excess_mono₃ ((c.anti l.zero_le).trans c.le) le_rfl).trans (red.excess_spec_le ..)
    have := G.mean.mono one (by unfold gain; fun_prop) (by unfold Φ; fun_prop)
    have fill := fill l m r t mass.2
    simp only [Weight.map_add, Weight.map_sub, Weight.const_mul, Weight.map_sum, law r _ (gain l) (by unfold gain; fun_prop),
      law r _ (fun z => |X.rank z - x|) (by fun_prop), Samp.hasRank_iff.1 rank, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul,
      red.map_perm] at this fill
    have e : C.γ.mass t = C.γ.ε / C.μ * C.μ * #t := by rw [div_mul_cancel₀ _ C.pos.ne', Axis.mass, mul_comm]
    have k := mul_le_mul_of_nonneg_right (e ▸ mass.1) (show 0 ≤ w (gain l) from w.share_nonneg ..)
    linear_combination k + mul_le_mul_of_nonneg_left this unit.le + mul_le_mul_of_nonneg_left fill x0
  have start : C.γ.ε / C.μ * G.mean (Φ 0) ≤ (x * (Θ ^ 2 / 2 + b * Θ) + ζ) / (Θ - τ) := by
    rw [le_div_iff₀ gap, ← mean]; refine le_trans ?_ bound
    simp only [Grid.len, Weight.const_mul]; rw [mul_assoc, ← Weight.mul_const]
    refine mul_le_mul_of_nonneg_left (G.mean.mono (fun ω => ?_) (by unfold Φ; fun_prop) (bdd_len_van ..)) unit.le
    have := mul_rank_le_len (fun c : t => (C.cone ω).on_ker r c) (On.mono oN iS) (fun c : t => On.mono (oA (C.pt ω r c)) iS) lt
    rw [Grid.van, Cone.van, inf_singleton, ← inf_attach, mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left (excess_mono₃ (inf_le_inf_left _ ?_) le_rfl) gap.le) this
    rw [pow_eq_pi, pow_eq_pi]; exact pi_le_pi fun _ => c.le
  have := sum_le_sum step
  rw [sum_add_distrib, sum_range_sub' fun l => C.γ.ε / C.μ * G.mean (Φ l), ← mul_sum, sum_const, card_range, nsmul_eq_mul] at this
  linarith [mul_nonneg unit.le (G.mean.nonneg (f := Φ n) (fun _ => exc_nonneg ..) (by unfold Φ; fun_prop))]

theorem OftenRowBound.wears [w.IsMean] {γ : ℝ} (h : G.OftenRowBound X b) (rank : X.HasRank w x) (f : G.FillsRow V a τ η) (size : V.size = 1)
    (lt : τ ≤ γ ^ 2 * a) (le : η ≤ γ * a) (g1 : γ ≤ 1 / 2) (a0 : 0 < a := by positivity) (b0 : 0 ≤ b := by positivity) (g0 : 0 < γ := by positivity) :
    (X.map red).SampledCutSharesBounded w (V.map red) ((1 + 2 * γ) * (b / a) + γ) γ := by
  have x0 : 0 ≤ x := by simpa [rank.mean_eq] using show 0 ≤ w X.rank from w.share_nonneg ..
  have k : 0 < γ * a - γ ^ 2 * a := by nlinarith [mul_pos g0 a0]
  refine (h.wears' (Θ := γ * a) rank f size a0 (by positivity) (by linarith) x0).mono ?_ ((div_le_iff₀ a0).2 le)
  grw [lt]; rw [div_le_iff₀ a0, div_le_iff₀ k]; field_simp
  nlinarith [mul_pos g0 a0, mul_nonneg g0.le b0]

end Grids
end RankTwoForms.Component
