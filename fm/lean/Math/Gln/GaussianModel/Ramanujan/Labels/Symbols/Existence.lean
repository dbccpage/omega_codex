import Gln.GaussianModel.Ramanujan.Labels.Symbols.Limit
import Gln.GaussianModel.Ramanujan.Labels.States.RescaledCopies

noncomputable section

namespace RamanujanBound.Labels

open GaussianFoundations Maass MeasureTheory Filter Topology TensorProduct symmDiff
open GaussianFoundations.Laurent (Op)

variable {p : ℕ} [Fact p.Prime] {F : Fld p} {Γ Ω : Type} [Group Γ] [MulAction Γ Ω] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem exists_tower {L : Lin} [Tensor L] [Countable Γ] [MeasurableSpace.CountablyGenerated Ω]
    (h : ∀ (T : Finset Γ) (D : Finset (Set Ω)), (∀ C ∈ D, MeasurableSet C) → ∀ ε > 0, Nonempty (Stage L μ T D ε)) : Nonempty (Tower L Γ μ) := by
  classical
  obtain ⟨T, hT⟩ := exists_seq_tendsto (atTop : Filter (Finset Γ))
  obtain ⟨𝒜, count, dense⟩ := exists_countable_measureDense (μ := μ)
  obtain ⟨d, rfl⟩ := count.exists_eq_range dense.nonempty
  have meas (i) := dense.measurable _ (Set.mem_range_self i)
  refine ⟨T, fun n => (Finset.Iic n).image d, fun n => (h _ _ (by simp [meas]) _ Nat.one_div_pos_of_nat).some,
    fun γ => by simpa using (hT.eventually_ge_atTop {γ}).filter_mono Nat.hyperfilter_le_atTop, fun {C} m => ?_⟩
  choose i mem best using fun n => (Finset.Iic n).exists_min_image (fun i => μ.real (C ∆ d i)) Finset.nonempty_Iic
  refine ⟨fun n => d (i n), fun n => ⟨meas _, Finset.mem_image_of_mem _ (mem n)⟩, .mono_left (tendsto_order.2
    ⟨fun a l => .of_forall fun _ => l.trans_le measureReal_nonneg, fun ε pos => ?_⟩) Nat.hyperfilter_le_atTop⟩
  obtain ⟨_, ⟨j, rfl⟩, l⟩ := dense.approx C m (measure_ne_top _ _) ε pos
  exact (eventually_ge_atTop j).mono fun n k => (best n j (by simpa)).trans_lt (ENNReal.toReal_lt_of_lt_ofReal l)

variable {Q : Type} {𝒲 : Ultrafilter Q}

def pairs (𝒲 : Ultrafilter Q) : Ultrafilter (Q × ℕ) := 𝒲.bind fun r => (hyperfilter ℕ).map (r, ·)

theorem eventually_pairs {P : Q × ℕ → Prop} (h : ∀ᶠ r in 𝒲, ∀ᶠ n in late, P (r, n)) : ∀ᶠ q in pairs 𝒲, P q := h

theorem tendsto_pairs {f : Q × ℕ → ℝ} (h : ∀ᶠ r in 𝒲, Tendsto (fun n => f (r, n)) late (𝓝 0)) : Tendsto f (pairs 𝒲) (𝓝 0) :=
  fun _ m => eventually_pairs (h.mono fun _ h => h m)

variable [MeasurableConstSMul Γ Ω] [SMulInvariantMeasure Γ Ω μ] (W : Tower F.L Γ μ) {L' : Lin} [Ranked L'] [HasChar L' p]

theorem Tower.exists_symbol {z : Q → W.P} (kills : Tendsto z 𝒲 (killing late W.rank)) {j : Op F.L →+* Op L'} (hj : ∀ x, ‖j x‖ = ‖x‖) (g : Q → ∀ n, (W.S n).G) :
    ∃ α : W.R →ₗ[ZMod p] Random μ (pairs 𝒲).1 fun _ => opRank L',
      (∀ y, α (W.lim y) = Random.mk _ _ _ fun q => (W.S q.2).symbol p j (g q.1 q.2) (z q.1 q.2 * y q.2)) ∧
        (∀ y C, MeasurableSet C → α (y * W.lim (W.e C)) = .colour C * α y) ∧
          ∀ y γ, α (y * W.ρ γ) = Random.pull γ (α y) * Random.mk _ _ _ fun q => ((W.S q.2).c γ).map fun a => j ((W.S q.2).Θ a) := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : (∀ n, SimpleFunc Ω (W.S n).A) → Random μ (pairs 𝒲).1 fun _ => opRank L',
    ∀ v, Λ v = Random.mk _ _ _ fun q => (v q.2).map fun a => j ((W.S q.2).π (g q.1 q.2) ((W.S q.2).Φ (z q.1 q.2) * a)) := ⟨_, fun _ => rfl⟩
  have same {v w} (h : W.Same (Random.mk _ _ _ v) (Random.mk _ _ _ w)) : Λ v = Λ w := by
    rw [hΛ, hΛ, RingLim.mk_eq_mk]
    refine tendsto_pairs ((kills.eventually h).mono fun r e => ?_)
    rw [Φ, RingHom.comp_apply, ← map_mul, ← map_mul, RingLim.mk_eq_mk] at e
    refine squeeze_zero (by simp) (fun n => integral_mono (integrable_step ..) (integrable_step ..) fun ω => ?_) e
    simp only [opRank_apply, SimpleFunc.sub_apply, SimpleFunc.map_apply, ← map_sub, hj]
    exact (W.S n).norm_π ..
  choose s lift using RingLim.mk_surjective late W.rank
  have e (y) : Λ (W.state (s (W.lim y))) = Λ (W.state y) := same <| by
    filter_upwards [eventually_kills ((map_sub W.lim ..).trans (sub_eq_zero.2 (lift (W.lim y))))] with z h
    rw [mul_sub, sub_eq_zero] at h; simp only [W.mk_state, ← mul_assoc, ← map_mul, h]
  obtain ⟨α, hα⟩ : ∃ α : W.R →+ _, ∀ y, α (W.lim y) = Λ (W.state y) := by
    refine ⟨.mk' (fun y => Λ (W.state (s y))) ((RingLim.mk_surjective _ _).forall₂.2 fun y z => ?_), e⟩
    rw [← map_add, e, e, e, hΛ, hΛ, hΛ, ← map_add]; refine congrArg _ ?_; ext q ω : 2; simp [state, add_mul, mul_add]
  refine ⟨α.toZModLinearMap p, ?_⟩
  simp only [AddMonoidHom.coe_toZModLinearMap, (RingLim.mk_surjective late W.rank).forall]
  refine ⟨fun y => ?_, fun y C m => ?_, fun y γ => ?_⟩
  · rw [hα, hΛ]; refine congrArg _ ?_; ext q ω : 2; simp [state, mul_assoc]
  · rw [← map_mul, hα, hα, same (w := W.state y * fun _ => SimpleFunc.restrict 1 C) (by
      rw [W.mk_state, map_mul, map_mul, W.mk_state, mul_assoc, mul_assoc]; exact (same_e m).left y), hΛ, hΛ, Random.colour, ← map_mul]
    refine congrArg _ ?_; ext q ω : 2
    by_cases h : ω ∈ C <;> simp [m, h]
  · rw [show W.ρ γ = W.lim fun n => (W.S n).ρ γ from rfl, ← map_mul, hα, hα,
      same (w := (fun n => (W.state y n).comp _ (measurable_const_smul γ)) * fun n => (W.S n).c γ) (by
        rw [W.mk_state, map_mul, map_mul, ← Random.pull_mk, W.mk_state, map_mul, mul_assoc, mul_assoc]; exact (same_ρ γ).left y),
      hΛ, hΛ, Random.pull_mk, ← map_mul]
    refine congrArg _ ?_; ext q ω : 2
    simp [← mul_assoc, (W.S q.2).π_c]

include W in
theorem Tower.stateLabel (k : Type) [Field k] [Algebra (ZMod p) k] [Algebra.IsAlgebraic (ZMod p) k] : Nonempty (StateLabel (F.upow (hyperfilter ℕ)) k Γ μ) := by
  classical
  have reg (n) := (W.S n).regular
  obtain ⟨j, hj⟩ : ∃ j : Op F.L →+* Op (F.upow (hyperfilter ℕ)).L, ∀ x, ‖j x‖ = ‖x‖ :=
    (exists_opLim F.L).elim fun f h => ⟨f.comp (Pi.constRingHom ..), fun x => tendsto_nhds_unique (h fun _ => x) tendsto_const_nhds⟩
  let Col := Column (ZMod p) late W.rank k ℕ
  obtain ⟨Q, 𝒲, z, t, near, kills, all⟩ : ∃ (Q : Type) (𝒲 : Ultrafilter Q) (z : Q → W.P) (t : Q → Finset Col),
      (∀ r, W.lim (z r) = 1) ∧ Tendsto z 𝒲 (killing late W.rank) ∧ Tendsto t 𝒲 atTop := by
    let l := comap (Subtype.val : {z : W.P // W.lim z = 1} → _) (killing late W.rank)
    have : l.NeBot := comap_neBot_iff_frequently.2 (by simpa using frequently_killing reg)
    obtain ⟨𝒲, le⟩ := Ultrafilter.exists_le (l ×ˢ (atTop : Filter (Finset Col)))
    exact ⟨_, 𝒲, (·.1.1), (·.2), (·.1.2), (tendsto_comap.comp tendsto_fst).mono_left le, tendsto_snd.mono_left le⟩
  choose x one ψ inv using fun r (c : Col) => c.inv (z r) (near r)
  choose g hg using fun r n => (W.S n).general (spectators_op F.L) j hj (K := fun c : Col => c.K) (t r) (·.s)
    (fun c i => ext c.K (Pi.evalAlgHom (ZMod p) (fun n => (W.S n).R) n) (1 ⊗ₜ z r * c.φ i)) (x r · n)
    (fun c => ⟨fun i => ext c.K (Pi.evalAlgHom (ZMod p) (fun n => (W.S n).R) n) (ψ r c i), by simp only [← map_mul, ← map_sum, inv]; rfl⟩) Nat.one_div_pos_of_nat
  choose α hα α_e α_ρ using fun i => W.exists_symbol kills hj fun r n => g r n i
  refine ⟨{
    R := W.R, regular := W.regular, op := W.op, ρ := W.ρ, e C := W.lim (W.e C), e_univ, e_inter, e_union
    op_injective := (injective_iff_map_eq_zero _).2 fun y e => W.eq_zero (by rw [e, ← opRank_apply, RankFn.zero])
    e_smul := fun γ _ => e_smul γ, norm_e, I := Q × ℕ, 𝒰 := pairs 𝒲, α, α_e := @α_e, c := _, α_ρ
    exists_row := exists_row Nat.hyperfilter_le_atTop reg fun n => (W.S n).spectators
    isUnit_α {n} φ φ' h := ?_ }⟩
  obtain ⟨c, s, e⟩ := exists_column (F := ZMod p) reg (s := .range n) (φ := Function.extend Fin.val φ 0) (ψ := Function.extend Fin.val φ' 0)
    (by simpa only [Finset.sum_range, Fin.val_injective.extend_apply] using h)
  have := c.isUnit α (fun i q => (W.S q.2).symbol p j (g q.1 q.2 i) ∘ₗ .proj q.2 ∘ₗ .mulLeft _ (z q.1)) hα
    (ε := fun q => 1 - ‖(W.S q.2).op (x q.1 c q.2)‖ + 1 / (q.2 + 1) + 1 / (q.2 + 1))
    (tendsto_pairs (.of_forall fun r => by
      have := (((W.tendsto_norm (x r c)).const_sub 1).add tendsto_error).add tendsto_error
      rwa [one, map_one, ← opRank_apply _ 1, opRank_one, sub_self, add_zero, add_zero] at this))
    (eventually_pairs ((all.eventually_ge_atTop {c}).mono fun r m => .of_forall fun n => by
      convert hg r n c (by simpa using m) using 2 with i
      induction c.φ i with
      | add _ _ h k => simp only [map_add, mul_add, h, k]
      | tmul => simp))
  rw [s, Finset.sum_congr rfl fun i m => by rw [e i m]] at this
  simpa only [Finset.sum_range, Fin.val_injective.extend_apply] using this

end RamanujanBound.Labels
