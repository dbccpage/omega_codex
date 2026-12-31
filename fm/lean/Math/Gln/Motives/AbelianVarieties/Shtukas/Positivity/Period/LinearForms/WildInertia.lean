import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.LinearForms.SmallAtCrossing
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Positive.Forms
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Fibre
open scoped ENNReal
open scoped Matrix

variable {W : HeightedPlaceSystem} {I : Index} {m : Motive} (S : Setting W I m)

theorem trace_lt {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (h : Aᵀ * A = 1) (ne : A ≠ 1) : A.trace < d := by
  have p := (Matrix.posSemidef_conjTranspose_mul_self (A - 1)).trace_nonneg
  have z := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.not.2 (sub_ne_zero.2 ne)
  have := lt_of_le_of_ne' p z
  simp [sub_mul, mul_sub, h] at this
  linarith

theorem trace_gap (inj : Function.Injective S.F.π) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ γ, ε ≤ dist γ 1 → η ≤ S.F.d - (S.F.π γ).trace := by
  obtain ⟨C, hC⟩ := S.F.lipschitz
  have cont : Continuous S.F.π := continuous_matrix fun k l => (LipschitzWith.of_dist_le' (K := C) fun γ γ' => hC γ γ' k l).continuous
  refine (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact.exists_forall_le'
    (continuous_const.sub cont.matrix_trace).continuousOn fun γ h => sub_pos.2 (trace_lt (S.F.orthogonal γ) fun e => ?_)
  obtain rfl := inj (e.trans S.π_one.symm)
  simp at h; linarith

variable [StateTheory] [HeightAverageLaws] [ElementFunctorNoiseTheory] [Chebotarev] [W.HasShtukas] [S.HasAverages]

theorem not_wild (hZ : TwoAdicPartInSpreadFlag S) (full : S.F.Full) (unit : S.flags.HasUnit S.p) : ¬S.X.Wild S.K S.p := by
  rintro ⟨ε, hε, wild⟩
  have := bounds S
  have h0 : (0 : ℝ) < S.top := S.top_pos
  have p0 : (0 : ℝ) < S.p := mod_cast S.prime.pos
  have one (i : I) : (0 : ℝ) < (1 : I → ℝ) i := one_pos
  obtain ⟨η, hη, gap⟩ := trace_gap S full.injective hε
  obtain ⟨j, hj, u, near, hu⟩ := full.existsPrimePowFraction S.prime (S.F.ramified ▸ S.notMem) (η / 2) (half_pos hη)
  obtain ⟨Δ, Δ0, sz, h⟩ := wild (averages S (S.top + 6)).regular ((averages S _).neutral (S.height_β _)) S.size_x
    (by linarith) hj
  let Δ' (i : I) := min (Δ i) 1
  have pos (i) : 0 < Δ' i := lt_min (Δ0 i) one_pos
  have mod : I.Moderate Δ'⁻¹ := (sz.moderate.add (.const 1)).of_le <| .of_forall fun i => by
    rw [Pi.inv_apply, abs_of_pos (inv_pos.2 (pos i))]
    rcases min_choice (Δ i) 1 with e | e <;> simp [Δ', e, (Δ0 i).le]
  obtain ⟨ω, ⟨c, κ, γ, κ1, hκ, hγ, far, same⟩, le, cov, char⟩ := (h.and_eventually (Eventually.and (unit Δ' pos mod)
    (Eventually.and (covector_pow (W := W) j S.good (.const p0) le_rfl one) (W.nearly_char fun _ => S.p)))).exists
  have deg : Shtuka.DegOne W (fun _ => m.V) ω := .of_forall fun _ => by simp [full.galois]
  let φ := W.fibre I ω Δ'
  have cov : Covector m φ 1 (fun i => m.V.ρ (W.frob (ω i) ^ j)) 0 := by
    have e (i) := m.V.map_pow (g := W.frob (ω i)) (by simp [full.galois]) j
    simp only [e]
    exact (W.fibre_finer ω 1 zero_le_one (Δ := 1) (.of_forall fun i => by simp [Δ'])).bdd (by simpa [Covector] using cov deg)
  let w (i : I) (l) := (S.p : ℝ) ^ j * S.flat (S.F.π (c i))ᵀ l
  have hw (l) : I.SizeLE (w · l) 0 := (size_π S c _ _).const_mul _
  have kills : φ.N (S.ResidueFlag S.top) ≤ (φ.N (S.β (S.top + 3 + S.a + 0))).comap
      (φ.hom fun i => Res.map (S.n i) (S.form i (m.V.ρ (W.frob (ω i) ^ j)) (w i))) := (le deg).trans <| sup_le
    (fun y hy => kills_of_same S (θ := fun i => (c i, W.frob (ω i) ^ j)) (τ := S.top) hZ (.const (pow_pos p0 j))
      (.of_forall fun _ => by simp [full.galois, full.real]) κ1 hκ hγ one
      ((W.fibre_finer ω 1 zero_le_one (.of_forall fun i => by simp [Δ'])).same same)
      (cov.form S one (by linarith) (by linarith)) hy (by omega) le_rfl (by linarith))
    fun y hy => kills_Lo S w (cov.form S one (by linarith) (by linarith)) one hy h0.le le_rfl (by linarith)
  obtain ⟨v, hv, err⟩ := form_value S (z' := fun i => (S.x i : m.O)) (z := fun i => m.V.ρ (W.frob (ω i) ^ j))
    (u := fun i => S.x i * u) le_rfl hw (size_one S) <| char.mono fun i h => by
      rw [← nsmul_eq_mul, map_nsmul, m.V.map_pow (by simp [full.galois]), hu _ h]; simp
  let D (i : I) := 2 * u - (S.p : ℝ) ^ j * (S.F.π (c i)).trace
  have err : I.SizeLE (fun i => v i - (S.M i : ℝ) ^ 2 * S.x i * D i) (3 + S.a) := err.cast (fun i => by
    simp only [w, D]
    rw [Finset.sum_congr rfl fun l _ => mul_mul_mul_comm _ _ _ _, ← Finset.mul_sum, flat_dot, one_mul]
    push_cast; ring) (by linarith)
  have big := (S.size_M.pow 2).mul S.size_x
  have hD : I.SizeLE D 0 := (Index.SizeLE.const _).sub (.const_mul (.sum fun k _ => size_π S c k k) _)
  have r0 := inv_pos.2 (Setting.rank_pos m)
  have small := S.sizeLE_of_mor (φ := φ) (c := v) (τ := S.top + 3 + S.a + 0)
    (((err.mono (by linarith)).add ((big.sizeLE.mul hD).mono (by push_cast; linarith))).cast (by simp) le_rfl)
    r0 one_pos h0 (by linarith) (by linarith) (by linarith) <| by
      simp only [GaussianFoundations.Flag.one_smul]
      refine (((S.state_β φ _).smul r0.le).mor_iff (S.state_β φ _)).2 fun y hy => ?_
      have := kills ((S.N_Un_eq_map φ S.top).ge ⟨y, hy, rfl⟩)
      rwa [AddSubgroup.mem_comap, hom_hom, hom_congr (hv.mono fun i e => comp_dir S i _ (z := S.one i) e)] at this
  have lim : Tendsto D I.𝒰 (𝓝 0) := by
    refine ((((small.mono (by linarith)).sub err).mul big.inv.sizeLE).tendsto_zero (by push_cast; linarith)).congr' ?_
    filter_upwards [big.pos] with i h
    rw [sub_sub_cancel, mul_right_comm, mul_inv_cancel₀ h.ne', one_mul]
  obtain ⟨i, a, b⟩ := (far.and (lim.eventually_lt_const (mul_pos (pow_pos p0 j) (half_pos hη)))).exists
  rw [le_div_iff₀ (pow_pos p0 j)] at near
  have := mul_le_mul_of_nonneg_left (gap _ a) (pow_pos p0 j).le
  simp only [D] at b
  linarith

end ShtukaTheory.Positive.Forms
