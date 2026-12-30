import Gln.Reciprocity.FontaineMazur.Local.Parameters.WeilDeligne.Pure

noncomputable section

open Module Module.End Matrix Filter Topology MeasureTheory Finset FontaineMazurTheory.Local.Monodromy

namespace FontaineMazurTheory.Local.Parameters.WeilDeligne

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {p : Nat.Primes} {𝔓 : PrimeAbove Ω p} {U : Set 𝔓.group} {j : ℕ}

def IsKept {M : Type} (U : Set 𝔓.group) (j : ℕ) (f : 𝔓.group → M) : Prop :=
  ∀ φ, HasDegree j φ → ∀ ι ∈ U, HasDegree 0 ι → f (φ * ι) = f φ

theorem IsKept.integrable {f : 𝔓.group → ℂ} (h : IsKept U j f) (hU : U ∈ 𝓝 1) : Integrable f (𝔓.measure j) := by
  rw [← Measure.restrict_eq_self_of_ae_mem (s := {φ | HasDegree j φ}) (𝔓.ae_degree j)]
  refine ContinuousOn.integrableOn_compact (𝔓.isClosed_degree j).isCompact fun φ (deg : HasDegree j φ) => tendsto_const_nhds.congr' ?_
  filter_upwards [nhdsWithin_le_nhds ((continuous_const_mul φ⁻¹).tendsto' φ 1 (inv_mul_cancel φ) hU), self_mem_nhdsWithin] with ψ m d
  simpa using (h φ deg _ m (deg.inv_mul (j := 0) d)).symm

theorem exists_transversal (hU : U ∈ 𝓝 1) : ∃ (C : Type) (_ : Fintype C) (_ : Nonempty C) (x : C → 𝔓.group), (∀ c, HasDegree 0 (x c)) ∧
    ∀ {M : Type} [AddCommMonoid M] {j} {f : 𝔓.group → M}, IsKept U j f → ∀ {φ ψ}, HasDegree j φ → HasDegree j ψ →
      ∑ c, f (φ * x c) = ∑ c, f (x c * ψ) := by
  obtain ⟨O, sub, isOpen, one⟩ := mem_nhds_iff.1 hU
  obtain ⟨N, le⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen one
  let π := QuotientGroup.mk' N.toSubgroup
  let := Fintype.ofFinite (𝔓.inertia.map π)
  choose x mem image using fun c : 𝔓.inertia.map π => Subgroup.mem_map.1 c.2
  have deg c := 𝔓.mem_inertia.1 (mem c)
  refine ⟨_, ‹_›, ⟨1⟩, x, deg, fun {M _ j f} h φ ψ a b => ?_⟩
  let e c : 𝔓.inertia.map π := ⟨π (φ * x c * ψ⁻¹), _, 𝔓.mem_inertia.2 (by simpa using (b.inv_mul (a.mul (deg c))).conj ψ⁻¹), rfl⟩
  refine Fintype.sum_bijective e (Function.Injective.bijective_of_finite fun c d k => by simpa [e, image] using k) _ _ fun c => ?_
  have same : π (φ * x c) = π (x (e c) * ψ) := by simp [image, e]
  rw [← h _ (a.mul (deg c)) _ (sub (le (QuotientGroup.eq.1 same)))
    ((a.mul (deg c)).inv_mul (by simpa using (deg (e c)).mul b)), mul_inv_cancel_left]

variable {k n : Type} [Field k] [CharZero k] [Fintype n] [DecidableEq n] (W : WeilDeligne 𝔓 k n) (σ : k →+* ℂ) (w : ℕ)

theorem integrable (pos : 0 < j) : Integrable (normalise σ w W.trace j) (𝔓.measure j) :=
  have ⟨_, hU, h⟩ := (W.isWeilFunction σ w).smooth.exists_mem
  IsKept.integrable (fun φ deg ι m zero => h ι m zero j φ pos deg) hU

def IsInvariant (v : n → k) : Prop := W.N *ᵥ v = 0 ∧ ∀ ι, HasDegree 0 ι → W.act 0 ι *ᵥ v = v

theorem exists_mean : ∃ F : Matrix n n k, W.N * F = ((p : ℕ) : k) • (F * W.N) ∧
    (∀ j > 0, ∫ φ, σ (W.trace j φ) ∂𝔓.measure j = σ (F ^ j).trace) ∧ (∀ v, W.N *ᵥ v = 0 → W.IsInvariant (F *ᵥ v)) ∧
    ∀ v, W.IsInvariant v → ∀ φ, HasDegree 1 φ → W.act 1 φ *ᵥ v = F *ᵥ v := by
  obtain ⟨U, hU, smooth⟩ := (W.smooth.and (W.isWeilFunction σ 0).smooth).exists_mem
  obtain ⟨C, _, _, x, deg, move⟩ := exists_transversal hU
  obtain ⟨φ, one⟩ := 𝔓.exists_degree 1
  have d c : HasDegree 1 (φ * x c) := one.mul (deg c)
  obtain ⟨F, eq⟩ : ∃ F, F = (Fintype.card C : k)⁻¹ • ∑ c, W.act 1 (φ * x c) := ⟨_, rfl⟩
  have shifts : W.N * F = ((p : ℕ) : k) • (F * W.N) := by
    simp only [eq, mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul, W.shifts one_pos (d _), pow_one, ← smul_sum]
    exact smul_comm ..
  have mean {j ψ} (pos : 0 < j) (a : HasDegree j ψ) :
      ∑ c, σ (W.act j (ψ * x c)).trace = Fintype.card C * ∫ φ, σ (W.trace j φ) ∂𝔓.measure j := by
    have kept : IsKept U j fun φ => σ (W.trace j φ) := fun φ b ι m z => by simpa [normalise] using (smooth ι m).2 z j φ pos b
    have pres c := zero_add j ▸ PrimeAbove.measurePreserving (deg c) j
    have := PrimeAbove.integral_congr fun _ b => move kept a b
    rw [integral_finset_sum (f := fun c ψ => σ (W.trace j (x c * ψ))) _ fun c _ => (pres c).integrable_comp_of_integrable (kept.integrable hU)] at this
    simp only [PrimeAbove.integral_mul_left (deg _) j fun φ => σ (W.trace j φ)] at this
    simpa [trace] using this
  have expand (A B : Matrix n n k) : σ (A * F * B).trace = (Fintype.card C : ℂ)⁻¹ * ∑ c, σ (A * W.act 1 (φ * x c) * B).trace := by
    simp only [eq, mul_smul_comm, smul_mul_assoc, Matrix.mul_sum, Matrix.sum_mul, trace_smul, trace_sum, smul_eq_mul, map_mul, map_inv₀,
      map_natCast, map_sum]
  have power m : ∀ {i ψ}, HasDegree i ψ → σ (W.act i ψ * F * F ^ m).trace = ∫ φ, σ (W.trace (i + 1 + m) φ) ∂𝔓.measure (i + 1 + m) := by
    induction m with
    | zero => intro i ψ a; rw [expand]; simp [← W.act_mul a (d _), ← mul_assoc, mean i.succ_pos (a.mul one)]
    | succ m ih =>
      intro i ψ a
      rw [expand, sum_congr rfl fun c _ => by rw [← W.act_mul a (d c), pow_succ', ← mul_assoc _ F, ih (a.mul (d c))]]
      simp [add_assoc, add_comm 1 m]
      grind
  refine ⟨F, shifts, fun j pos => ?_, fun v zero => ⟨?_, fun ι z => ?_⟩, fun v inv ψ a => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 pos
    rw [pow_succ', ← one_mul (F * _), ← mul_assoc, expand]
    rcases m with _ | m
    · simp [mean one_pos one]
    rw [sum_congr rfl fun c _ => by rw [one_mul, pow_succ', ← mul_assoc _ F, power m (d c), show 1 + 1 + m = m + 1 + 1 by ring]]
    simp
  · rw [mulVec_mulVec, shifts, smul_mulVec, ← mulVec_mulVec, zero]; simp
  · have kept : IsKept U 1 fun ψ => W.act 1 ψ *ᵥ v := fun ψ a u m z => by
      obtain ⟨X, -, e⟩ := (smooth u m).1 z
      simp only [show W.act 1 _ = _ from W.act_mul a z, e, ← mulVec_mulVec, add_mulVec, zero, mulVec_zero, add_zero, one_mulVec]
    rw [eq, smul_mulVec, mulVec_smul, sum_mulVec, mulVec_sum]
    simp only [mulVec_mulVec, ← W.act_mul z (d _), ← mul_assoc]
    exact congrArg _ ((move kept (z.mul one) one).trans (move kept one one).symm)
  · have each c : W.act 1 (φ * x c) *ᵥ v = W.act 1 ψ *ᵥ v := by
      have z := a.inv_mul (j := 0) (d c)
      conv_rhs => rw [← inv.2 _ z, mulVec_mulVec, ← W.act_mul a z, mul_inv_cancel_left]
    rw [eq, smul_mulVec, sum_mulVec]
    simp only [each, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul k]
    rw [inv_smul_smul₀ (by simp)]

theorem exists_multiset [IsAlgClosed k] [DecidableEq ℂ] : ∃ M : Multiset ℂ,
    (∀ j > 0, ∫ φ, normalise σ w W.trace j φ ∂𝔓.measure j = (M.map (· ^ j)).sum) ∧ ∀ ω ∈ M, ω ≠ 0 →
      ∃ α μ, σ α = (√(p : ℕ) : ℝ) ^ w * ω ∧ W.HasMultiplicity α μ ∧ M.count ω ≤ M.count (ω / (p : ℕ)) + μ := by
  classical
  obtain ⟨F, shifts, mean, into, same⟩ := W.exists_mean σ
  refine ⟨F.charpoly.roots.map fun α => σ α / ((√(p : ℕ) : ℝ) : ℂ) ^ w, fun j pos => ?_, Multiset.forall_mem_map_iff.2 fun α _ ne => ?_⟩
  · rw [powerSum_roots, ← mean j pos, ← pow_mul', ← integral_div]; rfl
  have α0 : α ≠ 0 := fun e => ne (by simp [e])
  have step (A : Matrix n n k) m v : (A - α • 1) ^ (m + 1) *ᵥ v = (A - α • 1) ^ m *ᵥ (A *ᵥ v - α • v) := by
    rw [pow_succ, ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec]
  have key m : ∀ v, W.N *ᵥ v = 0 → ((F.mulVecLin - α • 1 : End k _) ^ m) v = 0 →
      W.IsInvariant v ∧ ∀ φ, HasDegree 1 φ → (W.act 1 φ - α • 1) ^ m *ᵥ v = 0 := by
    induction m with
    | zero => rintro v - (rfl : v = 0); simp [IsInvariant]
    | succ m ih =>
      intro v zero nil
      obtain ⟨a, b⟩ := ih (F *ᵥ v - α • v) (by rw [mulVec_sub, (into v zero).1, mulVec_smul, zero]; simp) nil
      have inv : W.IsInvariant v := ⟨zero, fun ι z => by
        have := a.2 ι z
        rwa [mulVec_sub, (into v zero).2 ι z, sub_right_inj, mulVec_smul, smul_right_inj α0] at this⟩
      exact ⟨inv, fun φ d => by rw [step, same v inv φ d, b φ d]⟩
  let S := maxGenEigenspace F.mulVecLin α ⊓ LinearMap.ker W.N.mulVecLin
  refine ⟨α, finrank k S, (mul_div_cancel₀ _ (pow_ne_zero _ (sqrt_ne_zero p))).symm,
    ⟨finrank k (n → k), _, (finBasis k S).linearIndependent.map' S.subtype S.ker_subtype, fun i => and_assoc.1 ?_⟩, ?_⟩
  · exact key _ _ (finBasis k S i).2.2 (mem_genEigenspace_nat.1 (genEigenspace_le_genEigenspace_finrank _ _ _ (finBasis k S i).2.1))
  have sh : Shifts F W.N ((p : ℕ) : k)⁻¹ := by rw [Shifts, shifts, inv_smul_smul₀ (Nat.cast_ne_zero.2 p.2.ne_zero)]
  rw [show σ α / ((√(p : ℕ) : ℝ) : ℂ) ^ w / (p : ℕ) = σ (((p : ℕ) : k)⁻¹ * α) / ((√(p : ℕ) : ℝ) : ℂ) ^ w by simp; ring]
  simp only [Multiset.count_map_eq_count' _ _ (scale_injective σ p _), Polynomial.count_roots, ← finrank_eq]
  exact (finrank_eq_add _ W.N.mulVecLin).trans_le (Nat.add_le_add_right (Submodule.finrank_mono (sh.mulVecLin.map_le α)) _)

end FontaineMazurTheory.Local.Parameters.WeilDeligne
