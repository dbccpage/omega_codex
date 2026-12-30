import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.CentralEigenvalue
import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.LocalCriterion
import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.Chevalley
import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.EndomorphismPeriods

noncomputable section

open Filter Topology Matrix MeasureTheory FontaineMazurTheory FontaineMazurTheory.Character FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters FontaineMazurTheory.Local.Parameters.AtEll

namespace ReciprocityAllWeights.FrobeniusSemisimplicity₂

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ r w : ℕ} [hℓ : Fact ℓ.Prime] {p : Nat.Primes} {𝔓 : PrimeAbove Ω p}
  {R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} {σ : PadicAlgCl ℓ →+* ℂ}

local notation "𝕜" => PadicAlgCl ℓ

theorem exists_isEndMaps_away (D : Decomposition w R) (ne : (p : ℕ) ≠ ℓ) {W : WeilDeligne 𝔓 𝕜 (Fin r)} (hW : IsGrothendieck R W)
    {φ : 𝔓.group} (deg : HasDegree 1 φ) : ∃ V y, IsEndMaps D W φ V y := by
  have cont (i : D.ι) : Continuous (D.rep i) := by
    obtain ⟨span, bad, ar⟩ := D.simple i
    have tr := ar.continuous
    have comb A : ∃ c : Gal(Ω/ℚ) →₀ 𝕜, ∀ g, (A * D.rep i g).trace = ∑ x ∈ c.support, c x * (D.rep i (x * g)).trace := by
      obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (span ▸ Submodule.mem_top (x := A))
      exact ⟨c, by simp [Finsupp.sum, Finset.sum_mul]⟩
    choose c entry using fun a b => comb (.single b a 1)
    simp only [Matrix.trace_single_mul, one_smul] at entry
    refine continuous_matrix fun a b => ?_
    rw [funext (entry a b)]
    exact continuous_finset_sum _ fun x _ => continuous_const.mul (tr.comp (continuous_const_mul x))
  choose V hV using fun i => WeilDeligne.exists_of_continuous 𝔓 ne (D.rep i) (cont i)
  obtain ⟨y, hy⟩ : ∃ y : ∀ i, Matrix (Fin r) (Fin r) 𝕜 →ₗ[𝕜] Fin (D.rank i) → 𝕜, ∀ i x, y i x = D.proj i *ᵥ vec xᵀ :=
    ⟨fun i => ⟨⟨fun x => D.proj i *ᵥ vec xᵀ, fun _ _ => by rw [transpose_add, vec_add, mulVec_add]⟩,
      fun c x => show D.proj i *ᵥ vec (c • x)ᵀ = c • D.proj i *ᵥ vec xᵀ by rw [transpose_smul, vec_smul, mulVec_smul]⟩, fun _ _ => rfl⟩
  have tate {j} {ψ : 𝔓.group} (d : HasDegree j ψ) : inverseCyclotomic Ω ℓ ψ.val = ((p : ℕ) : 𝕜) ^ j := by
    simpa only [inv_inv] using (WeilDeligne.setting 𝔓 ne).tate_eq (isTate_inverseCyclotomic (Ω := Ω) (ℓ := ℓ)) d
  have inv (g : Gal(Ω/ℚ)) : (R g)⁻¹ = R g⁻¹ := Matrix.inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])
  have action i (g : Gal(Ω/ℚ)) x : D.rep i g *ᵥ y i x = inverseCyclotomic Ω ℓ g ^ w • y i (R g * x * R g⁻¹) := by
    rw [hy, hy, mulVec_mulVec, ← D.comm, ← mulVec_mulVec, kron_apply, kronecker_mulVec_vec, twist_apply, dual_apply, Matrix.smul_mul,
      Matrix.smul_mul, vec_smul, mulVec_smul, transpose_mul, transpose_mul, Matrix.mul_assoc]
  refine ⟨V, y, fun i => .inl ⟨ne, hV i⟩, fun x _ comm i => ?_, fun i x => ?_, fun x zero => ?_⟩
  · have fixed (ι : 𝔓.group) (z : HasDegree 0 ι) : D.rep i ι *ᵥ y i x = y i x := by
      have c : x * R ι = R ι * x := by simpa only [hW.1] using (comm ι z).eq
      rw [action, tate z, pow_zero, one_pow, one_smul, ← c, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    refine ⟨?_, fun ι z => by rw [(hV i).1]; exact fixed ι z⟩
    have := ((hV i).2.2 1 (y i x)).1 (.of_forall fun ι z => by rw [pow_one, sub_mulVec, fixed ι z, one_mulVec, sub_self])
    rwa [pow_one] at this
  · rw [(hV i).1, hW.1]
    simp only [action, tate deg, pow_one, inv]
  · have : (∑ i, D.incl i * D.proj i) *ᵥ vec xᵀ = 0 := by
      rw [sum_mulVec]
      exact Finset.sum_eq_zero fun i _ => by rw [← mulVec_mulVec, ← hy, zero, mulVec_zero]
    rwa [D.sum, one_mulVec, vec_eq_zero_iff, transpose_eq_zero] at this

theorem BelongsTo.isSemisimple [Inputs.EllipticCurves] {𝔔 : ∀ p, PrimeAbove Ω p} {𝒮 : Set (Parameter 𝔔)} {W : WeilDeligne (𝔔 p) 𝕜 (Fin r)}
    (hW : BelongsTo R W) (c : IsComplete σ 𝒮) (h : IsSimple w R) {j χ} (pos : 0 < j) (deg : HasDegree j χ) : IsSemisimple (W.act j χ) := by
  obtain ⟨φ, one⟩ := (𝔔 p).exists_degree 1
  obtain ⟨D⟩ := h.nonempty_decomposition
  obtain ⟨V, y, maps⟩ : ∃ V y, IsEndMaps D W φ V y := by
    rcases hW with ⟨ne, g⟩ | ⟨a, E, B, rfl⟩
    · exact exists_isEndMaps_away D ne g one
    · exact exists_isEndMaps_above D a E B one
  refine hW.isSemisimple_of h one (fun x flat inertia twice => maps.injective _ fun i => ?_) pos deg
  have step z : ((V i).act 1 φ - ((p : ℕ) : 𝕜) ^ w • 1) *ᵥ y i z = ((p : ℕ) : 𝕜) ^ w • y i (W.act 1 φ * z * (W.act 1 φ)⁻¹ - z) := by
    rw [sub_mulVec, maps.act, smul_mulVec, one_mulVec, map_sub, smul_sub]
  have := (maps.belongs i).mulVec_eq_zero c (D.simple i) one (maps.invariant x flat inertia i)
    (by rw [pow_two, ← mulVec_mulVec, step, mulVec_smul, step, twice, map_zero, smul_zero, smul_zero])
  rw [step] at this
  exact (smul_eq_zero.1 this).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 p.2.ne_zero))

end ReciprocityAllWeights.FrobeniusSemisimplicity₂
