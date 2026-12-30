import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.Defs
import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.Criterion
import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.InductionSummand

noncomputable section

open Filter Topology Matrix MeasureTheory FontaineMazurTheory FontaineMazurTheory.Character FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters FontaineMazurTheory.Local.Parameters.AtEll

namespace ReciprocityAllWeights.FrobeniusSemisimplicity₂

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ r w : ℕ} [hℓ : Fact ℓ.Prime] {p : Nat.Primes} {𝔓 : PrimeAbove Ω p}
  {R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} {σ : PadicAlgCl ℓ →+* ℂ}

local notation "𝕜" => PadicAlgCl ℓ

variable {W : WeilDeligne 𝔓 (PadicAlgCl ℓ) (Fin r)}

theorem BelongsTo.isUnit (hW : BelongsTo R W) {j φ} (deg : HasDegree j φ) : IsUnit (W.act j φ) := by
  rcases hW with ⟨-, act, -⟩ | ⟨-, E, B, rfl⟩
  · rw [act]
    exact (Group.isUnit _).map R
  · have key (m : ℕ) := B.exists_dual (w := m) (ρ' := (twist (dual R) m).comp (Periods.restrict E.e))
      (fun g => by simp [← Periods.algebraMap_tate, Periods.tate_restrict, cyc_apply]) (E.isWeil deg)
    obtain ⟨D, pair, -⟩ := key 0
    rw [pow_zero, one_smul] at pair
    have unit := Matrix.isUnit_det_of_right_inverse pair
    rw [det_transpose] at unit
    exact (Matrix.isUnit_iff_isUnit_det _).2 unit

theorem BelongsTo.isNilpotent (hW : BelongsTo R W) : IsNilpotent W.N := by
  rcases hW with ⟨-, -, mono, -⟩ | ⟨-, E, B, rfl⟩
  · obtain ⟨φ, one⟩ := 𝔓.exists_degree 1
    exact (mono 1 φ one_pos one).isNilpotent
  · exact (FontaineMazurTheory.Automorphy.CMFields.Above.eventually_pow_eq_zero B).exists

theorem BelongsTo.eventually_exp (hW : BelongsTo R W) : ∀ᶠ τ in 𝓝 (1 : 𝔓.group), HasDegree 0 τ → ∃ c : 𝕜, W.act 0 τ = IsNilpotent.exp (c • W.N) := by
  rcases hW with ⟨-, act, mono, -⟩ | ⟨-, E, B, rfl⟩
  · obtain ⟨φ, one⟩ := 𝔓.exists_degree 1
    rw [act]
    exact ((continuous_subtype_val.tendsto (1 : 𝔓.group)).eventually (mono 1 φ one_pos one).eventually).mono
      fun ι h zero => h (isFrobeniusPow_zero.1 zero)
  · exact (E.tendsto_lift.eventually_mem B.H.mem_nhds_one).mono fun _ m _ => ⟨0, by simp [B.mat_of_mem m]⟩

theorem BelongsTo.isPure (hW : BelongsTo R W) (h : IsSimple w R) {φ} (deg : HasDegree 1 φ) : ReciprocityAllWeights.WeightMonodromy₂.IsPure (W.act 1 φ) W.N p w := by
  obtain ⟨bad, ar⟩ := h.arithmetic
  rcases hW with ⟨ne, act, mono, -⟩ | ⟨a, E, B, rfl⟩
  · have bounds := (WeilDeligne.setting 𝔓 ne).hasBounds (i := .id _) (σ := φ.val⁻¹) (w := w) .id one_ne_zero deg
      ⟨bad, _, by rwa [MonoidHom.range_eq_top.2 Function.surjective_id], fun _ => rfl⟩ (mono 1 φ one_pos deg)
    simpa only [act, inv_inv, pow_one] using ReciprocityAllWeights.WeightMonodromy₂.isPure_of_hasBounds bounds
  · obtain ⟨m, bounds⟩ := B.exists_hasBounds a ar one_pos (E.isWeil deg)
    have pure : ReciprocityAllWeights.WeightMonodromy₂.IsPure (B.mat 1 (E.lift φ)) B.N (ℓ ^ 1) w :=
      .of_smul (M := m) bounds.ne_zero (by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using ReciprocityAllWeights.WeightMonodromy₂.isPure_of_hasBounds bounds)
    rw [pow_one] at pure
    exact (congrArg (fun Q => ReciprocityAllWeights.WeightMonodromy₂.IsPure (B.mat 1 (E.lift φ)) B.N Q w) E.eq).mpr pure

theorem BelongsTo.isSemisimple_of (hW : BelongsTo R W) (h : IsSimple w R) {φ} (deg : HasDegree 1 φ)
    (once : ∀ x, Commute x W.N → (∀ τ, HasDegree 0 τ → Commute x (W.act 0 τ)) →
      W.act 1 φ * (W.act 1 φ * x * (W.act 1 φ)⁻¹ - x) * (W.act 1 φ)⁻¹ - (W.act 1 φ * x * (W.act 1 φ)⁻¹ - x) = 0 → W.act 1 φ * x * (W.act 1 φ)⁻¹ - x = 0)
    {j χ} (pos : 0 < j) (hχ : HasDegree j χ) : IsSemisimple (W.act j χ) := by
  obtain ⟨U, sub, isOpen, one⟩ := mem_nhds_iff.1 hW.eventually_exp
  obtain ⟨O, le⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen one
  have : O.toSubgroup.FiniteIndex := ⟨O.toSubgroup.index_ne_zero_of_finite⟩
  exact criterion (nonempty_complexEmbedding ℓ).some (deg := fun j (φ : 𝔓.group) => HasDegree j φ)
    ⟨hasDegree_one, HasDegree.mul, HasDegree.inv_mul, fun ψ d => d.conj ψ⟩ p.2.two_le W.act_mul W.shifts hW.isUnit hW.isNilpotent
    O.toSubgroup (fun τ m => sub (le m)) deg (hW.isPure h deg) once pos hχ

end ReciprocityAllWeights.FrobeniusSemisimplicity₂
