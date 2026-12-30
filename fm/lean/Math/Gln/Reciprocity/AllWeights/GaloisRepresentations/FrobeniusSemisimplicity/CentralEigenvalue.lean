import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.EulerFactorOrder
import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.StrictInequalityAwayFromEll
import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.StrictInequalityAtEll

noncomputable section

open Filter Topology Matrix MeasureTheory FontaineMazurTheory FontaineMazurTheory.Character FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters FontaineMazurTheory.Local.Parameters.AtEll

namespace ReciprocityAllWeights.FrobeniusSemisimplicity₂

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ r w : ℕ} [hℓ : Fact ℓ.Prime] {p : Nat.Primes} {𝔓 : PrimeAbove Ω p}
  {R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} {σ : PadicAlgCl ℓ →+* ℂ}

local notation "𝕜" => PadicAlgCl ℓ

theorem exists_isBlock_of_sq {W : WeilDeligne 𝔓 𝕜 (Fin r)} {α : 𝕜} {μ : ℕ} (h : W.HasMultiplicity α μ) {φ : 𝔓.group}
    (deg : HasDegree 1 φ) {y} (inv : W.IsInvariant y) (sq : (W.act 1 φ - α • 1) ^ 2 *ᵥ y = 0) (ne : (W.act 1 φ - α • 1) *ᵥ y ≠ 0) :
    ∃ d ≥ μ, ∃ (X : Matrix (Fin r) (Fin d) 𝕜) (Φ : Matrix (Fin d) (Fin d) 𝕜), IsBlock W φ α X Φ := by
  obtain ⟨m, x, indep, h⟩ := h
  obtain ⟨V, mem⟩ : ∃ V : Submodule 𝕜 (Fin r → 𝕜), ∀ v, v ∈ V ↔
      W.N *ᵥ v = 0 ∧ (∀ ι, HasDegree 0 ι → W.act 0 ι *ᵥ v = v) ∧ (W.act 1 φ - α • 1) ^ (m + 2) *ᵥ v = 0 :=
    ⟨LinearMap.ker W.N.mulVecLin ⊓ ((⨅ (ι) (_ : HasDegree 0 ι), LinearMap.eqLocus (W.act 0 ι).mulVecLin .id) ⊓
      LinearMap.ker ((W.act 1 φ - α • 1) ^ (m + 2)).mulVecLin), by simp⟩
  have stable : ∀ v ∈ V, toLin' (W.act 1 φ) v ∈ V := by
    simp only [mem, toLin'_apply, mulVec_mulVec]
    refine fun v ⟨a, b, c⟩ => ⟨?_, fun ι hι => ?_, ?_⟩
    · rw [W.shifts one_pos deg, smul_mulVec, ← mulVec_mulVec, a, mulVec_zero, smul_zero]
    · conv_rhs => rw [← b _ (hι.conj φ), mulVec_mulVec, ← W.act_mul deg (hι.conj φ)]
      rw [← W.act_mul hι deg, mul_assoc, mul_inv_cancel_left]
    · rw [(((Commute.refl (W.act 1 φ)).sub_left ((Commute.one_left _).smul_left α)).pow_left (m + 2)).eq, ← mulVec_mulVec, c,
        mulVec_zero]
  have hy : y ∈ V := (mem y).2 ⟨inv.1, inv.2, by rw [pow_add, ← mulVec_mulVec, sq, mulVec_zero]⟩
  have hx i : x i ∈ V := (mem _).2 ⟨(h i).1, (h i).2.1, by
    rw [add_comm, pow_add, ← mulVec_mulVec, (h i).2.2 φ deg, mulVec_zero]⟩
  let b := (Module.finBasis 𝕜 V).equivFun
  obtain ⟨s, hs⟩ := b.toLinearMap.exists_extend
  obtain ⟨X, hX⟩ : ∃ X : Matrix (Fin r) _ 𝕜, ∀ v, X *ᵥ v = (b.symm v).val :=
    ⟨LinearMap.toMatrix' (V.subtype ∘ₗ b.symm.toLinearMap), fun _ => LinearMap.toMatrix'_mulVec ..⟩
  have read (v : V) : LinearMap.toMatrix' s *ᵥ v.val = b v := (LinearMap.toMatrix'_mulVec ..).trans (LinearMap.congr_fun hs v)
  generalize LinearMap.toMatrix' s = X' at read
  have one : X' * X = 1 := ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, hX, read, b.apply_symm_apply, one_mulVec]
  have inside v : X *ᵥ v ∈ V := hX v ▸ (b.symm v).2
  obtain ⟨Φ, semi⟩ : ∃ Φ, W.act 1 φ * X = X * Φ := ⟨X' * (W.act 1 φ * X), ext_iff_mulVec.2 fun v => by
    simp only [← mulVec_mulVec]
    rw [read ⟨W.act 1 φ *ᵥ X *ᵥ v, stable _ (inside v)⟩, hX (b _), b.symm_apply_apply]⟩
  have step : (W.act 1 φ - α • 1) * X = X * (Φ - α • 1) := by simp [Matrix.sub_mul, Matrix.mul_sub, semi]
  have pow (i : ℕ) : (W.act 1 φ - α • 1) ^ i * X = X * (Φ - α • 1) ^ i := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, Matrix.mul_assoc, step, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, pow_succ]
  have onto : X *ᵥ b ⟨y, hy⟩ = y := by rw [hX, b.symm_apply_apply]
  simp only [mem, mulVec_mulVec] at inside
  refine ⟨_, ?_, X, Φ, ⟨X', one⟩, ext_iff_mulVec.2 fun v => by rw [(inside v).1, zero_mulVec],
    fun ι hι => ext_iff_mulVec.2 fun v => (inside v).2.1 ι hι, semi, ⟨m + 2, ext_iff_mulVec.2 fun v => ?_⟩, fun zero => ne ?_⟩
  · let z i : V := ⟨x i, hx i⟩
    simpa using (LinearIndependent.of_comp V.subtype (v := z) indep).fintype_card_le_finrank
  · have := congrArg (X' *ᵥ ·) (inside v).2.2
    simp only [pow, mulVec_mulVec, ← Matrix.mul_assoc, one, Matrix.one_mul, mulVec_zero] at this
    rw [this, zero_mulVec]
  · have := congrArg (· *ᵥ b ⟨y, hy⟩) step
    simp only [zero, Matrix.mul_zero, zero_mulVec, ← mulVec_mulVec, onto] at this
    exact this

variable [Inputs.EllipticCurves] {𝔔 : ∀ p, PrimeAbove Ω p} {𝒮 : Set (Parameter 𝔔)} {W : WeilDeligne (𝔔 p) (PadicAlgCl ℓ) (Fin r)} {β : ℕ}

theorem BelongsTo.mulVec_eq_zero (hW : BelongsTo R W) (c : IsComplete σ 𝒮) (h : IsSimple (2 * β) R) {φ} (deg : HasDegree 1 φ) {y}
    (inv : W.IsInvariant y) (sq : (W.act 1 φ - ((p : ℕ) : 𝕜) ^ β • 1) ^ 2 *ᵥ y = 0) : (W.act 1 φ - ((p : ℕ) : 𝕜) ^ β • 1) *ᵥ y = 0 := by
  by_contra ne
  obtain ⟨bad, ar⟩ := h.arithmetic
  obtain ⟨P, belongs⟩ := c.exists_belongs ar
  obtain ⟨μ, count, has⟩ := hW.exists_hasMultiplicity c h belongs
  obtain ⟨d, le, X, Φ, block⟩ := exists_isBlock_of_sq has deg inv sq ne
  obtain ⟨_, G, _, _, K, _, _, T, M, windows, -, -, ⟨members⟩, real⟩ := exists_listTower ar.ell_mem (fun _ : Unit => ar) σ
  obtain ⟨r', U, real⟩ := real ()
  obtain rfl : r = r' := by simpa using real.rank_eq
  have conductor : T.LogConductor := c.logConductor members
  have cont : Continuous U := continuous_matrix fun a b => continuous_iff_continuousAt.2 fun k => by
    obtain ⟨C, lip⟩ := real.lipschitz
    exact tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ => norm_nonneg _) (lip · k a b) <|
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have root : ((√(p : ℕ) : ℝ) : ℂ) ^ 2 = (p : ℕ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have value : σ (((p : ℕ) : 𝕜) ^ β) = (√(p : ℕ) : ℝ) ^ (2 * β) * (1 : ℂ) := by
    rw [map_pow, map_natCast, mul_one, pow_mul, root]
  have unit : ‖(1 : ℂ)‖ = 1 := norm_one
  have strict : ∀ᵐ v, T.prime v = p → d < Module.finrank ℂ (localEigenspace (T.kernel v) p U 1) := by
    rcases hW with ⟨away, g⟩ | ⟨a, E, B, rfl⟩
    · exact isStrict_away h away g T windows conductor real deg value unit block
    · exact isStrict_above h a E B T windows conductor real deg value unit block
  have lt := T.le_count p.2 unit.ge cont (fun _ _ => real.map_mul trivial trivial)
    (E := fun v => localEigenspace (T.kernel v) p U 1) (fun _ _ => .rfl) (c.norm_root_le ar belongs p)
    (fun _ => (real.hasCharacter ar).integral_ofDegree c.toIsSystem belongs p) (m := d + 1) strict
  exact Nat.not_succ_le_self d (lt.trans (le_trans (by convert count) le))

end ReciprocityAllWeights.FrobeniusSemisimplicity₂
