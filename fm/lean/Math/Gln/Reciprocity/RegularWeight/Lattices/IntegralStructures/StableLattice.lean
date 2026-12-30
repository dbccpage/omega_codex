import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.StableLattice

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace NormFunctor.StableLattice₃
variable {l : ℕ} [Fact l.Prime]

theorem powSmall (K₀ : ℝ) : ∃ k : ℕ, ‖(l : Ql l) ^ k‖ * K₀ ≤ 1 := by
  have hD : 0 < |K₀| + 1 := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hD) (LocalLiftingRing.norm_l (l := l))
  refine ⟨k, ?_⟩
  rw [norm_pow]
  calc _ ≤ ‖(l : Ql l)‖ ^ k * (|K₀| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self K₀]) (by positivity)
    _ ≤ (|K₀| + 1)⁻¹ * (|K₀| + 1) := mul_le_mul_of_nonneg_right hk.le hD.le
    _ = 1 := inv_mul_cancel₀ hD.ne'

theorem latGen {Γ : Type} [Group Γ] (ι : Ql l ≃+* ℂ) (E : Cf l) (fd : FiniteDimensional ℚ_[l] E) {δ : Type}
    [Fintype δ] [DecidableEq δ] (Wc : Γ →* Matrix δ δ ℂ) (K₀ : ℝ)
    (h : ∀ γ p q, ι.symm (Wc γ p q) ∈ E ∧ ‖ι.symm (Wc γ p q)‖ ≤ K₀) :
    ∃ (d : ℕ) (W : Γ →* Matrix (Fin d) (Fin d) (OE E)) (e : (δ → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)),
      ∀ γ v, e (Wc γ *ᵥ v) = (W γ).map (fun o => ι (o : Ql l)) *ᵥ e v := by
  have := DworkFamily.StableLatticeBoundedMonoid.pid E fd
  let σ := Fintype.equivFin δ
  set d := Fintype.card δ
  let f : OE E →+* Ql l := (OE E).subtype
  let Ws : Γ →* Matrix (Fin d) (Fin d) ℂ :=
    { toFun := fun γ => (Wc γ).submatrix σ.symm σ.symm
      map_one' := by simp
      map_mul' := fun a b => by rw [map_mul, ← Matrix.submatrix_mul_equiv _ _ _ σ.symm _] }
  let s : Γ → Matrix (Fin d) (Fin d) (Ql l) := fun γ => (ι.symm : ℂ →+* Ql l).mapMatrix (Ws γ)
  have smul : ∀ a b, s (a * b) = s a * s b := fun a b => by simp only [s, map_mul]
  have sone : s 1 = 1 := by simp only [s, map_one]
  obtain ⟨k, hk⟩ := powSmall (l := l) K₀
  have c0 : ((l : OE E) ^ k) ≠ 0 := pow_ne_zero _ fun e => LocalLiftingRing.l_ne (l := l) (by simpa using congrArg Subtype.val e)
  obtain ⟨B, dB, hB⟩ := DworkFamily.StableLatticeBoundedMonoid.exists_lat f (S := Set.range s) c0 ⟨1, sone⟩
    (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      exact ⟨a * b, smul a b⟩)
    (by
      rintro _ ⟨γ, rfl⟩ i j
      have hx := h γ (σ.symm i) (σ.symm j)
      refine ⟨⟨(l : Ql l) ^ k * ι.symm (Wc γ (σ.symm i) (σ.symm j)), LocalLiftingRing.mem_coefficientRing_iff.2 ⟨mul_mem (pow_mem (natCast_mem E l) k) hx.1, ?_⟩⟩, ?_⟩
      · rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left hx.2 (norm_nonneg _)).trans hk
      · simp [f, s, Ws])
  choose A hA using fun γ => hB (s γ) ⟨γ, rfl⟩
  set Bf := B.map f with hBf
  have uB : IsUnit Bf.det := by
    have : Bf.det = f B.det := by
      rw [hBf, show B.map f = f.mapMatrix B from rfl, ← RingHom.map_det]
    rw [this]
    exact isUnit_iff_ne_zero.2 fun e => dB (Subtype.ext (by simpa [f] using e))
  have key : ∀ γ, (A γ).map f = Bf⁻¹ * s γ * Bf := fun γ => by
    rw [Matrix.mul_assoc, hA γ, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ uB, Matrix.one_mul]
  have inj : Function.Injective (fun M : Matrix (Fin d) (Fin d) (OE E) => M.map f) :=
    Matrix.map_injective Subtype.val_injective
  let Wm : Γ →* Matrix (Fin d) (Fin d) (OE E) :=
    { toFun := A
      map_one' := inj (by
        dsimp only
        rw [key, sone, Matrix.mul_one, Matrix.nonsing_inv_mul _ uB]
        simp)
      map_mul' := fun a b => inj (by
        dsimp only
        rw [Matrix.map_mul, key, key, key, smul]
        simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ uB]) }
  let Y : Matrix (Fin d) (Fin d) ℂ := (ι : Ql l →+* ℂ).mapMatrix Bf
  have uY : IsUnit Y.det := by
    rw [← RingHom.map_det]
    exact uB.map _
  have back : ∀ γ, (ι : Ql l →+* ℂ).mapMatrix (s γ) = Ws γ := fun γ => by
    ext i j; simp [s]
  have hW : ∀ γ, Ws γ * Y = Y * (Wm γ).map (fun o => ι (o : Ql l)) := fun γ => by
    have := congrArg (ι : Ql l →+* ℂ).mapMatrix (hA γ)
    rw [map_mul, map_mul, back] at this
    rw [this]
    rfl
  let e : (δ → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun v => Y⁻¹ *ᵥ (fun i => v (σ.symm i))
      invFun := fun u j => (Y *ᵥ u) (σ j)
      map_add' := fun v w => by
        rw [← Matrix.mulVec_add]; rfl
      map_smul' := fun a v => by
        rw [RingHom.id_apply, ← Matrix.mulVec_smul]; rfl
      left_inv := fun v => by
        ext j
        simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ uY]
      right_inv := fun u => by
        simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ uY] }
  refine ⟨d, Wm, e, fun γ v => ?_⟩
  have e1 : (fun i => (Wc γ *ᵥ v) (σ.symm i)) = Ws γ *ᵥ fun i => v (σ.symm i) := by
    ext i
    simp [Ws, Matrix.mulVec, dotProduct]
    exact (Fintype.sum_equiv σ.symm _ _ (fun _ => rfl)).symm
  have e2 : Y⁻¹ * Ws γ = (Wm γ).map (fun o => ι (o : Ql l)) * Y⁻¹ := by
    calc Y⁻¹ * Ws γ = Y⁻¹ * (Ws γ * Y) * Y⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ uY, Matrix.mul_one]
      _ = _ := by rw [hW, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ uY, Matrix.one_mul]
  show Y⁻¹ *ᵥ (fun i => (Wc γ *ᵥ v) (σ.symm i)) = _ *ᵥ (Y⁻¹ *ᵥ fun i => v (σ.symm i))
  rw [e1, Matrix.mulVec_mulVec, e2, ← Matrix.mulVec_mulVec]
end NormFunctor.StableLattice₃
