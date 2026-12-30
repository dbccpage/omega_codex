import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.ChainComparison
import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.IntermediateLattices

noncomputable section
namespace FormsAsCovers.Tests.Hecke
open Grand Grand.𝔸 Grand.Chain FormsAsCovers.Tube Global NumberField
open scoped Matrix
variable {n N d : ℕ} {c : Chain n} {x y : Frame n} {g : GL (Fin n) 𝔸} {v : Fin n → 𝔸}

theorem adelic_mem (x : Frame n) (m : finite v ∈ lattice (Fin n) 1) : finite ((adelic x).1 *ᵥ v) ∈ lattice (Fin n) 1 := by
  have := mulVec_mem_lattice (A := (adelic x).1.map Prod.snd) (q := 1) (fun i j => by simp [adelic_apply]) m
  rwa [one_mul, ← finite_mulVec] at this

@[simp] theorem adelicLattice_mul_adelic : win (g * adelic x) = win g := by
  have le (g x) : win g ≤ win (g * adelic (n := n) x) := fun v m => by simpa [mem_window_iff_mem_lattice, -Matrix.coe_units_inv] using adelic_mem x⁻¹ (mem_window_iff_mem_lattice.1 m)
  exact le_antisymm (by simpa using le (g * adelic x) x⁻¹) (le ..)

theorem realGL_adelic : realGL (adelic x) = x.1 := realGL_joinGL ..

theorem absDet_adelic : absDet (adelic x) = |x.1.1.det| := absDet_joinGL _ ⟨x.2, rfl⟩

theorem Shifts.spot [NeZero N] (h : Shifts g x y) : spot (span N y) = spot (span N x) + Real.log (absDet g) := by
  obtain ⟨γ, e⟩ := h
  have := congrArg absDet e
  simp only [map_mul, absDet_adelic, absDet_rationalGL, mul_one] at this
  rw [spot_span, spot_span, this, Real.log_mul (absDet_pos g).ne' (abs_ne_zero.2 (Matrix.GeneralLinearGroup.det_ne_zero _))]; ring

def Clears (d : ℕ) (g h : GL (Fin n) 𝔸) : Prop := ∀ v ∈ win g, d • v ∈ win h

theorem Clears.of_mul {h k} (l : Clears d (g * h) (g * k)) : Clears d h k := fun v m =>
  mulVec_mem_adelicLattice_mul_iff.1 (by simpa only [Matrix.mulVec_smul] using l _ (mulVec_mem_adelicLattice_mul_iff.2 m))

theorem Clears.exists_int {γ : GL (Fin n) ℚ} (h : Clears d (ratGL γ) 1) : ∃ A : Matrix (Fin n) (Fin n) ℤ, A.map Int.cast = d • γ.1 := by
  have this (j) := exists_diag (q := d • γ.1 *ᵥ Pi.single j 1) <| by
    rw [map_nsmul, ← rationalGL_mulVec, ← mem_adelicLattice_one_iff]
    exact h _ (mulVec_mem_adelicLattice_iff.2 (by convert finite_diag_mem (Pi.single j 1); ext1; simp [rat, Tube.diag, Pi.single_apply]))
  choose A e using this
  refine ⟨.of fun i j => A j i, Matrix.ext fun i j => (algebraMap ℚ 𝔸).injective ?_⟩
  exact (map_intCast _ _).trans ((congrFun (e j) i).trans (congrArg (algebraMap ℚ 𝔸) (by simp [-nsmul_eq_mul])))

attribute [local irreducible] duration age start stop

theorem Shifts.related (h : Shifts g x y) (one : realGL g = 1) (h₁ : Clears d g 1) (h₂ : Clears d 1 g) (z : d * d * N ≠ 0) (i : In (d * d * N) c x)
    (l : c.zp (d * d * N) < duration (look c x)) : In N (g⁻¹ • c) y ∧ Related (g⁻¹ • c) c y x d 1 (c.zp (d * d * N)) := by
  obtain ⟨γ, e⟩ := h
  have zd : d ≠ 0 := by grind
  obtain ⟨A, hA⟩ := Clears.exists_int (γ := γ) (d := d) (.of_mul (g := adelic x) (by
    rw [e, mul_one, ← one_mul (adelic x)]; simpa only [Clears, adelicLattice_mul_adelic] using h₁))
  obtain ⟨B, hB⟩ := Clears.exists_int (γ := γ⁻¹) (d := d) (.of_mul (g := g * adelic y) (by
    nth_rw 1 [← e]; rw [map_inv, mul_inv_cancel_right, mul_one, ← one_mul (adelic x)]; simpa only [Clears, adelicLattice_mul_adelic] using h₂))
  have cast {A : Matrix _ _ ℤ} {γ : GL (Fin n) ℚ} (h : A.map Int.cast = d • γ.1) (R : Type) [CommRing R] [Algebra ℚ R] :
      A.map Int.cast = d • (Matrix.GeneralLinearGroup.map (algebraMap ℚ R) γ).1 :=
    Matrix.ext fun i j => by simpa [-nsmul_eq_mul] using congrArg (algebraMap ℚ R <| · i j) h
  have mul {A B : Matrix _ _ ℤ} {γ δ : GL (Fin n) ℚ} (a : A.map Int.cast = d • γ.1) (b : B.map Int.cast = d • δ.1) (e : γ * δ = 1) : A * B = (d * d : ℕ) :=
    Matrix.map_injective (Int.cast_injective (α := ℚ)) <| by
      dsimp only
      rw [cast_mul, a, b, smul_mul_smul, ← Units.val_mul, e, Units.val_one, nsmul_one]
      exact (map_natCast (Int.castRingHom ℚ).mapMatrix _).symm
  have AB := mul hA hB (mul_inv_cancel γ)
  have re : x.1 * Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) γ = y.1 := by
    have := congrArg realGL e
    simp only [map_mul, realGL_adelic, one, one_mul] at this
    rw [← this]; congr 1
  have ez (m) : (look c x).zp m = c.zp m := smul_fibreWeight ..
  have le : c.zp (d * d) ≤ c.zp (d * d * N) := by simpa only [ez] using (le_add_of_nonneg_right (fibreWeight_nonneg ..)).trans (zParameter_mul i.1.sharp z).ge
  obtain ⟨s, a, ⟨s₁, s₂⟩, ⟨t₁, t₂⟩, u, w⟩ := i.2.sub (g := natScalarGL zd * ratGL γ) i.1 z (ez _ ▸ l) AB rfl (by
    rw [cast hA, Units.val_mul, val_natScalarGL, nsmul_eq_mul]; rfl)
  have same := ((i.1.fixes zd).conj (ratGL γ)).same
  have eq : (ratGL γ)⁻¹ • look c x = look (g⁻¹ • c) y := by simp only [look, ← mul_smul, ← mul_inv_rev, e]
  rw [← mul_smul, show ((ratGL γ)⁻¹ * natScalarGL zd * ratGL γ)⁻¹ * (ratGL γ)⁻¹ = (natScalarGL zd * ratGL γ)⁻¹ by group, eq] at same
  obtain ⟨e₁, -, -, e₂, e₃, -, e₄, e₅⟩ := same_data same
  simp only [e₁, e₂, e₃, e₄, e₅, (same_data same.mirror).2.2.2.2.2.2.1, ez] at s a s₁ s₂ t₁ t₂ u w
  have lt : (look c x).zp (d * d) < duration (look c x) := by linarith [ez (d * d)]
  have mz := i.1.mirror_zp_eq_of_min_lt_duration (mul_ne_zero zd zd) (min_lt_of_left_lt lt)
  refine ⟨⟨s, a⟩, by unfold duration; linarith, B, A, ?_, ?_, fun v o => ⟨fun _ => ?_, fun _ => ?_⟩⟩
  · rw [cast hB, mul_smul_comm, ← Units.val_mul, ← re, map_inv, mul_inv_cancel_right, Nat.cast_smul_eq_nsmul]
  · rw [cast hA, mul_smul_comm, ← Units.val_mul, re, Nat.cast_smul_eq_nsmul]
  · have k : A *ᵥ B *ᵥ v = (d * d) • v := by rw [Matrix.mulVec_mulVec, AB, Matrix.natCast_mulVec, Nat.cast_smul_eq_nsmul]
    have z : B *ᵥ v ≠ 0 := fun e => smul_ne_zero (mul_ne_zero zd zd) o (by rw [← k, e, Matrix.mulVec_zero])
    have := u _ z
    rw [k, i.1.age_nsmul (mul_ne_zero zd zd) lt o, ez] at this
    exact ⟨z, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · have k : v ᵥ* A ᵥ* B = (d * d) • v := by rw [Matrix.vecMul_vecMul, AB, ← nsmul_one, Matrix.vecMul_smul, Matrix.vecMul_one]
    have z : v ᵥ* A ≠ 0 := fun e => smul_ne_zero (mul_ne_zero zd zd) o (by rw [← k, e, Matrix.zero_vecMul])
    have := w _ z
    rw [k, i.1.mirror.age_nsmul (mul_ne_zero zd zd) (by rwa [mz, i.1.duration_mirror]) o, mz, ez] at this
    exact ⟨z, abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem Related.mono {c' ρ ε ε'} (h : Related c c' x y d ρ ε) (l : ε ≤ ε') : Related c c' x y d ρ ε' :=
  let ⟨e, A, B, a, b, h⟩ := h
  ⟨by linarith, A, B, a, b, fun v o => ⟨fun k => ((h v o).1 k).imp_right l.trans', fun k => ((h v o).2 k).imp_right l.trans'⟩⟩

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] {J : Type} [Fintype J]

def inWindow (u : GL (Fin n) 𝔸) (c : Chain n) : Chain n := (reframe u)⁻¹ • c

theorem view_inWindow : view (inWindow g c) 1 = g⁻¹ • view c 1 := by
  rw [← view_reframe, one_mul, ← view_smul (g := (reframe g)⁻¹) (c := c), inv_mul_cancel, inWindow]

theorem agree_of_shifts {u : J → GL (Fin n) 𝔸} {f : J → Lattices n N → ℝ} {σ R ε : ℝ} (fix : c.IsFixed) (lin : ∀ α, reframe (u α) ∈ linearGL n)
    (one : ∀ α, realGL (u α) = 1) (z : d ≠ 0) (cl : ∀ α β, Clears d (u α) (u β)) (l : c.zp (d * d * N) ≤ ε)
    (sum : ∀ β, ∀ x ∈ frames n, ∃ y : J → Frame n, (∀ α, Shifts ((u β)⁻¹ * u α) x (y α)) ∧ ∑ α, f α (span N (y α)) = 0) :
    Agree (fun α => view (inWindow (u α) c) 1) f (fun α => σ + Real.log (absDet (u α))) 1 d R ε := fun β x m _ i lt near => by
  have z : d * d * N ≠ 0 := by simp [z, NeZero.ne]
  have ez (m) : (view (inWindow (u β) c) 1).zp m = c.zp m := by simp [inWindow]
  have ev : look (view (inWindow (u β) c) 1) x = view c (reframe (u β) * Frame.toGL x) := by
    rw [← view_toGL, ← view_smul (g := (reframe (u β))⁻¹) (c := c), inv_mul_cancel_left, inWindow]
  obtain ⟨k, mk, a⟩ := (ev ▸ i.1).exists_accurate fix (mul_mem (lin β) m) z (by rw [← ev]; linarith)
  obtain ⟨s, e₁, e₂, e₃⟩ := change_basis (y := x * (1, k)) (γ := 1) i.1 (by simp)
  replace a : Accurate (look (view (inWindow (u β) c) 1) (x * (1, k))) (d * d * N) := by rw [← look_look, ev]; exact a
  obtain ⟨y, sh, sum⟩ := sum β (x * (1, k)) (mul_mem m mk)
  refine ⟨y, by simpa, fun α => ?_⟩
  have := (sh α).related (by simp [one]) (.of_mul (g := u β) (by simpa using cl α β)) (.of_mul (g := u β) (by simpa using cl β α)) z ⟨s, a⟩
    (by rw [ez, e₁]; linarith)
  rw [ez, show ((u β)⁻¹ * u α)⁻¹ • view (inWindow (u β) c) 1 = view (inWindow (u α) c) 1 by simp [view_inWindow, mul_smul]] at this
  refine ⟨this.1, ?_, by simpa [Related, e₁, e₂, e₃] using this.2.mono l⟩
  convert near using 2
  rw [(sh α).spot, map_mul, map_inv, Real.log_mul (inv_pos.2 (absDet_pos _)).ne' (absDet_pos _).ne']
  simp [spot_span]; ring

end FormsAsCovers.Tests.Hecke
