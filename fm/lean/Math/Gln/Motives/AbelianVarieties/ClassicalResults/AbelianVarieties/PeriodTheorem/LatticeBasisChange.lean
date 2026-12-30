import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.PeriodTheorem
open ShtukaTheory.Abelian Matrix
open AppellHumbert₂ (E Period lat Theta Principal)
open SiegelFamily (Frame chg)
open CanonicalThetaHeight (CanonicalThetaHeightLE val rat)

namespace Move

def conj (R : Type) {A : Type} [CommRing R] [Ring A] [Algebra R A] {P P' : A} (h : P' * P = 1) (h' : P * P' = 1) : A ≃ₐ[R] A where
  toFun x := P' * x * P
  invFun x := P * x * P'
  left_inv x := by simp only [← mul_assoc, h', one_mul]; rw [mul_assoc, h', mul_one]
  right_inv x := by simp only [← mul_assoc, h, one_mul]; rw [mul_assoc, h, mul_one]
  map_mul' x y := by simp only [← mul_assoc]; rw [mul_assoc (P' * x) P P', h', mul_one]
  map_add' x y := by simp only [mul_add, add_mul]
  commutes' c := by rw [← Algebra.commutes, mul_assoc, h, mul_one]

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem intMat_mul (R : Type) [Ring R] (A B : Matrix ι ι ℤ) : intMat R (A * B) = intMat R A * intMat R B :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem intMat_inv (R : Type) [Ring R] {A B : Matrix ι ι ℤ} (h : A * B = 1) : intMat R A * intMat R B = 1 := by
  rw [← intMat_mul, h]
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

variable {ℓ : ℕ} [Fact ℓ.Prime]

omit [DecidableEq ι] in
theorem toQ_conj (A B : Matrix ι ι ℤ) (x : Matrix ι ι ℤ_[ℓ]) :
    toQ (intMat _ A * x * intMat _ B) = intMat _ A * toQ x * intMat _ B := by
  have h1 (y z : Matrix ι ι ℤ_[ℓ]) : toQ (y * z) = toQ y * toQ z := Matrix.map_mul (f := PadicInt.Coe.ringHom)
  have h2 (C : Matrix ι ι ℤ) : toQ (intMat ℤ_[ℓ] C) = intMat _ C := by
    ext i j
    exact PadicInt.coe_intCast _
  rw [h1, h1, h2, h2]

theorem three {T T' : Matrix ι ι ℤ} (h : T' * T = 1) (h' : T * T' = 1) {D D₁ : Set (Matrix ι ι ℤ)}
    (hD : ∀ f ∈ D₁, T * f * T' ∈ D) {Γ : Type} (r : Γ → Matrix ι ι ℤ_[ℓ]) (b : ℕ)
    (H : Three (Set.range fun σ => intMat _ T' * r σ * intMat _ T) D₁ b) : Three (Set.range r) D b := by
  let e := conj ℤ_[ℓ] (intMat_inv ℤ_[ℓ] h) (intMat_inv ℤ_[ℓ] h')
  let q := conj ℚ_[ℓ] (intMat_inv ℚ_[ℓ] h) (intMat_inv ℚ_[ℓ] h')
  have H' : Three (Set.range fun σ => e (r σ)) D₁ b := H
  have hq (x) : toQ (e x) = q (toQ x) := toQ_conj T' T x
  have hs (f) : q.symm (intMat _ f) = intMat _ (T * f * T') := by
    rw [intMat_mul, intMat_mul]
    rfl
  have ht (x) : (q x).trace = x.trace := by
    change (intMat _ T' * x * intMat _ T).trace = _
    rw [trace_mul_comm, ← Matrix.mul_assoc, intMat_inv _ h', Matrix.one_mul]
  clear_value e q
  have hm (p : Matrix ι ι ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] Matrix ι ι ℚ_[ℓ]) {S S' : Set (Matrix ι ι ℚ_[ℓ])} (hS : ∀ x ∈ S, p x ∈ S') {x}
      (hx : x ∈ Submodule.span ℚ_[ℓ] S) : p x ∈ Submodule.span ℚ_[ℓ] S' :=
    (Submodule.span_le (p := (Submodule.span ℚ_[ℓ] S').comap p.toLinearMap)).2
      (fun y hy => Submodule.subset_span (hS y hy)) hx
  refine ⟨fun j u hu => ?_, fun v hv => ?_, fun x hx hy => ?_⟩
  · obtain ⟨w, hw⟩ := H'.near j (e u) (by
      rintro _ ⟨σ, rfl⟩
      obtain ⟨w, hw⟩ := hu _ ⟨σ, rfl⟩
      exact ⟨e w, by rw [← map_mul, ← map_mul, ← map_sub, hw, map_nsmul]⟩)
    refine ⟨e.symm w, ?_⟩
    rintro _ ⟨σ, rfl⟩
    have := (hw _ ⟨σ, rfl⟩).map e.symm
    rwa [map_add, map_nsmul, map_nsmul, e.symm_apply_apply, e.symm_apply_apply] at this
  · have h1 := H'.tate (q v) (by
      rintro _ ⟨σ, rfl⟩
      rw [hq]
      exact (hv _ ⟨σ, rfl⟩).map q)
    rw [← q.symm_apply_apply v]
    refine hm q.symm ?_ h1
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨_, hD f hf, (hs f).symm⟩
  · refine q.injective ((H'.nondeg (q x) (hm q ?_ hx) fun y hy' => ?_).trans (map_zero q).symm)
    · rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
      exact ⟨_, ⟨σ, rfl⟩, hq _⟩
    · rw [← q.apply_symm_apply y, ← map_mul, ht]
      refine hy _ (hm q.symm ?_ hy')
      rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
      exact ⟨_, ⟨σ, rfl⟩, by rw [hq, q.symm_apply_apply]⟩

end

variable {g : ℕ} {Ω Ω₁ : Period g} {T T' : Mx g ℤ}

theorem exists_period (Ω : Period g) (h : T' * T = 1) (h' : T * T' = 1) : ∃ Ω₁ : Period g, ∀ a, Ω₁ a = chg Ω T a :=
  ⟨(Matrix.toLin'OfInv (intMat_inv ℝ h) (intMat_inv ℝ h')).trans Ω, fun _ => rfl⟩

theorem symm (H : ∀ a, Ω₁ a = chg Ω T a) (h' : T * T' = 1) (a) : Ω a = chg Ω₁ T' a := by
  rw [chg, H, chg, mulVec_mulVec, intMat_inv ℝ h', one_mulVec]

theorem lat_eq (H : ∀ a, Ω₁ a = chg Ω T a) (a) : lat Ω₁ a = lat Ω (T *ᵥ a) := by
  rw [lat, lat, H, chg]
  congr 1
  ext i
  simp [mulVec, dotProduct]

theorem rat_eq (H : ∀ a, Ω₁ a = chg Ω T a) (a) : rat Ω₁ a = rat Ω (intMat ℚ T *ᵥ a) := by
  rw [rat, rat, H, chg]
  congr 1
  ext i
  simp [mulVec, dotProduct]

theorem fr_eq (H : ∀ a, Ω₁ a = chg Ω T a) (N a) : fr Ω₁ N a = fr Ω N (T *ᵥ a) := by
  rw [fr, fr, H, chg]
  congr 1
  ext i
  simp only [mulVec, dotProduct, map_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div, mul_div_assoc]

theorem theta (H : ∀ a, Ω₁ a = chg Ω T a) {S χ φ} (hφ : Theta Ω S χ φ) : Theta Ω₁ S (fun a => χ (T *ᵥ a)) φ :=
  ⟨hφ.diff, fun a v => by rw [lat_eq H, hφ.shift]⟩

theorem principal (H : ∀ a, Ω₁ a = chg Ω T a) (h : T' * T = 1) (hΩ : Principal Ω) : Principal Ω₁ := by
  obtain ⟨ψ, hd, hψ⟩ := hΩ
  refine ⟨Tᵀ * ψ * T, ?_, fun a b => ?_⟩
  · rw [det_mul, det_mul, det_transpose, hd, mul_one]
    exact Int.isUnit_mul_self (isUnit_det_of_left_inverse h)
  · have e1 : intMat ℝ (Tᵀ * ψ * T) = (intMat ℝ T)ᵀ * intMat ℝ ψ * intMat ℝ T := by
      rw [intMat_mul, intMat_mul]
      rfl
    rw [H, H, chg, chg, hψ, e1, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]

theorem isHom (H : ∀ a, Ω₁ a = chg Ω T a) (h' : T * T' = 1) {f L} (hf : IsHom Ω Ω f L) : IsHom Ω₁ Ω₁ (T' * f * T) L := fun a => by
  rw [H, chg, hf, symm H h', chg, intMat_mul, intMat_mul, ← mulVec_mulVec, ← mulVec_mulVec]

theorem th (H : ∀ a, Ω₁ a = chg Ω T a) {b} (hb : CanonicalThetaHeightLE Ω b) : CanonicalThetaHeightLE Ω₁ b := by
  obtain ⟨χ, φ, ⟨r, hr, hχ⟩, h0, hφ, hh⟩ := hb
  refine ⟨_, φ, ⟨r, hr, fun a => hχ (T *ᵥ a)⟩, h0, theta H hφ, fun m i a => ?_⟩
  have := hh m i fun j => intMat ℚ T *ᵥ a j
  simpa only [val, rat_eq H] using this

def frame {n d : ℕ} (F : Frame g n d) (H : ∀ a, Ω₁ a = chg F.Ω T a) (h : T' * T = 1) : Frame g n d where
  Ω := Ω₁
  χ a := F.χ (T *ᵥ a)
  θ := F.θ
  principal := principal H h F.principal
  norm _ := F.norm _
  theta i := theta H (F.theta i)
  ne := F.ne
  indep := F.indep
  inj a b hab i := by
    rw [H, H] at hab
    choose k hk using F.inj _ _ hab
    have h1 : intMat ℝ T *ᵥ (a - b) = fun i => (k i : ℝ) := by
      rw [mulVec_sub]
      exact funext hk
    have h2 : a - b = intMat ℝ T' *ᵥ fun i => (k i : ℝ) := by
      rw [← h1, mulVec_mulVec, intMat_inv ℝ h, one_mulVec]
    refine ⟨(T' *ᵥ k) i, (congrFun h2 i).trans ?_⟩
    simp [mulVec, dotProduct]
  projectiveImmersion₂ := F.projectiveImmersion₂

end Move

open Move in
theorem move : LatticeBasisChange := by
  intro g n d k F hF T T' h
  have h' : T * T' = 1 := mul_eq_one_comm.1 h
  obtain ⟨Ω₁, H⟩ := exists_period F.Ω h h'
  have H' := Move.symm H h'
  refine ⟨frame F H h, ⟨hF.two, hF.card, hF.hilb, hF.ex, hF.add, fun hσ hf => ?_⟩, H, fun b => th H, fun ℓ _ =>
    ⟨fun σ ρ hρ m u hu => ?_, fun Γ r b => three h h' ?_ r b⟩⟩
  · obtain ⟨f', L', h1, h2⟩ := hF.nor hσ (isHom H' h hf)
    exact ⟨_, L', isHom H h' h1, h2⟩
  · obtain ⟨w, hw⟩ := hρ m (T * u * T') fun a => by
      rw [fr_eq H' _ a, ← mulVec_mulVec, ← mulVec_mulVec, ← fr_eq H _ (u *ᵥ _)]
      exact hu _
    refine ⟨intMat _ T' * w * intMat _ T, ?_⟩
    rw [hw, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← intMat_mul, ← intMat_mul]
    simp only [← mul_assoc, h, one_mul]
    rw [mul_assoc u, h, mul_one]
  · rintro f ⟨L, hL⟩
    exact ⟨L, isHom H' h hL⟩

end AbelianMotives.ClassicalResults₂.PeriodTheorem
