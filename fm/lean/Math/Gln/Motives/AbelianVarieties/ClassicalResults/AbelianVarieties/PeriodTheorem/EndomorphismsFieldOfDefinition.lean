import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.TorusStatements
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.ThetaGroup

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.PeriodTheorem
open ShtukaTheory.Abelian Matrix
open AppellHumbert₂ (E Period lat Theta Principal)
open SiegelFamily (Frame)
open CanonicalThetaHeight (shift val rat)
open CanonicalThetaHeight.LatticeAveraging
open scoped Real

namespace CommAux
variable {g : ℕ}

def ros {R : Type} [CommRing R] (f h : Mx g R) : R := -(J (Fin g) R * fᵀ * J (Fin g) R * h).trace

section
variable {R S : Type} [CommRing R] [CommRing S]

theorem rosati_symm (f h : Mx g R) : ros f h = ros h f := by
  rw [ros, ros, ← trace_transpose]
  simp only [transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem map_J (φ : R →+* S) : (J (Fin g) R).map φ = J (Fin g) S := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite φ]

theorem rosati_map₂ (φ : R →+* S) (f h : Mx g R) : ros (f.map φ) (h.map φ) = φ (ros f h) := by
  rw [ros, ros, map_neg, AddMonoidHom.map_trace φ, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, map_J, transpose_map]

theorem sim_transpose {u : Mx g R} {c c' : R} (hc : c * c' = 1) (h : uᵀ * J (Fin g) R * u = c • J (Fin g) R) :
    u * J (Fin g) R * uᵀ = c • J (Fin g) R := by
  have h1 : (-c') • (J (Fin g) R * uᵀ * J (Fin g) R) * u = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_assoc (J _ _), Matrix.mul_assoc (J _ _), h, Matrix.mul_smul, J_squared, smul_smul, neg_mul,
      mul_comm c', hc]
    simp
  have h2 := congrArg (fun m => c • (m * J (Fin g) R)) (mul_eq_one_comm.1 h1)
  simpa only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, J_squared, mul_neg, hc, mul_one, one_mul, neg_smul,
    smul_neg, neg_neg, one_smul, neg_mul] using h2

theorem rosati_mul_right {u : Mx g R} {c : R} (hu : u * J (Fin g) R * uᵀ = c • J (Fin g) R) (f h : Mx g R) :
    ros (f * u) (h * u) = c * ros f h := by
  rw [ros, ros, ← Matrix.mul_assoc, trace_mul_comm, transpose_mul]
  simp only [← Matrix.mul_assoc]
  rw [hu]
  simp only [Matrix.smul_mul, trace_smul, smul_eq_mul, mul_neg]

theorem rosati_mul_left {u : Mx g R} {c : R} (hu : uᵀ * J (Fin g) R * u = c • J (Fin g) R) (f h : Mx g R) :
    ros (u * f) (u * h) = c * ros f h := by
  have h1 : J (Fin g) R * (u * f)ᵀ * J (Fin g) R * (u * h) = J (Fin g) R * fᵀ * (uᵀ * J (Fin g) R * u) * h := by
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [ros, ros, h1, hu]
  simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, mul_neg]

theorem gram (P : Mx g R) (i j : HomologyBasisIndex g) : (Pᵀ * J (Fin g) R * P) i j = (fun k => P k i) ⬝ᵥ J (Fin g) R *ᵥ fun k => P k j := by
  rw [Matrix.mul_assoc]; rfl

end

def bas : HomologyBasisIndex g → E g := Sum.elim (fun i => Complex.I • EuclideanSpace.single i 1) fun i => EuclideanSpace.single i 1

theorem bas_B (i j : HomologyBasisIndex g) : B (bas i) (bas j) = J (Fin g) ℝ i j := by
  rcases i with i | i <;> rcases j with j | j <;> by_cases h : i = j <;>
    simp [B, bas, J, EuclideanSpace.inner_single_left, one_apply, h, ← Complex.ofReal_pow]

theorem rosati_pos {Ω : Period g} (hΩ : SiegelFamily.Std Ω) {f : Mx g ℤ} (hf : f ∈ ends Ω) (h0 : f ≠ 0) : 0 < ros f f := by
  obtain ⟨L, hL⟩ := hf
  let P : Mx g ℝ := of fun k i => Ω.symm (bas i) k
  have hP : Pᵀ * J (Fin g) ℝ * P = (1 : ℝ) • J (Fin g) ℝ := by
    ext i j
    rw [gram, ← hΩ, one_smul, ← bas_B]
    change B (Ω (Ω.symm _)) (Ω (Ω.symm _)) = _
    rw [Ω.apply_symm_apply, Ω.apply_symm_apply]
  have hc : ∀ i, Ω (fun k => (intMat ℝ f * P) k i) = L (bas i) := fun i => by
    rw [← Ω.apply_symm_apply (bas i), hL]; rfl
  have hM : ∀ i j, ((intMat ℝ f * P)ᵀ * J (Fin g) ℝ * (intMat ℝ f * P)) i j = B (L (bas i)) (L (bas j)) := fun i j => by
    rw [gram, ← hΩ, hc, hc]; rfl
  have hI : ∀ v : E g, B v (Complex.I • v) = ‖v‖ ^ 2 := fun v => by
    have h : (inner ℂ v v : ℂ) = (‖v‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
    rw [B, inner_smul_right, h, ← Complex.ofReal_pow, Complex.I_mul_im, Complex.ofReal_re]
  have h1 : ((ros f f : ℤ) : ℝ) = 2 * ∑ i, ‖L (EuclideanSpace.single i 1)‖ ^ 2 := by
    have h2 := rosati_mul_right (sim_transpose (one_mul 1) hP) (intMat ℝ f) (intMat ℝ f)
    have h3 : ros (intMat ℝ f) (intMat ℝ f) = ((ros f f : ℤ) : ℝ) := rosati_map₂ (Int.castRingHom ℝ) f f
    rw [← h3, ← one_mul (ros _ _), ← h2, ros, Matrix.mul_assoc (J _ _), Matrix.mul_assoc (J _ _)]
    generalize (intMat ℝ f * P)ᵀ * J (Fin g) ℝ * (intMat ℝ f * P) = M at hM
    have h4 : (J (Fin g) ℝ * M).trace = -∑ i, M (.inr i) (.inl i) + ∑ i, M (.inl i) (.inr i) := by
      simp [trace, mul_apply, J, one_apply]
    have h5 : ∀ i, M (.inr i) (.inl i) = ‖L (EuclideanSpace.single i 1)‖ ^ 2 := fun i => by
      rw [hM, ← hI, ← map_smul]; rfl
    have h6 : ∀ i, M (.inl i) (.inr i) = -‖L (EuclideanSpace.single i 1)‖ ^ 2 := fun i => by
      rw [hM, B_swap, ← hM, h5]
    simp only [h4, h5, h6, Finset.sum_neg_distrib]
    ring
  have h7 : 0 < ∑ i, ‖L (EuclideanSpace.single i 1)‖ ^ 2 := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) fun h => h0 ?_
    have h8 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h.symm
    have h9 : (L : E g →ₗ[ℂ] E g) = 0 := (EuclideanSpace.basisFun (Fin g) ℂ).toBasis.ext fun i => by
      simpa using h8 i (Finset.mem_univ i)
    ext i j
    have h10 : Ω (intMat ℝ f *ᵥ Pi.single j 1) = 0 := by
      rw [← hL]; exact LinearMap.congr_fun h9 _
    simpa using congrFun (Ω.map_eq_zero_iff.1 h10) i
  have : (0 : ℝ) < (ros f f : ℤ) := by rw [h1]; positivity
  exact_mod_cast this

theorem ends_comb {Ω : Period g} {f h y : Mx g ℤ} (hf : f ∈ ends Ω) (hh : h ∈ ends Ω) (s t : ℝ)
    (hy : intMat ℝ y = s • intMat ℝ f + t • intMat ℝ h) : y ∈ ends Ω := by
  obtain ⟨L, hL⟩ := hf
  obtain ⟨L', hL'⟩ := hh
  refine ⟨(s : ℂ) • L + (t : ℂ) • L', fun a => ?_⟩
  rw [hy, add_mulVec, smul_mulVec, smul_mulVec, map_add, map_smul, map_smul, ← hL, ← hL', ← Complex.coe_smul, ← Complex.coe_smul]
  rfl

def grp (Ω : Period g) : AddSubgroup (Mx g ℤ) where
  carrier := ends Ω
  add_mem' hf hh := ends_comb hf hh 1 1 (by ext; simp)
  zero_mem' := ⟨0, fun a => by simp⟩
  neg_mem' hf := ends_comb hf hf (-1) 0 (by ext; simp)

def rosatiTraceForm (Ω : Period g) : grp Ω →+ grp Ω →+ ℤ :=
  AddMonoidHom.mk' (fun f => AddMonoidHom.mk' (fun h => ros f.1 h.1) fun h h' => by
    simp only [ros, AddSubgroup.coe_add, Matrix.mul_add, trace_add, neg_add]) fun f f' => by
    ext h
    simp only [ros, AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, AddSubgroup.coe_add, transpose_add, Matrix.mul_add,
      Matrix.add_mul, trace_add, neg_add]

theorem en_mul_eq_zpow (r : ℕ) (x z : ℤ) : en r (x * z) = en r x ^ z := by
  rw [en, en, ee, ee, ← Complex.exp_int_mul]; congr 1; push_cast; ring

theorem dvd_sub_of_en_eq {r : ℕ} (hr : 0 < r) {x y : ℤ} (h : en r x = en r y) : (r : ℤ) ∣ x - y :=
  dvd_of_en_eq_one hr (mul_right_cancel₀ (en_ne_zero r y) (by rw [← intExpChar_add, sub_add_cancel, one_mul, h]))

theorem cyc_aux {r : ℕ} (hr : 0 < r) (σ : Aut) : ∃ c, ∀ z, σ (en r z) = en r (c * z) := by
  obtain ⟨c, hc⟩ := exists_en_of_pow_eq_one hr (ζ := σ (en r 1)) (by rw [← map_pow, en_pow_eq_one hr, map_one])
  exact ⟨c, fun z => by rw [en_mul_eq_zpow, ← hc, ← map_zpow₀, ← en_mul_eq_zpow, one_mul]⟩

theorem cyc {r : ℕ} (hr : 0 < r) (σ : Aut) : ∃ c c' : ℤ, (r : ℤ) ∣ c * c' - 1 ∧ ∀ z, σ (en r z) = en r (c * z) := by
  obtain ⟨c, hc⟩ := cyc_aux hr σ
  obtain ⟨c', hc'⟩ := cyc_aux hr σ.symm
  exact ⟨c, c', dvd_sub_of_en_eq hr (by rw [← hc, ← mul_one c', ← hc', σ.apply_symm_apply]), hc⟩

theorem fr_eq (Ω : Period g) (N : ℕ) (a : HomologyBasisIndex g → ℤ) : fr Ω N a = (N : ℝ)⁻¹ • lat Ω a := by
  rw [fr, lat, ← map_smul]; congr 1; funext i; simp [div_eq_inv_mul]

theorem pair {Ω : Period g} (hΩ : SiegelFamily.Std Ω) (N : ℕ) (a b : HomologyBasisIndex g → ℤ) :
    Complex.exp (π * Complex.I * (inner ℂ (fr Ω N a) (fr Ω N b)).im) = en (N * (2 * N)) (a ⬝ᵥ J (Fin g) ℤ *ᵥ b) := by
  have h : B (lat Ω a) (lat Ω b) = ((a ⬝ᵥ J (Fin g) ℤ *ᵥ b : ℤ) : ℝ) := by
    rw [B, lat, lat, hΩ, ← map_J (Int.castRingHom ℝ)]
    simp only [dotProduct, mulVec, Matrix.map_apply, eq_intCast]
    push_cast
    rfl
  change ee (B _ _) = _
  rw [fr_eq, fr_eq, B_smul, smul_B, h, en]
  congr 1
  push_cast
  ring

end CommAux
open CommAux

theorem comm : F0 → TorsionTateModuleGaloisAction → LValues → EndomorphismsOverFourTorsionField := by
  intro h0 hA hV g n d k F hF χ φ σ hΩ hφ hσ h4
  choose ρ hρ hρ' using (hA g n d k F hF).2.2.2.2.2.2.1 σ hσ
  have key := h0 (grp F.Ω) (rosatiTraceForm F.Ω) (fun f => ⟨ρ f.1 f.2, hρ _ _⟩) (fun f h => rosati_symm f.1 h.1)
    (fun f hf => rosati_pos hΩ f.2 fun h => hf (Subtype.ext h)) (fun f h => ?_) fun f => ?_
  · intro N u hN hu f hf
    have h1 := hρ' f hf N u hN hu
    rwa [show ρ f hf = f from congrArg Subtype.val (key ⟨f, hf⟩)] at h1
  · change ros (ρ f.1 f.2) (ρ h.1 h.2) = ros f.1 h.1
    have h1 : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ ros (ρ f.1 f.2) (ρ h.1 h.2) - ros f.1 h.1 := fun N hN => by
      obtain ⟨u, hu, -, hp⟩ := hV g n d k F hF χ φ σ N hφ.sq hφ.ne hφ.theta hσ hN
      have hr : 0 < N * (2 * N) := by positivity
      obtain ⟨c, c', hc, hc'⟩ := cyc hr σ
      let π' := Int.castRingHom (ZMod N)
      have hz : ∀ x y : ℤ, (N : ℤ) ∣ x - y ↔ π' x = π' y := fun x y => by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]; rfl
      have hd : (N : ℤ) ∣ (N * (2 * N) : ℕ) := Int.natCast_dvd_natCast.2 (dvd_mul_right _ _)
      have h2 : π' c * π' c' = 1 := by rw [← map_mul, (hz _ _).1 (hd.trans hc), map_one]
      have h3 : (u.map π')ᵀ * J (Fin g) (ZMod N) * u.map π' = π' c • J (Fin g) (ZMod N) := by
        ext i j
        have h4 := hp (Pi.single i 1) (Pi.single j 1)
        rw [pair hΩ, pair hΩ, hc'] at h4
        have h5 := (hz _ _).1 (hd.trans (dvd_sub_of_en_eq hr h4))
        rw [← map_J π', ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply, CommAux.gram, Matrix.smul_apply,
          Matrix.map_apply, smul_eq_mul, ← map_mul]
        simp only [mulVec_single_one, single_dotProduct, one_mul] at h5
        exact h5.symm
      have h4 : ∀ f : grp F.Ω, u.map π' * f.1.map π' = (ρ f.1 f.2).map π' * u.map π' := fun f => by
        ext i j
        rw [← Matrix.map_mul, ← Matrix.map_mul]
        exact (hz _ _).1 (hρ' f.1 f.2 N u hN hu i j)
      have h5 := rosati_mul_left h3 (f.1.map π') (h.1.map π')
      rw [h4, h4, rosati_mul_right (sim_transpose h2 h3), rosati_map₂, rosati_map₂] at h5
      rw [hz]
      linear_combination π' c' * h5 - (π' (ros (ρ f.1 f.2) (ρ h.1 h.2)) - π' (ros f.1 h.1)) * h2
    exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (h1 _ (Nat.succ_pos (Int.natAbs (ros (ρ f.1 f.2) (ρ h.1 h.2) - ros f.1 h.1))))
      (by simp))
  · choose y hy using hρ' f.1 f.2 4 1 (by norm_num) h4
    simp only [one_mul, mul_one, Matrix.sub_apply, Nat.cast_ofNat] at hy
    refine ⟨⟨of fun i j => -y i j, ends_comb (hρ f.1 f.2) f.2 (1 / 4) (-1 / 4) ?_⟩, Subtype.ext ?_⟩
    · ext i j
      have h1 : ((f.1 i j : ℤ) : ℝ) - ρ f.1 f.2 i j = 4 * y i j := by exact_mod_cast hy i j
      simp only [Matrix.map_apply, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_neg]
      linarith
    · ext i j
      change ρ f.1 f.2 i j - f.1 i j = 4 • -y i j
      have := hy i j
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      linarith

end AbelianMotives.ClassicalResults₂.PeriodTheorem
