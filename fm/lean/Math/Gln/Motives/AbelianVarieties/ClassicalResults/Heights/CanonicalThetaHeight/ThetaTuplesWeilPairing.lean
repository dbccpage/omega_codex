import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.HolomorphicMapLinear
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Basic
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.ThetaDimensionBound
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.SymplecticBasis
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.FourierCoefficients

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalThetaHeight.FrameAux
open ShtukaTheory.Abelian Matrix Complex
open AppellHumbert₂ (E Period lat Theta Principal fac)
open AppellHumbert₂.CountAux (fac_eq)
open SiegelFamily (Frame)
open SiegelFamily.Lift (same_symm)
open scoped Real

variable {g n d : ℕ} {Ω : Period g}

theorem lat_add (a b : HomologyBasisIndex g → ℤ) : lat Ω (a + b) = lat Ω a + lat Ω b := by
  rw [lat, lat, lat, ← map_add]; congr 1; funext i; simp

theorem lat_neg (a : HomologyBasisIndex g → ℤ) : lat Ω (-a) = -lat Ω a := by
  rw [lat, lat, ← map_neg]; congr 1; funext i; simp

theorem lat_zero : lat Ω 0 = 0 := by
  rw [lat, ← map_zero Ω]; congr 1; funext i; simp

theorem fac_ne (w z : E g) : fac ((d : ℂ) • 1) w z ≠ 0 := exp_ne_zero _

def ep (x y : E g) : ℂ := exp (2 * π * I * (inner ℂ x y).im)

theorem expRiemannForm_pow (k : ℕ) (x y : E g) : ep x y ^ k = exp (π * k * (inner ℂ x y - inner ℂ y x)) := by
  rw [ep, ← exp_nat_mul, ← inner_conj_symm y x, Complex.sub_conj]
  push_cast
  congr 1
  ring

theorem expRiemannForm_add_right (x y z : E g) : ep x (y + z) = ep x y * ep x z := by
  rw [ep, ep, ep, ← exp_add, inner_add_right, add_im]
  push_cast
  congr 1
  ring

theorem expRiemannForm_add_left (x y z : E g) : ep (x + y) z = ep x z * ep y z := by
  rw [ep, ep, ep, ← exp_add, inner_add_left, add_im]
  push_cast
  congr 1
  ring

theorem expRiemannForm_nsmul_right (k : ℕ) (x y : E g) : ep x (k • y) = ep x y ^ k := by
  induction k with
  | zero => simp [ep]
  | succ k ih => rw [succ_nsmul, expRiemannForm_add_right, ih, pow_succ]

theorem expRiemannForm_nsmul_left (k : ℕ) (x y : E g) : ep (k • x) y = ep x y ^ k := by
  induction k with
  | zero => simp [ep]
  | succ k ih => rw [succ_nsmul, expRiemannForm_add_left, ih, pow_succ]

theorem norm_expRiemannForm (x y : E g) : ‖ep x y‖ = 1 := by
  rw [ep, norm_exp]
  simp

theorem ep_ne_zero (x y : E g) : ep x y ≠ 0 := exp_ne_zero _

theorem expRiemannForm_lattice_eq_one (hΩ : Principal Ω) (a b : HomologyBasisIndex g → ℤ) : ep (lat Ω a) (lat Ω b) = 1 := by
  obtain ⟨ψ, -, hψ⟩ := hΩ
  have h : (inner ℂ (lat Ω a) (lat Ω b)).im = ((a ⬝ᵥ ψ *ᵥ b : ℤ) : ℝ) := by
    rw [lat, lat, hψ]
    simp only [dotProduct, mulVec, Matrix.map_apply]
    push_cast
    rfl
  rw [ep, h, mul_comm, ofReal_intCast]
  exact exp_int_mul_two_pi_mul_I _

theorem exists_dual (hΩ : Principal Ω) : ∃ φ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ, Function.Surjective (intMat ℝ φ).mulVec ∧
    ∀ i t, ep (lat Ω (Pi.single i 1)) (Ω (intMat ℝ φ *ᵥ t)) = exp (2 * π * I * t i) := by
  obtain ⟨ψ, hdet, hψ⟩ := hΩ
  have hm (A B : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ) (h : A * B = 1) : intMat ℝ A * intMat ℝ B = 1 := by
    have := congrArg (Int.castRingHom ℝ).mapMatrix h
    rwa [map_mul, map_one] at this
  refine ⟨ψ.adjugate, fun x => ⟨intMat ℝ ψ *ᵥ x, ?_⟩, fun i t => ?_⟩
  · rw [mulVec_mulVec, hm _ _ (by rw [adjugate_mul, hdet, one_smul]), one_mulVec]
  · have h : (fun j => ((Pi.single i 1 : HomologyBasisIndex g → ℤ) j : ℝ)) = Pi.single i 1 := by
      funext j
      simp [Pi.single_apply]
    rw [ep, lat, hψ, mulVec_mulVec, hm _ _ (by rw [mul_adjugate, hdet, one_smul]), one_mulVec, h, single_dotProduct, one_mul]

theorem mem_lat (hΩ : Principal Ω) {v : E g} (h : ∀ b, ep (lat Ω b) v = 1) : ∃ a, v = lat Ω a := by
  obtain ⟨φ, hs, hφ⟩ := exists_dual hΩ
  obtain ⟨t, ht⟩ := hs (Ω.symm v)
  have hv : v = Ω (intMat ℝ φ *ᵥ t) := by rw [ht, LinearEquiv.apply_symm_apply]
  have hi (i) : ∃ m : ℤ, t i = m := by
    have h1 := h (Pi.single i 1)
    rw [hv, hφ, exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    refine ⟨m, ?_⟩
    rw [mul_comm] at hm
    exact_mod_cast mul_right_cancel₀ two_pi_I_ne_zero hm
  choose m hm using hi
  refine ⟨φ *ᵥ m, ?_⟩
  rw [hv, lat]
  congr 1
  funext i
  simp [mulVec, dotProduct, hm]

theorem exists_point (hΩ : Principal Ω) {η : (HomologyBasisIndex g → ℤ) → ℂ} (hn : ∀ a, ‖η a‖ = 1) (hη : ∀ a b, η (a + b) = η a * η b) :
    ∃ v, ∀ b, ep (lat Ω b) v = η b := by
  obtain ⟨φ, -, hφ⟩ := exists_dual hΩ
  have h0 (a) : η a ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)
  have h1 : η 0 = 1 := mul_left_cancel₀ (h0 0) (by rw [← hη, add_zero, mul_one])
  have hi (i) : ∃ t : ℝ, exp (2 * π * I * t) = η (Pi.single i 1) := by
    obtain ⟨s, hs⟩ := (norm_eq_one_iff _).1 (hn (Pi.single i 1))
    refine ⟨s / (2 * π), ?_⟩
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [← hs]
    congr 1
    push_cast
    field_simp
  choose t ht using hi
  obtain ⟨v, hv⟩ : ∃ v, ∀ i, ep (lat Ω (Pi.single i 1)) v = η (Pi.single i 1) := ⟨_, fun i => (hφ i t).trans (ht i)⟩
  let S : AddSubgroup (HomologyBasisIndex g → ℤ) :=
    { carrier := {b | ep (lat Ω b) v = η b}
      add_mem' := fun {a b} (ha : _ = _) (hb : _ = _) => show _ = _ by rw [lat_add, expRiemannForm_add_left, hη, ha, hb]
      zero_mem' := show _ = _ by rw [lat_zero, h1]; simp [ep]
      neg_mem' := fun {a} (ha : _ = _) => show _ = _ from mul_left_cancel₀ (h0 a) (by
        rw [← hη, add_neg_cancel, h1, ← ha, ← expRiemannForm_add_left, lat_neg, add_neg_cancel]; simp [ep]) }
  refine ⟨v, fun b => ?_⟩
  have hb : b = ∑ i, b i • (Pi.single i 1 : HomologyBasisIndex g → ℤ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have : b ∈ S := by
    rw [hb]
    exact sum_mem fun i _ => zsmul_mem (show Pi.single i 1 ∈ S from hv i) _
  exact this

variable (Ω d) in
structure Auto (χ : (HomologyBasisIndex g → ℤ) → ℂ) (P : E g → Fin (n + 1) → ℂ) : Prop where
  diff (i) : Differentiable ℂ fun z => P z i
  norm (a) : ‖χ a‖ = 1
  shift (a z) : P (z + lat Ω a) = (χ a * fac ((d : ℂ) • 1) (lat Ω a) z) • P z

def Indep (P : E g → Fin (n + 1) → ℂ) : Prop := LinearIndependent ℂ fun i z => P z i

variable (d) in
def translate (y : E g) (P : E g → Fin (n + 1) → ℂ) (z : E g) : Fin (n + 1) → ℂ := (fac ((d : ℂ) • 1) y z)⁻¹ • P (z + y)

variable {χ χ' : (HomologyBasisIndex g → ℤ) → ℂ} {P Q : E g → Fin (n + 1) → ℂ}

theorem auto (F : Frame g n d) : Auto d F.Ω F.χ F.θ :=
  ⟨fun i => (F.theta i).diff, F.norm, fun a z => funext fun i => (F.theta i).shift a z⟩

theorem same_translate (F : Frame g n d) (y z : E g) : Same (translate d y F.θ z) (F.θ (z + y)) :=
  ⟨smul_ne_zero (inv_ne_zero (fac_ne _ _)) (F.ne _), _, rfl⟩

theorem same_lat (F : Frame g n d) (a : HomologyBasisIndex g → ℤ) (z : E g) : Same (F.θ (z + lat F.Ω a)) (F.θ z) :=
  ⟨F.ne _, _, (auto F).shift a z⟩

theorem same_mulVec {γ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {p q r : Fin (n + 1) → ℂ} (h : Same p (γ *ᵥ q)) (h' : Same q r) :
    Same p (γ *ᵥ r) := by
  obtain ⟨hp, c, hc⟩ := h
  obtain ⟨-, e, he⟩ := h'
  exact ⟨hp, c * e, by rw [hc, he, mulVec_smul, smul_smul]⟩

theorem indep_iff : Indep P ↔ ∀ c : Fin (n + 1) → ℂ, (∀ z, c ⬝ᵥ P z = 0) → c = 0 := by
  rw [Indep, Fintype.linearIndependent_iff]
  simp only [funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, dotProduct]

theorem Indep.translate (h : Indep P) (y : E g) : Indep (translate d y P) := by
  rw [indep_iff] at h ⊢
  refine fun c hc => h c fun z => ?_
  have := hc (z - y)
  rw [FrameAux.translate, dotProduct_smul, sub_add_cancel] at this
  exact (smul_eq_zero.1 this).resolve_left (inv_ne_zero (fac_ne _ _))

theorem Indep.ext (h : Indep P) {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hA : ∀ z, A *ᵥ P z = B *ᵥ P z) : A = B := by
  ext i j
  have := indep_iff.1 h (A i - B i) fun z => by
    rw [sub_dotProduct, sub_eq_zero]
    exact congrFun (hA z) i
  exact sub_eq_zero.1 (congrFun this j)

namespace Auto

theorem ne (h : Auto d Ω χ P) (a) : χ a ≠ 0 := norm_ne_zero_iff.1 (by rw [h.norm]; exact one_ne_zero)

theorem theta (h : Auto d Ω χ P) (i) : Theta Ω ((d : ℂ) • 1) χ fun z => P z i :=
  ⟨h.diff i, fun a z => congrFun (h.shift a z) i⟩

theorem mulVec (h : Auto d Ω χ P) (γ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Auto d Ω χ fun z => γ *ᵥ P z :=
  ⟨fun i => show Differentiable ℂ fun z => ∑ j, γ i j * P z j from Differentiable.fun_sum fun j _ => (h.diff j).const_mul _,
    h.norm, fun a z => by rw [h.shift, mulVec_smul]⟩

theorem neg (h : Auto d Ω χ P) : Auto d Ω (fun a => χ (-a)) fun z => P (-z) :=
  ⟨fun i => (h.diff i).comp differentiable_id.neg, fun _ => h.norm _, fun a z => by
    rw [neg_add, ← lat_neg, h.shift, lat_neg, fac_eq, fac_eq, inner_neg_neg, inner_neg_neg]⟩

theorem translate (h : Auto d Ω χ P) (y : E g) : Auto d Ω (fun a => χ a * ep (lat Ω a) y ^ d) (translate d y P) where
  diff i := by
    have h1 : Differentiable ℂ fun z => fac ((d : ℂ) • 1) y z := by
      simp only [fac_eq]
      exact (((innerSL ℂ y).differentiable.const_mul _).add_const _).cexp
    exact (h1.inv (fac_ne y)).mul ((h.diff i).comp (differentiable_id.add_const y))
  norm a := by rw [norm_mul, norm_pow, norm_expRiemannForm, h.norm, one_pow, one_mul]
  shift a z := by
    rw [FrameAux.translate, FrameAux.translate, add_right_comm, h.shift, smul_smul, smul_smul, mul_left_comm, mul_assoc, mul_assoc]
    congr 2
    simp only [fac_eq, expRiemannForm_pow, ← exp_neg, ← exp_add, inner_add_right]
    congr 1
    ring

theorem semi (h : Auto d Ω χ P) (h0 : P 0 ≠ 0) (a b) : χ (a + b) =
    χ a * χ b * exp (π * d / 2 * (inner ℂ (lat Ω a) (lat Ω b) - inner ℂ (lat Ω b) (lat Ω a))) := by
  have h1 := h.shift (a + b) 0
  rw [lat_add, add_comm (lat Ω a), ← add_assoc, h.shift, h.shift, smul_smul] at h1
  refine mul_right_cancel₀ (fac_ne (d := d) (lat Ω b + lat Ω a) 0) ((smul_left_injective ℂ h0 h1).symm.trans ?_)
  rw [mul_mul_mul_comm, mul_assoc (χ a * χ b)]
  congr 1
  simp only [fac_eq, ← exp_add, inner_add_right, inner_add_left, inner_zero_right]
  congr 1
  ring

theorem mul_neg (h : Auto d Ω χ P) (h0 : P 0 ≠ 0) (a) : χ a * χ (-a) = 1 := by
  have h1 := h.semi h0 0 0
  have h2 := h.semi h0 a (-a)
  rw [add_zero, sub_self, mul_zero, exp_zero, mul_one] at h1
  rw [add_neg_cancel, lat_neg, inner_neg_left, inner_neg_right, sub_self, mul_zero, exp_zero, mul_one] at h2
  rw [← h2]
  exact mul_left_cancel₀ (h.ne 0) (by rw [← h1, mul_one])

theorem sq_add (h : Auto d Ω χ P) (hΩ : Principal Ω) (h0 : P 0 ≠ 0) (a b) : χ (a + b) ^ 2 = χ a ^ 2 * χ b ^ 2 := by
  have h1 := expRiemannForm_pow d (lat Ω a) (lat Ω b)
  rw [expRiemannForm_lattice_eq_one hΩ, one_pow] at h1
  rw [h.semi h0, mul_pow, mul_pow, ← mul_one (χ a ^ 2 * χ b ^ 2), h1, mul_assoc (χ a ^ 2 * χ b ^ 2), ← h1, one_mul, h1,
    ← exp_nat_mul]
  congr 2
  push_cast
  ring

theorem exists_matrix (hP : Auto d Ω χ P) (hQ : Auto d Ω χ Q) (hΩ : Principal Ω) (hd : 0 < d) (hn : n + 1 = d ^ g)
    (hi : Indep P) : ∃ γ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, ∀ z, Q z = γ *ᵥ P z := by
  have key (k) : ∃ c : Fin (n + 1) → ℂ, ∑ i, c i • (fun z => P z i) = fun z => Q z k := by
    rw [← Submodule.mem_span_range_iff_exists_fun]
    by_contra hne
    have hli : LinearIndependent ℂ (Fin.cons (fun z => Q z k) (fun i z => P z i) : Fin (n + 1 + 1) → E g → ℂ) :=
      LinearIndependent.finCons hi hne
    refine absurd (AppellHumbert₂.count AppellHumbert₂.symplectic AppellHumbert₂.fourier g Ω d _ χ _ hΩ hd hP.ne (fun i => ?_) hli) (by omega)
    exact Fin.cases (hQ.theta k) (fun i => hP.theta i) i
  choose c hc using key
  refine ⟨Matrix.of c, fun z => funext fun k => ?_⟩
  have := congrFun (hc k) z
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  exact this.symm

end Auto

theorem exists_ratio (hP : ∀ i, Differentiable ℂ fun z => P z i) (hQ : ∀ i, Differentiable ℂ fun z => Q z i)
    (h : ∀ z, Same (P z) (Q z)) : ∃ r : E g → ℂ, Differentiable ℂ r ∧ (∀ z, r z ≠ 0) ∧ ∀ z, P z = r z • Q z := by
  choose r hr using fun z => (h z).2
  refine ⟨r, fun z => ?_, fun z h0 => (h z).1 (by rw [hr, h0, zero_smul]), hr⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (same_symm (h z)).1
  refine (((hP i) z).mul (((hQ i) z).inv hi)).congr_of_eventuallyEq ?_
  filter_upwards [(hQ i).continuous.continuousAt.eventually_ne hi] with w hw
  simp only [Pi.mul_apply, Pi.inv_apply, hr w, Pi.smul_apply, smul_eq_mul]
  rw [mul_inv_cancel_right₀ hw]

theorem Auto.proportional (hP : Auto d Ω χ P) (hQ : Auto d Ω χ' Q) (h : ∀ z, Same (P z) (Q z)) :
    (∃ c : ℂ, c ≠ 0 ∧ ∀ z, P z = c • Q z) ∧ χ = χ' := by
  obtain ⟨r, hr, h0, hz⟩ := exists_ratio hP.diff hQ.diff h
  have key (a z) : r (z + lat Ω a) * χ' a = χ a * r z := by
    have h1 := hP.shift a z
    rw [hz, hz z, hQ.shift, smul_smul, smul_smul] at h1
    have h2 := smul_left_injective ℂ (same_symm (h z)).1 h1
    refine mul_right_cancel₀ (fac_ne (d := d) (lat Ω a) z) ?_
    linear_combination h2
  have hc := AppellHumbert₂.liouville g Ω r hr fun a z => by
    have := congrArg (‖·‖) (key a z)
    simpa only [norm_mul, hP.norm, hQ.norm, mul_one, one_mul] using this
  refine ⟨⟨r 0, h0 0, fun z => by rw [hz, hc z 0]⟩, funext fun a => mul_right_cancel₀ (h0 0) ?_⟩
  rw [← key, hc _ 0, mul_comm]

end AbelianMotives.ClassicalResults₂.CanonicalThetaHeight.FrameAux
