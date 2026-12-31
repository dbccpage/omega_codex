import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.FormsSurjective
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.HolomorphicMapLinear

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.PeriodTheorem
open ShtukaTheory.Abelian Matrix MvPolynomial
open AppellHumbert₂ (E Period lat Theta fac)
open SiegelFamily (Frame)
open SiegelFamily.Lift (same_symm same_trans)
open CanonicalThetaHeight (shift chi)
open scoped Real

namespace ConjAux

variable {g n d e : ℕ} {k : Fld} {F : Frame g n d} {σ : Aut}

theorem same_map (σ : Aut) {P Q : Fin (n + 1) → ℂ} (h : Same P Q) : Same (σ ∘ P) (σ ∘ Q) := by
  obtain ⟨h, c, rfl⟩ := h
  refine ⟨fun z => h (funext fun i => σ.injective ?_), σ c, funext fun i => by simp⟩
  simpa using congrFun z i

theorem exists_conjugate_point₂ (O : Over k F) (h : Fix k σ) (w' : E g) : ∃ w, IsGaloisConjugatePoint F σ w w' := by
  obtain ⟨w, hw⟩ := O.ex (σ := σ.symm) (fun a ha => σ.symm_apply_eq.2 (h a ha).symm) w'
  have h1 := same_map σ hw
  rw [show σ ∘ σ.symm ∘ F.θ w' = F.θ w' from funext fun i => σ.apply_symm_apply _] at h1
  exact ⟨w, same_symm h1⟩

theorem sym_conj (O : Over k F) (h : Fix k σ) (hA : ∀ v w, Same (F.θ v) (F.θ w) ↔ ∃ a, v = w + lat F.Ω a) {y y' : E g}
    (hy : IsGaloisConjugatePoint F σ y y') (s : CanonicalThetaHeight.Sym F y) : CanonicalThetaHeight.Sym F y' := by
  obtain ⟨γ, hγ⟩ := s
  refine ⟨γ.map σ, fun w' => ?_⟩
  obtain ⟨w, hw⟩ := exists_conjugate_point₂ O h w'
  obtain ⟨v', hv⟩ := O.ex h (y - w)
  have h1 := O.add h hv hw
  rw [sub_add_cancel] at h1
  obtain ⟨a, ha⟩ := (hA _ _).1 (same_trans (same_symm h1) hy)
  have h2 : Same (F.θ v') (F.θ (y' - w')) := (hA _ _).2 ⟨a, by rw [sub_add_eq_add_sub, ← ha, add_sub_cancel_right]⟩
  obtain ⟨h0, c, hc⟩ := same_trans (same_symm (same_trans hv h2)) (same_map σ (hγ w))
  obtain ⟨-, c', hc'⟩ := O.add h hy hw
  have h3 : σ ∘ (γ *ᵥ F.θ (y + w)) = γ.map σ *ᵥ (σ ∘ F.θ (y + w)) :=
    funext fun i => RingHom.map_mulVec σ.toRingHom γ _ i
  exact ⟨h0, c * c', by rw [hc, h3, hc', mulVec_smul, mul_smul]⟩

theorem chi_pow (y : E g) (a : HomologyBasisIndex g → ℤ) : chi F y a ^ e =
    (F.χ ^ e) a * Complex.exp (2 * π * Complex.I * (e * d : ℕ) * (inner ℂ (lat F.Ω a) y).im) := by
  rw [chi, mul_pow, ← Complex.exp_nat_mul, Pi.pow_apply]
  congr 2
  push_cast
  ring

theorem theta_iff (hO : SiegelFamily.StOnto) (hS : CanonicalThetaHeight.LShift) (hd : 0 < d) (he : 0 < e) (hH : F.Hilb e) {y : E g}
    (hy : ∀ a, chi F y a ^ e = 1) (f : E g → ℂ) : Theta F.Ω (((e * d : ℕ) : ℂ) • 1) 1 f ↔
      ∃ Q : MvPolynomial (Fin (n + 1)) ℂ, Q.IsHomogeneous e ∧ f = shift (e * d) y fun z => eval (F.θ z) Q := by
  obtain ⟨h1, -, h2, -⟩ := hS g (e * d) F.Ω F.principal
  constructor
  · intro hf
    have h3 := h2 _ _ (-y) hf
    have h4 : (fun a => (1 : (HomologyBasisIndex g → ℤ) → ℂ) a *
        Complex.exp (2 * π * Complex.I * (e * d : ℕ) * (inner ℂ (lat F.Ω a) (-y)).im)) = F.χ ^ e := by
      funext a
      have h5 := hy a
      rw [chi_pow] at h5
      rw [Pi.one_apply, one_mul, inner_neg_right, Complex.neg_im, Complex.ofReal_neg, mul_neg, Complex.exp_neg]
      exact (eq_inv_of_mul_eq_one_left h5).symm
    rw [h4] at h3
    obtain ⟨Q, hQ, hq⟩ := hO g n d e F _ hd he hH h3
    refine ⟨Q, hQ, ?_⟩
    have h6 : (inner ℂ y y).im = 0 := inner_self_im (𝕜 := ℂ) y
    rw [← funext hq, h1, add_neg_cancel, inner_neg_right, Complex.neg_im, h6]
    funext z
    simp [shift, fac]
  · rintro ⟨Q, hQ, rfl⟩
    have h3 := h2 _ _ y (SiegelFamily.FormsOntoTheta.theta_eval F hQ)
    have h4 : (fun a => (F.χ ^ e) a *
        Complex.exp (2 * π * Complex.I * (e * d : ℕ) * (inner ℂ (lat F.Ω a) y).im)) = 1 :=
      funext fun a => (chi_pow y a).symm.trans (hy a)
    rwa [h4] at h3

theorem tors (hL : CanonicalThetaHeight.SymmetricTranslateExistence) (O : Over k F) {y : E g} (s : CanonicalThetaHeight.Sym F y) : CanonicalThetaHeight.Tors (chi F y) := by
  have h := ((hL g n d F (two_pos.trans_le O.two) O.card).2 y s).2 0
  have h0 : CanonicalThetaHeight.rat F.Ω 0 = 0 := by
    rw [CanonicalThetaHeight.rat, ← map_zero F.Ω]
    congr 1
    funext i
    simp
  rwa [h0, add_zero] at h

end ConjAux
open ConjAux

theorem conj : SiegelFamily.StOnto → CanonicalThetaHeight.SymmetricTranslateExistence → CanonicalThetaHeight.LShift → TorsionTateModuleGaloisAction → LConj := by
  intro hO hL hS hA g n d k F O σ h
  have hd : 0 < d := two_pos.trans_le O.two
  obtain ⟨D, hD⟩ := O.hilb
  obtain ⟨y, s⟩ := (hL g n d F hd O.card).1
  choose t ht using O.ex h
  obtain ⟨r, hr, h1⟩ := tors hL O s
  obtain ⟨r', hr', h2⟩ := tors hL O (sym_conj O h (hA g n d k F O).1 (ht y) s)
  refine ⟨r * r' * (D + 1) * d, by positivity, ?_⟩
  rintro _ hm ⟨j, rfl⟩
  rw [mul_right_comm] at hm ⊢
  have he := Nat.pos_of_mul_pos_right hm
  have hH := hD _ ((Nat.le_succ D).trans (Nat.le_of_dvd he ((dvd_mul_left _ _).mul_right j)))
  have k1 := theta_iff hO hS hd he hH (y := y) fun a => by rw [mul_assoc, mul_assoc, pow_mul, h1, one_pow]
  have k2 := theta_iff hO hS hd he hH (y := t y) fun a => by
    rw [mul_comm r, mul_assoc, mul_assoc, pow_mul, h2, one_pow]
  generalize r * r' * (D + 1) * j = e at k1 k2
  choose l hl using fun w => (O.add h (ht w) (ht y)).2
  have hf (v w : E g) : fac (((e * d : ℕ) : ℂ) • 1) v w ≠ 0 := Complex.exp_ne_zero _
  have key (Q : MvPolynomial (Fin (n + 1)) ℂ) (hQ : Q.IsHomogeneous e) (w : E g) :
      σ (shift (e * d) y (fun z => eval (F.θ z) Q) w) =
        σ (fac (((e * d : ℕ) : ℂ) • 1) y w)⁻¹ * l w ^ e * fac (((e * d : ℕ) : ℂ) • 1) (t y) (t w) *
          shift (e * d) (t y) (fun z => eval (F.θ z) (MvPolynomial.map σ.toRingHom Q)) (t w) := by
    have h3 : σ (eval (F.θ (w + y)) Q) = eval (σ ∘ F.θ (w + y)) (MvPolynomial.map σ.toRingHom Q) :=
      map_eval σ.toRingHom _ Q
    rw [shift, shift, map_mul, h3, hl, SiegelFamily.FormsOntoTheta.eval_smul (hQ.map _), mul_assoc, mul_inv_cancel_left₀ (hf _ _), mul_assoc]
  refine ⟨t, fun w => σ (fac (((e * d : ℕ) : ℂ) • 1) y w)⁻¹ * l w ^ e * fac (((e * d : ℕ) : ℂ) • 1) (t y) (t w),
    fun w => ⟨ht w, mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ ?_)) (hf _ _)⟩, fun f H => ?_, fun f' H => ?_⟩
  · exact σ.map_ne_zero_iff.2 (inv_ne_zero (hf _ _))
  · exact left_ne_zero_of_smul (hl w ▸ (O.add h (ht w) (ht y)).1)
  · obtain ⟨Q, hQ, rfl⟩ := (k1 f).1 H
    exact ⟨_, (k2 _).2 ⟨_, hQ.map _, rfl⟩, key Q hQ⟩
  · obtain ⟨Q, hQ, rfl⟩ := (k2 f').1 H
    have h4 := key _ (hQ.map σ.symm.toRingHom)
    rw [MvPolynomial.map_map, RingEquiv.toRingHom_comp_symm_toRingHom, MvPolynomial.map_id] at h4
    exact ⟨_, (k1 _).2 ⟨_, hQ.map _, rfl⟩, h4⟩

end AbelianMotives.ClassicalResults₂.PeriodTheorem
