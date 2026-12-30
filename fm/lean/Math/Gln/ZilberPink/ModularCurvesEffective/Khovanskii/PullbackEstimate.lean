import Mathlib
import Gln.ZilberPink.ModularCurvesEffective.Khovanskii.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K

open Set ContinuousLinearMap

namespace J1

section
variable {X Y : Type} {C : KhovanskiiChain X} {D : KhovanskiiChain Y} {d e : ℕ} {f g : X → ℂ}

theorem pull (φ : Y → X) (h1 : MapsTo φ D.U C.U) (h2 : ∀ g ∈ C.G, (fun y => g (φ y)) ∈ D.G) {f : X → ℝ}
    (h : Pol C d f) : Pol D d fun y => f (φ y) := by
  induction h with
  | const c => exact .const c
  | gen h => exact .gen (h2 _ h)
  | add _ _ h h' => exact h.add h'
  | mul _ _ h h' => exact h.mul h'
  | mono h _ h' => exact h'.mono h
  | congr h _ h' => exact h'.congr fun y hy => h _ (h1 hy)

theorem adj (r : X → ℂ) {f : X → ℝ} (h : Pol C d f) : Pol (C.adj r) d f :=
  pull (C := C) (D := C.adj r) id (fun _ h => h) (fun _ h => .inr (.inr h)) h

theorem ext {f : X → ℝ} (h : Pol C d f) : Pol (C.ext ℂ) d fun p => f p.1 :=
  pull (C := C) (D := C.ext ℂ) Prod.fst (fun _ h => h.1) (fun g h => .inl ⟨g, h, rfl⟩) h

theorem polV_adj (r : X → ℂ) (h : IsChainPolynomialMap C d f) : IsChainPolynomialMap (C.adj r) d f := fun l => adj r (h l)
theorem isChainPolynomialMap_ext_comp_fst (h : IsChainPolynomialMap C d f) : IsChainPolynomialMap (C.ext ℂ) d fun p => f p.1 := fun l => ext (h l)
theorem polV_snd : IsChainPolynomialMap (C.ext ℂ) 1 fun p => p.2 := fun l => .gen (.inr ⟨l, rfl⟩)
theorem mono (h : IsChainPolynomialMap C d f) (h' : d ≤ e := by norm_num) : IsChainPolynomialMap C e f := fun l => (h l).mono h'
theorem cst (c : ℂ) : IsChainPolynomialMap C d fun _ => c := fun _ => (Pol.const _).mono d.zero_le
theorem cng (h : IsChainPolynomialMap C d f) (h' : ∀ x ∈ C.U, g x = f x) : IsChainPolynomialMap C d g :=
  fun l => (h l).congr fun x hx => congrArg l (h' x hx)
theorem add (h : IsChainPolynomialMap C d f) (h' : IsChainPolynomialMap C d g) : IsChainPolynomialMap C d fun x => f x + g x :=
  fun l => ((h l).add (h' l)).congr fun _ _ => map_add l _ _
theorem isChainPolynomialMap_const_mul (h : IsChainPolynomialMap C d f) (c : ℂ) : IsChainPolynomialMap C d fun x => c * f x := fun l => h (l.comp (mul ℝ ℂ c))

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem polV_mul (k1 : K1) (h : IsChainPolynomialMap C d f) (h' : IsChainPolynomialMap C e g) : IsChainPolynomialMap C (d + e) fun x => f x * g x :=
  (k1 X C).2.2.2.2.2.2 d e f g h h'
theorem self (k1 : K1) (r : X → ℂ) : IsChainPolynomialMap (C.adj r) 1 r :=
  ((k1 X _).2.2.2.1 1 r).2 ⟨.gen (.inl rfl), .gen (.inr (.inl rfl))⟩

end

variable {D : KhovanskiiChain ℂ} {r r' : ℂ → ℂ}

theorem bij {L : ℂ →L[ℝ] ℂ} {w : ℂ} (hw : w ≠ 0) (h : ∀ e, L e = w * e) : Function.Bijective L :=
  (funext h : ⇑L = _) ▸ mulLeft_bijective₀ w hw

theorem cd {U : Set ℂ} (hU : IsOpen U) (h : ∀ z ∈ U, HasDerivAt r (r' z) z) : ContDiffOn ℝ 1 r U :=
  (DifferentiableOn.contDiffOn (fun z hz => (h z hz).differentiableAt.differentiableWithinAt)
    hU).restrict_scalars ℝ

theorem der (k1 : K1) (hs : ∀ z ∈ D.U, twoPiI₂ * sS z ≠ 0) (hN : Nice D 10 xi0) (h : IsChainPolynomialMap D 2 r)
    (h' : DifferentiableOn ℂ r D.U) : ∃ r', IsChainPolynomialMap D 12 r' ∧ ∀ z ∈ D.U, HasDerivAt r (twoPiI₂ * sS z * r' z) z :=
  have h1 := fun z hz => h'.hasDerivAt (hN.smooth.1.mem_nhds (x := z) hz)
  ⟨fun z => (twoPiI₂ * sS z)⁻¹ * deriv r z, fun l => ((k1 ℂ D).2.1 10 xi0 2 _ hN (h l) 1).congr fun z hz => by
    rw [show fderiv ℝ (fun x => l (r x)) z = _ from (l.hasFDerivAt.comp z (h1 z hz).complexToReal_fderiv).fderiv]
    simp [xi0, mul_comm], fun z hz => (h1 z hz).congr_deriv (mul_inv_cancel_left₀ (hs z hz) _).symm⟩

theorem nice (k2 : K2d) (hs : ∀ z ∈ D.U, twoPiI₂ * sS z ≠ 0) (hN : Nice D 20 xi0)
    (h : ∀ z ∈ D.U, HasDerivAt r (twoPiI₂ * sS z * r' z) z) (h' : IsChainPolynomialMap (D.adj r) 20 r') : Nice (D.adj r) 20 xi0 :=
  (k2.1 ℂ D 20 xi0).2.1 r hN (cd hN.smooth.1 h) fun e => cng (isChainPolynomialMap_const_mul h' e) fun z hz => by
    have := hs z hz
    rw [(h z hz).complexToReal_fderiv.fderiv]
    change _ * (_ * e) = _
    generalize twoPiI₂ * sS z = w at *
    field_simp

theorem step (kc : K2c) (kd : K2d) (k8 : K8) (hs : ∀ z ∈ D.U, twoPiI₂ * sS z ≠ 0) (hN : Nice D 20 xi0)
    (hr : ContDiffOn ℝ 1 r D.U) {g : ℂ × ℂ → ℝ} (hg : Pol (D.ext ℂ) 2 g) {c μ A B : ℂ × ℂ → ℂ}
    (hc : ContDiffOn ℝ 1 c {p | p.1 ∈ D.U ∧ 0 < g p}) (hA : IsChainPolynomialMap (D.ext ℂ) 30 A) (hB : IsChainPolynomialMap (D.ext ℂ) 30 B)
    {k : ℕ} (hk : k ≤ 30) {G : Fin k → ℂ × ℂ → ℝ} (hG : ∀ i, Pol (D.ext ℂ) 2 (G i))
    (H : ∀ p : ℂ × ℂ, p.1 ∈ D.U → 0 < g p → μ p ≠ 0 ∧ B p ≠ 0 ∧ (∀ i, |G i p| ≤ 1) ∧ ∃ c' μ' : ℂ × ℂ →L[ℝ] ℂ,
      HasFDerivAt c c' p ∧ HasFDerivAt μ μ' p ∧ ∀ ζ, c' ζ = μ p * (A p * (twoPiI₂ * sS p.1) * ζ.1 + B p * ζ.2) ∧
        |(μ' ζ / μ p).im| ≤ ∑ i, |fderiv ℝ (G i) p ζ|) (h0 : ∀ z ∈ D.U, 0 < g (z, r z) ∧ c (z, r z) = 0)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {C : KhovanskiiChain X}
    {ξ : X → X →L[ℝ] X} {b : ℕ → ℕ} (hC : Nice C 30 ξ) (h : Monotone b ∧ HasKhovanskiiBound (C.prod D) b) :
    (Monotone fun M => 1 * (M + 30) ^ 4 * b ((M + 30) ^ 11)) ∧
      HasKhovanskiiBound (C.prod (D.adj r)) fun M => 1 * (M + 30) ^ 4 * b ((M + 30) ^ 11) := by
  have h1 := (kc ℂ ℂ D 20 xi0 (by norm_num) hN).2.1
  have h2 := (kd.1 _ _ _ _).2.2 2 g h1.smooth hg ((kd.1 _ _ _ _).1 30 (by norm_num)
    ((kc _ ℂ _ 20 _ (by norm_num) h1).1 2 g hg).1)
  rw [show {x | x ∈ (D.ext ℂ).U ∧ 0 < g x} = {p | p.1 ∈ D.U ∧ 0 < g p} by simp [KhovanskiiChain.ext]] at h2
  have h3 : ∀ {d f}, Pol (D.ext ℂ) d f → Pol ⟨{p | p.1 ∈ D.U ∧ 0 < g p}, ((D.ext ℂ).loc g).G⟩ d f :=
    pull (C := D.ext ℂ) (D := ⟨_, ((D.ext ℂ).loc g).G⟩) id (fun _ h => ⟨And.left h, trivial⟩) fun _ h => .inr h
  choose h4 h5 h6 c' μ' h7 h8 h9 using H
  refine ⟨fun M N e => Nat.mul_le_mul (by gcongr) (h.1 (by gcongr)), k8 X C D 1 b ξ _ r g c le_rfl h.1 hC
    hN.smooth hr hg h2 ⟨hc, μ, fun p => (A p * (twoPiI₂ * sS p.1)) • fst ℝ ℂ ℂ + B p • snd ℝ ℂ ℂ, k, G, hk,
      fun p hp => (h8 p hp.1 hp.2).differentiableAt.differentiableWithinAt,
      fun p hp => ⟨h4 p hp.1 hp.2, fun ζ => (h7 p hp.1 hp.2).fderiv ▸ (h9 p hp.1 hp.2 ζ).1⟩,
      fun e => cng (fun l => h3 (add (isChainPolynomialMap_const_mul hA e.1) (isChainPolynomialMap_const_mul hB e.2) l)) fun p hp => ?_,
      fun i => ⟨h3 ((hG i).mono (by norm_num)), fun p hp => (h6 p hp.1 hp.2 i).trans_eq Nat.cast_one.symm⟩,
      fun p hp ζ => (h8 p hp.1 hp.2).fderiv ▸ (h9 p hp.1 hp.2 ζ).2⟩ (fun z hz => ⟨(h0 z hz).1, (h0 z hz).2,
      bij (mul_ne_zero (h4 (z, _) hz (h0 z hz).1) (h5 (z, _) hz (h0 z hz).1)) fun e => ?_⟩) h.2⟩
  · change _ * (_ * e.1) + _ * e.2 = _
    rw [mul_assoc, mul_inv_cancel_left₀ (hs _ hp.1), mul_comm, mul_comm (B p)]
  · rw [show fderiv ℝ (fun y => c (z, y)) _ = _ from ((h7 (z, _) hz (h0 z hz).1).comp _
      (hasFDerivAt_prodMk_right z (r z))).fderiv]
    simp [(h9 _ _ _ _).1, mul_assoc]

theorem up {N x k : ℕ} (hN : 100 ≤ N) (h : x ≤ N ^ (k + 1)) : x ^ 11 + 100 ≤ N ^ ((k + 1) * 11 + 1) := by
  have h1 := Nat.pow_le_pow_left h 11
  have h2 := Nat.le_self_pow (n := (k + 1) * 11) (by omega) N
  rw [← pow_mul] at h1
  rw [pow_succ N]
  nlinarith

theorem est {κ s L L' T' y q e e' w : ℂ} (hκ : ‖κ‖ ≤ 1) (h0 : κ * s ≠ 0) (hL : ‖L‖ ≤ 1 / 4) (hy : ‖y‖ ≤ 1)
    (hq : 1 / 2 ≤ ‖q‖) : |((κ * s * (-(2 * q) / (q ^ 2) ^ 2 * -(κ * (L * e' + y * (L' * e) - T' * e))) +
      (q ^ 2)⁻¹ * (κ * (s * w * e))) / (κ * s * (q ^ 2)⁻¹)).im| ≤
      |e'.re| + (|e'.im| + (|(w * e).im| + 4 * (‖L'‖ + ‖T'‖) * ‖e‖)) := by
  have h1 : q ≠ 0 := norm_pos_iff.1 (by linarith)
  have h2 := left_ne_zero_of_mul h0
  have h3 := right_ne_zero_of_mul h0
  have h4 := norm_mul_le_of_le hκ (norm_sub_le_of_le (norm_add_le_of_le (norm_mul_le_of_le hL (le_refl ‖e'‖))
    (norm_mul_le_of_le hy (norm_mul_le L' e))) (norm_mul_le T' e))
  generalize κ * (L * e' + y * (L' * e) - T' * e) = x at h4
  have h5 : ‖2 * x / q‖ ≤ 4 * ‖x‖ := by
    rw [norm_div, norm_mul, div_le_iff₀ (by linarith), Complex.norm_ofNat]
    nlinarith [norm_nonneg x]
  rw [show _ / (κ * s * (q ^ 2)⁻¹) = w * e + 2 * x / q by field_simp; ring, Complex.add_im]
  linarith [abs_add_le (w * e).im (2 * x / q).im, Complex.abs_im_le_norm (2 * x / q),
    Complex.norm_le_abs_re_add_abs_im e']

end J1

open J1

theorem J1_of : J0 → K1 → K2a → K2b → K2c → K2d → K8 → J1 := by
  rintro ⟨j0, -⟩ k1 - kb kc kd k8 D ⟨hU, hB, hN, p2, p3, y0, lam, lam', a, g, q1, q2, q3, d1, d2, hg, H⟩
  replace j0 := fun z hz => j0 z (hU hz)
  have t0 : twoPiI₂ ≠ 0 := Complex.two_pi_I_ne_zero
  have hs := fun z hz => mul_ne_zero t0 (j0 z hz).1
  have hO := hN.smooth.1
  have l0 := fun z hz => left_ne_zero_of_mul_eq_one (H z hz).1
  obtain ⟨Y, Y1, Y2⟩ := der k1 hs hN q1 d1
  obtain ⟨Λ, Λ1, Λ2⟩ := der k1 hs hN q2 d2
  obtain ⟨Λ', Λ3, Λ4⟩ := der k1 hs hN q3 ((d2.inv l0).congr fun z hz => eq_inv_of_mul_eq_one_right (H z hz).1)
  have S2 := fun z hz => (j0 z hz).2.2.2.2.1
  have R2 := fun z hz => (j0 z hz).2.2.2.2.2.2.2.1
  obtain ⟨r, hr⟩ : ∃ r, r = fun z => (rr z - y0 z) * lam' z := ⟨_, rfl⟩
  have r0 : ∀ z ∈ D.U, rr z = y0 z + lam z * r z := fun z hz => by
    rw [hr, mul_left_comm, (H z hz).1]; ring
  have r1 := polV_mul k1 (polV_adj r q2) (self k1 r)
  have r2 : IsChainPolynomialMap (D.adj r) 3 rr := cng (add (mono (polV_adj r q1)) r1) r0
  have r3 : ∀ z ∈ D.U, HasDerivAt r (twoPiI₂ * sS z * ((-1 / 12 * (rr z * rr z + g2 z) + -1 * Y z) * lam' z +
      lam z * r z * Λ' z)) z := fun z hz => (hr ▸ ((R2 z hz).fun_sub (Y2 z hz)).fun_mul (Λ4 z hz) :
    HasDerivAt r _ z).congr_deriv (by rw [sub_eq_of_eq_add' (r0 z hz)]; ring)
  have s3 : ∀ z ∈ D.U, HasDerivAt (fun z => (sS z)⁻¹) (twoPiI₂ * sS z * (-1 / 6 * ((sS z)⁻¹ * rr z))) z :=
    fun z hz => ((S2 z hz).fun_inv (j0 z hz).1).congr_deriv (by have := (j0 z hz).1; field_simp)
  have N0 := (kd.1 _ _ _ _).1 20 (by norm_num) hN
  have N1 := nice kd hs N0 r3 (mono (add (mono (polV_mul k1 (add (mono (isChainPolynomialMap_const_mul (add (polV_mul k1 r2 r2)
    (mono (polV_adj r p2))) _)) (isChainPolynomialMap_const_mul (polV_adj r Y1) _)) (polV_adj r q3))) (polV_mul k1 r1 (polV_adj r Λ3))))
  have N2 := nice kd (D := D.adj r) hs N1 s3 (mono (isChainPolynomialMap_const_mul (polV_mul k1 (self k1 _) (polV_adj _ r2)) _))
  have N3 := nice kd (D := (D.adj r).adj fun z => (sS z)⁻¹) (r := id) (r' := fun z => twoPiI₂⁻¹ * (sS z)⁻¹) hs N2
    (fun z hz => (hasDerivAt_id z).congr_deriv (by rw [← mul_inv, mul_inv_cancel₀ (hs z hz)]))
    (mono (isChainPolynomialMap_const_mul (polV_adj _ (self k1 _)) _))
  have s4 := self k1 (C := ((D.adj r).adj fun z => (sS z)⁻¹).adj id) sS
  have s5 := polV_mul k1 s4 (polV_adj _ (polV_adj _ (polV_adj _ r2)))
  have s6 := polV_adj id (self k1 (C := D.adj r) fun z => (sS z)⁻¹)
  have s7 := polV_mul k1 s6 (polV_mul k1 s6 s6)
  have G1 : ∀ i (p : ℂ × ℂ), p.1 ∈ D.U → ∀ ζ, fderiv ℝ (fun p : ℂ × ℂ => g i p.1) p ζ = fderiv ℝ (g i) p.1 ζ.1 :=
    fun i p hp ζ => DFunLike.congr_fun (((((k1 ℂ D).1 hN.smooth ℝ 2 _ (((k1 ℂ D).2.2.2.2.1 2 _).2
      (hg i))).differentiableOn one_ne_zero).hasFDerivAt (hO.mem_nhds hp)).comp p hasFDerivAt_fst).fderiv ζ
  have F : ∀ {f : ℂ → ℂ} {w} {p : ℂ × ℂ}, HasDerivAt f w p.1 → HasFDerivAt (fun p : ℂ × ℂ => f p.1)
    (w • fst ℝ ℂ ℂ) p := fun h => h.comp_hasFDerivAt _ hasFDerivAt_fst
  have cf : ∀ {f f' : ℂ → ℂ} {G : ℂ × ℂ → Prop}, (∀ z ∈ D.U, HasDerivAt f (f' z) z) →
      ContDiffOn ℝ 1 (fun p : ℂ × ℂ => f p.1) {p | p.1 ∈ D.U ∧ G p} :=
    fun h => (cd hO h).comp contDiffOn_fst fun _ h => h.1
  have eS : ∀ z ∈ D.U, twoPiI₂ * sS z * (sS z * rr z / 6) = sS z * (twoPiI₂ * eP z / 6) := fun z hz => by
    rw [rr, mul_div_cancel₀ _ (j0 z hz).1]; ring
  refine ⟨(((D.adj r).adj fun z => (sS z)⁻¹).adj id).adj sS, rfl, (kd.1 _ _ _ _).1 30 (by norm_num) (nice kd
      hs N3 S2 (mono (cng (isChainPolynomialMap_const_mul s5 6⁻¹) fun _ _ => div_eq_inv_mul _ _))), mono (polV_adj _ (self k1 _)),
    mono (cng s5 fun z hz => (mul_div_cancel₀ _ (j0 z hz).1).symm),
    mono (cng (polV_mul k1 (polV_mul k1 s4 s4) (polV_adj _ (polV_adj _ (polV_adj _ (polV_adj _ p2))))) fun z hz => by
      have := (j0 z hz).1; rw [g2]; field_simp),
    mono (cng (polV_mul k1 (polV_mul k1 s4 (polV_mul k1 s4 s4)) (polV_adj _ (polV_adj _ (polV_adj _ (polV_adj _ p3))))) fun z hz => by
      have := (j0 z hz).1; rw [g3]; field_simp),
    cng (polV_adj _ (polV_mul k1 s7 s7)) fun z hz => by rw [← (j0 z hz).2.1]; ring, fun X _ _ _ C ξ b hb hC hK => ?_⟩
  have hκ : ‖twoPiI₂ / 12‖ ≤ 1 := by
    simp [twoPiI₂, abs_of_pos Real.pi_pos]
    linarith [Real.pi_le_four]
  have n1 : ∀ {y : ℂ}, 0 < 1 + -1 * (y.re * y.re + y.im * y.im) ↔ ‖y‖ < 1 := fun {y} => by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, ← sq_lt_one_iff₀ (norm_nonneg y)]
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  have hq : ∀ p : ℂ × ℂ, p.1 ∈ D.U → ‖p.2‖ < 1 → 1 / 2 ≤ ‖1 - twoPiI₂ / 12 * ((p.1 - a) * sS p.1 * lam p.1 * p.2 -
      (p.1 - a) * sS p.1 * (rr p.1 - y0 p.1))‖ := fun p h1 h2 => by
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [sub_eq_of_eq_add' (r0 _ h1), ← mul_assoc, ← mul_sub, norm_one, hr]
    linarith [norm_mul_le_of_le hκ (norm_mul_le_of_le (H _ h1).2.2.2.1 (norm_sub_le_of_le h2.le (H _ h1).2.1.le))]
  have hq' := fun p h1 h2 => norm_pos_iff.1 (one_half_pos.trans_le (hq p h1 h2))
  have L2 := fun z hz => (((hasDerivAt_id' z).sub_const a).fun_mul (S2 z hz)).fun_mul (Λ2 z hz)
  have T2 := fun z hz => (((hasDerivAt_id' z).sub_const a).fun_mul (S2 z hz)).fun_mul
    ((R2 z hz).fun_sub (Y2 z hz))
  have y2 := add (mono (isChainPolynomialMap_ext_comp_fst q1)) (polV_mul k1 (isChainPolynomialMap_ext_comp_fst q2) polV_snd)
  have K1 := step kc kd k8 hs N0 (cd hO r3) (g := fun p => 1 + -1 * (p.2.re * p.2.re + p.2.im * p.2.im))
    (((Pol.const 1).mono zero_le_two).add ((Pol.const _).mul (((polV_snd Complex.reCLM).mul
      (polV_snd Complex.reCLM)).add ((polV_snd Complex.imCLM).mul (polV_snd Complex.imCLM)))))
    (μ := fun p => twoPiI₂ / 12 * sS p.1 * ((1 - twoPiI₂ / 12 * ((p.1 - a) * sS p.1 * lam p.1 * p.2 -
      (p.1 - a) * sS p.1 * (rr p.1 - y0 p.1))) ^ 2)⁻¹)
    ((((contDiffOn_const (c := twoPiI₂ / 12)).mul (cf S2)).mul (((cf Y2).add ((cf Λ2).mul contDiffOn_snd)).sub
      (cf R2))).mul ((contDiffOn_const.sub (contDiffOn_const.mul (((cf L2).mul contDiffOn_snd).sub
        (cf T2)))).inv fun p hp => hq' p hp.1 (n1.1 hp.2)))
    (add (add (mono (isChainPolynomialMap_ext_comp_fst Y1)) (mono (polV_mul k1 (isChainPolynomialMap_ext_comp_fst Λ1) polV_snd)))
      (mono (isChainPolynomialMap_const_mul (add (polV_mul k1 y2 y2) (mono (isChainPolynomialMap_ext_comp_fst p2))) 12⁻¹))) (mono (isChainPolynomialMap_ext_comp_fst q2)) (k := 5) (by norm_num)
    (G := Fin.cons (Complex.reCLM.comp (snd ℝ ℂ ℂ)) (Fin.cons (Complex.imCLM.comp (snd ℝ ℂ ℂ)) fun i p => g i p.1))
    (Fin.cases (mono polV_snd one_le_two Complex.reCLM) (Fin.cases (mono polV_snd one_le_two Complex.imCLM)
      fun i => ext (hg i)))
    (fun p h1 h2 => by
      have h3 := n1.1 h2
      have h4 := hq' p h1 h3
      have h5 := mul_ne_zero (div_ne_zero t0 (by norm_num : (12 : ℂ) ≠ 0)) (j0 _ h1).1
      have h6 := ((((F (L2 _ h1)).fun_mul hasFDerivAt_snd).fun_sub (F (T2 _ h1))).const_mul (twoPiI₂ / 12)).const_sub 1
      have h7 := (F (S2 _ h1)).const_mul (twoPiI₂ / 12)
      have h8 := (hasDerivAt_inv h4).comp_hasFDerivAt p h6
      have h9 := (HasDerivAt.fun_inv (c := fun x => x ^ 2) (hasDerivAt_pow 2 _)
        (pow_ne_zero 2 h4)).comp_hasFDerivAt p h6
      have h10 := (h7.fun_mul (((F (Y2 _ h1)).fun_add ((F (Λ2 _ h1)).fun_mul hasFDerivAt_snd)).fun_sub
        (F (R2 _ h1)))).fun_mul h8
      refine ⟨mul_ne_zero h5 (inv_ne_zero (pow_ne_zero 2 h4)), l0 _ h1, Fin.cases
        ((Complex.abs_re_le_norm _).trans h3.le) (Fin.cases ((Complex.abs_im_le_norm _).trans h3.le)
          (H _ h1).2.2.1), _, _, h10, (h7.fun_mul h9 :), fun ζ => ⟨?_, ?_⟩⟩
      · simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul, coe_fst', coe_snd',
          Function.comp_apply]
        generalize hQ : (1 : ℂ) - twoPiI₂ / 12 * _ = Q at h4
        rw [show Q⁻¹ = Q * (Q ^ 2)⁻¹ by field_simp]
        generalize (Q ^ 2)⁻¹ = W
        rw [← hQ]
        ring
      · rw [← (L2 _ h1).deriv, ← (T2 _ h1).deriv, eS _ h1, Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, G1 _ p h1, ContinuousLinearMap.fderiv, Nat.add_one_sub_one,
          pow_one, Nat.cast_ofNat]
        exact (est hκ h5 (H _ h1).2.2.2.1 h3.le (hq p h1 h3)).trans
          (add_le_add_right (add_le_add_right ((H _ h1).2.2.2.2 ζ.1) _) _))
    (fun z hz => ⟨n1.2 (hr ▸ (H z hz).2.1), by simp only [← r0 z hz, sub_self, mul_zero, zero_mul]⟩) hC
    ⟨fun _ _ h => hb (Nat.add_le_add_right h 100), hB X C b hC.smooth hb hK⟩
  have K2 := step kc kd k8 (D := D.adj r) hs N1 (cd hO s3) ((Pol.const 1).mono zero_le_two)
    (μ := fun p => sS p.1) ((contDiffOn_snd.mul (cf S2)).sub (contDiffOn_const (c := 1)))
    (mono (isChainPolynomialMap_const_mul (polV_mul k1 polV_snd (isChainPolynomialMap_ext_comp_fst r2)) 6⁻¹)) (cst 1) (by norm_num) (fun i => ext (adj r (hg i)))
    (fun p h1 _ => ⟨(j0 _ h1).1, one_ne_zero, (H _ h1).2.2.1, _, _,
      (hasFDerivAt_snd.fun_mul (F (S2 _ h1))).sub_const 1, F (S2 _ h1), fun ζ => ⟨by simp; ring, by
        simp only [G1 _ p h1, eS _ h1, smul_apply, smul_eq_mul, mul_assoc (sS _), mul_div_cancel_left₀ _ (j0 _ h1).1]
        exact (le_add_of_nonneg_right (by positivity)).trans ((H _ h1).2.2.2.2 ζ.1)⟩⟩)
    (fun z hz => ⟨one_pos, sub_eq_zero.2 (inv_mul_cancel₀ (j0 z hz).1)⟩) hC K1
  have K3 := step kc kd k8 (D := (D.adj r).adj fun z => (sS z)⁻¹) hs N2 contDiffOn_id
    ((Pol.const 1).mono zero_le_two) (μ := fun _ => 1) (contDiffOn_snd.sub contDiffOn_fst)
    (mono (isChainPolynomialMap_const_mul (isChainPolynomialMap_ext_comp_fst (self k1 _)) (-twoPiI₂⁻¹))) (cst 1) (G := Fin.elim0) (Nat.zero_le _) (fun i => i.elim0)
    (fun p h1 _ => ⟨one_ne_zero, one_ne_zero, fun i => i.elim0, _, _, hasFDerivAt_snd.fun_sub hasFDerivAt_fst,
      hasFDerivAt_const _ _, fun ζ => ⟨by
        rw [neg_mul, neg_mul, ← mul_inv, inv_mul_cancel₀ (hs _ h1)]; simp [neg_add_eq_sub], by simp⟩⟩)
    (fun z _ => ⟨one_pos, sub_self z⟩) hC K2
  have K4 := (kb _ _ _ 2 ((kc X ℂ C 30 ξ (by norm_num) hC).2.2 _ _ ((kd.1 _ _ _ _).1 30 (by norm_num)
    N3)).1.smooth).1 (fun p => sS p.2) _ ((cd hO S2).comp contDiffOn_snd fun _ h => h.2)
    (add (polV_mul k1 (isChainPolynomialMap_ext_comp_fst (f := fun p : X × ℂ => (sS p.2)⁻¹) fun l => pull (D := C.prod _) Prod.snd (fun _ h => h.2) (fun g h => .inr ⟨g, h, rfl⟩)
      (s6 l)) polV_snd)
      (cst (-1))) (fun p hp => ⟨add_neg_eq_zero.2 (inv_mul_cancel₀ (j0 _ hp.2).1),
        bij (inv_ne_zero (j0 _ hp.2).1) fun e => DFunLike.congr_fun (((hasDerivAt_id' _).const_mul
          (sS p.2)⁻¹).add_const (-1)).complexToReal_fderiv.fderiv e |>.trans (by simp)⟩) K3.2
  rw [show ∀ D : KhovanskiiChain ℂ, C.prod (D.adj sS) = (C.prod D).adj fun p => sS p.2 from fun D => congrArg (KhovanskiiChain.mk _)
    (Set.ext fun h => by simp [KhovanskiiChain.adj, KhovanskiiChain.prod, or_left_comm])]
  refine fun M W _ _ _ h V _ _ _ F hF Z hZ => (K4 M W h V F hF Z hZ).trans ?_
  have e0 : 100 ≤ M + 100 := by omega
  have e1 : M + 2 + 2 + 30 ≤ (M + 100) ^ (0 + 1) := by simp
  have e2 := (Nat.add_le_add_left (by norm_num : 30 ≤ 100) _).trans (J1.up e0 e1)
  have e3 := (Nat.add_le_add_left (by norm_num : 30 ≤ 100) _).trans (J1.up e0 e2)
  simp only [one_mul, ← mul_assoc, ← mul_pow]
  refine Nat.mul_le_mul ((Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul e1 e2) e3) 4).trans ?_)
    (hb ((J1.up e0 e3).trans (Nat.pow_le_pow_right (by omega) (by norm_num))))
  rw [← pow_add, ← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by norm_num)

end ModularCurvesEffective.K
