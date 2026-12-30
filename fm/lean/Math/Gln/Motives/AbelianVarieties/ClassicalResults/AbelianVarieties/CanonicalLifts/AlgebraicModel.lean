import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.TorsionPoints
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.IsogenyToConjugate

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLifts₂
open Matrix Polynomial
open ShtukaTheory.Abelian (Same HomologyBasisIndex Qbar intMat Family DeligneModule)
open VersalFamily (E)
open ComplexMultiplication (Mx Sep Tor cls act Induces Carries Conj)
open ComplexMultiplication.Isog (IsComplexLinear₂)
open SiegelFamily (Pts Frames)
open CalcAux

namespace AlgAux
variable {g : ℕ}

theorem add_act (A B : Mx g ℤ) (t : Tor g) : act (A + B) t = act A t + act B t :=
  funext fun i => by simp [act, add_smul, Finset.sum_add_distrib]

theorem smul_act (n : ℤ) (A : Mx g ℤ) (t : Tor g) : act (n • A) t = n • act A t :=
  funext fun i => by simp [act, mul_smul, Finset.smul_sum]

theorem zero_act (t : Tor g) : act 0 t = 0 := funext fun i => by simp [act]

theorem eq_zero_of_act {A : Mx g ℤ} (h : ∀ t, act A t = 0) : A = 0 := by
  ext i k
  by_contra ne
  have n : (A i k : ℚ) ≠ 0 := by exact_mod_cast ne
  have := h (cls (Pi.single k (1 / (2 * (A i k : ℚ)))))
  rw [act_cls, ← cls_zero, cls_eq] at this
  obtain ⟨m, hm⟩ := this i
  simp only [mulVec_single, MulOpposite.smul_eq_mul_unop, Pi.smul_apply, MulOpposite.unop_op, col_apply, map_apply,
    Pi.zero_apply, sub_zero] at hm
  have : (1 : ℚ) = 2 * m := by rw [← hm]; field_simp
  have : (1 : ℤ) = 2 * m := by exact_mod_cast this
  omega

theorem act_aeval {κ : Tor g ≃+ Tor g} {c c' : Mx g ℤ} (h : ∀ t, κ (act c t) = act c' (κ t)) (P : ℤ[X]) (t : Tor g) :
    κ (act (aeval c P) t) = act (aeval c' P) (κ t) := by
  have pow (n : ℕ) (t) : κ (act (c ^ n) t) = act (c' ^ n) (κ t) := by
    induction n generalizing t with
    | zero => rw [pow_zero, pow_zero, act_one, act_one]
    | succ n ih => rw [pow_succ, pow_succ, act_mul, act_mul, ih, h]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, add_act, add_act, map_add, hp, hq]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, smul_act, smul_act, map_zsmul, pow]

theorem norm_sq {π : AppellHumbert₂.Period g} {J ψ : Mx g ℝ} (h : IsComplexLinear₂ π 1 J) (hψ : ∀ a b, (inner ℂ (π a) (π b)).im = a ⬝ᵥ ψ *ᵥ b) (a) :
    ‖π a‖ ^ 2 = a ⬝ᵥ ψ *ᵥ J *ᵥ a := by
  have := h a
  rw [one_mulVec, one_mulVec] at this
  rw [← hψ, this, inner_smul_right, Complex.I_mul_im]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Family ℓ g}

variable (X) in
def Canon (z : Fin X.m → ℂ) (c : Fin (X.n + 1) → Tor g) : Prop :=
  ∃ ι T P, Heis X z ι T ∧ IsPt X z 0 P ∧ ∀ k, 3 • c k = 0 ∧ T (c k) *ᵥ P = Pi.single k 1

theorem Canon.conj (C : Calc X) {z c τ κ} (hz : X.IsPointOfBase z) (h : Canon X z c) (k : Carries X τ z κ) :
    Canon X (τ ∘ z) fun i => κ (c i) := by
  obtain ⟨ι, T, P, H, hP, hc⟩ := h
  refine ⟨_, _, τ ∘ P, C.heis_conj hz k H, by simpa only [map_zero] using C.conj k hP, fun i => ⟨?_, ?_⟩⟩
  · rw [← map_nsmul, (hc i).1, map_zero]
  · simp only [κ.symm_apply_apply]
    rw [CalcAux.map_mulVec, (hc i).2]
    funext l
    by_cases e : l = i <;> simp [e]

theorem origin {z z' γ s P} (m : Moves X z z' γ 0 s) (C : Calc X) (hz : X.IsPointOfBase z) (hz' : X.IsPointOfBase z') (hP : IsPt X z 0 P) :
    IsPt X z' 0 (γ *ᵥ P) := by
  obtain ⟨L, hL⟩ := m.linear
  have m' : Moves X z z' γ (fun i => ((0 : HomologyBasisIndex g → ℚ) i : ℝ)) s := by
    convert m using 2
    simp
  have := (C.moves 0 hz hz' m.unit m.frame hL).1 m' 0 P (by rwa [cls_zero, add_zero])
  rwa [act_zero] at this

theorem canon_move (C : Calc X) {z z' s ι T P} {c : Fin (X.n + 1) → Tor g} (hz : X.IsPointOfBase z) (hz' : X.IsPointOfBase z') (H : Heis X z ι T)
    (hP : IsPt X z 0 P) (hc : ∀ k, 3 • c k = 0) (u : IsUnit (of fun i k => (T (c k) *ᵥ P) i))
    (m : Moves X z z' (of fun i k => (T (c k) *ᵥ P) i)⁻¹ 0 s) : Canon X z' fun k => act s (c k) := by
  refine ⟨_, _, _, C.heis_move hz hz' m H, origin m C hz hz' hP, fun k => ⟨?_, ?_⟩⟩
  · rw [← act_nsmul, hc, act_zero]
  · have e : T (c k) *ᵥ P = (of fun i k => (T (c k) *ᵥ P) i) *ᵥ Pi.single k 1 := by
      rw [mulVec_single_one]; rfl
    simp only []
    generalize (of fun i k => (T (c k) *ᵥ P) i) = M at *
    rw [← act_mul, CalcAux.inv_mul m.unit, act_one, mulVec_mulVec, mul_assoc, CalcAux.inv_mul m.frame, mul_one, ← mulVec_mulVec, e,
      mulVec_mulVec, CalcAux.inv_mul u, one_mulVec]

variable (X) in
abbrev Datum := Mx g ℤ × Mx g ℤ × ((HomologyBasisIndex g → ZMod 2) → Prop) × (Fin (X.n + 1) → Tor g)

theorem countable : Countable (Datum X) := by
  haveI : Countable (Tor g) := Function.Surjective.countable (f := cls) cls_surj
  haveI : Countable (Mx g ℤ) := inferInstanceAs (Countable (HomologyBasisIndex g → HomologyBasisIndex g → ℤ))
  infer_instance

structure Has (Φ : Frames X 3) (j : ℝ[X]) (z : Pts X) (d : Datum X) : Prop where
  cx : IsComplexLinear₂ (X.period z) 1 (aeval (intMat ℝ d.1) j)
  form (a b) : (inner ℂ (X.period z a) (X.period z b)).im = a ⬝ᵥ intMat ℝ d.2.1 *ᵥ b
  sign (a : HomologyBasisIndex g → ℤ) : (Φ.fr z).χ a = 1 ↔ d.2.2.1 fun i => a i
  canon : Canon X z d.2.2.2

variable {Φ : Frames X 3} {j : ℝ[X]}

theorem Has.moves (he : SymmetricBundleHeisenbergGroup) (cv : FConverse) {z z' : Pts X} {d} (h : Has Φ j z d) (h' : Has Φ j z' d) : Moves X z z' 1 0 1 := by
  have C : Calc X := fCalc ℓ g X Φ
  obtain ⟨ι, T, P, H, hP, hc⟩ := h.canon
  obtain ⟨ι', T', P', H', hP', hc'⟩ := h'.canon
  obtain ⟨sq, -⟩ := (he ℓ g X Φ z).2 ι T H
  obtain ⟨sq', -, -, un⟩ := (he ℓ g X Φ z').2 ι' T' H'
  obtain ⟨L, hL⟩ := IsComplexLinear₂.exists_linear (A := intMat ℝ (1 : Mx g ℤ)) (π' := X.period z') isUnit_one h.cx (by
    rw [intMat_one, one_mul]; exact h'.cx)
  obtain ⟨γ, m⟩ := cv ℓ g X Φ z z' 1 L isUnit_one hL (fun w => by
      obtain ⟨a, rfl⟩ := (X.period z).surjective w
      rw [hL, intMat_one, one_mulVec, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq h.cx h.form, norm_sq h'.cx h'.form])
    fun a => by
      rw [one_mulVec]
      have i := (h.sign a).trans (h'.sign a).symm
      rcases sq_eq_one_iff.1 (sq a) with e | e
      · rw [e, i.1 e]
      · rcases sq_eq_one_iff.1 (sq' a) with e' | e'
        · rw [e', i.2 e']
        · rw [e, e']
  obtain ⟨μ, hμ, e⟩ := coef ((C.same z'.2 (origin m C z.2 z'.2 hP) hP').2 rfl)
  have k := (un _ _ (C.heis_move z.2 z'.2 m H)).2
  have one : μ⁻¹ • γ = 1 := by
    rw [inv_smul_eq_iff₀ hμ]
    ext i l
    have := k _ (hc l).1
    simp only [inv_one, act_one] at this
    have q : γ *ᵥ Pi.single l 1 = μ • Pi.single l 1 := by
      conv_rhs => rw [← (hc' l).2, ← mulVec_smul, ← e, ← this, mulVec_mulVec, mul_assoc, CalcAux.inv_mul m.frame, mul_one, ← mulVec_mulVec,
        (hc l).2]
    have := congrFun q i
    rw [mulVec_single_one] at this
    simpa [one_apply, Pi.single_apply] using this
  exact one ▸ C.scale m (inv_ne_zero hμ)

theorem exists_has (he : SymmetricBundleHeisenbergGroup) {z : Pts X} {F : Mx g ℤ} {c} (cx : IsComplexLinear₂ (X.period z) 1 (aeval (intMat ℝ F) j)) (h : Canon X z c) :
    ∃ d, Has Φ j z d := by
  have C : Calc X := fCalc ℓ g X Φ
  obtain ⟨ψ, -, hψ⟩ := (Φ.fr z).principal
  rw [Φ.period] at hψ
  refine ⟨(F, ψ, fun b => (Φ.fr z).χ (fun i => ((b i).val : ℤ)) = 1, c), cx, hψ, fun a => ?_, h⟩
  obtain ⟨ι, T, -, H, -⟩ := h
  obtain ⟨-, -, k, -⟩ := (he ℓ g X Φ z).2 ι T H
  obtain ⟨P, hP⟩ := C.ex z (cls fun i => a i / 2) z.2
  have e : (cls fun i => (a i : ℚ) / 2) = cls fun i => ((((a i : ZMod 2).val : ℕ) : ℤ) : ℚ) / 2 := cls_eq.2 fun i => by
    refine ⟨a i / 2, ?_⟩
    have : a i = ((a i : ZMod 2).val : ℤ) + 2 * (a i / 2) := by
      rw [ZMod.val_intCast]; omega
    have : (a i : ℚ) = (((a i : ZMod 2).val : ℤ) : ℚ) + 2 * ((a i / 2 : ℤ) : ℚ) := by exact_mod_cast this
    linarith
  have := smul_left_injective ℂ (C.ne hP) ((k a P hP).symm.trans (k (fun i => ((a i : ZMod 2).val : ℤ)) P (e ▸ hP)))
  rw [this]

theorem conjugate_same_cm_type (ty : ComplexMultiplication.CMTypeOfTangentCharpoly) (cj : Conj X) {p : ℕ} {P : ℤ[X]} {D : DeligneModule g p P j} {z : Pts X} {f} (h : Pre Φ D z f) (hP : Sep P)
    (e : Qbar →+* ℂ) {τ : ℂ →+* ℂ} (hτ : τ.comp e = e) : ∃ F : Mx g ℤ, IsComplexLinear₂ (X.period (τ ∘ z.1)) 1 (aeval (intMat ℝ F) j) := by
  have fR : IsUnit (intMat ℝ f) := h.unit.map (Int.castRingHom ℝ).mapMatrix
  have cx : IsComplexLinear₂ (X.period z) (intMat ℝ f) (aeval (intMat ℝ D.F) j) := h.complex
  have df : f * D.F = f * D.F * f⁻¹ * f := by rw [mul_assoc, CalcAux.inv_mul h.unit, mul_one]
  have fF := ComplexMultiplication.Isog.cast_eq ℝ df
  obtain ⟨L, hL⟩ : ∃ L, Induces X z z (f * D.F * f⁻¹) L := by
    refine IsComplexLinear₂.exists_linear fR cx ?_
    rw [← fF]
    exact cx.mul (ComplexMultiplication.Isog.mul_aeval rfl j)
  obtain ⟨κ, -, k⟩ := cj z τ z.2
  obtain ⟨F, L', hL', t, ch⟩ := k _ _ hL
  have r : aeval (f * D.F * f⁻¹) P = 0 := h.unit.mul_right_cancel (by rw [← ComplexMultiplication.Isog.mul_aeval df, D.root, mul_zero, zero_mul])
  have r' : aeval F P = 0 := eq_zero_of_act fun s => by
    obtain ⟨s, rfl⟩ := κ.surjective s
    rw [← act_aeval t, r, zero_act, map_zero]
  have := ty g P j L L' τ hP (ComplexMultiplication.Isog.aeval_eq_zero hL fR fF D.root)
    (ComplexMultiplication.Isog.aeval_eq_zero hL' isUnit_one ((one_mul _).trans (mul_one _).symm) r') ch
    (fun w hw i => by
      obtain ⟨a, rfl, -⟩ := ComplexMultiplication.Isog.exists_root e hP hw
      rwa [← RingHom.comp_apply, hτ])
    (LinearMap.ext fun v => by
      obtain ⟨a, rfl⟩ := ComplexMultiplication.Isog.exists_eq (X.period z) fR v
      rw [ComplexMultiplication.Isog.aeval_apply hL, mulVec_mulVec, ← ComplexMultiplication.Isog.mul_aeval fF, ← mulVec_mulVec, cx]
      rfl)
  refine ⟨F, fun a => ?_⟩
  rw [one_mulVec, one_mulVec, ← ComplexMultiplication.Isog.aeval_apply hL', this]
  rfl

end AlgAux
open AlgAux

theorem fAlgebraic (he : SymmetricBundleHeisenbergGroup) (cv : FConverse) (pre : DeligneModuleMemberExistence) (sp : ThetaGroupResidueIrreducible) (ob : AOrbit) (ty : ComplexMultiplication.CMTypeOfTangentCharpoly) : FAlgebraic := by
  intro ℓ _ g X Φ p P j D v e hv h3 ne o hj z f cj sl h
  have C : Calc X := fCalc ℓ g X Φ
  obtain ⟨ι, T, H, R⟩ := (he ℓ g X Φ z).1 h.symm
  obtain ⟨Q, hQ⟩ := C.ex z 0 z.2
  obtain ⟨c, hc, u⟩ := sp g X.n ℂ T Q Φ.card (IsUnit.mk0 _ three_ne_zero) R
    ((Function.ne_iff.1 (C.ne hQ)).imp fun _ => IsUnit.mk0 _)
  let φ : ℂ →+* (⊤ : ValuationSubring ℂ) := (RingHom.id ℂ).codRestrict _ fun _ => ValuationSubring.mem_top _
  obtain ⟨y, on, -, mv, un⟩ := sl ℂ ⊤ (RingHom.id ℂ) z _ Q z.2 (fun _ => ValuationSubring.mem_top _) ((inv_unit u).map φ.mapMatrix) hQ
  obtain ⟨s, m⟩ := mv (RingHom.id ℂ)
  have m : Moves X z y (of fun i k => (T (c k) *ᵥ Q) i)⁻¹ 0 s := m
  have h' := (pre ℓ g X Φ p P j D v e hv h3 ne o hj).2.1 z ⟨y, on⟩ _ s f m h
  have can := canon_move C z.2 on H hQ hc u m
  haveI := countable (X := X)
  have cnt : (⋃ d : Datum X, {w | ∃ τ : ℂ →+* ℂ, w = τ ∘ y ∧ Has Φ j ⟨τ ∘ y, on_map τ on⟩ d}).Countable :=
    Set.countable_iUnion fun d => Set.Subsingleton.countable (by
      rintro _ ⟨τ, rfl, a⟩ _ ⟨τ', rfl, b⟩
      exact un τ τ' 1 (a.moves he cv b))
  have alg (i) : y i ∈ Set.range e := ob e _ ((cnt.image fun w => w i).mono (by
    rintro _ ⟨τ, hτ, rfl⟩
    obtain ⟨F, cx⟩ := conjugate_same_cm_type ty cj h' o.separable e hτ
    obtain ⟨κ, k, -⟩ := cj y τ on
    obtain ⟨d, hd⟩ := exists_has (Φ := Φ) (z := ⟨τ ∘ y, on_map τ on⟩) he cx (can.conj C on k)
    exact ⟨_, Set.mem_iUnion.2 ⟨d, τ, rfl, hd⟩, rfl⟩))
  choose x hx using alg
  obtain rfl : y = e ∘ x := (funext hx).symm
  refine ⟨x, s * f, fun q hq => e.injective ?_, ⟨_, on⟩, rfl, h'⟩
  have := DFunLike.congr_fun (MvPolynomial.comp_aeval x e.toRatAlgHom) q
  exact (this.trans (on q hq)).trans e.map_zero.symm

end AbelianMotives.ClassicalResults₂.CanonicalLifts₂
