import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Frames.FrobeniusVerschiebungRing
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Frames.Polarisation

noncomputable section
namespace ShtukaTheory.Abelian.Order.WeilPolynomialFrames
open Matrix Polynomial Finset
open scoped ComplexConjugate

variable {h : ℕ} {c₀ : ℝ} (w : Weil h c₀) {S A : Type} [Ring S] [Ring A]

def hig (F V : S) : Module.End ℤ S := casimir w (.mulLeft ℤ F) (.mulLeft ℤ V) (.mulRight ℤ F) (.mulRight ℤ V)

theorem map_hig_ringHom (f : S →+* A) (F V u : S) : f (hig w F V u) = hig w (f F) (f V) (f u) := by
  apply casimir_keeps w (f : S →+ A) (.id A) <;> simp

theorem auxiliaryElement_prod (F V u : S) (F' V' u' : A) : hig w (F, F') (V, V') (u, u') = (hig w F V u, hig w F' V' u') := by
  have a := map_hig_ringHom w (RingHom.fst S A) (F, F') (V, V') (u, u')
  have b := map_hig_ringHom w (RingHom.snd S A) (F, F') (V, V') (u, u')
  simp only [RingHom.coe_fst, RingHom.coe_snd] at a b
  rw [← a, ← b]

theorem casimir_eigen {M : Type} [AddCommGroup M] [Module ℤ M] (f : M →+ ℂ) {a b c d : Module.End ℤ M} {z z' : ℂ}
    (ha : ∀ x, f (a x) = z * f x) (hb : ∀ x, f (b x) = z' * f x) (hc : ∀ x, f (c x) = z * f x)
    (hd : ∀ x, f (d x) = z' * f x) (x) : f (casimir w a b c d x) = casimir w z z' z z' * f x := by
  let m : ℂ →+* Module.End ℂ ℂ := (Algebra.lmul ℂ ℂ).toRingHom
  have e (a b) : m a b = a * b := rfl
  rw [← e, map_casimir]
  apply casimir_keeps w f (.id ℂ) <;> simp [*]

variable {w}

theorem Rel.hig_eq_casimir {F V : S} (r : Rel w F V) :
    hig w F V = casimir w (.mulRight ℤ F) (.mulRight ℤ V) (.mulLeft ℤ F) (.mulLeft ℤ V) := (Pair.sides ℤ r r).swap.symm

theorem Rel.hig_swap_eq_neg {F V : S} (r : Rel w F V) : hig w V F = -hig w F V := (Pair.sides ℤ r r).flip

theorem Rel.commute_hig {F V : S} (r : Rel w F V) (u) : Commute F (hig w F V u) ∧ Commute V (hig w F V u) := by
  have a := LinearMap.congr_fun (Pair.sides ℤ r r).mul_eq u
  have b := LinearMap.congr_fun (Pair.sides ℤ r r).mul_eq' u
  simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at a b
  exact ⟨a, b⟩

theorem Rel.hig_antiHom {F V : S} (r : Rel w F V) (f : S →+ S) (anti : ∀ a b, f (a * b) = f b * f a) (u) :
    hig w (f V) (f F) (-f u) = f (hig w F V u) := by
  rw [← neg_neg (hig w F V), ← r.hig_swap_eq_neg, r.symm.hig_eq_casimir, LinearMap.neg_apply, ← LinearMap.map_neg]
  symm
  apply casimir_keeps w f (.id S) <;> simp [anti]

structure IsXi (h : ℕ) (F V u : S) : Prop where
  low (m) : m + 1 < h → u * F ^ (m + 1) * u = 0
  neg (m) : m < h → u * V ^ m * u = 0
  top : u * F ^ h * u = u

theorem IsXi.map {F V u : S} (x : IsXi h F V u) (f : S →+* A) : IsXi h (f F) (f V) (f u) :=
  ⟨fun m lt => by simpa using congrArg f (x.low m lt), fun m lt => by simpa using congrArg f (x.neg m lt),
    by simpa using congrArg f x.top⟩

theorem IsXi.prod {F V u : S} (x : IsXi h F V u) (a b : A) : IsXi h (a, F) (b, V) (0, u) :=
  ⟨fun m lt => by simp [x.low m lt], fun m lt => by simp [x.neg m lt], by simp [x.top]⟩

section Av
variable (R : Type) [CommRing R] [Algebra R A]

variable (w) in
def av' (Ψ Ψ' Φ Φ' : A) : Module.End R A :=
  casimir w (.mulLeft R Ψ) (.mulLeft R Ψ') (.mulRight R Φ) (.mulRight R Φ') *
  casimir w (.mulRight R Ψ) (.mulRight R Ψ') (.mulLeft R Φ) (.mulLeft R Φ')

theorem av'_section {Q : Type} [Ring Q] (π : A →+* Q) {Ψ Ψ' Φ Φ' u x : A} (r : Rel w Ψ Ψ') (s : Rel w Φ Φ')
    (unit : IsUnit (w.p : Q)) (T : Subring A) (mΨ : Ψ ∈ T) (mΨ' : Ψ' ∈ T) (mu : u ∈ T)
    (comm : ∀ y ∈ T, y * Φ = Φ * y ∧ y * Φ' = Φ' * y) (hu : hig w Ψ Ψ' u = 1)
    (a : π Ψ * π x = π x * π Φ) (b : π Φ * π x = π x * π Ψ) : π (av' w R Ψ Ψ' Φ Φ' (u * x * u)) = π x := by
  have other {F V F' V' y : Q} (r : Rel w F V) (s : Rel w F' V') (e : F * y = y * F') : V * y = y * V' :=
    unit.mul_left_injective <| by
      dsimp only
      rw [← Nat.cast_comm w.p (y * V')]
      nth_rw 1 [← s.mul]
      rw [← r.mul', mul_assoc V F, ← mul_assoc F, e]
      simp only [mul_assoc]
  have a' := other (r.map π) (s.map π) a
  have b' := other (s.map π) (r.map π) b
  have one : hig w (⟨Ψ, mΨ⟩ : T) ⟨Ψ', mΨ'⟩ ⟨u, mu⟩ = 1 := T.subtype_injective (by rwa [map_hig_ringHom])
  rw [(Rel.of_map (f := T.subtype) (F := ⟨Ψ, mΨ⟩) (V := ⟨Ψ', mΨ'⟩) r T.subtype_injective).hig_eq_casimir] at one
  have left {Φ Ψ : A} (c : u * Φ = Φ * u) (b : π Φ * π x = π x * π Ψ) (y) :
      π Φ * (π u * π x * y) = π u * π x * (π Ψ * y) := by
    simp only [← mul_assoc]
    rw [← map_mul, ← c, map_mul, mul_assoc (π u), b, ← mul_assoc]
  have inner := casimir_keeps w (π : A →+ Q) ((AddMonoidHom.mulLeft (π u * π x)).comp (π.comp T.subtype : T →+ Q))
    (a := .mulRight R Ψ) (b := .mulRight R Ψ') (c := .mulLeft R Φ) (d := .mulLeft R Φ')
    (a' := .mulRight ℤ ⟨Ψ, mΨ⟩) (b' := .mulRight ℤ ⟨Ψ', mΨ'⟩) (c' := .mulLeft ℤ ⟨Ψ, mΨ⟩) (d' := .mulLeft ℤ ⟨Ψ', mΨ'⟩)
    (by simp +contextual [mul_assoc]) (by simp +contextual [mul_assoc]) (by simp +contextual [left (comm u mu).1 b])
    (by simp +contextual [left (comm u mu).2 b']) (u * x * u) ⟨u, mu⟩ (by simp)
  rw [one] at inner
  have outer := casimir_keeps w (π : A →+ Q) ((AddMonoidHom.mulRight (π x)).comp (π : A →+ Q))
    (a := .mulLeft R Ψ) (b := .mulLeft R Ψ') (c := .mulRight R Φ) (d := .mulRight R Φ')
    (a' := .mulLeft ℤ Ψ) (b' := .mulLeft ℤ Ψ') (c' := .mulRight ℤ Ψ) (d' := .mulRight ℤ Ψ')
    (by simp +contextual [mul_assoc]) (by simp +contextual [mul_assoc]) (by simp +contextual [mul_assoc, a])
    (by simp +contextual [mul_assoc, a']) _ u (inner.trans (by simp))
  rw [← hig, hu] at outer
  simpa [av'] using outer

theorem av'_entry (pos : 0 < h) {Ψ Ψ' Φ Φ' u d : A} (r : Rel w Ψ Ψ') (s : Rel w Φ Φ') (x : IsXi h Ψ Ψ' u)
    (c : u * Φ = Φ * u) (c' : u * Φ' = Φ' * u) (cd : u * d = d * u) : u * av' w R Ψ Ψ' Φ Φ' (u * d) * u = d * u := by
  rw [av', Module.End.mul_apply, ← (Pair.sides R r s).swap, (Pair.sides R s r).swap]
  have e := casimir_keeps w (.id A) (.mulLeft u) (a := .mulLeft R Φ) (b := .mulLeft R Φ') (c := .mulRight R Ψ)
    (d := .mulRight R Ψ') (a' := .mulLeft R Φ) (b' := .mulLeft R Φ') (c' := .mulRight R Ψ) (d' := .mulRight R Ψ')
    (by simp +contextual [← mul_assoc, c]) (by simp +contextual [← mul_assoc, c'])
    (by simp +contextual [mul_assoc]) (by simp +contextual [mul_assoc]) (u * d) d rfl
  have e₁ (y : A) := casimir_contract w pos (.mulLeft u) (V := .mulRight R Φ') (V' := .mulLeft R Ψ')
    (Pair.sides R r s).FF.symm (by simp +contextual [← mul_assoc]) (by simp +contextual [← mul_assoc]) (u * y)
    (fun m lt => by simp [← mul_assoc, x.low m lt]) fun m lt => by simp [← mul_assoc, x.neg m lt]
  have e₂ := casimir_contract w pos (.mulRight u) (V := .mulLeft R Φ') (V' := .mulRight R Ψ')
    (Pair.sides R s r).FF (by simp +contextual [mul_assoc]) (by simp +contextual [mul_assoc]) (d * u)
    (fun m lt => by simpa [mul_assoc] using congrArg (d * ·) (x.low m lt))
    fun m lt => by simpa [mul_assoc] using congrArg (d * ·) (x.neg m lt)
  simp only [AddMonoidHom.id_apply, AddMonoidHom.coe_mulLeft, AddMonoidHom.coe_mulRight, LinearMap.pow_mulLeft,
    LinearMap.pow_mulRight, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, ← mul_assoc, x.top] at e e₁ e₂
  rw [e, e₁, ← e, cd, e₂, mul_assoc d, mul_assoc d, x.top]

end Av

def xi (pos : 0 < h) : Matrix (HomologyBasisIndex h) (HomologyBasisIndex h) ℤ := single (.inr ⟨0, pos⟩) (.inl ⟨h - 1, by omega⟩) 1

theorem act_V {ι : Type} [Fintype ι] [DecidableEq ι] {F V : Matrix ι ι ℤ} (r : Rel w F V) {z : ℂ} (hz : aeval z w.P = 0)
    {t} (e : act F t = z • t) : act V t = conj z • t := smul_right_injective _ (root_ne_zero w hz) <| by
  dsimp only
  rw [← map_smul, ← e, ← act_mul, r.mul', smul_smul, mul_conj w hz]
  ext; simp [act_apply, Matrix.natCast_apply]

variable (w) in
def herm (F V F' V' : S) : S := casimir w (.mulLeft ℤ F') (.mulLeft ℤ V') (.mulRight ℤ F) (LinearMap.mulRight ℤ V) 1

theorem map_herm (f : S →+* A) (F V F' V' : S) : f (herm w F V F' V') = herm w (f F) (f V) (f F') (f V') := by
  apply casimir_keeps w (f : S →+ A) (.id A) <;> simp

theorem herm_adj {F V F' V' : S} (r : Rel w F V) (s : Rel w F' V') :
    F' * herm w F V F' V' = herm w F V F' V' * F ∧ V' * herm w F V F' V' = herm w F V F' V' * V := by
  have a := LinearMap.congr_fun (Pair.sides ℤ s r).mul_eq 1
  have b := LinearMap.congr_fun (Pair.sides ℤ s r).mul_eq' 1
  simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at a b
  exact ⟨a, b⟩

theorem herm_eq (F V F' V' : S) : herm w F V F' V' =
    (∑ k ∈ range h, w.P.coeff (h + k + 1) • ∑ l ∈ range (k + 1), F' ^ l * F ^ (k - l)) * F -
      V' * ∑ k ∈ range h, w.P.coeff (h + k + 1) • ∑ l ∈ range (k + 1), V' ^ l * V ^ (k - l) := by
  simp only [herm, casimir, divDiff, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.pow_mulLeft, LinearMap.pow_mulRight, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, one_mul]

theorem sides_eigen (f : S →+ ℂ) {F V F' V' : S} {z z' : ℂ} (ha : ∀ x, f (F' * x) = z * f x)
    (hb : ∀ x, f (V' * x) = z' * f x) (hc : ∀ x, f (x * F) = z * f x) (hd : ∀ x, f (x * V) = z' * f x) (x) :
    f (casimir w (.mulLeft ℤ F') (.mulLeft ℤ V') (.mulRight ℤ F) (LinearMap.mulRight ℤ V) x) =
      casimir w z z' z z' * f x := casimir_eigen w f ha hb hc hd x

namespace Regular
variable {F V : Matrix (HomologyBasisIndex h) (HomologyBasisIndex h) ℤ} (r : Regular w F V) (pos : 0 < h)
include r

theorem top_apply : (F ^ h) (.inl ⟨h - 1, by omega⟩) (.inr ⟨0, pos⟩) = 1 := by
  simpa [bas, Nat.sub_add_cancel pos] using r.bas_apply pos (.inl ⟨h - 1, by omega⟩) (.inl ⟨h - 1, by omega⟩)

theorem isXi : IsXi h F V (xi pos) := by
  refine ⟨fun m lt => ?_, fun m lt => ?_, by simp [xi, r.top_apply pos]⟩
  · have := r.bas_apply pos (.inl ⟨m, by omega⟩) (.inl ⟨h - 1, by omega⟩)
    simp [bas, show h - 1 ≠ m by omega] at this
    simp [xi, this]
  · have := r.bas_apply pos (.inr ⟨m, lt⟩) (.inl ⟨h - 1, by omega⟩)
    simp [bas] at this
    simp [xi, this]

theorem higman : hig w F V (xi pos) = 1 := by
  have gen {S : Type} [Ring S] {F V u : S} (x : IsXi h F V u) : hig w F V u * u = u := by
    simpa [x.top, hig] using casimir_contract w pos (.mulRight u) (V := .mulLeft ℤ V) (V' := .mulRight ℤ V)
      (LinearMap.commute_mulLeft_right F F) (by simp +contextual [mul_assoc]) (by simp +contextual [mul_assoc]) u
      (by simpa using x.low) (by simpa using x.neg)
  have e := gen (r.isXi pos)
  have c := r.rel.commute_hig (xi pos)
  generalize hig w F V (xi pos) = y at e c
  ext m n
  have : y * (bas F V n * xi pos) = bas F V n * xi pos := by
    have : Commute (bas F V n) y := by
      rcases n with n | n
      exacts [c.1.pow_left _, c.2.pow_left _]
    rw [← mul_assoc, ← this, mul_assoc, e]
  have := congrFun₂ this m (.inl ⟨h - 1, by omega⟩)
  rw [mul_apply] at this
  simpa [-Fintype.sum_sum_type, xi, r.bas_apply pos, one_apply] using this

include pos in
theorem different {z : ℂ} (hz : aeval z w.P = 0) : casimir w z (conj z) z (conj z) ≠ 0 := by
  obtain ⟨t, ht, sum⟩ := exists_eigen w (act_root w r.rel.root') (C := ⊤) le_top (x := Pi.single (.inr ⟨0, pos⟩) 1) trivial
  obtain ⟨k, -, ne⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := fun k => row z ⬝ᵥ t k) (by
    rw [← dotProduct_sum, sum]; simp [bas])
  have left {A : Matrix (HomologyBasisIndex h) (HomologyBasisIndex h) ℤ} {c : ℂ} (m : (A, c) ∈ values z) (t) : row z ⬝ᵥ act A t = c * row z ⬝ᵥ t := by
    rw [← smul_eq_mul, ← smul_dotProduct, ← show _ = _ from m]
    exact (dotProduct_mulVec _ _ _).trans (congrArg (· ⬝ᵥ t) (mulVec_transpose _ _).symm)
  have e := (ht k).2
  rw [show ζ w k = z from mul_right_cancel₀ ne (by simpa [e] using left (r z hz).1 (t k))] at e
  have := sides_eigen (w := w) (.mk' (fun A : Matrix (HomologyBasisIndex h) (HomologyBasisIndex h) ℤ => row z ⬝ᵥ act A (t k)) fun a b => by
      simpa [form] using form_add a b (star (row z)) (t k)) (F := F) (V := V) (F' := F) (V' := V) (z := z) (z' := conj z)
    (by simp [act_mul, left (r z hz).1]) (by simp [act_mul, left (r z hz).2]) (by simp [act_mul, e])
    (by simp [act_mul, act_V r.rel hz e]) (xi pos)
  rw [← hig, r.higman, AddMonoidHom.mk'_apply, act_one] at this
  exact left_ne_zero_of_mul (this ▸ ne)

end Regular

open scoped ComplexOrder in
theorem pol_herm {ι : Type} [Fintype ι] [DecidableEq ι] {F V : Matrix ι ι ℤ} (r : Rel w F V) {n : ℕ} {η : Fin n → ℤ}
    (hη : ∀ z : ℂ, aeval z w.P = 0 →
      0 < ((∑ k, η k * z ^ k.val) * (casimir w z (conj z) z (conj z) * conj (aeval z w.j))).re) :
    Pol w F V (herm w F V Vᵀ Fᵀ * poly η F - (herm w F V Vᵀ Fᵀ * poly η F)ᵀ) := by
  have a := herm_adj r r.symm.transpose
  refine ⟨r, by simp, adj_poly η a.2 a.1 rfl r.commute.symm, fun z hz t ne e => ?_⟩
  have e' := act_V r hz e
  have := sides_eigen (w := w) (.mk' (form · t t) fun a b => form_add a b t t) (F := F) (V := V) (F' := Vᵀ) (V' := Fᵀ)
    (z := z) (z' := conj z) (fun x => by simp only [AddMonoidHom.mk'_apply, form_mul_left, e', form_smul_left, Complex.conj_conj])
    (fun x => by simp only [AddMonoidHom.mk'_apply, form_mul_left, e, form_smul_left])
    (fun x => by simp only [AddMonoidHom.mk'_apply, form_mul_right, e, form_smul_right])
    (fun x => by simp only [AddMonoidHom.mk'_apply, form_mul_right, e', form_smul_right]) 1
  rw [← herm, AddMonoidHom.mk'_apply] at this
  obtain ⟨re, im⟩ := Complex.pos_iff.1 (show 0 < form 1 t t by rw [form, act_one]; exact dotProduct_star_self_pos_iff.2 ne)
  rw [re_form_alt, form_mul_right, act_poly η e, form_smul_right, this, ← mul_assoc (∑ _, _)]
  have b := mul_pos (hη z hz) re
  rw [← mul_assoc] at b
  generalize (∑ k, η k * z ^ k.val) * casimir w z (conj z) z (conj z) = x at b
  rcases j_eq w hz with e | e <;>
    simp only [e, Complex.mul_re, Complex.mul_im, ← im, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, AddMonoidHom.mk'_apply] at b ⊢ <;> linarith

theorem intMat_scalar {ι O : Type} [Fintype ι] [DecidableEq ι] [Ring O] (u : Matrix ι ι ℤ) (d : O) :
    intMat O u * scalar ι d = scalar ι d * intMat O u := by
  ext; simp [Int.cast_comm]

theorem exists_mod (A : Type) [Ring A] (N : ℕ) :
    ∃ (Q : Type) (_ : Ring Q) (π : A →+* Q), ∀ a b, π a = π b ↔ ∃ y, a - b = N • y := by
  let J : TwoSidedIdeal A := .mk' {x | ∃ y, x = N • y} ⟨0, (smul_zero _).symm⟩
    (by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, (smul_add _ _ _).symm⟩)
    (by rintro _ ⟨a, rfl⟩; exact ⟨-a, (smul_neg _ _).symm⟩) (by rintro _ _ ⟨a, rfl⟩; exact ⟨_, mul_smul_comm _ _ _⟩)
    (by rintro _ _ ⟨a, rfl⟩; exact ⟨_, smul_mul_assoc _ _ _⟩)
  exact ⟨_, _, J.ringCon.mk', fun a b => J.ringCon.eq.trans ((J.rel_iff a b).trans (TwoSidedIdeal.mem_mk' ..))⟩

variable {ι O : Type} [Fintype ι] [DecidableEq ι] [Ring O]

theorem trace_of_entry {v : Matrix ι ι ℤ} {a b} (one : v a b = 1)
    {y : Matrix ι ι O} {d : O} (e : intMat O v * y * intMat O v = scalar ι d * intMat O v) :
    (intMat O (v * (single b a 1 * v)) * y).trace = d := by
  have cyc (y : Matrix ι ι O) : (intMat O v * y).trace = (y * intMat O v).trace := by
    simp only [trace, Matrix.diag, mul_apply, map_apply, Int.cast_comm]
    exact sum_comm
  rw [intMat_mul, intMat_mul, mul_assoc, cyc, mul_assoc _ (intMat O v), mul_assoc _ _ (intMat O v), e,
    show intMat O (single b a 1) = single b a 1 by ext; simp [single_apply]]
  simp [trace_single_mul, one]

variable {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O] {Ψ Ψ' u : Matrix ι ι ℤ} {Φ Φ' : O}

theorem av_eq_av_intMat : av ℓ w Ψ Ψ' Φ Φ' = av' w ℤ_[ℓ] (intMat O Ψ) (intMat O Ψ') (scalar ι Φ) (scalar ι Φ') := rfl

variable (ι O) in
theorem exists_cast : ∃ j : Matrix ι ι ℤ →+* Matrix ι ι O, ∀ u, intMat O u = j u := ⟨(Int.castRingHom O).mapMatrix, fun _ => rfl⟩

theorem exists_av_sub_eq_smul (r : Rel w Ψ Ψ') (hu : hig w Ψ Ψ' u = 1) (N : ℕ) {x : Matrix ι ι O} (root : IsRoot w Φ Φ')
    (s : ∃ y, intMat O Ψ * x - x * scalar ι Φ = N • y) (t : ∃ y, scalar ι Φ * x - x * intMat O Ψ = N • y) :
    ∃ y, av ℓ w Ψ Ψ' Φ Φ' (intMat O u * x * intMat O u) - x = N • y := by
  obtain ⟨Q, _, π, hπ⟩ := exists_mod (Matrix ι ι O) N
  obtain ⟨j, e⟩ := exists_cast ι O
  rw [← hπ] at s t ⊢
  rw [map_mul, map_mul] at s t
  simp only [av_eq_av_intMat, e] at s t ⊢
  exact av'_section ℤ_[ℓ] π (r.map j) ((Rel.of_isRoot root).map (scalar ι))
    (by simpa only [map_natCast] using root.unit.map (π.comp (scalar ι))) j.range ⟨Ψ, rfl⟩ ⟨Ψ', rfl⟩ ⟨u, rfl⟩
    (by rintro _ ⟨y, rfl⟩; simp only [← e, intMat_scalar, and_self]) (by rw [← map_hig_ringHom, hu, map_one]) s t

theorem trace_mul_av (pos : 0 < h) (r : Rel w Ψ Ψ') (x : IsXi h Ψ Ψ' u) {a b} (one : u a b = 1) (d : O) (root : IsRoot w Φ Φ') :
    (intMat O (u * (single b a 1 * u)) * av ℓ w Ψ Ψ' Φ Φ' (intMat O u * scalar ι d)).trace = d := by
  obtain ⟨j, e⟩ := exists_cast ι O
  have c := intMat_scalar (O := O) u
  apply trace_of_entry one
  simp only [av_eq_av_intMat, e] at c ⊢
  exact av'_entry ℤ_[ℓ] pos (r.map j) ((Rel.of_isRoot root).map (scalar ι)) (x.map j) (c _) (c _) (c _)

end WeilPolynomialFrames

open WeilPolynomialFrames Matrix Polynomial Finset in
open scoped ComplexConjugate in
theorem framesExist {h : ℕ} {c₀ : ℝ} (pos : 0 < h) (hc : 0 < c₀) : Nonempty (Frames h c₀) := by
  obtain ⟨F, V, r, m⟩ := exists_regular (c₀ := c₀) pos
  obtain ⟨η, tη, hη⟩ := exists_signs (h := h) hc (fun w z => casimir w z (conj z) z (conj z) * conj (aeval z w.j))
    fun w z => by simp only [map_mul, map_casimir, aeval_conj]
  have e : Eight (HomologyBasisIndex h) ≃ HomologyBasisIndex (8 * h) := Fintype.equivOfCardEq (by simp; ring)
  choose D eF eψ using fun w => (pol_herm (r w).rel fun z hz => hη w z hz
    (mul_ne_zero ((r w).different pos hz) (by rcases j_eq w hz with e | e <;> simp [e]))).deligne e
  have rel (w) : Rel w (D w).F (blkHom e ((F w)ᵀ, V w)) := eF w ▸ (r w).rel.blk e
  obtain ⟨u, hu⟩ : ∃ u, ∀ w, hig w (D w).F (blkHom e ((F w)ᵀ, V w)) u = 1 := ⟨blkHom e (-(xi pos)ᵀ, xi pos), fun w => by
    have := (r w).rel.hig_antiHom (.mk' transpose transpose_add) transpose_mul (xi pos)
    simp only [AddMonoidHom.mk'_apply] at this
    rw [eF, ← map_hig_ringHom, auxiliaryElement_prod, this, (r w).higman, transpose_one, Prod.mk_one_one, map_one]⟩
  obtain ⟨v, hv, a, b, one⟩ : ∃ v, (∀ w, IsXi h (D w).F (blkHom e ((F w)ᵀ, V w)) v) ∧ ∃ a b, v a b = 1 :=
    ⟨blkHom e (0, xi pos), fun w => eF w ▸ (((r w).isXi pos).prod _ _).map _, e (.inr (.inr ⟨0, pos⟩, 0)),
      e (.inr (.inl ⟨h - 1, by omega⟩, 0)), by simp [blkHom_apply, zarhinDiagonal, xi]⟩
  refine ⟨⟨D, fun w => blkHom e ((F w)ᵀ, V w), fun _ => ![u, u, v * (single b a 1 * v), v], pos, hc, fun w => (rel w).mul,
    fun {I w} mp => ?_, fun w z hz => ?_, fun {ℓ _ O _ _ w Φ Φ'} N x root s t => ?_, fun {ℓ _ O _ _ w Φ Φ'} d root => ?_⟩⟩
  · obtain ⟨mF, mV⟩ := m mp
    have dd {A B : I → Matrix (HomologyBasisIndex h) (HomologyBasisIndex h) ℤ} (a : HasModerateEntries A) (b : HasModerateEntries B) := modM_sum (s := range h) fun k =>
      modM_smul (tame_int (tame_coeff (h + k + 1)) mp) <|
        modM_sum (s := range (k + 1)) fun l => modM_mul (modM_pow a l) (modM_pow b (k - l))
    have mψ : HasModerateEntries fun i => (D (w i)).ψ := by
      simp only [eψ]
      refine modM_zarhinMatrix e (modM_poly mp tη ?_ mF)
      simp only [herm_eq]
      exact modM_sub (modM_mul (dd (modM_transpose mV) mF) mF) (modM_mul (modM_transpose mF) (dd (modM_transpose mF) mV))
    refine ⟨by simpa only [eF] using modM_blk e (modM_transpose mV) mF, modM_blk e (modM_transpose mF) mV, mψ, ?_,
      fun k => modM_const _⟩
    simpa only [Matrix.inv_def, (D _).principal, Ring.inverse_one, one_smul] using modM_adjugate mψ
  · obtain ⟨t, ne, k⟩ := (r w).eigen pos hz
    refine ⟨fun a => Sum.elim (fun a => t a.1) 0 (e.symm a), fun z => ne (funext fun a => by
      simpa using congrFun z (e (.inl (a, 0)))), funext fun a => ?_⟩
    change act (D w).F _ a = _
    obtain ⟨⟨a, l⟩ | a, rfl⟩ := e.surjective a <;> rw [act_apply, ← e.sum_comp, eF, Fintype.sum_sum_type]
    · simpa [-Fintype.sum_sum_type, blkHom_apply, zarhinDiagonal, Fintype.sum_prod_type, one_apply, act_apply] using congrFun k a
    · simp [blkHom_apply, zarhinDiagonal]
  · exact exists_av_sub_eq_smul (rel w) (hu w) N root s t
  · exact trace_mul_av pos (rel w) (hv w) one d root

end ShtukaTheory.Abelian.Order
