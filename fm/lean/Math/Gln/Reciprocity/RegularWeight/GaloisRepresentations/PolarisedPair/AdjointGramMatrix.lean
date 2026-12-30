import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizedPairs
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.Transvections
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity
namespace WitnessLinearAlgebra

def gram {F : Type} [Field F] {n m : ℕ} (a : Fin m → Matrix (Fin n) (Fin n) F) : Matrix (Fin m) (Fin m) F :=
  Matrix.of fun i j => (a i * a j).trace

def adjointGramMatrix₂ {F : Type} [Field F] {n m : ℕ} (a : Fin m → GL (Fin n) F) : Matrix (Fin m) (Fin m) F :=
  Matrix.of fun i j => (a i * a j).val.trace * (a i * a j)⁻¹.val.trace - 1

def BurnsideGramBasis : Prop := ∀ (F : Type) [Field F] [IsAlgClosed F] (n : ℕ) (S : Set (Matrix (Fin n) (Fin n) F)),
  1 ∈ S → (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) →
  (∀ V : Submodule F (Fin n → F), (∀ a ∈ S, ∀ v ∈ V, a *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) →
  ∃ a : Fin (n * n) → Matrix (Fin n) (Fin n) F, (∀ i, a i ∈ S) ∧ (gram a).det ≠ 0

def GramCasimirIdentity : Prop := ∀ (F : Type) [Field F] (n : ℕ) (a : Fin (n * n) → Matrix (Fin n) (Fin n) F),
  (gram a).det ≠ 0 → Submodule.span F (Set.range a) = ⊤ ∧
  ∀ X : Matrix (Fin n) (Fin n) F, X.det ≠ 0 →
    ∑ i, ∑ j, (gram a).adjugate i j * (a i * (X⁻¹ * (a j)ᵀ * X)).trace = (gram a).det * (X⁻¹ * Xᵀ).trace

def BurnsideAdjointTraceZero : Prop := ∀ (F : Type) [Field F] [IsAlgClosed F] [CharZero F] (n : ℕ) (S : Set (GL (Fin n) F)),
  1 ∈ S → (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) →
  (∀ W : Submodule F (Matrix (Fin n) (Fin n) F), (∀ X ∈ W, X.trace = 0) →
    (∀ g ∈ S, ∀ X ∈ W, g.val * X * g⁻¹.val ∈ W) → W = ⊥ ∨ ∀ X, X.trace = 0 → X ∈ W) →
  ∃ a : Fin ((n * n - 1) * (n * n - 1)) → GL (Fin n) F, (∀ i, a i ∈ S) ∧ (adjointGramMatrix₂ a).det ≠ 0

def AdGram : Prop := ∀ (F : Type) [Field F] [CharZero F] (n : ℕ) (a : Fin ((n * n - 1) * (n * n - 1)) → GL (Fin n) F),
  (adjointGramMatrix₂ a).det ≠ 0 → ∀ W : Submodule F (Matrix (Fin n) (Fin n) F), (∀ X ∈ W, X.trace = 0) →
    (∀ i, ∀ X ∈ W, (a i).val * X * (a i)⁻¹.val ∈ W) → W = ⊥ ∨ ∀ X, X.trace = 0 → X ∈ W

def PairEx : Prop := ∀ (p n : ℕ) [Fact p.Prime] (H : Subgroup G) (e : ℤ) (r : Rep n (Ol p)) (c : G),
  IsHom H r → c * c = 1 → (∀ g ∈ H, c * g * c ∈ H) →
  (∀ g ∈ H, eps p g ^ e * (gen r (c * g * c)).val.trace = (gen r g⁻¹).val.trace) →
  Spans (H : Set G) (gen r) →
  ∃ X : Matrix (Fin n) (Fin n) (Ql p), X.det ≠ 0 ∧ (Xᵀ = X ∨ Xᵀ = -X) ∧
    ∀ g ∈ H, eps p g ^ e • ((gen r g).valᵀ * X * (gen r (c * g * c)).val) = X

def PairMove : Prop := ∀ (p n : ℕ) [Fact p.Prime] (H : Subgroup G) (e : ℤ) (r : Rep n (Ol p)) (c c' : G)
  (X : Matrix (Fin n) (Fin n) (Ql p)),
  IsHom H r → c * c = 1 → c' * c' = 1 → c' * c ∈ H → eps p (c' * c) = 1 → (∀ g ∈ H, c * g * c ∈ H) →
  X.det ≠ 0 → Xᵀ = X → (∀ g ∈ H, eps p g ^ e • ((gen r g).valᵀ * X * (gen r (c * g * c)).val) = X) →
  ∃ X' : Matrix (Fin n) (Fin n) (Ql p), X'.det ≠ 0 ∧ X'ᵀ = X' ∧
    ∀ g ∈ H, eps p g ^ e • ((gen r g).valᵀ * X' * (gen r (c' * g * c')).val) = X'

end WitnessLinearAlgebra
end DeRhamReciprocity
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity
namespace GramTraceValuation

variable {p n : ℕ} [Fact p.Prime]

theorem exists_not_prime_pow_dvd (x : Ol p) (hx : x ≠ 0) : ∃ k : ℕ, ¬ (p : Ol p) ^ k ∣ x := by
  have h1 : ‖((p : Ol p) : Ql p)‖ < 1 := by
    have : ((p : Ol p) : Ql p) = algebraMap ℚ_[p] (Ql p) (p : ℚ_[p]) := by simp
    rw [this, norm_algebraMap']; exact Padic.norm_p_lt_one
  have h0 : 0 < ‖(x : Ql p)‖ := norm_pos_iff.2 fun h => hx (Subtype.ext h)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one h0 h1
  refine ⟨k, fun ⟨y, hy⟩ => ?_⟩
  have hy' : (x : Ql p) = ((p : Ol p) : Ql p) ^ k * (y : Ql p) := by rw [hy]; simp
  have hy1 : ‖(y : Ql p)‖ ≤ 1 := AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 y.2
  rw [hy', norm_mul, norm_pow] at hk
  have : ‖((p : Ol p) : Ql p)‖ ^ k * ‖(y : Ql p)‖ ≤ ‖((p : Ol p) : Ql p)‖ ^ k :=
    mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hy1
  linarith

theorem trG (r : Rep n (Ol p)) (g : G) :
    (gen r g).val.trace = algebraMap (Ol p) (Ql p) (r g).val.trace := by
  simp [gen, Matrix.trace, Matrix.GeneralLinearGroup.map]

theorem one_of {H : Subgroup G} {r : Rep n (Ol p)} (h : IsHom H r) : r 1 = 1 := by
  have := h 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)

theorem mul_of {H : Subgroup G} {r : Rep n (Ol p)} (h : IsHom H r) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    r (a * b) = r a * r b := h a ha b hb

theorem inv_of {H : Subgroup G} {r : Rep n (Ol p)} (h : IsHom H r) {a : G} (ha : a ∈ H) :
    r a⁻¹ = (r a)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← h _ (inv_mem ha) _ ha, inv_mul_cancel, one_of h]

theorem gen_mul {H : Subgroup G} {r : Rep n (Ol p)} (h : IsHom H r) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    gen r (a * b) = gen r a * gen r b := by
  simp only [gen, h a ha b hb, map_mul]

theorem gen_one {H : Subgroup G} {r : Rep n (Ol p)} (h : IsHom H r) : gen r 1 = 1 := by
  simp only [gen, one_of h, map_one]

theorem gen_inv {H : Subgroup G} {r : Rep n (Ol p)} (h : IsHom H r) {a : G} (ha : a ∈ H) :
    gen r a⁻¹ = (gen r a)⁻¹ := by
  simp only [gen, inv_of h ha, map_inv]

end GramTraceValuation
end DeRhamReciprocity
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity
namespace AdjointBigImageWitness
open WitnessLinearAlgebra GramTraceValuation

variable {p n : ℕ} [Fact p.Prime]

def adE (r : Rep n (Ol p)) (x : G) : Ol p := (r x).val.trace * (r x⁻¹).val.trace - 1

theorem adE_map {H : Subgroup G} {r : Rep n (Ol p)} (h : IsHom H r) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    algebraMap (Ol p) (Ql p) (adE r (a * b)) =
      (gen r a * gen r b).val.trace * (gen r a * gen r b)⁻¹.val.trace - 1 := by
  rw [← gen_mul h ha hb, ← gen_inv h (mul_mem ha hb), trG, trG]
  simp [adE]

theorem adE_eq {H : Subgroup G} {r : Rep n (Ol p)} (h : IsHom H r) {a b a' b' : G} (ha : a ∈ H) (hb : b ∈ H)
    (ha' : a' ∈ H) (hb' : b' ∈ H) (ea : r a = r a') (eb : r b = r b') : adE r (a * b) = adE r (a' * b') := by
  simp only [adE, inv_of h (mul_mem ha hb), inv_of h (mul_mem ha' hb'), mul_of h ha hb, mul_of h ha' hb', ea, eb]

open MvPolynomial in
theorem wBig (hA : BurnsideAdjointTraceZero) (hG : AdGram) : BigImageHasWitnesses := by
  intro hF p n _ K r hK hr hB
  obtain ⟨hn, N, hKN, hN, hAd, hSc⟩ := hB
  have hNK : Gal N ≤ Gal K := Gal_anti hKN
  have hrN : IsHom (Gal N) r := fun a ha b hb => hr.1 a (hNK ha) b (hNK hb)
  obtain ⟨a, haS, hdet⟩ := hA (Ql p) n {x | ∃ g ∈ Gal N, gen r g = x} ⟨1, one_mem _, gen_one hrN⟩
    (by rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩; exact ⟨g * g', mul_mem hg hg', gen_mul hrN hg hg'⟩)
    (fun W hW hi => hAd W hW fun g hg X hX => hi _ ⟨g, hg, rfl⟩ X hX)
  choose g hgN hga using haS
  obtain ⟨Y, hY, -, hL⟩ := hF p K Unit (fun _ => n) (fun _ => r) N hK (fun _ => hr) hN
  have hv0 : (Matrix.of fun i j => adE r (g i * g j)).det ≠ 0 := by
    intro h0
    apply hdet
    have := congrArg (algebraMap (Ol p) (Ql p)) h0
    rw [RingHom.map_det, map_zero] at this
    rw [← this]; congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, adjointGramMatrix₂]
    rw [adE_map hrN (hgN i) (hgN j), hga, hga]
  obtain ⟨k, hk⟩ := exists_not_prime_pow_dvd _ hv0
  refine ⟨k, Y, hY, fun L hKL hLd hD => ?_⟩
  have hLK : Gal L ≤ Gal K := Gal_anti hKL
  have lift := fun i => hL L hKL hLd.1.fd hD (g i) (hNK (hgN i))
  choose h hhL heps hhg hhr using lift
  have hhN : ∀ i, h i ∈ Gal N := fun i => by
    have := mul_mem (hgN i) (inv_mem (hhg i)); simpa using this
  let Q : MvPolynomial (Gal L) (Ol p) := (Matrix.of fun i j =>
    X (⟨h i * h j, mul_mem (hhL i) (hhL j)⟩ : Gal L) *
      X (⟨(h i * h j)⁻¹, inv_mem (mul_mem (hhL i) (hhL j))⟩ : Gal L) - 1).det
  have hQ : ∀ r' : Rep n (Ol p), MvPolynomial.eval (fun x : Gal L => (r' x).val.trace) Q =
      (Matrix.of fun i j => adE r' (h i * h j)).det := fun r' => by
    simp only [Q, RingHom.map_det]; congr 1; ext i j; simp [adE]
  refine ⟨Q, ?_, fun r' hr' hc hne => ?_⟩
  · rw [hQ r]
    convert hk using 3
    ext i j
    simp only [Matrix.of_apply]
    exact congrArg Subtype.val (adE_eq hr.1 (hLK (hhL i)) (hLK (hhL j)) (hNK (hgN i)) (hNK (hgN j)) (hhr i ()) (hhr j ()))
  · refine ⟨hn, L ⊔ N, le_sup_left, fd_sup hLd.1.fd hN, ?_, ?_⟩
    · intro W hW hi
      refine hG (Ql p) n (fun i => gen r' (h i)) ?_ W hW fun i X hX =>
        hi _ (mem_Gal_sup.2 ⟨hhL i, hhN i⟩) X hX
      intro h0; apply hne
      rw [hQ r']
      apply Subtype.ext
      have e1 := RingHom.map_det (algebraMap (Ol p) (Ql p)) (Matrix.of fun i j => adE r' (h i * h j))
      refine e1.trans ?_
      rw [ZeroMemClass.coe_zero, ← h0]; congr 1; ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, adjointGramMatrix₂]
      exact adE_map hr'.1 (hhL i) (hhL j)
    · intro x hx
      obtain ⟨hxL, hxN⟩ := mem_Gal_sup.1 hx
      obtain ⟨c, hc'⟩ := hSc x hxN
      exact ⟨c, (hc x hxL).trans hc'⟩

end AdjointBigImageWitness
end DeRhamReciprocity
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity
namespace ConjugationFrobeniusSchurSum
open WitnessLinearAlgebra GramTraceValuation

variable {p n : ℕ} [Fact p.Prime]

def IsComplexConjugationElement₂ (c : G) : Prop := ∃ φ : Qb →+* ℂ, ∀ z, φ (c z) = (starRingEnd ℂ) (φ z)

theorem eps_inv' (g : G) : eps p g⁻¹ = (eps p g)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← LocalLiftingRing.B.eps_mul, inv_mul_cancel, LocalLiftingRing.B.eps_one]

theorem epsPow (g : G) (m : ℤ) : ∃ u : Ol p, (u : Ql p) = eps p g ^ m := by
  have h1 : ‖eps p g‖ = 1 := by
    rw [eps, norm_algebraMap', PadicInt.padic_norm_e_of_padicInt, PadicInt.norm_units]
  exact ⟨⟨eps p g ^ m, AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 (by rw [norm_zpow, h1, one_zpow])⟩, rfl⟩

theorem complexConj_sq_eq_one {c : G} (hc : IsComplexConjugationElement₂ c) : c * c = 1 := PolarisedDeformation.hf.conj_sq hc

theorem complexConj_mem_gal_realSubfield₃ {L : Fld} (hL : PolarisedDeformation.Fd L) {c : G} (hc : IsComplexConjugationElement₂ c) : c ∈ Gal (PolarisedDeformation.kp L) := PolarisedDeformation.hf.tr_conj hL.1.tr hc

theorem complexConj_not_mem_gal₂ {L : Fld} (hL : PolarisedDeformation.Fd L) {c : G} (hc : IsComplexConjugationElement₂ c) : c ∉ Gal L := hL.1.cx c hc

theorem L_le {L : Fld} : Gal L ≤ Gal (PolarisedDeformation.kp L) := Gal_anti inf_le_left

theorem complexConj_mul_mul_mem_gal {L : Fld} (hL : PolarisedDeformation.Fd L) {c : G} (hc : IsComplexConjugationElement₂ c) {x : G} (hx : x ∈ Gal L) : c * x * c ∈ Gal L := by
  refine hL.1.two _ (mul_mem (complexConj_mem_gal_realSubfield₃ hL hc) (L_le hx)) _ (complexConj_mem_gal_realSubfield₃ hL hc) (fun h => complexConj_not_mem_gal₂ hL hc ?_) (complexConj_not_mem_gal₂ hL hc)
  have := mul_mem h (inv_mem hx); simpa using this

theorem complexConj_mul_complexConj_mem_gal₂ {L : Fld} (hL : PolarisedDeformation.Fd L) {c c' : G} (hc : IsComplexConjugationElement₂ c) (hc' : IsComplexConjugationElement₂ c') : c' * c ∈ Gal L :=
  hL.1.two _ (complexConj_mem_gal_realSubfield₃ hL hc') _ (complexConj_mem_gal_realSubfield₃ hL hc) (complexConj_not_mem_gal₂ hL hc') (complexConj_not_mem_gal₂ hL hc)

theorem eps_complexConj_mul_complexConj {c c' : G} (hc : IsComplexConjugationElement₂ c) (hc' : IsComplexConjugationElement₂ c') : eps p (c' * c) = 1 := by
  rw [LocalLiftingRing.B.eps_mul, AutomorphicRepresentationsGL.La.cyclotomic_complexConjugation hc, AutomorphicRepresentationsGL.La.cyclotomic_complexConjugation hc']; norm_num

theorem solveB {Z : GL (Fin n) (Ql p)} {X B : Matrix (Fin n) (Fin n) (Ql p)} {s : Ql p} (hs : s ≠ 0)
    (hX : X.det ≠ 0) (h : s • ((Z⁻¹).valᵀ * X * B) = X) : B = s⁻¹ • (X⁻¹ * Z.valᵀ * X) := by
  have hXi : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X (isUnit_iff_ne_zero.2 hX)
  have hZ : Z.valᵀ * (Z⁻¹).valᵀ = 1 := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  have h2 : (Z⁻¹).valᵀ * X * B = s⁻¹ • X := (eq_inv_smul_iff₀ hs).2 h
  calc B = X⁻¹ * Z.valᵀ * ((Z⁻¹).valᵀ * X * B) := by
        rw [show X⁻¹ * Z.valᵀ * ((Z⁻¹).valᵀ * X * B) = X⁻¹ * (Z.valᵀ * (Z⁻¹).valᵀ) * X * B by
          simp only [Matrix.mul_assoc], hZ, Matrix.mul_one, hXi, Matrix.one_mul]
    _ = s⁻¹ • (X⁻¹ * Z.valᵀ * X) := by rw [h2, Matrix.mul_smul, Matrix.mul_assoc]

theorem fsTerm {H : Subgroup G} {r : Rep n (Ol p)} (hr : IsHom H r) {c : G} (hst : ∀ g ∈ H, c * g * c ∈ H)
    {e : ℤ} {X : Matrix (Fin n) (Fin n) (Ql p)} (hX : X.det ≠ 0)
    (hP : ∀ g ∈ H, eps p g ^ e • ((gen r g).valᵀ * X * (gen r (c * g * c)).val) = X)
    {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    eps p b ^ (-e) * (gen r (a * (c * b⁻¹ * c))).val.trace =
      ((gen r a).val * (X⁻¹ * (gen r b).valᵀ * X)).trace := by
  have hb' := hst _ (inv_mem hb)
  have key := hP _ (inv_mem hb)
  rw [gen_inv hr hb] at key
  have hs : eps p b⁻¹ ^ e ≠ 0 := zpow_ne_zero _ (eps_ne _)
  rw [gen_mul hr ha hb', Units.val_mul, solveB hs hX key, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    ← mul_assoc, eps_inv', inv_zpow, inv_inv, ← zpow_add₀ (eps_ne _), neg_add_cancel, zpow_zero, one_mul]

end ConjugationFrobeniusSchurSum
end DeRhamReciprocity
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement MvPolynomial
open scoped Classical

noncomputable section
namespace DeRhamReciprocity
namespace TraceGramPolynomialEvaluation
open WitnessLinearAlgebra GramTraceValuation ConjugationFrobeniusSchurSum

variable {p n : ℕ} [Fact p.Prime]

def vr (L : Fld) (x : G) : MvPolynomial (Gal L) (Ol p) := if hx : x ∈ Gal L then X ⟨x, hx⟩ else 0

def gmP {m : ℕ} (L : Fld) (h : Fin m → G) : Matrix (Fin m) (Fin m) (MvPolynomial (Gal L) (Ol p)) :=
  Matrix.of fun i j => vr L (h i * h j)

def fsP {m : ℕ} (L : Fld) (h : Fin m → G) (c : G) (u : Fin m → Ol p) : MvPolynomial (Gal L) (Ol p) :=
  ∑ i, ∑ j, (gmP L h).adjugate i j * (C (u j) * vr L (h i * (c * (h j)⁻¹ * c)))

def gramWitnessPolynomial {m : ℕ} (n : ℕ) (L : Fld) (h : Fin m → G) (c : G) (u : Fin m → Ol p) : MvPolynomial (Gal L) (Ol p) :=
  (gmP L h).det * (fsP L h c u + (n : MvPolynomial (Gal L) (Ol p)) * (gmP L h).det)

theorem evQ {L : Fld} (r : Rep n (Ol p)) (hr : IsHom (Gal L) r) {h : Fin (n * n) → G} (hh : ∀ i, h i ∈ Gal L)
    {c : G} (hst : ∀ g ∈ Gal L, c * g * c ∈ Gal L) (u : Fin (n * n) → Ol p) :
    algebraMap (Ol p) (Ql p) (eval (fun x : Gal L => (r x).val.trace) (gramWitnessPolynomial n L h c u)) =
      (gram fun i => (gen r (h i)).val).det * (∑ i, ∑ j, (gram fun i => (gen r (h i)).val).adjugate i j *
        ((u j : Ql p) * (gen r (h i * (c * (h j)⁻¹ * c))).val.trace) +
        n * (gram fun i => (gen r (h i)).val).det) := by
  set φ : MvPolynomial (Gal L) (Ol p) →+* Ql p := (algebraMap (Ol p) (Ql p)).comp (eval fun x : Gal L => (r x).val.trace)
  have hv : ∀ x ∈ Gal L, φ (vr L x) = (gen r x).val.trace := fun x hx => by
    simp [φ, vr, hx, trG]
  have hM : φ.mapMatrix (gmP L h) = gram fun i => (gen r (h i)).val := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, gmP, Matrix.of_apply, gram]
    rw [hv _ (mul_mem (hh i) (hh j)), gen_mul hr (hh i) (hh j), Units.val_mul]
  show φ (gramWitnessPolynomial n L h c u) = _
  simp only [gramWitnessPolynomial, fsP, map_mul, map_add, map_sum, map_natCast, RingHom.map_det, hM]
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e1 : φ ((gmP L h).adjugate i j) = (gram fun i => (gen r (h i)).val).adjugate i j := by
    rw [← hM, ← RingHom.map_adjugate]; rfl
  rw [e1, hv _ (mul_mem (hh i) (hst _ (inv_mem (hh j))))]
  simp [φ]

end TraceGramPolynomialEvaluation
end DeRhamReciprocity
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement MvPolynomial

noncomputable section
namespace DeRhamReciprocity
namespace GramPolynomialValue
open WitnessLinearAlgebra GramTraceValuation ConjugationFrobeniusSchurSum TraceGramPolynomialEvaluation

variable {p n : ℕ} [Fact p.Prime]

theorem valQ (hC : GramCasimirIdentity) {L : Fld} (r : Rep n (Ol p)) (hr : IsHom (Gal L) r) {h : Fin (n * n) → G}
    (hh : ∀ i, h i ∈ Gal L) {c : G} (hst : ∀ g ∈ Gal L, c * g * c ∈ Gal L) {e : ℤ} (u : Fin (n * n) → Ol p)
    (hu : ∀ j, (u j : Ql p) = eps p (h j) ^ (-e)) {X : Matrix (Fin n) (Fin n) (Ql p)} (hX : X.det ≠ 0)
    (hP : ∀ g ∈ Gal L, eps p g ^ e • ((gen r g).valᵀ * X * (gen r (c * g * c)).val) = X)
    (hD : (gram fun i => (gen r (h i)).val).det ≠ 0) :
    algebraMap (Ol p) (Ql p) (eval (fun x : Gal L => (r x).val.trace) (gramWitnessPolynomial n L h c u)) =
      (gram fun i => (gen r (h i)).val).det * ((gram fun i => (gen r (h i)).val).det * (X⁻¹ * Xᵀ).trace +
        n * (gram fun i => (gen r (h i)).val).det) := by
  rw [evQ r hr hh hst u, ← (hC _ n _ hD).2 X hX]
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hu, fsTerm hr hst hX hP (hh i) (hh j)]

end GramPolynomialValue
end DeRhamReciprocity
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement MvPolynomial

noncomputable section
namespace DeRhamReciprocity
namespace PolarisationWitness
open WitnessLinearAlgebra GramTraceValuation ConjugationFrobeniusSchurSum TraceGramPolynomialEvaluation GramPolynomialValue

theorem wPol (hB : BurnsideGramBasis) (hC : GramCasimirIdentity) (hP : PairEx) (hM : PairMove) : PolarisationSignInherited := by
  intro hF p n _ K e r hn hK hr hI hS
  have hrK := hr.1
  obtain ⟨a, haS, hdet⟩ := hB (Ql p) n {x | ∃ g ∈ Gal K, (gen r g).val = x}
    ⟨1, one_mem _, by rw [gen_one hrK]; rfl⟩
    (by rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩
        exact ⟨g * g', mul_mem hg hg', by rw [gen_mul hrK hg hg']; rfl⟩)
    (fun V hV => hI V fun g hg v hv => hV _ ⟨g, hg, rfl⟩ v hv)
  choose g hgK hga using haS
  obtain ⟨Y, hY, -, hL⟩ := hF p K Unit (fun _ => n) (fun _ => r) K hK (fun _ => hr) hK.1.fd
  by_cases hcx : ∃ c : G, IsComplexConjugationElement₂ c
  swap
  · obtain ⟨k, hk⟩ := GramTraceValuation.exists_not_prime_pow_dvd (1 : Ol p) one_ne_zero
    exact ⟨k, Y, hY, fun L _ _ _ => ⟨1, by simpa using hk, fun r' _ _ _ _ c hc => absurd ⟨c, hc⟩ hcx⟩⟩
  obtain ⟨c₀, hc₀⟩ := hcx
  obtain ⟨J, hJs, hJd, hJ⟩ := hS c₀ hc₀
  have hJ' : ∀ x ∈ Gal K, eps p x ^ e • ((gen r x).valᵀ * J * (gen r (c₀ * x * c₀)).val) = J := fun x hx => by
    have := hJ x hx; rwa [show ((n : ℤ) - 1 - ((n : ℤ) - 1 - e)) = e by ring] at this
  choose u hu using fun j => epsPow (p := p) (g j) (-e)
  set dO : Ol p := (Matrix.of fun i j => (r (g i * g j)).val.trace).det with hdO
  have hd : algebraMap (Ol p) (Ql p) dO = (gram a).det := by
    rw [hdO, RingHom.map_det]; congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, gram]
    rw [← trG, gen_mul hrK (hgK i) (hgK j), Units.val_mul, hga, hga]
  have hv0 : dO * (dO * n + n * dO) ≠ 0 := by
    intro h0
    have := congrArg (algebraMap (Ol p) (Ql p)) h0
    rw [map_mul, map_add, map_mul, map_mul, map_natCast, hd, map_zero] at this
    have hn' : (n : Ql p) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have : (gram a).det * ((gram a).det * n * 2) = 0 := by rw [← this]; ring
    simp [hdet, hn'] at this
  obtain ⟨k, hk⟩ := GramTraceValuation.exists_not_prime_pow_dvd _ hv0
  refine ⟨k, Y, hY, fun L hKL hLd hD => ?_⟩
  have hLK : Gal L ≤ Gal K := Gal_anti hKL
  have lift := fun i => hL L hKL hLd.1.fd hD (g i) (hgK i)
  choose h hhL heps hhg hhr using lift
  have hst : ∀ x ∈ Gal L, c₀ * x * c₀ ∈ Gal L := fun x hx => complexConj_mul_mul_mem_gal hLd hc₀ hx
  have hu' : ∀ j, (u j : Ql p) = eps p (h j) ^ (-e) := fun j => by rw [hu, heps]
  refine ⟨gramWitnessPolynomial n L h c₀ u, ?_, fun r' hr' hc hne hT => ?_⟩
  · have hrL : IsHom (Gal L) r := fun x hx y hy => hrK x (hLK hx) y (hLK hy)
    have hA : (fun i => (gen r (h i)).val) = a := funext fun i => by rw [← hga]; simp [gen, hhr i ()]
    have hval := valQ hC r hrL hhL hst u hu' hJd (fun x hx => hJ' x (hLK hx)) (by rw [hA]; exact hdet)
    rw [hA, show Jᵀ = J from hJs, Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.2 hJd), Matrix.trace_one,
      Fintype.card_fin] at hval
    have he : eval (fun x : Gal L => (r x).val.trace) (gramWitnessPolynomial n L h c₀ u) = dO * (dO * n + n * dO) := by
      apply Subtype.ext
      refine hval.trans ?_
      show _ = algebraMap (Ol p) (Ql p) (dO * (dO * n + n * dO))
      rw [map_mul, map_add, map_mul, map_mul, map_natCast, hd]
    rw [he]; exact hk
  · have hr'L := hr'.1
    have hD' : (gram fun i => (gen r' (h i)).val).det ≠ 0 := by
      intro h0; apply hne
      have := evQ r' hr'L hhL hst u
      rw [h0, zero_mul] at this
      exact Subtype.ext this
    have hsp : Spans (Gal L : Set G) (gen r') := by
      refine eq_top_iff.2 ((hC _ n _ hD').1.symm.le.trans (Submodule.span_mono ?_))
      rintro _ ⟨i, rfl⟩; exact ⟨h i, hhL i, rfl⟩
    have hc0i : c₀⁻¹ = c₀ := inv_eq_of_mul_eq_one_right (complexConj_sq_eq_one hc₀)
    obtain ⟨X, hXd, hXs, hXP⟩ := hP p n (Gal L) e r' c₀ hr'L (complexConj_sq_eq_one hc₀) hst
      (fun x hx => by have := hT c₀ (complexConj_mem_gal_realSubfield₃ hLd hc₀) (complexConj_not_mem_gal₂ hLd hc₀) x hx; rwa [hc0i] at this) hsp
    have hsym : Xᵀ = X := by
      rcases hXs with hXs | hXs
      · exact hXs
      exfalso; apply hne
      have := valQ hC r' hr'L hhL hst u hu' hXd hXP hD'
      rw [hXs, Matrix.mul_neg, Matrix.nonsing_inv_mul X (isUnit_iff_ne_zero.2 hXd), Matrix.trace_neg,
        Matrix.trace_one, Fintype.card_fin] at this
      exact Subtype.ext (this.trans (by rw [show ((0 : Ol p) : Ql p) = 0 from rfl]; ring))
    intro c hc
    obtain ⟨X', hX'd, hX's, hX'P⟩ := hM p n (Gal L) e r' c₀ c X hr'L (complexConj_sq_eq_one hc₀) (complexConj_sq_eq_one hc)
      (complexConj_mul_complexConj_mem_gal₂ hLd hc₀ hc) (eps_complexConj_mul_complexConj hc₀ hc) hst hXd hsym hXP
    refine ⟨X', hX's, hX'd, fun x hx => ?_⟩
    rw [show ((n : ℤ) - 1 - ((n : ℤ) - 1 - e)) = e by ring]
    exact hX'P x hx

end PolarisationWitness
end DeRhamReciprocity
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity
namespace PairingTransport
open WitnessLinearAlgebra GramTraceValuation

theorem pairMove : PairMove := by
  intro p n _ H e r c c' X hr hc hc' hg he hst hXd hXs hXP
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  have hcc : ∀ y : G, c * (c * y) = y := fun y => by rw [← mul_assoc, hc, one_mul]
  have e1 : c * (c' * c) * c = (c' * c)⁻¹ := by
    rw [mul_inv_rev, ci, inv_eq_of_mul_eq_one_right hc']; simp only [mul_assoc, hc, mul_one]
  have e2 : ∀ x : G, c' * x * c' = (c' * c) * (c * x * c) * (c * (c' * c) * c) := fun x => by
    simp only [mul_assoc, hcc, hc, mul_one]
  have hB : ∀ x ∈ H, (gen r (c' * x * c')).val =
      (gen r (c' * c)).val * (gen r (c * x * c)).val * (gen r (c' * c))⁻¹.val := fun x hx => by
    rw [e2, gen_mul hr (mul_mem hg (hst x hx)) (hst _ hg), gen_mul hr hg (hst x hx), e1, gen_inv hr hg]
    simp only [Units.val_mul]
  have hRR : ∀ y : Matrix (Fin n) (Fin n) (Ql p), (gen r (c' * c))⁻¹.val * ((gen r (c' * c)).val * y) = y :=
    fun y => by rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  refine ⟨X * (gen r (c' * c))⁻¹.val, ?_, ?_, fun x hx => ?_⟩
  · rw [Matrix.det_mul]
    exact mul_ne_zero hXd ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)).ne_zero
  · have k0 := hXP _ hg
    rw [he, one_zpow, one_smul, e1, gen_inv hr hg] at k0
    calc (X * (gen r (c' * c))⁻¹.val)ᵀ = ((gen r (c' * c))⁻¹.val)ᵀ * X := by rw [Matrix.transpose_mul, hXs]
      _ = ((gen r (c' * c))⁻¹.val)ᵀ * ((gen r (c' * c)).valᵀ * X * (gen r (c' * c))⁻¹.val) := by rw [k0]
      _ = X * (gen r (c' * c))⁻¹.val := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel,
          Units.val_one, Matrix.transpose_one, Matrix.one_mul]
  · rw [hB x hx]
    have : (gen r x).valᵀ * (X * (gen r (c' * c))⁻¹.val) *
        ((gen r (c' * c)).val * (gen r (c * x * c)).val * (gen r (c' * c))⁻¹.val) =
        (gen r x).valᵀ * X * (gen r (c * x * c)).val * (gen r (c' * c))⁻¹.val := by
      simp only [Matrix.mul_assoc, hRR]
    rw [this, ← Matrix.smul_mul, hXP x hx]

end PairingTransport
end DeRhamReciprocity
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity
namespace PairingExistence
open WitnessLinearAlgebra GramTraceValuation TracePairingLinearExtension

theorem pairEx : PairEx := by
  intro p n _ H e r c hr hc hst htr hsp
  set ρ : G → Matrix (Fin n) (Fin n) (Ql p) := fun g => (gen r g).val with hρ
  have hcc : ∀ y : G, c * (c * y) = y := fun y => by rw [← mul_assoc, hc, one_mul]
  have hmul : ∀ {a b : G}, a ∈ H → b ∈ H → ρ (a * b) = ρ a * ρ b := fun ha hb => by
    simp only [ρ, gen_mul hr ha hb, Units.val_mul]
  have h1 : ρ 1 = 1 := by simp only [ρ, gen_one hr, Units.val_one]
  have hinv : ∀ {a : G}, a ∈ H → ρ a⁻¹ * ρ a = 1 := fun ha => by rw [← hmul (inv_mem ha) ha, inv_mul_cancel, h1]
  have hinv' : ∀ {a : G}, a ∈ H → ρ a * ρ a⁻¹ = 1 := fun ha => by rw [← hmul ha (inv_mem ha), mul_inv_cancel, h1]
  have ne : ∀ g : G, eps p g ≠ 0 := fun g => eps_ne g
  let σ : H → Matrix (Fin n) (Fin n) (Ql p) := fun s => ρ (c * s * c)
  let τ : H → Matrix (Fin n) (Fin n) (Ql p) := fun s => eps p s ^ (-e) • (ρ (s : G)⁻¹)ᵀ
  have hspH : Submodule.span (Ql p) (Set.range fun h : H => ρ h) = ⊤ := by
    rw [show (Set.range fun h : H => ρ h) = ρ '' (H : Set G) by ext x; simp]; exact hsp
  have d : EqualTraceSpanningFamilies.Dat H σ τ := by
    refine ⟨fun s t => ⟨s * t, ?_, ?_⟩, ⟨1, ?_, ?_⟩, fun s => ?_, ?_, ?_⟩
    · have : c * ((s : G) * t) * c = (c * s * c) * (c * t * c) := by simp only [mul_assoc, hcc]
      show ρ (c * ((s : G) * t) * c) = _
      rw [this, hmul (hst s s.2) (hst t t.2)]
    · show eps p ((s : G) * t) ^ (-e) • (ρ ((s : G) * t)⁻¹)ᵀ = τ s * τ t
      rw [mul_inv_rev, hmul (inv_mem t.2) (inv_mem s.2), Matrix.transpose_mul, LocalLiftingRing.B.eps_mul, mul_zpow,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    · show ρ (c * 1 * c) = 1; rw [mul_one, hc, h1]
    · show eps p 1 ^ (-e) • (ρ 1⁻¹)ᵀ = 1; rw [inv_one, h1, LocalLiftingRing.B.eps_one, one_zpow, one_smul, Matrix.transpose_one]
    · show (ρ (c * s * c)).trace = (eps p s ^ (-e) • (ρ (s : G)⁻¹)ᵀ).trace
      rw [Matrix.trace_smul, Matrix.trace_transpose, ← htr s s.2, smul_eq_mul, ← mul_assoc,
        ← zpow_add₀ (ne _), neg_add_cancel, zpow_zero, one_mul]
    · refine eq_top_iff.2 (hspH.symm.le.trans (Submodule.span_le.2 ?_))
      rintro _ ⟨g, rfl⟩
      refine Submodule.subset_span ⟨⟨c * g * c, hst g g.2⟩, ?_⟩
      show ρ (c * (c * g * c) * c) = ρ g
      simp only [mul_assoc, hcc, hc, mul_one]
    · have ht : ∀ B, Bᵀ ∈ Submodule.span (Ql p) (Set.range τ) := all_of hspH _ (by simp)
        (fun x y hx hy => by rw [Matrix.transpose_add]; exact add_mem hx hy)
        (fun a x hx => by rw [Matrix.transpose_smul]; exact Submodule.smul_mem _ _ hx)
        (fun h => by
          have : (ρ h)ᵀ = eps p (h : G)⁻¹ ^ e • τ ⟨(h : G)⁻¹, inv_mem h.2⟩ := by
            show _ = eps p (h : G)⁻¹ ^ e • eps p (h : G)⁻¹ ^ (-e) • (ρ (h : G)⁻¹⁻¹)ᵀ
            rw [inv_inv, smul_smul, ← zpow_add₀ (ne _), add_neg_cancel, zpow_zero, one_smul]
          rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      exact eq_top_iff.2 fun B _ => by simpa using ht Bᵀ
  obtain ⟨φ, hφ, hm, hφ1⟩ := EqualTraceSpanningFamilies.phi d
  obtain ⟨X, hXd, hXφ⟩ := InnerAutomorphismMatrix.inner φ hm hφ1
  have hXσ : ∀ s, X * σ s = τ s * X := fun s => by rw [hXφ, hφ]
  have toRel : ∀ Y : Matrix (Fin n) (Fin n) (Ql p), (∀ s, Y * σ s = τ s * Y) →
      ∀ g ∈ H, eps p g ^ e • ((gen r g).valᵀ * Y * (gen r (c * g * c)).val) = Y := fun Y hY g hg => by
    have := hY ⟨g, hg⟩
    change Y * ρ (c * g * c) = (eps p g ^ (-e) • (ρ g⁻¹)ᵀ) * Y at this
    change eps p g ^ e • ((ρ g)ᵀ * Y * ρ (c * g * c)) = Y
    rw [Matrix.mul_assoc, this, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
      hinv hg, Matrix.transpose_one, Matrix.one_mul, smul_smul, ← zpow_add₀ (ne _), add_neg_cancel, zpow_zero,
      one_smul]
  have ofRel : ∀ Y : Matrix (Fin n) (Fin n) (Ql p),
      (∀ g ∈ H, eps p g ^ e • ((gen r g).valᵀ * Y * (gen r (c * g * c)).val) = Y) → ∀ s, Y * σ s = τ s * Y := by
    intro Y hY s
    have h0 := (eq_inv_smul_iff₀ (zpow_ne_zero e (ne (s : G)))).2 (hY s s.2)
    change (ρ s)ᵀ * Y * ρ (c * s * c) = (eps p s ^ e)⁻¹ • Y at h0
    change Y * ρ (c * s * c) = (eps p s ^ (-e) • (ρ (s : G)⁻¹)ᵀ) * Y
    calc Y * ρ (c * s * c) = ((ρ (s : G)⁻¹)ᵀ * (ρ s)ᵀ) * Y * ρ (c * s * c) := by
          rw [← Matrix.transpose_mul, hinv' s.2, Matrix.transpose_one, Matrix.one_mul]
      _ = (ρ (s : G)⁻¹)ᵀ * ((ρ s)ᵀ * Y * ρ (c * s * c)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h0, Matrix.mul_smul, Matrix.smul_mul, zpow_neg]
  have hrel := toRel X hXσ
  have hrelT : ∀ g ∈ H, eps p g ^ e • ((gen r g).valᵀ * Xᵀ * (gen r (c * g * c)).val) = Xᵀ := fun g hg => by
    have h0 := congrArg Matrix.transpose (hrel _ (hst g hg))
    have e1 : c * (c * g * c) * c = g := by simp only [mul_assoc, hcc, hc, mul_one]
    have e2 : eps p (c * g * c) = eps p g := by
      rw [LocalLiftingRing.B.eps_mul, LocalLiftingRing.B.eps_mul, mul_comm (eps p c), mul_assoc, ← LocalLiftingRing.B.eps_mul, hc, LocalLiftingRing.B.eps_one, mul_one]
    rw [e1, e2, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Matrix.mul_assoc] at h0
    exact h0
  exact ⟨X, hXd, PairingSign.sign d.sps hXd hXσ (ofRel _ hrelT), hrel⟩

end PairingExistence
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace WitnessLinearAlgebra
namespace GramDeterminantSpan

variable {F : Type} [Field F] {n m : ℕ}

lemma gram_mulVec (a : Fin m → Matrix (Fin n) (Fin n) F) (c : Fin m → F) (i : Fin m) :
    (gram a *ᵥ c) i = (a i * ∑ j, c j • a j).trace := by
  simp [gram, Matrix.mulVec, dotProduct, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_smul, mul_comm]

lemma ortho (Y : Matrix (Fin n) (Fin n) F) (h : ∀ Z : Matrix (Fin n) (Fin n) F, (Z * Y).trace = 0) :
    Y = 0 := by
  ext i j
  have := h (Matrix.single j i 1)
  rw [Matrix.trace_mul_comm] at this
  simpa [Matrix.trace_mul_single] using this

lemma linearIndependent_of_det_gram_ne_zero₂ (a : Fin m → Matrix (Fin n) (Fin n) F) (h : (gram a).det ≠ 0) : LinearIndependent F a := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  apply h
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨c, fun e => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hne; exact hi (by simp [e])
  · funext i; rw [gram_mulVec, hc]; simp

lemma det_of_span (a : Fin m → Matrix (Fin n) (Fin n) F) (hl : LinearIndependent F a)
    (hs : Submodule.span F (Set.range a) = ⊤) : (gram a).det ≠ 0 := by
  intro h0
  obtain ⟨c, hc, hm⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hc
  have hY : ∑ j, c j • a j = 0 := by
    apply ortho
    intro Z
    have hZ : Z ∈ Submodule.span F (Set.range a) := hs ▸ Submodule.mem_top
    induction hZ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [← gram_mulVec, hm]; rfl
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul, Matrix.trace_add, hx, hy, add_zero]
    | smul t x _ hx => rw [Matrix.smul_mul, Matrix.trace_smul, hx, smul_zero]
  exact funext (Fintype.linearIndependent_iff.1 hl c hY)

lemma span_of_det (a : Fin (n * n) → Matrix (Fin n) (Fin n) F) (h : (gram a).det ≠ 0) :
    Submodule.span F (Set.range a) = ⊤ := by
  have hl := linearIndependent_of_det_gram_ne_zero₂ a h
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; exact Subsingleton.elim _ _
  · have : Nonempty (Fin (n * n)) := ⟨⟨0, Nat.mul_pos h0 h0⟩⟩
    apply hl.span_eq_top_of_card_eq_finrank
    simp [Module.finrank_matrix]

end GramDeterminantSpan
end WitnessLinearAlgebra
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace WitnessLinearAlgebra
namespace BurnsideDensity

variable {F : Type} [Field F] [IsAlgClosed F] {n : ℕ}

def Irred (S : Set (Matrix (Fin n) (Fin n) F)) : Prop :=
  ∀ V : Submodule F (Fin n → F), (∀ a ∈ S, ∀ v ∈ V, a *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤

lemma schur (hn : 0 < n) {S : Set (Matrix (Fin n) (Fin n) F)} (h : Irred S) (X : Matrix (Fin n) (Fin n) F)
    (e : ∀ s ∈ S, X * s = s * X) : ∃ μ : F, X = μ • 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' X)
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  refine ⟨μ, ?_⟩
  have hv1 : X *ᵥ v = μ • v := by simpa using hv.apply_eq_smul
  rcases h (LinearMap.ker (Matrix.toLin' (X - μ • 1))) (fun s hs w hw => by
      simp only [LinearMap.mem_ker, Matrix.toLin'_apply] at hw ⊢
      rw [Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, e s hs,
        show s * X - μ • s = s * (X - μ • 1) by rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one],
        ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]) with h0 | h0
  · exfalso
    apply hv.2
    have : v ∈ LinearMap.ker (Matrix.toLin' (X - μ • 1)) := by
      simp [hv1]
    rw [h0] at this; simpa using this
  · have := LinearMap.ker_eq_top.1 h0
    rw [← sub_eq_zero]
    exact Matrix.toLin'.injective (by rw [this, map_zero])

lemma dense (hn : 0 < n) {S : Set (Matrix (Fin n) (Fin n) F)} (h1 : 1 ∈ S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (h : Irred S) : Submodule.span F S = ⊤ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let A : Subalgebra F (Module.End F (Fin n → F)) := Algebra.adjoin F (Matrix.toLin' '' S)
  have hA : ∀ s ∈ S, Matrix.toLin' s ∈ A := fun s hs => Algebra.subset_adjoin ⟨s, hs, rfl⟩
  have : IsSimpleModule A (Fin n → F) := by
    refine (isSimpleModule_iff _ _).2 ⟨fun V => ?_⟩
    rcases h (V.restrictScalars F) (fun s hs v hv => V.smul_mem ⟨_, hA s hs⟩ hv) with h1 | h1
    · left; simpa using h1
    · right; simpa using h1
  have : Module.Finite (Module.End A (Fin n → F)) (Fin n → F) :=
    Module.Finite.of_restrictScalars_finite F _ _
  have key : ∀ f : Module.End F (Fin n → F), f ∈ A := fun f => by
    obtain ⟨s, hs⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := A) (M := Fin n → F)
      { toFun := f, map_add' := f.map_add, map_smul' := fun c v => by
          obtain ⟨a, ha⟩ := schur hn h (LinearMap.toMatrix' (c.restrictScalars F)) fun s hs => by
            apply Matrix.toLin'.injective
            rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
            exact LinearMap.ext fun v => c.map_smul ⟨_, hA s hs⟩ v
          have hc : ∀ v, c v = a • v := fun v => by
            have := congrArg (fun Z => Matrix.toLin' Z v) ha
            simpa using this
          simp [hc] }
    have : f = s := LinearMap.ext fun v => (LinearMap.congr_fun hs v).symm
    exact this ▸ s.2
  refine eq_top_iff.2 fun X _ => ?_
  have hmul : ∀ s ∈ S, ∀ Y ∈ Submodule.span F S, s * Y ∈ Submodule.span F S := fun s hs Y hY => by
    induction hY using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (hm s hs x hx)
    | zero => simp
    | add x y _ _ a b => rw [mul_add]; exact add_mem a b
    | smul a x _ b => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ b
  have h2 : ∀ f ∈ A, ∀ Y ∈ Submodule.span F S, LinearMap.toMatrix' f * Y ∈ Submodule.span F S :=
    fun f hf => by
    induction hf using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨s, hs, rfl⟩ := hx; simpa using hmul s hs
    | algebraMap a => intro Y hY; simpa [Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem _ a hY
    | add x y _ _ a b => intro Y hY; rw [map_add, add_mul]; exact add_mem (a Y hY) (b Y hY)
    | mul x y _ _ a b => intro Y hY; rw [LinearMap.toMatrix'_mul, mul_assoc]; exact a _ (b Y hY)
  simpa using h2 _ (key (Matrix.toLin' X)) 1 (Submodule.subset_span h1)

end BurnsideDensity
end WitnessLinearAlgebra
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace WitnessLinearAlgebra
namespace BasisOfSpanningMatrices

lemma basis_of_span {F : Type} [Field F] {n : ℕ} (S : Set (Matrix (Fin n) (Fin n) F))
    (hS : Submodule.span F S = ⊤) : ∃ a : Fin (n * n) → Matrix (Fin n) (Fin n) F, (∀ i, a i ∈ S) ∧
      LinearIndependent F a ∧ Submodule.span F (Set.range a) = ⊤ := by
  obtain ⟨b, hb, hsp, hli⟩ := exists_linearIndependent F S
  let B : Module.Basis b F (Matrix (Fin n) (Fin n) F) := Module.Basis.mk hli (by simp [hsp, hS])
  let e : Fin (n * n) ≃ b := finProdFinEquiv.symm.trans ((Matrix.stdBasis F (Fin n) (Fin n)).indexEquiv B)
  have ha : (fun i => (e i : Matrix (Fin n) (Fin n) F)) = B ∘ e := by
    funext i; simp [B]
  refine ⟨fun i => (e i : Matrix (Fin n) (Fin n) F), fun i => hb (e i).2, ?_, ?_⟩
  · rw [ha]; exact B.linearIndependent.comp _ e.injective
  · rw [ha, e.surjective.range_comp, B.span_eq]

end BasisOfSpanningMatrices

open BasisOfSpanningMatrices BurnsideDensity GramDeterminantSpan in
theorem burnsideGramBasis_holds : BurnsideGramBasis := by
  intro F _ _ n S h1 hm hirr
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    exact ⟨fun _ => 1, fun _ => h1, by simp [Matrix.det_isEmpty]⟩
  · obtain ⟨a, haS, hl, hs⟩ := basis_of_span S (dense h0 h1 hm hirr)
    exact ⟨a, haS, det_of_span a hl hs⟩

end WitnessLinearAlgebra
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace WitnessLinearAlgebra
namespace TraceCasimirIdentity

variable {F : Type} [Field F] {n : ℕ}

lemma expand (a : Fin (n * n) → Matrix (Fin n) (Fin n) F) (h : (gram a).det ≠ 0)
    (Y : Matrix (Fin n) (Fin n) F) :
    Y = ∑ i, ((gram a)⁻¹ *ᵥ fun j => (a j * Y).trace) i • a i := by
  have hs := GramDeterminantSpan.span_of_det a h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (hs ▸ Submodule.mem_top : Y ∈ _)
  have ht : (fun j => (a j * Y).trace) = gram a *ᵥ c := by
    funext j; rw [GramDeterminantSpan.gram_mulVec, hc]
  have hu : IsUnit (gram a).det := isUnit_iff_ne_zero.2 h
  rw [ht, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec, hc]

lemma casimir (a : Fin (n * n) → Matrix (Fin n) (Fin n) F) (h : (gram a).det ≠ 0)
    (M N : Matrix (Fin n) (Fin n) F) :
    ∑ i, ∑ j, (gram a)⁻¹ i j * ((M * a i).trace * (a j * N).trace) = (M * N).trace := by
  conv_rhs => rw [expand a h N]
  simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma sum_comm_pairs₂ {m k : ℕ} (f : Fin m → Fin m → Fin k → Fin k → F) :
    ∑ i, ∑ j, ∑ s, ∑ r, f i j s r = ∑ s, ∑ r, ∑ i, ∑ j, f i j s r := by
  calc ∑ i, ∑ j, ∑ s, ∑ r, f i j s r = ∑ x : Fin m × Fin m, ∑ y : Fin k × Fin k, f x.1 x.2 y.1 y.2 := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ y : Fin k × Fin k, ∑ x : Fin m × Fin m, f x.1 x.2 y.1 y.2 := Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type]

lemma trace_mul_transpose_eq_sum (B C : Matrix (Fin n) (Fin n) F) : (B * Cᵀ).trace = ∑ s, ∑ r, B s r * C s r := by
  simp [Matrix.trace, Matrix.mul_apply]

lemma sum_gram_inv_mul_trace_eq_trace_mul_transpose (a : Fin (n * n) → Matrix (Fin n) (Fin n) F) (h : (gram a).det ≠ 0)
    (Z X : Matrix (Fin n) (Fin n) F) :
    ∑ i, ∑ j, (gram a)⁻¹ i j * (a i * (Z * (a j)ᵀ * X)).trace = (Z * Xᵀ).trace := by
  have e1 : ∀ i j, (a i * (Z * (a j)ᵀ * X)).trace = ∑ s, ∑ r, (X * a i * Z) s r * a j s r := by
    intro i j
    rw [← trace_mul_transpose_eq_sum, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e2 : ∀ i s r, (X * a i * Z) s r = ((Z * Matrix.single r s 1 * X) * a i).trace := by
    intro i s r
    rw [show Z * Matrix.single r s 1 * X * a i = Z * (Matrix.single r s 1 * X * a i) by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm,
      show Matrix.single r s 1 * X * a i * Z = Matrix.single r s 1 * (X * a i * Z) by
        simp only [Matrix.mul_assoc], Matrix.trace_single_mul, one_smul]
  have e3 : ∀ j s r, a j s r = (a j * Matrix.single r s 1).trace := by
    intro j s r; rw [Matrix.trace_mul_single]; simp
  simp only [e1, Finset.mul_sum]
  rw [sum_comm_pairs₂]
  simp only [e2, e3]
  simp only [casimir a h]
  rw [trace_mul_transpose_eq_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.trace_mul_single]
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', ite_mul]

end TraceCasimirIdentity

open TraceCasimirIdentity in
theorem gramCasimirIdentity_holds : GramCasimirIdentity := by
  intro F _ n a h
  refine ⟨GramDeterminantSpan.span_of_det a h, fun X _ => ?_⟩
  have hadj : (gram a).adjugate = (gram a).det • (gram a)⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ h, one_smul]
  simp only [hadj, Matrix.smul_apply, smul_eq_mul, mul_assoc ((gram a).det), ← Finset.mul_sum]
  rw [sum_gram_inv_mul_trace_eq_trace_mul_transpose a h]

end WitnessLinearAlgebra
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace WitnessLinearAlgebra
namespace AdjointGramMatrix

variable {F : Type} [Field F]

lemma gram_ad {n N m : ℕ} (ad : GL (Fin n) F →* Matrix (Fin N) (Fin N) F)
    (htr : ∀ g : GL (Fin n) F, (ad g).trace = g.val.trace * g⁻¹.val.trace - 1) (a : Fin m → GL (Fin n) F) :
    gram (fun i => ad (a i)) = adjointGramMatrix₂ a := by
  ext i j
  simp only [gram, adjointGramMatrix₂, Matrix.of_apply]
  rw [← map_mul, htr]

lemma all_mats {N : ℕ} {m : ℕ} (b : Fin m → Matrix (Fin N) (Fin N) F)
    (hs : Submodule.span F (Set.range b) = ⊤) (V : Submodule F (Fin N → F))
    (hV : ∀ i, ∀ v ∈ V, b i *ᵥ v ∈ V) : V = ⊥ ∨ V = ⊤ := by
  have hall : ∀ M : Matrix (Fin N) (Fin N) F, ∀ v ∈ V, M *ᵥ v ∈ V := fun M => by
    have hM : M ∈ Submodule.span F (Set.range b) := hs ▸ Submodule.mem_top
    induction hM using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hV i
    | zero => intro v _; simp
    | add x y _ _ hx hy => intro v hv; rw [Matrix.add_mulVec]; exact add_mem (hx v hv) (hy v hv)
    | smul t x _ hx => intro v hv; rw [Matrix.smul_mulVec]; exact V.smul_mem t (hx v hv)
  by_cases h0 : V = ⊥
  · exact Or.inl h0
  · right
    obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
    refine eq_top_iff.2 fun w _ => ?_
    have := hall (Matrix.of fun i j => if j = k then w i / v k else 0) v hv
    convert this using 1
    funext i
    simp [Matrix.mulVec, dotProduct, div_mul_cancel₀ _ hk]

lemma conj_trace {n : ℕ} (g : GL (Fin n) F) (X : Matrix (Fin n) (Fin n) F) :
    (g.val * X * g⁻¹.val).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

end AdjointGramMatrix

open AdjointGramMatrix in
theorem burnsideAdjointTraceZero_of (hA : AdjointMatrixExistence.AdMat) : BurnsideAdjointTraceZero := by
  intro F _ _ _ n S h1 hm hirr
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    exact ⟨fun _ => 1, fun _ => h1, by simp [Matrix.det_isEmpty]⟩
  obtain ⟨ad, ψ, hinj, hsurj, heq, htr⟩ := hA F n h0
  let S' : Set (Matrix (Fin (n * n - 1)) (Fin (n * n - 1)) F) := ad '' S
  have irr' : ∀ V : Submodule F (Fin (n * n - 1) → F), (∀ b ∈ S', ∀ v ∈ V, b *ᵥ v ∈ V) →
      V = ⊥ ∨ V = ⊤ := by
    intro V hV
    let W : Submodule F (Matrix (Fin n) (Fin n) F) :=
      LinearMap.ker (Matrix.traceLinearMap (Fin n) F F) ⊓ V.comap ψ
    have memW : ∀ X, X ∈ W ↔ X.trace = 0 ∧ ψ X ∈ V := fun X => by
      simp [W]
    rcases hirr W (fun X hX => ((memW X).1 hX).1) (fun g hg X hX => by
        rw [memW] at hX ⊢
        refine ⟨by rw [conj_trace]; exact hX.1, ?_⟩
        rw [heq g X hX.1]
        exact hV _ ⟨g, hg, rfl⟩ _ hX.2) with hW | hW
    · left
      refine eq_bot_iff.2 fun v hv => ?_
      obtain ⟨X, hX0, rfl⟩ := hsurj v
      have : X ∈ W := (memW X).2 ⟨hX0, hv⟩
      rw [hW] at this
      rw [(Submodule.mem_bot F).1 this, map_zero]; exact Submodule.zero_mem _
    · right
      refine eq_top_iff.2 fun v _ => ?_
      obtain ⟨X, hX0, rfl⟩ := hsurj v
      exact ((memW X).1 (hW X hX0)).2
  obtain ⟨b, hb, hdet⟩ := WitnessLinearAlgebra.burnsideGramBasis_holds F (n * n - 1) S' ⟨1, h1, map_one ad⟩
    (by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact ⟨x * y, hm x hx y hy, map_mul ad x y⟩) irr'
  choose a ha hab using hb
  refine ⟨a, ha, ?_⟩
  rw [← gram_ad ad htr a]
  convert hdet using 3
  funext i; exact hab i

open AdjointGramMatrix in
theorem adGram_of (hA : AdjointMatrixExistence.AdMat) : AdGram := by
  intro F _ _ n a hdet W htrW hinv
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    left; exact Subsingleton.elim _ _
  obtain ⟨ad, ψ, hinj, hsurj, heq, htr⟩ := hA F n h0
  have hs := GramDeterminantSpan.span_of_det (fun i => ad (a i)) (by rw [gram_ad ad htr a]; exact hdet)
  rcases all_mats _ hs (W.map ψ) (fun i v hv => by
      obtain ⟨X, hX, rfl⟩ := hv
      rw [← heq (a i) X (htrW X hX)]
      exact ⟨_, hinv i X hX, rfl⟩) with hV | hV
  · left
    refine eq_bot_iff.2 fun X hX => ?_
    have : ψ X ∈ W.map ψ := ⟨X, hX, rfl⟩
    rw [hV] at this
    exact (Submodule.mem_bot F).2 (hinj X (htrW X hX) ((Submodule.mem_bot F).1 this))
  · right
    intro X hX
    have : ψ X ∈ W.map ψ := hV ▸ Submodule.mem_top
    obtain ⟨Y, hY, hXY⟩ := this
    have : X - Y = 0 := hinj _ (by rw [Matrix.trace_sub, hX, htrW Y hY, sub_zero])
      (by rw [map_sub, hXY, sub_self])
    rw [sub_eq_zero.1 this]; exact hY

end WitnessLinearAlgebra
end DeRhamReciprocity
end
end
section

end
