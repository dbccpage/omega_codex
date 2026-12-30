import Mathlib
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.GaloisLayerDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.IntegralPoints
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.UnramifiedCharacters
section

open Polynomial Matrix

noncomputable section
namespace FramedDeformation.TransvectionPolynomialPath

variable {n : Type} [Fintype n] [DecidableEq n] {F : Type} [Field F]

def Pth (x : F) (M : Matrix n n F) : Prop :=
  ∃ u v : Matrix n n F[X], u * v = 1 ∧ u.map (eval 0) = 1 ∧ u.map (eval x) = M

lemma Pth.mul {x : F} {A B : Matrix n n F} (hA : Pth x A) (hB : Pth x B) : Pth x (A * B) := by
  obtain ⟨u, v, h1, h2, h3⟩ := hA
  obtain ⟨u', v', h1', h2', h3'⟩ := hB
  refine ⟨u * u', v' * v, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc u' v' v, h1', Matrix.one_mul, h1]
  · rw [show (u * u').map (eval 0) = (evalRingHom 0).mapMatrix (u * u') from rfl, map_mul]
    exact (congrArg₂ (· * ·) h2 h2').trans (Matrix.one_mul 1)
  · rw [show (u * u').map (eval x) = (evalRingHom x).mapMatrix (u * u') from rfl, map_mul]
    exact congrArg₂ (· * ·) h3 h3'

lemma map_transvection {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (i j : n) (c : R) :
    (transvection i j c).map f = transvection i j (f c) := by
  ext r s
  simp only [transvection, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, single_apply]
  split_ifs <;> simp

lemma Pth.tr {x : F} (hx : x ≠ 0) {i j : n} (hij : i ≠ j) (c : F) : Pth x (transvection i j c) := by
  refine ⟨transvection i j (C (c / x) * X), transvection i j (-(C (c / x) * X)), ?_, ?_, ?_⟩
  · rw [transvection_mul_transvection_same (h := hij), add_neg_cancel, transvection_zero]
  · rw [show (transvection i j (C (c / x) * X)).map (eval 0) =
      (transvection i j (C (c / x) * X)).map (evalRingHom 0) from rfl, map_transvection]
    simp
  · rw [show (transvection i j (C (c / x) * X)).map (eval x) =
      (transvection i j (C (c / x) * X)).map (evalRingHom x) from rfl, map_transvection]
    simp only [coe_evalRingHom, eval_mul, eval_C, eval_X, div_mul_cancel₀ c hx]

lemma weyl {i j : n} (hij : i ≠ j) {b : F} (hb : b ≠ 0) :
    transvection i j b * transvection j i (-b⁻¹) * transvection i j b =
      1 + single i j b + single j i (-b⁻¹) - single i i 1 - single j j 1 := by
  simp only [transvection, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
    single_mul_single_same, single_mul_single_of_ne, ne_eq, hij, Ne.symm hij, not_false_eq_true,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  ext r s
  by_cases h1 : i = r <;> by_cases h2 : j = s <;> by_cases h3 : r = s <;> by_cases h4 : j = r <;>
    by_cases h5 : i = s <;> simp_all [Matrix.one_apply, single_apply]
  all_goals (try field_simp)
  all_goals (try ring)

lemma diag2 {i j : n} (hij : i ≠ j) {a : F} (ha : a ≠ 0) :
    diagonal (fun r => if r = i then a else if r = j then a⁻¹ else 1) =
      (transvection i j a * transvection j i (-a⁻¹) * transvection i j a) *
        (transvection i j (-1) * transvection j i (-(-1)⁻¹) * transvection i j (-1)) := by
  rw [weyl hij ha, weyl hij (by norm_num : (-1 : F) ≠ 0)]
  simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
    single_mul_single_same, single_mul_single_of_ne, ne_eq, hij, Ne.symm hij, not_false_eq_true,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, sub_zero, zero_sub]
  ext r s
  by_cases h1 : i = r <;> by_cases h2 : j = s <;> by_cases h3 : r = s <;> by_cases h4 : j = r <;>
    by_cases h5 : i = s <;> simp_all [Matrix.one_apply, single_apply, diagonal_apply, eq_comm]
  all_goals (try field_simp)
  all_goals (try ring)

lemma Pth.one (x : F) : Pth x (1 : Matrix n n F) := ⟨1, 1, by simp, by simp, by simp⟩

lemma Pth.dg2 {x : F} (hx : x ≠ 0) {i j : n} (hij : i ≠ j) {a : F} (ha : a ≠ 0) :
    Pth x (diagonal (fun r => if r = i then a else if r = j then a⁻¹ else 1)) := by
  rw [diag2 hij ha]
  have t := fun c => Pth.tr hx hij c
  have t' := fun c => Pth.tr hx (Ne.symm hij) c
  exact ((t _).mul (t' _) |>.mul (t _)).mul ((t _).mul (t' _) |>.mul (t _))

lemma det_diagonal_self_inv_eq_one {i j : n} (hij : i ≠ j) {a : F} (ha : a ≠ 0) :
    (diagonal (fun r => if r = i then a else if r = j then a⁻¹ else 1)).det = 1 := by
  rw [diag2 hij ha]
  simp [det_transvection_of_ne _ _ hij, det_transvection_of_ne _ _ (Ne.symm hij)]

lemma Pth.diag_aux {x : F} (hx : x ≠ 0) (i₀ : n) (s : Finset n) : ∀ f : n → F,
    (∀ r ∉ s, r ≠ i₀ → f r = 1) → (diagonal f).det = 1 → Pth x (diagonal f) := by
  induction s using Finset.induction_on with
  | empty =>
    intro f hf hd
    have e : f = 1 := by
      have h1 : f i₀ = 1 := by
        rw [det_diagonal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
          Finset.prod_eq_one (fun r hr => hf r (Finset.notMem_empty r) (Finset.ne_of_mem_erase hr)),
          mul_one] at hd
        exact hd
      funext r
      by_cases h : r = i₀
      · rw [h, h1]; rfl
      · exact hf r (Finset.notMem_empty r) h
    rw [e, show (1 : n → F) = fun _ => 1 from rfl, diagonal_one]; exact Pth.one x
  | insert a s ha ih =>
    intro f hf hd
    have f0 : ∀ r, f r ≠ 0 := fun r h0 => by
      rw [det_diagonal, Finset.prod_eq_zero (Finset.mem_univ r) h0] at hd; exact zero_ne_one hd
    by_cases hai : a = i₀
    · exact ih f (fun r hr hr0 => hf r (by simp [hr, show r ≠ a from hai ▸ hr0]) hr0) hd
    let h : n → F := fun r => if r = a then (f a)⁻¹ else if r = i₀ then (f a)⁻¹⁻¹ else 1
    let h' : n → F := fun r => if r = a then f a else if r = i₀ then (f a)⁻¹ else 1
    have dh := det_diagonal_self_inv_eq_one hai (inv_ne_zero (f0 a))
    have e : f = (f * h) * h' := by
      funext r
      by_cases h1 : r = a
      · subst h1; simp [h, h', f0 r]
      · by_cases h2 : r = i₀
        · simp only [Pi.mul_apply, h, h', if_neg h1, if_pos h2, inv_inv, mul_assoc,
            mul_inv_cancel₀ (f0 a), mul_one]
        · simp [h, h', h1, h2]
    rw [e, show diagonal (f * h * h') = diagonal (f * h) * diagonal h' from
      (diagonal_mul_diagonal _ _).symm]
    refine Pth.mul (ih (f * h) (fun r hr hr0 => ?_) ?_) (Pth.dg2 hx hai (f0 a))
    · by_cases h1 : r = a
      · subst h1; simp [h, f0 r]
      · simp [h, h1, hr0, hf r (by simp [h1, hr]) hr0]
    · rw [show diagonal (f * h) = diagonal f * diagonal h from (diagonal_mul_diagonal _ _).symm,
        det_mul, hd, one_mul]
      exact dh

lemma Pth.diag {x : F} (hx : x ≠ 0) (f : n → F) (hd : (diagonal f).det = 1) : Pth x (diagonal f) := by
  by_cases hn : Nonempty n
  · obtain ⟨i₀⟩ := hn
    exact Pth.diag_aux hx i₀ Finset.univ f (fun r hr => absurd (Finset.mem_univ r) hr) hd
  · have : IsEmpty n := not_nonempty_iff.1 hn
    rw [Subsingleton.elim (diagonal f) 1]; exact Pth.one x

theorem Pth.sl {x : F} (hx : x ≠ 0) (M : Matrix n n F) (hM : M.det = 1) : Pth x M :=
  diagonal_transvection_induction (Pth x) M (fun D hD => Pth.diag hx D (hD.trans hM))
    (fun t => Pth.tr hx t.hij t.c) (fun _ _ hA hB => hA.mul hB)

end FramedDeformation.TransvectionPolynomialPath
end
end
section

open Polynomial AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.ElementaryPathBound

variable {l : ℕ} [Fact l.Prime]

lemma exists_prime_pow_mul_mem_integers (E : Cf l) (c : E) : ∃ e₀ : ℕ, ∀ e ≥ e₀, (l : Ql l) ^ e * (c : Ql l) ∈ OE E := by
  have h1 : (0 : ℝ) < (‖(c : Ql l)‖ + 1)⁻¹ := by positivity
  obtain ⟨e₀, he₀⟩ := exists_pow_lt_of_lt_one h1 (norm_l (l := l))
  refine ⟨e₀, fun e he => mem_coefficientRing_iff.2 ⟨mul_mem (pow_mem (natCast_mem E l) e) c.2, ?_⟩⟩
  have a1 : ‖(l : Ql l)‖ ^ e ≤ ‖(l : Ql l)‖ ^ e₀ :=
    pow_le_pow_of_le_one (norm_nonneg _) norm_l.le he
  rw [norm_mul, norm_pow]
  calc ‖(l : Ql l)‖ ^ e * ‖(c : Ql l)‖ ≤ (‖(c : Ql l)‖ + 1)⁻¹ * (‖(c : Ql l)‖ + 1) := by
        gcongr
        · exact (a1.trans he₀.le)
        · linarith
    _ = 1 := inv_mul_cancel₀ (by positivity)

lemma bound (E : Cf l) (S : Finset E) : ∃ e : ℕ, ∀ c ∈ S, (l : Ql l) ^ e * (c : Ql l) ∈ OE E := by
  choose f hf using exists_prime_pow_mul_mem_integers E
  exact ⟨S.sup f, fun c hc => hf c _ (Finset.le_sup hc)⟩

lemma bound_poly {m : ℕ} (E : Cf l) (u v : Matrix (Fin m) (Fin m) E[X]) : ∃ e : ℕ, ∀ i j n,
    (l : Ql l) ^ e * (((u i j).coeff n : E) : Ql l) ∈ OE E ∧
    (l : Ql l) ^ e * (((v i j).coeff n : E) : Ql l) ∈ OE E := by
  classical
  let S : Finset E := Finset.univ.biUnion fun p : Fin m × Fin m =>
    ((u p.1 p.2).support.image (u p.1 p.2).coeff) ∪ ((v p.1 p.2).support.image (v p.1 p.2).coeff)
  obtain ⟨e, he⟩ := bound E S
  have key : ∀ (p : E[X]) (n : ℕ), (∀ k ∈ p.support, p.coeff k ∈ S) →
      (l : Ql l) ^ e * ((p.coeff n : E) : Ql l) ∈ OE E := fun p n hp => by
    by_cases h : n ∈ p.support
    · exact he _ (hp n h)
    · rw [notMem_support_iff.1 h]; simpa using (OE E).zero_mem
  refine ⟨e, fun i j n => ⟨key _ n fun k hk => ?_, key _ n fun k hk => ?_⟩⟩
  · exact Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_univ _,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk)⟩
  · exact Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk)⟩

lemma eval_map_coe (E : Cf l) (p : E[X]) (y : E) :
    (p.map (algebraMap E (Ql l))).eval (y : Ql l) = ((p.eval y : E) : Ql l) := by
  rw [eval_map, show (y : Ql l) = algebraMap E (Ql l) y from rfl, eval₂_at_apply]; rfl

theorem elemPath : FramedDeformation.T.ElemPath := by
  intro l _ m E x g hx hxE hg hdet
  let gE : Matrix (Fin m) (Fin m) E := fun i j => ⟨g i j, hg i j⟩
  have hmap : (algebraMap E (Ql l)).mapMatrix gE = g := by ext; rfl
  have hdE : gE.det = 1 := by
    apply (algebraMap E (Ql l)).injective
    rw [RingHom.map_det, hmap, hdet, map_one]
  have hx0 : (⟨x, hxE⟩ : E) ≠ 0 := fun h => hx (congrArg Subtype.val h)
  obtain ⟨u, v, huv, h0, h1⟩ := FramedDeformation.TransvectionPolynomialPath.Pth.sl hx0 gE hdE
  let φ : E[X] →+* (Ql l)[X] := Polynomial.mapRingHom (algebraMap E (Ql l))
  obtain ⟨e, he⟩ := bound_poly E u v
  refine ⟨e, φ.mapMatrix u, φ.mapMatrix v, ?_, ?_, ?_, fun i j n => ?_⟩
  · rw [← map_mul, huv, map_one]
  · ext i j
    have := congrFun (congrFun h0 i) j
    simp only [Matrix.map_apply] at this
    simp only [Matrix.map_apply, RingHom.mapMatrix_apply, φ, coe_mapRingHom]
    have e0 := eval_map_coe E (u i j) 0
    simp only [ZeroMemClass.coe_zero] at e0
    rw [e0, this]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · ext i j
    have := congrFun (congrFun h1 i) j
    simp only [Matrix.map_apply] at this
    simp only [Matrix.map_apply, RingHom.mapMatrix_apply, φ, coe_mapRingHom]
    rw [show x = ((⟨x, hxE⟩ : E) : Ql l) from rfl, eval_map_coe, this]
  · simp only [Matrix.map_apply, RingHom.mapMatrix_apply, φ, coe_mapRingHom, coeff_map]
    exact he i j n

end FramedDeformation.ElementaryPathBound
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.LinearPathStatements

def Near {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι] (𝔞 : Ideal A) (X : Matrix ι ι A) : Prop :=
  ∀ i j, (X - 1) i j ∈ 𝔞

namespace T
def Pow : Prop := ∀ (A : Type) [CommRing A] (m l : ℕ) (𝔪 : Ideal A) (X : Matrix (Fin m) (Fin m) A),
  l.Prime → (l : A) ∈ 𝔪 → Near 𝔪 X → ∀ K a b : ℕ, a ≡ b [MOD l ^ K] →
    ∀ i j, (X ^ a - X ^ b) i j ∈ 𝔪 ^ (K + 1)
def Ext : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (E : Cf l) (k : Fld) (P : Ideal Zb) (B : CompleteNoetherianLocalAlgebra E) (φ : G)
  (r : G → Matrix (Fin m) (Fin m) B.R) (Φ : Matrix (Fin m) (Fin m) B.R) (𝔞 : Ideal B.R),
  FiniteDimensional ℚ k → P.IsMaximal → IsFrob k P φ → 𝔞 ≤ maximalIdeal B.R →
  IsHom (AutomorphyLiftingStatement.loc k P) r → r 1 = 1 → OneMod (AutomorphyLiftingStatement.loc k P) 𝔞 r → Near 𝔞 Φ →
  (∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ OneMod (AutomorphyLiftingStatement.loc k P ⊓ Gal N) (maximalIdeal B.R ^ K) r) →
  (∀ s ∈ Ine P ⊓ Gal k, Φ * r s = r (φ * s * φ⁻¹) * Φ) →
  ∃ σ : G → Matrix (Fin m) (Fin m) B.R, IsHom (AutomorphyLiftingStatement.loc k P) σ ∧ σ 1 = 1 ∧ OneMod (AutomorphyLiftingStatement.loc k P) 𝔞 σ ∧
    (∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ OneMod (AutomorphyLiftingStatement.loc k P ⊓ Gal N) (maximalIdeal B.R ^ K) σ) ∧
    (∀ s ∈ Ine P ⊓ Gal k, σ s = r s) ∧ σ φ = Φ
def Uniq : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (E : Cf l) (k : Fld) (P : Ideal Zb) (φ : G)
  (τ τ' : G → Matrix (Fin m) (Fin m) (OE E)), FiniteDimensional ℚ k → P.IsMaximal → IsFrob k P φ →
  IsHom (AutomorphyLiftingStatement.loc k P) τ → IsHom (AutomorphyLiftingStatement.loc k P) τ' → τ φ = τ' φ → (∀ s ∈ Ine P ⊓ Gal k, τ s = τ' s) →
  (∀ ε > (0 : ℝ), ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ AutomorphyLiftingStatement.loc k P, g ∈ Gal N → ∀ i j,
    ‖((τ g - 1) i j : Ql l)‖ ≤ ε) →
  (∀ ε > (0 : ℝ), ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ AutomorphyLiftingStatement.loc k P, g ∈ Gal N → ∀ i j,
    ‖((τ' g - 1) i j : Ql l)‖ ≤ ε) →
  ∀ g ∈ AutomorphyLiftingStatement.loc k P, τ g = τ' g
def PtCont : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (B : CompleteNoetherianLocalAlgebra E) (b : OPt B), FiniteDimensional ℚ_[l] E →
  ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ r ∈ maximalIdeal B.R ^ K, ‖((b r : OE E) : Ql l)‖ ≤ ε
end T
end FramedDeformation.LinearPathStatements
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.LinearPathProof

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

lemma mem_a (B : CompleteNoetherianLocalAlgebra E) {z x : OE E} (hx : ‖(x : Ql l)‖ < 1) {o : OE E}
    (ho : o ∈ Ideal.span {z * x}) :
    algebraMap _ B.R o ∈ Ideal.span {algebraMap _ B.R z} ⊓ maximalIdeal B.R := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ho
  refine ⟨Ideal.mem_span_singleton'.2 ⟨algebraMap _ B.R (c * x), by rw [← map_mul]; ring_nf⟩, ?_⟩
  refine B.lam _ ?_
  have := nle c; have := nle z
  calc ‖((c * (z * x) : OE E) : Ql l)‖ = ‖(c : Ql l)‖ * (‖(z : Ql l)‖ * ‖(x : Ql l)‖) := by
        simp [norm_mul]
    _ ≤ 1 * (1 * ‖(x : Ql l)‖) := by gcongr
    _ < 1 := by simpa using hx

lemma mem_pow (B : CompleteNoetherianLocalAlgebra E) (K : ℕ) {o : OE E} (ho : ‖(o : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ K) :
    algebraMap _ B.R o ∈ maximalIdeal B.R ^ K := by
  have h0 : (((l : OE E) ^ K : OE E) : Ql l) ≠ 0 := by simpa using pow_ne_zero K l_ne
  obtain ⟨c, rfl⟩ := dvd_of_norm h0 (by simpa using ho)
  rw [map_mul, map_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (B.lam _ norm_natCast_coefficientRing_lt_one) K)

lemma mapMatrix_sub_one {A C : Type} [CommRing A] [CommRing C] (f : A →+* C) {m : ℕ}
    (M : Matrix (Fin m) (Fin m) A) (i j : Fin m) : (f.mapMatrix M - 1) i j = f ((M - 1) i j) := by
  rw [← map_one f.mapMatrix, ← map_sub]; rfl

theorem linPath_of (hE : LinearPathStatements.T.Ext) (hU : LinearPathStatements.T.Uniq) (hC : LinearPathStatements.T.PtCont) : FramedDeformation.T.LinPath := by
  intro l _ m E k P B t x z ρ ρ' hEf hk hP hx1 hx0 ht hσ hI
  obtain ⟨hρ, hρ1, hρm, hρc⟩ := hσ ρ (by simp)
  obtain ⟨hρ', hρ'1, hρ'm, hρ'c⟩ := hσ ρ' (by simp)
  have := hk
  have := CharactersWithLocalConditions.nf k
  have := hP
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob k P
  have hφl : φ ∈ AutomorphyLiftingStatement.loc k P := LocalLiftingRing.B.frob_loc hk hP hφ
  let f : OE E →+* B.R := algebraMap _ B.R
  let r : G → Matrix (Fin m) (Fin m) B.R := fun g => f.mapMatrix (ρ g)
  have hw : ∀ i j, ∃ w : OE E, w * (z * x) = (ρ φ - ρ' φ) i j := fun i j => by
    refine Ideal.mem_span_singleton'.1 ?_
    have := sub_mem (hρm φ hφl i j) (hρ'm φ hφl i j)
    simpa [Matrix.sub_apply] using this
  choose w hw using hw
  let W : Matrix (Fin m) (Fin m) (OE E) := fun i j => w i j * z
  have hW : ρ φ - ρ' φ = x • W := by
    refine Matrix.ext fun i j => ?_
    rw [← hw i j]; show w i j * (z * x) = x * (w i j * z); ring
  let Φ := f.mapMatrix (ρ' φ) + t • f.mapMatrix W
  let 𝔞 := Ideal.span {f z} ⊓ maximalIdeal B.R
  have rel : ∀ s ∈ Ine P ⊓ Gal k, Φ * r s = r (φ * s * φ⁻¹) * Φ := fun s hs => by
    have hs' : φ * s * φ⁻¹ ∈ Ine P ⊓ Gal k :=
      ⟨LocalLiftingRing.B.conj_mem_inertia₅ hφl.1 hs.1, (Gal k).mul_mem ((Gal k).mul_mem hφ.1 hs.2) ((Gal k).inv_mem hφ.1)⟩
    have hsl : s ∈ AutomorphyLiftingStatement.loc k P := LocalLiftingRing.B.mem_loc_of_mem_inertia hs
    have hsl' : φ * s * φ⁻¹ ∈ AutomorphyLiftingStatement.loc k P := LocalLiftingRing.B.mem_loc_of_mem_inertia hs'
    have c1 : ρ φ * ρ s = ρ (φ * s * φ⁻¹) * ρ φ := by
      rw [← hρ _ hφl _ hsl, ← hρ _ hsl' _ hφl]; congr 1; group
    have c2 : ρ' φ * ρ' s = ρ' (φ * s * φ⁻¹) * ρ' φ := by
      rw [← hρ' _ hφl _ hsl, ← hρ' _ hsl' _ hφl]; congr 1; group
    rw [← hI s hs, ← hI _ hs'] at c2
    have c3 : x • (W * ρ s) = x • (ρ (φ * s * φ⁻¹) * W) := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hW, Matrix.sub_mul, Matrix.mul_sub, c1, c2]
    have c4 : W * ρ s = ρ (φ * s * φ⁻¹) * W := smul_right_injective _ hx0 c3
    simp only [Φ, r, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, ← map_mul,
      c4, ← c2]
  have hrh : IsHom (AutomorphyLiftingStatement.loc k P) r := fun a ha b hb => by simp only [r, hρ a ha b hb, map_mul]
  have hr1 : r 1 = 1 := by simp only [r, hρ1, map_one]
  have hrA : OneMod (AutomorphyLiftingStatement.loc k P) 𝔞 r := fun g hg i j => by
    rw [mapMatrix_sub_one]; exact mem_a B hx1 (hρm g hg i j)
  have hΦA : LinearPathStatements.Near 𝔞 Φ := fun i j => by
    have e : (Φ - 1) i j = (f.mapMatrix (ρ' φ) - 1) i j + t * f (W i j) := by
      simp [Φ, Matrix.add_apply, Matrix.sub_apply, add_sub_right_comm]
    rw [e, mapMatrix_sub_one]
    refine add_mem (mem_a B hx1 (hρ'm φ hφl i j)) ⟨?_, Ideal.mul_mem_right _ _ ht⟩
    exact Ideal.mem_span_singleton'.2 ⟨t * f (w i j), by simp only [W, map_mul]; ring⟩
  have hrc : ∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧
      OneMod (AutomorphyLiftingStatement.loc k P ⊓ Gal N) (maximalIdeal B.R ^ K) r := fun K => by
    obtain ⟨N, hN, h⟩ := hρc (‖(l : Ql l)‖ ^ K) (pow_pos (norm_pos_iff.2 l_ne) K)
    exact ⟨N, hN, fun g hg i j => by
      rw [mapMatrix_sub_one]; exact mem_pow B K (h g hg.1 hg.2 i j)⟩
  obtain ⟨σ, hσh, hσ1, hσA, hσc, hσI, hσφ⟩ :=
    hE l m E k P B φ r Φ 𝔞 hk hP hφ inf_le_right hrh hr1 hrA hΦA hrc rel
  refine ⟨σ, hσh, hσ1, hσA, hσc, fun b => ?_⟩
  have bf : ∀ o : OE E, b (f o) = o := fun o => b.commutes o
  let τ : G → Matrix (Fin m) (Fin m) (OE E) := fun g => (σ g).map b
  have hτ : IsHom (AutomorphyLiftingStatement.loc k P) τ := fun a ha c hc => by
    simp only [τ, hσh a ha c hc]; exact Matrix.map_mul
  have hτc : ∀ ε > (0 : ℝ), ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ AutomorphyLiftingStatement.loc k P, g ∈ Gal N →
      ∀ i j, ‖((τ g - 1) i j : Ql l)‖ ≤ ε := fun ε he => by
    obtain ⟨K, hK⟩ := hC l E B b hEf ε he
    obtain ⟨N, hN, h⟩ := hσc K
    refine ⟨N, hN, fun g hg hgN i j => ?_⟩
    have e : (τ g - 1) i j = b ((σ g - 1) i j) := by
      have := mapMatrix_sub_one (b : B.R →+* OE E) (σ g) i j
      simpa [τ, RingHom.mapMatrix_apply] using this
    rw [e]; exact hK _ (h g ⟨hg, hgN⟩ i j)
  have hτI : ∀ s ∈ Ine P ⊓ Gal k, τ s = ρ s := fun s hs => by
    simp only [τ, hσI s hs, r, RingHom.mapMatrix_apply, Matrix.map_map]
    exact Matrix.ext fun i j => bf _
  have hτφ : τ φ = ρ' φ + b t • W := by
    simp only [τ, hσφ, Φ]
    refine Matrix.ext fun i j => ?_
    simp [Matrix.map_apply, RingHom.mapMatrix_apply, bf]
  refine ⟨fun hb g hg => hU l m E k P φ τ ρ' hk hP hφ hτ hρ' ?_ (fun s hs => (hτI s hs).trans (hI s hs))
    hτc hρ'c g hg, fun hb g hg => hU l m E k P φ τ ρ hk hP hφ hτ hρ ?_ hτI hτc hρc g hg⟩
  · rw [hτφ, hb, zero_smul, add_zero]
  · rw [hτφ, hb, ← hW, add_sub_cancel]

end FramedDeformation.LinearPathProof
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.LinearPathUniqueness

lemma norm_le_one {l : ℕ} [Fact l.Prime] {E : Cf l} (o : OE E) : ‖(o : Ql l)‖ ≤ 1 :=
  AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 (Subring.mem_inf.1 o.2).2

lemma entry_bound {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} (M D : Matrix (Fin m) (Fin m) (OE E))
    (δ : ℝ) (hD : ∀ i j, ‖(D i j : Ql l)‖ ≤ δ) (i j : Fin m) :
    ‖((M * D) i j : Ql l)‖ ≤ m * δ := by
  have e : (((M * D) i j : OE E) : Ql l) = ∑ k, (M i k : Ql l) * D k j := by
    rw [Matrix.mul_apply]; push_cast; rfl
  rw [e]
  calc ‖∑ k, (M i k : Ql l) * D k j‖ ≤ ∑ k, ‖(M i k : Ql l) * D k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin m, δ := Finset.sum_le_sum fun k _ => by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one _)).trans (hD k j)
    _ = m * δ := by simp

theorem uniq : FramedDeformation.LinearPathStatements.T.Uniq := by
  intro l _ m E k P φ τ τ' hk hP hφ hτ hτ' hφe hs hc hc' g hg
  have hφl := LocalLiftingRing.B.frob_loc hk hP hφ
  have key : ∀ s ∈ Ine P ⊓ Gal k, ∀ a : ℕ, τ (s * φ ^ a) = τ' (s * φ ^ a) := by
    intro s hs' a
    induction a with
    | zero => simpa using hs s hs'
    | succ a ih =>
      have h1 : s * φ ^ a ∈ loc k P := mul_mem (LocalLiftingRing.B.mem_loc_of_mem_inertia hs') (pow_mem hφl a)
      rw [pow_succ, ← mul_assoc, hτ _ h1 _ hφl, hτ' _ h1 _ hφl, ih, hφe]
  have bd : ∀ ε > (0:ℝ), ∀ i j, ‖((τ g i j : Ql l) - τ' g i j)‖ ≤ m * (2 * ε) := by
    intro ε hε i j
    obtain ⟨N1, f1, h1⟩ := hc ε hε
    obtain ⟨N2, f2, h2⟩ := hc' ε hε
    obtain ⟨a, s, u, hs', hu, huN, rfl⟩ := LocalLiftingRing.B.exists_eq_inertia_mul_pow_mul hk hP hφ (N1 ⊔ N2) (AutomorphyLiftingStatement.fd_sup f1 f2) g hg
    have hsa : s * φ ^ a ∈ loc k P := mul_mem (LocalLiftingRing.B.mem_loc_of_mem_inertia hs') (pow_mem hφl a)
    have e : τ (s * φ ^ a * u) - τ' (s * φ ^ a * u) = τ (s * φ ^ a) * ((τ u - 1) - (τ' u - 1)) := by
      rw [hτ _ hsa _ hu, hτ' _ hsa _ hu, key s hs' a, sub_sub_sub_cancel_right, mul_sub]
    have hb := entry_bound (τ (s * φ ^ a)) ((τ u - 1) - (τ' u - 1)) (2 * ε) (fun i j => ?_) i j
    · rw [← e] at hb
      simpa using hb
    · have a1 := h1 u hu (Gal_sup_le_left huN) i j
      have a2 := h2 u hu (Gal_sup_le_right huN) i j
      have : (((τ u - 1 - (τ' u - 1)) i j : OE E) : Ql l) = ((τ u - 1) i j : Ql l) - ((τ' u - 1) i j : Ql l) := by
        simp
      rw [this]
      linarith [norm_sub_le ((τ u - 1) i j : Ql l) ((τ' u - 1) i j : Ql l)]
  refine Matrix.ext fun i j => Subtype.ext ?_
  by_contra hne
  have hx : 0 < ‖((τ g i j : Ql l) - τ' g i j)‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set x := ‖((τ g i j : Ql l) - τ' g i j)‖ with hxd
  have h := bd (x / (4 * ((m : ℝ) + 1))) (by positivity) i j
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have e2 : (m : ℝ) * (2 * (x / (4 * ((m : ℝ) + 1)))) = x / 2 * (m / (m + 1)) := by
    field_simp; ring
  have e3 : (m : ℝ) / (m + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  rw [e2] at h
  nlinarith

theorem ptCont : FramedDeformation.LinearPathStatements.T.PtCont := by
  intro l _ E B b fd ε hε
  obtain ⟨-, ⟨c, hc1, hc⟩, -⟩ := LocalLiftingRing.ptInt l E B b.pt fd
  rcases le_or_gt c 0 with h0 | h0
  · refine ⟨1, fun r hr => ?_⟩
    have := hc 1 r hr
    rw [pow_one] at this
    exact this.trans (h0.trans hε.le)
  · obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε hc1
    exact ⟨K, fun r hr => (hc K r hr).trans hK.le⟩
end FramedDeformation.LinearPathUniqueness
end
end
section

namespace FramedDeformation.LinearPathStatements

theorem uniq_holds : FramedDeformation.LinearPathStatements.T.Uniq := FramedDeformation.LinearPathUniqueness.uniq

theorem ptCont_holds : FramedDeformation.LinearPathStatements.T.PtCont := FramedDeformation.LinearPathUniqueness.ptCont

end FramedDeformation.LinearPathStatements

end
section

open scoped Matrix

namespace FramedDeformation.MatrixEntryPowers
variable {A : Type} [CommRing A] {m : ℕ}

def Ent (J : Ideal A) (X : Matrix (Fin m) (Fin m) A) : Prop := ∀ i j, X i j ∈ J

lemma ent_mul {I J : Ideal A} {X Y : Matrix (Fin m) (Fin m) A} (hX : Ent I X) (hY : Ent J Y) :
    Ent (I * J) (X * Y) := fun i j => by
  rw [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (hX i k) (hY k j)

lemma ent_mono {I J : Ideal A} (h : I ≤ J) {X : Matrix (Fin m) (Fin m) A} (hX : Ent I X) :
    Ent J X := fun i j => h (hX i j)

lemma ent_left {J : Ideal A} (Z : Matrix (Fin m) (Fin m) A) {X : Matrix (Fin m) (Fin m) A}
    (hX : Ent J X) : Ent J (Z * X) := fun i j => by
  rw [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun k _ => J.mul_mem_left _ (hX k j)

lemma ent_add {J : Ideal A} {X Y : Matrix (Fin m) (Fin m) A} (hX : Ent J X) (hY : Ent J Y) :
    Ent J (X + Y) := fun i j => J.add_mem (hX i j) (hY i j)

lemma ent_neg {J : Ideal A} {X : Matrix (Fin m) (Fin m) A} (hX : Ent J X) : Ent J (-X) :=
  fun i j => by simpa using J.neg_mem (hX i j)

lemma ent_pow {I : Ideal A} {p : ℕ} {Y : Matrix (Fin m) (Fin m) A} (hY : Ent (I ^ p) Y) :
    ∀ n : ℕ, Ent (I ^ (p * n)) (Y ^ n)
  | 0 => fun i j => by simp
  | n + 1 => by
    rw [pow_succ, Nat.mul_succ, pow_add]
    exact ent_mul (ent_pow hY n) hY

lemma ent_natmul {J : Ideal A} {X : Matrix (Fin m) (Fin m) A} (hX : Ent J X) (c : ℕ) :
    Ent J (X * (c : Matrix (Fin m) (Fin m) A)) := fun i j => by
  rw [← nsmul_eq_mul', Matrix.smul_apply, nsmul_eq_mul]
  exact J.mul_mem_left _ (hX i j)

lemma ent_natmul' {J : Ideal A} {X : Matrix (Fin m) (Fin m) A} {c : ℕ} (hc : (c : A) ∈ J) :
    Ent J (X * (c : Matrix (Fin m) (Fin m) A)) := fun i j => by
  rw [← nsmul_eq_mul', Matrix.smul_apply, nsmul_eq_mul]
  exact J.mul_mem_right _ hc


lemma ent_natmul'' {I J : Ideal A} {X : Matrix (Fin m) (Fin m) A} (hX : Ent I X) {c : ℕ}
    (hc : (c : A) ∈ J) : Ent (I * J) (X * (c : Matrix (Fin m) (Fin m) A)) := fun i j => by
  rw [← nsmul_eq_mul', Matrix.smul_apply, nsmul_eq_mul]
  rw [mul_comm (c : A)]
  exact Ideal.mul_mem_mul (hX i j) hc

lemma ent_sum {J : Ideal A} {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin m) (Fin m) A)
    (h : ∀ x ∈ s, Ent J (f x)) : Ent J (∑ x ∈ s, f x) := fun i j => by
  rw [Matrix.sum_apply]
  exact Ideal.sum_mem _ fun x hx => h x hx i j

lemma step {l n : ℕ} (hl : l.Prime) (hn : 1 ≤ n) {𝔪 : Ideal A} (hlm : (l : A) ∈ 𝔪)
    {Y : Matrix (Fin m) (Fin m) A} (hY : Ent (𝔪 ^ n) Y) : Ent (𝔪 ^ (n + 1)) ((Y + 1) ^ l - 1) := by
  rw [(Commute.one_right Y).add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
  refine ent_sum _ _ fun i hi => ?_
  rw [Finset.mem_range] at hi
  have h1 := ent_pow hY (i + 1)
  rcases Nat.lt_or_ge (i + 1) l with h | h
  · have hc : ((l.choose (i + 1) : ℕ) : A) ∈ 𝔪 := by
      obtain ⟨t, ht⟩ := hl.dvd_choose_self (Nat.succ_ne_zero i) h
      rw [ht, Nat.cast_mul]; exact 𝔪.mul_mem_right _ hlm
    have := ent_natmul'' (ent_mono (Ideal.pow_le_pow_right (by nlinarith : n ≤ n * (i + 1))) h1) hc
    rwa [← pow_succ] at this
  · have hil : i + 1 = l := by omega
    rw [hil]; rw [hil] at h1
    exact ent_natmul (ent_mono (Ideal.pow_le_pow_right (by nlinarith [hl.two_le])) h1) _

lemma pow_prime_pow_sub_one_mem_ideal_pow₂ {l : ℕ} (hl : l.Prime) {𝔪 : Ideal A} (hlm : (l : A) ∈ 𝔪)
    {X : Matrix (Fin m) (Fin m) A} (hX : Ent 𝔪 (X - 1)) : ∀ K : ℕ, Ent (𝔪 ^ (K + 1)) (X ^ l ^ K - 1)
  | 0 => by simpa using hX
  | K + 1 => by
    have := step hl (Nat.succ_pos K) hlm (pow_prime_pow_sub_one_mem_ideal_pow₂ hl hlm hX K)
    rwa [sub_add_cancel, ← pow_mul, ← pow_succ] at this

lemma pow_one_sub {J : Ideal A} {Z : Matrix (Fin m) (Fin m) A} (hZ : Ent J (Z - 1)) :
    ∀ c : ℕ, Ent J (Z ^ c - 1)
  | 0 => fun i j => by simp
  | c + 1 => by
    have : Z ^ (c + 1) - 1 = Z ^ c * (Z - 1) + (Z ^ c - 1) := by noncomm_ring
    rw [this]; exact ent_add (ent_left _ hZ) (pow_one_sub hZ c)

theorem pow_main {l : ℕ} (hl : l.Prime) {𝔪 : Ideal A} (hlm : (l : A) ∈ 𝔪)
    {X : Matrix (Fin m) (Fin m) A} (hX : Ent 𝔪 (X - 1)) (K a b : ℕ) (hab : a ≡ b [MOD l ^ K]) :
    Ent (𝔪 ^ (K + 1)) (X ^ a - X ^ b) := by
  wlog h : a ≤ b generalizing a b
  · have := this b a hab.symm (by omega)
    simpa using ent_neg this
  obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' h).1 hab
  have hb : b = a + l ^ K * c := by omega
  have : X ^ a - X ^ b = X ^ a * -((X ^ l ^ K) ^ c - 1) := by
    rw [hb, pow_add, pow_mul]; noncomm_ring
  rw [this]
  exact ent_left _ (ent_neg (pow_one_sub (pow_prime_pow_sub_one_mem_ideal_pow₂ hl hlm hX K) c))

end FramedDeformation.MatrixEntryPowers
end
section

open scoped Matrix
open IsLocalRing FramedDeformation.MatrixEntryPowers

namespace FramedDeformation.MatrixCongruenceLimit
variable {A : Type} [CommRing A] {m : ℕ}

def EntrywiseCongruent (J : Ideal A) (X Y : Matrix (Fin m) (Fin m) A) : Prop := Ent J (X - Y)

lemma ent_right {J : Ideal A} (Z : Matrix (Fin m) (Fin m) A) {X : Matrix (Fin m) (Fin m) A}
    (hX : Ent J X) : Ent J (X * Z) := fun i j => by
  rw [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun k _ => J.mul_mem_right _ (hX i k)

lemma cg_refl (J : Ideal A) (X : Matrix (Fin m) (Fin m) A) : EntrywiseCongruent J X X := fun i j => by simp

lemma cg_symm {J : Ideal A} {X Y : Matrix (Fin m) (Fin m) A} (h : EntrywiseCongruent J X Y) : EntrywiseCongruent J Y X := by
  have := ent_neg h
  rwa [neg_sub] at this

lemma cg_trans {J : Ideal A} {X Y Z : Matrix (Fin m) (Fin m) A} (h : EntrywiseCongruent J X Y) (h' : EntrywiseCongruent J Y Z) :
    EntrywiseCongruent J X Z := by
  have := ent_add h h'
  rwa [sub_add_sub_cancel] at this

lemma cg_mono {I J : Ideal A} (hIJ : I ≤ J) {X Y : Matrix (Fin m) (Fin m) A} (h : EntrywiseCongruent I X Y) :
    EntrywiseCongruent J X Y := ent_mono hIJ h

lemma cg_mul {J : Ideal A} {X X' Y Y' : Matrix (Fin m) (Fin m) A} (h : EntrywiseCongruent J X X') (h' : EntrywiseCongruent J Y Y') :
    EntrywiseCongruent J (X * Y) (X' * Y') := by
  have e : X * Y - X' * Y' = X * (Y - Y') + (X - X') * Y' := by noncomm_ring
  unfold EntrywiseCongruent; rw [e]
  exact ent_add (ent_left _ h') (ent_right _ h)

lemma cg_mul_left {J : Ideal A} (Z : Matrix (Fin m) (Fin m) A) {X Y : Matrix (Fin m) (Fin m) A}
    (h : EntrywiseCongruent J X Y) : EntrywiseCongruent J (Z * X) (Z * Y) := cg_mul (cg_refl J Z) h

lemma cg_mul_right {J : Ideal A} (Z : Matrix (Fin m) (Fin m) A) {X Y : Matrix (Fin m) (Fin m) A}
    (h : EntrywiseCongruent J X Y) : EntrywiseCongruent J (X * Z) (Y * Z) := cg_mul h (cg_refl J Z)

lemma pow_top (I : Ideal A) (K : ℕ) : (I ^ K • ⊤ : Submodule A A) = I ^ K := by
  rw [smul_eq_mul, Ideal.mul_top]

variable [IsNoetherianRing A] [IsLocalRing A]

lemma krull_mem (𝔞 : Ideal A) (x : A) (h : ∀ K : ℕ, x ∈ 𝔞 ⊔ maximalIdeal A ^ K) : x ∈ 𝔞 := by
  have hj : maximalIdeal A ≤ Ideal.jacobson ⊥ :=
    (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
  have H := Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := A ⧸ 𝔞) (maximalIdeal A) hj
  have hx : (Ideal.Quotient.mk 𝔞 x) ∈ (⨅ i : ℕ, maximalIdeal A ^ i • ⊤ : Submodule A (A ⧸ 𝔞)) := by
    refine Submodule.mem_iInf _ |>.2 fun K => ?_
    obtain ⟨a, ha, y, hy, rfl⟩ := Submodule.mem_sup.1 (h K)
    have e : Ideal.Quotient.mk 𝔞 (a + y) = y • (1 : A ⧸ 𝔞) := by
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add]
      exact Algebra.algebraMap_eq_smul_one y
    rw [e]
    exact Submodule.smul_mem_smul hy Submodule.mem_top
  rw [H, Submodule.mem_bot] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.1 hx

lemma krull_ent (𝔞 : Ideal A) {X : Matrix (Fin m) (Fin m) A}
    (h : ∀ K : ℕ, Ent (𝔞 ⊔ maximalIdeal A ^ K) X) : Ent 𝔞 X := fun i j =>
  krull_mem 𝔞 _ fun K => h K i j

lemma krull_eq {X Y : Matrix (Fin m) (Fin m) A} (h : ∀ K : ℕ, EntrywiseCongruent (maximalIdeal A ^ K) X Y) : X = Y := by
  have := krull_ent ⊥ fun K => ent_mono le_sup_right (h K)
  ext i j
  have := this i j
  rw [Ideal.mem_bot, Matrix.sub_apply, sub_eq_zero] at this
  exact this

omit [IsNoetherianRing A] in
lemma lim_ex (hc : IsAdicComplete (maximalIdeal A) A) (x : ℕ → Matrix (Fin m) (Fin m) A)
    (hx : ∀ K K', K ≤ K' → EntrywiseCongruent (maximalIdeal A ^ K) (x K) (x K')) :
    ∃ L : Matrix (Fin m) (Fin m) A, ∀ K, EntrywiseCongruent (maximalIdeal A ^ K) (x K) L := by
  have : ∀ i j, ∃ L : A, ∀ K, x K i j - L ∈ maximalIdeal A ^ K := fun i j => by
    obtain ⟨L, hL⟩ := IsPrecomplete.prec hc.toIsPrecomplete (f := fun K => x K i j)
      fun {K K'} h => by
        rw [SModEq.sub_mem, pow_top]; simpa using hx K K' h i j
    exact ⟨L, fun K => by simpa [SModEq.sub_mem, pow_top] using hL K⟩
  choose L hL using this
  exact ⟨Matrix.of L, fun K i j => by simpa using hL i j K⟩

end FramedDeformation.MatrixCongruenceLimit
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing FramedDeformation.MatrixEntryPowers FramedDeformation.MatrixCongruenceLimit

namespace FramedDeformation.MatrixCongruenceShift
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {B : CompleteNoetherianLocalAlgebra E}

lemma l_mem_max : ((l : ℕ) : B.R) ∈ maximalIdeal B.R := by
  have h := B.lam (l : OE E) (by simpa using LocalLiftingRing.B.norm_p (p := l))
  rwa [map_natCast] at h

variable {H : Subgroup G} {r : G → Matrix (Fin m) (Fin m) B.R}

lemma r_inv (hr : IsHom H r) (h1 : r 1 = 1) {g : G} (hg : g ∈ H) : r g * r g⁻¹ = 1 := by
  rw [← hr g hg _ (inv_mem hg), mul_inv_cancel, h1]

lemma r_pow (hr : IsHom H r) (h1 : r 1 = 1) {g : G} (hg : g ∈ H) : ∀ n : ℕ, r (g ^ n) = r g ^ n
  | 0 => by simp [h1]
  | n + 1 => by rw [pow_succ, hr _ (pow_mem hg n) _ hg, r_pow hr h1 hg n, pow_succ]

lemma conj_near (hr : IsHom H r) (h1 : r 1 = 1) {J : Ideal B.R} {x u : G} (hx : x ∈ H)
    (hu : u ∈ H) (h : EntrywiseCongruent J (r u) 1) : EntrywiseCongruent J (r (x * u * x⁻¹)) 1 := by
  rw [hr _ (mul_mem hx hu) _ (inv_mem hx), hr _ hx _ hu]
  have := cg_mul_right (r x⁻¹) (cg_mul_left (r x) h)
  rwa [mul_one, r_inv hr h1 hx] at this

lemma inv_near (hr : IsHom H r) (h1 : r 1 = 1) {J : Ideal B.R} {u : G} (hu : u ∈ H)
    (h : EntrywiseCongruent J (r u) 1) : EntrywiseCongruent J (r u⁻¹) 1 := by
  have := cg_mul_left (r u⁻¹) h
  have e : r u⁻¹ * r u = 1 := by simpa using r_inv hr h1 (inv_mem hu)
  rw [e, mul_one] at this
  exact cg_symm this

noncomputable def fa (r : G → Matrix (Fin m) (Fin m) B.R) (φ : G) (Φ : Matrix (Fin m) (Fin m) B.R) (g : G) (a : ℕ) :
    Matrix (Fin m) (Fin m) B.R := r (g * (φ ^ a)⁻¹) * Φ ^ a

lemma shift (hr : IsHom H r) (h1 : r 1 = 1) {φ : G} (hφ : φ ∈ H) {Φ : Matrix (Fin m) (Fin m) B.R}
    (hrφ : Ent (maximalIdeal B.R) (r φ - 1)) (hΦ : Ent (maximalIdeal B.R) (Φ - 1))
    {g : G} (hg : g ∈ H) (K a b : ℕ) (hab : a ≡ b [MOD l ^ K]) :
    EntrywiseCongruent (maximalIdeal B.R ^ (K + 1)) (fa r φ Φ g a) (fa r φ Φ g b) := by
  wlog h : a ≤ b generalizing a b
  · exact cg_symm (this b a hab.symm (by omega))
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  have hc : c ≡ 0 [MOD l ^ K] := by
    have := (Nat.modEq_iff_dvd' h).1 hab
    rw [Nat.add_sub_cancel_left] at this
    exact Nat.modEq_zero_iff_dvd.2 this
  have pl := (Fact.out : l.Prime)
  have A1 : EntrywiseCongruent (maximalIdeal B.R ^ (K + 1)) (r (φ ^ c)) 1 := by
    have := pow_main pl l_mem_max hrφ K c 0 hc
    rwa [pow_zero, ← r_pow hr h1 hφ] at this
  have A2 : EntrywiseCongruent (maximalIdeal B.R ^ (K + 1)) (Φ ^ c) 1 := by
    have := pow_main pl l_mem_max hΦ K c 0 hc
    rw [pow_zero] at this; exact this
  have A3 := inv_near hr h1 (pow_mem hφ c) A1
  have e1 : g * (φ ^ (a + c))⁻¹ = g * (φ ^ a)⁻¹ * (φ ^ c)⁻¹ := by rw [pow_add]; group
  have e2 : fa r φ Φ g (a + c) = r (g * (φ ^ a)⁻¹) * r (φ ^ c)⁻¹ * Φ ^ c * Φ ^ a := by
    rw [fa, e1, hr _ (mul_mem hg (inv_mem (pow_mem hφ a))) _ (inv_mem (pow_mem hφ c)),
      add_comm a c, pow_add, mul_assoc, mul_assoc, mul_assoc]
  have := cg_mul_right (Φ ^ a) (cg_mul (cg_mul (cg_refl _ (r (g * (φ ^ a)⁻¹))) A3) A2)
  rw [← e2, mul_one, mul_one] at this
  exact cg_symm this

end FramedDeformation.MatrixCongruenceShift
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.B IsLocalRing FramedDeformation.MatrixEntryPowers FramedDeformation.MatrixCongruenceLimit FramedDeformation.MatrixCongruenceShift FramedDeformation.UnramifiedCharacterFamily

namespace FramedDeformation.TameRelationExtension
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {B : CompleteNoetherianLocalAlgebra E}

lemma conj_I {k : Fld} {P : Ideal Zb} {φ : G} (hf : φ ∈ AutomorphyLiftingStatement.loc k P) {s : G}
    (hs : s ∈ Ine P ⊓ Gal k) : φ * s * φ⁻¹ ∈ Ine P ⊓ Gal k :=
  ⟨conj_mem_inertia₅ hf.1 hs.1, (Gal k).mul_mem ((Gal k).mul_mem hf.2 hs.2) ((Gal k).inv_mem hf.2)⟩

lemma conj_frob_pow_relation {k : Fld} {P : Ideal Zb} {φ : G} (hf : φ ∈ AutomorphyLiftingStatement.loc k P)
    {r : G → Matrix (Fin m) (Fin m) B.R} {Φ : Matrix (Fin m) (Fin m) B.R}
    (hrel : ∀ s ∈ Ine P ⊓ Gal k, Φ * r s = r (φ * s * φ⁻¹) * Φ) :
    ∀ (a : ℕ), ∀ s ∈ Ine P ⊓ Gal k, Φ ^ a * r s = r (φ ^ a * s * (φ ^ a)⁻¹) * Φ ^ a
  | 0, s, _ => by simp
  | a + 1, s, hs => by
    have e : φ ^ a * (φ * s * φ⁻¹) * (φ ^ a)⁻¹ = φ ^ (a + 1) * s * (φ ^ (a + 1))⁻¹ := by group
    rw [pow_succ, mul_assoc, hrel s hs, ← mul_assoc, conj_frob_pow_relation hf hrel a _ (conj_I hf hs), e,
      mul_assoc, mul_assoc]

theorem ext_main (k : Fld) (P : Ideal Zb) (φ : G) (r : G → Matrix (Fin m) (Fin m) B.R)
    (Φ : Matrix (Fin m) (Fin m) B.R) (𝔞 : Ideal B.R) (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal)
    (hφ : IsFrob k P φ) (ha : 𝔞 ≤ maximalIdeal B.R) (hr : IsHom (AutomorphyLiftingStatement.loc k P) r) (h1 : r 1 = 1)
    (hra : OneMod (AutomorphyLiftingStatement.loc k P) 𝔞 r) (hΦa : LinearPathStatements.Near 𝔞 Φ)
    (hc : ∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧
      OneMod (AutomorphyLiftingStatement.loc k P ⊓ Gal N) (maximalIdeal B.R ^ K) r)
    (hrel : ∀ s ∈ Ine P ⊓ Gal k, Φ * r s = r (φ * s * φ⁻¹) * Φ) :
    ∃ σ : G → Matrix (Fin m) (Fin m) B.R, IsHom (AutomorphyLiftingStatement.loc k P) σ ∧ σ 1 = 1 ∧
      OneMod (AutomorphyLiftingStatement.loc k P) 𝔞 σ ∧
      (∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧
        OneMod (AutomorphyLiftingStatement.loc k P ⊓ Gal N) (maximalIdeal B.R ^ K) σ) ∧
      (∀ s ∈ Ine P ⊓ Gal k, σ s = r s) ∧ σ φ = Φ := by
  have hf := LocalLiftingRing.B.frob_loc hk hP hφ
  have hrφ : Ent (maximalIdeal B.R) (r φ - 1) := fun i j => ha (hra φ hf i j)
  have hΦ : Ent (maximalIdeal B.R) (Φ - 1) := fun i j => ha (hΦa i j)
  obtain ⟨d, F, f1, hd, hdm⟩ := xi_fam (l := l) hk hP hφ
  choose M m1 m2 using hc
  have le1 : ∀ K, maximalIdeal B.R ^ (K + 1) ≤ maximalIdeal B.R ^ K :=
    fun K => Ideal.pow_le_pow_right (Nat.le_succ K)
  have ex : ∀ g, ∃ L, g ∈ AutomorphyLiftingStatement.loc k P → ∀ K,
      EntrywiseCongruent (maximalIdeal B.R ^ K) (fa r φ Φ g (d K g)) L := fun g => by
    by_cases hg : g ∈ AutomorphyLiftingStatement.loc k P
    swap
    · exact ⟨0, fun h => absurd h hg⟩
    obtain ⟨L, hL⟩ := lim_ex B.complete (fun K => fa r φ Φ g (d K g)) fun K K' h =>
      cg_mono (le1 K) (shift hr h1 hf hrφ hΦ hg K _ _ (compat hk hP hφ d F f1 hd h hg))
    exact ⟨L, fun _ => hL⟩
  choose σ hσ using ex
  have ap : ∀ g ∈ AutomorphyLiftingStatement.loc k P, ∀ K a, a ≡ d K g [MOD l ^ K] →
      EntrywiseCongruent (maximalIdeal B.R ^ K) (σ g) (fa r φ Φ g a) := fun g hg K a h =>
    cg_trans (cg_symm (hσ g hg K)) (cg_mono (le1 K) (shift hr h1 hf hrφ hΦ hg K _ _ h.symm))
  have one_I : (1 : G) ∈ Ine P ⊓ Gal k := one_mem _
  have one_H : (1 : G) ∈ AutomorphyLiftingStatement.loc k P := one_mem _
  have ds : ∀ K, ∀ s ∈ Ine P ⊓ Gal k, 0 ≡ d K s [MOD l ^ K] := fun K s hs => by
    simpa using (hd K s hs 0 1 one_H (one_mem _)).symm
  have du : ∀ K, ∀ u ∈ AutomorphyLiftingStatement.loc k P, u ∈ Gal (F K) → 0 ≡ d K u [MOD l ^ K] := fun K u hu hK => by
    simpa using (hd K 1 one_I 0 u hu hK).symm
  refine ⟨σ, fun g hg h hh => ?_, ?_, fun g hg => ?_, fun K => ?_, fun s hs => ?_, ?_⟩
  · refine krull_eq fun K => ?_
    have := f1 K; have := m1 K
    obtain ⟨b, s, u, hs, hu, huN, rfl⟩ :=
      exists_eq_inertia_mul_pow_mul hk hP hφ (F K ⊔ M K) (IntermediateField.finiteDimensional_sup _ _) h hh
    set a := d K g with ha'
    have hdb : d K (s * φ ^ b * u) ≡ b [MOD l ^ K] := hd K s hs b u hu (Gal_sup_le_left huN)
    have hsH := LocalLiftingRing.B.mem_loc_of_mem_inertia hs
    have hpa := pow_mem hf a
    have hpb := pow_mem hf b
    have e1 := ap _ (mul_mem hg hh) K (a + b)
      ((hdm K g hg _ hh).trans (Nat.ModEq.add_left a hdb)).symm
    have e2 := ap g hg K a rfl
    have e3 := ap _ hh K b hdb.symm
    have hY : EntrywiseCongruent (maximalIdeal B.R ^ K) (r (φ ^ b * u * (φ ^ b)⁻¹)) 1 :=
      conj_near hr h1 hpb hu (m2 K u ⟨hu, Gal_sup_le_right huN⟩)
    have hcH : φ ^ b * u * (φ ^ b)⁻¹ ∈ AutomorphyLiftingStatement.loc k P := mul_mem (mul_mem hpb hu) (inv_mem hpb)
    have E1 : fa r φ Φ (s * φ ^ b * u) b = r s * r (φ ^ b * u * (φ ^ b)⁻¹) * Φ ^ b := by
      have g1 : s * φ ^ b * u * (φ ^ b)⁻¹ = s * (φ ^ b * u * (φ ^ b)⁻¹) := by group
      rw [fa, g1, hr _ hsH _ hcH]
    have E2 : fa r φ Φ (g * (s * φ ^ b * u)) (a + b) =
        r (g * s) * r (φ ^ b * u * (φ ^ b)⁻¹) * r (φ ^ a)⁻¹ * Φ ^ (a + b) := by
      have g1 : g * (s * φ ^ b * u) * (φ ^ (a + b))⁻¹ = g * s * (φ ^ b * u * (φ ^ b)⁻¹) * (φ ^ a)⁻¹ := by
        rw [pow_add]; group
      rw [fa, g1, hr _ (mul_mem (mul_mem hg hsH) hcH) _ (inv_mem hpa), hr _ (mul_mem hg hsH) _ hcH]
    have E3 : fa r φ Φ g a * r s = r (g * s * (φ ^ a)⁻¹) * Φ ^ a := by
      have g1 : g * (φ ^ a)⁻¹ * (φ ^ a * s * (φ ^ a)⁻¹) = g * s * (φ ^ a)⁻¹ := by group
      rw [fa, mul_assoc, conj_frob_pow_relation hf hrel a s hs, ← mul_assoc,
        ← hr _ (mul_mem hg (inv_mem hpa)) _ (mul_mem (mul_mem hpa hsH) (inv_mem hpa)), g1]
    have L : EntrywiseCongruent (maximalIdeal B.R ^ K) (σ (g * (s * φ ^ b * u)))
        (r (g * s * (φ ^ a)⁻¹) * Φ ^ a * Φ ^ b) := by
      refine cg_trans e1 ?_
      rw [E2]
      have := cg_mul_right (Φ ^ (a + b)) (cg_mul_right (r (φ ^ a)⁻¹) (cg_mul_left (r (g * s)) hY))
      rw [hr _ (mul_mem hg hsH) _ (inv_mem hpa)]
      simp only [mul_one, pow_add, mul_assoc] at this ⊢
      exact this
    have R : EntrywiseCongruent (maximalIdeal B.R ^ K) (σ g * σ (s * φ ^ b * u))
        (r (g * s * (φ ^ a)⁻¹) * Φ ^ a * Φ ^ b) := by
      refine cg_trans (cg_mul e2 e3) ?_
      have e : fa r φ Φ g a * (r s * r (φ ^ b * u * (φ ^ b)⁻¹) * Φ ^ b) =
          fa r φ Φ g a * r s * r (φ ^ b * u * (φ ^ b)⁻¹) * Φ ^ b := by simp only [mul_assoc]
      rw [E1, e]
      have := cg_mul_right (Φ ^ b) (cg_mul_left (fa r φ Φ g a * r s) hY)
      rw [mul_one, E3] at this
      rw [E3]; exact this
    exact cg_trans L (cg_symm R)
  · refine krull_eq fun K => ?_
    have := ap 1 one_H K 0 (ds K 1 one_I)
    have e : fa r φ Φ 1 0 = 1 := by simp [fa, h1]
    rwa [e] at this
  · refine krull_ent 𝔞 fun K => ?_
    have A1 : EntrywiseCongruent (𝔞 ⊔ maximalIdeal B.R ^ K) (σ g) (fa r φ Φ g (d K g)) :=
      cg_mono le_sup_right (ap g hg K (d K g) rfl)
    have A2 : EntrywiseCongruent 𝔞 (fa r φ Φ g (d K g)) 1 := by
      have := cg_mul (hra _ (mul_mem hg (inv_mem (pow_mem hf (d K g))))) (pow_one_sub hΦa (d K g))
      rwa [mul_one] at this
    exact cg_trans A1 (cg_mono le_sup_left A2)
  · have := f1 K; have := m1 K
    refine ⟨F K ⊔ M K, IntermediateField.finiteDimensional_sup _ _, fun g hg => ?_⟩
    have hgH : g ∈ AutomorphyLiftingStatement.loc k P := hg.1
    have := ap g hgH K 0 (du K g hgH (Gal_sup_le_left hg.2))
    have e : fa r φ Φ g 0 = r g := by simp [fa]
    rw [e] at this
    exact cg_trans this (m2 K g ⟨hgH, Gal_sup_le_right hg.2⟩)
  · refine krull_eq fun K => ?_
    have := ap s (LocalLiftingRing.B.mem_loc_of_mem_inertia hs) K 0 (ds K s hs)
    have e : fa r φ Φ s 0 = r s := by simp [fa]
    rwa [e] at this
  · refine krull_eq fun K => ?_
    have := ap φ hf K 1 (by simpa using (hd K 1 one_I 1 1 one_H (one_mem _)).symm)
    have e : fa r φ Φ φ 1 = Φ := by simp [fa, h1]
    rwa [e] at this

end FramedDeformation.TameRelationExtension
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

theorem FramedDeformation.LinearPathStatements.pow_holds : FramedDeformation.LinearPathStatements.T.Pow := by
  intro A _ m l 𝔪 X hl hlm hX K a b hab i j
  exact FramedDeformation.MatrixEntryPowers.pow_main hl hlm hX K a b hab i j

theorem FramedDeformation.LinearPathStatements.ext_holds : FramedDeformation.LinearPathStatements.T.Ext := by
  intro l _ m E k P B φ r Φ 𝔞 hk hP hφ ha hr h1 hra hΦ hc hrel
  exact FramedDeformation.TameRelationExtension.ext_main k P φ r Φ 𝔞 hk hP hφ ha hr h1 hra hΦ hc hrel

end
section

namespace FramedDeformation

theorem elemPath_holds : FramedDeformation.T.ElemPath := FramedDeformation.ElementaryPathBound.elemPath

theorem linPath_of_ext (hE : FramedDeformation.LinearPathStatements.T.Ext) : FramedDeformation.T.LinPath :=
  FramedDeformation.LinearPathProof.linPath_of hE FramedDeformation.LinearPathStatements.uniq_holds FramedDeformation.LinearPathStatements.ptCont_holds

theorem linPath_holds : FramedDeformation.T.LinPath := linPath_of_ext FramedDeformation.LinearPathStatements.ext_holds

end FramedDeformation

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing FramedDeformation.DilatedDifferenceMatrices FramedDeformation.ConjugatedFamilyRepresentation Polynomial

noncomputable section
namespace FramedDeformation.MatrixPointFormula

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

lemma mat_mem {A : Type} [CommRing A] (I : Ideal A) (U M V : Matrix (Fin m) (Fin m) A)
    (h : ∀ i j, M i j ∈ I) (i j : Fin m) : (U * M * V) i j ∈ I := by
  simp only [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun a _ => Ideal.mul_mem_right _ _
    (Ideal.sum_mem _ fun b _ => Ideal.mul_mem_left _ _ (h b a))

lemma pt_formula {e c : ℕ} {H : Subgroup G} {σ : Rep m (Ol l)} (hy : Hyp e c H σ E)
    {B : Type} [CommRing B] [Algebra (OE E) B] (t : B)
    (u v : Matrix (Fin m) (Fin m) (Ql l)[X]) (huv : u * v = 1)
    (q r : Matrix (Fin m) (Fin m) (OE E)[X])
    (hq : ∀ i j, (q i j).map (algebraMap (OE E) (Ql l)) = C ((l : Ql l) ^ e) * u i j)
    (hr : ∀ i j, (r i j).map (algebraMap (OE E) (Ql l)) = C ((l : Ql l) ^ e) * v i j)
    (f : B →ₐ[OE E] Ql l) {g : G} (hg : g ∈ H) :
    (OneAddDilatedDifference e c H σ E (PolynomialMatrixLift.ev t q) (PolynomialMatrixLift.ev t r) g).map f =
      u.map (eval (f t)) * (gen σ g).val * v.map (eval (f t)) := by
  rw [dilatedFamily_map hy _ _ f hg, PolynomialMatrixLift.map_ev t f e u q hq, PolynomialMatrixLift.map_ev t f e v r hr]
  have h1 : u.map (eval (f t)) * v.map (eval (f t)) = 1 := by
    rw [show u.map (eval (f t)) = (evalRingHom (f t)).mapMatrix u from rfl,
      show v.map (eval (f t)) = (evalRingHom (f t)).mapMatrix v from rfl, ← map_mul, huv, map_one]
  rw [gen_eq (e := e) (σ := σ) g]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h1,
    smul_smul, ← pow_add, ← two_mul]

lemma exists_nhds_entries_mem_maximalIdeal_pow {e c : ℕ} {H : Subgroup G} {σ : Rep m (Ol l)} (hy : Hyp e c H σ E) (B : CompleteNoetherianLocalAlgebra E)
    (hc : ContinuousOn (fun g => ((gen σ g).val : Matrix (Fin m) (Fin m) (Ql l))) H)
    (h1 : σ 1 = 1) (N : ℕ) : ∃ W ∈ nhds (1 : G), ∀ g ∈ W, g ∈ H → ∀ i j,
      algebraMap (OE E) B.R (DilatedDifference e c H σ E g i j) ∈ IsLocalRing.maximalIdeal B.R ^ N := by
  have hl : (0 : ℝ) < ‖(l : Ql l)‖ := norm_pos_iff.2 l_ne
  set δ := ‖(l : Ql l)‖ ^ (2 * e + N)
  have hδ : 0 < δ := pow_pos hl _
  have ev : ∀ᶠ g in nhdsWithin (1 : G) H, ∀ i j,
      (gen σ g).val i j ∈ Metric.ball ((1 : Matrix (Fin m) (Fin m) (Ql l)) i j) δ := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    have hw := ((continuous_id.matrix_elem i j).continuousAt).comp_continuousWithinAt
      (hc 1 H.one_mem)
    have e1 : (gen σ 1).val = 1 := by simp [gen, h1]
    have := hw.tendsto
    simp only [Function.comp_def, id, e1] at this
    exact this (Metric.ball_mem_nhds _ hδ)
  obtain ⟨W, hW, hWs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 ev
  refine ⟨W, hW, fun g hg hgH i j => FramedDeformation.LinearPathProof.mem_pow B N ?_⟩
  have hb := hWs ⟨hg, hgH⟩ i j
  rw [Metric.mem_ball, dist_eq_norm] at hb
  rw [coe_integralDilatedDifference hy hgH i j]
  simp only [DilatedRepDifference, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_pow, Matrix.sub_apply]
  rw [inv_mul_le_iff₀ (pow_pos hl _), ← pow_add]
  exact hb.le

end FramedDeformation.MatrixPointFormula
end
end
