import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.CohomologyModPrimePower
section

open Polynomial

namespace NormFunctor.RepeatedRootDiscriminant
variable {R : Type} [CommRing R]

theorem eval_mem_of_coeff (I : Ideal R) (q : R[X]) (h : ∀ j, q.coeff j ∈ I) (x : R) : q.eval x ∈ I := by
  rw [eval_eq_sum]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (h j)

theorem deriv_coeff_mem (I : Ideal R) (q : R[X]) (h : ∀ j, q.coeff j ∈ I) (j : ℕ) :
    (derivative q).coeff j ∈ I := by
  rw [coeff_derivative]; exact Ideal.mul_mem_right _ _ (h _)

theorem sgn_cancel (k : ℕ) (a : R) : (-1) ^ k * ((-1) ^ k * a) = a := by
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

theorem discr_map {S : Type} [CommRing S] [Nontrivial R] [Nontrivial S] (φ : R →+* S) (p : R[X]) (hp : p.Monic)
    (hd : 0 < p.natDegree) : (p.map φ).discr = φ p.discr := by
  have hq : (p.map φ).Monic := hp.map φ
  have hdq : (p.map φ).natDegree = p.natDegree := hp.natDegree_map φ
  have h1 := resultant_deriv (f := p) (natDegree_pos_iff_degree_pos.1 hd)
  have h2 := resultant_deriv (f := p.map φ) (natDegree_pos_iff_degree_pos.1 (by rw [hdq]; exact hd))
  rw [hdq, hq.leadingCoeff, mul_one, derivative_map, resultant_map_map, h1, hp.leadingCoeff, mul_one, map_mul,
    map_pow, map_neg, map_one] at h2
  rw [← sgn_cancel (p.natDegree * (p.natDegree - 1) / 2) (p.map φ).discr, ← h2, sgn_cancel]

theorem charpoly_eq_rev {m : ℕ} (B C' : Matrix (Fin m) (Fin m) R) (hBC : B * C' = 1) :
    B.charpoly = Polynomial.C ((-1) ^ m * B.det) * C'.charpoly.reverse := by
  rw [Matrix.reverse_charpoly, Matrix.charpolyRev]
  have h1 : B.map Polynomial.C * (1 - (X : R[X]) • C'.map Polynomial.C) = -B.charmatrix := by
    rw [mul_sub, mul_one, Matrix.mul_smul, ← Matrix.map_mul, hBC, Matrix.map_one _ (map_zero _) (map_one _)]
    refine Matrix.ext fun i j => ?_
    rw [Matrix.neg_apply, Matrix.charmatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.diagonal_apply, Matrix.map_apply]
    split_ifs <;> simp
  have h2 := congrArg Matrix.det h1
  have h3 : (B.map Polynomial.C).det = Polynomial.C B.det := (RingHom.map_det Polynomial.C B).symm
  rw [Matrix.det_mul, Matrix.det_neg, h3] at h2
  rw [Matrix.charpoly, map_mul, mul_assoc, h2, ← mul_assoc, map_pow, map_neg, map_one, Fintype.card_fin,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

theorem natDegree_prod_X_sub_C_fin₃ (m : ℕ) [Nontrivial R] (t : Fin m → R) :
    (∏ s, (X - Polynomial.C (t s))).natDegree = m := by
  rw [natDegree_prod_of_monic _ _ fun s _ => monic_X_sub_C (t s)]
  simp

theorem rev_X_sub [IsDomain R] (τ : R) : (X - Polynomial.C τ).reverse = 1 + Polynomial.C (-τ) * X := by
  have h1 : (1 : R[X]).reverse = 1 := by simpa using reverse_C (1 : R)
  have hX : (X : R[X]).reverse = 1 := by simpa [h1] using reverse_X_mul (1 : R[X])
  rw [sub_eq_add_neg, ← map_neg, reverse_add_C, hX, natDegree_X, pow_one]

theorem discr_mem [IsDomain R] {m : ℕ} (hm : 0 < m) (B C' : Matrix (Fin m) (Fin m) R) (hBC : B * C' = 1)
    (t : Fin m → R) (ht : ∀ s, IsUnit (t s)) (I : Ideal R)
    (h : ∀ j, C'.charpoly.coeff j - (∏ s, (X - Polynomial.C (t s))).coeff j ∈ I)
    (hni : ¬ Function.Injective t) : B.charpoly.discr ∈ I := by
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, t a = t b ∧ a ≠ b := by
    by_contra hc; exact hni fun a b e => by_contra fun h' => hc ⟨a, b, e, h'⟩
  obtain ⟨u, hu⟩ := ht a
  set f : R[X] := ∏ s, (X - Polynomial.C (t s)) with hfdef
  set w : R[X] := ∏ s ∈ (Finset.univ.erase a).erase b, (X - Polynomial.C (t s))
  have hf : f = (X - Polynomial.C (u : R)) ^ 2 * w := by
    have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩
    rw [hfdef, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), ← Finset.mul_prod_erase _ _ hb, ← hab, hu]
    ring
  set c : R := (-1) ^ m * B.det
  set g : R[X] := Polynomial.C c * f.reverse
  set e : R[X] := 1 + Polynomial.C (-(u : R)) * X
  have hfr : f.reverse = e ^ 2 * w.reverse := by
    rw [hf, reverse_mul_of_domain, sq, reverse_mul_of_domain, rev_X_sub, sq]
  have hex : e.eval ((u⁻¹ : Rˣ) : R) = 0 := by simp [e]
  have hg0 : g.eval ((u⁻¹ : Rˣ) : R) = 0 := by simp [g, hfr, hex]
  have hg1 : (derivative g).eval ((u⁻¹ : Rˣ) : R) = 0 := by
    simp [g, hfr, derivative_mul, sq, hex]
  have hdh : C'.charpoly.natDegree = m := by simp
  have hdf : f.natDegree = m := natDegree_prod_X_sub_C_fin₃ m t
  have hdp : B.charpoly.natDegree = m := by simp
  have hcoef : ∀ j, (B.charpoly - g).coeff j ∈ I := by
    intro j
    rw [charpoly_eq_rev B C' hBC, ← mul_sub, coeff_C_mul, coeff_sub, coeff_reverse, coeff_reverse, hdh, hdf]
    exact Ideal.mul_mem_left _ _ (h _)
  have hp0 : B.charpoly.eval ((u⁻¹ : Rˣ) : R) ∈ I := by
    have := eval_mem_of_coeff I _ hcoef ((u⁻¹ : Rˣ) : R)
    rwa [eval_sub, hg0, sub_zero] at this
  have hp1 : (derivative B.charpoly).eval ((u⁻¹ : Rˣ) : R) ∈ I := by
    have := eval_mem_of_coeff I _ (deriv_coeff_mem I _ hcoef) ((u⁻¹ : Rˣ) : R)
    rwa [derivative_sub, eval_sub, hg1, sub_zero] at this
  obtain ⟨P, Q, -, -, hPQ⟩ := exists_mul_add_mul_eq_C_resultant (m := m) (n := m - 1) B.charpoly (derivative B.charpoly)
    hdp.le ((natDegree_derivative_le _).trans (by rw [hdp])) (Or.inl hm.ne')
  have hres : B.charpoly.resultant (derivative B.charpoly) m (m - 1) ∈ I := by
    have := congrArg (eval ((u⁻¹ : Rˣ) : R)) hPQ
    rw [eval_C, eval_add, eval_mul, eval_mul] at this
    rw [← this]
    exact I.add_mem (I.mul_mem_right _ hp0) (I.mul_mem_right _ hp1)
  have hpos : 0 < B.charpoly.degree := by
    rw [Matrix.charpoly_degree_eq_dim]; exact_mod_cast (by simpa using hm)
  have hrd := resultant_deriv hpos
  rw [hdp, (Matrix.charpoly_monic B).leadingCoeff, mul_one] at hrd
  rw [hrd] at hres
  rw [← sgn_cancel (m * (m - 1) / 2) B.charpoly.discr]; exact I.mul_mem_left _ hres

end NormFunctor.RepeatedRootDiscriminant
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace NormFunctor.InjectivityOfNearRoots
variable {l : ℕ} [Fact l.Prime]

theorem mem_padicClosureIntegers_iff (x : Ql l) : x ∈ Ol l ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe]
  simp

theorem norm_l_lt : ‖(l : Ql l)‖ < 1 := by
  have : (l : Ql l) = algebraMap ℚ_[l] (Ql l) (l : ℚ_[l]) := (map_natCast _ _).symm
  rw [this]
  exact (PadicAlgCl.norm_extends l _).trans_lt Padic.norm_p_lt_one

theorem norm_l_pos : 0 < ‖(l : Ql l)‖ :=
  norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)

theorem mem_span_of_norm (K : ℕ) (r : Ol l) (h : ‖(r : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ K) :
    r ∈ Ideal.span {(l : Ol l) ^ K} := by
  have hl : (l : Ql l) ^ K ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have hc : (r : Ql l) / (l : Ql l) ^ K ∈ Ol l := by
    rw [mem_padicClosureIntegers_iff, norm_div, norm_pow]
    exact div_le_one_of_le₀ h (by positivity)
  refine Ideal.mem_span_singleton'.2 ⟨⟨_, hc⟩, Subtype.ext ?_⟩
  push_cast
  field_simp

theorem norm_of_mem_span (K : ℕ) (r : Ol l) (h : r ∈ Ideal.span {(l : Ol l) ^ K}) :
    ‖(r : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ K := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 h
  push_cast
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) ((mem_padicClosureIntegers_iff _).1 c.2)

def incl (E' : Cf l) : OE E' →+* Ol l where
  toFun x := ⟨x.1, (Subring.mem_inf.1 x.2).2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem inj_of_near {m K : ℕ} (hm : 0 < m) (E' : Cf l) (B : GL (Fin m) (Ol l))
    (Φ Ψ : Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (t : Fin m → (OE E')ˣ) (ε : ℝ) (hε : ε ≤ ‖(l : Ql l)‖ ^ K)
    (hΦΨ : Φ * Ψ = 1) (hnear : ∀ i j, FramedDeformation.HasRepresentativeNear ε (Φ i j) (((B : Matrix (Fin m) (Fin m) (Ol l)) i j : Ol l) : Ql l))
    (hfrob : Ψ.charpoly = ∏ s, (X - Polynomial.C (Ideal.Quotient.mk _ (t s : OE E'))))
    (hdisc : ‖(l : Ql l)‖ ^ K <
      ‖((B : Matrix (Fin m) (Fin m) (Ol l)).map (algebraMap (Ol l) (Ql l))).charpoly.discr‖) :
    Function.Injective t := by
  classical
  set I : Ideal (Ol l) := Ideal.span {(l : Ol l) ^ K} with hI
  set π := Ideal.Quotient.mk I
  let κ : FramedDeformation.Trc E' K →+* Ol l ⧸ I := Ideal.Quotient.lift _ (π.comp (incl E')) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, map_mul]
    exact I.mul_mem_left _ (by rw [map_pow, map_natCast]; exact Ideal.subset_span rfl))
  have hκ : ∀ o : OE E', κ (Ideal.Quotient.mk _ o) = π (incl E' o) := fun o => Ideal.Quotient.lift_mk _ _ _
  set Bm : Matrix (Fin m) (Fin m) (Ol l) := (B : Matrix (Fin m) (Fin m) (Ol l))
  set C' : Matrix (Fin m) (Fin m) (Ol l) := ((B⁻¹ : GL (Fin m) (Ol l)) : Matrix (Fin m) (Fin m) (Ol l))
  have h1 : Φ.map κ = Bm.map π := by
    refine Matrix.ext fun i j => ?_
    obtain ⟨o, ho, hn⟩ := hnear i j
    rw [Matrix.map_apply, Matrix.map_apply, ← ho, hκ, Ideal.Quotient.eq]
    apply mem_span_of_norm
    have : ((incl E' o - Bm i j : Ol l) : Ql l) = (o : Ql l) - (Bm i j : Ql l) := rfl
    rw [this]; exact hn.trans hε
  have hBi : Bm * C' = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hCB : C' * Bm = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h2 : Ψ.map κ = C'.map π := by
    have e1 : Bm.map π * Ψ.map κ = 1 := by
      rw [← h1, ← Matrix.map_mul, hΦΨ, Matrix.map_one _ (map_zero _) (map_one _)]
    have e2 : C'.map π * Bm.map π = 1 := by
      rw [← Matrix.map_mul, hCB, Matrix.map_one _ (map_zero _) (map_one _)]
    calc Ψ.map κ = (C'.map π * Bm.map π) * Ψ.map κ := by rw [e2, one_mul]
      _ = C'.map π := by rw [mul_assoc, e1, mul_one]
  have h3 : ∀ j, C'.charpoly.coeff j - (∏ s, (X - Polynomial.C (incl E' (t s : OE E')))).coeff j ∈ I := by
    intro j
    have e : C'.charpoly.map π = (∏ s, (X - Polynomial.C (incl E' (t s : OE E')))).map π := by
      rw [← Matrix.charpoly_map, ← h2, Matrix.charpoly_map, hfrob, Polynomial.map_prod, Polynomial.map_prod]
      simp [hκ]
    have e' := congrArg (fun p => p.coeff j) e
    simp only [coeff_map] at e'
    exact Ideal.Quotient.eq.1 e'
  by_contra hni
  have hni' : ¬ Function.Injective fun s => incl E' (t s : OE E') := fun hi =>
    hni fun a b e => hi (congrArg (fun u : (OE E')ˣ => incl E' (u : OE E')) e)
  have hmem := NormFunctor.RepeatedRootDiscriminant.discr_mem hm Bm C' hBi (fun s => incl E' (t s : OE E')) (fun s => (t s).isUnit.map _) I h3 hni'
  have hn := norm_of_mem_span K _ hmem
  rw [Matrix.charpoly_map, NormFunctor.RepeatedRootDiscriminant.discr_map _ _ (Matrix.charpoly_monic _) (by simpa using hm)] at hdisc
  exact absurd hn (not_le.2 hdisc)

end NormFunctor.InjectivityOfNearRoots
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix

noncomputable section
namespace NormFunctor.GrA
variable {A : Type} [CommRing A] {m : ℕ}

def dg (ρ : G → Matrix (Fin m) (Fin m) A) (c g : G) : FramedDeformation.BlockMatrix₃ m A :=
  fromBlocks (ρ g) 0 0 (ρ (c * g * c))
def cm : FramedDeformation.BlockMatrix₃ m A := fromBlocks 0 1 1 0
def rr (K : Subgroup G) (c : G) (ρ : G → Matrix (Fin m) (Fin m) A) (g : G) : FramedDeformation.BlockMatrix₃ m A := by
  classical exact if g ∈ K then dg ρ c g else dg ρ c (g * c) * cm

structure Hyp (H K : Subgroup G) (c : G) (ρ : G → Matrix (Fin m) (Fin m) A) : Prop where
  le : K ≤ H
  cH : c ∈ H
  cK : c ∉ K
  cc : c * c = 1
  two : ∀ g ∈ H, ∀ h ∈ H, g ∉ K → h ∉ K → g * h ∈ K
  hom : IsHom K ρ
  one : ρ 1 = 1

section
variable {H K : Subgroup G} {c : G} {ρ : G → Matrix (Fin m) (Fin m) A}

lemma cc' (h : Hyp H K c ρ) (x : G) : c * (c * x) = x := by rw [← mul_assoc, h.cc, one_mul]

lemma off_mem (h : Hyp H K c ρ) {g : G} (hH : g ∈ H) (hg : g ∉ K) : g * c ∈ K :=
  h.two g hH c h.cH hg h.cK

lemma conj_mul_mul_mem (h : Hyp H K c ρ) {g : G} (hg : g ∈ K) : c * g * c ∈ K := by
  have h1 : g * c ∉ K := fun hm => h.cK (by simpa using K.mul_mem (K.inv_mem hg) hm)
  have h2 := h.two c h.cH (g * c) (H.mul_mem (h.le hg) h.cH) h.cK h1
  rwa [← mul_assoc] at h2

lemma blockDiag_one₂ (h : Hyp H K c ρ) : dg ρ c 1 = 1 := by
  simp [dg, h.one, h.cc, fromBlocks_one]

lemma blockDiag_mul₂ (h : Hyp H K c ρ) {g k : G} (hg : g ∈ K) (hk : k ∈ K) :
    dg ρ c (g * k) = dg ρ c g * dg ρ c k := by
  have e1 : ρ (g * k) = ρ g * ρ k := h.hom g hg k hk
  have e2 : ρ (c * (g * k) * c) = ρ (c * g * c) * ρ (c * k * c) := by
    rw [← h.hom _ (conj_mul_mul_mem h hg) _ (conj_mul_mul_mem h hk)]
    congr 1; simp only [mul_assoc, cc' h]
  simp only [dg, fromBlocks_multiply, e1, e2, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

lemma cm_sq : (cm : FramedDeformation.BlockMatrix₃ m A) * cm = 1 := by
  simp [cm, fromBlocks_multiply, fromBlocks_one]

lemma key (h : Hyp H K c ρ) (k : G) : cm * dg ρ c k = dg ρ c (c * k * c) * cm := by
  have e : c * (c * k * c) * c = k := by simp only [mul_assoc, cc' h, h.cc, mul_one]
  simp only [cm, dg, fromBlocks_multiply, e, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
    Matrix.mul_one, add_zero, zero_add]

lemma inducedMatrix_of_mem (g : G) (hg : g ∈ K) : rr K c ρ g = dg ρ c g := by simp [rr, hg]
lemma inducedMatrix_of_not_mem (g : G) (hg : g ∉ K) : rr K c ρ g = dg ρ c (g * c) * cm := by simp [rr, hg]

lemma inducedMatrix_mul₃ (h : Hyp H K c ρ) {g k : G} (hg : g ∈ H) (hk : k ∈ H) :
    rr K c ρ (g * k) = rr K c ρ g * rr K c ρ k := by
  by_cases gK : g ∈ K <;> by_cases kK : k ∈ K
  · rw [inducedMatrix_of_mem _ (K.mul_mem gK kK), inducedMatrix_of_mem _ gK, inducedMatrix_of_mem _ kK, blockDiag_mul₂ h gK kK]
  · have gk : g * k ∉ K := fun m => kK (by simpa using K.mul_mem (K.inv_mem gK) m)
    rw [inducedMatrix_of_not_mem _ gk, inducedMatrix_of_mem _ gK, inducedMatrix_of_not_mem _ kK, mul_assoc g, blockDiag_mul₂ h gK (off_mem h hk kK), Matrix.mul_assoc]
  · have gk : g * k ∉ K := fun m => gK (by simpa using K.mul_mem m (K.inv_mem kK))
    rw [inducedMatrix_of_not_mem _ gk, inducedMatrix_of_not_mem _ gK, inducedMatrix_of_mem _ kK, Matrix.mul_assoc, key h k, ← Matrix.mul_assoc,
      ← blockDiag_mul₂ h (off_mem h hg gK) (conj_mul_mul_mem h kK)]
    congr 2; simp only [mul_assoc, cc' h]
  · have gk : g * k ∈ K := h.two _ hg _ hk gK kK
    have e1 := key h (k * c)
    rw [inducedMatrix_of_mem _ gk, inducedMatrix_of_not_mem _ gK, inducedMatrix_of_not_mem _ kK, Matrix.mul_assoc, ← Matrix.mul_assoc cm, e1,
      Matrix.mul_assoc, cm_sq, Matrix.mul_one, ← blockDiag_mul₂ h (off_mem h hg gK) (conj_mul_mul_mem h (off_mem h hk kK))]
    congr 1; simp only [mul_assoc, cc' h, h.cc, mul_one]

theorem gHom (h : Hyp H K c ρ) (L : Fld) (hL : Gal L = K) :
    FramedDeformation.IsBlockInducedHom False L H (fun _ => (1 : A)) (rr K c ρ) where
  hom := fun g hg k hk => inducedMatrix_mul₃ h hg hk
  one := by rw [inducedMatrix_of_mem _ K.one_mem, blockDiag_one₂ h]
  ev := fun g _ hg => by
    rw [hL] at hg; rw [inducedMatrix_of_mem _ hg]; simp [dg]
  od := fun g _ hg => by
    rw [hL] at hg; rw [inducedMatrix_of_not_mem _ hg]
    simp [dg, cm, fromBlocks_multiply]
  orth := fun hf => hf.elim

lemma rr_toBlocks11_of_mem (g : G) (hg : g ∈ K) : (rr K c ρ g).toBlocks₁₁ = ρ g := by
  rw [inducedMatrix_of_mem _ hg]; simp [dg]

lemma rr_toBlocks22_of_mem (g : G) (hg : g ∈ K) : (rr K c ρ g).toBlocks₂₂ = ρ (c * g * c) := by
  rw [inducedMatrix_of_mem _ hg]; simp [dg]

lemma inducedMatrix_map₂ {A' : Type} [CommRing A'] (f : A →+* A') (g : G) :
    (rr K c ρ g).map f = rr K c (fun g => (ρ g).map f) g := by
  have hc : (cm : FramedDeformation.BlockMatrix₃ m A).map f = cm := by
    rw [cm, cm, fromBlocks_map, Matrix.map_zero _ (map_zero f), Matrix.map_one _ (map_zero f) (map_one f)]
  by_cases gK : g ∈ K
  · rw [inducedMatrix_of_mem _ gK, inducedMatrix_of_mem _ gK, dg, dg, fromBlocks_map, Matrix.map_zero _ (map_zero f)]
  · rw [inducedMatrix_of_not_mem _ gK, inducedMatrix_of_not_mem _ gK, Matrix.map_mul, hc, dg, dg, fromBlocks_map, Matrix.map_zero _ (map_zero f)]

lemma inducedMatrix_congr₂ {ρ' : G → Matrix (Fin m) (Fin m) A} (hoff : ∀ g ∈ H, g ∉ K → g * c ∈ K)
    (hcgc : ∀ g ∈ K, c * g * c ∈ K) (he : ∀ g ∈ K, ρ g = ρ' g) {g : G} (hg : g ∈ H) :
    rr K c ρ g = rr K c ρ' g := by
  by_cases gK : g ∈ K
  · rw [inducedMatrix_of_mem _ gK, inducedMatrix_of_mem _ gK, dg, dg, he g gK, he _ (hcgc g gK)]
  · rw [inducedMatrix_of_not_mem _ gK, inducedMatrix_of_not_mem _ gK, dg, dg, he _ (hoff g hg gK), he _ (hcgc _ (hoff g hg gK))]

end
end NormFunctor.GrA

end
end
