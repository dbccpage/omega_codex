import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriKernels.PolynomialImage
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
section

open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)

namespace NearbyCycles

theorem lPow_holds : PhiModuleTheory.PartialProductPolynomials.IntegralAfterPrimePower := by
  intro l _ E s hs
  set M : ℝ := ∑ x ∈ s, ‖x‖ + 1 with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨A, hA⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hM0) (LocalLiftingRing.norm_l (l := l))
  refine ⟨A, fun x hx => LocalLiftingRing.mem_coefficientRing_iff.2 ⟨mul_mem (pow_mem (natCast_mem E l) A) (hs x hx), ?_⟩⟩
  have hxM : ‖x‖ ≤ M := by
    have := Finset.single_le_sum (f := fun y : Ql l => ‖y‖) (fun y _ => norm_nonneg y) hx
    linarith
  rw [norm_mul, norm_pow]
  calc ‖(l : Ql l)‖ ^ A * ‖x‖ ≤ M⁻¹ * M :=
        mul_le_mul hA.le hxM (norm_nonneg _) (inv_pos.2 hM0).le
    _ = 1 := inv_mul_cancel₀ hM0.ne'

end NearbyCycles
end
section

open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open scoped Classical

noncomputable section
namespace NearbyCycles.HeckePolynomialSubstitution
open Classicality PhiModuleTheory.PartialProductPolynomials
variable {l : ℕ} [Fact l.Prime]

theorem vieta_coeff_prod_X_sub_C (N k : ℕ) : MvPolynomial.map (algebraMap ℚ (Ql l)) (cfT N k) =
    (∏ b : Fin N, (Polynomial.X - Polynomial.C (MvPolynomial.X (Sum.inl b) : MvPolynomial (Fin N ⊕ Fin N) (Ql l)))).coeff k := by
  have hm : (Finset.univ : Finset (Fin N)).val.map (fun b => (Polynomial.X - Polynomial.C (MvPolynomial.X (Sum.inl b) : MvPolynomial (Fin N ⊕ Fin N) (Ql l)))) =
      ((Finset.univ : Finset (Fin N)).val.map (fun b => (MvPolynomial.X (Sum.inl b) : MvPolynomial (Fin N ⊕ Fin N) (Ql l)))).map (fun t => Polynomial.X - Polynomial.C t) := by
    rw [Multiset.map_map]; rfl
  rw [Finset.prod_eq_multiset_prod, hm]
  unfold cfT
  split_ifs with h
  · rw [Multiset.prod_X_sub_C_coeff _ (by simpa using h)]
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, Finset.esymm_map_val]
    simp [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.rename_X, MvPolynomial.map_X]
  · rw [map_zero, eq_comm]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]
    simp; omega

theorem prod_fac {R : Type} [CommRing R] (N : ℕ) (f g h : Fin N → R) (hfg : ∀ b, f b * g b = h b) :
    ∏ b : Fin N, (Polynomial.X * Polynomial.C (f b) - Polynomial.C (h b)) =
      Polynomial.C (∏ b : Fin N, f b) * ∏ b : Fin N, (Polynomial.X - Polynomial.C (g b)) := by
  rw [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [← hfg b, map_mul]; ring

theorem partialProduct_succ (N : ℕ) (b : Fin N) : (thP N (b.val + 1) : MvPolynomial (Fin N ⊕ Fin N) (Ql l)) =
    thP N b.val * MvPolynomial.X (Sum.inl b) := by
  unfold thP
  have hx : (MvPolynomial.X (Sum.inl b) : MvPolynomial (Fin N ⊕ Fin N) (Ql l)) =
      ∏ b' : Fin N, if b = b' then MvPolynomial.X (Sum.inl b) else 1 := by simp
  rw [hx, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b' _ => ?_
  by_cases h1 : b'.val < b.val
  · have h2 : b ≠ b' := fun e => by subst e; omega
    simp [h1, h2, show b'.val < b.val + 1 by omega]
  · by_cases h2 : b = b'
    · subst h2; simp
    · have h3 : ¬ b'.val < b.val + 1 := fun h => h2 (Fin.ext (by omega))
      simp [h1, h2, h3]

theorem substitution_C_mul_X (E : Cf l) (N : ℕ) (ψ : ℕ → Ql l) (x : OE E) (k : Fin (N + 1)) :
    hP E N ψ (MvPolynomial.C x * MvPolynomial.X k) = MvPolynomial.C ((x : Ql l) * (ψ k.val)⁻¹) * thP N k.val := by
  simp [hP, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', map_mul, mul_assoc]

end NearbyCycles.HeckePolynomialSubstitution

namespace NearbyCycles
open PhiModuleTheory.PartialProductPolynomials

theorem polS_holds : PhiModuleTheory.PartialProductPolynomials.CharPolyCoeffPolynomial := by
  intro l _ E N ψ lam c k₀ hψ hlam hmem hc
  let a : Fin N → OE E := fun b => ⟨lam * ψ b.val, hmem _ (by omega)⟩
  let a' : Fin N → OE E := fun b => ⟨lam * ψ (b.val + 1), hmem _ (by omega)⟩
  let Q : Polynomial (MvPolynomial (Fin (N + 1)) (OE E)) := ∏ b : Fin N,
    (Polynomial.X * Polynomial.C (MvPolynomial.C (a b) * MvPolynomial.X b.castSucc) -
      Polynomial.C (MvPolynomial.C (a' b) * MvPolynomial.X b.succ))
  refine ⟨∏ b : Fin N, MvPolynomial.C (a b) * MvPolynomial.X b.castSucc, MvPolynomial.C ⟨c, hc⟩ * Q.coeff k₀, ?_, ?_⟩
  · have hA : ∀ b : Fin N, hP E N ψ (MvPolynomial.C (a b) * MvPolynomial.X b.castSucc) = MvPolynomial.C lam * thP N b.val := by
      intro b
      rw [HeckePolynomialSubstitution.substitution_C_mul_X]
      have : lam * ψ b.val * (ψ b.val)⁻¹ = lam := by field_simp [hψ b.val (by omega)]
      simp only [a, Fin.val_castSucc, this]
    have hB : ∀ b : Fin N, hP E N ψ (MvPolynomial.C (a' b) * MvPolynomial.X b.succ) = MvPolynomial.C lam * thP N (b.val + 1) := by
      intro b
      rw [HeckePolynomialSubstitution.substitution_C_mul_X]
      have : lam * ψ (b.val + 1) * (ψ (b.val + 1))⁻¹ = lam := by field_simp [hψ (b.val + 1) (by omega)]
      simp only [a', Fin.val_succ, this]
    have hQ : Q.map (hP E N ψ) = Polynomial.C (∏ b : Fin N, MvPolynomial.C lam * thP N b.val) *
        ∏ b : Fin N, (Polynomial.X - Polynomial.C (MvPolynomial.X (Sum.inl b))) := by
      rw [← HeckePolynomialSubstitution.prod_fac N _ _ (fun b => MvPolynomial.C lam * thP N (b.val + 1))
        (fun b => by rw [HeckePolynomialSubstitution.partialProduct_succ]; ring)]
      simp only [Q, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, hA, hB]
    rw [map_mul, map_prod, ← Polynomial.coeff_map, hQ, Polynomial.coeff_C_mul, HeckePolynomialSubstitution.vieta_coeff_prod_X_sub_C]
    simp only [hA]
    simp only [hP, MvPolynomial.eval₂Hom_C, RingHom.coe_comp, Function.comp_apply, Subring.coe_subtype]
    ring
  · intro u hu
    have hne : ∀ j ≤ N, ψ j * u j ≠ 0 := fun j hj => mul_ne_zero (hψ j hj) (hu j hj)
    set φ := MvPolynomial.eval₂Hom (OE E).subtype (fun k : Fin (N + 1) => u k.val) with hφ
    have hA : ∀ b : Fin N, φ (MvPolynomial.C (a b) * MvPolynomial.X b.castSucc) = lam * ψ b.val * u b.val := by
      intro b; simp [φ, a]
    have hB : ∀ b : Fin N, φ (MvPolynomial.C (a' b) * MvPolynomial.X b.succ) = lam * ψ (b.val + 1) * u (b.val + 1) := by
      intro b; simp [φ, a']
    have hQ : Q.map φ = Polynomial.C (∏ b : Fin N, lam * ψ b.val * u b.val) *
        ∏ b : Fin N, (Polynomial.X - Polynomial.C (ψ (b.val + 1) * u (b.val + 1) / (ψ b.val * u b.val))) := by
      rw [← HeckePolynomialSubstitution.prod_fac N _ _ (fun b => lam * ψ (b.val + 1) * u (b.val + 1))
        (fun b => by
          have h1 := hψ b.val (by omega); have h2 := hu b.val (by omega); field_simp)]
      simp only [Q, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, hA, hB]
    have hp : MvPolynomial.eval₂ (OE E).subtype (fun k : Fin (N + 1) => u k.val)
        (∏ b : Fin N, MvPolynomial.C (a b) * MvPolynomial.X b.castSucc) = ∏ b : Fin N, lam * ψ b.val * u b.val := by
      rw [← MvPolynomial.coe_eval₂Hom, ← hφ, map_prod]
      exact Finset.prod_congr rfl fun b _ => hA b
    refine ⟨?_, ?_⟩
    · rw [hp, Finset.prod_ne_zero_iff]
      intro b _
      rw [mul_assoc]; exact mul_ne_zero hlam (hne b.val (by omega))
    · rw [hp, ← MvPolynomial.coe_eval₂Hom, ← hφ, map_mul, ← Polynomial.coeff_map, hQ, Polynomial.coeff_C_mul]
      simp [φ]
      ring

end NearbyCycles
end
end
section

open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open scoped Classical

noncomputable section
namespace NearbyCycles.HeckePolynomialEvaluation
open PhiModuleTheory.PartialProductPolynomials

variable {l : ℕ} [Fact l.Prime]

theorem partialProduct_succ_eq (N : ℕ) (a : Fin N) :
    thP (l := l) N (a.val + 1) = thP N a.val * MvPolynomial.X (Sum.inl a) := by
  have h1 : (MvPolynomial.X (Sum.inl a) : MvPolynomial (Fin N ⊕ Fin N) (Ql l)) =
      ∏ b : Fin N, if b = a then MvPolynomial.X (Sum.inl b) else 1 := by simp
  rw [h1, thP, thP, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  by_cases h : b = a
  · subst h; simp
  · have : b.val ≠ a.val := fun e => h (Fin.ext e)
    by_cases hb : b.val < a.val
    · simp [hb, h, show b.val < a.val + 1 by omega]
    · simp [hb, h, show ¬ b.val < a.val + 1 by omega]

section
variable (E : Cf l) (N : ℕ) (ψ : ℕ → Ql l)

theorem hP_C (o : OE E) : hP E N ψ (MvPolynomial.C o) = MvPolynomial.C (o : Ql l) := by
  simp [hP]

theorem hP_X (k : Fin (N + 1)) :
    hP E N ψ (MvPolynomial.X k) = MvPolynomial.C (ψ k.val)⁻¹ * thP N k.val := by
  simp [hP]

def mU (lam : Ql l) (hl : ∀ j ≤ N, lam * ψ j ∈ OE E) (j : Fin (N + 1)) : MvPolynomial (Fin (N + 1)) (OE E) :=
  MvPolynomial.C ⟨lam * ψ j.val, hl j.val (Nat.lt_succ_iff.1 j.2)⟩ * MvPolynomial.X j

theorem hP_mU (lam : Ql l) (hl : ∀ j ≤ N, lam * ψ j ∈ OE E) (hψ : ∀ j ≤ N, ψ j ≠ 0) (j : Fin (N + 1)) :
    hP E N ψ (mU E N ψ lam hl j) = MvPolynomial.C lam * thP N j.val := by
  have h0 : ψ j.val ≠ 0 := hψ j.val (Nat.lt_succ_iff.1 j.2)
  rw [mU, map_mul, hP_C, hP_X, ← mul_assoc, ← MvPolynomial.C_mul]
  congr 2
  field_simp

theorem ev_mU (lam : Ql l) (hl : ∀ j ≤ N, lam * ψ j ∈ OE E) (u : ℕ → Ql l) (j : Fin (N + 1)) :
    MvPolynomial.eval₂ (OE E).subtype (fun k => u k.val) (mU E N ψ lam hl j) = lam * ψ j.val * u j.val := by
  simp [mU]

end

section
variable (E : Cf l) (N : ℕ) (ψ : ℕ → Ql l) (lam : Ql l) (hl : ∀ j ≤ N, lam * ψ j ∈ OE E)

def pP (a b : Fin N) : MvPolynomial (Fin (N + 1)) (OE E) := mU E N ψ lam hl a.castSucc * mU E N ψ lam hl b.castSucc

def pD (qo : OE E) (a b : Fin N) : MvPolynomial (Fin (N + 1)) (OE E) :=
  mU E N ψ lam hl a.succ * mU E N ψ lam hl b.castSucc - MvPolynomial.C qo * (mU E N ψ lam hl a.castSucc * mU E N ψ lam hl b.succ)

theorem substitution_difference (hψ : ∀ j ≤ N, ψ j ≠ 0) (qo : OE E) (a b : Fin N) :
    hP E N ψ (pD E N ψ lam hl qo a b) = hP E N ψ (pP E N ψ lam hl a b) *
      (MvPolynomial.X (Sum.inl a) - MvPolynomial.C (qo : Ql l) * MvPolynomial.X (Sum.inl b)) := by
  simp only [pD, pP, map_sub, map_mul, hP_C, hP_mU E N ψ lam hl hψ, Fin.val_succ, Fin.val_castSucc, partialProduct_succ_eq]
  ring

theorem eval_pairProduct (u : ℕ → Ql l) (a b : Fin N) :
    MvPolynomial.eval₂ (OE E).subtype (fun k => u k.val) (pP E N ψ lam hl a b) =
      (lam * ψ a.val * u a.val) * (lam * ψ b.val * u b.val) := by
  simp [pP, ev_mU]

theorem eval_pairDifference (hψ : ∀ j ≤ N, ψ j ≠ 0) (u : ℕ → Ql l) (hu : ∀ j ≤ N, u j ≠ 0) (qo : OE E) (a b : Fin N) :
    MvPolynomial.eval₂ (OE E).subtype (fun k => u k.val) (pD E N ψ lam hl qo a b) =
      MvPolynomial.eval₂ (OE E).subtype (fun k => u k.val) (pP E N ψ lam hl a b) *
        (ψ (a.val + 1) * u (a.val + 1) / (ψ a.val * u a.val) - (qo : Ql l) * (ψ (b.val + 1) * u (b.val + 1) / (ψ b.val * u b.val))) := by
  have h1 : ψ a.val ≠ 0 := hψ _ a.2.le
  have h2 : ψ b.val ≠ 0 := hψ _ b.2.le
  have h3 : u a.val ≠ 0 := hu _ a.2.le
  have h4 : u b.val ≠ 0 := hu _ b.2.le
  rw [eval_pairProduct]
  simp only [pD, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, ev_mU, Fin.val_succ,
    Fin.val_castSucc, Subring.coe_subtype]
  field_simp

end

theorem map_eq_prod_offDiag_pow (N : ℕ) (q : ℚ) (e : ℕ) :
    MvPolynomial.map (algebraMap ℚ (Ql l)) (Classicality.offDiagonalThetaProduct N q ^ e) =
      (∏ z ∈ (Finset.univ : Finset (Fin N)).offDiag,
        (MvPolynomial.X (Sum.inl z.1) - MvPolynomial.C (q : Ql l) * MvPolynomial.X (Sum.inl z.2))) ^ e := by
  simp [Classicality.offDiagonalThetaProduct, map_prod, MvPolynomial.smul_eq_C_mul]

end NearbyCycles.HeckePolynomialEvaluation

namespace NearbyCycles

open PhiModuleTheory.PartialProductPolynomials NearbyCycles.HeckePolynomialEvaluation in
theorem polD_holds : PhiModuleTheory.PartialProductPolynomials.RootDifferenceProductPolynomial := by
  intro l _ E N ψ lam c q e hψ hlam hl hc hq
  let qo : OE E := ⟨q, hq⟩
  let co : OE E := ⟨c, hc⟩
  refine ⟨(∏ z ∈ (Finset.univ : Finset (Fin N)).offDiag, pP E N ψ lam hl z.1 z.2) ^ e,
    MvPolynomial.C co * (∏ z ∈ (Finset.univ : Finset (Fin N)).offDiag, pD E N ψ lam hl qo z.1 z.2) ^ e, ?_, ?_⟩
  · rw [map_eq_prod_offDiag_pow, map_mul, map_pow, map_pow, map_prod, map_prod, hP_C]
    simp only [substitution_difference E N ψ lam hl hψ qo]
    rw [Finset.prod_mul_distrib, mul_pow]
    ring
  · intro u hu
    have hP0 : ∀ z ∈ (Finset.univ : Finset (Fin N)).offDiag,
        MvPolynomial.eval₂ (OE E).subtype (fun k => u k.val) (pP E N ψ lam hl z.1 z.2) ≠ 0 := by
      intro z _
      rw [eval_pairProduct]
      have h1 : ψ z.1.val ≠ 0 := hψ _ z.1.2.le
      have h2 : ψ z.2.val ≠ 0 := hψ _ z.2.2.le
      have h3 : u z.1.val ≠ 0 := hu _ z.1.2.le
      have h4 : u z.2.val ≠ 0 := hu _ z.2.2.le
      positivity
    refine ⟨?_, ?_⟩
    · rw [MvPolynomial.eval₂_pow, MvPolynomial.eval₂_prod]
      exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 hP0)
    · simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_prod, MvPolynomial.eval₂_C,
        eval_pairDifference E N ψ lam hl hψ u hu qo, Finset.prod_mul_distrib, mul_pow, Subring.coe_subtype]
      ring

end NearbyCycles

end
end
