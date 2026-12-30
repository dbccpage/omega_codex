import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.WeightZeroStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.EigenformStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.LocalHeckeElements
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace IwahoriRelationTwist
open UnitarySimilitudeShimura.E
variable {l : ℕ} [Fact l.Prime] {N : ℕ}

theorem aeval_conj {R A : Type} [CommRing R] [Ring A] [Algebra R A] (u : Aˣ) (a : A) (p : R[X]) :
    aeval ((u : A) * a * ↑u⁻¹) p = u * aeval a p * ↑u⁻¹ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, add_mul]
  | monomial n c =>
    simp only [aeval_monomial, Units.conj_pow]
    calc algebraMap R A c * (↑u * a ^ n * ↑u⁻¹) = (algebraMap R A c * ↑u) * a ^ n * ↑u⁻¹ := by
          simp only [mul_assoc]
      _ = ↑u * (algebraMap R A c * a ^ n) * ↑u⁻¹ := by rw [Algebra.commutes]; simp only [mul_assoc]

theorem nil_conj {A : Type} [Ring A] (u : Aˣ) {b : A} (h : IsNilpotent b) : IsNilpotent ((u : A) * b * ↑u⁻¹) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [Units.conj_pow, hn, mul_zero, zero_mul]⟩

theorem iwahoriCongruence_of_iso {k : Fld} {P : Ideal Zb} {ι : Ql l ≃+* ℂ} {r r' : Rep N (Ol l)} {H : ℂ[X]}
    (e : Iso (Gal k) (gen r') (gen r)) (h : IwN ι k P r' H) : IwN ι k P r H := by
  obtain ⟨Y, hY⟩ := e
  refine ⟨fun φ hφ => ?_, fun s hs => ?_⟩
  · rw [hY _ (inv_mem hφ.1), Units.val_mul, Units.val_mul, aeval_conj]
    exact nil_conj Y (h.1 φ hφ)
  · rw [hY _ hs.2, Units.val_mul, Units.val_mul]
    have key : ∀ (u : (Matrix (Fin N) (Fin N) (Ql l))ˣ) (b : Matrix (Fin N) (Fin N) (Ql l)),
        (u : Matrix (Fin N) (Fin N) (Ql l)) * b * ((u⁻¹ : (Matrix (Fin N) (Fin N) (Ql l))ˣ) : Matrix (Fin N) (Fin N) (Ql l)) - 1
          = (u : Matrix (Fin N) (Fin N) (Ql l)) * (b - 1) *
            ((u⁻¹ : (Matrix (Fin N) (Fin N) (Ql l))ˣ) : Matrix (Fin N) (Fin N) (Ql l)) := fun u b => by
      rw [mul_sub, sub_mul, mul_one, Units.mul_inv]
    rw [key]
    exact nil_conj Y (h.2 s hs)

theorem nil_smul {K A : Type} [Field K] [Ring A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]
    {c : K} (hc : c ≠ 0) {b : A} (h : IsNilpotent (c • b)) : IsNilpotent b := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  rw [_root_.smul_pow] at hn
  exact (smul_eq_zero.1 hn).resolve_left (pow_ne_zero _ hc)

theorem iwahoriCongruence_of_C_mul {k : Fld} {P : Ideal Zb} {ι : Ql l ≃+* ℂ} {r : Rep N (Ol l)} {H : ℂ[X]} {κ : ℂ} (hκ : κ ≠ 0)
    (h : IwN ι k P r (Polynomial.C κ * H)) : IwN ι k P r H := by
  refine ⟨fun φ hφ => ?_, h.2⟩
  have e := h.1 φ hφ
  rw [Polynomial.map_mul, map_C, map_mul, aeval_C, ← Algebra.smul_def] at e
  exact nil_smul (by simpa using hκ) e

theorem iwahoriCongruence_twist {k : Fld} {P : Ideal Zb} (ι : Ql l ≃+* ℂ) (f : G → (Ol l)ˣ) (r : Rep N (Ol l)) (β : Fin N → ℂ)
    (z : ℂ) (h : IwN ι k P r (∏ i, (X - Polynomial.C (z * β i)))) (hu : ∀ g ∈ Ine P ⊓ Gal k, f g = 1)
    (hz : ∀ φ, IsFrob k P φ → ι ((f φ⁻¹ : Ol l) : Ql l) * z = 1) : IwN ι k P (tw f r) (∏ i, (X - Polynomial.C (β i))) := by
  refine ⟨fun φ hφ => ?_, fun s hs => ?_⟩
  · have e := h.1 φ hφ
    rw [gen_tw]
    set c : Ql l := ((f φ⁻¹ : Ol l) : Ql l)
    have hcz : c * ι.symm z = 1 := by
      apply ι.injective
      rw [map_mul, RingEquiv.apply_symm_apply, map_one]
      exact hz φ hφ
    have e1 : map ι.symm.toRingHom (∏ i, (X - Polynomial.C (β i))) = ∏ i, (X - Polynomial.C (ι.symm (β i))) := by
      simp [Polynomial.map_prod]
    have e0 : map ι.symm.toRingHom (∏ i, (X - Polynomial.C (z * β i))) =
        ∏ i, (X - Polynomial.C (ι.symm z * ι.symm (β i))) := by
      simp [Polynomial.map_prod]
    rw [e0] at e
    rw [e1, show c • (gen r φ⁻¹).val = aeval (gen r φ⁻¹).val (Polynomial.C c * X) by simp [Algebra.smul_def],
      ← aeval_comp, EichlerShimuraTwist.poly_scale _ c _ hcz, map_mul, aeval_C, ← Algebra.smul_def]
    obtain ⟨n, hn⟩ := e
    exact ⟨n, by rw [_root_.smul_pow, hn, smul_zero]⟩
  · rw [gen_tw, hu s hs]
    simpa using h.2 s hs

end IwahoriRelationTwist
end EichlerShimuraIwahori
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.FrobeniusTraceCongruence₂
open EichlerShimuraIwahori.FrobeniusTraceCongruence (SplitInverseFrobeniusElements split_ne)

variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {n : ℕ}

def trunc (n : ℕ) (u : ℕ → Ol p) : ℕ → Ol p := fun e => if e < n + 2 then u e else 0

theorem tr_frob {S : Finset (Pl k)} {lam : Pl k → Multiset ℂ} {c : Ix (n + 1) S → Ol p}
    {ρ : Rep (n + 1) (Ol p)} (hc : IsEv ι lam c) {u : Pl k} (v : UnitarySimilitudeShimura.Over k u) (hu : u ∉ S) (hs : cP u ≠ u)
    {φ : G} (hφ : IsFrob k v.P φ) (hF : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P ρ (NormalizedHeckePolynomial (n + 1) u (lam u))) :
    (ρ φ⁻¹).val.trace = c (⟨u, hu, hs⟩, ⟨1, by omega⟩) := by
  refine Subtype.ext (ι.injective ?_)
  have t := Crystallinity.CrystallineDefiniteCongruences.tr_ev ι (Nat.succ_pos n) (hc (⟨u, hu, hs⟩, ⟨1, by omega⟩)).1 (hF.2 φ hφ)
  rw [TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.gen_tr] at t
  rw [(hc _).2]
  exact t

theorem cong {E₀ : Fld} {m : ℕ} {S₁ : Finset (Pl k)} {lam : Pl k → Multiset ℂ} {a : Ix (n + 1) S₁ → Ol p}
    {u : ℕ → Ol p} {r : Rep (n + 1) (Ol p)} (hE : IsEv ι lam a)
    (hr : ∀ (x : Pl k) (v : UnitarySimilitudeShimura.Over k x), x ∉ S₁ → UnitarySimilitudeShimura.SplitE E₀ x → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) x (lam x)))
    {J : Type} {lam' : J → Pl k → Multiset ℂ} {c : J → Ix (n + 1) S₁ → Ol p} {u' : J → ℕ → Ol p}
    {ρ : J → Rep (n + 1) (Ol p)} (hj : ∀ j, IsEv ι (lam' j) (c j))
    (hρ : ∀ j (x : Pl k) (v : UnitarySimilitudeShimura.Over k x), x ∉ S₁ → UnitarySimilitudeShimura.SplitE E₀ x →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P (ρ j) (NormalizedHeckePolynomial (n + 1) x (lam' j x)))
    (hq : ∀ Q : MvPolynomial (Ix (n + 1) S₁ ⊕ Fin (n + 2)) (Ol p),
      (∀ j, MvPolynomial.eval (Sum.elim (c j) fun i : Fin (n + 2) => u' j i) Q = 0) →
      (p : Ol p) ^ m ∣ MvPolynomial.eval (Sum.elim a fun i : Fin (n + 2) => u i) Q)
    (Q : MvPolynomial (SplitInverseFrobeniusElements k E₀ (S₁ : Set (Pl k)) ⊕ ℕ) (Ol p))
    (hQ : ∀ j, MvPolynomial.eval (Sum.elim (fun g : SplitInverseFrobeniusElements k E₀ (S₁ : Set (Pl k)) => (ρ j g).val.trace)
      (trunc n (u' j))) Q = 0) :
    (p : Ol p) ^ m ∣ MvPolynomial.eval (Sum.elim (fun g : SplitInverseFrobeniusElements k E₀ (S₁ : Set (Pl k)) => (r g).val.trace)
      (trunc n u)) Q := by
  have key : ∀ g : SplitInverseFrobeniusElements k E₀ (S₁ : Set (Pl k)), ∃ x : Ix (n + 1) S₁, ∀ (lam : Pl k → Multiset ℂ)
      (c : Ix (n + 1) S₁ → Ol p) (σ : Rep (n + 1) (Ol p)), IsEv ι lam c →
      (∀ (x : Pl k) (v : UnitarySimilitudeShimura.Over k x), x ∉ S₁ → UnitarySimilitudeShimura.SplitE E₀ x → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P σ (NormalizedHeckePolynomial (n + 1) x (lam x))) →
      (σ g).val.trace = c x := by
    rintro ⟨_, x, v, φ, ⟨h1, h2⟩, h3, rfl⟩
    have h1' : x ∉ S₁ := fun h => h1 (Finset.mem_coe.2 h)
    exact ⟨_, fun lam c σ hc hF => tr_frob ι hc v h1' (split_ne h2) h3 (hF x v h1' h2)⟩
  choose F hF using key
  let B : SplitInverseFrobeniusElements k E₀ (S₁ : Set (Pl k)) ⊕ ℕ → MvPolynomial (Ix (n + 1) S₁ ⊕ Fin (n + 2)) (Ol p) :=
    Sum.elim (fun g => MvPolynomial.X (Sum.inl (F g)))
      fun e => if h : e < n + 2 then MvPolynomial.X (Sum.inr ⟨e, h⟩) else 0
  have e : ∀ (lam : Pl k → Multiset ℂ) (c : Ix (n + 1) S₁ → Ol p) (w : ℕ → Ol p) (σ : Rep (n + 1) (Ol p)),
      IsEv ι lam c →
      (∀ (x : Pl k) (v : UnitarySimilitudeShimura.Over k x), x ∉ S₁ → UnitarySimilitudeShimura.SplitE E₀ x → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P σ (NormalizedHeckePolynomial (n + 1) x (lam x))) →
      MvPolynomial.eval (Sum.elim (fun g : SplitInverseFrobeniusElements k E₀ (S₁ : Set (Pl k)) => (σ g).val.trace) (trunc n w)) Q =
        MvPolynomial.eval (Sum.elim c fun i : Fin (n + 2) => w i) (MvPolynomial.bind₁ B Q) := by
    intro lam c w σ hc hF'
    rw [show MvPolynomial.eval (Sum.elim c fun i : Fin (n + 2) => w i) (MvPolynomial.bind₁ B Q) =
      MvPolynomial.eval (fun i => MvPolynomial.eval (Sum.elim c fun i : Fin (n + 2) => w i) (B i)) Q from
      MvPolynomial.eval₂Hom_bind₁ _ _ _ _]
    refine congrArg (fun x => MvPolynomial.eval x Q) (funext fun i => ?_)
    rcases i with g | e
    · simp [B, hF g lam c σ hc hF']
    · simp only [B, Sum.elim_inr, trunc]
      split_ifs <;> simp
  rw [e lam a u r hE hr]
  exact hq _ fun j => by rw [← e (lam' j) (c j) (u' j) (ρ j) (hj j) (hρ j)]; exact hQ j

end EichlerShimuraIwahori.FrobeniusTraceCongruence₂
end
end
