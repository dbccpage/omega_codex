import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.MultiplierConjugation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.BlockPath
section

open scoped Matrix Classical
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.PseudoRepStatements

section Formulas
variable {A : Type} [CommRing A] (m : ℕ)

def hankelMatrix (hv : ℕ → A) : Matrix (Fin m) (Fin m) A := Matrix.of fun a b => hv ((a : ℕ) + b)
def hankelRightHandSide (hv : ℕ → A) : Fin m → A := fun a => hv ((a : ℕ) + m)
def dsc (hv : ℕ → A) : A := (hankelMatrix m hv).det
def hankelScaledCharpolyCoeff (hv : ℕ → A) : Fin m → A := -((hankelMatrix m hv).adjugate *ᵥ hankelRightHandSide m hv)
def cfn (hv : ℕ → A) (i : ℕ) : A := if hi : i < m then hankelScaledCharpolyCoeff m hv ⟨i, hi⟩ else dsc m hv
def hankelScaledCharpoly (hv : ℕ → A) : A[X] := ∑ i ∈ Finset.range (m + 1), C (cfn m hv i) * X ^ i
def adjugateTracePolynomial (hv wv : ℕ → A) : A[X] :=
  ∑ k ∈ Finset.range m, X ^ k * ∑ i ∈ Finset.Ioc k m, C (cfn m hv i * wv (i - k - 1))
def gam (hv : ℕ → A) (wv : Fin m → Fin m → ℕ → A) : Matrix (Fin m) (Fin m) A[X] :=
  Matrix.of fun a b => adjugateTracePolynomial m hv (wv a b)
def hvT (τ : G → A) (h : G) : ℕ → A := fun n => τ (h ^ n)
def wordValueFamily (τ : G → A) (h : G) (γ γ' : Fin m → G) (g : G) : Fin m → Fin m → ℕ → A :=
  fun a b n => τ (FramedDeformation.DefiniteSystemTruncation.conditionalWord (γ' a) (γ b * h ^ n) true g)
def gammaWordMatrix (τ : G → A) (h : G) (γ γ' : Fin m → G) (g : G) : Matrix (Fin m) (Fin m) A[X] :=
  gam m (hvT τ h) (wordValueFamily m τ h γ γ' g)
def fMul (τ : G → A) (h : G) (γ γ' : Fin m → G) (g g' : G) : Matrix (Fin m) (Fin m) A[X] :=
  gammaWordMatrix m τ h γ γ' g * (gammaWordMatrix m τ h γ γ' 1).adjugate * gammaWordMatrix m τ h γ γ' g' -
    (gammaWordMatrix m τ h γ γ' 1).det • gammaWordMatrix m τ h γ γ' (g * g')
def traceDefectPolynomial (τ : G → A) (h : G) (γ γ' : Fin m → G) (g : G) : A[X] :=
  ((gammaWordMatrix m τ h γ γ' 1).adjugate * gammaWordMatrix m τ h γ γ' g).trace - (gammaWordMatrix m τ h γ γ' 1).det * C (τ g)
def nId : ℕ := m * m + 2 * m + 2
def gmM {K : Type} [CommRing K] (U V : Fin m → Matrix (Fin m) (Fin m) K) (P Z : Matrix (Fin m) (Fin m) K) :
    Matrix (Fin m) (Fin m) K := Matrix.of fun a b => (U a * Z * V b * P).trace
end Formulas

def trF {l : ℕ} [Fact l.Prime] {m : ℕ} (E' : Cf l) {J : Type} (H : Subgroup G)
    (r : J → G → Matrix (Fin m) (Fin m) (Ql l)) (w : G) : FramedDeformation.DefiniteSystemTruncation.trA E' H r :=
  if hw : w ∈ H then FramedDeformation.DefiniteSystemTruncation.trE E' H r ⟨w, hw⟩ else 0

def trR {l : ℕ} [Fact l.Prime] {m : ℕ} {E' : Cf l} (R' : G → Matrix (Fin m) (Fin m) (OE E')) (w : G) : OE E' :=
  (R' w).trace

namespace T
def AdjOne : Prop := ∀ (K : Type) [Field K] (m : ℕ) (B : Matrix (Fin m) (Fin m) K), B.det = 0 →
  ∃ x w : Fin m → K, B.adjugate = Matrix.vecMulVec x w
def GamId : Prop := ∀ (K : Type) [CommRing K] (m : ℕ) (x w : Fin m → K)
  (U V : Fin m → Matrix (Fin m) (Fin m) K) (Y Y' : Matrix (Fin m) (Fin m) K),
  gmM m U V (Matrix.vecMulVec x w) Y * (gmM m U V (Matrix.vecMulVec x w) 1).adjugate *
      gmM m U V (Matrix.vecMulVec x w) Y' =
    (gmM m U V (Matrix.vecMulVec x w) 1).det • gmM m U V (Matrix.vecMulVec x w) (Y * Y') ∧
  ((gmM m U V (Matrix.vecMulVec x w) 1).adjugate * gmM m U V (Matrix.vecMulVec x w) Y).trace =
    (gmM m U V (Matrix.vecMulVec x w) 1).det * Y.trace
def AdjExp : Prop := ∀ (K : Type) [Field K] (m : ℕ) (B : Matrix (Fin m) (Fin m) K) (t : K),
  (Matrix.scalar (Fin m) t - B).adjugate =
    ∑ k ∈ Finset.range m, t ^ k • ∑ i ∈ Finset.Ioc k m, B.charpoly.coeff i • B ^ (i - k - 1)
def HankelCayleyHamiltonCramer : Prop := ∀ (K : Type) [CommRing K] (m : ℕ) (B : Matrix (Fin m) (Fin m) K) (i : Fin m),
  hankelScaledCharpolyCoeff m (fun n => (B ^ n).trace) i = dsc m (fun n => (B ^ n).trace) * B.charpoly.coeff i
def HankelVandermonde : Prop := ∀ (K : Type) [Field K] (m : ℕ) (B : Matrix (Fin m) (Fin m) K) (t : Fin m → K),
  B.charpoly = ∏ i, (X - C (t i)) → dsc m (fun n => (B ^ n).trace) = (Matrix.vandermonde t).det ^ 2
def DiscrSqEqVandermondeDetPow : Prop := ∀ (K : Type) [Field K] (m : ℕ) (t : Fin m → K),
  (∏ i, (X - C (t i))).discr ^ 2 = (Matrix.vandermonde t).det ^ 4
def DerRoot : Prop := ∀ (K : Type) [Field K] (m : ℕ) (t : Fin m → K) (i : Fin m),
  (∏ j, (X - C (t j))).derivative.eval (t i) = ∏ j ∈ Finset.univ.erase i, (t i - t j)
def DivTr : Prop := ∀ (S : Type) [CommRing S] (J K : Type) [Field K] (ev : J → S →+* K),
  (∀ s, (∀ j, ev j s = 0) → s = 0) → ∀ (m n : ℕ) (χ F : S[X]), χ.natDegree ≤ m → F.natDegree ≤ n →
  (∀ j, ev j (χ.coeff m) ≠ 0 → χ.map (ev j) ∣ F.map (ev j)) →
  ∃ Q : S[X], C (χ.coeff m) ^ (n + 2) * F = Q * χ
def GramBasisChoice : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
  (B : ι → Matrix (Fin m) (Fin m) (Ql l)) (x : Fin m → Ql l) (a b : ℕ), 0 < m → Fintype.card ι = m * m →
  (∀ i p q, ‖B i p q‖ ≤ 1) → (∀ p, ‖x p‖ ≤ 1) →
  ‖(l : Ql l)‖ ^ a ≤ ‖(Matrix.of fun i i' => (B i * B i').trace).det‖ → (∃ p, ‖(l : Ql l)‖ ^ b ≤ ‖x p‖) →
  ∃ σ : Fin m → ι, ‖(l : Ql l)‖ ^ (m * (a + b)) ≤ ‖(Matrix.of fun p q => (B (σ q) *ᵥ x) p).det‖
def NewtonLemmaIntegral : Prop := ∀ (l : ℕ) [Fact l.Prime] (E' : Cf l), FiniteDimensional ℚ_[l] E' →
  ∀ (f : (OE E')[X]) (t0 : OE E') (d : ℕ),
  ‖(l : Ql l)‖ ^ d ≤ ‖((f.derivative.eval t0 : OE E') : Ql l)‖ →
  ‖((f.eval t0 : OE E') : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (2 * d + 1) →
  ∃ t : OE E', f.eval t = 0 ∧ ‖((t - t0 : OE E') : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (d + 1)
def MapF : Prop := ∀ (A B : Type) [CommRing A] [CommRing B] (f : A →+* B) (m : ℕ) (τ : G → A) (h : G)
  (γ γ' : Fin m → G) (g g' : G),
  dsc m (hvT (f ∘ τ) h) = f (dsc m (hvT τ h)) ∧ hankelScaledCharpoly m (hvT (f ∘ τ) h) = (hankelScaledCharpoly m (hvT τ h)).map f ∧
  (∀ a b, fMul m (f ∘ τ) h γ γ' g g' a b = (fMul m τ h γ γ' g g' a b).map f) ∧
  traceDefectPolynomial m (f ∘ τ) h γ γ' g = (traceDefectPolynomial m τ h γ γ' g).map f
def TrId : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (E' : Cf l) (J : Type) (H : Subgroup G)
  (r : J → G → Matrix (Fin m) (Fin m) (Ql l)) (h : G) (γ γ' : Fin m → G),
  (∀ j, IsHom H (r j) ∧ r j 1 = 1) → h ∈ H → (∀ a, γ a ∈ H) → (∀ a, γ' a ∈ H) → ∀ g ∈ H, ∀ g' ∈ H,
  (∀ a b, ∃ Q, C (dsc m (hvT (trF E' H r) h)) ^ nId m * fMul m (trF E' H r) h γ γ' g g' a b =
      Q * hankelScaledCharpoly m (hvT (trF E' H r) h)) ∧
  ∃ Q, C (dsc m (hvT (trF E' H r) h)) ^ nId m * traceDefectPolynomial m (trF E' H r) h γ γ' g =
      Q * hankelScaledCharpoly m (hvT (trF E' H r) h)
end T

structure Dat {l : ℕ} [Fact l.Prime] (m : ℕ) (E' : Cf l) (H : Subgroup G)
    (R' : G → Matrix (Fin m) (Fin m) (OE E')) where
  h : G
  γ : Fin m → G
  γ' : Fin m → G
  t1 : OE E'
  V0 : Matrix (Fin m) (Fin m) (OE E')
  c : ℕ
  hH : h ∈ H
  γH : ∀ a, γ a ∈ H
  γ'H : ∀ a, γ' a ∈ H
  root : (hankelScaledCharpoly m (hvT (trR R') h)).eval t1 = 0
  der : ‖(l : Ql l)‖ ^ c ≤ ‖(((hankelScaledCharpoly m (hvT (trR R') h)).derivative.eval t1 : OE E') : Ql l)‖
  auxiliaryHypothesis₂ : ‖(l : Ql l)‖ ^ c ≤ ‖((dsc m (hvT (trR R') h) : OE E') : Ql l)‖
  g1b : ‖(l : Ql l)‖ ^ c ≤ ‖((((gammaWordMatrix m (trR R') h γ γ' 1).map (eval t1)).det : OE E') : Ql l)‖
  v0b : ‖(l : Ql l)‖ ^ c ≤ ‖((V0.det : OE E') : Ql l)‖
  exact : ∀ g ∈ H, V0 * ((gammaWordMatrix m (trR R') h γ γ' 1).map (eval t1)).adjugate *
      (gammaWordMatrix m (trR R') h γ γ' g).map (eval t1) * V0.adjugate =
    ((((gammaWordMatrix m (trR R') h γ γ' 1).map (eval t1)).det * V0.det) • R' g)

namespace T
def Setup : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (E' : Cf l) (a : ℕ) (H : Subgroup G)
  (R' : G → Matrix (Fin m) (Fin m) (OE E')), FiniteDimensional ℚ_[l] E' → 0 < m → IsHom H R' → R' 1 = 1 →
  (∃ g : Fin m × Fin m → G, (∀ i, g i ∈ H) ∧ ‖(l : Ql l)‖ ^ a ≤
    ‖(Matrix.of fun i i' => ((R' (g i * g i')).trace : Ql l)).det‖) →
  (∃ h ∈ H, ∃ t : Fin m → OE E', ‖(l : Ql l)‖ ^ a ≤ ‖(((R' h).charpoly.discr : OE E') : Ql l)‖ ∧
    (R' h).charpoly = ∏ i, (Polynomial.X - Polynomial.C (t i))) →
  Nonempty (Dat m E' H R')
def Core : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (E : Cf l) (H : Subgroup G)
  (R' : G → Matrix (Fin m) (Fin m) (OE E)), FiniteDimensional ℚ_[l] E → 0 < m → IsHom H R' → R' 1 = 1 →
  ∀ D : Dat m E H R',
  ∃ (e s : ℕ) (u v : Fin s → G) (c : Fin s → Bool) (Φ : (Fin s → Ql l) → Matrix (Fin m) (Fin m) (Ql l)),
    ∀ (E' : Cf l), E ≤ E' → FiniteDimensional ℚ_[l] E' → ∀ (k M : ℕ), e ≤ k → e ≤ M → ∀ τ : G → Trc E' k,
      (∀ w ∈ H, ∃ o : OE E', FramedDeformation.DefiniteSystemTruncation.mkT E' k o = τ w ∧
        ‖(o : Ql l) - (((R' w).trace : OE E) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ M) →
      (∀ g ∈ H, ∀ g' ∈ H, ∀ a b, ∃ Q, C (dsc m (hvT τ D.h)) ^ nId m * fMul m τ D.h D.γ D.γ' g g' a b =
        Q * hankelScaledCharpoly m (hvT τ D.h)) →
      (∀ g ∈ H, ∃ Q, C (dsc m (hvT τ D.h)) ^ nId m * traceDefectPolynomial m τ D.h D.γ D.γ' g = Q * hankelScaledCharpoly m (hvT τ D.h)) →
      ∃ ρ : G → Matrix (Fin m) (Fin m) (Trc E' (k - e)), IsHom H ρ ∧ ρ 1 = 1 ∧
        (∀ g ∈ H, (ρ g).trace = FramedDeformation.DefiniteSystemTruncation.rdc E' (Nat.sub_le k e) (τ g)) ∧
        (∀ g ∈ H, ∀ i i', ∃ o : OE E', FramedDeformation.DefiniteSystemTruncation.mkT E' (k - e) o = ρ g i i' ∧
          ‖(o : Ql l) - ((R' g i i' : OE E) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (M - e)) ∧
        ∀ g ∈ H, (∀ i, FramedDeformation.DefiniteSystemTruncation.conditionalWord (u i) (v i) (c i) g ∈ H) ∧ ∀ x : Fin s → OE E',
          (∀ i, FramedDeformation.DefiniteSystemTruncation.conditionalWord (u i) (v i) (c i) g ∈ H → FramedDeformation.DefiniteSystemTruncation.mkT E' k (x i) = τ (FramedDeformation.DefiniteSystemTruncation.conditionalWord (u i) (v i) (c i) g)) →
          ∃ o : Matrix (Fin m) (Fin m) (OE E'), o.map ((↑) : OE E' → Ql l) = Φ (fun i => (x i : Ql l)) ∧
            o.map (FramedDeformation.DefiniteSystemTruncation.mkT E' (k - e)) = ρ g
end T

lemma traceFunction_eq_of_mem {l : ℕ} [Fact l.Prime] {m : ℕ} (E' : Cf l) {J : Type} (H : Subgroup G)
    (r : J → G → Matrix (Fin m) (Fin m) (Ql l)) (w : G) (hw : w ∈ H) :
    trF E' H r w = FramedDeformation.DefiniteSystemTruncation.trE E' H r ⟨w, hw⟩ := by
  simp only [trF, dif_pos hw]

theorem representationFromTraces_of (hS : T.Setup) (hT : T.TrId) (hM : T.MapF) (hC : T.Core) : FramedDeformation.DefiniteSystemTruncation.T.RepresentationFromTraces := by
  intro l _ m E a H R' hE hm hR hR1 hG hd
  obtain ⟨D⟩ := hS l m E a H R' hE hm hR hR1 hG hd
  obtain ⟨e, s, u, v, c, Φ, hΦ⟩ := hC l m E H R' hE hm hR hR1 D
  refine ⟨e, s, u, v, c, Φ, ?_⟩
  intro E' hEE' hE' k M hk hMe J _ r θ hr _ hcl
  have key := hΦ E' hEE' hE' k M hk hMe (θ ∘ trF E H r) ?_ ?_ ?_
  · obtain ⟨ρ, h1, h2, h3, h4, h5⟩ := key
    refine ⟨ρ, h1, h2, ?_, h4, ?_⟩
    · intro g
      rw [h3 g g.2]
      simp only [Function.comp_apply, traceFunction_eq_of_mem E H r g g.2]
    · intro g hg
      refine ⟨(h5 g hg).1, fun x hx => (h5 g hg).2 x fun i hi => ?_⟩
      rw [hx i hi]
      simp only [Function.comp_apply, traceFunction_eq_of_mem E H r _ hi]
  · intro w hw
    obtain ⟨o, ho, hn⟩ := hcl ⟨w, hw⟩
    exact ⟨o, by rw [ho]; simp only [Function.comp_apply, traceFunction_eq_of_mem E H r w hw], hn⟩
  · intro g hg g' hg' a b
    obtain ⟨Q, hQ⟩ := (hT l m E J H r D.h D.γ D.γ' hr D.hH D.γH D.γ'H g hg g' hg').1 a b
    obtain ⟨h1, h2, h3, -⟩ := hM _ _ θ m (trF E H r) D.h D.γ D.γ' g g'
    refine ⟨Q.map θ, ?_⟩
    have hh := congrArg (Polynomial.map θ) hQ
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C] at hh
    rw [h1, h2, h3 a b, hh]
  · intro g hg
    obtain ⟨Q, hQ⟩ := (hT l m E J H r D.h D.γ D.γ' hr D.hH D.γH D.γ'H g hg g hg).2
    obtain ⟨h1, h2, -, h4⟩ := hM _ _ θ m (trF E H r) D.h D.γ D.γ' g g
    refine ⟨Q.map θ, ?_⟩
    have hh := congrArg (Polynomial.map θ) hQ
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C] at hh
    rw [h1, h2, h4, hh]

end FramedDeformation.PseudoRepStatements
end
end
section

open scoped Matrix Classical
open Polynomial CharactersWithLocalConditions

noncomputable section
namespace FramedDeformation.CharPolynomialDegree
open FramedDeformation.PseudoRepStatements

variable {A : Type} [CommRing A] {m : ℕ}

theorem natDegree_gpol_le (hv wv : ℕ → A) : (adjugateTracePolynomial m hv wv).natDegree ≤ m := by
  unfold adjugateTracePolynomial
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  refine natDegree_mul_le.trans ?_
  have h1 : (∑ i ∈ Finset.Ioc k m, C (cfn m hv i * wv (i - k - 1))).natDegree ≤ 0 :=
    natDegree_sum_le_of_forall_le _ _ fun i _ => by rw [natDegree_C]
  have h2 := natDegree_X_pow_le (R := A) k
  simp only [Finset.mem_range] at hk
  omega

theorem deg_det (M : Matrix (Fin m) (Fin m) A[X]) (d : ℕ) (h : ∀ i j, (M i j).natDegree ≤ d) :
    M.det.natDegree ≤ m * d := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin m, d := Finset.sum_le_sum fun i _ => h _ _
    _ = m * d := by simp

theorem deg_adj (M : Matrix (Fin m) (Fin m) A[X]) (d : ℕ) (h : ∀ i j, (M i j).natDegree ≤ d) (i j : Fin m) :
    (M.adjugate i j).natDegree ≤ m * d := by
  rw [Matrix.adjugate_apply]
  refine deg_det _ d fun p q => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact h p q

theorem deg_mul (M N : Matrix (Fin m) (Fin m) A[X]) (a b : ℕ) (hM : ∀ i j, (M i j).natDegree ≤ a)
    (hN : ∀ i j, (N i j).natDegree ≤ b) (i j : Fin m) : ((M * N) i j).natDegree ≤ a + b := by
  rw [Matrix.mul_apply]
  exact natDegree_sum_le_of_forall_le _ _ fun p _ => natDegree_mul_le.trans (add_le_add (hM i p) (hN p j))

theorem natDegree_gammaWordMatrix_le (τ : G → A) (h : G) (γ γ' : Fin m → G) (g : G) (i j : Fin m) :
    ((gammaWordMatrix m τ h γ γ' g) i j).natDegree ≤ m := natDegree_gpol_le _ _

theorem deg_fMul (τ : G → A) (h : G) (γ γ' : Fin m → G) (g g' : G) (a b : Fin m) :
    (fMul m τ h γ γ' g g' a b).natDegree ≤ m * m + 2 * m := by
  unfold fMul
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (deg_mul _ _ (m + m * m) m (deg_mul _ _ m (m * m) (natDegree_gammaWordMatrix_le τ h γ γ' g)
      (deg_adj _ m (natDegree_gammaWordMatrix_le τ h γ γ' 1))) (natDegree_gammaWordMatrix_le τ h γ γ' g') a b).trans ?_
    omega
  · refine natDegree_mul_le.trans ?_
    have := deg_det _ m (natDegree_gammaWordMatrix_le τ h γ γ' 1)
    have := natDegree_gammaWordMatrix_le τ h γ γ' (g * g') a b
    omega

theorem deg_fTr (τ : G → A) (h : G) (γ γ' : Fin m → G) (g : G) :
    (traceDefectPolynomial m τ h γ γ' g).natDegree ≤ m * m + 2 * m := by
  unfold traceDefectPolynomial
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · rw [Matrix.trace]
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    refine (deg_mul _ _ (m * m) m (deg_adj _ m (natDegree_gammaWordMatrix_le τ h γ γ' 1)) (natDegree_gammaWordMatrix_le τ h γ γ' g) i i).trans ?_
    omega
  · refine natDegree_mul_le.trans ?_
    have := deg_det _ m (natDegree_gammaWordMatrix_le τ h γ γ' 1)
    rw [natDegree_C]
    omega

theorem coeff_hankelScaledCharpoly (hv : ℕ → A) (n : ℕ) : (hankelScaledCharpoly m hv).coeff n = if n ≤ m then cfn m hv n else 0 := by
  unfold hankelScaledCharpoly
  rw [finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range, Nat.lt_succ_iff]

theorem natDegree_hankelScaledCharpoly_le (hv : ℕ → A) : (hankelScaledCharpoly m hv).natDegree ≤ m := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_hankelScaledCharpoly, if_neg (by exact_mod_cast (not_le.2 hn))]

theorem coeff_hankelScaledCharpoly_top (hv : ℕ → A) : (hankelScaledCharpoly m hv).coeff m = dsc m hv := by
  rw [coeff_hankelScaledCharpoly, if_pos le_rfl, cfn, dif_neg (lt_irrefl m)]
end FramedDeformation.CharPolynomialDegree
end
end
section

open scoped Matrix Classical
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation.FiniteSplittingProduct
open FramedDeformation.PseudoRepStatements

theorem split_fin {K : Type} [Field K] [IsAlgClosed K] (p : K[X]) (hp : p.Monic) (m : ℕ)
    (hm : p.natDegree = m) : ∃ t : Fin m → K, p = ∏ i, (X - C (t i)) := by
  set L := p.roots.toList with hL
  have hlen : L.length = m := by rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, hm]
  refine ⟨fun i => L.get (Fin.cast hlen.symm i), ?_⟩
  have hmap : Multiset.map (fun i : Fin m => L.get (Fin.cast hlen.symm i)) Finset.univ.val = p.roots := by
    rw [Fin.univ_val_map]
    have : List.ofFn (fun i : Fin m => L.get (Fin.cast hlen.symm i)) = L := by
      subst hlen; simp
    rw [this, hL, Multiset.coe_toList]
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp IsAlgClosed.card_roots_eq_natDegree]
  rw [← hmap, Multiset.map_map]
  rfl

theorem prod_dvd {K : Type} [Field K] {m : ℕ} (t : Fin m → K) (ht : Function.Injective t) (F : K[X])
    (hF : ∀ i, F.eval (t i) = 0) : (∏ i, (X - C (t i))) ∣ F := by
  by_cases h0 : F = 0
  · rw [h0]; exact dvd_zero _
  have hle : Multiset.map t Finset.univ.val ≤ F.roots := by
    rw [Multiset.le_iff_subset (Multiset.Nodup.map ht Finset.univ.nodup)]
    intro a ha
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
    exact (mem_roots h0).2 (hF i)
  have h1 : (∏ i, (X - C (t i))) = ((Multiset.map t Finset.univ.val).map fun a => X - C a).prod := by
    rw [Multiset.map_map]; rfl
  rw [h1]
  exact (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hle)).trans (prod_multiset_X_sub_C_dvd F)

theorem hom_pow {M : Type} [Monoid M] (H : Subgroup G) (r : G → M) (hr : IsHom H r) (h1 : r 1 = 1)
    (h : G) (hh : h ∈ H) (n : ℕ) : r (h ^ n) = r h ^ n := by
  induction n with
  | zero => simpa using h1
  | succ n ih => rw [pow_succ, hr _ (H.pow_mem hh n) _ hh, ih, pow_succ]
end FramedDeformation.FiniteSplittingProduct
end
end
section

open scoped Matrix Classical
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.EvaluationTraceFunction
open FramedDeformation.PseudoRepStatements FramedDeformation.CharPolynomialDegree FramedDeformation.FiniteSplittingProduct

variable {l : ℕ} [Fact l.Prime] {m : ℕ}

def traceAlgebraCoordinate (E' : Cf l) {J : Type} (H : Subgroup G) (r : J → G → Matrix (Fin m) (Fin m) (Ql l)) (j : J) :
    FramedDeformation.DefiniteSystemTruncation.trA E' H r →+* Ql l :=
  (Pi.evalRingHom (fun _ : J => Ql l) j).comp (FramedDeformation.DefiniteSystemTruncation.trA E' H r).val.toRingHom

section Coord
variable (E' : Cf l) {J : Type} (H : Subgroup G) (r : J → G → Matrix (Fin m) (Fin m) (Ql l)) (j : J)
  (hr : IsHom H (r j)) (hr1 : r j 1 = 1) (h : G) (hh : h ∈ H) (γ γ' : Fin m → G)
  (hγ : ∀ a, γ a ∈ H) (hγ' : ∀ a, γ' a ∈ H)

theorem evj_trF_eq_trace (w : G) (hw : w ∈ H) : traceAlgebraCoordinate E' H r j (trF E' H r w) = (r j w).trace := by
  simp [traceAlgebraCoordinate, trF, hw, FramedDeformation.DefiniteSystemTruncation.trE]

include hr hr1 hh in
theorem powerValues_eval_eq_trace_pow : hvT ((traceAlgebraCoordinate E' H r j) ∘ trF E' H r) h = fun n => ((r j h) ^ n).trace := by
  funext n
  simp only [hvT, Function.comp_apply]
  rw [evj_trF_eq_trace E' H r j _ (H.pow_mem hh n), hom_pow H (r j) hr hr1 h hh n]

include hr hr1 hh hγ hγ' in
theorem wordValueFamily_eval_eq_trace (g : G) (hg : g ∈ H) (a b : Fin m) (n : ℕ) :
    wordValueFamily m ((traceAlgebraCoordinate E' H r j) ∘ trF E' H r) h γ γ' g a b n =
      (r j (γ' a) * r j g * r j (γ b) * (r j h) ^ n).trace := by
  simp only [wordValueFamily, Function.comp_apply, FramedDeformation.DefiniteSystemTruncation.conditionalWord, if_true]
  have h1 : γ b * h ^ n ∈ H := H.mul_mem (hγ b) (H.pow_mem hh n)
  have h2 : γ' a * g ∈ H := H.mul_mem (hγ' a) hg
  rw [evj_trF_eq_trace E' H r j _ (H.mul_mem h2 h1), hr _ h2 _ h1, hr _ (hγ' a) _ hg, hr _ (hγ b) _ (H.pow_mem hh n),
    hom_pow H (r j) hr hr1 h hh n, Matrix.mul_assoc (r j (γ' a) * r j g)]

theorem cramerCoeff_eq (hHC : T.HankelCayleyHamiltonCramer) (A : Matrix (Fin m) (Fin m) (Ql l)) (i : ℕ) (hi : i ≤ m) :
    cfn m (fun n => (A ^ n).trace) i = dsc m (fun n => (A ^ n).trace) * A.charpoly.coeff i := by
  unfold cfn
  split_ifs with h1
  · exact hHC _ m A ⟨i, h1⟩
  · have him : i = m := by omega
    rw [him]
    have h3 := (Matrix.charpoly_monic A).coeff_natDegree
    have hd := Matrix.charpoly_natDegree_eq_dim A
    rw [Fintype.card_fin] at hd
    rw [hd] at h3
    rw [h3, mul_one]

theorem hankelScaledCharpoly_trace_pow_eq_mul_charpoly (hHC : T.HankelCayleyHamiltonCramer) (A : Matrix (Fin m) (Fin m) (Ql l)) :
    hankelScaledCharpoly m (fun n => (A ^ n).trace) = C (dsc m (fun n => (A ^ n).trace)) * A.charpoly := by
  ext n
  rw [coeff_hankelScaledCharpoly, coeff_C_mul]
  split_ifs with hn
  · exact cramerCoeff_eq hHC A n hn
  · have hd := Matrix.charpoly_natDegree_eq_dim A
    rw [Fintype.card_fin] at hd
    rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
end Coord
end FramedDeformation.EvaluationTraceFunction
end
end
section

open scoped Matrix Classical
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.HankelDiscriminantFunctoriality
open FramedDeformation.PseudoRepStatements

section Map
variable {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (m : ℕ)

theorem hankel_comp_eq_map (hv : ℕ → A) : hankelMatrix m (f ∘ hv) = (hankelMatrix m hv).map f := by ext; rfl

theorem dsc_comp_eq_map (hv : ℕ → A) : dsc m (f ∘ hv) = f (dsc m hv) := by
  rw [dsc, dsc, hankel_comp_eq_map, RingHom.map_det]; rfl

theorem hankelScaledCharpolyCoeff_comp (hv : ℕ → A) (i : Fin m) : hankelScaledCharpolyCoeff m (f ∘ hv) i = f (hankelScaledCharpolyCoeff m hv i) := by
  have h1 : (hankelMatrix m hv).adjugate.map f = (hankelMatrix m (f ∘ hv)).adjugate := by
    rw [hankel_comp_eq_map]; exact RingHom.map_adjugate f (hankelMatrix m hv)
  simp only [hankelScaledCharpolyCoeff, Pi.neg_apply, map_neg, RingHom.map_mulVec, h1]
  rfl

theorem scaledCharpolyCoeffNat_comp (hv : ℕ → A) (i : ℕ) : cfn m (f ∘ hv) i = f (cfn m hv i) := by
  unfold cfn; split_ifs
  · exact hankelScaledCharpolyCoeff_comp f m hv _
  · exact dsc_comp_eq_map f m hv

theorem hankelScaledCharpoly_comp (hv : ℕ → A) : hankelScaledCharpoly m (f ∘ hv) = (hankelScaledCharpoly m hv).map f := by
  simp [hankelScaledCharpoly, Polynomial.map_sum, scaledCharpolyCoeffNat_comp]

theorem gpol_comp_eq_map (hv wv : ℕ → A) : adjugateTracePolynomial m (f ∘ hv) (f ∘ wv) = (adjugateTracePolynomial m hv wv).map f := by
  simp [adjugateTracePolynomial, Polynomial.map_sum, scaledCharpolyCoeffNat_comp]

theorem gam_map (hv : ℕ → A) (wv : Fin m → Fin m → ℕ → A) :
    gam m (f ∘ hv) (fun a b n => f (wv a b n)) = (gam m hv wv).map (Polynomial.map f) := by
  exact Matrix.ext fun a b => gpol_comp_eq_map f m hv (wv a b)

theorem gammaWordMatrix_comp (τ : G → A) (h : G) (γ γ' : Fin m → G) (g : G) :
    gammaWordMatrix m (f ∘ τ) h γ γ' g = (gammaWordMatrix m τ h γ γ' g).map (Polynomial.map f) :=
  gam_map f m _ _

theorem mapMatrix_smul {C D : Type} [CommRing C] [CommRing D] (F : C →+* D)
    (d : C) (M : Matrix (Fin m) (Fin m) C) : F.mapMatrix (d • M) = F d • F.mapMatrix M := by
  ext i j; simp [Matrix.smul_apply]

theorem fMul_mapM (τ : G → A) (h : G) (γ γ' : Fin m → G) (g g' : G) :
    fMul m (f ∘ τ) h γ γ' g g' = (Polynomial.mapRingHom f).mapMatrix (fMul m τ h γ γ' g g') := by
  have e : ∀ M : Matrix (Fin m) (Fin m) A[X],
      M.map (Polynomial.map f) = (Polynomial.mapRingHom f).mapMatrix M := fun _ => rfl
  simp only [fMul, gammaWordMatrix_comp, e, map_sub, map_mul, mapMatrix_smul, RingHom.map_adjugate,
    RingHom.map_det]

theorem fTr_map (τ : G → A) (h : G) (γ γ' : Fin m → G) (g : G) :
    traceDefectPolynomial m (f ∘ τ) h γ γ' g = (traceDefectPolynomial m τ h γ γ' g).map f := by
  have e : ∀ M : Matrix (Fin m) (Fin m) A[X],
      M.map (Polynomial.map f) = (Polynomial.mapRingHom f).mapMatrix M := fun _ => rfl
  have tr : ∀ M : Matrix (Fin m) (Fin m) A[X],
      ((Polynomial.mapRingHom f).mapMatrix M).trace = (M.trace).map f := by
    intro M; simp [Matrix.trace, Polynomial.map_sum]
  simp only [traceDefectPolynomial, gammaWordMatrix_comp, e, ← map_mul, ← RingHom.map_adjugate, ← RingHom.map_det, tr,
    Function.comp_apply]
  simp [Polynomial.map_sub, Polynomial.map_mul]
end Map

theorem mapF_holds : T.MapF := by
  intro A B _ _ f m τ h γ γ' g g'
  refine ⟨dsc_comp_eq_map f m _, hankelScaledCharpoly_comp f m _, fun a b => ?_, fTr_map f m τ h γ γ' g⟩
  rw [fMul_mapM]; rfl

section Congr
variable {A : Type} [CommRing A] (m : ℕ)

theorem hankel_congr_of_lt_two_mul {hv hv' : ℕ → A} (h : ∀ n < 2 * m, hv n = hv' n) : hankelMatrix m hv = hankelMatrix m hv' := by
  ext a b; exact h _ (by have := a.2; have := b.2; omega)

theorem dsc_congr_of_lt_two_mul {hv hv' : ℕ → A} (h : ∀ n < 2 * m, hv n = hv' n) : dsc m hv = dsc m hv' := by
  rw [dsc, dsc, hankel_congr_of_lt_two_mul m h]

theorem scaledCharpolyCoeffNat_congr {hv hv' : ℕ → A} (h : ∀ n < 2 * m, hv n = hv' n) : cfn m hv = cfn m hv' := by
  have hb : hankelRightHandSide m hv = hankelRightHandSide m hv' := by
    funext a; exact h _ (by have := a.2; omega)
  funext i
  simp only [cfn, hankelScaledCharpolyCoeff, hankel_congr_of_lt_two_mul m h, hb, dsc_congr_of_lt_two_mul m h]

theorem hankelScaledCharpoly_congr {hv hv' : ℕ → A} (h : ∀ n < 2 * m, hv n = hv' n) : hankelScaledCharpoly m hv = hankelScaledCharpoly m hv' := by
  rw [hankelScaledCharpoly, hankelScaledCharpoly, scaledCharpolyCoeffNat_congr m h]

theorem gpol_congr_of_lt_two_mul {hv hv' wv wv' : ℕ → A} (h : ∀ n < 2 * m, hv n = hv' n)
    (hw : ∀ n < m, wv n = wv' n) : adjugateTracePolynomial m hv wv = adjugateTracePolynomial m hv' wv' := by
  unfold adjugateTracePolynomial
  rw [scaledCharpolyCoeffNat_congr m h]
  refine Finset.sum_congr rfl fun k hk => congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
  rw [hw]
  simp only [Finset.mem_Ioc, Finset.mem_range] at hi hk
  omega

theorem gam_congr {hv hv' : ℕ → A} {wv wv' : Fin m → Fin m → ℕ → A} (h : ∀ n < 2 * m, hv n = hv' n)
    (hw : ∀ a b, ∀ n < m, wv a b n = wv' a b n) : gam m hv wv = gam m hv' wv' := by
  exact Matrix.ext fun a b => gpol_congr_of_lt_two_mul m h (hw a b)
end Congr
end FramedDeformation.HankelDiscriminantFunctoriality
end
end
section

open scoped Matrix Classical
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.PrimePowerNormBasics
open FramedDeformation.PseudoRepStatements

section Val
variable {l : ℕ} [Fact l.Prime]

theorem pw_pos (n : ℕ) : 0 < ‖(l : Ql l)‖ ^ n := pow_pos (norm_pos_iff.2 l_ne) n

theorem mk_eq_iff {E' : Cf l} {n : ℕ} (o o' : OE E') :
    FramedDeformation.DefiniteSystemTruncation.mkT E' n o = FramedDeformation.DefiniteSystemTruncation.mkT E' n o' ↔ ‖(o : Ql l) - o'‖ ≤ ‖(l : Ql l)‖ ^ n := by
  constructor
  · intro h
    have hm : o - o' ∈ Ideal.span {(l : OE E') ^ n} := Ideal.Quotient.eq.1 h
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hm
    have : (o : Ql l) - o' = (c : Ql l) * (l : Ql l) ^ n := by
      have := congrArg (fun x : OE E' => (x : Ql l)) hc
      simpa using this.symm
    rw [this, norm_mul, norm_pow]
    calc ‖(c : Ql l)‖ * ‖(l : Ql l)‖ ^ n ≤ 1 * ‖(l : Ql l)‖ ^ n := by gcongr; exact nle c
      _ = _ := one_mul _
  · intro h
    refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (dvd_of_norm ?_ ?_))
    · simpa using pow_ne_zero n l_ne
    · simpa [norm_pow] using h

theorem mk_zero_iff {E' : Cf l} {n : ℕ} (o : OE E') :
    FramedDeformation.DefiniteSystemTruncation.mkT E' n o = 0 ↔ ‖(o : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ n := by
  rw [← map_zero (FramedDeformation.DefiniteSystemTruncation.mkT E' n), mk_eq_iff]; simp

theorem norm_le_pow_sub_of_norm_mul_le {c n : ℕ} {δ y : Ql l} (hδ : ‖(l : Ql l)‖ ^ c ≤ ‖δ‖) (h : ‖δ * y‖ ≤ ‖(l : Ql l)‖ ^ n)
    (hc : c ≤ n) : ‖y‖ ≤ ‖(l : Ql l)‖ ^ (n - c) := by
  rw [norm_mul] at h
  have h1 : ‖(l : Ql l)‖ ^ c * ‖y‖ ≤ ‖(l : Ql l)‖ ^ c * ‖(l : Ql l)‖ ^ (n - c) := by
    rw [← pow_add, Nat.add_sub_cancel' hc]
    exact (mul_le_mul_of_nonneg_right hδ (norm_nonneg _)).trans h
  exact le_of_mul_le_mul_left h1 (pw_pos c)

theorem neq {x y : Ql l} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have h1 : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (x - y) y
  have h2 : ‖y‖ ≤ max ‖y - x‖ ‖x‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (y - x) x
  rw [norm_sub_rev] at h2
  rcases le_total ‖x - y‖ ‖y‖ with h3 | h3
  · rw [max_eq_right h3] at h1
    rcases le_total ‖x - y‖ ‖x‖ with h4 | h4
    · rw [max_eq_right h4] at h2; exact le_antisymm h1 h2
    · rw [max_eq_left h4] at h2; linarith
  · linarith

theorem norm_sub_le_pow {x y : Ql l} {n : ℕ} (hx : ‖x‖ ≤ ‖(l : Ql l)‖ ^ n) (hy : ‖y‖ ≤ ‖(l : Ql l)‖ ^ n) :
    ‖x - y‖ ≤ ‖(l : Ql l)‖ ^ n :=
  by
    have := IsUltrametricDist.norm_add_le_max x (-y)
    rw [norm_neg, ← sub_eq_add_neg] at this
    exact this.trans (max_le hx hy)

theorem norm_prime_pow_le_of_le {a b : ℕ} (h : a ≤ b) : ‖(l : Ql l)‖ ^ b ≤ ‖(l : Ql l)‖ ^ a :=
  pow_le_pow_of_le_one (norm_nonneg _) norm_l.le h

theorem norm_prime_pow_lt_of_lt {a b : ℕ} (h : a < b) : ‖(l : Ql l)‖ ^ b < ‖(l : Ql l)‖ ^ a :=
  pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.2 l_ne) norm_l h
end Val
end FramedDeformation.PrimePowerNormBasics
end
end
section

open scoped Matrix Classical
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.TaylorRootUniqueness
open FramedDeformation.PseudoRepStatements FramedDeformation.PrimePowerNormBasics

variable {l : ℕ} [Fact l.Prime]

theorem norm_coe_integer_le_one (x : Ol l) : ‖(x : Ql l)‖ ≤ 1 := mem_padicClosureIntegers_iff_norm_le_one₂.1 x.2

theorem tay (f : (Ol l)[X]) (y z : Ol l) :
    ‖((f.eval y - f.eval z - f.derivative.eval z * (y - z) : Ol l) : Ql l)‖ ≤
      ‖((y - z : Ol l) : Ql l)‖ ^ 2 := by
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion f z (y - z)
  rw [add_sub_cancel] at hk
  have : f.eval y - f.eval z - f.derivative.eval z * (y - z) = k * (y - z) ^ 2 := by
    rw [hk]; ring
  rw [this]
  push_cast
  rw [norm_mul, norm_pow]
  calc ‖(k : Ql l)‖ * ‖((y : Ql l) - z)‖ ^ 2 ≤ 1 * ‖((y : Ql l) - z)‖ ^ 2 := by
        gcongr; exact norm_coe_integer_le_one k
    _ = _ := one_mul _

theorem lip (f : (Ol l)[X]) (y z : Ol l) :
    ‖((f.eval y - f.eval z : Ol l) : Ql l)‖ ≤ ‖((y - z : Ol l) : Ql l)‖ := by
  obtain ⟨k, hk⟩ := Polynomial.sub_dvd_eval_sub y z f
  rw [hk]; push_cast; rw [norm_mul]
  calc ‖((y : Ql l) - z)‖ * ‖(k : Ql l)‖ ≤ ‖((y : Ql l) - z)‖ * 1 := by
        gcongr; exact norm_coe_integer_le_one k
    _ = _ := by push_cast; ring

theorem rp (f : (Ol l)[X]) (y z : Ol l)
    (h : ‖((y - z : Ol l) : Ql l)‖ < ‖((f.derivative.eval z : Ol l) : Ql l)‖) :
    ‖((f.eval y - f.eval z : Ol l) : Ql l)‖ =
      ‖((y - z : Ol l) : Ql l)‖ * ‖((f.derivative.eval z : Ol l) : Ql l)‖ := by
  by_cases hyz : y = z
  · subst hyz; simp
  have hd : ‖((y - z : Ol l) : Ql l)‖ ≠ 0 := by
    rw [norm_ne_zero_iff]; exact_mod_cast sub_ne_zero.2 hyz
  have hpos : 0 < ‖((y - z : Ol l) : Ql l)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
  have key : ‖((f.eval y - f.eval z : Ol l) : Ql l) - ((f.derivative.eval z * (y - z) : Ol l) : Ql l)‖ <
      ‖((f.derivative.eval z * (y - z) : Ol l) : Ql l)‖ := by
    have := tay f y z
    push_cast at this ⊢
    rw [norm_mul]
    calc _ ≤ ‖((y : Ql l) - z)‖ ^ 2 := by simpa [sub_sub] using this
      _ = ‖((y : Ql l) - z)‖ * ‖((y : Ql l) - z)‖ := sq _
      _ < ‖((f.derivative.eval z : Ol l) : Ql l)‖ * ‖((y : Ql l) - z)‖ := by
        apply mul_lt_mul_of_pos_right _ (by simpa using hpos)
        simpa using h
  rw [neq key]; push_cast; rw [norm_mul, mul_comm]

theorem rootD (f : (Ol l)[X]) (t0 y z : Ol l) (c n : ℕ) (hcn : c ≤ n)
    (hd : ‖(l : Ql l)‖ ^ c ≤ ‖((f.derivative.eval t0 : Ol l) : Ql l)‖)
    (hy : ‖((y - t0 : Ol l) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (c + 1))
    (hz : ‖((z - t0 : Ol l) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (c + 1))
    (fz : f.eval z = 0) (fy : ‖((f.eval y : Ol l) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ n) :
    ‖((y - z : Ol l) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (n - c) := by
  have hsmall : ‖(l : Ql l)‖ ^ (c + 1) < ‖(l : Ql l)‖ ^ c := norm_prime_pow_lt_of_lt (Nat.lt_succ_self c)
  have hdz : ‖((f.derivative.eval z : Ol l) : Ql l)‖ = ‖((f.derivative.eval t0 : Ol l) : Ql l)‖ := by
    apply neq
    have := lip f.derivative z t0
    push_cast at this ⊢
    exact lt_of_le_of_lt (this.trans (by simpa using hz)) (hsmall.trans_le hd)
  have hyz : ‖((y - z : Ol l) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (c + 1) := by
    have := norm_sub_le_pow hy hz
    push_cast at this ⊢
    simpa using this
  have e := rp f y z (by rw [hdz]; exact lt_of_le_of_lt hyz (hsmall.trans_le hd))
  rw [fz, sub_zero, hdz] at e
  refine norm_le_pow_sub_of_norm_mul_le (δ := ((f.derivative.eval t0 : Ol l) : Ql l)) hd ?_ hcn
  rw [norm_mul, mul_comm, ← e]; exact fy

theorem root_unique_of_norm_sub_le (f : (Ol l)[X]) (t0 y z : Ol l) (c : ℕ)
    (hd : ‖(l : Ql l)‖ ^ c ≤ ‖((f.derivative.eval t0 : Ol l) : Ql l)‖)
    (hy : ‖((y - t0 : Ol l) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (c + 1))
    (hz : ‖((z - t0 : Ol l) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (c + 1))
    (fz : f.eval z = 0) (fy : f.eval y = 0) : y = z := by
  by_contra hne
  have hpos : 0 < ‖((y - z : Ol l) : Ql l)‖ := by
    rw [norm_pos_iff]; exact_mod_cast sub_ne_zero.2 hne
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (norm_l (l := l))
  have := rootD f t0 y z c (N + c) (by omega) hd hy hz fz (by rw [fy]; simpa using (pw_pos (l := l) (N + c)).le)
  rw [Nat.add_sub_cancel] at this
  exact absurd this (not_le.2 hN)
end FramedDeformation.TaylorRootUniqueness
end
end
section

open scoped Matrix Classical
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.NumeratorDenominatorMaps
open FramedDeformation.PseudoRepStatements FramedDeformation.HankelDiscriminantFunctoriality

abbrev TraceWordIndex (m : ℕ) : Type := Fin (2 * m) ⊕ (Bool × Fin m × Fin m × Fin m) ⊕ Unit

section Words
variable {m : ℕ}
def wu (γ' : Fin m → G) : TraceWordIndex m → G
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl (_, a, _, _)) => γ' a
  | Sum.inr (Sum.inr _) => 1
def wv (h : G) (γ : Fin m → G) : TraceWordIndex m → G
  | Sum.inl n => h ^ (n : ℕ)
  | Sum.inr (Sum.inl (_, _, b, n)) => γ b * h ^ (n : ℕ)
  | Sum.inr (Sum.inr _) => 1
def wc : TraceWordIndex m → Bool
  | Sum.inl _ => false
  | Sum.inr (Sum.inl (c, _, _, _)) => c
  | Sum.inr (Sum.inr _) => true
def wd (h : G) (γ γ' : Fin m → G) (g : G) (w : TraceWordIndex m) : G := FramedDeformation.DefiniteSystemTruncation.conditionalWord (wu γ' w) (wv h γ w) (wc w) g
end Words

section Form
variable {m : ℕ} {K : Type} [CommRing K]
def hvY (y : TraceWordIndex m → K) (n : ℕ) : K := if hn : n < 2 * m then y (Sum.inl ⟨n, hn⟩) else 0
def wordCoordValues (y : TraceWordIndex m → K) (c : Bool) : Fin m → Fin m → ℕ → K :=
  fun a b n => if hn : n < m then y (Sum.inr (Sum.inl (c, a, b, ⟨n, hn⟩))) else 0
def chY (y : TraceWordIndex m → K) : K[X] := hankelScaledCharpoly m (hvY y)
def g1Y (y : TraceWordIndex m → K) (t : K) : Matrix (Fin m) (Fin m) K := (gam m (hvY y) (wordCoordValues y false)).map (eval t)
def gammaMatrixEval (y : TraceWordIndex m → K) (t : K) : Matrix (Fin m) (Fin m) K := (gam m (hvY y) (wordCoordValues y true)).map (eval t)
def gammaRatioNumerator (y : TraceWordIndex m → K) (t : K) (V : Matrix (Fin m) (Fin m) K) : Matrix (Fin m) (Fin m) K :=
  V * (g1Y y t).adjugate * gammaMatrixEval y t * V.adjugate
def gammaRatioDenominator (y : TraceWordIndex m → K) (t : K) (V : Matrix (Fin m) (Fin m) K) : K := (g1Y y t).det * V.det
end Form

section Psi
variable {l : ℕ} [Fact l.Prime] {m : ℕ}
def nearbyCharpolyRoot (y : TraceWordIndex m → Ql l) (t1 : Ql l) (c : ℕ) : Ql l :=
  if hx : ∃ t : Ql l, (chY y).eval t = 0 ∧ ‖t - t1‖ ≤ ‖(l : Ql l)‖ ^ (c + 1) then hx.choose else t1
def psi (y : TraceWordIndex m → Ql l) (t1 : Ql l) (c : ℕ) (V : Matrix (Fin m) (Fin m) (Ql l)) :
    Matrix (Fin m) (Fin m) (Ql l) :=
  (gammaRatioDenominator y (nearbyCharpolyRoot y t1 c) V)⁻¹ • gammaRatioNumerator y (nearbyCharpolyRoot y t1 c) V

theorem nearbyCharpolyRoot_spec (y : TraceWordIndex m → Ql l) (t1 : Ql l) (c : ℕ) (t : Ql l) (ht : (chY y).eval t = 0)
    (hd : ‖t - t1‖ ≤ ‖(l : Ql l)‖ ^ (c + 1)) :
    (chY y).eval (nearbyCharpolyRoot y t1 c) = 0 ∧ ‖nearbyCharpolyRoot y t1 c - t1‖ ≤ ‖(l : Ql l)‖ ^ (c + 1) := by
  have hx : ∃ t : Ql l, (chY y).eval t = 0 ∧ ‖t - t1‖ ≤ ‖(l : Ql l)‖ ^ (c + 1) := ⟨t, ht, hd⟩
  rw [nearbyCharpolyRoot, dif_pos hx]; exact hx.choose_spec
end Psi

section Map
variable {m : ℕ} {K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K')

theorem coordPowerValues_comp (y : TraceWordIndex m → K) : hvY (f ∘ y) = f ∘ hvY y := by
  funext n; simp only [hvY, Function.comp_apply]; split_ifs <;> simp

theorem wordCoordValues_comp (y : TraceWordIndex m → K) (c : Bool) : wordCoordValues (f ∘ y) c = fun a b n => f (wordCoordValues y c a b n) := by
  funext a b n; simp only [wordCoordValues, Function.comp_apply]; split_ifs <;> simp

theorem coordScaledCharpoly_comp (y : TraceWordIndex m → K) : chY (f ∘ y) = (chY y).map f := by
  rw [chY, chY, coordPowerValues_comp, hankelScaledCharpoly_comp]

theorem gammaMatrix_eval_comp (hv : ℕ → K) (wv : Fin m → Fin m → ℕ → K) (t : K) :
    (gam m (f ∘ hv) (fun a b n => f (wv a b n))).map (eval (f t)) = ((gam m hv wv).map (eval t)).map f := by
  rw [gam_map]
  ext a b
  simp [Polynomial.eval_map, Polynomial.eval₂_at_apply]

theorem gammaMatrixEvalOne_comp (y : TraceWordIndex m → K) (t : K) : g1Y (f ∘ y) (f t) = (g1Y y t).map f := by
  rw [g1Y, g1Y, coordPowerValues_comp, wordCoordValues_comp, gammaMatrix_eval_comp]

theorem gammaMatrixEval_comp (y : TraceWordIndex m → K) (t : K) : gammaMatrixEval (f ∘ y) (f t) = (gammaMatrixEval y t).map f := by
  rw [gammaMatrixEval, gammaMatrixEval, coordPowerValues_comp, wordCoordValues_comp, gammaMatrix_eval_comp]

theorem gammaRatioNumerator_comp (y : TraceWordIndex m → K) (t : K) (V : Matrix (Fin m) (Fin m) K) :
    gammaRatioNumerator (f ∘ y) (f t) (V.map f) = (gammaRatioNumerator y t V).map f := by
  have e : ∀ M : Matrix (Fin m) (Fin m) K, M.map f = f.mapMatrix M := fun _ => rfl
  simp only [gammaRatioNumerator, gammaMatrixEvalOne_comp, gammaMatrixEval_comp, e, ← RingHom.map_adjugate, ← map_mul]

theorem gammaRatioDenominator_comp (y : TraceWordIndex m → K) (t : K) (V : Matrix (Fin m) (Fin m) K) :
    gammaRatioDenominator (f ∘ y) (f t) (V.map f) = f (gammaRatioDenominator y t V) := by
  have e : ∀ M : Matrix (Fin m) (Fin m) K, M.map f = f.mapMatrix M := fun _ => rfl
  simp only [gammaRatioDenominator, gammaMatrixEvalOne_comp, e, ← RingHom.map_det, map_mul]
end Map
end FramedDeformation.NumeratorDenominatorMaps
end
end
section

open scoped Matrix Classical
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.ReducedTraceIdentities
open FramedDeformation.PseudoRepStatements FramedDeformation.HankelDiscriminantFunctoriality FramedDeformation.NumeratorDenominatorMaps

section Red
variable {m : ℕ} {A : Type} [CommRing A] (τ : G → A) (h : G) (γ γ' : Fin m → G) (g : G)
  (y : TraceWordIndex m → A) (hy : ∀ w, y w = τ (wd h γ γ' g w))
include hy

theorem coordPowerValues_eq_powerValues : ∀ n < 2 * m, hvY y n = hvT τ h n := by
  intro n hn
  simp [hvY, hn, hy, wd, wu, wv, wc, FramedDeformation.DefiniteSystemTruncation.conditionalWord, hvT]

theorem coordScaledCharpoly_eq_hankelScaledCharpoly : chY y = hankelScaledCharpoly m (hvT τ h) := hankelScaledCharpoly_congr m (coordPowerValues_eq_powerValues τ h γ γ' g y hy)

theorem leadingFactor_coordPowerValues_eq : dsc m (hvY y) = dsc m (hvT τ h) := dsc_congr_of_lt_two_mul m (coordPowerValues_eq_powerValues τ h γ γ' g y hy)

theorem g1_red (t : A) : g1Y y t = (gammaWordMatrix m τ h γ γ' 1).map (eval t) := by
  rw [g1Y, gammaWordMatrix]
  congr 1
  refine gam_congr m (coordPowerValues_eq_powerValues τ h γ γ' g y hy) fun a b n hn => ?_
  simp [wordCoordValues, hn, hy, wd, wu, wv, wc, FramedDeformation.DefiniteSystemTruncation.conditionalWord, wordValueFamily]

theorem gammaMatrixEval_eq_gammaWordMatrix_eval (t : A) : gammaMatrixEval y t = (gammaWordMatrix m τ h γ γ' g).map (eval t) := by
  rw [gammaMatrixEval, gammaWordMatrix]
  congr 1
  refine gam_congr m (coordPowerValues_eq_powerValues τ h γ γ' g y hy) fun a b n hn => ?_
  simp [wordCoordValues, hn, hy, wd, wu, wv, wc, FramedDeformation.DefiniteSystemTruncation.conditionalWord, wordValueFamily]

theorem coord_inr_inr_eq : y (Sum.inr (Sum.inr ())) = τ g := by
  simp [hy, wd, wu, wv, wc, FramedDeformation.DefiniteSystemTruncation.conditionalWord]
end Red

section Ident
variable {m : ℕ} {A : Type} [CommRing A] (τ : G → A) (h : G) (γ γ' : Fin m → G)

theorem ev_mat (t : A) (M : Matrix (Fin m) (Fin m) A[X]) :
    M.map (eval t) = (Polynomial.evalRingHom t).mapMatrix M := rfl

theorem id_mul (g g' : G) (a b : Fin m) (t : A) (Q : A[X])
    (hQ : C (dsc m (hvT τ h)) ^ nId m * fMul m τ h γ γ' g g' a b = Q * hankelScaledCharpoly m (hvT τ h))
    (ht : (hankelScaledCharpoly m (hvT τ h)).eval t = 0) :
    dsc m (hvT τ h) ^ nId m * ((gammaWordMatrix m τ h γ γ' g).map (eval t) * ((gammaWordMatrix m τ h γ γ' 1).map (eval t)).adjugate *
      (gammaWordMatrix m τ h γ γ' g').map (eval t) - ((gammaWordMatrix m τ h γ γ' 1).map (eval t)).det •
      (gammaWordMatrix m τ h γ γ' (g * g')).map (eval t)) a b = 0 := by
  have key : (fMul m τ h γ γ' g g').map (eval t) = (gammaWordMatrix m τ h γ γ' g).map (eval t) *
      ((gammaWordMatrix m τ h γ γ' 1).map (eval t)).adjugate * (gammaWordMatrix m τ h γ γ' g').map (eval t) -
      ((gammaWordMatrix m τ h γ γ' 1).map (eval t)).det • (gammaWordMatrix m τ h γ γ' (g * g')).map (eval t) := by
    simp only [fMul, ev_mat, map_sub, map_mul, RingHom.map_adjugate, RingHom.map_det, mapMatrix_smul]
  have e := congrArg (eval t) hQ
  simp only [eval_mul, eval_pow, eval_C, ht, mul_zero] at e
  rw [← key]
  simpa using e

theorem id_tr (g : G) (t : A) (Q : A[X])
    (hQ : C (dsc m (hvT τ h)) ^ nId m * traceDefectPolynomial m τ h γ γ' g = Q * hankelScaledCharpoly m (hvT τ h))
    (ht : (hankelScaledCharpoly m (hvT τ h)).eval t = 0) :
    dsc m (hvT τ h) ^ nId m * ((((gammaWordMatrix m τ h γ γ' 1).map (eval t)).adjugate *
      (gammaWordMatrix m τ h γ γ' g).map (eval t)).trace - ((gammaWordMatrix m τ h γ γ' 1).map (eval t)).det * τ g) = 0 := by
  have key : eval t (traceDefectPolynomial m τ h γ γ' g) = (((gammaWordMatrix m τ h γ γ' 1).map (eval t)).adjugate *
      (gammaWordMatrix m τ h γ γ' g).map (eval t)).trace - ((gammaWordMatrix m τ h γ γ' 1).map (eval t)).det * τ g := by
    have tr : ∀ M : Matrix (Fin m) (Fin m) A[X],
        eval t M.trace = ((Polynomial.evalRingHom t).mapMatrix M).trace := by
      intro M; simp [Matrix.trace, Polynomial.eval_finsetSum]
    simp only [traceDefectPolynomial, eval_sub, eval_mul, eval_C, tr, ev_mat, map_mul, RingHom.map_adjugate]
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  have e := congrArg (eval t) hQ
  simp only [eval_mul, eval_pow, eval_C, ht, mul_zero] at e
  rw [← key]; exact e
end Ident
end FramedDeformation.ReducedTraceIdentities
end
end
section

open scoped Matrix Classical
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.TraceDefectVanishingAtCoordinate
open FramedDeformation.PseudoRepStatements FramedDeformation.CharPolynomialDegree FramedDeformation.FiniteSplittingProduct FramedDeformation.EvaluationTraceFunction

variable {l : ℕ} [Fact l.Prime] {m : ℕ}

section Coord
variable (E' : Cf l) {J : Type} (H : Subgroup G) (r : J → G → Matrix (Fin m) (Fin m) (Ql l)) (j : J)
  (hr : IsHom H (r j)) (hr1 : r j 1 = 1) (h : G) (hh : h ∈ H) (γ γ' : Fin m → G)
  (hγ : ∀ a, γ a ∈ H) (hγ' : ∀ a, γ' a ∈ H)

include hr hr1 hh hγ hγ' in
theorem gm_j (hHC : T.HankelCayleyHamiltonCramer) (hAE : T.AdjExp) (g : G) (hg : g ∈ H) (t : Ql l) :
    (gammaWordMatrix m ((traceAlgebraCoordinate E' H r j) ∘ trF E' H r) h γ γ' g).map (eval t) =
      gmM m (fun a => dsc m (fun n => ((r j h) ^ n).trace) • r j (γ' a)) (fun b => r j (γ b))
        (Matrix.scalar (Fin m) t - r j h).adjugate (r j g) := by
  ext a b
  simp only [Matrix.map_apply, gammaWordMatrix, gam, Matrix.of_apply, gmM]
  rw [powerValues_eval_eq_trace_pow E' H r j hr hr1 h hh]
  simp only [adjugateTracePolynomial, eval_finset_sum, eval_mul, eval_pow, eval_X, eval_C]
  rw [hAE (Ql l) m (r j h) t]
  simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.smul_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [cramerCoeff_eq hHC _ i (Finset.mem_Ioc.1 hi).2, wordValueFamily_eval_eq_trace E' H r j hr hr1 h hh γ γ' hγ hγ' g hg]
  ring

include hr hr1 hh hγ hγ' in
theorem van_j (hHC : T.HankelCayleyHamiltonCramer) (hAE : T.AdjExp) (hAO : T.AdjOne) (hGI : T.GamId) (t : Ql l)
    (ht : (r j h).charpoly.eval t = 0) (g : G) (hg : g ∈ H) (g' : G) (hg' : g' ∈ H) :
    (∀ a b, (fMul m ((traceAlgebraCoordinate E' H r j) ∘ trF E' H r) h γ γ' g g' a b).eval t = 0) ∧
      (traceDefectPolynomial m ((traceAlgebraCoordinate E' H r j) ∘ trF E' H r) h γ γ' g).eval t = 0 := by
  have hdet : (Matrix.scalar (Fin m) t - r j h).det = 0 := by rw [← Matrix.eval_charpoly]; exact ht
  obtain ⟨x, w, hxw⟩ := hAO (Ql l) m _ hdet
  set U' := fun a => dsc m (fun n => ((r j h) ^ n).trace) • r j (γ' a)
  set V' := fun b => r j (γ b)
  have hM : ∀ z ∈ H, (gammaWordMatrix m ((traceAlgebraCoordinate E' H r j) ∘ trF E' H r) h γ γ' z).map (eval t) =
      gmM m U' V' (Matrix.vecMulVec x w) (r j z) := fun z hz => by
    rw [gm_j E' H r j hr hr1 h hh γ γ' hγ hγ' hHC hAE z hz t, hxw]
  obtain ⟨G1, G2⟩ := hGI (Ql l) m x w U' V' (r j g) (r j g')
  have hG1 := hGI (Ql l) m x w U' V' (r j g) (r j g)
  constructor
  · intro a b
    have key : (fMul m ((traceAlgebraCoordinate E' H r j) ∘ trF E' H r) h γ γ' g g').map (eval t) = 0 := by
      simp only [fMul, FramedDeformation.ReducedTraceIdentities.ev_mat, map_sub, map_mul, RingHom.map_adjugate, RingHom.map_det,
        FramedDeformation.HankelDiscriminantFunctoriality.mapMatrix_smul]
      simp only [← FramedDeformation.ReducedTraceIdentities.ev_mat]
      rw [hM g hg, hM 1 H.one_mem, hM g' hg', hM (g * g') (H.mul_mem hg hg'),
        hr1, hr _ hg _ hg', G1, sub_self]
    have := congrFun (congrFun key a) b
    simpa using this
  · have key : (traceDefectPolynomial m ((traceAlgebraCoordinate E' H r j) ∘ trF E' H r) h γ γ' g).eval t =
        ((((gammaWordMatrix m ((traceAlgebraCoordinate E' H r j) ∘ trF E' H r) h γ γ' 1).map (eval t)).adjugate *
          (gammaWordMatrix m ((traceAlgebraCoordinate E' H r j) ∘ trF E' H r) h γ γ' g).map (eval t)).trace -
        ((gammaWordMatrix m ((traceAlgebraCoordinate E' H r j) ∘ trF E' H r) h γ γ' 1).map (eval t)).det *
          ((traceAlgebraCoordinate E' H r j) ∘ trF E' H r) g) := by
      have tr : ∀ M : Matrix (Fin m) (Fin m) (Ql l)[X],
          eval t M.trace = ((Polynomial.evalRingHom t).mapMatrix M).trace := by
        intro M; simp [Matrix.trace, Polynomial.eval_finsetSum]
      simp only [traceDefectPolynomial, eval_sub, eval_mul, eval_C, tr, FramedDeformation.ReducedTraceIdentities.ev_mat, map_mul, RingHom.map_adjugate]
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    rw [key, hM g hg, hM 1 H.one_mem, hr1, Function.comp_apply, evj_trF_eq_trace E' H r j g hg, hG1.2, sub_self]
end Coord
end FramedDeformation.TraceDefectVanishingAtCoordinate
end
end
section

open scoped Matrix Classical
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.TraceIdentityProof
open FramedDeformation.PseudoRepStatements FramedDeformation.CharPolynomialDegree FramedDeformation.FiniteSplittingProduct FramedDeformation.EvaluationTraceFunction FramedDeformation.TraceDefectVanishingAtCoordinate

theorem trId_of (hMF : T.MapF) (hHC : T.HankelCayleyHamiltonCramer) (hHV : T.HankelVandermonde) (hAE : T.AdjExp) (hAO : T.AdjOne)
    (hGI : T.GamId) (hDT : T.DivTr) : T.TrId := by
  intro l _ m E' J H r h γ γ' hr hh hγ hγ' g hg g' hg'
  set τ := trF E' H r
  have hinj : ∀ s : FramedDeformation.DefiniteSystemTruncation.trA E' H r, (∀ j, traceAlgebraCoordinate E' H r j s = 0) → s = 0 :=
    fun s hs => Subtype.ext (funext fun j => hs j)
  have hcoord : ∀ F : (FramedDeformation.DefiniteSystemTruncation.trA E' H r)[X],
      (∀ j, ∀ t, (r j h).charpoly.eval t = 0 → (F.map (traceAlgebraCoordinate E' H r j)).eval t = 0) →
      ∀ j, traceAlgebraCoordinate E' H r j ((hankelScaledCharpoly m (hvT τ h)).coeff m) ≠ 0 →
        (hankelScaledCharpoly m (hvT τ h)).map (traceAlgebraCoordinate E' H r j) ∣ F.map (traceAlgebraCoordinate E' H r j) := by
    intro F hF j hD
    obtain ⟨hmf1, hmf2, -, -⟩ := hMF _ _ (traceAlgebraCoordinate E' H r j) m τ h γ γ' g g'
    rw [coeff_hankelScaledCharpoly_top, ← hmf1, powerValues_eval_eq_trace_pow E' H r j (hr j).1 (hr j).2 h hh] at hD
    rw [← hmf2, powerValues_eval_eq_trace_pow E' H r j (hr j).1 (hr j).2 h hh, hankelScaledCharpoly_trace_pow_eq_mul_charpoly hHC (r j h)]
    obtain ⟨t, ht⟩ := split_fin (r j h).charpoly (Matrix.charpoly_monic _) m (by simp)
    have hV := hHV (Ql l) m (r j h) t ht
    have hinjt : Function.Injective t := by
      rw [← Matrix.det_vandermonde_ne_zero_iff]
      intro h0; rw [h0] at hV; exact hD (by rw [hV]; ring)
    refine (IsUnit.mul_left_dvd (isUnit_C.2 (Ne.isUnit hD))).2 ?_
    rw [ht]
    exact prod_dvd t hinjt _ fun i => hF j (t i) (by
      rw [ht, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp))
  constructor
  · intro a b
    have := hDT _ J (Ql l) (traceAlgebraCoordinate E' H r) hinj m (m * m + 2 * m) (hankelScaledCharpoly m (hvT τ h)) (fMul m τ h γ γ' g g' a b)
      (natDegree_hankelScaledCharpoly_le _) (deg_fMul τ h γ γ' g g' a b) (hcoord _ fun j t ht => by
        obtain ⟨-, -, hm3, -⟩ := hMF _ _ (traceAlgebraCoordinate E' H r j) m τ h γ γ' g g'
        rw [← hm3]
        exact (van_j E' H r j (hr j).1 (hr j).2 h hh γ γ' hγ hγ' hHC hAE hAO hGI t ht g hg g' hg').1 a b)
    rw [coeff_hankelScaledCharpoly_top] at this
    exact this
  · have := hDT _ J (Ql l) (traceAlgebraCoordinate E' H r) hinj m (m * m + 2 * m) (hankelScaledCharpoly m (hvT τ h)) (traceDefectPolynomial m τ h γ γ' g)
      (natDegree_hankelScaledCharpoly_le _) (deg_fTr τ h γ γ' g) (hcoord _ fun j t ht => by
        obtain ⟨-, -, -, hm4⟩ := hMF _ _ (traceAlgebraCoordinate E' H r j) m τ h γ γ' g g'
        rw [← hm4]
        exact (van_j E' H r j (hr j).1 (hr j).2 h hh γ γ' hγ hγ' hHC hAE hAO hGI t ht g hg g' hg').2)
    rw [coeff_hankelScaledCharpoly_top] at this
    exact this
end FramedDeformation.TraceIdentityProof
end
end
section

open scoped Matrix Classical
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.ExtendedDatumBounds
open FramedDeformation.PseudoRepStatements FramedDeformation.PrimePowerNormBasics FramedDeformation.HankelDiscriminantFunctoriality FramedDeformation.NumeratorDenominatorMaps FramedDeformation.ReducedTraceIdentities

variable {l : ℕ} [Fact l.Prime] {m : ℕ}

def integerRingInclusion {E E' : Cf l} (hE : E ≤ E') : OE E →+* OE E' where
  toFun o := ⟨(o : Ql l), hE o.2.1, o.2.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem coe_integerRingInclusion {E E' : Cf l} (hE : E ≤ E') (o : OE E) : ((integerRingInclusion hE o : OE E') : Ql l) = (o : Ql l) := rfl

theorem wd_mem (H : Subgroup G) (h : G) (γ γ' : Fin m → G) (hh : h ∈ H) (hγ : ∀ a, γ a ∈ H)
    (hγ' : ∀ a, γ' a ∈ H) (g : G) (hg : g ∈ H) (w : TraceWordIndex m) : wd h γ γ' g w ∈ H := by
  rcases w with n | ⟨c, a, b, n⟩ | u
  · simp [wd, wu, wv, wc, FramedDeformation.DefiniteSystemTruncation.conditionalWord, H.pow_mem hh]
  · cases c <;> simp [wd, wu, wv, wc, FramedDeformation.DefiniteSystemTruncation.conditionalWord, H.mul_mem, hγ, hγ', H.pow_mem hh, hg]
  · simp [wd, wu, wv, wc, FramedDeformation.DefiniteSystemTruncation.conditionalWord, hg]

theorem norm_add_le_of_le_ultrametric {a b : Ql l} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

theorem lift_close {E' : Cf l} {k M : ℕ} (τ : G → Trc E' k) (w : G) (tr : Ql l)
    (o : OE E') (ho : FramedDeformation.DefiniteSystemTruncation.mkT E' k o = τ w) (hn : ‖(o : Ql l) - tr‖ ≤ ‖(l : Ql l)‖ ^ M)
    (x : OE E') (hx : FramedDeformation.DefiniteSystemTruncation.mkT E' k x = τ w) : ‖(x : Ql l) - tr‖ ≤ ‖(l : Ql l)‖ ^ min k M := by
  have h1 := (mk_eq_iff x o).1 (hx.trans ho.symm)
  have : (x : Ql l) - tr = ((x : Ql l) - o) + ((o : Ql l) - tr) := by ring
  rw [this]
  exact norm_add_le_of_le_ultrametric (h1.trans (norm_prime_pow_le_of_le (min_le_left _ _))) (hn.trans (norm_prime_pow_le_of_le (min_le_right _ _)))

theorem map_eval_map_matrix {K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') (P : Matrix (Fin m) (Fin m) K[X])
    (t : K) : (P.map (Polynomial.map f)).map (eval (f t)) = (P.map (eval t)).map f := by
  ext a b; simp [Polynomial.eval_map, Polynomial.eval₂_at_apply]

section DatE
variable {E E' : Cf l} (hE : E ≤ E') {H : Subgroup G} {R' : G → Matrix (Fin m) (Fin m) (OE E)}
  (D : Dat m E H R')

def xR (g : G) : TraceWordIndex m → OE E' := fun w => integerRingInclusion hE (trR R' (wd D.h D.γ D.γ' g w))

theorem xR_eq_incE_trR_wd (g : G) : ∀ w, xR hE D g w = ((integerRingInclusion hE) ∘ trR R') (wd D.h D.γ D.γ' g w) := fun _ => rfl

theorem coordScaledCharpoly_eq_map_integerRingInclusion (g : G) : chY (xR hE D g) = (hankelScaledCharpoly m (hvT (trR R') D.h)).map (integerRingInclusion hE) := by
  rw [coordScaledCharpoly_eq_hankelScaledCharpoly _ D.h D.γ D.γ' g _ (xR_eq_incE_trR_wd hE D g)]
  exact hankelScaledCharpoly_comp (integerRingInclusion hE) m (hvT (trR R') D.h)

theorem coordScaledCharpoly_eval_inclusion_eq_zero (g : G) : (chY (xR hE D g)).eval (integerRingInclusion hE D.t1) = 0 := by
  rw [coordScaledCharpoly_eq_map_integerRingInclusion, Polynomial.eval_map, Polynomial.eval₂_at_apply, D.root, map_zero]

theorem norm_prime_pow_le_norm_derivative_eval_inclusion (g : G) : ‖(l : Ql l)‖ ^ D.c ≤
    ‖((((chY (xR hE D g)).derivative.eval (integerRingInclusion hE D.t1)) : OE E') : Ql l)‖ := by
  rw [coordScaledCharpoly_eq_map_integerRingInclusion, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_apply, coe_integerRingInclusion]
  exact D.der

theorem norm_ell_pow_le_norm_dsc (g : G) : ‖(l : Ql l)‖ ^ D.c ≤ ‖((dsc m (hvY (xR hE D g)) : OE E') : Ql l)‖ := by
  rw [leadingFactor_coordPowerValues_eq _ D.h D.γ D.γ' g _ (xR_eq_incE_trR_wd hE D g)]
  rw [show hvT ((integerRingInclusion hE) ∘ trR R') D.h = (integerRingInclusion hE) ∘ hvT (trR R') D.h from rfl, dsc_comp_eq_map, coe_integerRingInclusion]
  exact D.auxiliaryHypothesis₂

theorem gammaMatrixEvalOne_integerRingInclusion (g : G) : g1Y (xR hE D g) (integerRingInclusion hE D.t1) =
    ((gammaWordMatrix m (trR R') D.h D.γ D.γ' 1).map (eval D.t1)).map (integerRingInclusion hE) := by
  rw [g1_red _ D.h D.γ D.γ' g _ (xR_eq_incE_trR_wd hE D g), gammaWordMatrix_comp, map_eval_map_matrix]

theorem gammaMatrixEval_integerRingInclusion (g : G) : gammaMatrixEval (xR hE D g) (integerRingInclusion hE D.t1) =
    ((gammaWordMatrix m (trR R') D.h D.γ D.γ' g).map (eval D.t1)).map (integerRingInclusion hE) := by
  rw [gammaMatrixEval_eq_gammaWordMatrix_eval _ D.h D.γ D.γ' g _ (xR_eq_incE_trR_wd hE D g), gammaWordMatrix_comp, map_eval_map_matrix]

theorem gammaRatioDenominator_integerRingInclusion (g : G) : gammaRatioDenominator (xR hE D g) (integerRingInclusion hE D.t1) (D.V0.map (integerRingInclusion hE)) =
    integerRingInclusion hE (((gammaWordMatrix m (trR R') D.h D.γ D.γ' 1).map (eval D.t1)).det * D.V0.det) := by
  have e : ∀ M : Matrix (Fin m) (Fin m) (OE E), M.map (integerRingInclusion hE) = (integerRingInclusion hE).mapMatrix M := fun _ => rfl
  rw [gammaRatioDenominator, gammaMatrixEvalOne_integerRingInclusion, e, e, ← RingHom.map_det, ← RingHom.map_det, map_mul]

theorem gammaRatioNumerator_integerRingInclusion (g : G) (hg : g ∈ H) : gammaRatioNumerator (xR hE D g) (integerRingInclusion hE D.t1) (D.V0.map (integerRingInclusion hE)) =
    integerRingInclusion hE (((gammaWordMatrix m (trR R') D.h D.γ D.γ' 1).map (eval D.t1)).det * D.V0.det) • (R' g).map (integerRingInclusion hE) := by
  have e : ∀ M : Matrix (Fin m) (Fin m) (OE E), M.map (integerRingInclusion hE) = (integerRingInclusion hE).mapMatrix M := fun _ => rfl
  rw [gammaRatioNumerator, gammaMatrixEvalOne_integerRingInclusion, gammaMatrixEval_integerRingInclusion, e, e, e, e, ← RingHom.map_adjugate, ← RingHom.map_adjugate, ← map_mul,
    ← map_mul, ← map_mul, D.exact g hg, mapMatrix_smul]

theorem norm_prime_pow_le_norm_gammaRatioDenominator (g : G) : ‖(l : Ql l)‖ ^ (D.c + D.c) ≤
    ‖((gammaRatioDenominator (xR hE D g) (integerRingInclusion hE D.t1) (D.V0.map (integerRingInclusion hE)) : OE E') : Ql l)‖ := by
  rw [gammaRatioDenominator_integerRingInclusion, coe_integerRingInclusion]
  push_cast
  rw [norm_mul, pow_add]
  exact mul_le_mul D.g1b D.v0b (pw_pos _).le (norm_nonneg _)
end DatE
end FramedDeformation.ExtendedDatumBounds
end
end
section

open scoped Matrix Classical
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.DenominatorCongruence
open FramedDeformation.PseudoRepStatements FramedDeformation.PrimePowerNormBasics FramedDeformation.HankelDiscriminantFunctoriality FramedDeformation.TaylorRootUniqueness FramedDeformation.NumeratorDenominatorMaps

variable {l : ℕ} [Fact l.Prime] {m : ℕ}

def incl (E' : Cf l) : OE E' →+* Ol l where
  toFun o := ⟨(o : Ql l), o.2.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ev_incl {E' : Cf l} (f : (OE E')[X]) (t : OE E') :
    (f.map (incl E')).eval (incl E' t) = incl E' (f.eval t) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]

theorem derivative_map_incl_eval {E' : Cf l} (f : (OE E')[X]) (t : OE E') :
    (f.map (incl E')).derivative.eval (incl E' t) = incl E' (f.derivative.eval t) := by
  rw [Polynomial.derivative_map, ev_incl]

theorem norm_sub_root_le_pow_sub {E' : Cf l} (f : (OE E')[X]) (t0 y z : OE E') (c n : ℕ) (hcn : c ≤ n)
    (hd : ‖(l : Ql l)‖ ^ c ≤ ‖((f.derivative.eval t0 : OE E') : Ql l)‖)
    (hy : ‖((y - t0 : OE E') : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (c + 1))
    (hz : ‖((z - t0 : OE E') : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (c + 1))
    (fz : f.eval z = 0) (fy : ‖((f.eval y : OE E') : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ n) :
    ‖((y - z : OE E') : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (n - c) := by
  have := rootD (f.map (incl E')) (incl E' t0) (incl E' y) (incl E' z) c n hcn
    (by rw [derivative_map_incl_eval]; exact hd) (by rw [← map_sub]; exact hy) (by rw [← map_sub]; exact hz)
    (by rw [ev_incl, fz, map_zero]) (by rw [ev_incl]; exact fy)
  rw [← map_sub] at this
  exact this

theorem root_eq_coe_of_norm_sub_le {E' : Cf l} (f : (OE E')[X]) (t0 z : OE E') (c : ℕ)
    (hd : ‖(l : Ql l)‖ ^ c ≤ ‖((f.derivative.eval t0 : OE E') : Ql l)‖)
    (hz : ‖((z - t0 : OE E') : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (c + 1)) (fz : f.eval z = 0)
    (t : Ql l) (ht : (f.map (OE E').subtype).eval t = 0)
    (htd : ‖t - (t0 : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (c + 1)) : t = (z : Ql l) := by
  have ht1 : ‖t‖ ≤ 1 := by
    have : t = (t - t0) + (t0 : Ql l) := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (htd.trans (pow_le_one₀ (norm_nonneg _) norm_l.le)) (nle t0))
  set p : Ol l := ⟨t, mem_padicClosureIntegers_iff_norm_le_one₂.2 ht1⟩
  have hp : (f.map (incl E')).eval p = 0 := by
    have e : ((((f.map (incl E')).eval p : Ol l)) : Ql l) = (f.map (OE E').subtype).eval t := by
      have h1 : (f.map (OE E').subtype) = (f.map (incl E')).map (Ol l).subtype := by
        rw [Polynomial.map_map]; rfl
      rw [h1]
      conv_rhs => rw [Polynomial.eval_map]
      exact (Polynomial.eval₂_at_apply (Ol l).subtype p).symm
    exact Subtype.ext (by rw [e, ht]; rfl)
  have := root_unique_of_norm_sub_le (f.map (incl E')) (incl E' t0) p (incl E' z) c (by rw [derivative_map_incl_eval]; exact hd)
    (by exact htd) (by rw [← map_sub]; exact hz) (by rw [ev_incl, fz, map_zero]) hp
  exact congrArg Subtype.val this

section Cong
variable {K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') (y y' : TraceWordIndex m → K) (t t' : K)
  (hy : f ∘ y = f ∘ y') (ht : f t = f t')
include hy ht

theorem map_coordScaledCharpoly_eval_congr : f ((chY y).eval t) = f ((chY y').eval t') := by
  rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map,
    ← Polynomial.eval_map, ← coordScaledCharpoly_comp, ← coordScaledCharpoly_comp, hy, ht]

theorem map_coordScaledCharpoly_derivative_eval_congr : f ((chY y).derivative.eval t) = f ((chY y').derivative.eval t') := by
  rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map,
    ← Polynomial.eval_map, ← Polynomial.derivative_map, ← Polynomial.derivative_map, ← coordScaledCharpoly_comp,
    ← coordScaledCharpoly_comp, hy, ht]

theorem gammaRatioNumerator_map_congr (V : Matrix (Fin m) (Fin m) K) : (gammaRatioNumerator y t V).map f = (gammaRatioNumerator y' t' V).map f := by
  rw [← gammaRatioNumerator_comp, ← gammaRatioNumerator_comp, hy, ht]

theorem cg_dn (V : Matrix (Fin m) (Fin m) K) : f (gammaRatioDenominator y t V) = f (gammaRatioDenominator y' t' V) := by
  rw [← gammaRatioDenominator_comp, ← gammaRatioDenominator_comp, hy, ht]
end Cong

theorem map_leadingFactor_coordPowerValues_congr {K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') (y y' : TraceWordIndex m → K)
    (hy : f ∘ y = f ∘ y') : f (dsc m (hvY y)) = f (dsc m (hvY y')) := by
  rw [← dsc_comp_eq_map, ← dsc_comp_eq_map, ← coordPowerValues_comp, ← coordPowerValues_comp, hy]
end FramedDeformation.DenominatorCongruence
end
end
section

open scoped Matrix Classical
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.GoodLiftExistence
open FramedDeformation.PseudoRepStatements FramedDeformation.PrimePowerNormBasics FramedDeformation.HankelDiscriminantFunctoriality FramedDeformation.TaylorRootUniqueness FramedDeformation.NumeratorDenominatorMaps FramedDeformation.ExtendedDatumBounds FramedDeformation.DenominatorCongruence

variable {l : ℕ} [Fact l.Prime] {m : ℕ}

section Lift
variable {E E' : Cf l} (hE : E ≤ E') {H : Subgroup G} {R' : G → Matrix (Fin m) (Fin m) (OE E)}
  (D : Dat m E H R') {k M : ℕ} (τ : G → Trc E' k)

def Good (g : G) (x : TraceWordIndex m → OE E') (n0 : ℕ) (tN : OE E') : Prop :=
  (chY x).eval tN = 0 ∧ ‖((tN - integerRingInclusion hE D.t1 : OE E') : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (n0 - D.c) ∧
  ‖(l : Ql l)‖ ^ D.c ≤ ‖(((chY x).derivative.eval (integerRingInclusion hE D.t1) : OE E') : Ql l)‖ ∧
  nearbyCharpolyRoot ((OE E').subtype ∘ x) (D.t1 : Ql l) D.c = tN ∧
  ‖(l : Ql l)‖ ^ (D.c + D.c) ≤ ‖((gammaRatioDenominator x tN (D.V0.map (integerRingInclusion hE)) : OE E') : Ql l)‖ ∧
  ‖(l : Ql l)‖ ^ D.c ≤ ‖((dsc m (hvY x) : OE E') : Ql l)‖ ∧
  ∃ o : Matrix (Fin m) (Fin m) (OE E'),
    o.map (OE E').subtype = psi ((OE E').subtype ∘ x) (D.t1 : Ql l) D.c (D.V0.map (OE E).subtype) ∧
    gammaRatioDenominator x tN (D.V0.map (integerRingInclusion hE)) • o = gammaRatioNumerator x tN (D.V0.map (integerRingInclusion hE)) ∧
    ∀ i j, ‖(o i j : Ql l) - ((R' g i j : OE E) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (n0 - 3 * D.c)

theorem V0q : D.V0.map (OE E).subtype = (D.V0.map (integerRingInclusion hE)).map (OE E').subtype := by
  ext i j; rfl

theorem lift_good (hN : T.NewtonLemmaIntegral) (hE' : FiniteDimensional ℚ_[l] E')
    (hcl : ∀ w ∈ H, ∃ o : OE E', FramedDeformation.DefiniteSystemTruncation.mkT E' k o = τ w ∧
      ‖(o : Ql l) - (((R' w).trace : OE E) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ M)
    (hn0 : 3 * D.c + 1 ≤ min k M) (g : G) (hg : g ∈ H) (x : TraceWordIndex m → OE E')
    (hx : ∀ w, FramedDeformation.DefiniteSystemTruncation.mkT E' k (x w) = τ (wd D.h D.γ D.γ' g w)) :
    ∃ tN, Good hE D g x (min k M) tN := by
  set n0 := min k M with hn0d
  set c := D.c
  set t1' := integerRingInclusion hE D.t1
  set V0' := D.V0.map (integerRingInclusion hE)
  have hxx : ∀ w, ‖(x w : Ql l) - (xR hE D g w : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ n0 := by
    intro w
    obtain ⟨o, ho, hn⟩ := hcl _ (wd_mem H D.h D.γ D.γ' D.hH D.γH D.γ'H g hg w)
    exact lift_close τ _ _ o ho hn (x w) (hx w)
  have hmkn : ∀ n ≤ n0, (FramedDeformation.DefiniteSystemTruncation.mkT E' n) ∘ x = (FramedDeformation.DefiniteSystemTruncation.mkT E' n) ∘ xR hE D g := by
    intro n hn; funext w
    exact (mk_eq_iff _ _).2 ((hxx w).trans (norm_prime_pow_le_of_le hn))
  have hev : ‖(((chY x).eval t1' : OE E') : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ n0 := by
    have := map_coordScaledCharpoly_eval_congr (FramedDeformation.DefiniteSystemTruncation.mkT E' n0) x (xR hE D g) t1' t1' (hmkn n0 le_rfl) rfl
    rw [coordScaledCharpoly_eval_inclusion_eq_zero, map_zero] at this
    exact (mk_zero_iff _).1 this
  have hder : ‖(l : Ql l)‖ ^ c ≤ ‖(((chY x).derivative.eval t1' : OE E') : Ql l)‖ := by
    have h2 := (mk_eq_iff _ _).1 (map_coordScaledCharpoly_derivative_eval_congr (FramedDeformation.DefiniteSystemTruncation.mkT E' n0) x (xR hE D g) t1' t1' (hmkn n0 le_rfl) rfl)
    have h3 := norm_prime_pow_le_norm_derivative_eval_inclusion hE D g
    rw [neq (lt_of_le_of_lt h2 ((norm_prime_pow_lt_of_lt (by omega : c < n0)).trans_le h3))]
    exact h3
  obtain ⟨tN, hr, hd⟩ := hN l E' hE' (chY x) t1' c hder (hev.trans (norm_prime_pow_le_of_le (by omega)))
  have hd2 : ‖((tN - t1' : OE E') : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (n0 - c) := by
    have := norm_sub_root_le_pow_sub (chY x) t1' t1' tN c n0 (by omega) hder
      (by simpa using (pw_pos (l := l) (c + 1)).le) hd hr hev
    rw [← norm_neg] at this
    simpa using this
  have hc := coordScaledCharpoly_comp (OE E').subtype x
  have hrt : nearbyCharpolyRoot ((OE E').subtype ∘ x) (D.t1 : Ql l) c = tN := by
    have hq : (chY ((OE E').subtype ∘ x)).eval (tN : Ql l) = 0 := by
      rw [hc, Polynomial.eval_map, show ((tN : Ql l)) = (OE E').subtype tN from rfl,
        Polynomial.eval₂_at_apply, hr, map_zero]
    have hq2 : ‖(tN : Ql l) - (D.t1 : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (c + 1) := by
      rw [← coe_integerRingInclusion hE D.t1]; simpa using hd
    obtain ⟨h1, h2⟩ := nearbyCharpolyRoot_spec ((OE E').subtype ∘ x) (D.t1 : Ql l) c (tN : Ql l) hq hq2
    exact root_eq_coe_of_norm_sub_le (chY x) t1' tN c hder hd hr _ (by rw [← hc]; exact h1) h2
  set n1 := n0 - c
  have hm1 := hmkn n1 (by omega)
  have ht1 : FramedDeformation.DefiniteSystemTruncation.mkT E' n1 tN = FramedDeformation.DefiniteSystemTruncation.mkT E' n1 t1' := (mk_eq_iff _ _).2 hd2
  have hdn : ‖((gammaRatioDenominator x tN V0' : OE E') : Ql l) - (gammaRatioDenominator (xR hE D g) t1' V0' : OE E')‖ ≤ ‖(l : Ql l)‖ ^ n1 :=
    (mk_eq_iff _ _).1 (cg_dn _ x (xR hE D g) tN t1' hm1 ht1 V0')
  have hnm : ∀ i j, ‖((gammaRatioNumerator x tN V0' i j : OE E') : Ql l) - (gammaRatioNumerator (xR hE D g) t1' V0' i j : OE E')‖ ≤
      ‖(l : Ql l)‖ ^ n1 := by
    intro i j
    have := congrFun (congrFun (gammaRatioNumerator_map_congr (FramedDeformation.DefiniteSystemTruncation.mkT E' n1) x (xR hE D g) tN t1' hm1 ht1 V0') i) j
    exact (mk_eq_iff _ _).1 this
  have hdnb : ‖(l : Ql l)‖ ^ (c + c) ≤ ‖((gammaRatioDenominator x tN V0' : OE E') : Ql l)‖ := by
    have h3 := norm_prime_pow_le_norm_gammaRatioDenominator hE D g
    rw [neq (lt_of_le_of_lt hdn ((norm_prime_pow_lt_of_lt (by omega : c + c < n1)).trans_le h3))]
    exact h3
  have hds : ‖(l : Ql l)‖ ^ c ≤ ‖((dsc m (hvY x) : OE E') : Ql l)‖ := by
    have h2 := (mk_eq_iff _ _).1 (map_leadingFactor_coordPowerValues_congr (FramedDeformation.DefiniteSystemTruncation.mkT E' n0) x (xR hE D g) (hmkn n0 le_rfl))
    have h3 := norm_ell_pow_le_norm_dsc hE D g
    rw [neq (lt_of_le_of_lt h2 ((norm_prime_pow_lt_of_lt (by omega : c < n0)).trans_le h3))]
    exact h3
  refine ⟨tN, hr, hd2, hder, hrt, hdnb, hds, ?_⟩
  have hnR := gammaRatioNumerator_integerRingInclusion hE D g hg
  have hdR := gammaRatioDenominator_integerRingInclusion hE D g
  have hdn0 : ((gammaRatioDenominator x tN V0' : OE E') : Ql l) ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hdnb; exact absurd hdnb (not_le.2 (pw_pos _))
  have hk : ∀ i j, ‖((gammaRatioDenominator x tN V0' : OE E') : Ql l) * (((gammaRatioNumerator x tN V0' i j : OE E') : Ql l) /
      (gammaRatioDenominator x tN V0' : OE E') - ((R' g i j : OE E) : Ql l))‖ ≤ ‖(l : Ql l)‖ ^ n1 := by
    intro i j
    have e : ((gammaRatioDenominator x tN V0' : OE E') : Ql l) * (((gammaRatioNumerator x tN V0' i j : OE E') : Ql l) /
        (gammaRatioDenominator x tN V0' : OE E') - ((R' g i j : OE E) : Ql l)) =
        (((gammaRatioNumerator x tN V0' i j : OE E') : Ql l) - (gammaRatioNumerator (xR hE D g) t1' V0' i j : OE E')) +
        (((gammaRatioDenominator (xR hE D g) t1' V0' : OE E') : Ql l) - (gammaRatioDenominator x tN V0' : OE E')) * ((R' g i j : OE E) : Ql l) := by
      have e2 : ((gammaRatioNumerator (xR hE D g) t1' V0' i j : OE E') : Ql l) =
          ((gammaRatioDenominator (xR hE D g) t1' V0' : OE E') : Ql l) * ((R' g i j : OE E) : Ql l) := by
        rw [hnR, hdR]; simp [Matrix.smul_apply, coe_integerRingInclusion]
      rw [e2, mul_sub, mul_div_cancel₀ _ hdn0]; ring
    rw [e]
    refine norm_add_le_of_le_ultrametric (hnm i j) ?_
    rw [norm_mul]
    calc _ ≤ ‖(l : Ql l)‖ ^ n1 * 1 :=
          mul_le_mul (by rw [norm_sub_rev]; exact hdn) (nle _) (norm_nonneg _) (pw_pos _).le
      _ = _ := mul_one _
  have hk2 : ∀ i j, ‖((gammaRatioNumerator x tN V0' i j : OE E') : Ql l) / (gammaRatioDenominator x tN V0' : OE E') -
      ((R' g i j : OE E) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (n0 - 3 * c) := by
    intro i j
    have := norm_le_pow_sub_of_norm_mul_le hdnb (hk i j) (by omega : c + c ≤ n1)
    rwa [show n1 - (c + c) = n0 - 3 * c by omega] at this
  have hmem : ∀ i j, ((gammaRatioNumerator x tN V0' i j : OE E') : Ql l) / (gammaRatioDenominator x tN V0' : OE E') ∈ OE E' := by
    intro i j
    refine mem_coefficientRing_iff.2 ⟨div_mem (gammaRatioNumerator x tN V0' i j).2.1 (gammaRatioDenominator x tN V0').2.1, ?_⟩
    have : ((gammaRatioNumerator x tN V0' i j : OE E') : Ql l) / (gammaRatioDenominator x tN V0' : OE E') =
        (((gammaRatioNumerator x tN V0' i j : OE E') : Ql l) / (gammaRatioDenominator x tN V0' : OE E') - ((R' g i j : OE E) : Ql l)) +
        ((R' g i j : OE E) : Ql l) := by ring
    rw [this]
    exact norm_add_le_of_le_ultrametric ((hk2 i j).trans (pow_le_one₀ (norm_nonneg _) norm_l.le)) (nle _)
  refine ⟨Matrix.of fun i j => ⟨_, hmem i j⟩, ?_, ?_, fun i j => hk2 i j⟩
  · ext i j
    rw [psi, hrt, V0q hE D, show ((tN : Ql l)) = (OE E').subtype tN from rfl, gammaRatioNumerator_comp, gammaRatioDenominator_comp]
    simp [Matrix.smul_apply, div_eq_inv_mul]
    rfl
  · ext i j
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    push_cast
    rw [mul_div_cancel₀ _ hdn0]
end Lift
end FramedDeformation.GoodLiftExistence
end
end
section

open scoped Matrix Classical
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.SmallProductIndependence
open FramedDeformation.PseudoRepStatements FramedDeformation.PrimePowerNormBasics FramedDeformation.HankelDiscriminantFunctoriality FramedDeformation.TaylorRootUniqueness FramedDeformation.NumeratorDenominatorMaps FramedDeformation.ExtendedDatumBounds FramedDeformation.DenominatorCongruence

variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem norm_sum_le_of_forall_le₅ {ι : Type} (s : Finset ι) (f : ι → Ql l) {r : ℝ} (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖∑ i ∈ s, f i‖ ≤ r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact norm_add_le_of_le_ultrametric (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mul_small_l {E' : Cf l} (A B : Matrix (Fin m) (Fin m) (OE E')) {r : ℝ} (hr : 0 ≤ r)
    (hB : ∀ i j, ‖((B i j : OE E') : Ql l)‖ ≤ r) (i j : Fin m) : ‖(((A * B) i j : OE E') : Ql l)‖ ≤ r := by
  rw [Matrix.mul_apply]; push_cast
  refine norm_sum_le_of_forall_le₅ _ _ hr fun p _ => ?_
  rw [norm_mul]
  calc _ ≤ 1 * r := mul_le_mul (nle _) (hB p j) (norm_nonneg _) zero_le_one
    _ = r := one_mul r

theorem mul_small_r {E' : Cf l} (A B : Matrix (Fin m) (Fin m) (OE E')) {r : ℝ} (hr : 0 ≤ r)
    (hA : ∀ i j, ‖((A i j : OE E') : Ql l)‖ ≤ r) (i j : Fin m) : ‖(((A * B) i j : OE E') : Ql l)‖ ≤ r := by
  rw [Matrix.mul_apply]; push_cast
  refine norm_sum_le_of_forall_le₅ _ _ hr fun p _ => ?_
  rw [norm_mul]
  calc _ ≤ r * 1 := mul_le_mul (hA i p) (nle _) (norm_nonneg _) hr
    _ = r := mul_one r

theorem indep {E' : Cf l} (k c : ℕ) (hk : 3 * c + 1 ≤ k) (t1 : OE E') (V : Matrix (Fin m) (Fin m) (OE E'))
    (x x' : TraceWordIndex m → OE E') (hxx : (FramedDeformation.DefiniteSystemTruncation.mkT E' k) ∘ x = (FramedDeformation.DefiniteSystemTruncation.mkT E' k) ∘ x')
    (tN tN' : OE E') (o o' : Matrix (Fin m) (Fin m) (OE E'))
    (hr : (chY x).eval tN = 0) (hr' : (chY x').eval tN' = 0)
    (hd : ‖((tN - t1 : OE E') : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (c + 1))
    (hd' : ‖((tN' - t1 : OE E') : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (c + 1))
    (hder : ‖(l : Ql l)‖ ^ c ≤ ‖(((chY x).derivative.eval t1 : OE E') : Ql l)‖)
    (hdnb : ‖(l : Ql l)‖ ^ (c + c) ≤ ‖((gammaRatioDenominator x tN V : OE E') : Ql l)‖)
    (ho : gammaRatioDenominator x tN V • o = gammaRatioNumerator x tN V) (ho' : gammaRatioDenominator x' tN' V • o' = gammaRatioNumerator x' tN' V) :
    ∀ i j, ‖(o i j : Ql l) - (o' i j : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (k - 3 * c) := by
  have hfy : ‖(((chY x).eval tN' : OE E') : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ k := by
    have := map_coordScaledCharpoly_eval_congr (FramedDeformation.DefiniteSystemTruncation.mkT E' k) x x' tN' tN' hxx rfl
    rw [hr', map_zero] at this
    exact (mk_zero_iff _).1 this
  have htt := norm_sub_root_le_pow_sub (chY x) t1 tN' tN c k (by omega) hder hd' hd hr hfy
  set n1 := k - c
  have hm1 : (FramedDeformation.DefiniteSystemTruncation.mkT E' n1) ∘ x = (FramedDeformation.DefiniteSystemTruncation.mkT E' n1) ∘ x' := by
    funext w
    have := congrFun hxx w
    exact (mk_eq_iff _ _).2 (((mk_eq_iff _ _).1 this).trans (norm_prime_pow_le_of_le (by omega)))
  have ht1 : FramedDeformation.DefiniteSystemTruncation.mkT E' n1 tN = FramedDeformation.DefiniteSystemTruncation.mkT E' n1 tN' := by
    rw [mk_eq_iff, ← norm_neg]; simpa using htt
  have hdn := (mk_eq_iff _ _).1 (cg_dn _ x x' tN tN' hm1 ht1 V)
  intro i j
  have hnm := (mk_eq_iff _ _).1 (congrFun (congrFun (gammaRatioNumerator_map_congr (FramedDeformation.DefiniteSystemTruncation.mkT E' n1) x x' tN tN' hm1 ht1 V) i) j)
  have e1 := congrFun (congrFun ho i) j
  have e2 := congrFun (congrFun ho' i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at e1 e2
  have e : ((gammaRatioDenominator x tN V : OE E') : Ql l) * ((o i j : Ql l) - (o' i j : Ql l)) =
      (((gammaRatioNumerator x tN V i j : OE E') : Ql l) - (gammaRatioNumerator x' tN' V i j : OE E')) +
      (((gammaRatioDenominator x' tN' V : OE E') : Ql l) - (gammaRatioDenominator x tN V : OE E')) * (o' i j : Ql l) := by
    have f1 := congrArg (fun z : OE E' => (z : Ql l)) e1
    have f2 := congrArg (fun z : OE E' => (z : Ql l)) e2
    push_cast at f1 f2
    rw [← f1, ← f2]; ring
  have hsm : ‖((gammaRatioDenominator x tN V : OE E') : Ql l) * ((o i j : Ql l) - (o' i j : Ql l))‖ ≤ ‖(l : Ql l)‖ ^ n1 := by
    rw [e]
    refine norm_add_le_of_le_ultrametric hnm ?_
    rw [norm_mul]
    calc _ ≤ ‖(l : Ql l)‖ ^ n1 * 1 :=
          mul_le_mul (by rw [norm_sub_rev]; exact hdn) (nle _) (norm_nonneg _) (pw_pos _).le
      _ = _ := mul_one _
  have := norm_le_pow_sub_of_norm_mul_le hdnb hsm (by omega)
  rwa [show n1 - (c + c) = k - 3 * c by omega] at this
end FramedDeformation.SmallProductIndependence
end
end
section

namespace FramedDeformation.PseudoRepStatements

theorem newton_holds₂ : FramedDeformation.PseudoRepStatements.T.NewtonLemmaIntegral := by
  intro l _ E' fd f t0 d h1 h2
  exact FramedDeformation.NewtonRootApproximation.newton_exists_root_near fd f t0 d h1 h2

end FramedDeformation.PseudoRepStatements

end
section

open Module

namespace FramedDeformation.AdjugateRankOne

theorem adj_rank_one {K : Type} [Field K] {n : ℕ} (B : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (hB : B.det = 0) : ∃ x w : Fin (n+1) → K, B.adjugate = Matrix.vecMulVec x w := by
  by_cases h0 : B.adjugate = 0
  · exact ⟨0, 0, by rw [h0]; ext p q; simp [Matrix.vecMulVec]⟩
  obtain ⟨i, j, hij⟩ : ∃ i j, B.adjugate i j ≠ 0 := by
    by_contra hc; push Not at hc; exact h0 (Matrix.ext hc)
  have hsub : (B.submatrix j.succAbove i.succAbove).det ≠ 0 := by
    intro hd; apply hij; rw [Matrix.adjugate_fin_succ_eq_det_submatrix, hd, mul_zero]
  have hrB : n ≤ B.rank := by
    have h1 := Matrix.rank_of_det_ne_zero hsub
    have h2 := Matrix.rank_submatrix_le B j.succAbove i.succAbove
    simp only [Fintype.card_fin] at h1; omega
  have hmul : B * B.adjugate = 0 := by rw [Matrix.mul_adjugate, hB, zero_smul]
  have hsum := Matrix.rank_add_rank_le_card_of_mul_eq_zero hmul
  simp only [Fintype.card_fin] at hsum
  have hr1 : B.adjugate.rank ≤ 1 := by omega
  rw [Matrix.rank_eq_finrank_span_cols] at hr1
  set S := Submodule.span K (Set.range B.adjugate.col) with hSdef
  have hv : B.adjugate.col j ∈ S := Submodule.subset_span ⟨j, rfl⟩
  have hvne : (⟨B.adjugate.col j, hv⟩ : S) ≠ 0 := by
    intro h; apply hij
    have := congrArg (fun s : S => (s : Fin (n+1) → K) i) h
    simpa [Matrix.col] using this
  have hS1 : finrank K S = 1 := by
    apply le_antisymm hr1
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hvne⟩
  rw [finrank_eq_one_iff_of_nonzero' _ hvne] at hS1
  choose c hc using fun q => hS1 ⟨B.adjugate.col q, Submodule.subset_span ⟨q, rfl⟩⟩
  refine ⟨B.adjugate.col j, c, ?_⟩
  ext p q
  have := congrArg (fun s : S => (s : Fin (n+1) → K) p) (hc q)
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Matrix.col] at this
  simp only [Matrix.vecMulVec_apply, Matrix.col, mul_comm]
  rw [this]; rfl

theorem adjOne : FramedDeformation.PseudoRepStatements.T.AdjOne := by
  intro K _ m B hB
  cases m with
  | zero => exact ⟨0, 0, by ext p; exact p.elim0⟩
  | succ n => exact adj_rank_one B hB

end FramedDeformation.AdjugateRankOne
end
