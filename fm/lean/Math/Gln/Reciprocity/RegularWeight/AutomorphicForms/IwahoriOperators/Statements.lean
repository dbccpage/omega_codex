import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.Statements
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.FreeModule
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.GoodPlaces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.SymmetricPairingHomomorphism
section

open scoped Matrix Classical NumberField TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.DefiniteIwahoriStatements
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}

def gam (𝒜 : DefiniteAutomorphicForms E D C False ι wt R') (w : TameTaylorWilesSystems.Pl D.L) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (j : ℕ) : 𝒜.Γ :=
  𝒜.Fc.i w (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j))
def opW (𝒜 : DefiniteAutomorphicForms E D C False ι wt R') (w : TameTaylorWilesSystems.Pl D.L) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (V : Subgroup 𝒜.Γ) (j : ℕ) :
    Module.End (OE E) (𝒜.Γ → 𝒜.ι₀ → OE E) :=
  if j ≤ m then TameTaylorWilesSystems.hk V V 𝒜.τ (gam 𝒜 w ϖ j) else 1
def iwahoriOperatorU (𝒜 : DefiniteAutomorphicForms E D C False ι wt R') (w : TameTaylorWilesSystems.Pl D.L) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (V : Subgroup 𝒜.Γ) (j : ℕ) :
    Module.End (Ql l) (𝒜.Γ → 𝒜.ι₀ → Ql l) :=
  if j ≤ m then TameTaylorWilesSystems.hk V V (fun g => (𝒜.τ g).map ((↑) : OE E → Ql l)) (gam 𝒜 w ϖ j) else 1
def FmQ (𝒜 : DefiniteAutomorphicForms E D C False ι wt R') (V : Subgroup 𝒜.Γ) : Submodule (Ql l) (𝒜.Γ → 𝒜.ι₀ → Ql l) :=
  TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ V fun g => (𝒜.τ g).map ((↑) : OE E → Ql l)
def ConstituentAtLevel₂ (𝒜 : DefiniteAutomorphicForms E D C False ι wt R') (V : Subgroup 𝒜.Γ) (x : 𝒜.A.X) : Submodule (Ql l) (𝒜.Γ → 𝒜.ι₀ → Ql l) :=
  𝒜.A.V x ⊓ FmQ 𝒜 V

structure IwahoriOperatorData (𝒜 : DefiniteAutomorphicForms E D C False ι wt R') (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl D.L) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ)
    (u : ℕ → Ql l) (φ : G) (e : ℕ) : Prop where
  mem : ∀ (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ), Q.Ok l n D.F D.L D.T → ∀ j, ∀ f ∈ M1 𝒜 Q (l ^ n),
    opW 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j f ∈ M1 𝒜 Q (l ^ n)
  comm : ∀ (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ), Q.Ok l n D.F D.L D.T → ∀ j, ∀ f ∈ M1 𝒜 Q (l ^ n),
    (∀ j', opW 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j (opW 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j' f) =
      opW 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j' (opW 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j f)) ∧
    ∀ s, opW 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j (TameSemisimpleStatements.opG 𝒜 Q n s f) = TameSemisimpleStatements.opG 𝒜 Q n s (opW 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j f)
  memB : ∀ j, ∀ f ∈ M0 𝒜, opW 𝒜 w ϖ 𝒜.U j f ∈ M0 𝒜
  commB : ∀ j, ∀ f ∈ M0 𝒜, (∀ j', opW 𝒜 w ϖ 𝒜.U j (opW 𝒜 w ϖ 𝒜.U j' f) = opW 𝒜 w ϖ 𝒜.U j' (opW 𝒜 w ϖ 𝒜.U j f)) ∧
    ∀ w' k, Good D w' → opW 𝒜 w ϖ 𝒜.U j (opT 𝒜 w' k f) = opT 𝒜 w' k (opW 𝒜 w ϖ 𝒜.U j f)
  stab : ∀ (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ), Q.Ok l n D.F D.L D.T → ∀ x j, ∀ f ∈ ConstituentAtLevel₂ 𝒜 (KlQ 𝒜 Q (l ^ n)) x,
    iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j f ∈ 𝒜.A.V x
  uni : ∀ (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ), Q.Ok l n D.F D.L D.T → ∀ x, Irr (Gal D.L) (gen (𝒜.A.r x)) →
    ∀ f ∈ ConstituentAtLevel₂ 𝒜 (KlQ 𝒜 Q (l ^ n)) x, f ≠ 0 → ∀ lam : ℕ → Ql l,
    (∀ j ≤ m, lam j ≠ 0 ∧ iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j f = lam j • f) → ∀ P ∈ U₀, IwahoriSelfPatching.IsUnipotentOnInertia D.L P (gen (𝒜.A.r x))
  es : ∀ (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ), Q.Ok l n D.F D.L D.T → ∀ x, Irr (Gal D.L) (gen (𝒜.A.r x)) →
    ∀ f ∈ ConstituentAtLevel₂ 𝒜 (KlQ 𝒜 Q (l ^ n)) x, f ≠ 0 → ∀ lam : ℕ → Ql l,
    (∀ j ≤ m, lam j ≠ 0 ∧ iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j f = lam j • f) → IwahoriSelfPatching.EichlerShimuraRelationAt (gen (𝒜.A.r x)) φ (IwahoriSelfPatching.aU w lam)
  nil : ∀ (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ), Q.Ok l n D.F D.L D.T → ∀ x, Irr (Gal D.L) (gen (𝒜.A.r x)) →
    ∀ T ∈ Algebra.adjoin (Ql l) (Set.range (iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)))),
    (∀ f ∈ ConstituentAtLevel₂ 𝒜 (KlQ 𝒜 Q (l ^ n)) x, ∀ lam : ℕ → Ql l,
      (∀ j ≤ m, iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j f = lam j • f) → T f = 0) →
    ∀ f ∈ ConstituentAtLevel₂ 𝒜 (KlQ 𝒜 Q (l ^ n)) x, (T ^ e) f = 0
  seed : ∃ x, ∃ f ∈ ConstituentAtLevel₂ 𝒜 𝒜.U x, f ≠ 0 ∧ Iso (Gal D.L) (gen R') (gen (𝒜.A.r x)) ∧
    ∀ j ≤ m, iwahoriOperatorU 𝒜 w ϖ 𝒜.U j f = u j • f
  intg : ∀ j ≤ m, u j ∈ OE E
  gal : φ ∈ Gal D.L
  lvU : ∀ (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ), Q.Ok l n D.F D.L D.T → (∀ i, Dec (Q.P i) ≤ Gal D.L) →
    ∀ (A : Type) [CommRing A] (σ : OE E →+* A) (j : Fin (m + 1)),
    (∀ f ∈ FramedDeformation.LevelCoinductionStatements.FormsOfLevelOverRing 𝒜 Q σ,
      TameTaylorWilesSystems.hk (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) (gam 𝒜 w ϖ j) f ∈ FramedDeformation.LevelCoinductionStatements.FormsOfLevelOverRing 𝒜 Q σ ∧
      (∀ j' : Fin (m + 1), TameTaylorWilesSystems.hk (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) (gam 𝒜 w ϖ j)
        (TameTaylorWilesSystems.hk (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) (gam 𝒜 w ϖ j') f) =
        TameTaylorWilesSystems.hk (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) (gam 𝒜 w ϖ j')
        (TameTaylorWilesSystems.hk (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) (gam 𝒜 w ϖ j) f)) ∧
      ∀ i : PlacesAwayFromTaylorWiles D Q, TameTaylorWilesSystems.hk (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) (gam 𝒜 w ϖ j)
        (FramedDeformation.LevelHeckeStatements.hkI 𝒜 Q σ i f) = FramedDeformation.LevelHeckeStatements.hkI 𝒜 Q σ i
        (TameTaylorWilesSystems.hk (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) (gam 𝒜 w ϖ j) f)) ∧
    ∀ g : NormFunctor.GQ (taylorWilesPlace (D := D) Q) m, Commute (FramedDeformation.LevelTranslationCommutation.trF (ι := 𝒜.ι₀) (A := A) (FramedDeformation.LevelCoinductionStatements.prI 𝒜 Q g))
      (TameTaylorWilesSystems.hk (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) (gam 𝒜 w ϖ j))
  apart : ∀ (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ), Q.Ok l n D.F D.L D.T → ∀ i (h : TameTaylorWilesSystems.Gv w m),
    𝒜.Fc.p (taylorWilesPlace (D := D) Q i) (𝒜.Fc.i w h) = 1
  okU : ∀ j ≤ m, TameTaylorWilesSystems.Ok 𝒜.U 𝒜.U 𝒜.τ (gam 𝒜 w ϖ j)
  okK : ∀ (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ), Q.Ok l n D.F D.L D.T → ∀ j ≤ m,
    TameTaylorWilesSystems.Ok (KlQ 𝒜 Q (l ^ n)) (KlQ 𝒜 Q (l ^ n)) 𝒜.τ (gam 𝒜 w ϖ j)
  okL : ∀ (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ), Q.Ok l n D.F D.L D.T → ∀ j ≤ m,
    TameTaylorWilesSystems.Ok (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) 𝒜.τ (gam 𝒜 w ϖ j)
  conjInvariant : ∀ t ∈ 𝒜.U, ∀ h, (𝒜.Fc.i w h)⁻¹ * t * 𝒜.Fc.i w h ∈ 𝒜.U →
    𝒜.τ ((𝒜.Fc.i w h)⁻¹ * t * 𝒜.Fc.i w h) = 𝒜.τ t

structure BaseActU (𝒜 : DefiniteAutomorphicForms E D C False ι wt R') (w : TameTaylorWilesSystems.Pl D.L) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) {q : ℕ} (Q : TaylorWilesPrimes q)
    (I : Type) (inj : I → I₀ D) : Type 1 where
  𝕋 : Type
  [cr : CommRing 𝕋]
  [al : Algebra (OE E) 𝕋]
  act : 𝕋 →ₐ[OE E] Module.End (OE E) (M0 𝒜)
  e : NormFunctor.PPa E q m (I ⊕ Fin (m + 1)) →+* 𝕋
  eC : ∀ a, e (MvPolynomial.C a) = algebraMap (OE E) 𝕋 (MvPowerSeries.constantCoeff a)
  eX : ∀ i (v : M0 𝒜), (act (e (X (Sum.inl (Sum.inl i)))) v : 𝒜.Γ → 𝒜.ι₀ → OE E) = opT 𝒜 (frobeniusPlace (inj i)) 1 v
  eU : ∀ (j : Fin (m + 1)) (v : M0 𝒜),
    (act (e (X (Sum.inl (Sum.inr j)))) v : 𝒜.Γ → 𝒜.ι₀ → OE E) = opW 𝒜 w ϖ 𝒜.U j v
  eE : ∀ (z : Fin q × Fin m) (v : M0 𝒜),
    (act (e (X (Sum.inr z))) v : 𝒜.Γ → 𝒜.ι₀ → OE E) = opT 𝒜 (taylorWilesPlace (D := D) Q z.1) (z.2.val + 1) v
attribute [instance] BaseActU.cr BaseActU.al

def K0U {𝒜 : DefiniteAutomorphicForms E D C False ι wt R'} {w : TameTaylorWilesSystems.Pl D.L} {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} {q : ℕ} {Q : TaylorWilesPrimes q} {I : Type}
    {inj : I → I₀ D} (b : BaseActU 𝒜 w ϖ Q I inj) (r j : ℕ) (f : NormFunctor.PPa E q m (I ⊕ Fin (m + 1))) : Prop :=
  j ≠ 0 ∨ ∀ v : M0 𝒜, b.act (b.e f) v ∈ (maximalIdeal (OE E) ^ r • ⊤ : Submodule (OE E) (M0 𝒜))

def K1U {q : ℕ} {Q : TaylorWilesPrimes q} {I : Type} {ψ : I → G} {H : DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C I ψ}
    (act : NormFunctor.TTa E q m (I ⊕ Fin (m + 1)) →ₐ[OE E] Module.End (OE E) H.M) (b : ℕ)
    (f : NormFunctor.TTa E q m (I ⊕ Fin (m + 1))) : Prop :=
  ∀ v : H.M, ∃ v', act f v = (l : OE E) ^ b • v'

def LevelActionRealisesU (𝒜 : DefiniteAutomorphicForms E D C False ι wt R') (w : TameTaylorWilesSystems.Pl D.L) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ)
    (H : DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C (PlacesAwayFromTaylorWiles D Q) (frb ∘ Subtype.val))
    (act : NormFunctor.TTa E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) →ₐ[OE E] Module.End (OE E) H.M) : Prop :=
  (∀ p, act (MvPolynomial.rename (Sum.map Sum.inl id) p) = H.act p) ∧ ∃ e : H.M ≃ₗ[OE E] M1 𝒜 Q (l ^ n),
    (∀ i v, (e (H.act (MvPolynomial.X (Sum.inl i)) v) : 𝒜.Γ → 𝒜.ι₀ → OE E) =
      TameTaylorWilesSystems.hk (KlQ 𝒜 Q (l ^ n)) (KlQ 𝒜 Q (l ^ n)) 𝒜.τ
        (𝒜.Fc.i (frobeniusPlace i.1) (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace i.1)) (TameTaylorWilesSystems.firstS m 1))) (e v)) ∧
    (∀ z v, (e (H.act (DefiniteSystemTruncation.dI z) v) : 𝒜.Γ → 𝒜.ι₀ → OE E) =
      𝒜.Fc.tr (taylorWilesPlace Q z.1) (OE E) 𝒜.ι₀ (NormFunctor.diagonalUnitAt (uQ (D := D) Q z.1) z.2) (e v)) ∧
    (∀ z v, (e (H.act (DefiniteSystemTruncation.uI z) v) : 𝒜.Γ → 𝒜.ι₀ → OE E) =
      TameTaylorWilesSystems.hk (KlQ 𝒜 Q (l ^ n)) (KlQ 𝒜 Q (l ^ n)) 𝒜.τ
        (𝒜.Fc.i (taylorWilesPlace Q z.1) (TameTaylorWilesSystems.diagonalPowerOnSet (pQ (D := D) Q z.1) (TameTaylorWilesSystems.firstS m (z.2.val + 1)))) (e v)) ∧
    ∀ (j : Fin (m + 1)) v, (e (act (MvPolynomial.X (Sum.inl (Sum.inr j))) v) : 𝒜.Γ → 𝒜.ι₀ → OE E) =
      opW 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j (e v)

def HasIwahoriAutomorphicData (E : Cf l) (D : GlobalLiftingData l E m) (C : LocalRepCondition l m) (ι : Ql l ≃+* ℂ) {K : Fld} [NumberField K]
    (wt : (K →+* ℂ) → Fin m → ℤ) (r : Rep m (Ol l)) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl K) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ)
    (u : ℕ → Ql l) (φ : G) (h : D.L = K) : Prop := by
  subst h
  exact ∃ (e : ℕ) (𝒜 : DefiniteAutomorphicForms E D C False ι wt r), IwahoriOperatorData 𝒜 U₀ w ϖ u φ e

namespace T
def AutExU : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (wt : (K →+* ℂ) → Fin m → ℤ) (π : Cusp K (Fin m)) (r : Rep m (Ol l)) (B₀ : Finset ℕ) (U₀ : Set (Ideal Zb))
  (w : TameTaylorWilesSystems.Pl K) (P₀ : Ideal Zb) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (C : LocalRepCondition l m), IwahoriSelfPatching.EichlerShimuraAllForms l m K ι →
  IwahoriSelfPatching.Ready K ι wt π r B₀ U₀ → P₀ ∈ U₀ →
  TameTaylorWilesSystems.Ov w P₀ → TameTaylorWilesSystems.Unif ϖ → IwahoriSelfPatching.HasIwahoriEigenvector₂ ι π w ϖ u → φ ∈ loc K P₀ →
  TameTaylorWilesSystems.rc w P₀ φ⁻¹ = ϖ → C.Aut False K ι wt → C.Inv →
  ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧ ∀ (E : Cf l) (D : GlobalLiftingData l E m), E₀ ≤ E → D.F = kp K →
  ∀ h : D.L = K, D.Ok → D.pol → (∀ g ∈ Gal K, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen r g).val) →
  (∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out D.F D.T P ↔ Off B₀ P)) → HasIwahoriAutomorphicData E D C ι wt r U₀ w ϖ u φ h
def BaseExU : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl D.L)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (e : ℕ) (𝒜 : DefiniteAutomorphicForms E D C False ι wt R') (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ),
  IwahoriOperatorData 𝒜 U₀ w ϖ u φ e → D.Ok → Q.Ok l n D.F D.L D.T → Nonempty (BaseActU 𝒜 w ϖ Q (PlacesAwayFromTaylorWiles D Q) Subtype.val)
def SeedEndU : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl D.L)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (e : ℕ) (q : ℕ) (Q : ℕ → TaylorWilesPrimes q) [IsLocalRing (PS E (q * 1))]
  (𝒜 : DefiniteAutomorphicForms E D C False ι wt R') (b : ∀ n, BaseActU 𝒜 w ϖ (Q n) (PlacesAwayFromTaylorWiles D (Q n)) Subtype.val),
  IwahoriOperatorData 𝒜 U₀ w ϖ u φ e → D.Ok → (∀ g ∈ Gal D.L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val) →
  (∀ n, (Q n).Ok l n D.F D.L D.T) →
  ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → ∃ y : (∀ n, NormFunctor.PPa E q m (PlacesAwayFromTaylorWiles D (Q n) ⊕ Fin (m + 1))) →+* Ql l,
    NormFunctor.AugPt (NormFunctor.constantPolyPiHom E q m fun n => PlacesAwayFromTaylorWiles D (Q n) ⊕ Fin (m + 1)) y ∧ NormFunctor.OccursAlongUltrafilter U (fun n => K0U (b n)) y 0 ∧
    (∀ j : Fin (m + 1), y (fun _ => X (Sum.inl (Sum.inr j))) = u j ∧ u j ∈ OE E) ∧
    (∀ i : ∀ n, PlacesAwayFromTaylorWiles D (Q n), Tendsto (fun n => (((D.R' (frb (i n).1)⁻¹).toBlocks₁₁.trace : OE E) : Ql l))
      (U : Filter ℕ) (nhds (y fun n => X (Sum.inl (Sum.inl (i n)))))) ∧
    ∀ s : Fin q × Fin m, Tendsto (fun n => (((-1 : OE E) ^ (s.2.val + 1) *
      (D.R' ((Q n).φ s.1)⁻¹).toBlocks₁₁.charpoly.coeff (m - 1 - s.2.val) : OE E) : Ql l))
      (U : Filter ℕ) (nhds (y fun n => X (Sum.inr s)))
def HeckeModuleWithUExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl D.L)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (e : ℕ) (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ) (𝒜 : DefiniteAutomorphicForms E D C False ι wt R'),
  IwahoriOperatorData 𝒜 U₀ w ϖ u φ e → D.Ok → D.pol → 1 < m →
  (∀ g ∈ Gal D.L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val) → C.Inv →
  Q.Ok l n D.F D.L D.T → (∀ i, Dec (Q.P i) ≤ Gal D.L) →
  ∃ (H : DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C (PlacesAwayFromTaylorWiles D Q) (frb ∘ Subtype.val))
    (act : NormFunctor.TTa E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) →ₐ[OE E] Module.End (OE E) H.M),
    LevelActionRealisesU 𝒜 w ϖ Q n H act ∧ IwahoriSelfPatching.IwahoriExtendedAction H U₀ (Ideal.absNorm w.asIdeal) e φ act
def LevExU : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl D.L)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (e : ℕ) (q : ℕ) (Q : ℕ → TaylorWilesPrimes q) [IsLocalRing (PS E (q * 1))]
  (𝒜 : DefiniteAutomorphicForms E D C False ι wt R') (bA : ∀ n, BaseActU 𝒜 w ϖ (Q n) (PlacesAwayFromTaylorWiles D (Q n)) Subtype.val)
  (H : ∀ n, DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D (Q n) C (PlacesAwayFromTaylorWiles D (Q n)) (frb ∘ Subtype.val))
  (act : ∀ n, NormFunctor.TTa E q m (PlacesAwayFromTaylorWiles D (Q n) ⊕ Fin (m + 1)) →ₐ[OE E] Module.End (OE E) (H n).M),
  IwahoriOperatorData 𝒜 U₀ w ϖ u φ e → D.Ok → D.pol → 1 < m → C.Inv →
  (∀ n, (Q n).Ok l n D.F D.L D.T ∧ ∀ i, Dec ((Q n).P i) ≤ Gal D.L) → (∀ n, LevelActionRealisesU 𝒜 w ϖ (Q n) n (H n) (act n)) →
  ∃ (H₀ : ℕ → Type) (G' : ℕ), (∀ j, Finite (H₀ j) ∧ Nonempty (H₀ j) ∧ (0 < j → Subsingleton (H₀ j))) ∧
    ∀ k > 0, ∃ b₀, ∀ b ≥ b₀, ∃ n₀, ∀ n ≥ n₀,
      NormFunctor.LevOut E m q 0 G' k (PlacesAwayFromTaylorWiles D (Q n) ⊕ Fin (m + 1)) H₀ (K0U (bA n)) (K1U (act n) b)
end T
end FramedDeformation.DefiniteIwahoriStatements
end
end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

namespace FramedDeformation.DefiniteIwahoriSystem
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteIwahoriStatements

theorem defSysU_asm (hA : FramedDeformation.DefiniteIwahoriStatements.T.AutExU) (hI : FramedDeformation.DefiniteUnitaryForms.T.Idx) (hB : FramedDeformation.DefiniteIwahoriStatements.T.BaseExU)
    (hS : FramedDeformation.DefiniteIwahoriStatements.T.SeedEndU) (hH : FramedDeformation.DefiniteIwahoriStatements.T.HeckeModuleWithUExists) (hL : FramedDeformation.DefiniteIwahoriStatements.T.LevExU) : FramedDeformation.IwahoriSelfPatching.T.DefSysU := by
  intro l _ m K _ ι wt π r B₀ U₀ w P₀ ϖ u φ C hES hR hP0 hOv hU hIw hφ hrc hCA hCI
  obtain ⟨E₀, hE₀, hE⟩ := hA l m K ι wt π r B₀ U₀ w P₀ ϖ u φ C hES hR hP0 hOv hU hIw hφ hrc hCA hCI
  refine ⟨E₀, hE₀, ?_⟩
  intro E D hle hF hLK q Q _ hOk polarization_condition hRc hOut hQ
  have hUC := hE E D hle hF hLK hOk polarization_condition hRc hOut
  subst hLK
  obtain ⟨e, 𝒜, hW⟩ := hUC
  have hm : 1 < m := hR.seed.one
  have bA : ∀ n, BaseActU 𝒜 w ϖ (Q n) (PlacesAwayFromTaylorWiles D (Q n)) Subtype.val := fun n =>
    Classical.choice (hB l E m D C ι wt r U₀ w ϖ u φ e 𝒜 q (Q n) n hW hOk (hQ n).1)
  have HH : ∀ n, ∃ (H : DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D (Q n) C (PlacesAwayFromTaylorWiles D (Q n)) (frb ∘ Subtype.val))
      (act : NormFunctor.TTa E q m (PlacesAwayFromTaylorWiles D (Q n) ⊕ Fin (m + 1)) →ₐ[OE E] Module.End (OE E) H.M),
      LevelActionRealisesU 𝒜 w ϖ (Q n) n H act ∧ IwahoriSelfPatching.IwahoriExtendedAction H U₀ (Ideal.absNorm w.asIdeal) e φ act := fun n =>
    hH l E m D C ι wt r U₀ w ϖ u φ e q (Q n) n 𝒜 hW hOk polarization_condition hm hRc hCI (hQ n).1 (hQ n).2
  choose H act hLD hExt using HH
  obtain ⟨H₀, G', hH₀, hLev⟩ := hL l E m D C ι wt r U₀ w ϖ u φ e q Q 𝒜 bA H act hW hOk polarization_condition hm hCI hQ hLD
  obtain ⟨_, hgal, hden⟩ := hI l E m D q Q hOk fun n => (hQ n).1
  refine ⟨fun n => PlacesAwayFromTaylorWiles D (Q n), I₀ D, fun n => Subtype.val, frb, H₀, fun n => K0U (bA n), G', e, H, act,
    hExt, hH₀, hLev, hgal, fun n => ?_, hden, fun U hU => ?_⟩
  · intro a b hab
    exact Subtype.val_injective (Subtype.val_injective hab)
  · exact hS l E m D C ι wt r U₀ w ϖ u φ e q Q 𝒜 bA hW hOk hRc (fun n => (hQ n).1) U hU

end FramedDeformation.DefiniteIwahoriSystem
end
section

open scoped Matrix Classical NumberField TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.IwahoriPlaceData
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteIwahoriStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}

structure IwahoriPlaceLocalData (𝒜 : DefiniteAutomorphicForms E D C False ι wt R') (w : TameTaylorWilesSystems.Pl D.L) : Prop where
  pi : ∀ h, 𝒜.Fc.p w (𝒜.Fc.i w h) = h
  cm : ∀ g h, 𝒜.Fc.p w g = 1 → Commute g (𝒜.Fc.i w h)
  projMemIwahori : ∀ g ∈ 𝒜.U, 𝒜.Fc.p w g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w m
  iU : ∀ h ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w m, 𝒜.Fc.i w h ∈ 𝒜.U
  po : ∀ w', TameTaylorWilesSystems.Gd D.F D.T w' → (∀ h, 𝒜.Fc.p w' (𝒜.Fc.i w h) = 1) ∧ ∀ h, 𝒜.Fc.p w (𝒜.Fc.i w' h) = 1
  localCondition₂ : ∀ x, Irr (Gal D.L) (gen (𝒜.A.r x)) → 𝒜.A.V x ≤ Submodule.span (Ql l)
    {f | ∃ ψ : ((𝒜.A.π x).loc w).Y →ₛₗ[ι.symm.toRingHom] (𝒜.Γ → 𝒜.ι₀ → Ql l), (∀ y, ψ y ∈ 𝒜.A.V x) ∧
      (∀ h y, ψ (((𝒜.A.π x).loc w).π h y) = 𝒜.Fc.tr w _ _ h (ψ y)) ∧ ∃ y, f = ψ y}
  iwahori_invariant : ∀ g ∈ 𝒜.U, ∀ h ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w m, 𝒜.τ (g * 𝒜.Fc.i w h) = 𝒜.τ g

structure IwahoriPlaceProperties (𝒜 : DefiniteAutomorphicForms E D C False ι wt R') (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl D.L) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ)
    (u : ℕ → Ql l) (φ : G) : Prop where
  unif : TameTaylorWilesSystems.Unif ϖ
  pi : ∀ h, 𝒜.Fc.p w (𝒜.Fc.i w h) = h
  cm : ∀ g h, 𝒜.Fc.p w g = 1 → Commute g (𝒜.Fc.i w h)
  projMemIwahoriOfMem : ∀ g ∈ 𝒜.U, 𝒜.Fc.p w g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w m
  iU : ∀ h ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w m, 𝒜.Fc.i w h ∈ 𝒜.U
  po : ∀ w', TameTaylorWilesSystems.Gd D.F D.T w' → (∀ h, 𝒜.Fc.p w' (𝒜.Fc.i w h) = 1) ∧ ∀ h, 𝒜.Fc.p w (𝒜.Fc.i w' h) = 1
  translate_stable : ∀ x h, ∀ f ∈ 𝒜.A.V x, 𝒜.Fc.tr w (Ql l) 𝒜.ι₀ h f ∈ 𝒜.A.V x
  localCondition₂ : ∀ x, Irr (Gal D.L) (gen (𝒜.A.r x)) → 𝒜.A.V x ≤ Submodule.span (Ql l)
    {f | ∃ ψ : ((𝒜.A.π x).loc w).Y →ₛₗ[ι.symm.toRingHom] (𝒜.Γ → 𝒜.ι₀ → Ql l), (∀ y, ψ y ∈ 𝒜.A.V x) ∧
      (∀ h y, ψ (((𝒜.A.π x).loc w).π h y) = 𝒜.Fc.tr w _ _ h (ψ y)) ∧ ∃ y, f = ψ y}
  iwahori_invariant : ∀ g ∈ 𝒜.U, ∀ h ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w m, 𝒜.τ (g * 𝒜.Fc.i w h) = 𝒜.τ g
  conjInvariantOfMem : ∀ t ∈ 𝒜.U, ∀ h, (𝒜.Fc.i w h)⁻¹ * t * 𝒜.Fc.i w h ∈ 𝒜.U →
    𝒜.τ ((𝒜.Fc.i w h)⁻¹ * t * 𝒜.Fc.i w h) = 𝒜.τ t
  splU : ∀ P ∈ U₀, Spl D.L P ∧ (l : Zb) ∉ P
  placesOverCondition : ∃ P₀ ∈ U₀, TameTaylorWilesSystems.Ov w P₀ ∧ φ ∈ loc D.L P₀ ∧ TameTaylorWilesSystems.rc w P₀ φ⁻¹ = ϖ
  existsIwahoriPlace : ∀ P ∈ U₀, ∃ (w' : TameTaylorWilesSystems.Pl D.L) (P' : Ideal Zb) (ϖ' : (TameTaylorWilesSystems.Fv w')ˣ), P' ∈ U₀ ∧ TameTaylorWilesSystems.Ov w' P' ∧
    (∃ g ∈ Gal D.F, g • P' = P) ∧ TameTaylorWilesSystems.Unif ϖ' ∧ IwahoriPlaceLocalData 𝒜 w'
  seed : ∃ x, ∃ f ∈ ConstituentAtLevel₂ 𝒜 𝒜.U x, f ≠ 0 ∧ Iso (Gal D.L) (gen R') (gen (𝒜.A.r x)) ∧
    ∀ j ≤ m, iwahoriOperatorU 𝒜 w ϖ 𝒜.U j f = u j • f
  intg : ∀ j ≤ m, u j ∈ OE E
  gal : φ ∈ Gal D.L

def IwahoriAutomorphicOutput (E : Cf l) (D : GlobalLiftingData l E m) (C : LocalRepCondition l m) (ι : Ql l ≃+* ℂ) {K : Fld} [NumberField K]
    (wt : (K →+* ℂ) → Fin m → ℤ) (r : Rep m (Ol l)) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl K) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ)
    (u : ℕ → Ql l) (φ : G) (h : D.L = K) : Prop := by
  subst h
  exact IwahoriSelfPatching.EichlerShimuraAllForms l m D.L ι ∧ ∃ 𝒜 : DefiniteAutomorphicForms E D C False ι wt r, IwahoriPlaceProperties 𝒜 U₀ w ϖ u φ

namespace T
def AutExW : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (wt : (K →+* ℂ) → Fin m → ℤ) (π : Cusp K (Fin m)) (r : Rep m (Ol l)) (B₀ : Finset ℕ) (U₀ : Set (Ideal Zb))
  (w : TameTaylorWilesSystems.Pl K) (P₀ : Ideal Zb) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (C : LocalRepCondition l m), IwahoriSelfPatching.EichlerShimuraAllForms l m K ι →
  IwahoriSelfPatching.Ready K ι wt π r B₀ U₀ → P₀ ∈ U₀ →
  TameTaylorWilesSystems.Ov w P₀ → TameTaylorWilesSystems.Unif ϖ → IwahoriSelfPatching.HasIwahoriEigenvector₂ ι π w ϖ u → φ ∈ loc K P₀ →
  TameTaylorWilesSystems.rc w P₀ φ⁻¹ = ϖ → C.Aut False K ι wt → C.Inv →
  ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧ ∀ (E : Cf l) (D : GlobalLiftingData l E m), E₀ ≤ E → D.F = kp K →
  ∀ h : D.L = K, D.Ok → D.pol → (∀ g ∈ Gal K, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen r g).val) →
  (∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out D.F D.T P ↔ Off B₀ P)) → IwahoriAutomorphicOutput E D C ι wt r U₀ w ϖ u φ h
def IwahoriOperatorsPreserveForms : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl D.L)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (𝒜 : DefiniteAutomorphicForms E D C False ι wt R'), IwahoriPlaceProperties 𝒜 U₀ w ϖ u φ → D.Ok →
  (∀ (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ), Q.Ok l n D.F D.L D.T → ∀ j, ∀ f ∈ M1 𝒜 Q (l ^ n),
    opW 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j f ∈ M1 𝒜 Q (l ^ n)) ∧
  (∀ (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ), Q.Ok l n D.F D.L D.T → ∀ j, ∀ f ∈ M1 𝒜 Q (l ^ n),
    (∀ j', opW 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j (opW 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j' f) = opW 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j' (opW 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j f)) ∧
    ∀ s, opW 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j (TameSemisimpleStatements.opG 𝒜 Q n s f) = TameSemisimpleStatements.opG 𝒜 Q n s (opW 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j f)) ∧
  (∀ j, ∀ f ∈ M0 𝒜, opW 𝒜 w ϖ 𝒜.U j f ∈ M0 𝒜) ∧
  ∀ j, ∀ f ∈ M0 𝒜, (∀ j', opW 𝒜 w ϖ 𝒜.U j (opW 𝒜 w ϖ 𝒜.U j' f) = opW 𝒜 w ϖ 𝒜.U j' (opW 𝒜 w ϖ 𝒜.U j f)) ∧
    ∀ w' k, Good D w' → opW 𝒜 w ϖ 𝒜.U j (opT 𝒜 w' k f) = opT 𝒜 w' k (opW 𝒜 w ϖ 𝒜.U j f)
def IwahoriOperatorsPreserveConstituents : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl D.L)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (𝒜 : DefiniteAutomorphicForms E D C False ι wt R'), IwahoriPlaceProperties 𝒜 U₀ w ϖ u φ → D.Ok →
  ∀ (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ), Q.Ok l n D.F D.L D.T → ∀ x j, ∀ f ∈ ConstituentAtLevel₂ 𝒜 (KlQ 𝒜 Q (l ^ n)) x,
    iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j f ∈ 𝒜.A.V x
def UnipotenceAtEigenConstituents : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl D.L)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (𝒜 : DefiniteAutomorphicForms E D C False ι wt R'), IwahoriPlaceProperties 𝒜 U₀ w ϖ u φ → D.Ok → IwahoriSelfPatching.EichlerShimuraAllForms l m D.L ι →
  ∀ (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ), Q.Ok l n D.F D.L D.T → ∀ x, Irr (Gal D.L) (gen (𝒜.A.r x)) →
    ∀ f ∈ ConstituentAtLevel₂ 𝒜 (KlQ 𝒜 Q (l ^ n)) x, f ≠ 0 → ∀ lam : ℕ → Ql l,
    (∀ j ≤ m, lam j ≠ 0 ∧ iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j f = lam j • f) → ∀ P ∈ U₀, IwahoriSelfPatching.IsUnipotentOnInertia D.L P (gen (𝒜.A.r x))
def WEs : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl D.L)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (𝒜 : DefiniteAutomorphicForms E D C False ι wt R'), IwahoriPlaceProperties 𝒜 U₀ w ϖ u φ → D.Ok → IwahoriSelfPatching.EichlerShimuraAllForms l m D.L ι →
  ∀ (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ), Q.Ok l n D.F D.L D.T → ∀ x, Irr (Gal D.L) (gen (𝒜.A.r x)) →
    ∀ f ∈ ConstituentAtLevel₂ 𝒜 (KlQ 𝒜 Q (l ^ n)) x, f ≠ 0 → ∀ lam : ℕ → Ql l,
    (∀ j ≤ m, lam j ≠ 0 ∧ iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j f = lam j • f) → IwahoriSelfPatching.EichlerShimuraRelationAt (gen (𝒜.A.r x)) φ (IwahoriSelfPatching.aU w lam)
def IwahoriOperatorNilpotence : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl D.L)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (𝒜 : DefiniteAutomorphicForms E D C False ι wt R'), IwahoriPlaceProperties 𝒜 U₀ w ϖ u φ → D.Ok →
  ∃ e : ℕ, ∀ (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ), Q.Ok l n D.F D.L D.T → ∀ x, Irr (Gal D.L) (gen (𝒜.A.r x)) →
    ∀ T ∈ Algebra.adjoin (Ql l) (Set.range (iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)))),
    (∀ f ∈ ConstituentAtLevel₂ 𝒜 (KlQ 𝒜 Q (l ^ n)) x, ∀ lam : ℕ → Ql l,
      (∀ j ≤ m, iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j f = lam j • f) → T f = 0) →
    ∀ f ∈ ConstituentAtLevel₂ 𝒜 (KlQ 𝒜 Q (l ^ n)) x, (T ^ e) f = 0
def IwahoriOperatorsPreserveFormsAnyRing : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl D.L)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (𝒜 : DefiniteAutomorphicForms E D C False ι wt R'), IwahoriPlaceProperties 𝒜 U₀ w ϖ u φ → D.Ok →
  ∀ (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ), Q.Ok l n D.F D.L D.T → (∀ i, Dec (Q.P i) ≤ Gal D.L) →
    ∀ (A : Type) [CommRing A] (σ : OE E →+* A) (j : Fin (m + 1)),
    (∀ f ∈ FramedDeformation.LevelCoinductionStatements.FormsOfLevelOverRing 𝒜 Q σ,
      TameTaylorWilesSystems.hk (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) (gam 𝒜 w ϖ j) f ∈ FramedDeformation.LevelCoinductionStatements.FormsOfLevelOverRing 𝒜 Q σ ∧
      (∀ j' : Fin (m + 1), TameTaylorWilesSystems.hk (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) (gam 𝒜 w ϖ j)
        (TameTaylorWilesSystems.hk (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) (gam 𝒜 w ϖ j') f) =
        TameTaylorWilesSystems.hk (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) (gam 𝒜 w ϖ j')
        (TameTaylorWilesSystems.hk (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) (gam 𝒜 w ϖ j) f)) ∧
      ∀ i : PlacesAwayFromTaylorWiles D Q, TameTaylorWilesSystems.hk (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) (gam 𝒜 w ϖ j)
        (FramedDeformation.LevelHeckeStatements.hkI 𝒜 Q σ i f) = FramedDeformation.LevelHeckeStatements.hkI 𝒜 Q σ i
        (TameTaylorWilesSystems.hk (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) (gam 𝒜 w ϖ j) f)) ∧
    ∀ g : NormFunctor.GQ (taylorWilesPlace (D := D) Q) m, Commute (FramedDeformation.LevelTranslationCommutation.trF (ι := 𝒜.ι₀) (A := A) (FramedDeformation.LevelCoinductionStatements.prI 𝒜 Q g))
      (TameTaylorWilesSystems.hk (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) (gam 𝒜 w ϖ j))
def DoubleCosetsAdmissible : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl D.L)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (𝒜 : DefiniteAutomorphicForms E D C False ι wt R'), IwahoriPlaceProperties 𝒜 U₀ w ϖ u φ → D.Ok →
  (∀ j ≤ m, TameTaylorWilesSystems.Ok 𝒜.U 𝒜.U 𝒜.τ (gam 𝒜 w ϖ j)) ∧
  (∀ (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ), Q.Ok l n D.F D.L D.T → ∀ j ≤ m,
    TameTaylorWilesSystems.Ok (KlQ 𝒜 Q (l ^ n)) (KlQ 𝒜 Q (l ^ n)) 𝒜.τ (gam 𝒜 w ϖ j)) ∧
  ∀ (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ), Q.Ok l n D.F D.L D.T → ∀ j ≤ m,
    TameTaylorWilesSystems.Ok (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) 𝒜.τ (gam 𝒜 w ϖ j)
end T
end FramedDeformation.IwahoriPlaceData
end
end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

namespace FramedDeformation.IwahoriAutomorphicData
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.IwahoriPlaceData

theorem autExU_asm (hW : FramedDeformation.IwahoriPlaceData.T.AutExW) (hM : FramedDeformation.IwahoriPlaceData.T.IwahoriOperatorsPreserveForms) (hS : FramedDeformation.IwahoriPlaceData.T.IwahoriOperatorsPreserveConstituents)
    (hU : FramedDeformation.IwahoriPlaceData.T.UnipotenceAtEigenConstituents) (hE : FramedDeformation.IwahoriPlaceData.T.WEs) (hN : FramedDeformation.IwahoriPlaceData.T.IwahoriOperatorNilpotence) (hML : FramedDeformation.IwahoriPlaceData.T.IwahoriOperatorsPreserveFormsAnyRing)
    (hplaceDataValid : FramedDeformation.IwahoriPlaceData.T.DoubleCosetsAdmissible) :
    FramedDeformation.DefiniteIwahoriStatements.T.AutExU := by
  intro l _ m K _ ι wt π r B₀ U₀ w P₀ ϖ u φ C hES hR hP0 hOv hUn hIw hφ hrc hCA hCI
  obtain ⟨E₀, hE₀, hEx⟩ := hW l m K ι wt π r B₀ U₀ w P₀ ϖ u φ C hES hR hP0 hOv hUn hIw hφ hrc hCA hCI
  refine ⟨E₀, hE₀, fun E D hle hF hL hOk polarization_condition hRc hOut => ?_⟩
  have hU' := hEx E D hle hF hL hOk polarization_condition hRc hOut
  subst hL
  obtain ⟨hES', 𝒜, hWR⟩ := hU'
  obtain ⟨mem, comm, memB, commB⟩ := hM l E m D C ι wt r U₀ w ϖ u φ 𝒜 hWR hOk
  obtain ⟨e, hnil⟩ := hN l E m D C ι wt r U₀ w ϖ u φ 𝒜 hWR hOk
  exact ⟨e, 𝒜, ⟨mem, comm, memB, commB, hS l E m D C ι wt r U₀ w ϖ u φ 𝒜 hWR hOk,
    hU l E m D C ι wt r U₀ w ϖ u φ 𝒜 hWR hOk hES', hE l E m D C ι wt r U₀ w ϖ u φ 𝒜 hWR hOk hES', hnil,
    hWR.seed, hWR.intg, hWR.gal, hML l E m D C ι wt r U₀ w ϖ u φ 𝒜 hWR hOk,
    fun q Q n hQ i h => (hWR.po _ (FramedDeformation.LevelTranslationCommutation.goodPlace_wQ hOk hQ i)).1 h,
    (hplaceDataValid l E m D C ι wt r U₀ w ϖ u φ 𝒜 hWR hOk).1, (hplaceDataValid l E m D C ι wt r U₀ w ϖ u φ 𝒜 hWR hOk).2.1,
    (hplaceDataValid l E m D C ι wt r U₀ w ϖ u φ 𝒜 hWR hOk).2.2, hWR.conjInvariantOfMem⟩⟩

end FramedDeformation.IwahoriAutomorphicData
end
section

open scoped Matrix Classical NumberField TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.IwahoriPlaceInputs
namespace T
def LocalChoiceIwahoriPlace : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (T : Finset (Ideal Zb))
  (π : Cusp K (Fin a)) (w : TameTaylorWilesSystems.Pl K) (P₀ : Ideal Zb) (m₁ : TameTaylorWilesSystems.Pl K → ℕ), AutomorphyLifting.IsDefiniteUnitaryBaseField l a K → PolarisedDeformation.CM (PolarisedDeformation.kp K) K →
  PolarisedDeformation.GreenbergWilesCohomology.Reps (PolarisedDeformation.kp K) T →
  (∀ P ∈ T, AutomorphyLiftingStatement.loc (PolarisedDeformation.kp K) P ≤ Gal K) →
  (∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P → (l : Zb) ∉ P) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → FramedDeformation.Lvl False π P) →
  (∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P → PolarisedDeformation.Sph π P) →
  (∃ P : Ideal Zb, P.IsMaximal ∧ ¬ PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P ∧ (l : Zb) ∉ P ∧ ∀ g ∈ Gal (PolarisedDeformation.kp K), g • P₀ ≠ P) →
  TameTaylorWilesSystems.Ov w P₀ → P₀.IsMaximal → ¬ PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P₀ → (l : Zb) ∉ P₀ → TameTaylorWilesSystems.Iso (π.loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w a) 1 ≠ ⊥ →
  ∃ (Q : Finset (TameTaylorWilesSystems.Pl K)) (J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (TameTaylorWilesSystems.Gv w a)),
    (∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P → ∀ w ∈ Q, ¬ TameTaylorWilesSystems.Ov w P) ∧
    TameTaylorWilesSystems.IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun _ _ => (1 : Ql l)) ∧ (∀ w ∈ Q, IsOpen (J w : Set (TameTaylorWilesSystems.Gv w a))) ∧
    (∃ w₀ ∈ Q, (l : 𝓞 K) ∉ w₀.asIdeal ∧ ∃ m₀, 1 ≤ m₀ ∧ J w₀ ≤ SymplecticTransfer.PrincipalCongruenceSubgroupGL w₀ (Fin a) m₀ ∧
      J w₀ ≤ SymplecticTransfer.PrincipalCongruenceSubgroupGL w₀ (Fin a) (m₁ w₀)) ∧
    (∀ w ∈ Q, (l : 𝓞 K) ∈ w.asIdeal → J w = TameTaylorWilesSystems.Kx w a) ∧
    (∀ (ι : Ql l ≃+* ℂ), ∀ w ∈ Q, TameTaylorWilesSystems.Iso (π.loc w).π (J w) (fun _ => ι 1) ≠ ⊥) ∧
    (∀ w, TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w → (∀ w' ∈ Q, TameTaylorWilesSystems.Apart (PolarisedDeformation.kp K) w w') → (π.loc w).Sph) ∧
    w ∈ Q ∧ J w = TameTaylorWilesSystems.IwahoriSubgroup₃ w a
def IwahoriPlaceFactor₂ : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (𝒢 : TameTaylorWilesSystems.DefiniteUnitaryGroupDatum l a K ∅)
  (Q : Finset (TameTaylorWilesSystems.Pl K)) (J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (TameTaylorWilesSystems.Gv w a)) (w : TameTaylorWilesSystems.Pl K),
  TameTaylorWilesSystems.IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun _ _ => (1 : Ql l)) → w ∈ Q → J w = TameTaylorWilesSystems.IwahoriSubgroup₃ w a →
  (∀ h, 𝒢.D.p w (𝒢.D.i w h) = h) ∧ (∀ g h, 𝒢.D.p w g = 1 → Commute g (𝒢.D.i w h)) ∧
  (∀ g ∈ 𝒢.D.levelAtPlaces Q J, 𝒢.D.p w g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w a) ∧ (∀ h ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w a, 𝒢.D.i w h ∈ 𝒢.D.levelAtPlaces Q J) ∧
  ∀ w', TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w' → TameTaylorWilesSystems.Apart (PolarisedDeformation.kp K) w' w →
    (∀ h, 𝒢.D.p w' (𝒢.D.i w h) = 1) ∧ ∀ h, 𝒢.D.p w (𝒢.D.i w' h) = 1
def IwahoriJointEigenformExists : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (wt : (K →+* ℂ) → Fin a → ℤ) (𝒢 : TameTaylorWilesSystems.DefiniteUnitaryGroupDatum l a K ∅) (𝒟 : AutomorphyLifting.E.UD0 𝒢 ι wt) (x₀ : 𝒟.X)
  (Q : Finset (TameTaylorWilesSystems.Pl K)) (J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (TameTaylorWilesSystems.Gv w a)) (w : TameTaylorWilesSystems.Pl K) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l)
  (τ' : 𝒢.Γ → Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (Ql l)),
  (∀ g ∈ 𝒢.U, τ' g = 𝒢.τ 𝒟.ξ g) → 𝒟.gd x₀ → TameTaylorWilesSystems.IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun _ _ => (1 : Ql l)) → w ∈ Q →
  J w = TameTaylorWilesSystems.IwahoriSubgroup₃ w a → (l : 𝓞 K) ∉ w.asIdeal → TameTaylorWilesSystems.Unif ϖ →
  (∀ w' ∈ Q, TameTaylorWilesSystems.Iso ((𝒟.π x₀).loc w').π (J w') (fun _ => ι 1) ≠ ⊥) →
  (∀ w', TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w' → (∀ w'' ∈ Q, TameTaylorWilesSystems.Apart (PolarisedDeformation.kp K) w' w'') → ((𝒟.π x₀).loc w').Sph) →
  IwahoriSelfPatching.HasIwahoriEigenvector₂ ι (𝒟.π x₀) w ϖ u →
  ∃ f ∈ 𝒟.V x₀ ⊓ TameTaylorWilesSystems.AlgebraicForms₃ 𝒢.Δ (𝒢.D.levelAtPlaces Q J) τ', f ≠ 0 ∧ ∀ j ≤ a,
    TameTaylorWilesSystems.hk (𝒢.D.levelAtPlaces Q J) (𝒢.D.levelAtPlaces Q J) τ' (𝒢.D.i w (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS a j))) f = u j • f
def IwahoriEigenvaluesIntegral : Prop := ∀ (l m : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (wt : (K →+* ℂ) → Fin m → ℤ) (π : Cusp K (Fin m)) (r : Rep m (Ol l)) (B₀ : Finset ℕ) (U₀ : Set (Ideal Zb))
  (w : TameTaylorWilesSystems.Pl K) (P₀ : Ideal Zb) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l), IwahoriSelfPatching.Ready K ι wt π r B₀ U₀ → P₀ ∈ U₀ →
  TameTaylorWilesSystems.Ov w P₀ → TameTaylorWilesSystems.Unif ϖ → IwahoriSelfPatching.HasIwahoriEigenvector₂ ι π w ϖ u →
  ∃ E' : Cf l, FiniteDimensional ℚ_[l] E' ∧ ∀ j ≤ m, u j ∈ OE E'
end T
end FramedDeformation.IwahoriPlaceInputs
end
end
section

open scoped Matrix Classical NumberField TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.IwahoriOrbitPullback
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.IwahoriPlaceData

namespace T
def IwahoriOperatorGlobalEqLocal : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl D.L)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (𝒜 : DefiniteAutomorphicForms E D C False ι wt R'), IwahoriPlaceProperties 𝒜 U₀ w ϖ u φ → D.Ok →
  ∀ (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ), Q.Ok l n D.F D.L D.T → ∀ f ∈ FmQ 𝒜 (KlQ 𝒜 Q (l ^ n)),
    f ∈ TameTaylorWilesSystems.Iso (𝒜.Fc.tr w (Ql l) 𝒜.ι₀) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 ∧ ∀ j ≤ m, iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j f =
      TameTaylorWilesSystems.hkR (𝒜.Fc.tr w (Ql l) 𝒜.ι₀) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j)) f
def Pull : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (m : ℕ) (w : TameTaylorWilesSystems.Pl K) (ι : Ql l ≃+* ℂ)
  (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) w)) (M : Type) [AddCommGroup M] [Module (Ql l) M]
  (σ : Representation (Ql l) (TameTaylorWilesSystems.Gv w m) M) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (f : M) (lam : ℕ → Ql l), ρ.Good → TameTaylorWilesSystems.Unif ϖ →
  f ∈ Submodule.span (Ql l) {f | ∃ ψ : ρ.Y →ₛₗ[ι.symm.toRingHom] M, (∀ h y, ψ (ρ.π h y) = σ h (ψ y)) ∧
    ∃ y, f = ψ y} →
  f ∈ TameTaylorWilesSystems.Iso σ (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 → f ≠ 0 →
  (∀ j ≤ m, TameTaylorWilesSystems.hkR σ (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j)) f = lam j • f) →
  ∃ y ∈ TameTaylorWilesSystems.Iso ρ.π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1, y ≠ 0 ∧
    ∀ j ≤ m, TameTaylorWilesSystems.hkR ρ.π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j)) y = ι (lam j) • y
def LocGood : Prop := ∀ (K : Fld) [NumberField K] (m : ℕ) (π : Cusp K (Fin m)) (w : TameTaylorWilesSystems.Pl K), IsUnitaryConjSelfDual π →
  (π.loc w).Good
def Orbit : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (F L : Fld) (r : Rep m (Ol l)) (P₀ : Ideal Zb) (g : G),
  PolarisedDeformation.CM F L → IsRep (Gal L) r → PolarisedDeformation.Pol F L (eps l) (gen r) → P₀.IsMaximal → (l : Zb) ∉ P₀ → g ∈ Gal F →
  IwahoriSelfPatching.IsUnipotentOnInertia L P₀ (gen r) → IwahoriSelfPatching.IsUnipotentOnInertia L (g • P₀) (gen r)
end T
end FramedDeformation.IwahoriOrbitPullback
end
end
section

open scoped Matrix Classical NumberField TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.IwahoriLocalChoice

namespace T
def LocalChoiceIwahoriPlaces : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (T : Finset (Ideal Zb))
  (π : Cusp K (Fin a)) (w : TameTaylorWilesSystems.Pl K) (P₀ : Ideal Zb) (U₀ : Set (Ideal Zb)) (m₁ : TameTaylorWilesSystems.Pl K → ℕ), AutomorphyLifting.IsDefiniteUnitaryBaseField l a K →
  PolarisedDeformation.CM (PolarisedDeformation.kp K) K → PolarisedDeformation.GreenbergWilesCohomology.Reps (PolarisedDeformation.kp K) T →
  (∀ P ∈ T, AutomorphyLiftingStatement.loc (PolarisedDeformation.kp K) P ≤ Gal K) →
  (∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P → (l : Zb) ∉ P) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → FramedDeformation.Lvl False π P) →
  (∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P → PolarisedDeformation.Sph π P) →
  (∀ P ∈ U₀, P.IsMaximal ∧ ¬ PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P ∧ (l : Zb) ∉ P ∧ PolarisedDeformation.HasIwahoriFixedVector π P) →
  (∀ P ∈ U₀, ∀ g ∈ Gal (PolarisedDeformation.kp K), g • P ∈ U₀) →
  (∃ P : Ideal Zb, P.IsMaximal ∧ ¬ PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P ∧ (l : Zb) ∉ P ∧ P ∉ U₀) →
  TameTaylorWilesSystems.Ov w P₀ → P₀ ∈ U₀ →
  ∃ (Q : Finset (TameTaylorWilesSystems.Pl K)) (J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (TameTaylorWilesSystems.Gv w a)),
    (∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P → ∀ w ∈ Q, ¬ TameTaylorWilesSystems.Ov w P) ∧
    TameTaylorWilesSystems.IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun _ _ => (1 : Ql l)) ∧ (∀ w ∈ Q, IsOpen (J w : Set (TameTaylorWilesSystems.Gv w a))) ∧
    (∃ w₀ ∈ Q, (l : 𝓞 K) ∉ w₀.asIdeal ∧ ∃ m₀, 1 ≤ m₀ ∧ J w₀ ≤ SymplecticTransfer.PrincipalCongruenceSubgroupGL w₀ (Fin a) m₀ ∧
      J w₀ ≤ SymplecticTransfer.PrincipalCongruenceSubgroupGL w₀ (Fin a) (m₁ w₀)) ∧
    (∀ w ∈ Q, (l : 𝓞 K) ∈ w.asIdeal → J w = TameTaylorWilesSystems.Kx w a) ∧
    (∀ (ι : Ql l ≃+* ℂ), ∀ w ∈ Q, TameTaylorWilesSystems.Iso (π.loc w).π (J w) (fun _ => ι 1) ≠ ⊥) ∧
    (∀ w, TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w → (∀ w' ∈ Q, TameTaylorWilesSystems.Apart (PolarisedDeformation.kp K) w w') → (π.loc w).Sph) ∧
    w ∈ Q ∧ J w = TameTaylorWilesSystems.IwahoriSubgroup₃ w a ∧
    (∀ v ∈ Q, ∀ P ∈ U₀, TameTaylorWilesSystems.Ov v P → J v = TameTaylorWilesSystems.IwahoriSubgroup₃ v a) ∧
    ∀ P ∈ U₀, ∃ v ∈ Q, ∃ P' ∈ U₀, TameTaylorWilesSystems.Ov v P' ∧ ∃ g ∈ Gal (PolarisedDeformation.kp K), g • P' = P
end T
end FramedDeformation.IwahoriLocalChoice
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField MvPolynomial

noncomputable section
namespace FramedDeformation.IwahoriBaseLevel
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.BaseLevelHeckeProof FramedDeformation.DefiniteIwahoriStatements

variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}

omit [NumberField D.L] in
theorem good_of (hD : D.Ok) {v : TameTaylorWilesSystems.Pl D.L} (h : TameTaylorWilesSystems.Gd D.F D.T v) : Good D v :=
  ⟨h, fun P hP => hD.ell P hP.1 (h P hP).1⟩

variable {U₀ : Set (Ideal Zb)} {w : TameTaylorWilesSystems.Pl D.L} {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} {u : ℕ → Ql l} {φ : G} {e : ℕ}
  {𝒜 : DefiniteAutomorphicForms E D C False ι wt R'} {q : ℕ} {Q : TaylorWilesPrimes q} {n : ℕ}

def gU (hW : IwahoriOperatorData 𝒜 U₀ w ϖ u φ e) (j : Fin (m + 1)) : Module.End (OE E) (M0 𝒜) :=
  (opW 𝒜 w ϖ 𝒜.U j).restrict fun _ hf => hW.memB j _ hf

def gA (hW : IwahoriOperatorData 𝒜 U₀ w ϖ u φ e) (hD : D.Ok) (hQo : Q.Ok l n D.F D.L D.T) :
    (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) ⊕ (Fin q × Fin m) → Module.End (OE E) (M0 𝒜) :=
  Sum.elim (Sum.elim (fun i => gn FramedDeformation.GlobalHeckeEqLocal.baseLevel_hecke_statement_holds FramedDeformation.TaylorWilesDatumGood.qGood_holds hD 𝒜 hQo (Sum.inl i)) (gU hW))
    fun z => gn FramedDeformation.GlobalHeckeEqLocal.baseLevel_hecke_statement_holds FramedDeformation.TaylorWilesDatumGood.qGood_holds hD 𝒜 hQo (Sum.inr z)

theorem iwahoriGenerator_comm (hW : IwahoriOperatorData 𝒜 U₀ w ϖ u φ e) (j j' : Fin (m + 1)) : gU hW j * gU hW j' = gU hW j' * gU hW j :=
  LinearMap.ext fun v => Subtype.ext ((hW.commB j v.1 v.2).1 j')

theorem iwahoriGenerator_comm_heckeGenerator (hW : IwahoriOperatorData 𝒜 U₀ w ϖ u φ e) (hD : D.Ok) (hQo : Q.Ok l n D.F D.L D.T) (j : Fin (m + 1))
    (x : PlacesAwayFromTaylorWiles D Q ⊕ (Fin q × Fin m)) :
    gU hW j * gn FramedDeformation.GlobalHeckeEqLocal.baseLevel_hecke_statement_holds FramedDeformation.TaylorWilesDatumGood.qGood_holds hD 𝒜 hQo x =
      gn FramedDeformation.GlobalHeckeEqLocal.baseLevel_hecke_statement_holds FramedDeformation.TaylorWilesDatumGood.qGood_holds hD 𝒜 hQo x * gU hW j :=
  LinearMap.ext fun v => Subtype.ext ((hW.commB j v.1 v.2).2 _ _
    (good_of hD (gd_pk_fst FramedDeformation.TaylorWilesDatumGood.qGood_holds hD hQo x)))

theorem gA_mul_comm (hW : IwahoriOperatorData 𝒜 U₀ w ϖ u φ e) (hD : D.Ok) (hQo : Q.Ok l n D.F D.L D.T)
    (a b : (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) ⊕ (Fin q × Fin m)) :
    gA hW hD hQo a * gA hW hD hQo b = gA hW hD hQo b * gA hW hD hQo a := by
  have hT := fun x y => gn_mul_comm FramedDeformation.SphericalHeckeComm.sphComm_holds FramedDeformation.GlobalHeckeEqLocal.baseLevel_hecke_statement_holds FramedDeformation.EigenformHeckeComm.eigComm_holds
    FramedDeformation.TaylorWilesDatumGood.qGood_holds hD 𝒜 hQo x y
  have hUT := iwahoriGenerator_comm_heckeGenerator hW hD hQo
  have hUU := iwahoriGenerator_comm hW
  rcases a with (i | j) | z <;> rcases b with (i' | j') | z' <;>
    simp only [gA, Sum.elim_inl, Sum.elim_inr] <;>
    first | exact hT _ _ | exact hUT _ _ | exact (hUT _ _).symm | exact hUU _ _

abbrev cA (hW : IwahoriOperatorData 𝒜 U₀ w ϖ u φ e) (hD : D.Ok) (hQo : Q.Ok l n D.F D.L D.T) :
    CommRing (sA (OE E) (gA hW hD hQo)) :=
  sCR (OE E) (gA hW hD hQo) (gA_mul_comm hW hD hQo)

def eA (hW : IwahoriOperatorData 𝒜 U₀ w ϖ u φ e) (hD : D.Ok) (hQo : Q.Ok l n D.F D.L D.T) :
    NormFunctor.PPa E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) →+* sA (OE E) (gA hW hD hQo) :=
  @eval₂Hom _ _ _ _ (cA hW hD hQo).toCommSemiring
    ((algebraMap (OE E) (sA (OE E) (gA hW hD hQo))).comp MvPowerSeries.constantCoeff) (sG (OE E) (gA hW hD hQo))

theorem evalGenerators_X (hW : IwahoriOperatorData 𝒜 U₀ w ϖ u φ e) (hD : D.Ok) (hQo : Q.Ok l n D.F D.L D.T) (j) :
    eA hW hD hQo (X j) = sG (OE E) (gA hW hD hQo) j :=
  @eval₂Hom_X' _ _ _ _ (cA hW hD hQo).toCommSemiring _ _ j

theorem evalGenerators_C (hW : IwahoriOperatorData 𝒜 U₀ w ϖ u φ e) (hD : D.Ok) (hQo : Q.Ok l n D.F D.L D.T) (a) :
    eA hW hD hQo (MvPolynomial.C a) =
      algebraMap (OE E) (sA (OE E) (gA hW hD hQo)) (MvPowerSeries.constantCoeff a) :=
  @eval₂Hom_C _ _ _ _ (cA hW hD hQo).toCommSemiring _ _ a

def bA (hW : IwahoriOperatorData 𝒜 U₀ w ϖ u φ e) (hD : D.Ok) (hQo : Q.Ok l n D.F D.L D.T) :
    BaseActU 𝒜 w ϖ Q (PlacesAwayFromTaylorWiles D Q) Subtype.val :=
  let _ := cA hW hD hQo
  { 𝕋 := sA (OE E) (gA hW hD hQo)
    act := (sA (OE E) (gA hW hD hQo)).val
    e := eA hW hD hQo
    eC := evalGenerators_C hW hD hQo
    eX := fun i v => by rw [evalGenerators_X]; rfl
    eU := fun j v => by rw [evalGenerators_X]; rfl
    eE := fun z v => by rw [evalGenerators_X]; rfl }

theorem base : T.BaseExU := by
  intro l _ E m D _ C ι wt R' U₀ w ϖ u φ e 𝒜 q Q n hW hD hQo
  exact ⟨bA hW hD hQo⟩

end FramedDeformation.IwahoriBaseLevel
end
end
