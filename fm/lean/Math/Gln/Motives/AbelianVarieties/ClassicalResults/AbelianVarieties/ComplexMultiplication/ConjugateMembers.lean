import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.TorusTorsion
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Basic

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.ComplexMultiplication
open CategoryTheory AlgebraicGeometry MonObj Matrix Polynomial
open ShtukaTheory.Abelian (Same HomologyBasisIndex intMat)
open MainClauses.AbelianCuspForms (AbelianScheme)
open VersalFamily (AV Fibre Unif sp toAbelianScheme E)
open HConjTor

namespace HConjAux
variable {g : ℕ}

def ratPt {B : AV ℂ} (u : Unif B g) : Multiplicative (HomologyBasisIndex g → ℚ) →* B.Pt :=
  MonoidHom.mk' (fun a => u.e (.ofAdd (u.period fun i => a.toAdd i))) fun a b => by
    rw [← map_mul, ← ofAdd_add, ← map_add]
    exact congrArg (fun v => u.e (.ofAdd (u.period v))) (funext fun i => Rat.cast_add _ _)

theorem ratPt_eq_iff {B : AV ℂ} (u : Unif B g) (a b : HomologyBasisIndex g → ℚ) : ratPt u (.ofAdd a) = ratPt u (.ofAdd b) ↔ cls a = cls b :=
  (VersalFamily.VersalFamilyBasic.e_eq_iff u _ _).trans (cls_eq_iff_real a b).symm

theorem ratPt_onto {B : AV ℂ} (u : Unif B g) (y : B.Pt) (n : ℕ) (hn : 0 < n) (h : y ^ n = 1) : ∃ b, ratPt u (.ofAdd b) = y := by
  obtain ⟨w, rfl⟩ := u.surjective y
  obtain ⟨w, rfl⟩ := Multiplicative.ofAdd.surjective w
  obtain ⟨a, rfl⟩ := u.period.surjective w
  rw [← map_pow, ← ofAdd_nsmul, ← map_nsmul, u.ker] at h
  choose k hk using h
  refine ⟨fun i => k i / n, congrArg (fun v => u.e (.ofAdd (u.period v))) (funext fun i => ?_)⟩
  have h0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [toAdd_ofAdd]
  push_cast
  rw [← hk, Pi.smul_apply, nsmul_eq_mul, mul_div_cancel_left₀ _ h0]

theorem ratPt_mulVec {B : AV ℂ} (u : Unif B g) {c : Mx g ℤ} {L : E g → E g} {Φ : B.X ⟶ B.X} (h : ∀ a, L (u.period a) = u.period (intMat ℝ c *ᵥ a))
    (hΦ : ∀ w, u.e (.ofAdd (L w)) = u.e (.ofAdd w) ≫ Φ) (a : HomologyBasisIndex g → ℚ) : ratPt u (.ofAdd (intMat ℚ c *ᵥ a)) = ratPt u (.ofAdd a) ≫ Φ :=
  (congrArg (fun v => u.e (.ofAdd v)) ((congrArg u.period (cast_mulVec c a)).trans (h _).symm)).trans (hΦ _)

theorem exists_conj (hL : VersalFamily.LLinear) (hC : VersalFamily.ChowLatticeMapIsHomomorphism) (h₁ : LConjHom) (h₂ : LieAnalyticAlgebraicTangentSpace) {R : Type} [CommRing R] {𝒳 : AbelianScheme R} {φ : R →+* ℂ}
    (τ : ℂ →+* ℂ) (F : Fibre 𝒳 φ) (F' : Fibre 𝒳 (τ.comp φ)) (hg : SmoothOfRelativeDimension g F.B.X.hom)
    (hg' : SmoothOfRelativeDimension g F'.B.X.hom) (u : Unif F.B g) (u' : Unif F'.B g) : ∃ κ : Tor g ≃+ Tor g,
      (∀ a b, κ (cls a) = cls b → sp τ ≫ F.pt (ratPt u (.ofAdd a)) = F'.pt (ratPt u' (.ofAdd b))) ∧
      ∀ (c : Mx g ℤ) (L : E g →ₗ[ℂ] E g), (∀ a, L (u.period a) = u.period (intMat ℝ c *ᵥ a)) → ∃ (c' : Mx g ℤ) (L' : E g →ₗ[ℂ] E g),
        (∀ a, L' (u'.period a) = u'.period (intMat ℝ c' *ᵥ a)) ∧ (∀ t, κ (act c t) = act c' (κ t)) ∧ L'.charpoly = L.charpoly.map τ := by
  obtain ⟨m, 𝔇, 𝔇', hm, hpt, H⟩ := h₁ g R ℂ ℂ 𝒳 φ _ τ F F' rfl hg
  obtain ⟨κ, hκ⟩ := exists_equiv (ratPt u) (ratPt u') (ratPt_eq_iff u) (ratPt_eq_iff u') (ratPt_onto u') m hm
  refine ⟨κ, fun a b h => (hpt _).symm.trans (congrArg F'.pt ((hκ a b).1 h)), fun c L hc => ?_⟩
  obtain ⟨Φ, hΦ, eΦ⟩ := hC g g F.B F.B u u c (LinearMap.toContinuousLinearMap L) hg hg hc
  obtain ⟨Φ', D, hΦ', e, i, i'⟩ := H Φ hΦ
  obtain ⟨c', L', hc', eΦ'⟩ := hL g g F'.B F'.B u' u' Φ' hg' hg' hΦ'
  refine ⟨c', L'.toLinearMap, hc', fun t => ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := cls_surjective t
    obtain ⟨b, hb⟩ := cls_surjective (κ (cls a))
    rw [← hb, act_cls, act_cls, hκ, ratPt_mulVec u hc eΦ, ratPt_mulVec u' hc' eΦ', e, (hκ a b).1 hb.symm]
  · rw [← h₂ g _ u Φ L 𝔇 D hg hΦ eΦ i, ← h₂ g _ u' Φ' L'.toLinearMap 𝔇' _ hg' hΦ' eΦ' i', charpoly_map]

end HConjAux

theorem hConj (ℓ : ℕ) [Fact ℓ.Prime] (h₀ : VersalFamilyInputs ℓ) (h₁ : LConjHom) (h₂ : LieAnalyticAlgebraicTangentSpace) : ComplexMultiplicationConjugate ℓ := by
  obtain ⟨hco, hs, hon, -, -, -, -, hL, hC, -⟩ := h₀
  intro d W g z τ hz
  obtain ⟨φ, rfl⟩ : ∃ φ : (W.U g).R →+* ℂ, (W.U g).co φ = z := (((hon g d (W.U g)).2 ℂ).1 z).1 hz
  have hp : (W.family g).period ((W.U g).co φ) = ((W.D g).unif φ).period := (W.D g).period_spec φ
  have hp' : (W.family g).period (τ ∘ (W.U g).co φ) = ((W.D g).unif (τ.comp φ)).period := (W.D g).period_spec (τ.comp φ)
  obtain ⟨-, -, H⟩ := hs g (W.U g).N (W.U g).R (W.U g).𝒜
  obtain ⟨κ, hκ, hc⟩ := HConjAux.exists_conj hL hC h₁ h₂ τ ((W.D g).fc φ) ((W.D g).fc _) ((H ℂ φ).2 _).1 ((H ℂ _).2 _).1
    ((W.D g).unif φ) ((W.D g).unif _)
  refine ⟨κ, fun a b h => ?_, fun c L h => ?_⟩
  · change Same (τ ∘ (W.family g).theta _ ((W.family g).period ((W.U g).co φ) _)) ((W.family g).theta _ ((W.family g).period (τ ∘ (W.U g).co φ) _))
    rw [hp, hp']
    exact VersalFamily.VersalFamilyBasic.same_map hco _ τ ((W.D g).theta_spec φ _) ((W.D g).theta_spec (τ.comp φ) _) (hκ a b h)
  · rw [← hp, ← hp'] at hc
    exact hc c L h

end AbelianMotives.ClassicalResults₂.ComplexMultiplication
