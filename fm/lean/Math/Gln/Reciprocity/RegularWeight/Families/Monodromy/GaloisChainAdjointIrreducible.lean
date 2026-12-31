import Gln.Reciprocity.RegularWeight.Families.Monodromy.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.LocalGlobalCompatibility
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.ImageOfTwist
import Gln.Reciprocity.RegularWeight.NumberFields.CyclicTowers.PrimesOfGivenOrder
import Gln.Reciprocity.RegularWeight.Families.Monodromy.ContinuityModPrimePower
import Gln.Reciprocity.RegularWeight.Families.Monodromy.NormalCoresCongruences
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.GaloisTowerChain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DworkFamily DworkFamily.F DworkFamily.R DeRhamReciprocity DeRhamReciprocity.MonodromyResidualImage

def S0r : Prop := ∀ (n p : ℕ) [Fact p.Prime] (K X : Fld) (ιp : Ql p ≃+* ℂ)
  (J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j)
  (Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), IsDworkParameterAnyRank N n u → ¬ l ∣ N → Fam N n u l j (J l j))
  (φ₀ : Qb →+* ℂ), 3 ≤ n → Pty p n → Fd K → ContainsTwoPRootsOfUnity p K → FiniteDimensional ℚ X → GalOver ⊥ X → K ≤ X →
  ∃ B₀ : ℕ, ∀ (N u f B C : ℕ) (ch : MonodromyParameterChoice N n u p f B), B₀ ≤ B →
    ∃ (L : Fld) (_ : NumberField L) (l e : ℕ) (_ : Fact l.Prime) (ιl : Ql l ≃+* ℂ) (hl : ¬ l ∣ N) (c : Qb)
      (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (D₀ : Set (Ideal Zb)) (Y : Fld), (∃ K₁ : Fld, Chain K K₁ ∧ Fd K₁ ∧ FieldTower₃ K₁ L) ∧
      CurveStepData N n u p f l B (Fm p (jOf ιp φ₀) N u ch.par ch.pN) (Fm l (jOf ιl φ₀) N u ch.par hl) L c X Y ∧
      PrimeSwitchData N n u p l (jOf ιp φ₀) (jOf ιl φ₀) ιp ιl (Fm l (jOf ιl φ₀) N u ch.par hl) C L c ψp ψl D₀ e ∧
      cyc N ≤ Y ∧ LinearlyDisjointFromGalois K (L ⊔ cyc N) X ∧ ∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y →
        Big K' (red (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) N u ch.par hl).R c 0) fun g => (ψl g)⁻¹))

lemma step_gal {d : ℕ} {K K' : Fld} (s : Step d K K') : GalOver K K' := by
  obtain ⟨-, -, -, le, ⟨ξ, hom, ker, -⟩, -⟩ := s
  refine ⟨le, fun g hg h hh => ?_⟩
  have hK : h ∈ Gal K := Gal_anti le hh
  have gi : g⁻¹ ∈ Gal K := inv_mem hg
  have one : ξ 1 = 1 := by
    have e := hom 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at e
    exact mul_left_cancel (a := ξ 1) (by rw [mul_one]; exact e.symm)
  refine (ker _ (mul_mem (mul_mem hg hK) gi)).1 ?_
  rw [hom _ (mul_mem hg hK) _ gi, hom _ hg _ hK, (ker h hK).2 hh, mul_one, ← hom _ hg _ gi, mul_inv_cancel, one]

lemma chain_of_tower {K L : Fld} (h : FieldTower₃ K L) : Chain K L := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ s ih =>
    obtain ⟨d, s⟩ := s
    exact ih.tail (step_gal s)

theorem s0_of (h : S0r) : S0 := by
  intro n p _ K X ιp J Fm φ₀ n3 pt fK mK fX gX KX
  obtain ⟨B₀, hB⟩ := h n p K X ιp J Fm φ₀ n3 pt fK mK fX gX KX
  refine ⟨B₀, fun N u f B C ch hB0 => ?_⟩
  obtain ⟨L, nL, l, e, fl, ιl, hl, c, ψp, ψl, D₀, Y, ⟨K₁, a, -, t⟩, r⟩ := hB N u f B C ch hB0
  exact ⟨L, nL, l, e, fl, ιl, hl, c, ψp, ψl, D₀, Y, a.trans (chain_of_tower t), r⟩

end DeRhamReciprocity.MonodromyResidualImage.GaloisTowerChain
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.AdjointIrreducibleTower
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DworkFamily DworkFamily.F DworkFamily.R

def IrrAd : Prop := ∀ (p n : ℕ) [Fact p.Prime] (S : Subgroup G) (r : Rep n (Ql p)), 2 ≤ n → AdIrr S r → Irr S r
def AdTw : Prop := ∀ (p n : ℕ) [Fact p.Prime] (S : Subgroup G) (r : Rep n (Ol p)) (θ : G → (Ol p)ˣ),
  AdIrr S (gen r) → AdIrr S (gen (TensorProductLifting.tw r θ))
def ScalTw : Prop := ∀ (p n : ℕ) [Fact p.Prime] (S : Subgroup G) (r : Rep n (Ol p)) (θ : G → (Ol p)ˣ),
  Scal S r → Scal S (TensorProductLifting.tw r θ)
def AbsTw : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K M L : Fld) (ρ : Rep n (kl p)) (η : G → (kl p)ˣ) (R : Rep n (Ol p))
  (θ : G → (Ol p)ˣ), Gal L ≤ Gal K → TensorAbsorbsRepresentations K M ρ → Iso (Gal L) (TensorProductLifting.tw ρ η) (red R) → AbsorbsResidualReps K M L (TensorProductLifting.tw R θ)
def PolTw : Prop := ∀ (p n N : ℕ) [Fact p.Prime] (L L' : Fld) (R : Rep n (Ol p)) (ψ : G → (Ol p)ˣ),
  1 ≤ n → n < N → Fd L → L ≤ L' → HasSymmetricPairing L' (N - 2) R →
  (∀ s ∈ Gal (kp L), s ∉ Gal L → ∀ g ∈ Gal L,
    eps p g ^ (N - n - 1) * (((ψ g : Ol p) : Ql p) * ((ψ (s * g * s⁻¹) : Ol p) : Ql p)) = 1) →
  IsSymmetricallyPolarised L' (AutomorphyLifting.E.hf n) (TensorProductLifting.tw R fun g => (ψ g)⁻¹)

end DeRhamReciprocity.MonodromyResidualImage.AdjointIrreducibleTower
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.AdjointIrreducibleRestriction
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DworkFamily DworkFamily.F DworkFamily.R

def algClosureToComplex : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom

lemma plusSubfield_le₂ (L : Fld) : kp L ≤ L := inf_le_left

lemma gal_step {L Lp : Fld} (h : GalOver (kp L) Lp) : GalOver L (Lp ⊔ L) := by
  refine ⟨le_sup_right, fun g hg k hk => ?_⟩
  obtain ⟨k1, k2⟩ := mem_Gal_sup.1 hk
  refine mem_Gal_sup.2 ⟨h.2 g (Gal_anti (plusSubfield_le₂ L) hg) k k1, ?_⟩
  exact mul_mem (mul_mem hg k2) (inv_mem hg)

lemma chain_le {K L : Fld} (h : Chain K L) : K ≤ L := by
  induction h with
  | refl => exact le_rfl
  | tail _ h2 ih => exact ih.trans h2.1

lemma disj_tower {K L L' N X Y' Y : Fld} (h1 : LinearlyDisjointFromGalois K (L ⊔ N) X) (h2 : LinearlyDisjointFromGalois L L' Y') (hX : X ≤ Y') (hY : Y ≤ X) :
    LinearlyDisjointFromGalois K L' Y := by
  intro g hg
  obtain ⟨h, hh, e1⟩ := h1 g hg
  obtain ⟨k, hk, e2⟩ := h2 h (Gal_anti le_sup_left hh)
  refine ⟨k, hk, Gal_anti hY ?_⟩
  have := mul_mem (Gal_anti hX e2) e1
  simpa [mul_assoc] using this

lemma isHom_mono {M : Type} [Monoid M] {H H' : Subgroup G} {r : G → M} (h : IsHom H r) (le : H' ≤ H) : IsHom H' r :=
  fun a ha b hb => h a (le ha) b (le hb)

lemma isResidualTarget_mono {p n q : ℕ} [Fact p.Prime] {K M L X : Fld} {ρ : Rep n (kl p)} {c₀ : G} {J₀ : GL (Fin n) (kl p)}
    (h : IsResidualTarget K M q ρ c₀ J₀) (hKL : K ≤ L) (hMX : M ≤ X) : IsResidualTarget L X q ρ c₀ J₀ where
  hom := isHom_mono h.hom (Gal_anti hKL)
  ker g hg hx := h.ker g (Gal_anti hKL hg) (Gal_anti hMX hx)
  fix g hg := h.fix g (Gal_anti hKL hg)
  form_fixed₂ := h.form_fixed₂
  sym := h.sym
  pol g hg := h.pol g (Gal_anti hKL hg)

lemma residualTargets_mono {p n q : ℕ} [Fact p.Prime] {K M L X : Fld} {Z : Rep n (kl p) → Prop} (h : Tgs K M q Z)
    (hKL : K ≤ L) (hMX : M ≤ X) : Tgs L X q Z := by
  intro c₀ hc x hx hq
  obtain ⟨ρ, J₀, t, d, z⟩ := h c₀ hc x hx hq
  exact ⟨ρ, J₀, isResidualTarget_mono t hKL hMX, d, z⟩

lemma adIrr_mono {p n : ℕ} [Fact p.Prime] {S S' : Subgroup G} {r : Rep n (Ql p)} (h : AdIrr S r) (le : S ≤ S') :
    AdIrr S' r := fun W tr inv => h W tr fun g hg => inv g (le hg)

end DeRhamReciprocity.MonodromyResidualImage.AdjointIrreducibleRestriction
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.BaseCaseAssembly
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DworkFamily DworkFamily.F DworkFamily.R DeRhamReciprocity.MonodromyResidualImage.AdjointIrreducibleRestriction

theorem seed_core (hIA : AdjointIrreducibleTower.IrrAd) (hAT : AdjointIrreducibleTower.AdTw) (hST : AdjointIrreducibleTower.ScalTw) (hAb : AdjointIrreducibleTower.AbsTw) (hPT : AdjointIrreducibleTower.PolTw)
    (hFA : IntegralFamilyExists) (hCHE : MonodromyParameterChoiceExists) (hPM : SylowPermutationTargets) (hTo : MonodromyNontrivialOdd) (hGRP : BigMonodromy) (hSQ : PrimeSwitchJacobiStatement) (hCU : CurveStepStatement) (hS0 : S0) (hAU : FibreAutomorphic)
    (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K M Y : Fld) (m₀ : ℕ) (hT2 : p = 2 → MonodromyNontrivialSquarefree) (fK : Fd K) (muK : ContainsTwoPRootsOfUnity p K)
    (avM : IsAvoidField K M) (avY : IsAvoidField K Y) :
    ∃ (m : ℕ) (L : Fld) (_ : NumberField L) (π : Cusp L (Fin m)) (V : Rep m (Ol p)) (μ : HodgeTateWeightFamily p), m₀ < m ∧
      Ext K L Y ∧ Aut L ι (AutomorphyLifting.E.hf m) μ V π ∧ IsSymmetricallyPolarised L (AutomorphyLifting.E.hf m) V ∧ HasBigAdjointImage L V ∧ AbsorbsResidualReps K M L V := by
  have pp : p.Prime := Fact.out
  have fMY : FiniteDimensional ℚ (M ⊔ Y : Fld) := AutomorphyLiftingStatement.fd_sup avM.fin avY.fin
  obtain ⟨X, fX, leX, nX⟩ := exists_normal (M ⊔ Y : Fld)
  have gX : GalOver ⊥ X := ⟨bot_le, fun g _ h hh => nX g h hh⟩
  have MX : M ≤ X := le_sup_left.trans leX
  have YX : Y ≤ X := le_sup_right.trans leX
  have KX : K ≤ X := avM.le.trans MX
  obtain ⟨n, hn, pointProperty, tgs⟩ := hPM p K M (m₀ + 2) fK avM
  have n3 : 3 ≤ n := by omega
  let J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j := fun l _ j => Classical.choose (hFA l j)
  have hJ : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), IsDworkParameterAnyRank N n u → ¬ l ∣ N →
      ∃ F : Fam N n u l j (J l j), Nonempty (IntegralFamilyMonodromy F) ∧ DworkPicardLefschetz.PicardLefschetzUnipotent₂ N n l F.rhob :=
    fun l _ j N u h1 h2 => Classical.choose_spec (hFA l j) N n u h1 h2
  let Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), IsDworkParameterAnyRank N n u → ¬ l ∣ N → Fam N n u l j (J l j) :=
    fun l _ j N u h1 h2 => Classical.choose (hJ l j N u h1 h2)
  have hFm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ) (h1 : IsDworkParameterAnyRank N n u) (h2 : ¬ l ∣ N),
      Nonempty (IntegralFamilyMonodromy (Fm l j N u h1 h2)) ∧ DworkPicardLefschetz.PicardLefschetzUnipotent₂ N n l (Fm l j N u h1 h2).rhob :=
    fun l _ j N u h1 h2 => Classical.choose_spec (hJ l j N u h1 h2)
  obtain ⟨C₁, hC₁⟩ := hGRP n n3
  obtain ⟨B₀, hB₀⟩ := hS0 n p K X ι J Fm algClosureToComplex n3 pointProperty fK muK fX gX KX
  obtain ⟨N, u, f, ch⟩ := hCHE n p (B₀ + C₁ + n + 2) n3 pp pointProperty
  obtain ⟨C₂, hC₂⟩ := hAU n N n3
  obtain ⟨L, nL, l, e, fl, ιl, hl, c, ψp, ψl, D₀, Y', chn, cu, sw, cY, dj, big⟩ :=
    hB₀ N u f (B₀ + C₁ + n + 2) (C₂ + C₁ + p ^ (f * n ^ 2)) ch (by omega)
  have lC := sw.lC
  have ntr : GeometricMonodromyNontrivial (Fm p (jOf ι algClosureToComplex) N u ch.par ch.pN) := by
    by_cases p2 : p = 2
    · exact hT2 p2 N n u p _ _ _ ch.par ch.pN ch.sqf ch.np (fun e ep ed => by have := ch.lg e ep ed; omega) p2
    · exact hTo N n u p _ _ _ ch.par ch.pN p2
  have ch1 : MonodromyParameterChoice N n u p f C₁ := { ch with lg := fun e ep ed => by have := ch.lg e ep ed; omega }
  have auxiliary_condition := hC₁ N u p f l (jOf ι algClosureToComplex) (jOf ιl algClosureToComplex) (J p _) (J l _) (Fm p (jOf ι algClosureToComplex) N u ch.par ch.pN)
    (Fm l (jOf ιl algClosureToComplex) N u ch.par hl) ch1 pointProperty.1 hl cu.l1 (by omega) (by omega)
    (hFm p _ N u ch.par ch.pN).2 (hFm l _ N u ch.par hl).2 ntr
  have asq := hSQ N n u p f l _ (jOf ι algClosureToComplex) (jOf ιl algClosureToComplex) (J p _) (J l _) (Fm p (jOf ι algClosureToComplex) N u ch.par ch.pN)
    (Fm l (jOf ιl algClosureToComplex) N u ch.par hl) L ch pointProperty (hFm p _ N u ch.par ch.pN).2 auxiliary_condition cu.fd cu.k0
  obtain ⟨ρ, Lp, τ, η, η', zρ, ro, djc, adi, sca, sym⟩ := hCU N n u p f l _ (jOf ι algClosureToComplex) (jOf ιl algClosureToComplex) (J p _)
    (J l _) (Fm p (jOf ι algClosureToComplex) N u ch.par ch.pN) (Fm l (jOf ιl algClosureToComplex) N u ch.par hl) L c X Y' (TensorAbsorbsRepresentations K M) cu
    (hFm p _ N u ch.par ch.pN).1 ntr auxiliary_condition asq (residualTargets_mono (tgs f ch.f0) (chain_le chn) MX)
  have sw2 : PrimeSwitchData N n u p l (jOf ι algClosureToComplex) (jOf ιl algClosureToComplex) ι ιl (Fm l (jOf ιl algClosureToComplex) N u ch.par hl) C₂ L c ψp ψl D₀ e :=
    { sw with lC := by omega }
  have leG : Gal (Lp ⊔ Y') ≤ Gal ((Lp ⊔ L : Fld) ⊔ cyc N) :=
    Gal_anti (sup_le (sup_le le_sup_left (cu.lY.trans le_sup_right)) (cY.trans le_sup_right))
  have adV := hAT p n _ _ (fun g => (ψp g)⁻¹) adi
  obtain ⟨nL', π, fdL', -, aut⟩ := hC₂ u p l (jOf ι algClosureToComplex) (jOf ιl algClosureToComplex) ι ιl (J p _) (J l _)
    (Fm p (jOf ι algClosureToComplex) N u ch.par ch.pN) (Fm l (jOf ιl algClosureToComplex) N u ch.par hl) L c ρ ψp ψl Lp τ η η' D₀ e sw2 ro
    (big (Lp ⊔ L) le_sup_right djc) (hIA p n _ _ (by omega) (adIrr_mono adV leG))
  have nN : n < N := by
    obtain ⟨e', ep', ed', -⟩ := ch.ed n dvd_rfl (by omega)
    have h1 := ch.lg e' ep' ed'
    have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero ch.sqf.ne_zero) ed'
    omega
  refine ⟨n, Lp ⊔ L, nL', π, _, eta p n, by omega,
    ⟨fdL', Relation.ReflTransGen.tail chn (gal_step ro.gal), disj_tower dj djc cu.mY YX⟩, aut, ?_, ?_, ?_⟩
  · exact hPT p n N L (Lp ⊔ L) _ ψp (by omega) nN cu.fd le_sup_right sym sw.psiConjugateDual
  · exact ⟨by omega, Lp ⊔ Y', sup_le_sup_left cu.lY _, AutomorphyLiftingStatement.fd_sup ro.tr.1 cu.fY, adV, hST p n _ _ _ sca⟩
  · exact hAb p n K M (Lp ⊔ L) ρ η _ _ (Gal_anti ((chain_le chn).trans le_sup_right)) zρ ro.isoP

theorem baseCaseAssembly_of_twist_properties (hIA : AdjointIrreducibleTower.IrrAd) (hAT : AdjointIrreducibleTower.AdTw) (hST : AdjointIrreducibleTower.ScalTw) (hAb : AdjointIrreducibleTower.AbsTw) (hPT : AdjointIrreducibleTower.PolTw) :
    BaseCaseAssemblyAllPrimes := fun hFA hCHE hPM hTo hT2 hGRP hSQ hCU hS0 hAU p _ ι K M Y m₀ =>
  seed_core hIA hAT hST hAb hPT hFA hCHE hPM hTo hGRP hSQ hCU hS0 hAU p ι K M Y m₀ fun _ => hT2

theorem baseCaseAssemblyOdd_of_twist_properties (hIA : AdjointIrreducibleTower.IrrAd) (hAT : AdjointIrreducibleTower.AdTw) (hST : AdjointIrreducibleTower.ScalTw) (hAb : AdjointIrreducibleTower.AbsTw) (hPT : AdjointIrreducibleTower.PolTw) :
    BaseCaseAssemblyOdd := fun hFA hCHE hPM hTo hGRP hSQ hCU hS0 hAU p _ ι K M Y m₀ hp =>
  seed_core hIA hAT hST hAb hPT hFA hCHE hPM hTo hGRP hSQ hCU hS0 hAU p ι K M Y m₀ fun h => absurd h hp

end DeRhamReciprocity.MonodromyResidualImage.BaseCaseAssembly
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.InverseCast
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DworkFamily DworkFamily.F DworkFamily.R

lemma inv_cast {p : ℕ} [Fact p.Prime] (u : (Ol p)ˣ) :
    ((u : Ol p) : Ql p) * (((u⁻¹ : (Ol p)ˣ) : Ol p) : Ql p) = 1 := by
  exact congrArg (fun x : Ol p => (x : Ql p)) u.mul_inv

end DeRhamReciprocity.MonodromyResidualImage.InverseCast

namespace DeRhamReciprocity.MonodromyResidualImage.AdjointIrreducibleTower
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DworkFamily DworkFamily.F DworkFamily.R DeRhamReciprocity.MonodromyResidualImage.InverseCast

theorem polTw_holds : PolTw := by
  intro p n N _ L L' R ψ n1 nN fL LL' sym rel
  unfold IsSymmetricallyPolarised AutomorphicRepresentationsGL.PolOddE
  intro c hc
  obtain ⟨Xm, hs, hd, hX⟩ := sym c hc
  refine ⟨Xm, hs, hd, fun g hg => ?_⟩
  have hcm : c ∈ Gal (kp L) := PolarisedDeformation.kb.conj_mem hc
  have hcn : c ∉ Gal L := fL.1.cx c hc
  have ci : c⁻¹ = c := PolarisedDeformation.hf.conj_inv hc
  have r1 := rel c hcm hcn g (Gal_anti LL' hg)
  rw [ci] at r1
  have ee : (n : ℤ) - 1 - ((n : ℤ) - 1 - AutomorphyLifting.E.hf n) = ((n - 1 : ℕ) : ℤ) := by unfold AutomorphyLifting.E.hf; ring
  rw [ee, zpow_natCast, AutomorphicRepresentationsGL.gen_tw, AutomorphicRepresentationsGL.gen_tw]
  have ha := inv_cast (ψ g)
  have hb := inv_cast (ψ (c * g * c))
  have key : eps p g ^ (n - 1) * ((((ψ g)⁻¹ : (Ol p)ˣ) : Ol p) * ((((ψ (c * g * c))⁻¹ : (Ol p)ˣ) : Ol p) : Ql p)) =
      eps p g ^ (N - 2) := by
    have e3 : N - 2 = (n - 1) + (N - n - 1) := by omega
    rw [e3, pow_add]
    calc _ = eps p g ^ (n - 1) * ((((ψ g)⁻¹ : (Ol p)ˣ) : Ol p) * ((((ψ (c * g * c))⁻¹ : (Ol p)ˣ) : Ol p) : Ql p)) *
          (eps p g ^ (N - n - 1) * (((ψ g : Ol p) : Ql p) * ((ψ (c * g * c) : Ol p) : Ql p))) := by
            rw [r1, mul_one]
      _ = eps p g ^ (n - 1) * eps p g ^ (N - n - 1) * ((((ψ g : Ol p) : Ql p) * (((ψ g)⁻¹ : (Ol p)ˣ) : Ol p)) *
          (((ψ (c * g * c) : Ol p) : Ql p) * (((ψ (c * g * c))⁻¹ : (Ol p)ˣ) : Ol p))) := by ring
      _ = _ := by rw [ha, hb, mul_one, mul_one]
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
  rw [← mul_assoc] at key
  rw [key]
  exact hX g hg

end DeRhamReciprocity.MonodromyResidualImage.AdjointIrreducibleTower
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.ScalarTwist
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DworkFamily DworkFamily.F DworkFamily.R

theorem charpoly_smul_eq_comp {F : Type} [Field F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F) {t : F} (ht : t ≠ 0) :
    (t • M).charpoly = C (t ^ n) * M.charpoly.comp (C t⁻¹ * X) := by
  have e : M.charpoly.comp (C t⁻¹ * X) = ((Matrix.charmatrix M).map (compRingHom (C t⁻¹ * X))).det := by
    show (compRingHom (C t⁻¹ * X)) (M.charmatrix.det) = _
    rw [RingHom.map_det]; rfl
  have hd := Matrix.det_smul ((Matrix.charmatrix M).map (compRingHom (C t⁻¹ * X))) (C t)
  rw [Fintype.card_fin] at hd
  have key : (t • M).charmatrix = C t • (Matrix.charmatrix M).map (compRingHom (C t⁻¹ * X)) := by
    refine Matrix.ext fun i j => ?_
    by_cases h : i = j
    · subst h
      rw [Matrix.charmatrix_apply_eq]
      simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.charmatrix_apply_eq, smul_eq_mul, coe_compRingHom,
        Polynomial.sub_comp, X_comp, C_comp]
      rw [mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ht, C_1, one_mul, ← C_mul]
    · rw [Matrix.charmatrix_apply_ne _ _ _ h]
      simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.charmatrix_apply_ne _ _ _ h, smul_eq_mul, coe_compRingHom,
        Polynomial.neg_comp, C_comp, C_mul]
      ring
  rw [C_pow, e, ← hd, ← key]; rfl

lemma tw_val {m : ℕ} {A : Type} [CommRing A] (r : Rep m A) (θ : G → Aˣ) (g : G) :
    (TensorProductLifting.tw r θ g).val = ((θ g : Aˣ) : A) • (r g).val := by
  show Matrix.diagonal (fun _ => ((θ g : Aˣ) : A)) * (r g).val = _
  rw [Matrix.smul_eq_diagonal_mul]

lemma conj_scal {n : ℕ} {F : Type} [Field F] {A B : GL (Fin n) F} (a : F) (h : B.val = a • A.val)
    (Z : Matrix (Fin n) (Fin n) F) : B.val * Z * B⁻¹.val = A.val * Z * A⁻¹.val := by
  have e1 : A.val * (a • B⁻¹.val) = 1 := by
    rw [Matrix.mul_smul, ← Matrix.smul_mul, ← h]; exact B.mul_inv
  have e2 : A⁻¹.val = a • B⁻¹.val := by
    calc A⁻¹.val = A⁻¹.val * (A.val * (a • B⁻¹.val)) := by rw [e1, Matrix.mul_one]
      _ = a • B⁻¹.val := by rw [← Matrix.mul_assoc, A.inv_mul, Matrix.one_mul]
  rw [e2, h, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]

lemma scal_smul {F : Type} [Field F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F) {a c : F} (ha : a ≠ 0)
    (hc : M.charpoly = (X - C c) ^ n) : (a • M).charpoly = (X - C (a * c)) ^ n := by
  rw [charpoly_smul_eq_comp _ ha, hc, pow_comp, Polynomial.sub_comp, X_comp, C_comp, C_pow, ← mul_pow]
  congr 1
  rw [mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul, C_mul]

end DeRhamReciprocity.MonodromyResidualImage.ScalarTwist

namespace DeRhamReciprocity.MonodromyResidualImage.AdjointIrreducibleTower
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DworkFamily DworkFamily.F DworkFamily.R DeRhamReciprocity.MonodromyResidualImage.ScalarTwist

theorem adTw_holds : AdTw := by
  intro p n _ S r θ h W tr inv
  refine h W tr fun g hg Z hZ => ?_
  have := inv g hg Z hZ
  rwa [conj_scal _ (AutomorphicRepresentationsGL.gen_tw r θ g)] at this

theorem scalTw_holds : ScalTw := by
  intro p n _ S r θ h g hg
  obtain ⟨c, hc⟩ := h g hg
  rw [CharacterTwistImage.red_tw, tw_val]
  exact ⟨_, scal_smul _ (Units.ne_zero _) hc⟩

end DeRhamReciprocity.MonodromyResidualImage.AdjointIrreducibleTower
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.AdjointIrreducibleTower
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DworkFamily DworkFamily.F DworkFamily.R DeRhamReciprocity.MonodromyResidualImage.ScalarTwist

lemma charpoly_conj_of_mul_eq_one {k : ℕ} {F : Type} [Field F] (A B Z : Matrix (Fin k) (Fin k) F) (h : B * A = 1) :
    (A * Z * B).charpoly = Z.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]

theorem absTw_holds : AbsTw := by
  intro p n _ K M L ρ η R θ le hA iso m σ hσ hM g hg
  obtain ⟨Xg, hX⟩ := iso
  have e := congrArg Units.val (hX g hg)
  set t : kl p := ((CharacterTwistImage.residueUnit₃ p (θ g) : (kl p)ˣ) : kl p) * ((η g : (kl p)ˣ) : kl p) with ht
  have t0 : t ≠ 0 := mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  have hW : (red (TensorProductLifting.tw R θ) g).val = t • (Xg.val * (ρ g).val * Xg⁻¹.val) := by
    rw [CharacterTwistImage.red_tw, tw_val, e, Units.val_mul, Units.val_mul, tw_val, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  set Kr := Matrix.reindexAlgEquiv (kl p) (kl p) (finProdFinEquiv (m := m) (n := n))
  have hT : ∀ w : Rep n (kl p), (tn σ w g).val = Kr ((σ g).val ⊗ₖ (w g).val) := fun w => rfl
  set P := Kr ((1 : Matrix (Fin m) (Fin m) (kl p)) ⊗ₖ Xg.val)
  set Q := Kr ((1 : Matrix (Fin m) (Fin m) (kl p)) ⊗ₖ Xg⁻¹.val)
  have PQ : P * Q = 1 := by
    rw [← map_mul, ← Matrix.mul_kronecker_mul, mul_one, Xg.mul_inv, Matrix.one_kronecker_one, map_one]
  have QP : Q * P = 1 := by
    rw [← map_mul, ← Matrix.mul_kronecker_mul, mul_one, Xg.inv_mul, Matrix.one_kronecker_one, map_one]
  let U : (Matrix (Fin (m * n)) (Fin (m * n)) (kl p))ˣ := ⟨P, Q, PQ, QP⟩
  have hL : (tn σ (red (TensorProductLifting.tw R θ)) g).val = t • (U.val * (tn σ ρ g).val * U⁻¹.val) := by
    rw [hT, hT, hW, Matrix.kronecker_smul, map_smul]
    congr 1
    show _ = P * _ * Q
    rw [← map_mul, ← map_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one]
  rw [hL, hW, charpoly_smul_eq_comp _ t0, charpoly_smul_eq_comp _ t0, charpoly_conj_of_mul_eq_one U.val U⁻¹.val _ U.inv_mul, hA m σ hσ hM g (le hg),
    charpoly_conj_of_mul_eq_one Xg.val Xg⁻¹.val _ Xg.inv_mul]
  rw [mul_pow (C (t ^ n)), pow_comp, ← C_pow, ← pow_mul, mul_comm n m]

end DeRhamReciprocity.MonodromyResidualImage.AdjointIrreducibleTower
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.AdjointIrreducibleTower
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DworkFamily DworkFamily.F DworkFamily.R

theorem irrAd_holds : IrrAd := by
  intro p n _ S r n2 h V hV
  by_contra hc
  push Not at hc
  let W : Submodule (Ql p) (Matrix (Fin n) (Fin n) (Ql p)) :=
    { carrier := {Z | (∀ v, Z *ᵥ v ∈ V) ∧ ∀ v ∈ V, Z *ᵥ v = 0}
      add_mem' := fun {a b} ha hb => ⟨fun v => by rw [Matrix.add_mulVec]; exact V.add_mem (ha.1 v) (hb.1 v),
        fun v hv => by rw [Matrix.add_mulVec, ha.2 v hv, hb.2 v hv, add_zero]⟩
      zero_mem' := ⟨fun v => by rw [Matrix.zero_mulVec]; exact V.zero_mem, fun v _ => Matrix.zero_mulVec v⟩
      smul_mem' := fun c a ha => ⟨fun v => by rw [Matrix.smul_mulVec]; exact V.smul_mem c (ha.1 v),
        fun v hv => by rw [Matrix.smul_mulVec, ha.2 v hv, smul_zero]⟩ }
  have sq : ∀ Z ∈ W, Z * Z = 0 := fun Z hZ => by
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    rw [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hZ.2 _ (hZ.1 v), map_zero, LinearMap.zero_apply]
  have tr : ∀ Z ∈ W, Z.trace = 0 := fun Z hZ =>
    (Matrix.isNilpotent_trace_of_isNilpotent ⟨2, by rw [pow_two, sq Z hZ]⟩).eq_zero
  have back : ∀ g (w : Fin n → Ql p), (r g)⁻¹.val *ᵥ ((r g).val *ᵥ w) = w := fun g w => by
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  have inv : ∀ g ∈ S, ∀ Z ∈ W, (r g).val * Z * (r g)⁻¹.val ∈ W := by
    intro g hg Z hZ
    refine ⟨fun v => ?_, fun v hv => ?_⟩
    · simp only [← Matrix.mulVec_mulVec]
      exact hV g hg _ (hZ.1 _)
    · let f : V →ₗ[Ql p] V := (Matrix.toLin' (r g).val).restrict fun x hx => hV g hg x hx
      have fi : Function.Injective f := fun a b e => by
        have e' : (r g).val *ᵥ (a : Fin n → Ql p) = (r g).val *ᵥ (b : Fin n → Ql p) := congrArg Subtype.val e
        have := congrArg ((r g)⁻¹.val *ᵥ ·) e'
        simp only [back] at this
        exact Subtype.ext this
      obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.1 fi) ⟨v, hv⟩
      have hw' : (r g).val *ᵥ (w : Fin n → Ql p) = v := congrArg Subtype.val hw
      rw [← hw']
      simp only [← Matrix.mulVec_mulVec]
      rw [back, hZ.2 _ w.2, Matrix.mulVec_zero]
  rcases h W tr inv with h0 | h1
  · obtain ⟨w0, hw0, obj602⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc.1
    obtain ⟨f, fne, hf⟩ := Submodule.exists_le_ker_of_lt_top V (lt_top_iff_ne_top.2 hc.2)
    let T : (Fin n → Ql p) →ₗ[Ql p] (Fin n → Ql p) := f.smulRight w0
    have hT : ∀ v, LinearMap.toMatrix' T *ᵥ v = f v • w0 := fun v => by
      rw [LinearMap.toMatrix'_mulVec]; rfl
    have mem : LinearMap.toMatrix' T ∈ W := ⟨fun v => by rw [hT]; exact V.smul_mem _ hw0,
      fun v hv => by rw [hT, LinearMap.mem_ker.1 (hf hv), zero_smul]⟩
    rw [h0, Submodule.mem_bot] at mem
    obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
      by_contra hh
      push Not at hh
      exact fne (LinearMap.ext hh)
    have := hT v
    rw [mem, Matrix.zero_mulVec] at this
    exact smul_ne_zero hv obj602 this.symm
  · let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    have ab : a ≠ b := by simp [a, b, Fin.ext_iff]
    let Y : Matrix (Fin n) (Fin n) (Ql p) := Matrix.diagonal (Pi.single a 1 - Pi.single b 1)
    have tY : Y.trace = 0 := by
      simp [Y, Matrix.trace_diagonal, Finset.sum_sub_distrib]
    have := congrFun (congrFun (sq Y (h1 Y tY)) a) a
    simp [Y, ab] at this

end DeRhamReciprocity.MonodromyResidualImage.AdjointIrreducibleTower
end
end
section

namespace DeRhamReciprocity.MonodromyResidualImage

theorem baseCaseAssembly_holds : BaseCaseAssemblyAllPrimes :=
  BaseCaseAssembly.baseCaseAssembly_of_twist_properties AdjointIrreducibleTower.irrAd_holds AdjointIrreducibleTower.adTw_holds AdjointIrreducibleTower.scalTw_holds AdjointIrreducibleTower.absTw_holds AdjointIrreducibleTower.polTw_holds

theorem baseCaseAssemblyOdd_holds : BaseCaseAssemblyOdd :=
  BaseCaseAssembly.baseCaseAssemblyOdd_of_twist_properties AdjointIrreducibleTower.irrAd_holds AdjointIrreducibleTower.adTw_holds AdjointIrreducibleTower.scalTw_holds AdjointIrreducibleTower.absTw_holds AdjointIrreducibleTower.polTw_holds

end DeRhamReciprocity.MonodromyResidualImage

end
section

open scoped Matrix
open AutomorphyLiftingStatement
noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage
open DworkFamily AdjointIrreducibility

namespace TraceConjugation

theorem trace_conj {K : Type} [Field K] {n : ℕ} (Y : GL (Fin n) K) (X : Matrix (Fin n) (Fin n) K) :
    (Y.val * X * Y⁻¹.val).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

theorem conj_inv {K : Type} [Field K] {n : ℕ} (Y : GL (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (hA : A * A⁻¹ = 1) : (Y.val * A * Y⁻¹.val)⁻¹ = Y.val * A⁻¹ * Y⁻¹.val := by
  have hc : ∀ Z : Matrix (Fin n) (Fin n) K, Y⁻¹.val * (Y.val * Z) = Z := by
    intro Z; rw [← mul_assoc, Units.inv_mul, one_mul]
  apply Matrix.inv_eq_right_inv
  simp only [mul_assoc, hc]
  rw [← mul_assoc A, hA, one_mul, Units.mul_inv]

end TraceConjugation

open TraceConjugation in
theorem adjointSLAbsolutelyIrreducible_holds : AdjointSLAbsolutelyIrreducible := by
  intro p n f _ P Y hn hpn hq hP W htrW hWst
  obtain ⟨t, ht, ht0, ht1⟩ := ResidueFieldParameter.exists_t_kl p f hq
  have hc : ∀ Z : Matrix (Fin n) (Fin n) (kl p), Y⁻¹.val * (Y.val * Z) = Z := by
    intro Z; rw [← mul_assoc, Units.inv_mul, one_mul]
  have hc' : ∀ Z : Matrix (Fin n) (Fin n) (kl p), Y.val * (Y⁻¹.val * Z) = Z := by
    intro Z; rw [← mul_assoc, Units.mul_inv, one_mul]
  let L : Matrix (Fin n) (Fin n) (kl p) →ₗ[kl p] Matrix (Fin n) (Fin n) (kl p) :=
    { toFun := fun X => Y.val * X * Y⁻¹.val
      map_add' := by intro X Z; simp [mul_add, add_mul]
      map_smul' := by intro c X; simp }
  have hL : ∀ X, L (Y⁻¹.val * X * Y.val) = X := by
    intro X; show Y.val * (Y⁻¹.val * X * Y.val) * Y⁻¹.val = X
    simp only [mul_assoc, hc', Units.mul_inv, mul_one]
  have htr' : ∀ X ∈ W.comap L, X.trace = 0 := by
    intro X hX
    have := htrW _ (Submodule.mem_comap.1 hX)
    rwa [show L X = Y.val * X * Y⁻¹.val from rfl, trace_conj] at this
  have hst : RootSubgroupEntries.StQ (p ^ f) (W.comap L) := by
    intro A hA hdet X hX
    have hu : IsUnit A.det := by rw [hdet]; exact isUnit_one
    have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hu
    obtain ⟨B, hB, hBe⟩ := hP (Matrix.nonsingInvUnit A hu) hA hdet
    have h1 := hWst B hB _ (Submodule.mem_comap.1 hX)
    have h2 := congrFun hBe (L X)
    simp only [C.inn] at h2
    rw [h2] at h1
    change Y.val * A * Y⁻¹.val * L X * (Y.val * A * Y⁻¹.val)⁻¹ ∈ W at h1
    rw [conj_inv Y _ hAA] at h1
    refine Submodule.mem_comap.2 ?_
    show Y.val * (A * X * A⁻¹) * Y⁻¹.val ∈ W
    have e : Y.val * A * Y⁻¹.val * L X * (Y.val * A⁻¹ * Y⁻¹.val) = Y.val * (A * X * A⁻¹) * Y⁻¹.val := by
      show Y.val * A * Y⁻¹.val * (Y.val * X * Y⁻¹.val) * (Y.val * A⁻¹ * Y⁻¹.val) = _
      simp only [mul_assoc, hc]
    rw [← e]; exact h1
  rcases AllRootElements.core ht ht0 ht1 hst (by omega) (ResidueFieldParameter.cast_ne p n hpn) htr' with h | h
  · left
    rw [eq_bot_iff]
    intro X hX
    have hm : Y⁻¹.val * X * Y.val ∈ W.comap L := Submodule.mem_comap.2 (by rw [hL]; exact hX)
    rw [h, Submodule.mem_bot] at hm
    rw [Submodule.mem_bot, ← hL X, hm, map_zero]
  · right
    intro X hX
    have hm := h (Y⁻¹.val * X * Y.val) (by
      have := trace_conj Y⁻¹ X
      simpa using this.trans hX)
    rw [← hL X]; exact Submodule.mem_comap.1 hm

end DeRhamReciprocity.MonodromyResidualImage

end
end
section

namespace DeRhamReciprocity.MonodromyResidualImage
open AdjointIrreducibility

theorem adjointIrreducibleOfUnipotent_holds : AdjointIrreducibleOfUnipotent := by
  intro K _ _ n Γ _ σ Γ' γ hN hfi hne hsq hirr W htr hst
  exact AdjointUnipotentIrreducible.conj_stable_submodule_eq_bot_or_trace_zero_mem σ Γ' (Subgroup.finiteIndex_iff.mp hfi) γ hne hsq
    (fun U hU hUs => hirr U hU (by rintro _ ⟨g, rfl⟩ X hX; exact hUs g X hX)) W htr
    (fun g hg X hX => hst _ ⟨g, hg, rfl⟩ X hX)

theorem adjointIrreducibleLifts_holds : AdjointIrreducibleLifts := by
  intro p n _ P hirr W htr hst
  exact AdjointIrreducibleLifting.integral_conj_stable_eq_bot_or_trace_zero_mem (Valued.v : Valuation (AutomorphyLiftingStatement.Ql p) NNReal) P
    (fun U hU hUs => hirr U hU (by rintro _ ⟨A, hA, rfl⟩ X hX; exact hUs A hA X hX)) W htr
    (fun A hA X hX => hst _ ⟨A, hA, rfl⟩ X hX)

end DeRhamReciprocity.MonodromyResidualImage

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.OpenLevelKernel
open PolarisedDeformation DworkFamily DworkFamily.R DeRhamReciprocity.MonodromyResidualImage DeRhamReciprocity.MonodromyResidualImage.InnerNormalCore

variable {N n u p : ℕ} [Fact p.Prime] {jp : Qb →+* Ql p} {Jp : Jac p jp} {Fp : Fam N n u p jp Jp}
  (O : IntegralFamilyMonodromy Fp) {L : Fld} {c : Qb} {S : Sg (kp L)} (Θ : ConjugationTransport N n u L c S)

theorem monodromy_map_mul {a b : FunctionFieldGaloisGroup (kp L)} (ha : S.σ a ∈ Gal L) (hb : S.σ b ∈ Gal L) :
    O.ro (Θ.g (a * b)) = O.ro (Θ.g a) * O.ro (Θ.g b) := by
  rw [map_mul]; exact O.mul _ _ (Θ.in0 a ha) (Θ.in0 b hb)

theorem monodromy_map_one : O.ro (Θ.g 1) = 1 := by
  have h1 : S.σ 1 ∈ Gal L := by rw [map_one]; exact one_mem _
  have e := monodromy_map_mul O Θ h1 h1
  rw [mul_one] at e
  exact mul_eq_left.1 e.symm

theorem ro_g_inv_eq_inv {a : FunctionFieldGaloisGroup (kp L)} (ha : S.σ a ∈ Gal L) : O.ro (Θ.g a⁻¹) = (O.ro (Θ.g a))⁻¹ := by
  have hi : S.σ a⁻¹ ∈ Gal L := by rw [map_inv]; exact inv_mem ha
  have e := monodromy_map_mul O Θ hi ha
  rw [inv_mul_cancel, monodromy_map_one] at e
  exact eq_inv_of_mul_eq_one_left e.symm

def K4 (k : ℕ) : Subgroup (FunctionFieldGaloisGroup (kp L)) where
  carrier := {h | S.σ h ∈ Gal L ∧ qk p n k (O.ro (Θ.g h)) = 1}
  one_mem' := ⟨by rw [map_one]; exact one_mem _, by rw [monodromy_map_one, map_one]⟩
  mul_mem' := by
    rintro a b ⟨a1, a2⟩ ⟨b1, b2⟩
    refine ⟨by rw [map_mul]; exact mul_mem a1 b1, ?_⟩
    rw [monodromy_map_mul O Θ a1 b1, map_mul, a2, b2, one_mul]
  inv_mem' := by
    rintro a ⟨a1, a2⟩
    refine ⟨by rw [map_inv]; exact inv_mem a1, ?_⟩
    rw [ro_g_inv_eq_inv O Θ a1, map_inv, a2, inv_one]

theorem conj_mem_K4 (k : ℕ) (g h : FunctionFieldGaloisGroup (kp L)) (hg : S.σ g ∈ Gal L) (hh : h ∈ K4 O Θ k) :
    g * h * g⁻¹ ∈ K4 O Θ k := by
  obtain ⟨h1, h2⟩ := hh
  have gi : S.σ g⁻¹ ∈ Gal L := by rw [map_inv]; exact inv_mem hg
  have m1 : S.σ (g * h) ∈ Gal L := by rw [map_mul]; exact mul_mem hg h1
  refine ⟨by rw [map_mul]; exact mul_mem m1 gi, ?_⟩
  rw [monodromy_map_mul O Θ m1 gi, monodromy_map_mul O Θ hg h1, ro_g_inv_eq_inv O Θ hg]
  simp [map_mul, map_inv, h2]

theorem opn_K4_of_finset_fixed (k : ℕ) (hT : ∃ T : Finset Kb, ∀ h : FunctionFieldGaloisGroup (kp L), (∀ z ∈ T, h.1 z = z) → S.σ h ∈ Gal L) :
    IsOpenGaloisSubgroup (K4 O Θ k) := by
  obtain ⟨T, hT⟩ := hT
  obtain ⟨S0, hS0⟩ := O.cont k
  obtain ⟨T', hT'⟩ := Θ.opn S0
  refine ⟨T ∪ T', fun h hh => ?_⟩
  have h1 : S.σ h ∈ Gal L := hT h fun z hz => hh z (by simp [hz])
  have i1 : S.σ 1 ∈ Gal L := by rw [map_one]; exact one_mem _
  refine ⟨h1, ?_⟩
  rw [← map_one (qk p n k), ← monodromy_map_one O Θ, reductionModPow_eq_iff_dvd]
  refine hS0 _ _ (Θ.in0 h h1) (Θ.in0 1 i1) fun y hy => ?_
  rw [hT' h (fun z hz => hh z (by simp [hz])) y hy, map_one]
  rfl

theorem pow_dvd_monodromy_mul_sub (k : ℕ) {h : FunctionFieldGaloisGroup (kp L)} (hh : h ∈ K4 O Θ k) (g : FunctionFieldGaloisGroup (kp L)) (hg : S.σ g ∈ Gal L) (a b : Fin n) :
    (p : Ol p) ^ k ∣ (O.ro (Θ.g (g * h))).val a b - (O.ro (Θ.g g)).val a b := by
  revert a b
  rw [← reductionModPow_eq_iff_dvd, monodromy_map_mul O Θ hg hh.1, map_mul, hh.2, mul_one]

end DeRhamReciprocity.MonodromyResidualImage.OpenLevelKernel
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.FiniteLevelTriviality₂
open PolarisedDeformation DworkFamily DworkFamily.R DeRhamReciprocity.MonodromyResidualImage DeRhamReciprocity.MonodromyResidualImage.InnerNormalCore

variable {N n u p : ℕ} [Fact p.Prime] {jp : Qb →+* Ql p} {Jp : Jac p jp} {Fp : Fam N n u p jp Jp}
  (O : IntegralFamilyMonodromy Fp) {L : Fld} {c : Qb} {S : Sg (kp L)} (Θ : ConjugationTransport N n u L c S)

theorem spk (hN : N ≠ 0) (hK : K0 N n u ≤ L) (hc : c ∈ kp L) (hc0 : c ≠ 0) (hfd : FiniteDimensional ℚ L)
    (k : ℕ) (a : Qb) (pl : MoretBaillyTheory.PlaceOverPoint₂ a) (ha : a ^ N ≠ c) (haL : a ∈ L) :
    ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ g, MemPlaceDecompositionGroup pl g → S.σ g ∈ Gal L → S.σ g ∈ Gal M →
      qk p n k (O.ro (Θ.g g)) = 1 := by
  have hcL : c ∈ L := (inf_le_left : kp L ≤ L) hc
  have hγ0 : Θ.γ ≠ 0 := by
    intro h
    have := Θ.hγ
    rw [h, zero_pow hN] at this
    exact hc0 this.symm
  obtain ⟨p', hp'⟩ := Θ.plc a pl
  by_cases ha0 : a = 0
  · subst ha0
    obtain ⟨q, hq⟩ : ∃ q : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb), ∀ h, MemPlaceDecompositionGroup pl h → MoretBaillyTheory.DecOn q (Θ.g h) Set.univ (S.σ h) := by
      have key : ∀ (b : Qb) (q : MoretBaillyTheory.PlaceOverPoint₂ b), b = 0 →
          (∀ h, MemPlaceDecompositionGroup pl h → MoretBaillyTheory.DecOn q (Θ.g h) Set.univ (S.σ h)) →
          ∃ q : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb), ∀ h, MemPlaceDecompositionGroup pl h → MoretBaillyTheory.DecOn q (Θ.g h) Set.univ (S.σ h) := by
        rintro b q rfl h
        exact ⟨q, h⟩
      exact key _ p' (zero_div _) hp'
    obtain ⟨X, hX⟩ := O.spec0 q
    obtain ⟨W, hW⟩ := Fp.v0c L c Θ.γ hfd hK hcL Θ.hγ hc0
    have hr := Fp.rep L c 0 hfd hK hcL L.zero_mem hc0 ha
    obtain ⟨M, fM, hM⟩ := exists_finite_field_trivial_mod_pow hr k
    refine ⟨M, fM, fun g hg hgL hgM => ?_⟩
    rw [hX (Θ.g g) (S.σ g) _ (Θ.in0 g hgL) (hq g hg) (Θ.ht g)]
    have e : Fp.V0 (S.σ g) (Θ.γ / S.σ g Θ.γ) = W⁻¹ * Fp.R c 0 (S.σ g) * W := by
      rw [hW _ hgL]; group
    rw [e]
    simp [map_mul, map_inv, hM _ hgL hgM]
  · have ht0 : a / Θ.γ ≠ 0 := div_ne_zero ha0 hγ0
    have ht1 : (a / Θ.γ) ^ N ≠ 1 := by
      rw [div_pow, Θ.hγ]
      intro h
      exact ha ((div_eq_one_iff_eq hc0).1 h)
    obtain ⟨X, hX⟩ := O.spec _ p' ht0 ht1
    have e : ((a / Θ.γ) ^ N)⁻¹ = c / a ^ N := by rw [div_pow, Θ.hγ, inv_div]
    rw [e] at hX
    have hr := Fp.rep L (c / a ^ N) 1 hfd hK (div_mem hcL (pow_mem haL N)) L.one_mem
      (div_ne_zero hc0 (pow_ne_zero N ha0)) (by
        rw [one_pow]; intro h; exact ha ((div_eq_one_iff_eq (pow_ne_zero N ha0)).1 h.symm).symm)
    obtain ⟨M, fM, hM⟩ := exists_finite_field_trivial_mod_pow hr k
    refine ⟨M, fM, fun g hg hgL hgM => ?_⟩
    rw [hX (Θ.g g) (S.σ g) (Θ.in0 g hgL) (hp' g hg)]
    simp [map_mul, map_inv, hM _ hgL hgM]

end DeRhamReciprocity.MonodromyResidualImage.FiniteLevelTriviality₂
end
end
