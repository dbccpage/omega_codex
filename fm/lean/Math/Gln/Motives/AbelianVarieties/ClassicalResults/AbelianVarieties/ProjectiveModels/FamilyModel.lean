import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ProjectiveModels.Defs
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open CategoryTheory AlgebraicGeometry MonObj NeronModelInfra GoodReductionJacobian MvPolynomial Matrix
open ShtukaTheory.Abelian (Qbar HomologyBasisIndex integers Near IsPrimeOver)
open VersalFamily (Framed sp PP IsCoords Univ Data Fibre toAbelianScheme cpt SameRed)
open MainClauses.AbelianCuspForms (homAsPoint specAlong)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace WLinkAux

theorem points (h : VersalFamily.AbelianSchemeFibreProperties) {g N : ℕ} {R k : Type} [CommRing R] [Field k] {X : Framed g N R} {φ : R →+* k} (F : Fibre (toAbelianScheme X) φ) :
    ∃ e : F.B.Pt →* SPt X φ, Function.Bijective e ∧ ∀ x, (e x).1 = F.pt x := by
  obtain ⟨e, he⟩ := F.isBase.points (specAlong (algebraMap k k)) (sp φ) (by
    change _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]; rfl)
  refine ⟨MonoidHom.mk' (fun x => homAsPoint (e x)) fun x y => ?_,
    ⟨MainClauses.AbelianCuspForms.toPt_injective.comp e.injective, MainClauses.AbelianCuspForms.toPt_surjective.comp e.surjective⟩, he⟩
  have h1 := MainClauses.AbelianCuspForms.toPt_mul (e x) (e y)
  rw [(h g N R X).2.1, ← e.map_mul] at h1
  exact h1

theorem le_one {v : AbsoluteValue Qbar ℝ} (u : IsNonarchimedean v) {a : Qbar} (h : a ∈ integers v) : v a ≤ 1 :=
  (ShtukaTheory.Abelian.mem_integers u).1 h

theorem red {A : Scheme.{0}} [A.IsSeparated] {v : AbsoluteValue Qbar ℝ} {k : Type} [Field k] (ρ : integers v →+* k)
    (hρ : ∀ a, ρ a = 0 ↔ v a < 1) (s t : Spec (.of (integers v)) ⟶ A)
    (h : SameRed v (sp (integers v).subtype ≫ s) (sp (integers v).subtype ≫ t)) : sp ρ ≫ s = sp ρ ≫ t := by
  obtain ⟨O, hO, s', t', hs, ht, h⟩ := h
  let inc : O →+* integers v := O.subtype.codRestrict _ fun a => Subring.subset_closure ((hO a).1 a.2)
  have hinc : sp O.subtype = sp (integers v).subtype ≫ sp inc := by rw [sp_comp]; rfl
  have : IsDominant (sp (integers v).subtype) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (integers v).subtype).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (integers v).subtype_injective]; exact bot_le)⟩
  rw [hinc, Category.assoc] at hs ht
  have : IsLocalHom (ρ.comp inc) := ⟨fun a ha => by
    have h1 : 1 ≤ v a := not_lt.1 fun h => ha.ne_zero ((hρ (inc a)).2 h)
    have h0 : (a : Qbar) ≠ 0 := fun h0 => by
      rw [h0, map_zero] at h1
      exact absurd h1 (by norm_num)
    have hi : (a : Qbar)⁻¹ ∈ O := by
      rw [hO, map_inv₀]
      exact inv_le_one_of_one_le₀ h1
    exact IsUnit.of_mul_eq_one ⟨_, hi⟩ (Subtype.ext (mul_inv_cancel₀ h0))⟩
  rw [← ext_of_isDominant _ hs, ← ext_of_isDominant _ ht, ← Category.assoc, ← Category.assoc, sp_comp,
    ← IsLocalRing.ResidueField.lift_comp_residue (ρ.comp inc), ← sp_comp, Category.assoc, Category.assoc, h]

variable {g N n k : ℕ} {R : Type} [CommRing R] {X : Framed g N R} {j : X.A ⟶ PP R n} {G : Fin k → MvPolynomial (Fin (n + 1)) R}

theorem has_of (hC : VersalFamily.LCoords) {S : Type} [CommRing S] {φ : R →+* S} (P : SPt X φ) (p : V n S) (h : IsCoords (P.1 ≫ j) p) :
    (pre X j G).Has (φ := φ) (Additive.ofMul P) p :=
  ⟨let ⟨i, _, _, hi, _⟩ := h; Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩) hi, fun T _ ψ _ => (hC R S n).2.1 T ψ _ p h⟩

theorem maps_iff {S T : Type} [CommRing S] [CommRing T] {α : S →+* T} {φ : R →+* S} {χ : R →+* T} (h : α.comp φ = χ)
    (P : (pre X j G).Pt φ) (Q : (pre X j G).Pt χ) : (pre X j G).Maps α P Q ↔ sp α ≫ P.1 = Q.1 :=
  ⟨fun ⟨_, e⟩ => congrArg Subtype.val e, fun e => ⟨h, Subtype.ext e⟩⟩

theorem spans_equiv {κ' κ : Type} [Fintype κ'] [Fintype κ] (e : κ' ≃ κ) {Ω : AppellHumbert₂.Period g} {θ : κ → AppellHumbert₂.E g → ℂ} (h : Spans Ω θ) :
    Spans Ω fun i => θ (e i) :=
  ⟨fun i => h.1 (e i), fun φ hφ => let ⟨c, hc⟩ := h.2 φ hφ
    ⟨fun i => c (e i), fun z => (hc z).trans (e.sum_comp fun i => c i * θ i z).symm⟩⟩

theorem aeval_surjective {σ : Type} (q : MvPolynomial σ ℤ →+* R) (hq : Function.Surjective q) (c : Option σ → R)
    (hc : ∀ i, c (some i) = q (MvPolynomial.X i)) : Function.Surjective (aeval (R := ℤ) c) := fun r => by
  obtain ⟨f, rfl⟩ := hq r
  refine ⟨rename some f, ?_⟩
  rw [aeval_rename]
  exact DFunLike.congr_fun (algHom_ext (g := q.toIntAlgHom) fun i => (aeval_X _ i).trans (hc i)) f

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem tate (hS : VersalFamily.AbelianSchemeFibreProperties) (hL : VersalFamily.HomomorphismMatrix ℓ) {φ : R →+* Qbar} (F : Fibre (toAbelianScheme X) φ) (S : MainClauses.AbelianCuspForms.Coord ℓ (g + g) F.B.Pt) :
    ∃ tor : (HomologyBasisIndex g → ℚ_[ℓ]) →+ (pre X j G).Pt φ, (pre X j G).IsTate tor ∧ ∀ a, (tor a).1 = F.pt (cpt S a) := by
  obtain ⟨e, he, hx⟩ := points hS F
  obtain ⟨h1, h2, h3, -⟩ := hL g _ S
  let tor : (HomologyBasisIndex g → ℚ_[ℓ]) →+ (pre X j G).Pt φ := AddMonoidHom.mk' (fun a => Additive.ofMul (e (cpt S a))) fun a b => by
    rw [h1, e.map_mul]; rfl
  refine ⟨tor, ⟨fun a => ?_, fun m P hP => ?_⟩, fun a => hx _⟩
  · have := h2 a 0
    rw [sub_zero, ← he.1.eq_iff] at this
    rw [← this, ← map_zero tor]
    rfl
  · obtain ⟨y, rfl⟩ := he.2 P
    obtain ⟨a, rfl⟩ := (h3 y).2 ⟨m, he.1 (by rw [map_pow, map_one]; exact hP)⟩
    exact ⟨a, rfl⟩

end WLinkAux

open WLinkAux in
theorem wLink_of {ℓ : ℕ} [Fact ℓ.Prime] (hSegre : WSegre) (hCuts : ClosedSubschemeCutOutByForms) (hModel : WModel) (hK : KSegre) (hθ : AppellHumbert₂.ThetaLift)
    (hC : VersalFamily.LCoords) (hS : VersalFamily.AbelianSchemeFibreProperties) (hT : VersalFamily.LType) (hOn : VersalFamily.LOn) (hL : VersalFamily.HomomorphismMatrix ℓ) : UniversalFamilyGlobalModel ℓ := by
  intro g U ζ ε D hg hε
  obtain ⟨n, e, j, hj, hπ, hco⟩ := hSegre g U.N U.R U.𝒜
  obtain ⟨k, G, hG⟩ := hCuts g U.N n U.R U.𝒜 j hj hπ
  choose tor htate htor using fun φ : U.R →+* Qbar => tate (j := j) (G := G) hS hL (D.fq φ) (D.tate φ)
  have hu : ∀ φ : U.R →+* ℂ, ∃ u : (pre U.𝒜 j G).Unif φ (D.period (U.co φ)), ∀ w, (u.e w).1 = D.toChoice.up φ w := fun φ => by
    rw [D.period_spec]
    obtain ⟨hP, χ, ϑ, hχ, h1, h2, h3⟩ := hθ ℓ g 3 U ζ ε D.toChoice φ hε
      (((hT g U.N 3 U.R ℂ U.𝒜 φ U.hN (by norm_num)).2.1 _).1 (U.good.2 ℂ φ))
    obtain ⟨a, ha, hx⟩ := points hS (D.fc φ)
    let b := a.comp (D.unif φ).e
    have hb : ∀ w, (b (.ofAdd w)).1 = D.toChoice.up φ w := fun w => hx _
    refine ⟨⟨AddMonoidHom.mk' (fun w => Additive.ofMul (b (.ofAdd w))) fun w w' => b.map_mul (.ofAdd w) (.ofAdd w'),
      ha.2.comp (D.unif φ).surjective, _, fun z => ?_,
      spans_equiv e (hK g _ _ χ ϑ hP U.hN (fun a h => by simpa [h] using hχ a) h1 h2), hP⟩, hb⟩
    refine has_of hC (b (.ofAdd z)) _ (hco ℂ φ _ (ϑ · z) (ϑ · (-z)) (by rw [hb]; exact h3 z) ?_)
    rw [← map_inv b, ← ofAdd_neg, hb]
    exact h3 _
  choose u hu using hu
  have hsep : U.𝒜.A.IsSeparated := ⟨by
    have := U.𝒜.bundle.proper
    rw [← Limits.terminal.comp_from U.𝒜.f]
    infer_instance⟩
  refine ⟨{
    R := U.R, n := n, M := pre U.𝒜 j G, model := hModel g U.N n k U.R U.𝒜 j G hg hG, f := 1
    co := fun i => i.elim 1 (U.co (RingHom.id _))
    surj := aeval_surjective (Ideal.Quotient.mk U.I) Ideal.Quotient.mk_surjective _ fun _ => rfl
    inv := by rw [map_one]; exact one_mul 1
    on := fun φ => (((hOn g 3 U).2 Qbar).1 _).2 ⟨φ, rfl⟩
    lifts := fun x hx _ => (((hOn g 3 U).2 Qbar).1 x).1 hx
    tor := tor, tate := htate
    red := fun {p v} φ φ' ω ω' hp hℓ hω hω' K _ ρ hρ hφ a P P' hP hP' => ?_
    unif := u
    betti := fun φ inc a m => ?_ }, rfl⟩
  · subst hω hω'
    have hn : Near v (U.co ((integers v).subtype.comp φ)) (U.co ((integers v).subtype.comp φ')) := fun i =>
      ⟨le_one hp.ultra (U.co φ i).2, (hρ (U.co φ i - U.co φ' i)).1 (by
        rw [map_sub, sub_eq_zero]; exact DFunLike.congr_fun hφ _)⟩
    rw [maps_iff rfl, htor] at hP hP'
    have h := ((D.red_spec _ _ hp hℓ hn).1 a _).2 (by rw [sub_self, norm_zero]; exact zero_le_one)
    refine ⟨_, ⟨rfl, rfl⟩, (maps_iff hφ.symm _ _).2 (red ρ hρ P.1 P'.1 ?_).symm⟩
    rw [hP, hP']
    exact h
  · rw [maps_iff rfl, htor, hu]
    change _ = D.toChoice.up _ (D.period (U.co (inc.comp φ)) _)
    rw [D.period_spec]
    exact D.betti_spec φ inc a m

end AbelianMotives.ClassicalResults₂.Cv
