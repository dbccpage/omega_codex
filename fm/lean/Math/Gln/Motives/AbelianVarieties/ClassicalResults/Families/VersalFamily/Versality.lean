import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.PullbackExists

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

attribute [local instance] MvPolynomial.gradedAlgebra

namespace LocalRingVersality
variable {g d : ℕ} {U : Univ g d} (W : Versal U)

theorem cl_pullback {S T : Type} [CommRing S] [CommRing T] (h : S →+* T) {X : Framed g U.N S} {Y : Framed g U.N T}
    (hY : FramedPolarisedAbelianScheme.IsPullback h X Y) : W.pt.cl Y = sp h ≫ W.pt.cl X :=
  W.fine.pt_pullback S T h _ _ (specZIsTerminal.hom_ext _ _) X Y hY

theorem isPullback_of_cl (hI : LInvariant) {S T : Type} [CommRing S] [CommRing T] [IsLocalRing T] (h : S →+* T)
    {X : Framed g U.N S} {Y : Framed g U.N T} (hY : sp h ≫ W.pt.cl X = W.pt.cl Y) :
    FramedPolarisedAbelianScheme.IsPullback h X Y := by
  obtain ⟨Z, hZ⟩ := FramedPolarisedAbelianScheme.exists_framedPolarised_isPullback h X
  refine (hI g U.N d S X).2.2 T h Z Y hZ (W.fine.pt_injective T (sp (Int.castRingHom T)) Y Z (Subtype.ext ?_))
  exact hY.symm.trans (cl_pullback W h hZ).symm

theorem top_le_of_local {H : Scheme.{0}} (V : H.Opens) {S T : Type} [CommRing S] [CommRing T] [IsLocalRing S] [IsLocalRing T]
    (h : S →+* T) [IsLocalHom h] (u : Spec (.of S) ⟶ H) (hu : ⊤ ≤ (sp h ≫ u) ⁻¹ᵁ V) : ⊤ ≤ u ⁻¹ᵁ V := by
  have h1 : (sp h ≫ u) (IsLocalRing.closedPoint T) ∈ V := hu (Set.mem_univ (IsLocalRing.closedPoint T))
  have h2 : (sp h) (IsLocalRing.closedPoint T) = IsLocalRing.closedPoint S := IsLocalRing.comap_closedPoint h
  have h3 : (sp h ≫ u) (IsLocalRing.closedPoint T) = u (IsLocalRing.closedPoint S) :=
    (Scheme.Hom.comp_apply (sp h) u _).trans (congrArg u h2)
  have h4 : u (IsLocalRing.closedPoint S) ∈ V := h3 ▸ h1
  exact ((IsLocalRing.closedPoint_mem_iff (R := S) (u ⁻¹ᵁ V)).1 h4).ge

theorem isCoords_smul {R S : Type} [CommRing R] [CommRing S] {n : ℕ} {y : Spec (.of S) ⟶ PP R n} {P : Fin (n + 1) → S}
    (hP : IsCoords y P) {c : S} (hc : IsUnit c) : IsCoords y (c • P) := by
  obtain ⟨i, ψ, h1, h2, h3⟩ := hP
  refine ⟨i, ψ, h1, hc.mul h2, fun j => ?_⟩
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← h3 j]
  ring

theorem map_aeval {σ S T : Type} [CommRing S] [CommRing T] (h : S →+* T) (x : σ → S) (f : MvPolynomial σ ℤ) :
    h (MvPolynomial.aeval x f) = MvPolynomial.aeval (h ∘ x) f := by
  have : h.comp ((MvPolynomial.aeval x : MvPolynomial σ ℤ →ₐ[ℤ] S) : MvPolynomial σ ℤ →+* S) =
      ((MvPolynomial.aeval (h ∘ x) : MvPolynomial σ ℤ →ₐ[ℤ] T) : MvPolynomial σ ℤ →+* T) :=
    MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => by simp
  exact RingHom.congr_fun this f

end LocalRingVersality
open LocalRingVersality

theorem versal (hC : LCoords) (hI : LInvariant) : LVersal := by
  intro g d U W S _ _ X
  obtain ⟨P, hP⟩ := (hC ℤ S W.n).1 (W.pt.cl X ≫ W.em) ‹_›
  refine ⟨fun hX => ?_, fun T _ _ h Y hs hY => ?_⟩
  · have hV := (W.mem S X).2 hX
    obtain ⟨i, c, hc⟩ := W.cover.unit S _ P hV hP
    obtain ⟨φ, hφ, -⟩ := (W.cover.points S _ P (Pi.single i (c⁻¹ : Sˣ))).2 ⟨hV, hP, by
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul]) (fun hi => absurd (Finset.mem_univ i) hi),
        Pi.single_eq_same, ← hc, Units.inv_mul]⟩
    exact ⟨φ, isPullback_of_cl W hI φ hφ⟩
  · have : IsLocalRing T := IsLocalRing.of_surjective' h hs
    have : IsLocalHom h := IsLocalHom.of_surjective h hs
    have hcl := cl_pullback W h hY
    refine ⟨fun hg => (W.mem S X).1 (top_le_of_local W.V h _ (hcl ▸ (W.mem T Y).2 hg)), fun φ₀ h₀ => ?_⟩
    obtain ⟨hV₀, hx₀, hy₀⟩ := (W.cover.points T (sp h ≫ W.pt.cl X) (fun j => U.co φ₀ (W.e (.inl j)))
      (fun j => U.co φ₀ (W.e (.inr j)))).1 ⟨φ₀, (cl_pullback W φ₀ h₀).symm.trans hcl, fun i => by cases i <;> rfl⟩
    have hV := top_le_of_local W.V h _ hV₀
    have hP' := (hC ℤ S W.n).2.1 T h _ P hP
    obtain ⟨c₀, hc₀⟩ := ((hC ℤ T W.n).2.2.2 _ _ _ _ hx₀ hP' (specZIsTerminal.hom_ext _ _)).1 (Category.assoc _ _ _)
    obtain ⟨c, hc⟩ := hs c₀
    have hcu : IsUnit c := IsUnit.of_map h c (hc ▸ c₀.isUnit)
    have hx : h ∘ (c • P) = fun j => U.co φ₀ (W.e (.inl j)) := by
      rw [hc₀, ← hc]
      funext j
      simp
    choose y hy using fun j => hs (U.co φ₀ (W.e (.inr j)))
    have hsum : h (∑ j, y j * MvPolynomial.aeval (c • P) (W.f j)) = 1 := by
      rw [map_sum, ← hy₀]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, hy, map_aeval, hx]
    obtain ⟨s, hs'⟩ : IsUnit (∑ j, y j * MvPolynomial.aeval (c • P) (W.f j)) := IsUnit.of_map h _ (hsum ▸ isUnit_one)
    have hinv : h ((s⁻¹ : Sˣ) : S) = 1 := by
      have := congrArg h s.inv_mul
      rwa [map_mul, hs', hsum, mul_one, map_one] at this
    obtain ⟨φ, hφ, hφ'⟩ := (W.cover.points S _ (c • P) fun j => (s⁻¹ : Sˣ) * y j).2 ⟨hV, isCoords_smul hP hcu, by
      rw [← s.inv_mul, hs', Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _⟩
    refine ⟨φ, Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_),
      isPullback_of_cl W hI φ hφ⟩
    obtain ⟨i, rfl⟩ := W.e.surjective i
    change h (φ (Ideal.Quotient.mk _ (MvPolynomial.X (W.e i)))) = U.co φ₀ (W.e i)
    rw [hφ']
    cases i with
    | inl j => exact congrFun hx j
    | inr j => rw [Sum.elim_inr, map_mul, hinv, one_mul, hy]

end AbelianMotives.ClassicalResults₂.VersalFamily
