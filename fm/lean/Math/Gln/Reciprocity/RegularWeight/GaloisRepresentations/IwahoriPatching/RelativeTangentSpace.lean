import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.UltralimitOfQuotients
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.PowerSeriesPresentation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.UnramifiedCharacters
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.JacobianDerivation
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.PointHeight
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.TangentSpace
import Gln.Reciprocity.RegularWeight.Lattices.IntegralStructures.LatticesOverPID
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.InjectiveChart
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.RelativeTangentDerivations
open FramedDeformation.UltralimitQuotients FramedDeformation.PointMovingEquations
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem der_one {R : CompleteNoetherianLocalAlgebra E} (y : Pt R) (δ : R.R →ₗ[OE E] Ql l)
    (hD : ∀ a b, δ (a * b) = y a * δ b + y b * δ a) : δ 1 = 0 := by
  have := hD 1 1
  simp only [mul_one, map_one] at this
  linear_combination -this

theorem der_const {R : CompleteNoetherianLocalAlgebra E} (y : Pt R) (δ : R.R →ₗ[OE E] Ql l)
    (hD : ∀ a b, δ (a * b) = y a * δ b + y b * δ a) (o : OE E) : δ (algebraMap _ R.R o) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, der_one y δ hD, smul_zero]

theorem der_smul {R : CompleteNoetherianLocalAlgebra E} (δ : R.R →ₗ[OE E] Ql l) (o : OE E) (a : R.R) :
    δ (algebraMap _ R.R o * a) = algebraMap (OE E) (Ql l) o * δ a := by
  rw [← Algebra.smul_def, map_smul, Algebra.smul_def]

theorem ker_le_max {R : CompleteNoetherianLocalAlgebra E} (ξ : OPt R) : RingHom.ker ξ ≤ maximalIdeal R.R :=
  le_maximalIdeal (RingHom.ker_ne_top ξ)

def kap {R : CompleteNoetherianLocalAlgebra E} {n r : ℕ} (ξ : OPt R) (L : Matrix (Fin r) (Fin n) (OE E)) (y : Fin n → R.R) :
    Fin r → R.R :=
  fun i => ∑ j, algebraMap _ R.R (L i j) * (y j - algebraMap _ R.R (ξ (y j)))

theorem kap_ker {R : CompleteNoetherianLocalAlgebra E} {n r : ℕ} (ξ : OPt R) (L : Matrix (Fin r) (Fin n) (OE E))
    (y : Fin n → R.R) (i : Fin r) : kap ξ L y i ∈ RingHom.ker ξ := by
  simp [kap, RingHom.mem_ker, map_sum]

theorem der_kap {R : CompleteNoetherianLocalAlgebra E} {n r : ℕ} (ξ : OPt R) (L : Matrix (Fin r) (Fin n) (OE E))
    (y : Fin n → R.R) (δ : R.R →ₗ[OE E] Ql l)
    (hD : ∀ a b, δ (a * b) = ξ.pt a * δ b + ξ.pt b * δ a) (i : Fin r) :
    δ (kap ξ L y i) = ((L.map (algebraMap (OE E) (Ql l))) *ᵥ fun j => δ (y j)) i := by
  simp only [kap, map_sum, Matrix.mulVec, dotProduct, Matrix.map_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [der_smul, map_sub, der_const ξ.pt δ hD, sub_zero]

end FramedDeformation.RelativeTangentDerivations

namespace FramedDeformation.RelativeTangentDerivations
open FramedDeformation.UltralimitQuotients FramedDeformation.PointMovingEquations
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem exists_powerSeries_relativeTangent_eq_zero {ϖ : OE E} {b N G : ℕ} {R₀ R A : CompleteNoetherianLocalAlgebra E} {u : A.R} {f : R₀.R →ₐ[OE E] R.R} {Λ : Type}
    [CommRing Λ] [Algebra (OE E) Λ] [Finite Λ] {x : R.R →ₐ[OE E] Λ}
    {j : Λ →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R} {ξ₀ : OPt R} {a₀ : OPt A}
    (fd : FiniteDimensional ℚ_[l] E) (hϖ : Unif ϖ) (hN : 6 * b + 6 ≤ N) (hu : IsDisc A u)
    (hQ : QuasiProjectiveRepresenting Λ (DerivationsAlong (f : R₀.R →+* R.R) (x : R.R →+* Λ)) (algebraMap _ Λ ϖ ^ b) G)
    (hx : ∀ r a, Ideal.Quotient.mk _ a = j (x r) → ξ₀ r - a₀ a ∈ spanAlgebraMapPow ϖ N (OE E)) :
    ∃ (r : ℕ) (S : Ser R₀ r) (g : S.P.R →ₐ[OE E] R.R), r ≤ G ∧ g.comp S.ι = f ∧
      ∀ (𝔞 : Ideal R.R), ∀ δ ∈ Tan R 𝔞 ξ₀.pt, (∀ t, δ (g t) = 0) → δ = 0 := by
  obtain ⟨dom, hl, -⟩ := disc_holds l E A u fd hu
  obtain ⟨Q⟩ := (serEx_holds l E fd).2 R₀ R f
  obtain ⟨K⟩ := existsChart_holds split_holds (proj_holds derF_holds) idem_holds l E ϖ b N G R₀ R A f Q Λ x j
    fd hϖ hN dom hl hQ
  obtain ⟨r, hr, V, L, hVL⟩ := K.rank a₀
  obtain ⟨S⟩ := (serEx_holds l E fd).1 R₀ r
  obtain ⟨g, ⟨hg1, hg2⟩, -⟩ := S.cop.up R (fun _ => f) (kap ξ₀ L fun j => Q.g (Q.S.Y j))
    fun i => ker_le_max ξ₀ (kap_ker _ _ _ i)
  refine ⟨r, S, g, hr, hg1 (), fun 𝔞 δ hδ h0 => ?_⟩
  have hf : ∀ r, δ (f r) = 0 := fun r => by
    rw [← hg1 ()]
    exact h0 _
  refine relTan_holds lin_holds derF_holds l E ϖ b N G R₀ R A f Q (j.comp x) K 𝔞 ξ₀ a₀ fd hϖ
    (fun s a h => spanAlgebraMapPow_antitone₃ (by omega) (hx _ a h)) δ hδ hf ?_
  have hk : (L.map (algebraMap (OE E) (Ql l))) *ᵥ (fun j => δ (Q.g (Q.S.Y j))) = 0 := funext fun i => by
    rw [← der_kap ξ₀ L _ δ hδ.1 i, ← hg2 i]
    exact h0 _
  rw [hVL, Matrix.map_mul, ← Matrix.mulVec_mulVec, hk, Matrix.mulVec_zero]

end FramedDeformation.RelativeTangentDerivations
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.RelativeTangentFibre
open FramedDeformation.UltralimitQuotients
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem fib {T R : CompleteNoetherianLocalAlgebra E} (fd : FiniteDimensional ℚ_[l] E) (g : T.R →ₐ[OE E] R.R) (ξ₀ : OPt R)
    (𝔮 : Ideal R.R) (hq : 𝔮.IsPrime) (h0 : 𝔮 ≤ RingHom.ker ξ₀)
    (hT : ∀ δ ∈ Tan R 𝔮 ξ₀.pt, (∀ t, δ (g t) = 0) → δ = 0) (D : ℕ) (hd : (D + 1 : ℕ) ≤ quotientKrullDim R 𝔮) :
    (D + 1 : ℕ) ≤ quotientKrullDim T (𝔮.comap g) := by
  have hm : 𝔮 ≤ maximalIdeal R.R := h0.trans (RelativeTangentDerivations.ker_le_max ξ₀)
  let Ω := LocalLiftingRing.A.quotientCompleteLocal R 𝔮 hm
  have hdom : IsDomain Ω.R := Ideal.Quotient.isDomain 𝔮
  let yb : OPt Ω := Ideal.Quotient.liftₐ 𝔮 ξ₀ fun a ha => h0 ha
  let g' : T.R →ₐ[OE E] Ω.R := (Ideal.Quotient.mkₐ (OE E) 𝔮).comp g
  have hy : ∀ a, yb.pt (Ideal.Quotient.mk 𝔮 a) = algebraMap (OE E) (Ql l) (ξ₀ a) := fun a => rfl
  have inj : Function.Injective (algebraMap (OE E) (Ql l)) := Subtype.val_injective
  have hk : (D + 1 : ℕ) ≤ quotientKrullDim Ω ⊥ := by
    unfold quotientKrullDim
    rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot Ω.R)]
    exact hd
  have key := FramedDeformation.fibDim_holds l E T Ω g' yb.pt D fd hdom hk (by
    intro P hP hPy hmap
    refine le_antisymm hPy fun z hz => ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hr : r ∈ RingHom.ker ξ₀ := by
      have : yb.pt (Ideal.Quotient.mk 𝔮 r) = 0 := hz
      rw [hy, ← map_zero (algebraMap (OE E) (Ql l))] at this
      exact inj this
    let P' := P.comap (Ideal.Quotient.mk 𝔮)
    have hP' : P'.IsPrime := Ideal.comap_isPrime _ _
    have hPM : P' ≤ RingHom.ker ξ₀ := fun a ha => by
      have : yb.pt (Ideal.Quotient.mk 𝔮 a) = 0 := hPy ha
      rw [hy, ← map_zero (algebraMap (OE E) (Ql l))] at this
      exact inj this
    have hq' : 𝔮 ≤ P' := fun a ha => by
      show Ideal.Quotient.mk 𝔮 a ∈ P
      rw [Ideal.Quotient.eq_zero_iff_mem.2 ha]
      exact P.zero_mem
    have hg' : (RingHom.ker (ξ₀.comp g)).map g ≤ P' := Ideal.map_le_iff_le_comap.2 fun t ht => by
      have ht' : ξ₀ (g t) = 0 := ht
      refine hmap (Ideal.mem_map_of_mem g' ?_)
      show yb.pt (Ideal.Quotient.mk 𝔮 (g t)) = 0
      rw [hy, ht', map_zero]
    have hc := FramedDeformation.SmoothPointStatements.cotangentMapLocallySurjective_holds l E T R g ξ₀ 𝔮 fd h0 hT
    have : (RingHom.ker ξ₀).IsPrime := RingHom.ker_isPrime ξ₀
    obtain ⟨u, hu, hur⟩ := FramedDeformation.KeyAevalLemmas.loc_pow (RingHom.ker ξ₀) P' hPM
      (fun p hp => by
        obtain ⟨s, hs, h⟩ := hc p hp
        exact ⟨s, hs, (sup_le (sup_le (hg'.trans le_sup_left) le_sup_right) (hq'.trans le_sup_left)) h⟩)
      1 r (by rwa [pow_one])
    rw [pow_one] at hur
    exact (hP'.mem_or_mem hur).resolve_left fun h => hu (hPM h))
  have e : RingHom.ker g' = 𝔮.comap g := by
    ext t
    rw [RingHom.mem_ker, Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem
  rwa [e] at key

end FramedDeformation.RelativeTangentFibre
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.KrullDimensionQuotient
open FramedDeformation.UltralimitQuotients
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem exists_retraction_sub_mem_span_variables {R₀ : CompleteNoetherianLocalAlgebra E} {r : ℕ} (S : Ser R₀ r) :
    ∃ π : S.P.R →ₐ[OE E] R₀.R, ∀ t, t - S.ι (π t) ∈ Ideal.span (Set.range S.Y) := by
  have hIy : Ideal.span (Set.range S.Y) ≤ maximalIdeal S.P.R :=
    Ideal.span_le.2 (Set.range_subset_iff.2 S.cop.mem)
  let C := LocalLiftingRing.A.quotientCompleteLocal S.P (Ideal.span (Set.range S.Y)) hIy
  obtain ⟨π, ⟨hπ1, hπ2⟩, -⟩ := S.cop.up R₀ (fun _ => AlgHom.id _ _) 0 fun _ => zero_mem _
  let mk : S.P.R →ₐ[OE E] C.R := Ideal.Quotient.mkₐ (OE E) (Ideal.span (Set.range S.Y))
  have hu := (S.cop.up C (fun _ => mk.comp S.ι) 0 fun _ => zero_mem _).unique
    (y₁ := mk) (y₂ := (mk.comp S.ι).comp π) ⟨fun _ => rfl, fun i =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)⟩
    ⟨fun _ => by rw [AlgHom.comp_assoc, hπ1 (), AlgHom.comp_id], fun i => by
      simp [hπ2]⟩
  refine ⟨π, fun t => ?_⟩
  rw [← Ideal.Quotient.eq]
  exact AlgHom.congr_fun hu t

theorem krull {R₀ : CompleteNoetherianLocalAlgebra E} {r : ℕ} (S : Ser R₀ r) (q : Ideal S.P.R) (hq : q.IsPrime) :
    quotientKrullDim S.P q ≤ quotientKrullDim R₀ (q.comap S.ι) + (r : WithBot ℕ∞) := by
  classical
  obtain ⟨π, hπ⟩ := exists_retraction_sub_mem_span_variables S
  have : Nontrivial (S.P.R ⧸ q) := Ideal.Quotient.nontrivial_iff.2 hq.ne_top
  have : IsLocalRing (S.P.R ⧸ q) := .of_surjective' _ Ideal.Quotient.mk_surjective
  let s : Finset (S.P.R ⧸ q) := Finset.univ.image fun i => Ideal.Quotient.mk q (S.Y i)
  have hs' : (s : Set (S.P.R ⧸ q)) = Ideal.Quotient.mk q '' Set.range S.Y := by
    ext z
    simp [s]
  have hs : (s : Set (S.P.R ⧸ q)) ⊆ Ring.jacobson (S.P.R ⧸ q) := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, hs']
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
    exact Ideal.mem_map_of_mem _ (S.cop.mem i)
  have h1 := ringKrullDim_le_ringKrullDim_quotient_add_card s hs
  have hcard : s.card ≤ r := Finset.card_image_le.trans (by simp)
  let φ : R₀.R →+* (S.P.R ⧸ q) ⧸ Ideal.span (s : Set (S.P.R ⧸ q)) :=
    (Ideal.Quotient.mk _).comp ((Ideal.Quotient.mk q).comp (S.ι : R₀.R →+* S.P.R))
  let ψ := Ideal.Quotient.lift (q.comap S.ι) φ fun a ha => by
    have : Ideal.Quotient.mk q (S.ι a) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 ha
    simp [φ, this]
  have hsurj : Function.Surjective ψ := by
    intro z
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨Ideal.Quotient.mk _ (π t), ?_⟩
    show Ideal.Quotient.mk _ (Ideal.Quotient.mk q (S.ι (π t))) = _
    rw [Ideal.Quotient.eq, ← map_sub, ← neg_sub, map_neg]
    refine neg_mem ?_
    have := Ideal.mem_map_of_mem (Ideal.Quotient.mk q) (hπ t)
    rwa [Ideal.map_span, ← hs'] at this
  have h2 := ringKrullDim_le_of_surjective ψ hsurj
  unfold quotientKrullDim
  calc ringKrullDim (S.P.R ⧸ q) ≤ _ := h1
    _ ≤ ringKrullDim (R₀.R ⧸ q.comap S.ι) + (r : WithBot ℕ∞) :=
      add_le_add h2 (by exact_mod_cast hcard)

end FramedDeformation.KrullDimensionQuotient
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.ExtendedNatCancellation

theorem arith {X : WithBot ℕ∞} {a r G : ℕ} (hr : r ≤ G)
    (h : ((a + G : ℕ) : WithBot ℕ∞) ≤ X + (r : WithBot ℕ∞)) : (a : WithBot ℕ∞) ≤ X := by
  induction X using WithBot.recBotCoe with
  | bot => simp at h
  | coe e =>
    induction e using ENat.recTopCoe with
    | top => exact WithBot.coe_le_coe.2 le_top
    | coe n =>
      have h' : a + G ≤ n + r := by exact_mod_cast h
      exact_mod_cast (show a ≤ n by omega)

end FramedDeformation.ExtendedNatCancellation

theorem FramedDeformation.IwahoriSelfPatching.relativeDimensionBound_holds : FramedDeformation.IwahoriSelfPatching.T.RelativeDimensionBound := by
  intro l _ E ϖ b N d G R₀ R A u f Λ _ _ _ x j ξ₀ a₀ 𝔮 fd hϖ hN hu hQ hx hq h0 hd
  obtain ⟨r, S, g, hr, hgf, hT⟩ := FramedDeformation.RelativeTangentDerivations.exists_powerSeries_relativeTangent_eq_zero fd hϖ hN hu hQ hx
  have h1 := FramedDeformation.RelativeTangentFibre.fib fd g ξ₀ 𝔮 hq h0 (hT 𝔮) (d + G) hd
  have h2 := FramedDeformation.KrullDimensionQuotient.krull S (𝔮.comap g) (Ideal.comap_isPrime _ _)
  have e : (𝔮.comap g).comap S.ι = 𝔮.comap f := by
    ext a
    rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap, ← hgf]
    rfl
  rw [e] at h2
  refine FramedDeformation.ExtendedNatCancellation.arith hr ?_
  rw [show d + 1 + G = d + G + 1 by omega]
  exact h1.trans h2

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.BlockMatrixRepresentation
open FramedDeformation.SymmetricFormMultiplier FramedDeformation.SimilitudeMultiplierSecondBlock FramedDeformation.UpperBlockHomomorphism FramedDeformation.RealPlaceDimensionSum
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem rep_one {A : Type} [CommRing A] {H : Subgroup G} {ρ : Rep m A} (h : IsHom H ρ) : ρ 1 = 1 := by
  have := h 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  simpa using this

theorem rep_inv {A : Type} [CommRing A] {H : Subgroup G} {ρ : Rep m A} (h : IsHom H ρ) {g : G}
    (hg : g ∈ H) : (ρ g⁻¹).val * (ρ g).val = 1 ∧ (ρ g).val * (ρ g⁻¹).val = 1 := by
  constructor
  · rw [← Units.val_mul, ← h g⁻¹ (H.inv_mem hg) g hg, inv_mul_cancel, rep_one h, Units.val_one]
  · rw [← Units.val_mul, ← h g hg g⁻¹ (H.inv_mem hg), mul_inv_cancel, rep_one h, Units.val_one]

def FirstBlockBaseChange {Rv R : CompleteNoetherianLocalAlgebra E} (ρ : Rep m Rv.R) (f : Rv.R →ₐ[OE E] R.R) (g : G) : Matrix (Fin m) (Fin m) R.R :=
  (ρ g).val.map f

def sg (D : GlobalLiftingData l E m) {Rv R : CompleteNoetherianLocalAlgebra E} (ρ : Rep m Rv.R) (f : Rv.R →ₐ[OE E] R.R) (g : G) : BlockMatrix₃ m R.R :=
  Matrix.fromBlocks (FirstBlockBaseChange ρ f g) 0 0 (algebraMap (OE E) R.R (D.a g) • (FirstBlockBaseChange ρ f g⁻¹)ᵀ)

theorem Am_mul {Rv R : CompleteNoetherianLocalAlgebra E} {ρ : Rep m Rv.R} (f : Rv.R →ₐ[OE E] R.R) {H : Subgroup G}
    (h : IsHom H ρ) {g k : G} (hg : g ∈ H) (hk : k ∈ H) : FirstBlockBaseChange ρ f (g * k) = FirstBlockBaseChange ρ f g * FirstBlockBaseChange ρ f k := by
  rw [FirstBlockBaseChange, h g hg k hk, Units.val_mul, Matrix.map_mul]; rfl

theorem Am_inv {Rv R : CompleteNoetherianLocalAlgebra E} {ρ : Rep m Rv.R} (f : Rv.R →ₐ[OE E] R.R) {H : Subgroup G}
    (h : IsHom H ρ) {g : G} (hg : g ∈ H) : FirstBlockBaseChange ρ f g⁻¹ * FirstBlockBaseChange ρ f g = 1 ∧ FirstBlockBaseChange ρ f g * FirstBlockBaseChange ρ f g⁻¹ = 1 := by
  constructor
  · rw [← Am_mul f h (H.inv_mem hg) hg, inv_mul_cancel, FirstBlockBaseChange, rep_one h, Units.val_one]
    exact Matrix.map_one _ (map_zero f) (map_one f)
  · rw [← Am_mul f h hg (H.inv_mem hg), mul_inv_cancel, FirstBlockBaseChange, rep_one h, Units.val_one]
    exact Matrix.map_one _ (map_zero f) (map_one f)

theorem Am_one {Rv R : CompleteNoetherianLocalAlgebra E} {ρ : Rep m Rv.R} (f : Rv.R →ₐ[OE E] R.R) {H : Subgroup G}
    (h : IsHom H ρ) : FirstBlockBaseChange ρ f 1 = 1 := by
  rw [FirstBlockBaseChange, rep_one h, Units.val_one]; exact Matrix.map_one _ (map_zero f) (map_one f)

theorem mpm {R A : CompleteNoetherianLocalAlgebra E} (f : R.R →ₐ[OE E] A.R) {r : R.R} {n : ℕ}
    (h : r ∈ maximalIdeal R.R ^ n) : f r ∈ maximalIdeal A.R ^ n :=
  Ideal.le_comap_pow f n (Ideal.pow_right_mono (J := (maximalIdeal A.R).comap f)
    (fun _ => LocalLiftingRing.A.map_max f) n h)

end FramedDeformation.BlockMatrixRepresentation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.BlockRepresentationLift
open FramedDeformation.SymmetricFormMultiplier FramedDeformation.SimilitudeMultiplierSecondBlock FramedDeformation.BlockMatrixRepresentation FramedDeformation.UpperBlockHomomorphism FramedDeformation.RealPlaceDimensionSum
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem toL {D : GlobalLiftingData l E m} (hD : D.Ok) (P : D.T) {g : G} (hg : g ∈ loc D.F P.1) : g ∈ loc D.L P.1 :=
  Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, hD.split P.1 P.2 hg⟩

theorem gHom_sg (D : GlobalLiftingData l E m) (hD : D.Ok) (hp : D.pol) (P : D.T) {Rv R : CompleteNoetherianLocalAlgebra E} {ρ : Rep m Rv.R}
    (f : Rv.R →ₐ[OE E] R.R) (hρ : IsHom (loc D.L P.1) ρ) :
    IsBlockInducedHom D.pol D.L (loc D.F P.1) (fun g => algebraMap (OE E) R.R (D.a g)) (sg D ρ f) := by
  refine ⟨fun g hg k hk => ?_, ?_, fun g _ _ => ⟨Matrix.toBlocks_fromBlocks₁₂ _ _ _ _,
    Matrix.toBlocks_fromBlocks₂₁ _ _ _ _⟩, fun g hg hgL => absurd (hD.split P.1 P.2 hg) hgL,
    fun _ g hg => ?_⟩
  · have hgL := toL hD P hg
    have hkL := toL hD P hk
    rw [sg, sg, sg, Matrix.fromBlocks_multiply, Am_mul f hρ hgL hkL, mul_inv_rev,
      Am_mul f hρ ((loc D.L P.1).inv_mem hkL) ((loc D.L P.1).inv_mem hgL), Matrix.transpose_mul,
      a_mul D hD hp (Subgroup.mem_inf.1 hg).2 (Subgroup.mem_inf.1 hk).2, map_mul]
    simp [Matrix.mul_smul, smul_smul]
    rw [← map_mul, algebraMap_smul, mul_comm]
  · rw [sg, inv_one, Am_one f hρ, a_one D hD hp, map_one, one_smul, Matrix.transpose_one]
    exact Matrix.fromBlocks_one
  · have hgL := toL hD P hg
    obtain ⟨i1, i2⟩ := Am_inv f hρ hgL
    rw [sg, SplitSymmetricForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_smul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul,
      Matrix.transpose_zero, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.mul_smul,
      Matrix.smul_mul, i2, smul_zero]
    rw [← Matrix.transpose_mul, i2, Matrix.transpose_one]

end FramedDeformation.BlockRepresentationLift
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.BlockRepresentationContinuity
open FramedDeformation.SymmetricFormMultiplier FramedDeformation.SimilitudeMultiplierSecondBlock FramedDeformation.BlockMatrixRepresentation FramedDeformation.BlockRepresentationLift FramedDeformation.UpperBlockHomomorphism FramedDeformation.RealPlaceDimensionSum
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem one_symm {A : Type} [CommRing A] (i j : Fin m) :
    (1 : Matrix (Fin m) (Fin m) A) i j = (1 : Matrix (Fin m) (Fin m) A) j i := by
  by_cases h : i = j
  · rw [h]
  · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]

theorem one_inl_inl {A : Type} [CommRing A] (i j : Fin m) :
    (1 : BlockMatrix₃ m A) (Sum.inl i) (Sum.inl j) = (1 : Matrix (Fin m) (Fin m) A) i j := by
  simp [Matrix.one_apply]

theorem one_inr_inr {A : Type} [CommRing A] (i j : Fin m) :
    (1 : BlockMatrix₃ m A) (Sum.inr i) (Sum.inr j) = (1 : Matrix (Fin m) (Fin m) A) i j := by
  simp [Matrix.one_apply]

theorem exists_field_localLift_sub_one_mem_pow (D : GlobalLiftingData l E m) (hD : D.Ok) (hp : D.pol) (P : D.T) {ρb : Rep m (kl l)} {Rv R : CompleteNoetherianLocalAlgebra E}
    {ρ : Rep m Rv.R} (f : Rv.R →ₐ[OE E] R.R) (hρ : IsLift E (loc D.L P.1) ρb (maximalIdeal Rv.R) ρ)
    (K : ℕ) : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ loc D.F P.1, g ∈ Gal N → ∀ p q,
      (sg D ρ f g - 1) p q ∈ maximalIdeal R.R ^ K := by
  obtain ⟨U, hU, hc⟩ := hρ.cont K
  obtain ⟨N1, f1, h1⟩ := LocalLiftingRing.nhds_Gal hU
  have hε : (0 : ℝ) < ‖(l : Ql l)‖ ^ K :=
    pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) K
  obtain ⟨N2, f2, h2⟩ := hD.lift.cont _ hε
  refine ⟨N1 ⊔ N2, fd_sup f1 f2, fun g hg hgN p q => ?_⟩
  have hgN1 : g ∈ Gal N1 := Gal_sup_le_left hgN
  have hgN2 : g ∈ Gal N2 := Gal_sup_le_right hgN
  have hgL := toL hD P hg
  have hgF := (Subgroup.mem_inf.1 hg).2
  have hA : ∀ k ∈ loc D.L P.1, k ∈ Gal N1 → ∀ i j, (FirstBlockBaseChange ρ f k - 1) i j ∈ maximalIdeal R.R ^ K :=
    fun k hk hkN i j => by
      have := mpm f (hc k (h1 hkN) hk i j)
      rw [Matrix.sub_apply, map_sub] at this
      rw [Matrix.sub_apply, FirstBlockBaseChange, Matrix.map_apply]
      have e : f ((1 : Matrix (Fin m) (Fin m) Rv.R) i j) = (1 : Matrix (Fin m) (Fin m) R.R) i j := by
        by_cases h : i = j
        · subst h; simp
        · simp [Matrix.one_apply_ne h]
      rwa [e] at this
  have ha : algebraMap (OE E) R.R (D.a g) - 1 ∈ maximalIdeal R.R ^ K := by
    have := mult_sub_mem ((maximalIdeal R.R ^ K).comap (algebraMap (OE E) R.R)) hD.pos (D.R' g)
      (D.a g) (fun p q => alg_pow R K _ (h2 g hgF hgN2 p q)) (hD.lift.gh.orth hp g hgF)
    simpa using this
  have hB := hA g⁻¹ ((loc D.L P.1).inv_mem hgL) ((Gal N1).inv_mem hgN1)
  rcases p with i | i <;> rcases q with j | j
  · have := hA g hgL hgN1 i j
    rw [Matrix.sub_apply] at this
    rw [Matrix.sub_apply, one_inl_inl]
    simpa [sg] using this
  · simp [sg]
  · simp [sg]
  · have e1 : (sg D ρ f g - 1) (Sum.inr i) (Sum.inr j) = algebraMap (OE E) R.R (D.a g) *
        FirstBlockBaseChange ρ f g⁻¹ j i - (1 : Matrix (Fin m) (Fin m) R.R) j i := by
      rw [Matrix.sub_apply, one_inr_inr, one_symm i j]
      simp only [sg, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
    rw [e1, show algebraMap (OE E) R.R (D.a g) * FirstBlockBaseChange ρ f g⁻¹ j i - (1 : Matrix (Fin m) (Fin m) R.R) j i =
      (algebraMap (OE E) R.R (D.a g) - 1) * FirstBlockBaseChange ρ f g⁻¹ j i + (FirstBlockBaseChange ρ f g⁻¹ - 1) j i by
        rw [Matrix.sub_apply]; ring]
    exact add_mem (Ideal.mul_mem_right _ _ ha) (hB j i)

end FramedDeformation.BlockRepresentationContinuity
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.BlockRepresentationReduction
open FramedDeformation.SymmetricFormMultiplier FramedDeformation.SimilitudeMultiplierSecondBlock FramedDeformation.BlockMatrixRepresentation FramedDeformation.BlockRepresentationLift FramedDeformation.BlockRepresentationContinuity FramedDeformation.UpperBlockHomomorphism FramedDeformation.RealPlaceDimensionSum
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem sg_sub_algebraMap_mem_maximalIdeal (D : GlobalLiftingData l E m) (hD : D.Ok) (hp : D.pol) (P : D.T) {ρb : Rep m (kl l)} {Rv R : CompleteNoetherianLocalAlgebra E}
    {ρ : Rep m Rv.R} (f : Rv.R →ₐ[OE E] R.R) (hL1 : IsLift E (loc D.L P.1) ρb (maximalIdeal Rv.R) ρ)
    (hres : ∀ g ∈ loc D.L P.1, ∀ i j, (ρb g).val i j = rs E ((D.R' g).toBlocks₁₁ i j)) :
    ∀ g ∈ loc D.F P.1, ∀ p q, sg D ρ f g p q - algebraMap (OE E) R.R (D.R' g p q) ∈ maximalIdeal R.R := by
  have hin : ∀ k ∈ loc D.L P.1, ∀ i j, FirstBlockBaseChange ρ f k i j - algebraMap (OE E) R.R (D.R' k (Sum.inl i) (Sum.inl j))
      ∈ maximalIdeal R.R := by
    intro k hk i j
    obtain ⟨o, ho, hr⟩ := hL1.red k hk i j
    rw [hres k hk i j] at hr
    have h1 : algebraMap (OE E) R.R (o - D.R' k (Sum.inl i) (Sum.inl j)) ∈ maximalIdeal R.R :=
      R.lam _ (LocalLiftingRing.residue_eq_zero_iff_norm_lt_one₃.1 (by rw [map_sub]; exact sub_eq_zero.2 hr))
    have h2 := LocalLiftingRing.A.map_max f ho
    have e : FirstBlockBaseChange ρ f k i j - algebraMap (OE E) R.R (D.R' k (Sum.inl i) (Sum.inl j)) =
        f ((ρ k).val i j - algebraMap (OE E) Rv.R o) + algebraMap (OE E) R.R (o - D.R' k (Sum.inl i) (Sum.inl j)) := by
      rw [map_sub, map_sub, AlgHom.commutes, FirstBlockBaseChange, Matrix.map_apply]; ring
    rw [e]; exact add_mem h2 h1
  intro g hg p q
  have hgL := toL hD P hg
  have hgF := (Subgroup.mem_inf.1 hg).2
  have ev := hD.lift.gh.ev g hgF (hD.split P.1 P.2 hg)
  rcases p with i | i <;> rcases q with j | j
  · simpa [sg] using hin g hgL i j
  · have : D.R' g (Sum.inl i) (Sum.inr j) = 0 := congrFun (congrFun ev.1 i) j
    simp [sg, this]
  · have : D.R' g (Sum.inr i) (Sum.inl j) = 0 := congrFun (congrFun ev.2 i) j
    simp [sg, this]
  · have h22 := b22 (D.R' g) (D.a g) (D.R' g⁻¹).toBlocks₁₁ ev.1 ev.2
      (upperLeftBlock_mul_inv hD.lift.gh hgF (hD.split P.1 P.2 hg)).2 (hD.lift.gh.orth hp g hgF)
    have : D.R' g (Sum.inr i) (Sum.inr j) = D.a g * D.R' g⁻¹ (Sum.inl j) (Sum.inl i) :=
      congrFun (congrFun h22 i) j
    rw [show sg D ρ f g (Sum.inr i) (Sum.inr j) = algebraMap (OE E) R.R (D.a g) * FirstBlockBaseChange ρ f g⁻¹ j i by
      simp only [sg, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul],
      this, map_mul, ← mul_sub]
    exact Ideal.mul_mem_left _ _ (hin g⁻¹ ((loc D.L P.1).inv_mem hgL) j i)


theorem map_sg_eq_rho (D : GlobalLiftingData l E m) (hD : D.Ok) (hp : D.pol) (P : D.T) {Rv R : CompleteNoetherianLocalAlgebra E} {ρ : Rep m Rv.R}
    (f : Rv.R →ₐ[OE E] R.R) (Φ : R.R →ₐ[OE E] D.R₀.R) (fv : Rv.R →ₐ[OE E] D.R₀.R) (hΦ : Φ.comp f = fv)
    (hcomp : ∀ g ∈ loc D.L P.1, (ρ g).val.map fv = (D.ρ (Sum.inl P) g).toBlocks₁₁) :
    ∀ g ∈ loc D.F P.1, (sg D ρ f g).map Φ = D.ρ (Sum.inl P) g := by
  intro g hg
  have hgL := toL hD P hg
  have hr := (hD.locR.1 (Sum.inl P)).gh
  have hgL' := hD.split P.1 P.2 hg
  have ev := hr.ev g hg hgL'
  have hA : ∀ k ∈ loc D.L P.1, (FirstBlockBaseChange ρ f k).map Φ = (D.ρ (Sum.inl P) k).toBlocks₁₁ := fun k hk => by
    rw [FirstBlockBaseChange, Matrix.map_map, ← hcomp k hk, ← hΦ]; rfl
  have h22 := b22 (D.ρ (Sum.inl P) g) (algebraMap (OE E) D.R₀.R (D.a g))
    (D.ρ (Sum.inl P) g⁻¹).toBlocks₁₁ ev.1 ev.2 (upperLeftBlock_mul_inv hr hg hgL').2 (hr.orth hp g hg)
  rw [← Matrix.fromBlocks_toBlocks (D.ρ (Sum.inl P) g), ev.1, ev.2, h22, sg, Matrix.fromBlocks_map,
    hA g hgL, ← hA g⁻¹ ((loc D.L P.1).inv_mem hgL)]
  congr 1
  · exact Matrix.map_zero _ (map_zero Φ)
  · exact Matrix.map_zero _ (map_zero Φ)
  · ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, map_mul,
      AlgHom.commutes]

theorem finitePlaceLift_holds : FramedDeformation.RealPlaceSurjectivity.T.LiftP := by
  intro l _ E m D P ρb Rv ρ fv R f Φ hD hp hL hΦ
  exact ⟨sg D ρ f, ⟨gHom_sg D hD hp P f hL.univ.1.hom, fun K => exists_field_localLift_sub_one_mem_pow D hD hp P f hL.univ.1 K,
    sg_sub_algebraMap_mem_maximalIdeal D hD hp P f hL.univ.1 hL.res⟩, map_sg_eq_rho D hD hp P f Φ fv hΦ hL.comp⟩

end FramedDeformation.BlockRepresentationReduction
end
end
