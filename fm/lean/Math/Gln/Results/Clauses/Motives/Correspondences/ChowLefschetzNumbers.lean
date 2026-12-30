import Gln.Results.Clauses.Motives.TraceMap.Specialisation
import Gln.Results.Clauses.Motives.ChowCorrespondences.ModelOverTrait

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties ReciprocityAllWeights.EtaleCohomologyOfVarieties.GoodReductionPurity IsLocalRing
open UnitarySimilitudeShimura (Sp spectrumMap₂ bc bcMap)
open CharactersWithLocalConditions (Qb)
open EtaleCohomologyTheory.Van (gs gη)

namespace MainClauses.ArithmeticGeometry.Chow

attribute [local irreducible] EtaleCohomologyTheory.W gysin trace Cycle.trace

namespace LefschetzNumbers

open Special Count

variable (ℓ : ℕ) [Fact ℓ.Prime] {K κ : Type} [Field K] [Field κ] {d : ℕ} {P O X X' S Z ZO ZS : Scheme.{0}}

def Moves (m : Space K d ⟶ P) (m' : Space κ d ⟶ P) (t : X ⟶ Sp K) {t' : S ⟶ Sp κ} (C : Cycle d t') (u : X ⟶ O) (s : S ⟶ O) : Prop :=
  ∀ y : H ℓ O (2 * d), Specialises ℓ m m' (2 * d) (traceOf ℓ d t (pull u (2 * d) y)) (cycleTraceOf ℓ C (pull s (2 * d) y))

def Same (f g : X ⟶ O) : Prop := ∀ i (x : H ℓ O i), pull f i x = pull g i x

def CycleNumber {f : S ⟶ Sp κ} {z : ZS ⟶ Sp κ} (C : Cycle d f) (C' : Cycle d z) (a b : ZS ⟶ S) (N : ℚ_[ℓ]) : Prop :=
  ∀ (ω : H ℓ (Space κ d) (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (D : Dual d (ω ∘ₗ C.trace ℓ)), ω (C'.trace ℓ (D.diag a b)) = N

def Number (d : ℕ) (f : X ⟶ Sp K) (z : Z ⟶ Sp K) (a b : Z ⟶ X) (N : ℚ_[ℓ]) : Prop :=
  ∀ (ω : H ℓ (Space K d) (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (D : Dual d (ω ∘ₗ trace ℓ d f)), ω (trace ℓ d z (D.diag a b)) = N

variable {ℓ}

theorem number (c : St_cup ℓ) {m : Space K d ⟶ P} {m' : Space κ d ⟶ P} (hm : Acyclic ℓ m (2 * d) ∧ Acyclic ℓ m' (2 * d)) {u : X ⟶ O} {s : S ⟶ O}
    (hu : ∀ i, Acyclic ℓ u i) (hs : ∀ i, Acyclic ℓ s i) {u' : Z ⟶ ZO} {s' : ZS ⟶ ZO} {a b : Z ⟶ X} {a' b' : ZS ⟶ S} {A B : ZO ⟶ O}
    (ha : u' ≫ A = a ≫ u) (hb : u' ≫ B = b ≫ u) (ha' : s' ≫ A = a' ≫ s) (hb' : s' ≫ B = b' ≫ s) {γ : X ⟶ X} {Φ : O ⟶ O} {F : S ⟶ S} (hγ : u ≫ Φ = γ ≫ u)
    (hF : Same ℓ (s ≫ Φ) (F ≫ s)) {f : X ⟶ Sp K} {z : Z ⟶ Sp K} {f' : S ⟶ Sp κ} {z' : ZS ⟶ Sp κ} {C : Cycle d f'} {C' : Cycle d z'}
    (ht : Moves ℓ m m' f C u s) (hτ : Moves ℓ m m' z C' u' s') {N : ℚ_[ℓ]} (hN : CycleNumber ℓ C C' (a' ≫ F) b' N) : Number ℓ d f z (a ≫ γ) b N := by
  obtain ⟨θ, hθ⟩ := exists_compare (p₁ := pull (ℓ := ℓ) m (2 * d)) (p₂ := pull (ℓ := ℓ) m' (2 * d)) True fun _ => hm
  exact fun ω D => assemble c hu hs (hθ trivial).1 ha hb ha' hb' hγ hF (fun y => (hθ trivial).2 _ _ (ht y)) (fun y => (hθ trivial).2 _ _ (hτ y)) hN D

theorem Moves.iso (natural : St_natural) {m : Space Qb d ⟶ P} {m' : Space κ d ⟶ P} {t : X ⟶ Sp Qb} {t' : S ⟶ Sp κ} {C : Cycle d t'} {u : X ⟶ O} {s : S ⟶ O}
    (h : Moves ℓ m m' t C u s) {z : X' ⟶ Sp Qb} (γ : X' ≅ X) (e : γ.hom ≫ t = z) (pure : IsPure d z) : Moves ℓ m m' z C (γ.hom ≫ u) s := by
  intro y
  have key : traceOf ℓ d z (pull (γ.hom ≫ u) (2 * d) y) = traceOf ℓ d t (pull u (2 * d) y) :=
    (congrArg (traceOf ℓ d z) (pull_pull _ _ _ _).symm).trans (natural_iso natural ℓ γ e pure _)
  rw [key]
  exact h y

theorem cycleNumber (core : St_core) [IsAlgClosed κ] {f : S ⟶ Sp κ} (h : IsVariety d f) (a b : ZS ⟶ S) {z : ZS ⟶ Sp κ}
    (ha : a ≫ f = z) (hb : b ≫ f = z) (C : Cycle d f) (C' : Cycle d z) : ∃ r : ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : κ) ≠ 0 → CycleNumber ℓ C C' a b r :=
  core_of core h a b ha hb C C'

theorem moves (cup : Cup) (sheets : SheetsOfFiniteMap) (generic : All Generic) (prime : St_prime) {R' : Type} [CommRing R'] [Algebra R' K] [hO : EtaleCohomologyTheory.Trait R' K]
    {mη : Space K d ⟶ Space R' d} (hη : IsChange (algebraMap R' K) mη) {ms : Space (ResidueField R') d ⟶ Space R' d} (hs : IsChange (residue R') ms)
    {ϖ : R'} (hϖ : residue R' ϖ = 0) (h0 : ϖ ≠ 0)
    {R : Type} [CommRing R] [IsLocalRing R] {ψ : R →+* R'} (loc : IsLocalHom ψ) {Y Z Zη Zs : Scheme.{0}} {φ : Y ⟶ Space R d} (fin : IsFinite φ)
    (proj : IsProjective (φ ≫ Space.π R d)) {t : Z ⟶ Sp R'} {tη : Zη ⟶ Sp K} {ts : Zs ⟶ Sp (ResidueField R')} {g : Z ⟶ Y} {gη : Zη ⟶ Z} {gs : Zs ⟶ Z}
    (s : IsPullback g t (φ ≫ Space.π R d) (spectrumMap₂ ψ)) (sη : IsPullback gη tη t (spectrumMap₂ (algebraMap R' K))) (ss : IsPullback gs ts t (spectrumMap₂ (residue R')))
    (V : (Space R d).Opens) (e : Etale (φ ∣_ V)) (ne : ∃ p ∈ V, Space.π R d p = closedPoint R) {g' : Zη ⟶ Y} (hg : gη ≫ g = g')
    (dense : Dense (((g' ≫ φ) ⁻¹ᵁ V : Zη.Opens) : Set Zη)) :
    ∃ C : Cycle d ts, ∀ (ℓ : ℕ) [Fact ℓ.Prime], IsUnit (ℓ : R') → Moves ℓ mη ms tη C gη gs :=
  (core hη hs cup sheets generic prime hϖ h0 loc fin proj s sη ss V e ne hg dense :)

variable {k : CharactersWithLocalConditions.Fld} {w : HeightOneSpectrum (𝓞 k)}

theorem spread (cup : Cup) (sheets : SheetsOfFiniteMap) (generic : All Generic) (prime : St_prime)
    (v : UnitarySimilitudeShimura.Over k w) {mη : Space Qb d ⟶ Space (UnitarySimilitudeShimura.ClosureValuationRing v.P) d} (hη : IsChange (algebraMap (UnitarySimilitudeShimura.ClosureValuationRing v.P) Qb) mη)
    {ms : Space (UnitarySimilitudeShimura.primeResidueField v.P) d ⟶ Space (UnitarySimilitudeShimura.ClosureValuationRing v.P) d} (hs : IsChange (residue (UnitarySimilitudeShimura.ClosureValuationRing v.P)) ms) {g : Z ⟶ Sp (UnitarySimilitudeShimura.LocalizedIntegers w)} (h : Spread d g) :
    ∃ C : Cycle d (pullback.snd g (spectrumMap₂ v.toRes)), ∀ (ℓ : ℕ) [Fact ℓ.Prime], IsUnit (ℓ : UnitarySimilitudeShimura.ClosureValuationRing v.P) →
      Moves ℓ mη ms (pullback.snd g (spectrumMap₂ (UnitarySimilitudeShimura.LocalizedIntegers.toQ w))) C (gη v g) (gs v g) := by
  obtain ⟨proj, φ, V, rfl, fin, e, ne, dense⟩ := h
  obtain ⟨ϖ, hϖ, h0⟩ := exists_mem v
  exact (moves cup sheets generic prime (hO := EtaleCohomologyTheory.Van.trait_OP v.P) hη hs hϖ h0 (ψ := v.toO) (Localization.isLocalHom_localRingHom _ _ _ _) fin proj
    (IsPullback.of_hasPullback (φ ≫ Space.π _ d) (spectrumMap₂ v.toO)) (EtaleCohomologyTheory.Van.sqη v _) (EtaleCohomologyTheory.Van.sqs v _) V e ne (EtaleCohomologyTheory.Van.gη_fst v _) dense :)

set_option maxHeartbeats 800000 in
theorem sum_eq (duality : St_duality) {f : X ⟶ Spec (.of k)} (h : IsVariety d f) (c : Correspondence d f) (g : Gal(Qb/k)) (r : ℕ) {N : ℚ_[ℓ]}
    (hN : Number (X := bc f (algebraMap k Qb)) (Z := bc c.g (algebraMap k Qb)) ℓ d (pullback.snd _ _) (pullback.snd _ _)
      (bcMap (algebraMap k Qb) c.a c.ha ≫ UnitarySimilitudeShimura.galMap f (algebraMap k Qb) (((up g)⁻¹ ^ r : CharactersWithLocalConditions.G) : Qb →+* Qb)) (bcMap (algebraMap k Qb) c.b c.hb) N) :
    ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i * LinearMap.trace ℚ_[ℓ] _ (c.act ℓ i * Projector.galois f ℓ i g⁻¹ ^ r) = N := by
  obtain ⟨ω, D, hD⟩ := lefschetz duality h c ℓ g
  exact (hD r).trans (hN ω D)

end LefschetzNumbers

set_option maxHeartbeats 800000 in
open LefschetzNumbers Special Count in
theorem st_count' (cup : Cup) (sheets : SheetsOfFiniteMap) (natural : St_natural) (duality : St_duality) (gen' : All Generic) (prime : St_prime) (core' : St_core) : St_count := by
  intro k _ X f d h c w g model frob
  obtain ⟨Y, Z, f₀, g₀, p, q, a, b, h₀, sf, sg, hp, hq, ha, hb, sa, sb⟩ := model
  obtain ⟨v, frob, away'⟩ := exists_prime frob
  have : IsAlgClosed (UnitarySimilitudeShimura.primeResidueField v.P) := (EtaleCohomologyTheory.Van.trait_OP v.P).cl'
  obtain ⟨mη, hη⟩ : ∃ m : Space Qb d ⟶ Space (UnitarySimilitudeShimura.ClosureValuationRing v.P) d, IsChange (algebraMap (UnitarySimilitudeShimura.ClosureValuationRing v.P) Qb) m := Space.exists_isPullback _ d
  obtain ⟨ms, hs⟩ : ∃ m : Space (UnitarySimilitudeShimura.primeResidueField v.P) d ⟶ Space (UnitarySimilitudeShimura.ClosureValuationRing v.P) d, IsChange (residue (UnitarySimilitudeShimura.ClosureValuationRing v.P)) m := Space.exists_isPullback _ d
  obtain ⟨C, hC⟩ := spread cup sheets gen' prime v hη hs sf
  obtain ⟨C', hC'⟩ := spread cup sheets gen' prime v hη hs sg
  choose Φ F gen base spe using frobenius v f₀ frob
  choose N hN using fun r => cycleNumber core' (h₀.baseChange (IsPullback.of_hasPullback f₀ (spectrumMap₂ v.toRes))) (bcMap v.toRes a ha ≫ F r) (bcMap v.toRes b hb)
    ((Category.assoc _ _ _).trans ((whisker_eq _ (base r)).trans (EtaleCohomologyTheory.Van.bcMap_snd _ _ _))) (EtaleCohomologyTheory.Van.bcMap_snd _ _ _) C C'
  refine ⟨N, fun ℓ _ away r => sum_eq duality h c g r ?_⟩
  have hl := away' ℓ away
  have unit := EtaleCohomologyTheory.Van.unit_O v hl
  have h₁ (i) : Acyclic ℓ (generic v hp) i := generic_bijective v hp (cup ℓ) h₀ hl i
  have h₂ (i) : Acyclic ℓ (gs v f₀) i := bijective_rat (cup ℓ) fun _ => EtaleCohomologyTheory.Van.bij_s v h₀.sp hl i
  have h₃ : Same ℓ (gs v f₀ ≫ Φ r) (F r ≫ gs v f₀) := spe r ℓ (cup ℓ)
  exact number (cup ℓ) (acyclic (hO := EtaleCohomologyTheory.Van.trait_OP v.P) hη hs cup ℓ unit) h₁ h₂ (generic_map v hp hq c.ha ha sa) (generic_map v hp hq c.hb hb sb)
    (EtaleCohomologyTheory.Van.isPullback_gs_bcMap v a ha).w (EtaleCohomologyTheory.Van.isPullback_gs_bcMap v b hb).w (generic_gal v hp (pow_mem (inv_mem (up_mem g)) r) (gen r)) h₃
    ((hC ℓ unit).iso natural (UnitarySimilitudeShimura.ShimuraTowerCohomology.isoGen hp) (UnitarySimilitudeShimura.ShimuraTowerCohomology.isPullback_geometricGenericFibre hp).isoPullback_hom_snd
      (isPure_variety (h.baseChange (IsPullback.of_hasPullback f (spectrumMap₂ (algebraMap k Qb))))))
    ((hC' ℓ unit).iso natural (UnitarySimilitudeShimura.ShimuraTowerCohomology.isoGen hq) (UnitarySimilitudeShimura.ShimuraTowerCohomology.isPullback_geometricGenericFibre hq).isoPullback_hom_snd (((sheets k d c.Z).2 c.g c.pure).2.2.2 Qb (algebraMap k Qb)))
    (hN r ℓ (EtaleCohomologyTheory.Frob.l_ne v hl))

end MainClauses.ArithmeticGeometry.Chow
