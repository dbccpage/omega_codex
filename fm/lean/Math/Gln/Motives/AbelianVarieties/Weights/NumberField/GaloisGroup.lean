import Gln.Motives.AbelianVarieties.Weights.NumberField.Places

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Weights.Field
open Weights.Statement NumberField Filter
open scoped Pointwise

section Profinite
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem smul_algebraMap_integers (g : Gal(L/K)) (x : 𝓞 K) : g • algebraMap _ (𝓞 L) x = algebraMap _ _ x :=
  RingOfIntegers.ext (g.commutes (x : K))

local instance discreteIntegers : TopologicalSpace (𝓞 L) := ⊥
local instance discreteIntegers' : DiscreteTopology (𝓞 L) := ⟨rfl⟩

local instance smulComm_integers : SMulCommClass Gal(L/K) (𝓞 K) (𝓞 L) :=
  ⟨fun g x y => by rw [Algebra.smul_def, Algebra.smul_def, smul_mul', smul_algebraMap_integers]⟩

variable [IsGalois K L]

local instance continuousSMul_integers : ContinuousSMul Gal(L/K) (𝓞 L) := by
  refine continuousSMul_iff_stabilizer_isOpen.2 fun x => ?_
  convert stabilizer_isOpen_of_isIntegral (K := K) (x : L) using 1
  ext g
  exact RingOfIntegers.ext_iff

local instance invariant_integers : Algebra.IsInvariant (𝓞 K) (𝓞 L) Gal(L/K) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (x : L)).2
    fun g => RingOfIntegers.ext_iff.1 (hx g)
  have : IsIntegral ℤ y := IsIntegral.tower_bot (algebraMap K L).injective (hy ▸ x.isIntegral_coe)
  exact ⟨⟨y, this⟩, RingOfIntegers.ext hy⟩

theorem exists_smul_mem_iff (v : Ideal (𝓞 K)) (P P' : Ideal (𝓞 L)) [P.IsPrime] [P'.IsPrime] (h : P.LiesOver v)
    (h' : P'.LiesOver v) : ∃ g : Gal(L/K), ∀ x, g • x ∈ P' ↔ x ∈ P := by
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (A := 𝓞 K) (G := Gal(L/K)) P P' (h.1.symm.trans h'.1)
  exact ⟨g, fun x => by rw [hg, Ideal.smul_mem_pointwise_smul_iff]⟩

theorem exists_frobenius_of_liesOver [NumberField K] (v : Place K) (P : Ideal (𝓞 L)) [P.IsPrime]
    [P.LiesOver v.asIdeal] : ∃ σ : Gal(L/K), ∀ x, σ • x - x ^ ResidueFieldSize v ∈ P := by
  have : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P v.asIdeal
  let _ := Ideal.Quotient.field v.asIdeal
  let _ := Ideal.Quotient.field P
  have := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  obtain ⟨σ, hσ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Gal(L/K)) v.asIdeal P
    (FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 K ⧸ v.asIdeal) (𝓞 L ⧸ P))
  refine ⟨σ, fun x => Ideal.Quotient.eq.1 ?_⟩
  rw [map_pow, norm_eq_card_residueField, Nat.card_eq_fintype_card]
  exact congr($hσ (Ideal.Quotient.mk P x))
end Profinite

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]

local notation "Qbar" => AlgebraicClosure ℚ

theorem liesOver_iff {L : Type} [Field L] [Algebra ℚ L] (v : Place ℚ) (P : Ideal (𝓞 L)) [P.IsPrime] :
    P.LiesOver v.asIdeal ↔ (below v : 𝓞 L) ∈ P := by
  refine ⟨fun h => by simpa using h.1.le (below_mem v), fun h => ⟨?_⟩⟩
  exact congr($(below_rat_injective (below_placeOf (algebraMap (𝓞 ℚ) (𝓞 L)) P (below_prime v) h)).asIdeal).symm

theorem isFrobeniusAt_rat (v : Place ℚ) (σ : NumberFieldGaloisGroup ℚ) : IsFrobeniusAt v σ ↔ IsFrobenius (below v) σ :=
  exists_congr fun P => and_congr_right fun _ => and_congr (liesOver_iff v P) (by rw [placeNorm_rat_eq_below])

theorem isInertiaAt_rat (v : Place ℚ) (σ : NumberFieldGaloisGroup ℚ) : IsInertiaAt v σ ↔ IsInertia (below v) σ :=
  exists_congr fun P => and_congr_right fun _ => and_congr (liesOver_iff v P) Iff.rfl

theorem exists_isFrobeniusAt (v : Place K) : ∃ σ, IsFrobeniusAt v σ := by
  obtain ⟨⟨P, hP, h⟩⟩ := v.asIdeal.nonempty_primesOver (S := 𝓞 (AlgebraicClosure K))
  obtain ⟨σ, hσ⟩ := exists_frobenius_of_liesOver v P
  exact ⟨σ, P, hP, h, hσ⟩

theorem exists_isFrobenius {p : ℕ} (hp : p.Prime) : ∃ σ, IsFrobenius p σ := by
  obtain ⟨v, rfl⟩ := exists_below ℚ hp
  exact (exists_isFrobeniusAt v).imp fun σ => (isFrobeniusAt_rat v σ).1

theorem conj_aux {p n : ℕ} {σ : AbsoluteGaloisGroupOfRationals} (h : ∃ P : Ideal (𝓞 Qbar), P.IsPrime ∧ ↑p ∈ P ∧ ∀ x, σ • x - x ^ n ∈ P)
    (g : AbsoluteGaloisGroupOfRationals) : ∃ P : Ideal (𝓞 Qbar), P.IsPrime ∧ ↑p ∈ P ∧ ∀ x, (g * σ * g⁻¹) • x - x ^ n ∈ P := by
  obtain ⟨P, hP, hp, h⟩ := h
  refine ⟨P.comap (MulSemiringAction.toRingHom AbsoluteGaloisGroupOfRationals _ g⁻¹), inferInstance, ?_, fun x => ?_⟩
  · rwa [Ideal.mem_comap, map_natCast]
  · simpa [mul_smul, smul_sub] using h (g⁻¹ • x)

theorem isFrobenius_conj {p : ℕ} {σ : AbsoluteGaloisGroupOfRationals} (h : IsFrobenius p σ) (g : AbsoluteGaloisGroupOfRationals) : IsFrobenius p (g * σ * g⁻¹) :=
  conj_aux h g

theorem isInertia_conj {p : ℕ} {σ : AbsoluteGaloisGroupOfRationals} (h : IsInertia p σ) (g : AbsoluteGaloisGroupOfRationals) : IsInertia p (g * σ * g⁻¹) := by
  have := conj_aux (p := p) (n := 1) (σ := σ)
  simp only [pow_one] at this
  exact this h g

theorem unity_eq_of_sub_mem {S : Type} [CommRing S] [IsDomain S] {P : Ideal S} {x y : S} {m : ℕ}
    (hx : x ^ m = 1) (hy : y ^ m = 1) (hm : (m : S) ∉ P) (h : x - y ∈ P) : x = y := by
  have h1 := geom_sum₂_mul x y m
  rw [hx, hy, sub_self, mul_eq_zero, sub_eq_zero] at h1
  refine h1.resolve_left fun h1 => hm ?_
  have m0 : m ≠ 0 := by rintro rfl; simp at hm
  have h2 := congr(Ideal.Quotient.mk P $h1)
  simp only [map_sum, map_mul, map_pow, Ideal.Quotient.eq.2 h, geom_sum₂_self, map_zero] at h2
  rw [(((IsUnit.of_pow_eq_one hy m0).map _).pow _).mul_left_eq_zero] at h2
  exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using h2)

theorem cyclotomic_toZModPow_eq {L : Type} [Field L] [CharZero L] [IsAlgClosed L] (σ : L ≃+* L) {n e : ℕ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ (ℓ ^ n)) (h : σ ζ = ζ ^ e) : (cyclotomicCharacter L ℓ σ).val.toZModPow n = e := by
  have h3 := cyclotomicCharacter.spec ℓ σ ζ hζ.1
  have h4 := ((hζ.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq).1 (h3.symm.trans h)
  rw [← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff] at h4
  simpa using h4

theorem χ_eq {v : Place K} {σ : NumberFieldGaloisGroup K} (hv : below v ≠ ℓ) {P : Ideal (𝓞 (AlgebraicClosure K))} (hP : P.IsPrime)
    (hl : P.LiesOver v.asIdeal) {e : ℕ} (h : ∀ x, σ • x - x ^ e ∈ P) : χ ℓ σ = e := by
  suffices (cyclotomicCharacter _ ℓ σ.toRingEquiv).val = e by rw [χ, this, PadicInt.coe_natCast]
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) (ℓ ^ n)
  let z : 𝓞 (AlgebraicClosure K) := ⟨ζ, hζ.isIntegral (NeZero.pos _)⟩
  have hz : z ^ ℓ ^ n = 1 := RingOfIntegers.ext hζ.1
  have hn : ((ℓ ^ n : ℕ) : 𝓞 (AlgebraicClosure K)) ∉ P := fun hn =>
    hv ((natCast_mem_iff Fact.out v).1 (by rw [hl.1]; simpa using hP.mem_of_pow_mem n (by simpa using hn)))
  rw [map_natCast]
  exact cyclotomic_toZModPow_eq _ hζ (RingOfIntegers.ext_iff.1 (unity_eq_of_sub_mem
    (by rw [← smul_pow', hz, smul_one]) (by rw [pow_right_comm, hz, one_pow]) hn (h z)))

theorem χ_frobeniusAt {v : Place K} {σ : NumberFieldGaloisGroup K} (hv : below v ≠ ℓ) (h : IsFrobeniusAt v σ) : χ ℓ σ = ResidueFieldSize v := by
  obtain ⟨P, hP, hl, h⟩ := h
  exact χ_eq hv hP hl h

theorem χ_inertiaAt {v : Place K} {σ : NumberFieldGaloisGroup K} (hv : below v ≠ ℓ) (h : IsInertiaAt v σ) : χ ℓ σ = 1 := by
  obtain ⟨P, hP, hl, h⟩ := h
  simpa using χ_eq (e := 1) hv hP hl (by simpa using h)

variable (K) in
@[irreducible] def closureEquiv : AlgebraicClosure K ≃+* Qbar :=
  (IsAlgClosure.equivOfAlgebraic ℚ K (AlgebraicClosure K) Qbar).toRingEquiv

def toQ (K : Type) [Field K] [NumberField K] : NumberFieldGaloisGroup K →* AbsoluteGaloisGroupOfRationals :=
  MonoidHom.mk' (fun σ => AlgEquiv.ofRingEquiv
    (f := ((closureEquiv K).symm.trans σ.toRingEquiv).trans (closureEquiv K)) fun x => by simp)
    fun σ τ => by ext x; simp

theorem toQ_apply (σ : NumberFieldGaloisGroup K) (x) : toQ K σ (closureEquiv K x) = closureEquiv K (σ x) := by simp [toQ]

attribute [irreducible] toQ

variable (K) in
def embed : K →+* Qbar := (closureEquiv K).toRingHom.comp (algebraMap _ _)

theorem toQ_injective : Function.Injective (toQ K) := fun σ τ h =>
  AlgEquiv.ext fun x => (closureEquiv K).injective (by rw [← toQ_apply, ← toQ_apply, h])

theorem mem_range_toQ {τ : AbsoluteGaloisGroupOfRationals} : τ ∈ (toQ K).range ↔ ∀ x, τ (embed K x) = embed K x := by
  constructor
  · rintro ⟨σ, rfl⟩ x
    exact (toQ_apply σ _).trans (congrArg _ (σ.commutes x))
  · intro h
    refine ⟨AlgEquiv.ofRingEquiv (f := ((closureEquiv K).trans τ.toRingEquiv).trans (closureEquiv K).symm)
      fun x => (closureEquiv K).symm_apply_eq.2 (h x), AlgEquiv.ext fun x => ?_⟩
    obtain ⟨x, rfl⟩ := (closureEquiv K).surjective x
    simp [toQ_apply]

theorem isOpen_fixing {F L : Type} [Field F] [Field L] [CharZero L] [Algebra F L] [Algebra.IsIntegral F L]
    (f : K →+* L) : IsOpen {σ : Gal(L/F) | ∀ x, σ (f x) = f x} := by
  let b := Module.finBasis ℚ K
  convert isOpen_iInter_of_finite fun i => stabilizer_isOpen_of_isIntegral (K := F) (f (b i))
  ext σ
  refine ⟨fun h => Set.mem_iInter.2 fun i => h _, fun h => ?_⟩
  have := b.ext (f₁ := (σ.toRingEquiv.toRingHom.comp f).toRatAlgHom.toLinearMap) (f₂ := f.toRatAlgHom.toLinearMap)
    fun i => Set.mem_iInter.1 h i
  exact LinearMap.ext_iff.1 this

theorem isOpen_range_toQ : IsOpen ((toQ K).range : Set AbsoluteGaloisGroupOfRationals) := by
  convert isOpen_fixing (F := ℚ) (embed K)
  exact Set.ext fun _ => mem_range_toQ

theorem continuous_toQ : Continuous (toQ K) := by
  refine continuous_of_continuousAt_one _ fun s hs => ?_
  rw [map_one] at hs
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff _ _ s).1 hs
  have : NumberField E := {}
  refine mem_map.2 (mem_of_superset ((isOpen_fixing (F := K)
    ((closureEquiv K).symm.toRingHom.comp (algebraMap E Qbar))).mem_nhds fun _ => rfl) fun σ h => hE fun x => ?_)
  have h1 := toQ_apply σ ((closureEquiv K).symm x)
  have h2 : σ ((closureEquiv K).symm x) = (closureEquiv K).symm x := h x
  rwa [h2, RingEquiv.apply_symm_apply] at h1

variable (K) in
theorem isOpenEmbedding_toQ : Topology.IsOpenEmbedding (toQ K) :=
  ⟨(continuous_toQ.isClosedEmbedding toQ_injective).isEmbedding, isOpen_range_toQ⟩

instance finiteIndex_toQ : (toQ K).range.FiniteIndex :=
  have := Subgroup.quotient_finite_of_isOpen _ (isOpen_range_toQ (K := K))
  Subgroup.finiteIndex_of_finite_quotient

theorem χ_toQ (σ : NumberFieldGaloisGroup K) : χ ℓ (toQ K σ) = χ ℓ σ := by
  refine congrArg ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) (PadicInt.ext_of_toZModPow.1 fun n => ?_)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) (ℓ ^ n)
  refine (cyclotomic_toZModPow_eq _ (hζ.map_of_injective (closureEquiv K).injective) ?_).trans (ZMod.natCast_zmod_val _)
  rw [← map_pow, ← cyclotomicCharacter.spec ℓ σ.toRingEquiv ζ hζ.1]
  exact toQ_apply σ ζ

variable (K) in
def intEquiv : 𝓞 (AlgebraicClosure K) ≃+* 𝓞 Qbar := RingOfIntegers.mapRingEquiv (closureEquiv K)

theorem toQ_smul (σ : NumberFieldGaloisGroup K) (x) : toQ K σ • intEquiv K x = intEquiv K (σ • x) :=
  RingOfIntegers.ext (toQ_apply σ (x : AlgebraicClosure K))

variable (K) in
def intEmbed (g : AbsoluteGaloisGroupOfRationals) : 𝓞 K →+* 𝓞 Qbar :=
  (MulSemiringAction.toRingHom AbsoluteGaloisGroupOfRationals _ g).comp ((intEquiv K).toRingHom.comp (algebraMap _ _))

theorem intEmbed_apply (g : AbsoluteGaloisGroupOfRationals) (x) : intEmbed K g x = g • intEquiv K (algebraMap _ _ x) := rfl

theorem intEmbed_mul (g : AbsoluteGaloisGroupOfRationals) (σ : NumberFieldGaloisGroup K) : intEmbed K (g * toQ K σ) = intEmbed K g :=
  RingHom.ext fun x => by rw [intEmbed_apply, intEmbed_apply, mul_smul, toQ_smul, smul_algebraMap_integers]

theorem up_aux {v : Place K} {σ : NumberFieldGaloisGroup K} {n : ℕ}
    (h : ∃ P : Ideal (𝓞 (AlgebraicClosure K)), P.IsPrime ∧ P.LiesOver v.asIdeal ∧ ∀ x, σ • x - x ^ n ∈ P) :
    ∃ P : Ideal (𝓞 Qbar), P.IsPrime ∧ ↑(below v) ∈ P ∧ ∀ x, toQ K σ • x - x ^ n ∈ P := by
  obtain ⟨P, hP, hl, h⟩ := h
  refine ⟨P.comap (intEquiv K).symm, inferInstance,
    Ideal.mem_comap.2 (by simpa using hl.1.le (below_mem v)), fun x => ?_⟩
  obtain ⟨x, rfl⟩ := (intEquiv K).surjective x
  rw [toQ_smul, ← map_pow, ← map_sub, Ideal.mem_comap, RingEquiv.symm_apply_apply]
  exact h x

theorem isInertia_toQ {v : Place K} {σ : NumberFieldGaloisGroup K} (h : IsInertiaAt v σ) : IsInertia (below v) (toQ K σ) := by
  have := up_aux (v := v) (σ := σ) (n := 1)
  simp only [pow_one] at this
  exact this h

theorem toQ_frobenius {v : Place K} {σ : NumberFieldGaloisGroup K} (h : IsFrobeniusAt v σ) :
    ∃ F i, IsFrobenius (below v) F ∧ IsInertia (below v) i ∧ toQ K σ = F ^ resDegree v * i := by
  obtain ⟨P, hP, hp, h⟩ := up_aux h
  obtain ⟨u, hu⟩ := exists_below ℚ (below_prime v)
  have := (liesOver_iff u P).2 (hu ▸ hp)
  obtain ⟨F, hF⟩ := exists_frobenius_of_liesOver u P
  rw [placeNorm_rat_eq_below, hu] at hF
  have pow (n : ℕ) (x : 𝓞 Qbar) : Ideal.Quotient.mk P (F ^ n • x) = Ideal.Quotient.mk P (x ^ below v ^ n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, Ideal.Quotient.eq.2 (hF _), map_pow, ih, ← map_pow, ← pow_mul, pow_succ]
  refine ⟨F, (F ^ resDegree v)⁻¹ * toQ K σ, ⟨P, hP, hp, hF⟩, ⟨P, hP, hp, fun x => ?_⟩, (mul_inv_cancel_left _ _).symm⟩
  refine hP.mem_of_pow_mem (below v ^ resDegree v) (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
  rw [← pow, smul_sub, mul_smul, smul_inv_smul, map_sub, pow, ← placeNorm_eq_below_pow, Ideal.Quotient.eq.2 (h x), sub_self]

theorem down_aux {p n : ℕ} (hp : p.Prime) {P : Ideal (𝓞 Qbar)} [P.IsPrime] (hP : ↑p ∈ P) {F g : AbsoluteGaloisGroupOfRationals} {σ : NumberFieldGaloisGroup K}
    (h : ∀ x, F • x - x ^ n ∈ P) (hσ : g * toQ K σ = F * g) :
    ∃ P' : Ideal (𝓞 (AlgebraicClosure K)), P'.IsPrime ∧ P'.LiesOver (placeOf (intEmbed K g) P hp hP).asIdeal ∧
      ∀ x, σ • x - x ^ n ∈ P' := by
  refine ⟨P.comap ((MulSemiringAction.toRingHom AbsoluteGaloisGroupOfRationals _ g).comp (intEquiv K).toRingHom), inferInstance, ⟨rfl⟩,
    fun x => ?_⟩
  rw [Ideal.mem_comap, map_sub, map_pow]
  change g • intEquiv K (σ • x) - (g • intEquiv K x) ^ n ∈ P
  rw [← toQ_smul, ← mul_smul, hσ, mul_smul]
  exact h _

theorem of_isInertia_toQ {p : ℕ} (hp : p.Prime) {σ : NumberFieldGaloisGroup K} (h : IsInertia p (toQ K σ)) :
    ∃ v, below v = p ∧ IsInertiaAt v σ := by
  obtain ⟨P, _, hP, h⟩ := h
  have := down_aux (n := 1) hp hP (F := toQ K σ) (g := 1) (σ := σ)
  simp only [pow_one] at this
  exact ⟨_, below_placeOf _ _ hp hP, this h (by simp)⟩

theorem frobenius_down {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 Qbar)} [P.IsPrime] (hP : ↑p ∈ P) {F g : AbsoluteGaloisGroupOfRationals}
    {σ : NumberFieldGaloisGroup K} (h : ∀ x, F • x - x ^ p ∈ P) (hσ : g * toQ K σ = F * g) :
    ResidueFieldSize (placeOf (intEmbed K g) P hp hP) = p ∧ IsFrobeniusAt (placeOf (intEmbed K g) P hp hP) σ := by
  obtain ⟨P', h1, h2, h3⟩ := down_aux hp hP h hσ
  have : ResidueFieldSize (placeOf (intEmbed K g) P hp hP) = p := by
    refine (placeNorm_eq_below_of_pow_sub_mem fun x => ?_).trans (below_placeOf ..)
    rw [below_placeOf, h2.1, Ideal.mem_comap, map_sub, map_pow, ← neg_sub]
    exact neg_mem (by simpa only [smul_algebraMap_integers] using h3 (algebraMap _ _ x))
  exact ⟨this, P', h1, h2, by rwa [this]⟩

theorem of_isFrobenius_toQ {p : ℕ} (hp : p.Prime) {σ : NumberFieldGaloisGroup K} (h : IsFrobenius p (toQ K σ)) :
    ∃ v, ResidueFieldSize v = p ∧ IsFrobeniusAt v σ := by
  obtain ⟨P, _, hP, h⟩ := h
  exact ⟨_, frobenius_down hp hP (g := 1) h (by simp)⟩

theorem eq_of_congruent {L : Type} [Field L] [CharZero L] [IsAlgClosed L] {p : ℕ} (hp : p.Prime)
    (hd : ¬ (p : ℤ) ∣ NumberField.discr K) {P : Ideal (𝓞 L)} [P.IsPrime] (hP : ↑p ∈ P) (f g : K →+* L)
    (h : ∀ x, RingOfIntegers.mapRingHom f x - RingOfIntegers.mapRingHom g x ∈ P) : f = g := by
  classical
  by_contra ne
  let e : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ (K →ₐ[ℚ] L) := Fintype.equivOfCardEq (by
    rw [AlgHom.card, Module.finrank_eq_card_basis (integralBasis K)])
  let A := Matrix.of fun i j => RingOfIntegers.mapRingHom (e j).toRingHom (RingOfIntegers.basis K i)
  have h1 : (NumberField.discr K : 𝓞 L) = A.det ^ 2 := by
    apply RingOfIntegers.coe_injective
    have := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ L (integralBasis K) e
    rw [← coe_discr, map_intCast] at this
    rw [map_intCast, this, map_pow, RingHom.map_det]
    congr 2
    ext i j
    exact congrArg (e j) (integralBasis_apply K i)
  have h2 : A.det ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det]
    refine Matrix.det_zero_of_column_eq (i := e.symm f.toRatAlgHom) (j := e.symm g.toRatAlgHom)
      (fun h => ne congr($(e.symm.injective h).toRingHom)) fun i => Ideal.Quotient.eq.2 ?_
    simp only [A, Matrix.of_apply, Equiv.apply_symm_apply]
    exact h _
  exact hd (dvd_of_mem ‹_› hp hP (h1 ▸ P.pow_mem_of_mem h2 2 two_pos))

theorem mem_range_of_congruent {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ NumberField.discr K) {P : Ideal (𝓞 Qbar)}
    [P.IsPrime] (hP : ↑p ∈ P) {g g' : AbsoluteGaloisGroupOfRationals} (h : ∀ x, intEmbed K g' x - intEmbed K g x ∈ P) :
    g⁻¹ * g' ∈ (toQ K).range := by
  have := eq_of_congruent hp hd hP (g'.toRingEquiv.toRingHom.comp (embed K)) (g.toRingEquiv.toRingHom.comp (embed K)) h
  exact mem_range_toQ.2 fun x => g.symm_apply_eq.2 congr($this x)

theorem inertia_mem_range {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ NumberField.discr K) {τ : AbsoluteGaloisGroupOfRationals}
    (h : IsInertia p τ) : τ ∈ (toQ K).range := by
  obtain ⟨P, _, hP, h⟩ := h
  simpa only [inv_one, one_mul] using mem_range_of_congruent hp hd hP (g := 1) (g' := τ) fun x => h _

variable (K) in
abbrev Cosets := AbsoluteGaloisGroupOfRationals ⧸ (toQ K).range

theorem exists_bijOn {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ NumberField.discr K) {F : AbsoluteGaloisGroupOfRationals} (h : IsFrobenius p F) :
    ∃ pl : Cosets K → Place K, Set.BijOn pl {c | F • c = c} {v | ResidueFieldSize v = p} ∧
      ∀ (c : Cosets K) σ, c.out * toQ K σ = F * c.out → IsFrobeniusAt (pl c) σ := by
  obtain ⟨P, _, hP, h⟩ := h
  have maps (c : Cosets K) (hc : F • c = c) : ResidueFieldSize (placeOf (intEmbed K c.out) P hp hP) = p := by
    obtain ⟨σ, hσ⟩ : c.out⁻¹ * (F * c.out) ∈ (toQ K).range := by
      rw [← QuotientGroup.eq, ← smul_eq_mul, MulAction.Quotient.mk_smul_out, hc, QuotientGroup.out_eq']
    exact (frobenius_down hp hP h (σ := σ) (by rw [hσ, mul_inv_cancel_left])).1
  refine ⟨fun c => placeOf (intEmbed K c.out) P hp hP, ⟨maps, fun c hc c' _ e => ?_, fun v (hv : _ = _) => ?_⟩,
    fun c σ hσ => (frobenius_down hp hP h hσ).2⟩
  · rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c', QuotientGroup.eq]
    refine mem_range_of_congruent hp hd hP fun x => ?_
    obtain ⟨n, hn⟩ := exists_natCast_sub_mem ((maps c hc).symm ▸ hp) x
    have h1 : intEmbed K c.out (x - n) ∈ P := hn
    have h2 : intEmbed K c'.out (x - n) ∈ P := (congr(x - n ∈ ($e).asIdeal)).mp hn
    simpa using P.sub_mem h2 h1
  · obtain ⟨⟨P', _, hl⟩⟩ := v.asIdeal.nonempty_primesOver (S := 𝓞 (AlgebraicClosure K))
    obtain ⟨u, hu⟩ := exists_below ℚ hp
    obtain ⟨g, hg⟩ := exists_smul_mem_iff u.asIdeal (P'.comap (intEquiv K).symm) P
      ((liesOver_iff _ _).2 (Ideal.mem_comap.2 (by simpa [hu, below_eq_of_placeNorm_eq hp hv] using hl.1.le (below_mem v))))
      ((liesOver_iff _ _).2 (hu ▸ hP))
    have mem (x) : intEmbed K g x ∈ P ↔ x ∈ v.asIdeal := by
      rw [intEmbed_apply, hg, Ideal.mem_comap, RingEquiv.symm_apply_apply, hl.1, Ideal.mem_comap]
    refine ⟨(g : AbsoluteGaloisGroupOfRationals), (QuotientGroup.eq.2 (mem_range_of_congruent hp hd hP (g' := F * g) fun x => ?_)).symm, ?_⟩
    · have := P.add_mem (h (intEmbed K g x)) ((mem _).2 (pow_placeNorm_sub_mem v x))
      rwa [hv, map_sub, map_pow, sub_add_sub_cancel] at this
    · obtain ⟨⟨_, σ, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul (toQ K).range g
      ext x
      change intEmbed K _ x ∈ P ↔ _
      rw [e, intEmbed_mul, mem]

end Weights.Field
