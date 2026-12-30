import Gln.Motives.SquareRootCancellation.Statement
import Gln.Motives.AbelianVarieties.Weights.NumberField.GaloisGroup

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Motives.Galois
open NumberField Statement
open scoped Pointwise

abbrev Qbar := AlgebraicClosure ℚ

def emb (M : Type) [Field M] [CharZero M] [IsAlgClosed M] : Qbar →+* M :=
  (IsAlgClosed.lift : Qbar →ₐ[ℚ] M).toRingHom

theorem exists_isFrobenius {p : ℕ} (hp : p.Prime) : ∃ σ, IsFrobenius p σ :=
  Weights.Field.exists_isFrobenius hp

def frob (p : Nat.Primes) : AbsoluteGaloisGroupOfRationals := (exists_isFrobenius p.2).choose

theorem isFrobenius_frob (p : Nat.Primes) : IsFrobenius p.val (frob p) :=
  (exists_isFrobenius p.2).choose_spec

theorem lift_inertia {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (P : Ideal (𝓞 L)) [P.IsPrime] (σ : 𝓞 L ≃+* 𝓞 L)
    (h : ∀ x : 𝓞 K, σ (algebraMap _ _ x) - algebraMap _ _ x ∈ P) :
    ∃ g : Gal(L/K), ∀ x, σ (g • x) - x ∈ P := by
  let _ : TopologicalSpace (𝓞 L) := ⊥
  have : DiscreteTopology (𝓞 L) := ⟨rfl⟩
  have fix (g : Gal(L/K)) (x : 𝓞 K) : g • algebraMap _ (𝓞 L) x = algebraMap _ _ x :=
    RingOfIntegers.ext (g.commutes (x : K))
  have : SMulCommClass Gal(L/K) (𝓞 K) (𝓞 L) :=
    ⟨fun g x y => by rw [Algebra.smul_def, Algebra.smul_def, smul_mul', fix]⟩
  have : ContinuousSMul Gal(L/K) (𝓞 L) := by
    refine continuousSMul_iff_stabilizer_isOpen.2 fun x => ?_
    convert stabilizer_isOpen_of_isIntegral (K := K) (x : L) using 1
    ext g
    exact RingOfIntegers.ext_iff
  have : Algebra.IsInvariant (𝓞 K) (𝓞 L) Gal(L/K) := by
    refine ⟨fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (x : L)).2
      fun g => RingOfIntegers.ext_iff.1 (hx g)
    have : IsIntegral ℤ y :=
      IsIntegral.tower_bot (algebraMap K L).injective (hy ▸ x.isIntegral_coe)
    exact ⟨⟨y, this⟩, RingOfIntegers.ext hy⟩
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (A := 𝓞 K) (G := Gal(L/K)) P (P.comap σ) (by
      ext x
      exact ⟨fun hx => (P.sub_mem_iff_left hx).1 (h x), fun hx => (P.sub_mem_iff_right hx).1 (h x)⟩)
  let τ : 𝓞 L ≃+* 𝓞 L := (MulSemiringAction.toRingEquiv _ _ g).trans σ
  have hτ : P = P.map (τ : 𝓞 L →+* 𝓞 L) := by
    have : P.comap (τ : 𝓞 L →+* 𝓞 L) = P := by
      ext x
      change g • x ∈ P.comap σ ↔ _
      rw [hg, Ideal.smul_mem_pointwise_smul_iff]
    conv_rhs => rw [← this]
    exact (Ideal.map_comap_of_surjective _ τ.surjective _).symm
  let e : (𝓞 L ⧸ P) ≃ₐ[𝓞 K ⧸ P.under (𝓞 K)] (𝓞 L ⧸ P) :=
    AlgEquiv.ofRingEquiv (f := Ideal.quotientEquiv P P τ hτ) (by
      rintro ⟨x⟩
      refine Ideal.Quotient.eq.2 ?_
      change σ (g • algebraMap _ _ x) - _ ∈ P
      rw [fix]
      exact h x)
  obtain ⟨k, hk⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite
    (G := Gal(L/K)) (P.under (𝓞 K)) P e
  refine ⟨g * k.1⁻¹, fun x => ?_⟩
  have : Ideal.Quotient.mk P (k.1 • k.1⁻¹ • x) = Ideal.Quotient.mk P (σ (g • k.1⁻¹ • x)) :=
    congr($hk (Ideal.Quotient.mk P (k.1⁻¹ • x)))
  rw [smul_inv_smul] at this
  rw [mul_smul]
  exact Ideal.Quotient.eq.1 this.symm

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [Algebra K Qbar]

def res : AbsoluteGaloisGroupOfRationals →* Gal(K/ℚ) := AlgEquiv.restrictNormalHom K

theorem res_surjective : Function.Surjective (res K) := AlgEquiv.restrictNormalHom_surjective Qbar

variable {K}

theorem algebraMap_res (σ : AbsoluteGaloisGroupOfRationals) (x : K) : algebraMap K Qbar (res K σ x) = σ (algebraMap K Qbar x) :=
  σ.restrictNormal_commutes K x

theorem algebraMap_res_smul (σ : AbsoluteGaloisGroupOfRationals) (x : 𝓞 K) :
    algebraMap _ (𝓞 Qbar) (res K σ • x) = σ • algebraMap _ (𝓞 Qbar) x :=
  RingOfIntegers.ext (algebraMap_res σ (x : K))

theorem res_eq_one {σ : AbsoluteGaloisGroupOfRationals} : res K σ = 1 ↔ ∀ x : K, σ (algebraMap K Qbar x) = algebraMap K Qbar x := by
  simp only [AlgEquiv.ext_iff, ← algebraMap_res, (algebraMap K Qbar).injective.eq_iff, AlgEquiv.one_apply]

def cyc : AbsoluteGaloisGroupOfRationals →* ℤ_[2] :=
  (Units.coeHom _).comp ((cyclotomicCharacter Qbar 2).comp (MulSemiringAction.toRingAut AbsoluteGaloisGroupOfRationals Qbar))

theorem coe_cyc (σ : AbsoluteGaloisGroupOfRationals) : (cyc σ : ℚ_[2]) = χ σ := rfl

theorem continuous_cyc : Continuous cyc :=
  Units.continuous_val.comp (cyclotomicCharacter.continuous 2 ℚ Qbar)

theorem eq_of_sub_mem {S : Type} [CommRing S] [IsDomain S] {P : Ideal S} {x y : S} {m : ℕ}
    (hx : x ^ m = 1) (hy : y ^ m = 1) (hm : (m : S) ∉ P) (h : x - y ∈ P) : x = y := by
  have h1 := geom_sum₂_mul x y m
  rw [hx, hy, sub_self, mul_eq_zero, sub_eq_zero] at h1
  refine h1.resolve_left fun h1 => hm ?_
  have m0 : m ≠ 0 := by rintro rfl; simp at hm
  have h2 := congr(Ideal.Quotient.mk P $h1)
  simp only [map_sum, map_mul, map_pow, Ideal.Quotient.eq.2 h, geom_sum₂_self, map_zero] at h2
  rw [(((IsUnit.of_pow_eq_one hy m0).map _).pow _).mul_left_eq_zero] at h2
  exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using h2)

theorem cyc_eq {p e : ℕ} (hp : p.Prime) (h2 : p ≠ 2) {σ : AbsoluteGaloisGroupOfRationals} {P : Ideal (𝓞 Qbar)} (hP : P.IsPrime)
    (hpP : ↑p ∈ P) (h : ∀ x, σ • x - x ^ e ∈ P) : cyc σ = e := by
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar (2 ^ n)
  let z : 𝓞 Qbar := ⟨ζ, hζ.isIntegral (by positivity)⟩
  have hz : z ^ 2 ^ n = 1 := RingOfIntegers.ext hζ.1
  have hn : ((2 ^ n : ℕ) : 𝓞 Qbar) ∉ P := by
    intro hn
    have c : IsCoprime (p : 𝓞 Qbar) ((2 ^ n : ℕ) : 𝓞 Qbar) :=
      (((Nat.coprime_primes hp Nat.prime_two).2 h2).pow_right n).cast
    obtain ⟨a, b, c⟩ := c
    exact hP.one_notMem (c ▸ P.add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ hn))
  have h1 : σ ζ = ζ ^ e := RingOfIntegers.ext_iff.1 (eq_of_sub_mem
    (by rw [← smul_pow', hz, smul_one]) (by rw [pow_right_comm, hz, one_pow]) hn (h z))
  have h3 : σ ζ = ζ ^ ((cyc σ).toZModPow n).val := cyclotomicCharacter.spec 2 σ.toRingEquiv ζ hζ.1
  have h4 := ((hζ.isOfFinOrder (by positivity)).pow_eq_pow_iff_modEq).1 (h3.symm.trans h1)
  rw [← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff] at h4
  simpa using h4

theorem cyc_frobenius {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) {σ : AbsoluteGaloisGroupOfRationals} (h : IsFrobenius p σ) : cyc σ = p := by
  obtain ⟨P, hP, hpP, h⟩ := h
  exact cyc_eq hp h2 hP hpP h

theorem cyc_inertia {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) {σ : AbsoluteGaloisGroupOfRationals} (h : IsInertia p σ) : cyc σ = 1 := by
  obtain ⟨P, hP, hpP, h⟩ := h
  simpa using cyc_eq (e := 1) hp h2 hP hpP (by simpa using h)

end Motives.Galois
