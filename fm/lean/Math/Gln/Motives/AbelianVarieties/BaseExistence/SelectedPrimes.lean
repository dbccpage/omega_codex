import Gln.Motives.AbelianVarieties.BaseExistence.Defs
import Gln.GaussianModel.Foundations.Motives.NumberFields.Embedding.Main
import Gln.GaussianModel.Foundations.Motives.NumberFields.Cover.FrobeniusClasses
import Gln.GaussianModel.Foundations.Motives.NumberFields.MarkedLine.SectionCount

noncomputable section
namespace AbelianMotives.BaseExistence₄
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Motives.Fields NumberField MeasureTheory Filter Topology
open GaussianFoundations.Integers (Cover Realisation placesOver)
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] {Z : Flow}

def Divides {n m : ℕ} (l : n ≤ m) (𝔓 : Ideles.Place (layer m)) (𝔭 : Ideles.Place (layer n)) : Prop :=
  𝔓.asIdeal.comap (RingOfIntegers.mapRingHom (IntermediateField.inclusion (layer_mono l)).toRingHom) = 𝔭.asIdeal

theorem finite_over (n : ℕ) (p : Nat.Primes) : {𝔭 : Ideles.Place (layer n) | (p.1 : 𝓞 (layer n)) ∈ 𝔭.asIdeal}.Finite :=
  (Ideal.finite_factors (I := .span {(p.1 : 𝓞 (layer n))}) (by simpa using p.2.ne_zero)).subset fun _ h => Ideal.dvd_span_singleton.2 h

instance instCountablePlaceSubtypeQbarMemIntermediateFieldRatLayer (n : ℕ) : Countable (Ideles.Place (layer n)) :=
  Set.countable_univ_iff.1 ((Set.countable_iUnion fun k : ℕ => ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 (layer n)) k).preimage
    (f := fun v : Ideles.Place (layer n) => v.asIdeal) fun _ _ _ _ => IsDedekindDomain.HeightOneSpectrum.ext).countable).mono
      fun v _ => Set.mem_iUnion.2 ⟨v.asIdeal.absNorm, le_refl v.asIdeal.absNorm⟩)

omit [Sheaves L] [Places L] in
theorem part_le_div (S : Splitting L) {n} {p : Nat.Primes} {𝔭 : Ideles.Place (layer n)} (m : (p.1 : 𝓞 (layer n)) ∈ 𝔭.asIdeal) : S.part n 𝔭 ≤ S.div p := by
  obtain ⟨s, hs⟩ := (finite_over n p).exists_finset
  rw [← S.sum_part s hs]
  exact Finset.single_le_sum (fun 𝔮 _ => S.part_nonneg n 𝔮) ((hs 𝔭).2 m)

section Roots
variable {R : Type*} [CommRing R] [IsDomain R]

theorem exists_root_sub_mem {k : ℕ} (hk : 0 < k) {ξ : R} (h : IsPrimitiveRoot ξ k) {P : Ideal R} (hP : P.IsPrime) {x : R}
    (hx : x - x ^ (k + 1) ∈ P) : ∃ ζ : R, ζ ^ (k + 1) = ζ ∧ x - ζ ∈ P := by
  have e : x - x ^ (k + 1) = -x * (x ^ k - 1 ^ k) := by ring
  rw [e] at hx
  obtain hx | hx := hP.mem_or_mem hx
  · exact ⟨0, by simp, by simpa using hx⟩
  rw [h.pow_sub_pow_eq_prod_sub_mul x 1 hk] at hx
  obtain ⟨ζ, m, hζ⟩ := Ideal.IsPrime.prod_mem_iff.1 hx
  exact ⟨ζ, by rw [pow_succ, (Polynomial.mem_nthRootsFinset hk 1).1 m, one_mul], by simpa using hζ⟩

theorem root_eq_of_sub_mem {q : ℕ} {Q : Ideal R} (hQ : Q ≠ ⊤) (hq : (q : R) ∈ Q) {a b : R} (ha : a ^ q = a) (hb : b ^ q = b)
    (h : a - b ∈ Q) : a = b := by
  by_contra ne
  have e := (Commute.all a b).geom_sum₂_mul q
  rw [ha, hb] at e
  have one : ∑ i ∈ Finset.range q, a ^ i * b ^ (q - 1 - i) = 1 := mul_right_cancel₀ (sub_ne_zero.2 ne) (e.trans (one_mul _).symm)
  have ab : Ideal.Quotient.mk Q a = Ideal.Quotient.mk Q b := Ideal.Quotient.eq.2 h
  have z : (q : R ⧸ Q) = 0 := by rw [← map_natCast (Ideal.Quotient.mk Q)]; exact Ideal.Quotient.eq_zero_iff_mem.2 hq
  refine hQ ((Ideal.eq_top_iff_one Q).2 (Ideal.Quotient.eq_zero_iff_mem.1 ?_))
  rw [← one]
  simp only [map_sum, map_mul, map_pow, ab]
  rw [geom_sum₂_self, z, zero_mul]

end Roots

abbrev incl {n m : ℕ} (l : n ≤ m) : 𝓞 (layer n) →+* 𝓞 (layer m) :=
  RingOfIntegers.mapRingHom (IntermediateField.inclusion (layer_mono l)).toRingHom

theorem Divides.mem_iff {n m : ℕ} {l : n ≤ m} {𝔓 : Ideles.Place (layer m)} {𝔭 : Ideles.Place (layer n)} (h : Divides l 𝔓 𝔭) {x} :
    x ∈ 𝔭.asIdeal ↔ incl l x ∈ 𝔓.asIdeal := (SetLike.ext_iff.1 h x).symm

theorem incl_smul {n m : ℕ} (l : n ≤ m) (σ : GalQ) (x : 𝓞 (layer n)) :
    incl l (GalQ.res (layer n) σ • x) = GalQ.res (layer m) σ • incl l x :=
  RingOfIntegers.ext (Subtype.ext ((AlgEquiv.restrictNormalHom_apply (layer n) σ x).trans
    (AlgEquiv.restrictNormalHom_apply (layer m) σ (incl l x)).symm))

theorem exists_layer_isPrimitiveRoot (n : ℕ) {k : ℕ} (hk : 0 < k) : ∃ m, n ≤ m ∧ ∃ ξ : 𝓞 (layer m), IsPrimitiveRoot ξ k := by
  have : NeZero (k : ℚ) := ⟨by exact_mod_cast hk.ne'⟩
  have : NeZero k := ⟨hk.ne'⟩
  obtain ⟨ξ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar k
  obtain ⟨m, hm⟩ := exists_mem_layer ξ
  have h' : IsPrimitiveRoot (⟨ξ, layer_mono (le_max_right n m) hm⟩ : layer (max n m)) k :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (layer (max n m)) Qbar) h (algebraMap (layer (max n m)) Qbar).injective
  exact ⟨max n m, le_max_left n m, ⟨_, h'.isIntegral hk⟩,
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 (layer (max n m))) (layer (max n m))) h' RingOfIntegers.coe_injective⟩

theorem exists_layer_isFrob {n} {p : Nat.Primes} {𝔭 : Ideles.Place (layer n)} (mem : (p.1 : 𝓞 (layer n)) ∈ 𝔭.asIdeal) :
    ∃ (m : ℕ) (l : n ≤ m), ∀ 𝔓, Divides l 𝔓 𝔭 → ∀ σ : GalQ, IsFrobenius p σ → (∀ x ∈ 𝔓.asIdeal, GalQ.res (layer m) σ • x ∈ 𝔓.asIdeal) →
      Fields.IsFrob p 𝔭 (GalQ.res (layer n) σ) := by
  have F := isFrob_pnorm 𝔭
  obtain ⟨k, hk, e⟩ : ∃ k, 0 < k ∧ Ideles.pnorm 𝔭 = k + 1 :=
    ⟨Ideles.pnorm 𝔭 - 1, by have := Ideles.one_lt_pnorm 𝔭; omega, by have := Ideles.one_lt_pnorm 𝔭; omega⟩
  rw [e] at F
  have dvd : p.1 ∣ k + 1 := (Nat.coprime_or_dvd_of_prime p.2 _).resolve_left fun c => by
    obtain ⟨a, b, ab⟩ := c.cast (R := 𝓞 (layer n))
    exact 𝔭.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (ab ▸ add_mem (Ideal.mul_mem_left _ _ mem) (Ideal.mul_mem_left _ _ F.mem)))
  obtain ⟨m, l, ξ, hξ⟩ := exists_layer_isPrimitiveRoot n hk
  refine ⟨m, l, fun 𝔓 d σ f keep => ⟨mem, fun x => ?_⟩⟩
  obtain ⟨Q, hQ, pQ, frob⟩ := f.res (layer m)
  have hx : incl l x - incl l x ^ (k + 1) ∈ 𝔓.asIdeal := by
    have := d.mem_iff.1 (F.sub_mem x)
    rwa [one_smul, map_sub, map_pow] at this
  obtain ⟨ζ, r, hζ⟩ := exists_root_sub_mem hk hξ 𝔓.isPrime hx
  have fix : GalQ.res (layer m) σ • ζ = ζ ^ p.1 :=
    root_eq_of_sub_mem hQ.ne_top (Ideal.mem_of_dvd _ (Nat.cast_dvd_cast dvd) pQ) (by rw [← smul_pow', r])
      (by rw [← pow_mul, mul_comm, pow_mul, r]) (frob ζ)
  have a := keep _ hζ
  have b := Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow (incl l x) ζ p.1) hζ
  rw [smul_sub, fix] at a
  have c := sub_mem a b
  rw [sub_sub_sub_cancel_right] at c
  rw [d.mem_iff, map_sub, map_pow, incl_smul]
  exact c

theorem ae_order_mono {V V' : L.Div} (h : 0 ≤ V) (l : V ≤ V') : ∀ᵐ v : L.Place, order V v ≤ order V' v :=
  (order_inf h (h.trans l)).mono fun v e => by rw [inf_eq_left.2 l] at e; exact e.trans_le (min_le_right ..)

theorem ae_part_unique (S : Splitting L) (n : ℕ) :
    ∀ᵐ v, ∀ 𝔭 𝔮, 0 < order (S.part n 𝔭) v → 0 < order (S.part n 𝔮) v → 𝔭 = 𝔮 := by
  refine ae_all_iff.2 fun 𝔭 => ae_all_iff.2 fun 𝔮 => ?_
  filter_upwards [order_inf (S.part_nonneg n 𝔭) (S.part_nonneg n 𝔮), order_smul (L := L) (V := 0) le_rfl le_rfl] with v inf zero a b
  by_contra ne
  rw [smul_zero, zero_mul] at zero
  rw [S.part_inf ne, zero] at inf
  exact (lt_min a b).ne inf

theorem exists_divides {n m} (l : n ≤ m) {p : Nat.Primes} {𝔓 : Ideles.Place (layer m)} (mem : (p.1 : 𝓞 (layer m)) ∈ 𝔓.asIdeal) :
    ∃ 𝔭, Divides l 𝔓 𝔭 := by
  have k : (p.1 : 𝓞 (layer n)) ∈ 𝔓.asIdeal.comap (incl l) := by rwa [Ideal.mem_comap, map_natCast]
  exact ⟨⟨𝔓.asIdeal.comap (incl l), 𝔓.isPrime.comap _, fun z => p.2.ne_zero (by simpa using z.le k)⟩, rfl⟩

theorem ae_exists_divides (S : Splitting L) {n m} (l : n ≤ m) {p : Nat.Primes} {𝔭 : Ideles.Place (layer n)} (mem : (p.1 : 𝓞 (layer n)) ∈ 𝔭.asIdeal) :
    ∀ᵐ v, 0 < order (S.part n 𝔭) v → ∃ 𝔓, Divides l 𝔓 𝔭 ∧ 0 < order (S.part m 𝔓) v := by
  obtain ⟨s, hs⟩ := (finite_over m p).exists_finset
  have mono : ∀ᵐ v, ∀ 𝔓 𝔮, Divides l 𝔓 𝔮 → order (S.part m 𝔓) v ≤ order (S.part n 𝔮) v :=
    ae_all_iff.2 fun 𝔓 => ae_all_iff.2 fun 𝔮 => eventually_imp_distrib_left.2 fun d => ae_order_mono (S.part_nonneg m 𝔓) (S.part_le l d)
  filter_upwards [ae_order_mono (S.part_nonneg n 𝔭) (part_le_div S mem), Probe.ae_order_sum s (S.part_nonneg m), mono, ae_part_unique S n]
    with v le sum mono uniq pos
  rw [S.sum_part s hs] at sum
  obtain ⟨𝔓, k, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (sum ▸ (pos.trans_le le).ne')
  have pos' := (order_nonneg _ v).lt_of_ne' ne
  obtain ⟨𝔮, d⟩ := exists_divides l ((hs 𝔓).1 k)
  exact ⟨𝔓, uniq _ _ (pos'.trans_le (mono _ _ d)) pos ▸ d, pos'⟩

theorem AtPrimes.isFrob {S : Splitting L} {per : L.Place → Set Z} {γ} (h : AtPrimes S per γ) (p : Nat.Primes) :
    ∀ᵐ v, ∀ w : ShtukaTheory.AlgebraicPrime, w.p = p → SelectsPrimeBelow S v w → ∀ u ∈ per v, Z.pos u = Real.log p → w.IsFrob (γ u) := by
  filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 fun 𝔭 => eventually_imp_distrib_left.2 (h p n 𝔭)] with v H w e sel u hu pos
  have prime : w.p.Prime := e ▸ p.2
  refine ⟨prime, fun x int => ?_⟩
  obtain ⟨n, hn⟩ := exists_mem_layer x
  obtain ⟨𝔭, ord, -, lies⟩ := sel n
  have mem : (p.1 : 𝓞 (layer n)) ∈ 𝔭.asIdeal := (lies _).2 <| by
    have a : w.abs (w.p : Qbar) < 1 := (ShtukaTheory.AlgebraicPrime.abs_p prime).trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast prime.one_lt))
    rw [e] at a
    exact a
  have k := (lies _).1 ((H n 𝔭 mem ord u hu pos).sub_mem ⟨⟨x, hn⟩, (isIntegral_algebraMap_iff (B := Qbar)).1 int⟩)
  rw [e, ← AlgEquiv.restrictNormalHom_apply (layer n) (γ u) ⟨x, hn⟩]
  exact k

end AbelianMotives.BaseExistence₄
