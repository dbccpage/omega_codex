import Gln.Reciprocity.FontaineMazur.Automorphy.Completion.Systems
import Gln.Reciprocity.FontaineMazur.Character.Galois.Inertia

open NumberField IsDedekindDomain Polynomial
open scoped Pointwise

namespace FontaineMazurTheory.Automorphy.Fields

open Character Character.Euler Traces.Galois

def SplitsAt (k : ℤ) (r : ℕ) : Prop := (∃ x : ℤ, (r : ℤ) ∣ x ^ 2 - x + k) ∧ ¬(r : ℤ) ∣ 4 * k - 1

theorem splitsAt_of_dvd {k : ℤ} {r : ℕ} (hr : r.Prime) (h : (r : ℤ) ∣ k) : SplitsAt k r :=
  ⟨⟨0, by simpa⟩, fun e => (Nat.prime_iff_prime_int.1 hr).not_dvd_one ((dvd_sub_right (h.mul_left 4)).1 e)⟩

private theorem splitsAt_of_reciprocity {k k' : ℤ} {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (lt : p < r) (ep : p = 4 * k - 1)
    (er : r = 4 * k' - 1) (one : (p : ℤ) ∣ r - 1) : SplitsAt k r := by
  have := Fact.mk hp; have := Fact.mk hr
  have ne : ¬(r : ℤ) ∣ p := mod_cast Nat.not_dvd_of_pos_of_lt hp.pos lt
  obtain ⟨y, hy⟩ := (legendreSym.eq_one_iff r (a := -p) (by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_neg])).1 <| by
    rw [legendreSym.at_neg (by omega), ZMod.χ₄_nat_three_mod_four (by omega),
      legendreSym.quadratic_reciprocity_three_mod_four (by omega) (by omega), legendreSym.mod, ← (Int.modEq_iff_dvd.2 one).eq,
      ← legendreSym.mod]
    simp
  obtain ⟨x, hx⟩ := ZMod.intCast_surjective (2 * k' * (1 + y) : ZMod r)
  refine ⟨⟨x, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_⟩, ep ▸ ne⟩
  have quarter : (0 : ZMod r) = 4 * k' - 1 := by simpa using congrArg (Int.cast (R := ZMod r)) er
  rw [ep] at hy
  push_cast at hy ⊢
  rw [hx]
  linear_combination -k' * hy + (k - k' * (1 + y) ^ 2) * quarter

theorem exists_three_primes (B : ℕ) {N : ℕ} (hN : N ≠ 0) : ∃ (P : Fin 3 → ℕ) (k : Fin 3 → ℤ),
    ∀ i, (P i).Prime ∧ B < P i ∧ P i = 4 * k i - 1 ∧ (N : ℤ) ∣ k i ∧ SplitsAt (k (i + 1)) (P i) := by
  have next (B : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : IsCoprime (4 * a : ℤ) b) :
      ∃ p > B, p.Prime ∧ (b : ℤ) ∣ p - 1 ∧ ∃ c : ℤ, p = 4 * (a * c) - 1 := by
    obtain ⟨u, v, e⟩ := h
    obtain ⟨p, big, hp, mod⟩ := Nat.forall_exists_prime_gt_and_zmodEq B (q := 4 * a * b) (a := 8 * u * a - 1) (by positivity)
      ⟨8 * u * a - 1, 4 * u * v, by push_cast; linear_combination 16 * u * a * e⟩
    obtain ⟨c, hc⟩ := mod.symm.dvd
    push_cast at hc
    exact ⟨p, big, hp, ⟨4 * a * c - 2 * v, by linear_combination hc + 2 * e⟩, 2 * u + b * c, by linear_combination hc⟩
  obtain ⟨p, b₁, hp, -, x, ex⟩ := next B hN one_ne_zero isCoprime_one_right
  obtain ⟨q, b₂, hq, -, y, ey⟩ := next p (mul_ne_zero hN hp.ne_zero) one_ne_zero isCoprime_one_right
  obtain ⟨r, b₃, hr, one, z, ez⟩ := next q (mul_ne_zero hN hq.ne_zero) hp.ne_zero <| by
    rw [Nat.cast_mul, ← mul_assoc]
    exact .mul_left ⟨x, -1, by linear_combination -ex⟩ ((Nat.coprime_primes hq hp).2 b₂.ne').isCoprime
  push_cast at ey ez
  exact ⟨![p, q, r], ![N * x, N * p * y, N * q * z], fun
    | 0 => ⟨hp, b₁, ex, dvd_mul_right .., splitsAt_of_dvd hp ((dvd_mul_left ..).mul_right y)⟩
    | 1 => ⟨hq, b₁.trans b₂, ey, (dvd_mul_right ..).mul_right y, splitsAt_of_dvd hq ((dvd_mul_left ..).mul_right z)⟩
    | 2 => ⟨hr, (b₁.trans b₂).trans b₃, ez, (dvd_mul_right ..).mul_right z, splitsAt_of_reciprocity hp hr (b₂.trans b₃) ex ez one⟩⟩

private theorem eq_or_eq {R : Type} [CommRing R] [IsDomain R] {x y k : R} (hx : x ^ 2 - x + k = 0) (hy : y ^ 2 - y + k = 0) :
    y = x ∨ y = 1 - x := by
  simpa [sub_eq_zero] using (by linear_combination hy - hx : (y - x) * (y - (1 - x)) = 0)

variable {E : Type} [Field E] [NumberField E] {k : Fin 3 → ℤ} {ω : Fin 3 → 𝓞 E}

variable (k ω) in
structure Generates : Prop where
  isGalois : IsGalois ℚ E
  pos : ∀ i, 0 < k i
  root : ∀ i, ω i ^ 2 - ω i + k i = 0
  ext : ∀ σ σ' : Gal(E/ℚ), (∀ i, σ • ω i = σ' • ω i) → σ = σ'

theorem exists_generates (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (pos : ∀ i, 0 < k i) :
    ∃ (E : IntermediateField ℚ L) (_ : NumberField E) (ω : Fin 3 → 𝓞 E), Generates k ω := by
  let P : ℚ[X] := ∏ i, (X ^ 2 - X + C (k i : ℚ))
  have monic : P.Monic := monic_prod_of_monic _ _ fun i _ => by monicity!
  have mem (x : L) : x ∈ P.rootSet L ↔ ∃ i, x ^ 2 - x + k i = 0 := by
    rw [mem_rootSet_of_ne monic.ne_zero]; simp [P, Finset.prod_eq_zero_iff]
  have split := IntermediateField.adjoin_rootSet_isSplittingField (L := L) (p := P) (IsAlgClosed.splits _)
  have field : NumberField (IntermediateField.adjoin ℚ (P.rootSet L)) := { to_finiteDimensional := split.finiteDimensional }
  have root (i) : ∃ x : L, x ^ 2 - x + k i = 0 :=
    let ⟨y, h⟩ := IsAlgClosed.exists_pow_nat_eq (1 - 4 * k i : L) two_pos
    ⟨(1 + y) / 2, by linear_combination h / 4⟩
  choose x hx using root
  let y (i) : IntermediateField.adjoin ℚ (P.rootSet L) := ⟨x i, IntermediateField.subset_adjoin _ _ ((mem _).2 ⟨i, hx i⟩)⟩
  have hy (i) : y i ^ 2 - y i + k i = 0 := Subtype.ext (hx i)
  have int (i) : IsIntegral ℤ (y i) := ⟨X ^ 2 - X + C (k i), by monicity!, by rw [← aeval_def]; simpa using hy i⟩
  refine ⟨_, field, fun i => ⟨y i, int i⟩, { to_normal := .of_isSplittingField (hFEp := split) P }, pos,
    fun i => RingOfIntegers.ext (hy i), fun σ σ' h => AlgEquiv.coe_toAlgHom_injective (IntermediateField.adjoin_algHom_ext ℚ fun z hz => ?_)⟩
  obtain ⟨i, hi⟩ := (mem z).1 hz
  have e : σ (y i) = σ' (y i) := congrArg RingOfIntegers.val (h i)
  rcases eq_or_eq (hx i) hi with rfl | rfl
  · exact e
  · change σ (1 - y i) = σ' (1 - y i)
    simp [e]

private theorem smul_int (σ : Gal(E/ℚ)) (n : ℤ) : σ • (n : 𝓞 E) = n := map_intCast (MulSemiringAction.toRingHom _ _ σ) n

theorem intCast_mem_iff {R : Type} [CommRing R] {I : Ideal R} [I.IsPrime] {r : ℕ} (hr : r.Prime) (mem : (r : R) ∈ I) (n : ℤ) :
    (n : R) ∈ I ↔ (r : ℤ) ∣ n := by
  have := charP_quotient hr mem
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_intCast, CharP.intCast_eq_zero_iff _ r]

namespace Generates

variable (h : Generates k ω) {i : Fin 3} {σ : Gal(E/ℚ)} {v : HeightOneSpectrum (𝓞 E)}
include h

theorem smul_eq (σ : Gal(E/ℚ)) (i) : σ • ω i = ω i ∨ σ • ω i = 1 - ω i :=
  eq_or_eq (h.root i) (by simpa [smul_sub, smul_int] using congrArg (σ • ·) (h.root i))

theorem isAbelianGalois : IsAbelianGalois ℚ E where
  toIsGalois := h.isGalois
  is_comm := ⟨fun σ σ' => h.ext _ _ fun i => by
    rcases h.smul_eq σ i with e | e <;> rcases h.smul_eq σ' i with e' | e' <;> simp [mul_smul, smul_sub, e, e']⟩

theorem conj_ne (φ : E →+* ℂ) (i) : starRingEnd ℂ (φ (ω i)) ≠ φ (ω i) := fun e => by
  obtain ⟨x, hx⟩ := Complex.conj_eq_iff_real.1 e
  have eq : (x : ℂ) ^ 2 - x + k i = 0 := by simpa [← hx] using congrArg (φ.comp (algebraMap _ _)) (h.root i)
  have : (1 : ℝ) ≤ k i := mod_cast h.pos i
  norm_cast at eq
  nlinarith

theorem isCMField : IsCMField E :=
  have := h.isAbelianGalois
  have : IsTotallyComplex E := ⟨fun w => InfinitePlace.isComplex_iff.2 fun e => h.conj_ne w.embedding 0 (RingHom.congr_fun e _)⟩
  inferInstance

theorem fixed_of_sub_mem {I : Ideal (𝓞 E)} [I.IsPrime] {r : ℕ} (hr : r.Prime) (mem : (r : 𝓞 E) ∈ I) (good : ¬(r : ℤ) ∣ 4 * k i - 1)
    (e : σ • ω i - ω i ∈ I) : σ • ω i = ω i :=
  (h.smul_eq σ i).resolve_right fun eq => good <| (intCast_mem_iff hr mem _).1 <|
    I.mem_of_dvd ⟨2 * ω i - 1, by rw [eq]; push_cast; linear_combination 4 * h.root i⟩ e

theorem fixed_of_splitsAt (split : SplitsAt (k i) v.residueChar) (stable : ∀ x ∈ v.asIdeal, σ • x ∈ v.asIdeal) : σ • ω i = ω i := by
  have mem := (v.residueChar_eq_iff v.residueChar_prime).1 rfl
  obtain ⟨⟨x, hx⟩, good⟩ := split
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ω i - n ∈ v.asIdeal :=
    (v.isPrime.mem_or_mem (x := ω i - x) (y := ω i - (1 - x : ℤ)) (v.asIdeal.mem_of_dvd ⟨-1, by push_cast; linear_combination h.root i⟩
      ((intCast_mem_iff v.residueChar_prime mem _).2 hx))).elim (⟨_, ·⟩) (⟨_, ·⟩)
  exact h.fixed_of_sub_mem v.residueChar_prime mem good (by simpa [smul_sub, smul_int] using sub_mem (stable _ hn) hn)

theorem residueDegree_eq_one (split : ∀ i, SplitsAt (k i) v.residueChar) : residueDegree v = 1 := by
  have := h.isGalois
  have bot : MulAction.stabilizer Gal(E/ℚ) v.asIdeal = ⊥ := (Subgroup.eq_bot_iff_forall _).2 fun σ hσ => h.ext _ _ fun i =>
    h.fixed_of_splitsAt (split i) fun x hx => (MulAction.mem_stabilizer_iff.1 hσ).le (Ideal.smul_mem_pointwise_smul σ x _ hx)
  have card := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := Gal(E/ℚ)) (v.asIdeal.under ℤ) v.asIdeal
  rw [bot, Subgroup.card_bot] at card
  exact Nat.eq_one_of_mul_eq_one_left card.symm

theorem inertiaOutside_le [IsGalois ℚ E] (Ω : Type) [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [Algebra E Ω] {S : Finset ℕ}
    (good : ∀ r ∉ S, r.Prime → ∀ i, ¬(r : ℤ) ∣ 4 * k i - 1) : inertiaOutside Ω S ≤ (restrict Ω E).ker := by
  refine inertiaOutside_le_of_isClosed (Subgroup.isClosed_of_isOpen _ (isOpen_ker_restrict Ω E)) fun r off hr 𝔓 _ mem g hg =>
    h.ext _ _ fun i => h.fixed_of_sub_mem (I := 𝔓.under (𝓞 E)) hr (by simpa) (good r off hr i) ?_
  have e : algebraMap (𝓞 E) (𝓞 Ω) (restrict Ω E g • ω i) = g • algebraMap _ _ (ω i) := RingOfIntegers.ext (g.restrictNormal_commutes E _)
  rw [Ideal.mem_comap, map_sub, e]
  exact hg _

end Generates

end FontaineMazurTheory.Automorphy.Fields
