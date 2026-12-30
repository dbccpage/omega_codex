import Gln.GaussianModel.RankTwo.BaseField.Existence.Takagi.Frobenius

noncomputable section
namespace Takagi
open GaussianFoundations.Artin NumberField Ideal Filter Polynomial
variable {K k : Type} [Field K] [NumberField K] {n r N : ℕ} [prime : Fact n.Prime]

variable (n) in
def index [CommRing k] (ζ a : k) : ZMod n := (Function.invFun (ζ ^ ·) (a ^ ((Nat.card k - 1) / n)) : ℕ)

section
variable [Field k] [Finite k] {ζ a b : k}

theorem exists_index (z : IsPrimitiveRoot ζ n) : ∃ e, Nat.card k = n * e + 1 ∧ ∀ a ≠ 0, ∀ j : ℕ, index n ζ a = j ↔ a ^ e = ζ ^ j := by
  have := Fintype.ofFinite k
  have one (a : k) (h : a ≠ 0) : a ^ (Nat.card k - 1) = 1 := by simpa using FiniteField.pow_card_sub_one_eq_one a h
  obtain ⟨e, h⟩ := z.dvd_of_pow_eq_one _ (one ζ (z.ne_zero prime.1.ne_zero))
  refine ⟨e, Nat.eq_add_of_sub_eq Nat.card_pos h, fun a ne j => ?_⟩
  obtain ⟨i, -, eq⟩ := z.eq_pow_of_pow_eq_one (ξ := a ^ e) (by rw [← pow_mul', ← h, one a ne])
  have := (z.isOfFinOrder prime.1.ne_zero).pow_eq_pow_iff_modEq (n := Function.invFun (fun j : ℕ => ζ ^ j) (a ^ e)) (m := j)
  rw [Function.invFun_eq ⟨i, eq⟩, ← z.eq_orderOf] at this
  rw [this, index, h, Nat.mul_div_cancel_left _ prime.1.pos, ZMod.natCast_eq_natCast_iff]

theorem index_mul (z : IsPrimitiveRoot ζ n) (p : a ≠ 0) (q : b ≠ 0) : index n ζ (a * b) = index n ζ a + index n ζ b := by
  obtain ⟨e, -, h⟩ := exists_index z
  simpa using (h _ (mul_ne_zero p q) ((index n ζ a).val + (index n ζ b).val)).2 (by rw [mul_pow, pow_add, ← (h a p _).1, ← (h b q _).1] <;> simp)

theorem norms_generate (Γ : Submonoid k) (ne : a ≠ 0) (one : (n : k) ≠ 1) (pow : ∀ c, c ^ n ∈ Γ) (norm : ∀ c, c ^ n - a ∈ Γ) (c : kˣ) : c.1 ∈ Γ := by
  classical
  have := Fintype.ofFinite k
  let H := (powMonoidHom n : kˣ →* kˣ).range
  have mem (c : kˣ) : c ∈ Γ.units ↔ c.1 ∈ Γ := and_iff_left_of_imp fun m => (Submonoid.powers_le (P := Γ.comap (Units.coeHom k))).2 m
    (mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers c)))
  have le : H ≤ Γ.units := fun _ ⟨c, e⟩ => (mem _).2 (e ▸ pow c)
  have d : H.index ∣ n := IsCyclic.index_powMonoidHom_range kˣ n ▸ Nat.gcd_dvd_right ..
  obtain e | e := (Nat.dvd_prime prime.1).1 ((Subgroup.index_dvd_of_le le).trans d)
  · exact (mem c).1 (Subgroup.index_eq_one.1 e ▸ trivial)
  have eq : H = Γ.units := le.eq_of_not_lt fun l => (Subgroup.index_strictAnti l).not_ge (e ▸ Nat.le_of_dvd prime.1.pos d)
  let s : Finset k := insert 0 ((Γ.units : Set kˣ).toFinset.image (↑))
  have m x : x ∈ s ↔ x ∈ Γ := by
    obtain rfl | ⟨x, rfl⟩ := GroupWithZero.eq_zero_or_unit x
    · simpa [s, prime.1.ne_zero] using pow 0
    · simp [s, Units.val_inj, mem]
  have stable : s.image (· - a) = s := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun x h => (m _).2 <| by
    obtain rfl | ⟨x, rfl⟩ := GroupWithZero.eq_zero_or_unit x
    · simpa [prime.1.ne_zero] using norm 0
    · obtain ⟨c, rfl⟩ := eq.ge ((mem x).2 ((m _).1 h)); exact norm c) (s.card_image_of_injective sub_left_injective).ge
  have sum := congr(∑ x ∈ $stable, x)
  rw [Finset.sum_image sub_left_injective.injOn] at sum
  replace sum : (s.card : k) = 0 := by simpa [ne] using sum
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ Units.val_injective, ← Nat.card_eq_card_toFinset] at sum
  have all : ((Nat.card Γ.units * n + 1 : ℕ) : k) = 0 := by rw [← e, Subgroup.card_mul_index, ← Nat.card_eq_card_units_add_one]; simp
  rw [SetLike.coe_sort_coe] at sum; push_cast at sum all
  exact (one (by linear_combination n * sum - all)).elim

end

attribute [local instance] Ideal.Quotient.field
variable {ζ a b : 𝓞 K} {𝔭 𝔞 : Ideal (𝓞 K)} {ψ : Ideal (𝓞 K) → ZMod n}

variable (n) in
def symbol (ζ a : 𝓞 K) (𝔭 : Ideal (𝓞 K)) : ZMod n := index n (ζ : 𝓞 K ⧸ 𝔭) a

variable (K) in
def primes : Filter (Ideal (𝓞 K)) := away K ⊓ 𝓟 {𝔭 | 𝔭.IsMaximal}

variable (n K r) in
def chars : Submodule (ZMod n) (Ideal (𝓞 K) → ZMod n) where
  carrier := {ψ | (∀ {𝔞 𝔟}, Away r 𝔞 → Away r 𝔟 → ψ (𝔞 * 𝔟) = ψ 𝔞 + ψ 𝔟) ∧ ∀ {a}, ↑r ∣ a - 1 → ψ (span {a}) = 0}
  zero_mem' := by simp
  add_mem' h k := ⟨fun a b => by simp [h.1 a b, k.1 a b, add_add_add_comm], fun d => by simp [h.2 d, k.2 d]⟩
  smul_mem' _ _ h := ⟨fun a b => by simp [h.1 a b, mul_add], fun d => by simp [h.2 d]⟩

theorem chars_mono (d : r ∣ N) : chars K n r ≤ chars K n N := fun _ h => ⟨fun a b => h.1 (a.dvd d) (b.dvd d), fun k => h.2 ((Nat.cast_dvd_cast d).trans k)⟩

theorem vanishes (h : ψ ∈ chars K n r) (w : Away r 𝔞) (k : ∀ 𝔭, 𝔭.IsMaximal → 𝔞 ≤ 𝔭 → ψ 𝔭 = 0) : ψ 𝔞 = 0 := by
  induction 𝔞 using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simpa using h.1 w w
  | h₂ _ u => simpa [Ideal.isUnit_iff.1 u] using h.1 w w
  | h₃ 𝔞 𝔭 _ p ih =>
    obtain ⟨a, b⟩ := away_mul.1 w
    rw [h.1 a b, k 𝔭 ((isPrime_of_prime p).isMaximal p.ne_zero) (le_of_dvd (by simp)), ih b fun _ m l => k _ m ((le_of_dvd (by simp)).trans l), add_zero]

theorem away_iff_forall : Away r 𝔞 ↔ ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsMaximal → 𝔞 ≤ 𝔭 → ↑r ∉ 𝔭 :=
  ⟨fun h _ m l => (h.mono l).notMem m.ne_top, fun h => away_iff_isCoprime.2 (isCoprime_iff_sup_eq.2 (by_contra fun t =>
    let ⟨𝔭, m, l⟩ := exists_le_maximal _ t; h 𝔭 m (le_sup_left.trans l) (l (mem_sup_right (mem_span_singleton_self _)))))⟩

theorem mem_chars [IsTotallyComplex K] (l : 1 < r) : ψ ∈ chars K n r ↔ Ray r (Multiplicative.ofAdd <| ψ ·) :=
  ⟨fun h => ⟨l, h.1, fun d _ => h.2 d⟩, fun h => ⟨h.mul, fun d => h.ray d fun φ =>
    (IsTotallyComplex.complexEmbedding_not_isReal (Complex.ofRealHom.comp φ) (RingHom.ext fun _ => Complex.conj_ofReal _)).elim⟩⟩

theorem chars_congr (h : ψ ∈ chars K n r) (w : Away r (span {a})) (d : ↑r ∣ b - a) : ψ (span {b}) = ψ (span {a}) := by
  obtain ⟨_, m, k⟩ := away_iff.1 w
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 m
  have (a) (d : ↑r ∣ a * c - 1) : ψ (span {a}) + ψ (span {c}) = 0 := by
    obtain ⟨p, q⟩ := away_mul.1 (span_singleton_mul_span_singleton a c ▸ away_span d)
    rw [← h.1 p q, span_singleton_mul_span_singleton, h.2 d]
  linear_combination this b (by convert (d.mul_right c).add k using 1; ring) - this a k

variable (z : IsPrimitiveRoot ζ n)
include z

theorem symbol_mul (m : 𝔭.IsMaximal) (w : Away n 𝔭) (p : a ∉ 𝔭) (q : b ∉ 𝔭) : symbol n ζ (a * b) 𝔭 = symbol n ζ a 𝔭 + symbol n ζ b 𝔭 :=
  index_mul (z.idealQuotient_mk (mt absNorm_eq_one_iff.1 m.ne_top) w) (mt Quotient.eq_zero_iff_mem.1 p) (mt Quotient.eq_zero_iff_mem.1 q)

theorem symbol_pow (m : 𝔭.IsMaximal) (w : Away n 𝔭) (p : a ∉ 𝔭) (j : ℕ) : symbol n ζ (a ^ j) 𝔭 = j * symbol n ζ a 𝔭 := by
  induction j with
  | zero => simpa using symbol_mul z m w 𝔭.one_notMem 𝔭.one_notMem
  | succ j h => simp [pow_succ, symbol_mul z m w (mt (m.isPrime.mem_of_pow_mem j) p) p, h, add_mul]

omit z in
theorem eventually_good (p : a ≠ 0) : ∀ᶠ 𝔭 in primes K, 𝔭.IsMaximal ∧ Away n 𝔭 ∧ a ∉ 𝔭 :=
  eventually_inf_principal.2 (((eventually_away prime.1.pos).and (eventually_notMem p)).mono fun _ h m => ⟨m, h.1, h.2 m.ne_top⟩)

theorem exists_kummer (h : ∀ b, b ^ n ≠ a) : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L)
    (e : Gal(L/K) ≃* Multiplicative (ZMod n)), Matches e.toMonoidHom (.ofAdd <| symbol n ζ a ·) := by
  have irr := X_pow_sub_C_irreducible_of_prime (a := (a : K)) prime.1 fun b e => h ⟨b, .of_pow prime.1.pos (e ▸ a.2)⟩ (RingOfIntegers.ext e)
  have z' := z.map_of_injective RingOfIntegers.coe_injective
  obtain ⟨L, _, _, _⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra K L), IsSplittingField K L (X ^ n - C (a : K)) := ⟨SplittingField _, _, _, .splittingField _⟩
  have := IsSplittingField.finiteDimensional L (X ^ n - C (a : K))
  have := NumberField.of_module_finite K L
  have := isGalois_of_isSplittingField_X_pow_sub_C ⟨_, (mem_primitiveRoots prime.1.pos).2 z'⟩ irr L
  obtain ⟨α, e⟩ : ∃ α : 𝓞 L, α ^ n = algebraMap _ _ a := have e := rootOfSplitsXPowSubC_pow (n := n) (a : K) L
    ⟨⟨_, .of_pow prime.1.pos (e ▸ (algebraMap _ (𝓞 L) a).2)⟩, RingOfIntegers.ext e⟩
  refine ⟨L, _, ‹_›, _, ‹_›, autEquivZmod irr L z', (tendsto_under.eventually (eventually_inf_principal.1
    (eventually_good (n := n) (zero_pow (M₀ := 𝓞 K) prime.1.ne_zero ▸ h 0).symm))).mono fun P good _ g f => ?_⟩
  obtain ⟨m, w, p⟩ := good (IsMaximal.under _ P)
  obtain ⟨j, rfl⟩ := ((autEquivZmod irr L z').symm.surjective.comp (Multiplicative.ofAdd.surjective.comp ZMod.natCast_zmod_surjective)) g
  obtain ⟨d, card, eq⟩ := exists_index (z.idealQuotient_mk (mt absNorm_eq_one_iff.1 m.ne_top) w)
  refine .trans (congrArg _ ((eq _ (mt Quotient.eq_zero_iff_mem.1 p) j).2 (.symm (Ideal.Quotient.eq.2 (Ideal.mem_comap.2 ?_))))) (MulEquiv.apply_symm_apply ..).symm
  have act : (autEquivZmod irr L z').symm (.ofAdd j) • α = algebraMap _ _ (ζ ^ j) * α :=
    RingOfIntegers.ext ((autEquivZmod_symm_apply_natCast irr L congr(($e : L)) z' j).trans (Algebra.smul_def ..))
  have := frob_iff.1 f α
  rw [Function.comp_apply, Function.comp_apply, act, show absNorm _ = _ from card, pow_succ, pow_mul, e, ← sub_mul, ← map_pow, ← map_sub] at this
  exact (IsPrime.mem_or_mem inferInstance this).resolve_right fun k => p (Ideal.mem_comap.2 (e ▸ P.pow_mem_of_mem k n prime.1.pos))

theorem exists_root (h : symbol n ζ a =ᶠ[primes K] 0) : ∃ b, b ^ n = a := by
  by_contra! no
  obtain ⟨L, _, _, _, _, e, k⟩ := exists_kummer z no
  obtain ⟨P, ⟨m, -, f⟩, k, h⟩ := ((chebotarev (e.symm (.ofAdd 1))).and_eventually (Eventually.and k (tendsto_under.eventually (eventually_inf_principal.1 h)))).exists
  simpa [h (IsMaximal.under _ P), -ofAdd_zero] using k m _ f

private theorem lower (h : ψ ∈ chars K n r) (r0 : r ≠ 0) (eq : ∀ 𝔭, Away r 𝔭 → 𝔭.IsMaximal → ψ 𝔭 = symbol n ζ a 𝔭 ∧ Away n 𝔭 ∧ a ∉ 𝔭) (m : 𝔭.IsMaximal) (mem : ↑r ∈ 𝔭)
    (good : n * (n - 1) * a ∉ 𝔭) (k : ∀ x, Away r (span {x}) → x - 1 ∈ 𝔭 * 𝔞 → ψ (span {x}) = 0) (x) (w : Away r (span {x})) (d : x - 1 ∈ 𝔞) : ψ (span {x}) = 0 := by
  simp only [m.isPrime.mul_mem_iff_mem_or_mem, not_or] at good
  have pow {x} (w : Away r (span {x})) (j : ℕ) : ψ (span {x ^ j}) = j * ψ (span {x}) := by
    induction j with
    | zero => simpa using @h.2 1
    | succ j e => rw [← span_singleton_pow, pow_succ, h.1 (w.pow j) w, span_singleton_pow, e]; simp [add_mul]
  by_cases le : 𝔞 ≤ 𝔭
  · have p := CharP.char_is_prime (𝓞 K ⧸ 𝔭) (ringChar (𝓞 K ⧸ 𝔭))
    have q : ↑(ringChar (𝓞 K ⧸ 𝔭)) ∈ 𝔭 := Quotient.eq_zero_iff_mem.1 (by simp)
    generalize ringChar (𝓞 K ⧸ 𝔭) = j at p q
    obtain ⟨c, e⟩ := sq_dvd_add_pow_sub_sub (x - 1) 1 j
    refine (mul_eq_zero.1 (pow w j ▸ k _ (span_singleton_pow x j ▸ w.pow j) ?_)).resolve_left fun e =>
      good.1.1 ((Nat.prime_dvd_prime_iff_eq prime.1 p).1 ((ZMod.natCast_eq_zero_iff ..).1 e) ▸ q)
    convert mul_mem_mul (add_mem q (𝔭.mul_mem_left c (le d))) d using 1
    simp only [one_pow, sub_add_cancel] at e; linear_combination e
  obtain ⟨Q, cop, fac⟩ := eq_prime_pow_mul_coprime (I := span {(r : 𝓞 K)}) (by simpa) 𝔭
  obtain ⟨t, tm, y, ym, sum⟩ := isCoprime_iff_exists.1 ((isCoprime_iff_sup_eq.2 cop).mul_right (isCoprime_iff_sup_eq.2 (m.out.2 _ (left_lt_sup.2 le))))
  replace sum : (y : 𝓞 K ⧸ 𝔭) = 1 := by simpa [Quotient.eq_zero_iff_mem.2 tm] using congrArg (Ideal.Quotient.mk 𝔭) sum
  have off {u} (d : y ∣ u - 1) (ne : (u : 𝓞 K ⧸ 𝔭) ≠ 0) : Away r (span {u}) := by
    rw [away_iff_isCoprime, fac]
    refine .mul_right (.pow_right (isCoprime_iff_sup_eq.2 (m.out.2 _ (left_lt_sup.2 ?_))).symm)
      (isCoprime_iff_exists.2 ⟨u, mem_span_singleton_self u, _, Q.neg_mem (Q.mem_of_dvd d (mul_le_inf ym).1), by ring⟩)
    simpa [Quotient.eq_zero_iff_mem] using ne
  have lift : ∀ c : 𝓞 K ⧸ 𝔭, ∃ u, y ∣ u - 1 ∧ u = c := Ideal.Quotient.mk_surjective.forall.2 fun c => ⟨y * (c - 1) + 1, by simp, by simp [sum]⟩
  let Γ : Submonoid (𝓞 K ⧸ 𝔭) :=
    { carrier := {c | c ≠ 0 → ∃ u, y ∣ u - 1 ∧ u = c ∧ ψ (span {u}) = 0}
      one_mem' _ := ⟨1, by simp, rfl, h.2 (by simp)⟩
      mul_mem' f g ne := by
        obtain ⟨s, t⟩ := mul_ne_zero_iff.1 ne
        obtain ⟨⟨u, d, rfl, p⟩, v, e, rfl, q⟩ := And.intro (f s) (g t)
        exact ⟨u * v, by simpa using dvd_mul_sub_mul d e, rfl, by rw [← span_singleton_mul_span_singleton, h.1 (off d s) (off e t), p, q, add_zero]⟩ }
  have x0 : (x : 𝓞 K ⧸ 𝔭) ≠ 0 := fun e => away_iff_forall.1 w 𝔭 m (by simpa [Quotient.eq_zero_iff_mem] using e) mem
  obtain ⟨u, dvd, e, zero⟩ := norms_generate (n := n) Γ (mt Quotient.eq_zero_iff_mem.1 good.2) (mt Ideal.Quotient.eq.1 good.1.2) (fun c ne => by
      obtain ⟨u, d, rfl⟩ := lift c
      exact ⟨u ^ n, d.trans (sub_one_dvd_pow_sub_one ..), rfl, by simp [pow (off d (ne_zero_pow prime.1.ne_zero ne))]⟩) (fun c ne => by
      obtain ⟨u, d, rfl⟩ := lift c
      replace d : y ∣ u ^ n - a * y ^ n - 1 := sub_right_comm (u ^ n) .. ▸ (d.trans (sub_one_dvd_pow_sub_one ..)).sub ((dvd_pow_self y prime.1.ne_zero).mul_left a)
      have w := off d (by simpa [sum])
      refine ⟨_, d, by simp [sum], vanishes h w fun 𝔮 m l => ?_⟩
      obtain ⟨e, w, p⟩ := eq 𝔮 (w.mono l) m
      rw [span_singleton_le_iff_mem] at l
      have q : y ∉ 𝔮 := fun k => 𝔮.one_notMem ((𝔮.sub_mem_iff_right l).1 (𝔮.mem_of_dvd d k))
      have q' := mt (m.isPrime.mem_of_pow_mem n) q
      have s : u ∉ 𝔮 := fun k => m.isPrime.mul_notMem p q' ((𝔮.sub_mem_iff_right (𝔮.pow_mem_of_mem k n prime.1.pos)).1 l)
      have : symbol n ζ (u ^ n) 𝔮 = symbol n ζ (a * y ^ n) 𝔮 := congrArg _ (Ideal.Quotient.eq.2 l)
      simpa [e, symbol_mul z m w p q', symbol_pow z m w, q, s] using this.symm) (Units.mk0 _ x0)⁻¹ (Units.ne_zero _)
  have v := off dvd (e ▸ Units.ne_zero _)
  have := k (x * u)
  rw [← span_singleton_mul_span_singleton, h.1 w v, zero, add_zero, mul_eq_inf_of_coprime (m.out.2 _ (left_lt_sup.2 le))] at this
  exact this (w.mul v) ⟨Ideal.Quotient.eq.1 (by simp [e, x0]), by simpa using 𝔞.mul_sub_mul_mem d (𝔞.mem_of_dvd dvd (mul_le_inf ym).2)⟩

omit z prime in
private theorem exists_universal (l : 1 < r) : ∃ (A : Type) (_ : CommMonoid A) (f : Ideal (𝓞 K) → A), Ray r f ∧ ∀ 𝔞, f 𝔞 = 1 → ∃ x : 𝓞 K, ↑r ∣ x - 1 ∧ 𝔞 = span {x} := by
  have mul {x y : 𝓞 K} (p : ↑r ∣ x - 1) (q : ↑r ∣ y - 1) : ↑r ∣ x * y - 1 := by simpa using dvd_mul_sub_mul p q
  let c : Con (Ideal (𝓞 K)) := ⟨⟨fun 𝔞 𝔟 => ∃ x y : 𝓞 K, ↑r ∣ x - 1 ∧ ↑r ∣ y - 1 ∧ span {x} * 𝔞 = span {y} * 𝔟, fun _ => ⟨1, 1, by simp⟩, fun ⟨x, y, p, q, e⟩ => ⟨y, x, q, p, e.symm⟩,
    fun ⟨x, y, p, q, e⟩ ⟨u, v, s, t, f⟩ => ⟨_, _, mul s p, mul q t, by simp only [← span_singleton_mul_span_singleton, mul_assoc, e, ← f]; ring⟩⟩,
    fun ⟨x, y, p, q, e⟩ ⟨u, v, s, t, f⟩ => ⟨_, _, mul p s, mul q t, by simp only [← span_singleton_mul_span_singleton]; rw [mul_mul_mul_comm, e, f]; ring⟩⟩
  refine ⟨_, inferInstance, c.mk', ⟨l, fun _ _ => rfl, fun d _ => c.eq.2 ⟨1, _, by simp, d, by simp⟩⟩, fun 𝔞 e => ?_⟩
  obtain ⟨x, y, p, q, e⟩ := c.eq.1 e
  rw [mul_one] at e
  obtain ⟨u, rfl⟩ : x ∣ y := span_singleton_le_span_singleton.1 (le_of_dvd ⟨_, e.symm⟩)
  exact ⟨u, by convert q.sub (p.mul_right u) using 1; ring, mul_left_cancel₀ ((away_span p).ne_bot l) (e.trans (span_singleton_mul_span_singleton ..).symm)⟩

theorem exists_char [IsTotallyComplex K] (ne : a ≠ 0) (l : 1 < N) (bad : ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsMaximal → n * (n - 1) * a ∈ 𝔭 → ↑N ∈ 𝔭) :
    ∃ j, ∃ ψ ∈ chars K n (N ^ j), ψ =ᶠ[primes K] symbol n ζ a := by
  by_cases! root : ∃ b, b ^ n = a
  · obtain ⟨b, rfl⟩ := root
    exact ⟨0, 0, zero_mem _, (eventually_good (n := n) (ne_zero_pow prime.1.ne_zero ne)).mono fun _ ⟨m, w, p⟩ => by simp [symbol_pow z m w p]⟩
  obtain ⟨s, ψ, ray, eq⟩ : ∃ (s : ℕ) (ψ : Ideal (𝓞 K) → ZMod n), Ray s (Multiplicative.ofAdd <| ψ ·) ∧ ψ =ᶠ[primes K] symbol n ζ a := by
    obtain ⟨L, _, _, _, _, e, k⟩ := exists_kummer z root
    have := isCyclic_of_injective _ (QuotientGroup.kerLift_injective e.toMonoidHom)
    obtain ⟨s, ψ, ray, h⟩ := reciprocity e.toMonoidHom
    refine ⟨s, (ψ · |>.toAdd), ray, eventually_inf_principal.2 ((eventually_above (Eventually.and h k)).mono fun 𝔭 above max => ?_)⟩
    obtain ⟨P, ⟨h, k⟩, m, rfl, g, f⟩ := above max
    exact (h m g f).trans (k m g f).symm
  obtain ⟨t, t0, good⟩ := eventually_inf_principal.1 (Eventually.and eq ((eventually_good (n := n) ne).mono fun _ => And.right))
  have r0 := Nat.mul_pos ray.one_lt.pos t0
  have h := chars_mono (dvd_mul_right s t) ((mem_chars ray.one_lt).2 ray)
  let P (𝔞 : Ideal (𝓞 K)) := ∀ x, Away (s * t) (span {x}) → x - 1 ∈ 𝔞 → ψ (span {x}) = 0
  have step (𝔞 : Ideal (𝓞 K)) : ↑(s * t) ∈ 𝔞 → ∀ j : ℕ, P (𝔞 * span {(N : 𝓞 K)} ^ j) → ∃ j : ℕ, P (span {(N : 𝓞 K)} ^ j) := by
    induction 𝔞 using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact fun m => (r0.ne' (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 m))).elim
    | h₂ _ u => exact fun _ j k => ⟨j, by rwa [Ideal.isUnit_iff.1 u, top_mul] at k⟩
    | h₃ 𝔞 𝔭 _ p ih =>
      intro mem j k
      have m := (isPrime_of_prime p).isMaximal p.ne_zero
      by_cases c : ↑N ∈ 𝔭
      · exact ih (mul_le_inf mem).2 (j + 1) fun x w d => k x w (le_of_dvd (by rw [pow_succ', ← mul_assoc, mul_comm 𝔭]; gcongr; simpa) d)
      · exact ih (mul_le_inf mem).2 j (lower z h r0.ne' (fun _ w => good _ (w.dvd (by simp))) m (mul_le_inf mem).1 (mt (bad 𝔭 m) c) (mul_assoc 𝔭 .. ▸ k))
  obtain ⟨j, k⟩ := step _ (mem_span_singleton_self _) 0 fun x _ d => h.2 (mem_span_singleton.1 (mul_le_inf d).1)
  obtain ⟨A, _, f, u, one⟩ := exists_universal (K := K) (Nat.one_lt_pow j.succ_ne_zero l)
  obtain ⟨χ, mul, e⟩ := exists_factor u ray ((eventually_away r0).mono fun 𝔭 w _ e => by
    obtain ⟨x, d, rfl⟩ := one 𝔭 e
    exact k x w (by rw [span_singleton_pow, mem_span_singleton]; exact .trans (by simp [pow_succ]) d))
  refine ⟨j + 1, fun 𝔞 => (χ (f 𝔞)).toAdd, (mem_chars u.one_lt).2 ⟨u.one_lt, fun a b => (congrArg χ (u.mul a b)).trans (mul _ ⟨_, a, rfl⟩ _ ⟨_, b, rfl⟩), fun d p => ?_⟩,
    .trans (e.filter_mono inf_le_left) eq⟩
  simpa [u.ray d p] using mul 1 (one_mem _) 1 (one_mem _)

end Takagi
