import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.ExponentBound.QuadraticTowers

namespace FormsAsCovers.Summit.Tempered.Quarter

open NumberField Module Finset Filter
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] {S : Finset (Ideal (𝓞 K))} {P : Ideal (𝓞 K)} {M Q p : ℕ} {π x : 𝓞 K}

def supported (S : Finset (Ideal (𝓞 K))) : Submonoid (𝓞 K) where
  carrier := {u | ∀ P : Ideal _, P.IsPrime → u ∈ P → P ∈ S}
  mul_mem' a b P h m := (h.mem_or_mem m).elim (a P h) (b P h)
  one_mem' _ h m := (h.one_notMem m).elim

theorem ne_of_supported (h : ∀ P ∈ S, Prime P) (m : x ∈ supported S) : x ≠ 0 := fun e => (h _ (m ⊥ inferInstance e)).ne_zero rfl

variable [NumberField K]

theorem exists_classes (h : ∀ P ∈ S, Prime P) : ∃ (ι : Type) (_ : Fintype ι) (u : ι → 𝓞 K), Fintype.card ι = 2 ^ #S ∧ (∀ i, u i ∈ supported S) ∧
    Pairwise fun i k => ¬IsSquare (u i * u k : K) := by
  induction S using Finset.induction with
  | empty => exact ⟨Unit, inferInstance, 1, rfl, fun _ => one_mem _, Subsingleton.pairwise⟩
  | insert P S out ih =>
    have pr := h P (mem_insert_self ..); have pr' := Ideal.isPrime_of_prime pr
    obtain ⟨ι, _, u, card, mem, apart⟩ := ih fun _ m => h _ (mem_insert_of_mem m)
    have mem' i : u i ∈ supported (insert P S) := fun R a b => mem_insert_of_mem (mem i R a b)
    obtain ⟨w, ⟨sw, on⟩, least⟩ := exists_minimalFor_of_wellFoundedLT (fun w => w ∈ supported (insert P S) ∧ w ∈ P) (fun w => multiplicity P (.span {w})) <| by
      obtain ⟨w, e⟩ := (ClassGroup.mk0_eq_one_iff _).1 ((map_pow ClassGroup.mk0 (⟨P, mem_nonZeroDivisors_of_ne_zero pr.ne_zero⟩ : (Ideal (𝓞 K))⁰) _).trans pow_card_eq_one)
      change P ^ _ = .span {w} at e
      exact ⟨w, fun R a b => (pr'.isMaximal pr.ne_zero).eq_of_le a.ne_top (a.le_of_pow_le (e.trans_le ((Ideal.span_singleton_le_iff_mem _).2 b))) ▸ mem_insert_self ..,
        Ideal.pow_le_self Fintype.card_ne_zero (e.ge (Ideal.mem_span_singleton_self w))⟩
    have ne := ne_of_supported h sw
    have fin {a} (m : a ∈ supported _) : FiniteMultiplicity P (.span {a}) := .of_prime_left pr (by simpa using ne_of_supported h m)
    have ord {a b : 𝓞 K} (x : a ≠ 0) (y : b ≠ 0) : multiplicity P (.span {a * b}) = multiplicity P (.span {a}) + multiplicity P (.span {b}) := by
      rw [← Ideal.span_singleton_mul_span_singleton]; exact multiplicity_mul pr (.of_prime_left pr (by simp [x, y]))
    have mixed i k : ¬IsSquare (u i * u k * w : K) := fun ⟨x, e⟩ => by
      obtain ⟨x, rfl⟩ := exists_root (b := u i * u k * w) ((sq x).trans e.symm)
      replace e : u i * u k * w = x * x := RingOfIntegers.ext e
      have sx : x ∈ supported (insert P S) := fun R a b => mul_mem (mul_mem (mem' i) (mem' k)) sw R a (e ▸ R.mul_mem_left _ b)
      have le := least ⟨sx, or_self_iff.1 (pr'.mem_or_mem (e ▸ P.mul_mem_left _ on))⟩
      have sum := ord (ne_of_supported h (mul_mem (mem' i) (mem' k))) ne
      rw [e, ord (ne_of_supported h sx) (ne_of_supported h sx), (multiplicity_eq_zero (b := Ideal.span {u i * u k}) (fin (mul_mem (mem' i) (mem' k)))).2 fun d =>
        out (mul_mem (mem i) (mem k) P pr' (Ideal.dvd_span_singleton.1 d))] at sum
      have := (multiplicity_eq_zero (fin sw)).not_left.2 (Ideal.dvd_span_singleton.2 on)
      dsimp only at le; omega
    refine ⟨ι ⊕ ι, inferInstance, Sum.elim u (u · * w), by simp [card, out]; ring, Sum.forall.2 ⟨mem', fun i => mul_mem (mem' i) sw⟩, ?_⟩
    have : (w : K) ≠ 0 := by simpa
    rintro (i | i) (k | k) d s
    · exact apart (mt (congrArg _) d) s
    · exact mixed i k (by simpa [mul_assoc] using s)
    · exact mixed i k (by simpa [mul_right_comm] using s)
    · exact apart (mt (congrArg _) d) (by convert s.div (.mul_self (w : K)) using 1; simp only [Sum.elim_inr, map_mul]; field_simp)

theorem absNorm_nat (n : ℕ) : (Ideal.span {(n : 𝓞 K)}).absNorm = n ^ finrank ℚ K := by rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]

theorem prime_of_mem (pr : p.Prime) (h : P.IsPrime ∧ (p : 𝓞 K) ∈ P) : Prime P := Ideal.prime_of_isPrime (fun e => pr.ne_zero (by simpa [e] using h.2)) h.1

omit [NumberField K] in
theorem notMem_of_coprime {a : ℕ} (h : P.IsPrime ∧ (p : 𝓞 K) ∈ P) (co : p.Coprime a) : (a : 𝓞 K) ∉ P := fun m =>
  let ⟨_, _, e⟩ := co.cast (R := 𝓞 K); h.1.one_notMem (e ▸ add_mem (P.mul_mem_left _ h.2) (P.mul_mem_left _ m))

theorem exists_simple (pr : p.Prime) (card : finrank ℚ K ≤ #S) (h : ∀ P ∈ S, P.IsPrime ∧ (p : 𝓞 K) ∈ P) (m : P ∈ S) : ∃ s ∉ P, .span {s} * P ≤ .span {(p : 𝓞 K)} := by
  have prime P m := prime_of_mem pr (h P m)
  obtain ⟨J, e⟩ := prod_primes_dvd _ prime fun P m => Ideal.dvd_span_singleton.2 (h P m).2
  have norm := congrArg Ideal.absNorm e
  rw [absNorm_nat, map_mul, map_prod] at norm
  have low := (Nat.pow_le_pow_right pr.pos card).trans <| pow_card_le_prod S Ideal.absNorm p fun P m => by
    obtain ⟨_ | k, -, e⟩ := (Nat.dvd_prime_pow pr).1 (norm ▸ (dvd_prod_of_mem _ m).mul_right _)
    exacts [((h P m).1.ne_top (Ideal.absNorm_eq_one_iff.1 e)).elim, e ▸ Nat.le_self_pow (by simp) _]
  have := pow_pos pr.pos (finrank ℚ K)
  rw [(Ideal.absNorm_eq_one_iff (I := J)).1 (by nlinarith), Ideal.mul_top, ← prod_erase_mul _ _ m] at e
  obtain ⟨s, a, b⟩ := SetLike.not_le_iff_exists.1 fun l : ∏ R ∈ S.erase P, R ≤ P =>
    let ⟨R, k, d⟩ := (prime P m).exists_mem_finset_dvd (Ideal.dvd_iff_le.2 l)
    ne_of_mem_erase k ((prime_dvd_prime_iff_eq (prime P m) (prime R (mem_of_mem_erase k))).1 d).symm
  exact ⟨s, b, e ▸ Ideal.mul_mono_left ((Ideal.span_singleton_le_iff_mem _).2 a)⟩

theorem exists_power (pr : Prime P) (on : π ∈ P) (simple : ∃ s ∉ P, .span {s} * P ≤ .span {π}) (ne : x ≠ 0) : ∃ b ∉ P, ∃ (k : ℕ) (r : 𝓞 K), x * b = π ^ k * r ^ 2 := by
  obtain ⟨⟨s, out, le⟩, k, I, free, e⟩ := And.intro simple (WfDvdMonoid.max_power_factor (a₀ := Ideal.span {x}) (by simpa) pr.irreducible)
  obtain ⟨i, mi, ni⟩ := SetLike.not_le_iff_exists.1 (mt Ideal.dvd_iff_le.2 free)
  obtain ⟨w, ew⟩ := Ideal.mem_span_singleton.1 (e.ge (Ideal.mul_mem_mul (Ideal.pow_mem_pow on k) mi))
  replace le := pow_le_pow_left' le k
  rw [mul_pow, Ideal.span_singleton_pow, Ideal.span_singleton_pow] at le
  obtain ⟨r, er⟩ := Ideal.mem_span_singleton.1 (le (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.dvd_span_singleton.1 ⟨I, e⟩)))
  have pr := Ideal.isPrime_of_prime pr
  replace out := mt (pr.mem_of_pow_mem k) out
  refine ⟨s ^ k * r, pr.mul_notMem out fun m => pr.mul_notMem out ni (P.mem_of_dvd ⟨w, mul_left_cancel₀ ne ?_⟩ m), k, r, by linear_combination r * er⟩
  linear_combination i * er + r * ew

theorem exists_congruent (pos : 0 < M) (h : ∀ P ∈ S, Prime P ∧ (M : 𝓞 K) ∉ P) : ∃ (ι : Type) (_ : Fintype ι) (u : ι → 𝓞 K),
    2 ^ #S ≤ Fintype.card ι * M ^ finrank ℚ K ∧ (∀ i, u i ∈ supported S ∧ (M : 𝓞 K) ∣ u i - 1) ∧ Pairwise fun i k => ¬IsSquare (u i * u k : K) := by
  obtain ⟨ι, _, u, card, mem, apart⟩ := exists_classes fun P m => (h P m).1
  let f := Ideal.Quotient.mk (.span {(M : 𝓞 K)})
  have size : Nat.card (𝓞 K ⧸ Ideal.span {(M : 𝓞 K)}) = _ := absNorm_nat M
  have := Nat.finite_of_card_ne_zero (size.trans_ne (by positivity)); have := Fintype.ofFinite (𝓞 K ⧸ Ideal.span {(M : 𝓞 K)})
  have : Nonempty ι := Fintype.card_pos_iff.1 (by simp [card])
  obtain ⟨o, best⟩ := Finite.exists_max fun o => #{i | f (u i) = f (u o)}
  obtain ⟨a, b, e⟩ : IsCoprime (u o) M := (Ideal.isCoprime_span_singleton_iff ..).1 <| Ideal.coprime_of_no_prime_ge fun P a b pr =>
    (h P (mem o P pr (a (Ideal.mem_span_singleton_self _)))).2 (b (Ideal.mem_span_singleton_self _))
  obtain ⟨k, pk, one⟩ := (IsUnit.of_mul_eq_one_right (b := f (u o)) (f a) (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ⟨-b, by linear_combination e⟩))).isOfFinOrder.exists_pow_eq_one
  refine ⟨{i // f (u i) = f (u o)}, inferInstance, (u ·.1 * u o ^ (k - 1)), ?_, fun i => ⟨mul_mem (mem _) (pow_mem (mem o) _), Ideal.mem_span_singleton.1
    (Ideal.Quotient.eq.1 (show f _ = 1 by rw [map_mul, map_pow, i.2, mul_pow_sub_one pk.ne', one]))⟩, fun i j d s => apart (Subtype.val_injective.ne d) ?_⟩
  · rw [← card, ← size, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact (card_le_mul_card_image (f := fun i => f (u i)) univ _ (forall_mem_image.2 fun i _ => best i)).trans (Nat.mul_le_mul_left _ (card_le_univ _))
  have : (u o : K) ≠ 0 := by simpa using ne_of_supported (fun P m => (h P m).1) (mem o)
  convert s.div (.mul_self (u o ^ (k - 1) : K)) using 1; simp only [map_mul, map_pow]; field_simp

theorem Tower.grow {s : Finset ℕ} (pos : 0 < M) (big : ∀ p ∈ s, p.Prime ∧ 4 * M < p) (T : Tower (M * ∏ p ∈ s, p) Q) :
    ∃ U : Tower M ((∏ p ∈ s, p) * (4 * M) * Q), IsTotallyComplex U.E ∧ (2 ^ #s) ^ finrank ℚ T.E ≤ finrank ℚ U.E * (4 * M) ^ finrank ℚ T.E := by
  have co {p k : ℕ} m (a : 0 < k) (b : k ≤ 4 * M) : p.Coprime k := Nat.coprime_of_lt_prime a.ne' (b.trans_lt (big p m).2) (big p m).1
  obtain ⟨k, lt, dvd⟩ : ∃ k < 4 * M, 4 * M ∣ (∏ p ∈ s, p) * k + 1 :=
    (Nat.exists_mul_mod_eq_of_coprime (4 * M - 1) (Nat.Coprime.prod_left fun p m => co m (by omega) le_rfl) (by omega)).imp fun k => .imp_right fun e =>
      ((Nat.ModEq.add_right 1 e).dvd_iff dvd_rfl).2 (dvd_of_eq (by omega))
  have ne : (∏ p ∈ s, p) * k ≠ 0 := fun e => by simp [e] at dvd
  choose! S card spec using fun p m => T.splits p (big p m).1 ((dvd_prod_of_mem _ m).mul_left _)
  have good : ∀ P ∈ s.biUnion S, Prime P ∧ ((4 * M : ℕ) : 𝓞 T.E) ∉ P := fun P h =>
    let ⟨p, m, h⟩ := mem_biUnion.1 h; ⟨prime_of_mem (big p m).1 (spec p m P h), notMem_of_coprime (spec p m P h) (co m (by omega) le_rfl)⟩
  obtain ⟨ι, _, u, many, mem, apart⟩ := exists_congruent (by omega) good
  have nonzero i := ne_of_supported (fun P m => (good P m).1) (mem i).1
  generalize en : (∏ p ∈ s, p) * k = n at dvd ne
  obtain ⟨U, j, root⟩ := (T.weaken (dvd_mul_right ..) le_rfl).adjoin (u := -n) (by rw [← neg_add', dvd_neg]; simpa using Nat.cast_dvd_cast (α := 𝓞 T.E) dvd) ne
    (neg_mem_iff.1 (Ideal.subset_span (IsSquare.mul_self _)))
  replace root : IsSquare (-n : U.E) := by simpa using root
  obtain ⟨V, l, roots⟩ := U.adjoin_all (image (fun i => RingOfIntegers.mapRingHom j (u i)) univ) <| forall_mem_image.2 fun i _ =>
    ⟨by simpa [map_ofNat] using map_dvd (RingOfIntegers.mapRingHom j) (mem i).2, by_contra fun no => by
      obtain ⟨R, max, le⟩ := Ideal.exists_le_maximal _ no
      have all (b : 𝓞 T.E) (h : IsSquare (j (u i * b : 𝓞 T.E))) : b ∈ R.comap (RingOfIntegers.mapRingHom j) := le (Ideal.subset_span (by simpa using h))
      have on := (mem i).1 _ inferInstance (all (u i) (by simp))
      generalize R.comap (RingOfIntegers.mapRingHom j) = P at all on
      obtain ⟨p, m, h⟩ := mem_biUnion.1 on
      rw [← mul_prod_erase _ _ m, mul_assoc] at en
      obtain ⟨a, out, le⟩ := exists_simple (big p m).1 (card p m) (spec p m) h
      have rest := notMem_of_coprime (spec p m P h) ((Nat.Coprime.prod_right (t := s.erase p) fun q k =>
        (Nat.coprime_primes (big p m).1 (big q (mem_of_mem_erase k)).1).2 (ne_of_mem_erase k).symm).mul_right (co m (Nat.pos_of_ne_zero fun e => ne (by simp [← en, e])) lt.le))
      generalize (∏ q ∈ s.erase p, q) * k = r at en rest
      obtain ⟨b, out, t, c, e⟩ := exists_power (π := -n) (good P on).1 (P.mem_of_dvd (by simp [← en]) (spec p m P h).2) ⟨_, (spec p m P h).1.mul_notMem out rest, by
        rw [Ideal.span_singleton_neg, ← en, Nat.cast_mul, ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton, mul_right_comm]
        exact Ideal.mul_mono_left le⟩ (nonzero i)
      exact out (all b (by simpa [e] using (root.pow t).mul (.sq (j c))))⟩
  refine ⟨V.weaken dvd_rfl (by rw [← en]; gcongr), ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.1 fun real => ne (by
    simpa using ((root.map l).map (InfinitePlace.embedding_of_isReal real)).nonneg)⟩, le_trans ?_ (many.trans (Nat.mul_le_mul_right _
      (card_le_finrank (l.comp j) (u ·) (by simpa using nonzero) apart fun i => roots _ (mem_image_of_mem _ (mem_univ i)))))⟩
  rw [← pow_mul, card_biUnion fun p m q k d => disjoint_left.2 fun P a b =>
    notMem_of_coprime (spec p m P a) ((Nat.coprime_primes (big p m).1 (big q k).1).2 d) (spec q k P b).2]
  exact Nat.pow_le_pow_right two_pos (card_nsmul_le_sum _ _ _ card)

theorem exists_primes (pos : 0 < M) (t : ℕ) : ∃ s : Finset ℕ, #s = t ∧ ∀ p ∈ s, (p.Prime ∧ M < p) ∧ p ≤ 2 ^ t * M := by
  induction t with
  | zero => exact ⟨∅, by simp⟩
  | succ t i =>
    obtain ⟨⟨s, card, h⟩, p, pr, lo, hi⟩ := And.intro i (Nat.bertrand (2 ^ t * M) (by positivity))
    exact ⟨cons p s fun m => lo.not_ge (h p m).2, by rw [card_cons, card], (forall_mem_cons ..).2
      ⟨⟨⟨pr, lo.trans_le' (Nat.le_mul_of_pos_left _ (by simp))⟩, hi.trans_eq (by ring)⟩, fun q m => ⟨(h q m).1, (h q m).2.trans (by gcongr <;> simp)⟩⟩⟩

theorem exists_grow (pos : 0 < M) : ∃ N > 0, ∃ c, ∀ {Q} (T : Tower N Q), ∃ U : Tower M (c * Q), IsTotallyComplex U.E ∧ 2 ^ finrank ℚ T.E ≤ finrank ℚ U.E := by
  obtain ⟨s, card, h⟩ := exists_primes (M := 4 * M) (by omega) (2 * (4 * M))
  refine ⟨_, mul_pos pos (prod_pos fun p m => (h p m).1.1.pos), _, fun T => (T.grow pos fun p m => (h p m).1).imp fun U => .imp_right fun le =>
    Nat.le_of_mul_le_mul_right (le.trans' ?_) (by positivity)⟩
  rw [← mul_pow, ← card]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

theorem exists_tower (A : ℕ) : ∃ Q ≥ 2, ∃ T : Tower 1 Q, IsTotallyComplex T.E ∧ 2 ^ Q ^ A ≤ finrank ℚ T.E := by
  obtain ⟨N, pN, c, last⟩ := exists_grow one_pos
  obtain ⟨M, pM, b, second⟩ := exists_grow pN
  obtain ⟨t, big, one, l₁, l₂⟩ := (((tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).const_mul (3 * A * (4 * M) : ℝ)).eventually_le_const (u := 1) (by simp)).and
    ((eventually_ge_atTop 1).and ((eventually_ge_atTop (4 * M)).and (eventually_ge_atTop (c * b * (4 * M))))) |>.exists
  rw [← mul_div_assoc, div_le_one (by simp)] at big; norm_cast at big
  obtain ⟨s, card, h⟩ := exists_primes (M := 4 * M) (by omega) t
  obtain ⟨T, -, first⟩ := Tower.grow (Q := 1) pM (fun p m => (h p m).1) ⟨ℚ, .rat, fun p pr _ =>
    let ⟨P, max, le⟩ := Ideal.exists_le_maximal (.span {(p : 𝓞 ℚ)}) fun e => pr.ne_one (by simpa [e] using (absNorm_nat (K := ℚ) p).symm)
    ⟨{P}, by simpa [max.isPrime] using le⟩, by simp⟩
  obtain ⟨U, -, second⟩ := second T
  obtain ⟨V, complex, last⟩ := last U
  refine ⟨2 ^ (3 * t ^ 2), Nat.le_self_pow (by positivity) _, V.weaken dvd_rfl ?_, complex, last.trans' (Nat.pow_le_pow_right two_pos (second.trans' ?_))⟩
  · have := prod_le_pow_card s id (2 ^ t * 2 ^ t) fun p m => (h p m).2.trans (Nat.mul_le_mul_left _ (l₁.trans Nat.lt_two_pow_self.le))
    refine le_of_eq_of_le (by simp only [id]; ring) ((Nat.mul_le_mul (l₂.trans Nat.lt_two_pow_self.le) this).trans ?_)
    rw [card, ← pow_add, ← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by nlinarith only [one])
  replace first : 2 ^ t ≤ finrank ℚ T.E * (4 * M) := by simpa [card] using first
  rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (Nat.le_of_mul_le_mul_right (c := 4 * M) (by linarith) (by omega))

end FormsAsCovers.Summit.Tempered.Quarter
