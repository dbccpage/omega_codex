import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Approximation.Fibres
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Approximation.Roots

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Reference.Approx
open Filter MvPolynomial Finset Fibres Real

theorem isPrime_of_map {m : ℕ} {I : Ideal (MvPolynomial (Fin m) ℚ)} (H : (I.map (MvPolynomial.map (algebraMap ℚ Qbar))).IsPrime) :
    I.IsPrime := by
  let _ := algebraMvPolynomial (σ := Fin m) (R := ℚ) (S := Qbar)
  have := Module.FaithfullyFlat.of_linearEquiv _ _
    (Algebra.IsPushout.equiv ℚ (MvPolynomial (Fin m) ℚ) Qbar (MvPolynomial (Fin m) Qbar)).symm.toLinearEquiv
  rw [← I.comap_map_eq_self_of_faithfullyFlat (B := MvPolynomial (Fin m) Qbar)]
  exact H.comap _

theorem approximation_of (hil : Hilbert) (fam : ∀ (m : ℕ) (I : Ideal (MvPolynomial (Fin m) ℚ)),
    Algebra.Smooth ℚ (MvPolynomial (Fin m) ℚ ⧸ I) → (I.map (MvPolynomial.map (algebraMap ℚ Qbar))).IsPrime →
    ∃ (e : ℕ) (h : Fin e → _) (D : _), Integral I h ∧ (∀ᶠ v in large, Discriminants I h D v) ∧ ∀ᶠ v in large, Lifts I h v) :
    Approximation := by
  intro m I smooth prime
  obtain ⟨e, h, D, int, disc, lift⟩ := fam m I smooth prime
  obtain ⟨d, degree⟩ := index_le int
  choose P monic root using id int
  choose A hA using fun k => height_root (monic k)
  choose B hB using logSum_eval (σ := Par e m)
  obtain ⟨b, hb⟩ := large_iff.1 (disc.and ((exists_class disc lift).and (eventually_all.2 fun k => large_root (monic k))))
  refine ⟨b, fun ι _ w z N o inj hw => ?_⟩
  have := Fintype.ofFinite ι
  choose a ha using fun i => (hb _ (hw i).1).2.1 _ (hw i).2
  obtain ⟨a', ha'⟩ := exists_modEq_all univ (fun i j n => (Nat.coprime_primes (hw i).2.prime (hw j).2.prime).2 (inj.ne n)) a
  let n := ∏ i, (w i).p
  have n0 : 0 < n := prod_pos fun i _ => (hw i).2.prime.pos
  obtain ⟨q, c, q0, cop, hc⟩ := classes_iff.1 (transitive hil prime int o) n n0
  obtain ⟨c', hc'⟩ := exists_modEq cop c a'
  have big (r : ℝ) : ∀ᶠ C : ℕ in atTop, r ≤ C := tendsto_natCast_atTop_atTop.eventually_ge_atTop r
  obtain ⟨C, Cn, CA, CB⟩ := ((eventually_gt_atTop (b + d + q * n + 2)).and ((big (1 + 2 * ∑ k, A k)).and
    ((eventually_all_finset D).2 fun Δ _ => big (Galois.logSum (range b) + 2 * B Δ)))).exists
  refine ⟨C, fun v y le rat => ?_⟩
  have p := rat.prime
  obtain ⟨r, hr⟩ := (hb v (by omega)).2.1 y rat
  obtain ⟨s, hs⟩ := exists_modEq (q := v.p) (r := q * n) (Nat.coprime_of_lt_prime (by positivity) (by omega) p) r c'
  have p0 := p.pos
  let t (i) := s i % (v.p * (q * n))
  have ts (i) : t i ≡ s i [ZMOD v.p * (q * n)] := Int.mod_modEq _ _
  have tc (i) : t i ≡ c' i [ZMOD q * n] := ((ts i).of_mul_left _).trans (hs i).2
  have size (i) : |(t i : ℝ)| ≤ v.p ^ 2 := by
    have : |t i| ≤ v.p * (q * n) := (abs_of_nonneg (Int.emod_nonneg _ (by positivity))).trans_le (Int.emod_lt_of_pos _ (by positivity)).le
    have : |t i| ≤ v.p ^ 2 := this.trans (by rw [sq]; gcongr; norm_cast; omega)
    exact_mod_cast this
  have three : (3 : ℝ) ≤ v.p := mod_cast (by omega : 3 ≤ v.p)
  have two : (2 : ℝ) ≤ v.p ^ 2 := by nlinarith
  have one : 1 ≤ log v.p := (le_log_iff_exp_le (by linarith)).2 (by linarith [exp_one_lt_d9])
  obtain ⟨⟨Δ, mem, unit⟩, x, ox, near⟩ := hr t fun i => ((ts i).of_mul_right _).trans (hs i).1
  have conj := hc t fun i => ((tc i).of_mul_right _).trans (hc' i).1
  let T := (eval t Δ).natAbs.primeFactors.filter fun r : ℕ => ∀ Δ ∈ D, (r : ℤ) ∣ eval t Δ
  have out {u : AlgebraicPrime} (p : u.p.Prime) : u.p ∉ range b ∪ T ↔ b ≤ u.p ∧ ∃ Δ ∈ D, ¬ (u.p : ℤ) ∣ eval t Δ := by
    have : u.p ∈ T ↔ ∀ Δ ∈ D, (u.p : ℤ) ∣ eval t Δ := mem_filter.trans <| and_iff_right_of_imp fun k =>
      Nat.mem_primeFactors.2 ⟨p, Int.natCast_dvd.1 (k Δ mem), Int.natAbs_ne_zero.2 fun z => unit (z ▸ dvd_zero _)⟩
    simp [this]
  have integral (u : AlgebraicPrime) (p : u.p.Prime) (k : u.p ∉ range b ∪ T) (i) : u.abs (x i) ≤ 1 :=
    (hb u ((out p).1 k).1).2.2 i t _ (root i _ _ _ ox)
  have fix {u : AlgebraicPrime} (p : u.p.Prime) (k : u.p ∉ range b ∪ T) {x} (ox : Over I h t x) {σ : GalQ} : Near u.abs (σ ∘ x) x → σ ∘ x = x :=
    let ⟨l, _, a, b⟩ := (out p).1 k
    (hb u l).1.unique a b (over_gal ox σ) ox
  have frob {u : AlgebraicPrime} {x y} (r : Rational I u y) (k : u.p ∉ range b ∪ T) (ox : Over I h t x) (n : Near u.abs x y) (σ) (f : u.IsFrob σ) :
      σ ∘ x = x := fix f.1 k ox (near_frob f (n.trans (AlgebraicPrime.isNonarchimedean f.1) r.near.choose_spec))
  have hv := (out p).2 ⟨by omega, Δ, mem, unit⟩
  refine ⟨x, range b ∪ T, ox.1, (degree t x ox).trans (by omega), ?_, ?_, integral,
    fun u k σ i => fix i.1 k ox fun j => ⟨(i.abs_apply _).trans_le (integral u i.1 k j), i.abs_lt (integral u i.1 k j)⟩,
    fun σ => conj _ _ ox (over_gal ox σ), ⟨hv, near, frob rat hv ox near⟩, fun i => ?_⟩
  · have := sum_le_sum (s := univ) fun k _ => hA k _ t _ two size (root k _ _ _ ox)
    rw [← sum_mul, log_pow] at this
    grw [height, this, ← CA]
    push_cast
    linarith
  · have a := hB Δ _ t two size
    have c : Galois.logSum T ≤ Galois.logSum (eval t Δ).natAbs.primeFactors :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => log_natCast_nonneg _
    have d : Galois.logSum (range b ∪ T) + Galois.logSum (range b ∩ T) = Galois.logSum (range b) + Galois.logSum T := sum_union_inter
    rw [log_pow, Nat.cast_ofNat] at a
    grw [← CB Δ mem]
    linarith [Galois.logSum_nonneg (range b ∩ T), le_mul_of_one_le_right (Galois.logSum_nonneg (range b)) one]
  · obtain ⟨g, x', ox', near'⟩ := ha i t fun k => ((((tc k).of_mul_left _).trans (hc' k).2).of_dvd
      (Int.natCast_dvd_natCast.2 (dvd_prod_of_mem (fun i => (w i).p) (mem_univ i)))).trans (ha' i (mem_univ i) k)
    obtain ⟨τ, -, rfl⟩ := conj _ _ ox ox'
    have k := (out (hw i).2.prime).2 ⟨(hw i).1, g⟩
    exact ⟨k, τ, near', frob (hw i).2 k ox' near'⟩

end ShtukaTheory.Abelian.Reference.Approx
