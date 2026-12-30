import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.Degree

noncomputable section

namespace SteinbergForms.Deform.Tube

open SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Half.Coef Submodule Filter MvPolynomial
open SteinbergRankThree.Datum (ℓ)
open Algebra (adjoin)
open scoped Pointwise

variable [SteinbergRankThree.Datum] {𝕜 : Coef} {ι A : Type} [Fintype ι] [CommRing A] {w : ι → ℝ} {T : ι → A} {C : ι → ℕ}

section

variable {B W : Type} [CommRing B] [CommRing W] {t : ι → B}

theorem exists_torsion_bound [IsNoetherianRing B] (j : B →+* A) (inj : Function.Injective j) (h : ∀ i, j (t i) = ℓ ^ C i * T i) :
    ∃ c : ℕ, ∀ p, eval₂Hom j T p = 0 → (ℓ : MvPolynomial ι B) ^ c * p ∈ Ideal.span (.range fun i => (ℓ : MvPolynomial ι B) ^ C i * X i - .C (t i)) := by
  set J := Ideal.span (.range fun i => (ℓ : MvPolynomial ι B) ^ C i * X i - .C (t i))
  have l : J ≤ RingHom.ker (eval₂Hom j T) := span_le.2 (Set.range_subset_iff.2 fun i => by simp [h])
  have k (p : MvPolynomial ι B) : ∃ (n : ℕ) (b : B), (ℓ : MvPolynomial ι B) ^ n * p - .C b ∈ J := by
    induction p using MvPolynomial.induction_on with
    | C b => exact ⟨0, b, by simp⟩
    | add p q x y =>
      obtain ⟨m, a, x⟩ := x; obtain ⟨n, b, y⟩ := y
      exact ⟨m + n, ℓ ^ n * a + ℓ ^ m * b, by convert add_mem (J.mul_mem_left (ℓ ^ n) x) (J.mul_mem_left (ℓ ^ m) y) using 1; simp; ring⟩
    | mul_X p i x =>
      obtain ⟨m, a, x⟩ := x
      exact ⟨m + C i, a * t i, by convert add_mem (J.mul_mem_left ((ℓ : MvPolynomial ι B) ^ C i * X i) x) (J.mul_mem_left (.C a) (subset_span ⟨i, rfl⟩)) using 1; simp; ring⟩
  obtain ⟨s, e⟩ := (RingHom.ker (eval₂Hom j T)).fg_of_isNoetherianRing
  obtain ⟨c, H⟩ := ((eventually_all_finset s (l := atTop) (p := fun p (n : ℕ) => (ℓ : MvPolynomial ι B) ^ n * p ∈ J)).2 fun p m => by
    obtain ⟨n, b, x⟩ := k p
    have z : eval₂ j T p = 0 := e.le (subset_span m)
    obtain rfl : b = 0 := inj (by simpa [z] using l x)
    exact (eventually_ge_atTop n).mono fun m l => J.mem_of_dvd (mul_dvd_mul_right (pow_dvd_pow _ l) p) (by simpa using x)).exists
  exact ⟨c, fun p z => (span_le (p := Submodule.comap (.mulLeft _ ((ℓ : MvPolynomial ι B) ^ c)) J)).2 H (e.ge z)⟩

theorem exists_back (f : B →+* W) {M : ι → ℕ} {s : ι → W} (pos : ∀ i, 0 < M i) (h : ∀ i, ℓ ^ (C i * M i) * s i = f (t i) ^ M i) :
    ∃ Λ : MvPolynomial ι B →+ W, (∀ p ∈ Ideal.span (.range fun i => (ℓ : MvPolynomial ι B) ^ C i * X i - .C (t i)), Λ p = 0) ∧
      ∀ a b, Λ (monomial a b) = f b * (ℓ ^ (∑ i, C i * (M i - a i % M i)) * ∏ i, f (t i) ^ (a i % M i) * s i ^ (a i / M i)) := by
  classical
  let y (i) (n : ℕ) : W := ℓ ^ (C i * (M i - n % M i)) * (f (t i) ^ (n % M i) * s i ^ (n / M i))
  have r (i n) : ℓ ^ C i * y i (n + 1) = f (t i) * y i n := by
    have e (q r) (l : r ≤ M i) : y i (M i * q + r) = ℓ ^ (C i * (M i - r)) * (f (t i) ^ r * s i ^ q) := by
      obtain rfl | l := l.eq_or_lt
      · simp [y, ← h, Nat.mul_add_div (pos i), Nat.div_self (pos i)]; ring
      · simp [y, Nat.mul_add_div (pos i), Nat.mod_eq_of_lt l, Nat.div_eq_of_lt l]
    have l := n.mod_lt (pos i)
    rw [← n.div_add_mod (M i), add_assoc, e _ _ l, e _ _ l.le, show M i - n % M i = M i - (n % M i).succ + 1 by omega, Nat.succ_eq_add_one]; ring
  let := f.toAlgebra
  let Λ := (basisMonomials ι B).constr B fun a => ∏ i, y i (a i)
  have e (a b) : Λ (monomial a b) = f b * ∏ i, y i (a i) := by
    rw [← mul_one b, ← smul_eq_mul, ← smul_monomial, map_smul, smul_eq_mul, mul_one]
    exact congrArg (b • ·) ((basisMonomials ι B).constr_basis B _ a)
  refine ⟨Λ, fun p m => ?_, fun a b => (e a b).trans (by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum])⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
  rw [map_sum]; refine Finset.sum_eq_zero fun i _ => ?_
  induction c i using induction_on' with
  | add p q a b => rw [add_mul, map_add, a, b, add_zero]
  | monomial a b =>
    have : monomial a b * ((ℓ : MvPolynomial ι B) ^ C i * X i - .C (t i)) = monomial (a + .single i 1) (ℓ ^ C i * b) - monomial a (t i * b) := by
      simp only [← C_mul_monomial, monomial_add_single, map_pow, map_natCast]; ring
    rw [this, map_sub, AddMonoidHom.coe_coe, e, e, Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i,
      Finset.prod_congr rfl (g := fun j => y j (a j)) fun j m => by simp_all]
    simp only [map_mul, map_pow, map_natCast, Finsupp.add_apply, Finsupp.single_eq_same]
    linear_combination f b * (∏ j ∈ {i}ᶜ, y j (a j)) * r i (a i)

end

namespace Pair

variable [Algebra 𝕜.int A] {B : Subalgebra 𝕜.int A}

abbrev join (B : Subalgebra 𝕜.int A) (T : ι → A) : Pair 𝕜 ι A := ⟨adjoin 𝕜.int (.range T) ⊔ B, T⟩

theorem mem_join (i) : T i ∈ (join B T).E := Algebra.mem_sup_left (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem join_le {N : Submodule 𝕜.int A} (h : ∀ a, ∀ b ∈ B, mon T a * b ∈ N) : (join B T).E.toSubmodule ≤ N := by
  rw [← Subalgebra.mul_toSubmodule, adjoin_eq_span_mon]
  exact mul_le.2 fun _ m b n => (span_le (p := N.comap (.mulRight _ b))).2 (Set.range_subset_iff.2 (h · b n)) m

theorem smul_join_le (h : ∀ i, (ℓ : A) ^ C i * T i ∈ B) {M : ι → ℕ} (pos : ∀ i, 0 < M i) :
    (ℓ : 𝕜.int) ^ (∑ i, C i * M i) • (join B T).E.toSubmodule ≤ (join B fun i => T i ^ M i).E.toSubmodule :=
  map_le_iff_le_comap.2 <| join_le fun a b m => by
    change (ℓ : 𝕜.int) ^ (∑ i, C i * M i) • (mon T a * b) ∈ (join B fun i => T i ^ M i).E
    rw [ell_smul, ← mul_assoc, ← Finset.prod_pow_eq_pow_sum, mon, ← Finset.prod_mul_distrib]
    refine mul_mem (prod_mem fun i _ => ?_) (Algebra.mem_sup_right m)
    obtain ⟨d, e⟩ := exists_add_of_le ((a i).mod_lt (pos i)).le
    convert mul_mem (pow_mem (mem_join (B := B) (T := fun i => T i ^ M i) i) (a i / M i))
      (Algebra.mem_sup_right (mul_mem (pow_mem (h i) (a i % M i)) (pow_mem (natCast_mem B ℓ) (C i * d)))) using 1
    conv_lhs => rw [e]; rhs; rw [← (a i).div_add_mod (M i)]
    ring

theorem exists_steps [IsNoetherianRing B] {t : ι → B} (h : ∀ i, (t i : A) = ℓ ^ C i * T i) :
    ∃ c : ℕ, ∀ (W : Type) [CommRing W] (f : B →+* W) (M : ι → ℕ) (s : ι → W) (w : ι → ℝ) (D : ℕ) (r : ℝ), (∀ i, 0 < w i) → (∀ i, 0 < M i) →
      (∀ i, ℓ ^ (C i * M i) * s i = f (t i) ^ M i) → (ℓ : W) ^ D = 0 → (∀ a : ι →₀ ℕ, r ≤ a.weight w → ∏ i, f (t i) ^ (a i % M i) * s i ^ (a i / M i) = 0) →
      ∀ p : MvPolynomial ι B, p.eval₂ B.val.toRingHom (fun i => T i ^ M i) ∈ (join B T).cut w D r → ℓ ^ (c + ∑ i, C i * M i) * p.eval₂ f s = 0 := by
  obtain ⟨c, H⟩ := exists_torsion_bound B.val.toRingHom Subtype.val_injective h
  refine ⟨c, fun W _ f M s w D r hw pos rel z hi p m => ?_⟩
  obtain ⟨Λ, k, e⟩ := exists_back f pos rel
  have sm (n : ℕ) (q) : Λ (ℓ ^ n * q) = ℓ ^ n * Λ q := by simpa using map_nsmul Λ (ℓ ^ n) q
  let v : MvPolynomial ι B →ₐ[𝕜.int] A := aevalTower B.val T
  have ev (a b) : v (monomial a b) = mon T a * b := (eval₂_monomial ..).trans (by simp [mon, mul_comm])
  let N : Submodule 𝕜.int A := (span 𝕜.int {q | ∀ c : 𝕜.int, Λ (c • q) = 0}).map v.toLinearMap
  have : (join B T).cut w D r ≤ N := cut_le
    (fun _ m => join_le (N := N.comap (DistribSMul.toLinearMap _ _ ((ℓ : 𝕜.int) ^ D))) (fun a b m =>
      ⟨monomial a (ℓ ^ D * ⟨b, m⟩), subset_span fun c => by rw [smul_monomial, e, Algebra.smul_def]; simp [z], (ev ..).trans (by simp [ell_smul]; ring)⟩) m)
    fun d l _ m => join_le (N := N.comap (.mulLeft _ (mon T d))) (fun a b m =>
      ⟨monomial d 1 * monomial a ⟨b, m⟩, subset_span fun c => by rw [monomial_mul_monomial, smul_monomial, e, hi _ (by rw [map_add]; linarith [weight_nonneg hw a]), mul_zero, mul_zero], by simp [ev, mon_add, mul_assoc]⟩) m
  obtain ⟨q, m, E⟩ := this m
  replace m (c : 𝕜.int) : Λ (c • q) = 0 := by
    clear E
    induction m using span_induction generalizing c with
    | mem _ h => exact h c
    | zero => simp
    | add _ _ _ _ a b => simp [a, b]
    | smul _ _ _ a => rw [smul_smul, a]
  have (p : MvPolynomial ι B) : ∃ q, v q = p.eval₂ B.val.toRingHom (fun i => T i ^ M i) ∧ Λ q = ℓ ^ (∑ i, C i * M i) * p.eval₂ f s := by
    induction p using induction_on' with
    | add p q a b => obtain ⟨p, a⟩ := a; obtain ⟨q, b⟩ := b; exact ⟨p + q, by simp [a, b, mul_add]⟩
    | monomial a b =>
      refine ⟨monomial (Finsupp.equivFunOnFinite.symm fun i => M i * a i) b, ?_, ?_⟩
      · rw [ev, mul_comm]; simp [mon, pow_mul]
      · simp [e, pos, mul_left_comm]
  obtain ⟨q', a, b⟩ := this p
  have := k _ (H (q' - q) (show v _ = 0 by rw [map_sub, a, ← E]; exact sub_self _))
  rwa [sm, map_sub, b, ← one_smul 𝕜.int q, m, sub_zero, ← mul_assoc, ← pow_add] at this

variable {τ : Pair 𝕜 ι A}

theorem cut_le_of_span {τ' : Pair 𝕜 ι A} (l : τ.E ≤ τ'.E) (h : ∀ i, τ.T i ∈ span 𝕜.int (τ'.T '' {j | w j = w i})) (D t) : τ.cut w D t ≤ τ'.cut w D t := by
  have (a : ι →₀ ℕ) : mon τ.T a ∈ span 𝕜.int (mon τ'.T '' {b | b.weight w = a.weight w}) := by
    induction a using induction_single with
    | zero => exact subset_span ⟨0, rfl, by simp⟩
    | succ i a k =>
      rw [mon_add, mon_single, pow_one]
      refine span_mono ?_ ((span_mul_span ..).le (mul_mem_mul (h i) k))
      rintro _ ⟨_, ⟨j, e : _ = _, rfl⟩, _, ⟨b, f : _ = _, rfl⟩, rfl⟩
      exact ⟨.single j 1 + b, by simp [Finsupp.weight_single, e, f], by simp [mon_add]⟩
  exact cut_le (fun _ m => smul_mem_cut (l m)) fun a k x m =>
    (span_le (p := (τ'.cut w D t).comap (.mulRight _ x))).2 (Set.image_subset_iff.2 fun _ e => mon_mem_cut (k.trans (Eq.ge e)) (l m)) (this a)

structure Shrinks (τ : Pair 𝕜 ι A) (T : ι → A) (w : ι → ℝ) (C : ι → ℕ) : Prop where
  mem (i : ι) : τ.T i ∈ span 𝕜.int (T '' {j | w j = w i})
  smul (i : ι) : (ℓ : A) ^ C i * T i ∈ τ.E
  inner : ∃ T' : ι → A, ∀ i, τ.T i = ℓ ^ C i * T' i ∧ T i ∈ span 𝕜.int (T' '' {j | w j = w i})

theorem mem_adjoin_of_span {x s} (h : x ∈ span 𝕜.int (T '' s)) : x ∈ adjoin 𝕜.int (.range T) :=
  Algebra.span_le_adjoin _ _ (span_mono (Set.image_subset_range ..) h)

theorem IsFinite.shrink (f : τ.IsFinite) (h : τ.Shrinks T w C) : (join τ.E T).IsFinite := by
  obtain ⟨S, l, g, k⟩ := f.fin
  have : adjoin 𝕜.int (.range τ.T) ≤ adjoin 𝕜.int (.range T) := Algebra.adjoin_le (Set.range_subset_iff.2 fun i => mem_adjoin_of_span (h.mem i))
  refine ⟨mem_join, S, fun _ m => Algebra.mem_sup_right (l m), g, ?_⟩
  rw [← Subalgebra.mul_toSubmodule]; nth_grw 1 [k]
  rw [Submodule.mul_sup, ← mul_assoc, Subalgebra.mul_toSubmodule, sup_eq_left.2 this, mul_smul_comm]

theorem exists_isog_shrink [IsNoetherianRing τ.E] (m : ∀ i, τ.T i ∈ τ.E) (h : τ.Shrinks T w C) (hw : ∀ i, 0 < w i) :
    ∃ c : ℕ, ∀ t, τ.Isog (join τ.E T) w t (c + ∑ i, C i * (⌊t / w i⌋₊ + 1)) := by
  obtain ⟨T', inner⟩ := h.inner
  obtain ⟨c, H⟩ := exists_steps (t := fun i => ⟨_, m i⟩) fun i => (inner i).1
  have big (t i) : t ≤ (⌊t / w i⌋₊ + 1 : ℕ) * w i := (div_le_iff₀ (hw i)).1 (Nat.lt_succ_floor _).le
  refine ⟨c, fun t => ⟨le_sup_right, (cut_le_of_span (τ' := join τ.E T) le_sup_right h.mem · t),
    fun D => map_le_iff_le_comap.2 (join_le fun a b n => ?_), fun D x n k => ?_⟩⟩
  · obtain l | l := le_or_gt t (a.weight w)
    · exact mem_sup_right (smul_mem _ _ (mon_mem_cut (τ := join τ.E T) l (Algebra.mem_sup_right n)))
    obtain ⟨d, e⟩ := exists_add_of_le (a := ∑ i, C i * a i) (b := c + ∑ i, C i * (⌊t / w i⌋₊ + 1)) <| le_add_left <| Finset.sum_le_sum fun i _ =>
      Nat.mul_le_mul_left _ (le_add_right (Nat.le_floor ((simplex_subset hw (a := fun i => a i) ⟨by simp, weight_eq w a ▸ l⟩).2 i)))
    rw [Submodule.mem_comap, DistribSMul.toLinearMap_apply, e, add_comm, pow_add, mul_smul, ← smul_mul_assoc, ell_smul _ (mon T a),
      ← Finset.prod_pow_eq_pow_sum, mon, ← Finset.prod_mul_distrib]
    exact mem_sup_left (τ.E.smul_mem (mul_mem (prod_mem fun i _ => by rw [pow_mul, ← mul_pow]; exact pow_mem (h.smul i) _) n) _)
  replace k := cut_le_of_span (τ := join τ.E T) (τ' := join τ.E T')
    (sup_le_sup_right (Algebra.adjoin_le (Set.range_subset_iff.2 fun i => mem_adjoin_of_span (inner i).2)) _) (fun i => (inner i).2) D t k
  let I : Ideal τ.E := { (τ.cut w D t).comap τ.E.val.toLinearMap with smul_mem' y _ := mul_mem_cut y.2 }
  have z {x : τ.E} : Ideal.Quotient.mk I x = 0 ↔ x.1 ∈ τ.cut w D t := Ideal.Quotient.eq_zero_iff_mem
  have hi {a : ι →₀ ℕ} (l : t ≤ a.weight w) : mon (fun i => Ideal.Quotient.mk I ⟨_, m i⟩) a = 0 := by
    simp only [mon, ← map_pow, ← map_prod, z]; simpa [mon] using mon_mem_cut (D := D) l (one_mem τ.E)
  have := H (τ.E ⧸ I) (Ideal.Quotient.mk I) (⌊t / w ·⌋₊ + 1) (fun _ => 0) w D t hw (by simp) (fun i => ?_) ?_ (fun a l => ?_) (.C ⟨x, n⟩) (by simpa using k)
  · simpa [ell_smul] using (z (x := ℓ ^ (c + ∑ i, C i * (⌊t / w i⌋₊ + 1)) * ⟨x, n⟩)).1 (by simpa only [map_mul, map_pow, map_natCast, eval₂_C] using this)
  · simpa only [mon_single, mul_zero] using (hi (a := .single i (⌊t / w i⌋₊ + 1)) (by simpa only [Finsupp.weight_single, nsmul_eq_mul] using big t i)).symm
  · simpa only [map_pow, map_natCast] using (z (x := ℓ ^ D)).2 (by simpa [ell_smul] using smul_mem_cut (w := w) (D := D) (t := t) (one_mem τ.E))
  by_cases! b : ∀ i, a i < ⌊t / w i⌋₊ + 1
  · simpa [Nat.mod_eq_of_lt (b _), Nat.div_eq_of_lt (b _), mon] using hi l
  · obtain ⟨i, b⟩ := b
    apply Finset.prod_eq_zero (M₀ := τ.E ⧸ I) (Finset.mem_univ i)
    rw [zero_pow (Nat.div_pos b (by simp)).ne', mul_zero]

end Pair

end SteinbergForms.Deform.Tube
