import Gln.ForMathlib.Elimination.Root.Basic
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ForMathlib.Elimination.DegreeHeightBounds
import Gln.ForMathlib.Growth.Exponential

noncomputable section

open Set Size Filter

namespace FontaineMazurTheory.DeRham.Algebraic.Stage

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι κ : Type} {t t' : ι → ℤ_[ℓ]} {σ : GrowthScale} {s H H' L L' N : ℕ}
  {a b : ℤ_[ℓ]}

def Free (t : ι → ℤ_[ℓ]) (H L : ℕ) : Prop :=
  ∀ P : MvPolynomial ι ℤ, PolySizeLE H P → (ℓ : ℤ_[ℓ]) ^ L ∣ MvPolynomial.aeval t P → P = 0

theorem pow_dvd_iff_norm_le : (ℓ : ℤ_[ℓ]) ^ L ∣ a ↔ ‖a‖ ≤ (ℓ : ℝ)⁻¹ ^ L := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]; simp

variable (ℓ) in
theorem inv_prime_mem : (ℓ : ℝ)⁻¹ ∈ Ioo 0 1 := by
  have : (1 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt
  exact ⟨by positivity, inv_lt_one_of_one_lt₀ this⟩

variable (ℓ) in
def toClosure : ℤ_[ℓ] →+* PadicAlgCl ℓ := (algebraMap ℚ_[ℓ] _).comp PadicInt.Coe.ringHom

@[simp] theorem norm_toClosure (a : ℤ_[ℓ]) : ‖toClosure ℓ a‖ = ‖a‖ := PadicAlgCl.norm_extends ℓ a

theorem toClosure_injective : Function.Injective (toClosure ℓ) :=
  (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective.comp Subtype.val_injective

theorem exists_eq_mul_sum {R : Type*} [CommRing R] [IsDomain R] {S : Set R} {x : R} (hx : x ∈ smallRoots H S)
    (ne : x ≠ 0) : ∃ c : ℕ → R, (∀ i, c i ∈ smallPolyValues H S) ∧ c 0 ≠ 0 ∧
      c 0 = x * -∑ i ∈ Finset.range H, c (i + 1) * x ^ i := by
  obtain ⟨P, P0, root, deg, coeff⟩ := exists_polynomial_of_mem_smallRoots hx
  obtain ⟨Q, eq, ndvd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P0 0
  generalize P.rootMultiplicity 0 = k at eq
  rw [map_zero, sub_zero] at eq ndvd
  subst eq
  refine ⟨Q.coeff, fun i => by simpa using coeff (i + k), by rwa [Polynomial.X_dvd_iff] at ndvd, ?_⟩
  have zero : Q.eval x = 0 := by simpa [ne] using root
  have := (Polynomial.natDegree_le_of_dvd (dvd_mul_left Q _) P0).trans deg
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le this), Finset.sum_range_succ'] at zero
  simp only [pow_succ, ← mul_assoc, ← Finset.sum_mul] at zero
  linear_combination zero

namespace Free

theorem mono (h : Free t H L) (hH : H' ≤ H) (hL : L ≤ L') : Free t H' L' :=
  fun P size dvd => h P (size.mono hH) ((pow_dvd_pow _ hL).trans dvd)

theorem comp (h : Free t H L) {e : κ → ι} (he : e.Injective) : Free (t ∘ e) H L := fun P size dvd =>
  MvPolynomial.rename_injective e he <| by
    simpa using h _ (polySizeLE_rename size e) (by rwa [MvPolynomial.aeval_rename])

theorem congr (h : Free t H L) (near : ∀ i, (ℓ : ℤ_[ℓ]) ^ L ∣ t i - t' i) : Free t' H L := by
  refine fun P size dvd => h P size ((dvd_sub_left dvd).1 ?_)
  clear size dvd
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => rw [map_add, map_add, add_sub_add_comm]; exact hP.add hQ
  | mul_X P i hP => simpa using dvd_mul_sub_mul hP (near i)

theorem value_eq_zero (h : Free t H L) (ha : a ∈ smallPolyValues H (range t)) (dvd : (ℓ : ℤ_[ℓ]) ^ L ∣ a) :
    a = 0 := by
  obtain ⟨P, size, rfl⟩ := mem_smallPolyValues_range.1 ha
  rw [h P size dvd, map_zero]

theorem root_eq_zero (h : Free t H L) (ha : a ∈ smallRoots H (range t)) (dvd : (ℓ : ℤ_[ℓ]) ^ L ∣ a) : a = 0 := by
  by_contra ne
  obtain ⟨c, hc, c0, eq⟩ := exists_eq_mul_sum ha ne
  exact c0 (h.value_eq_zero (hc 0) (dvd.trans ⟨_, eq⟩))

theorem eq_of_near (h : Free t (σ (s + 10)) L) {c : ℤ_[ℓ]} (ha : a ∈ smallRoots (σ s) (range t))
    (hb : b ∈ smallRoots (σ s) (range t)) (da : (ℓ : ℤ_[ℓ]) ^ L ∣ c - a) (db : (ℓ : ℤ_[ℓ]) ^ L ∣ c - b) : a = b :=
  sub_eq_zero.1 (h.root_eq_zero (sub_mem_smallRoots ha hb) (by simpa using db.sub da))

theorem root_eq_zero_of_norm_le (h : Free t H L) {x : PadicAlgCl ℓ} (hx : x ∈ smallRoots H (toClosure ℓ '' range t))
    (le : ‖x‖ ≤ (ℓ : ℝ)⁻¹ ^ L) : x = 0 := by
  by_contra ne
  obtain ⟨c, hc, c0, eq⟩ := exists_eq_mul_sum hx ne
  rw [← image_smallPolyValues] at hc
  choose c' hc' e using hc
  have one : ‖x‖ ≤ 1 := le.trans (pow_le_one₀ (by positivity) (inv_prime_mem ℓ).2.le)
  rw [← e, h.value_eq_zero (hc' 0), map_zero] at c0
  · exact c0 rfl
  rw [pow_dvd_iff_norm_le, ← norm_toClosure, e, eq, norm_mul, norm_neg]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans le
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul, ← e, norm_toClosure, norm_pow]
  exact mul_le_one₀ (PadicInt.norm_le_one _) (by positivity) (pow_le_one₀ (norm_nonneg _) one)

theorem exists_of_norm_le (h : Free t (σ (s + 10)) N) {x : PadicAlgCl ℓ}
    (hx : x ∈ smallRoots (σ s) (toClosure ℓ '' range t)) (le : ‖toClosure ℓ a - x‖ ≤ (ℓ : ℝ)⁻¹ ^ N) :
    ∃ b ∈ smallRoots (σ s) (range t), (ℓ : ℤ_[ℓ]) ^ N ∣ a - b := by
  have sub {u v : PadicAlgCl ℓ} {r : ℝ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) : ‖u - v‖ ≤ r := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [hu, hv])
  obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[ℓ]) x).2 fun g => by
    have hg := mem_smallRoots_of_isConjRoot (k := ℚ_[ℓ]) (by rintro _ ⟨z, -, rfl⟩; exact ⟨z, rfl⟩)
      (isConjRoot_of_algEquiv x g) hx
    have le' : ‖g (toClosure ℓ a - x)‖ ≤ (ℓ : ℝ)⁻¹ ^ N := (spectralNorm_eq_of_equiv g _).ge.trans le
    rw [map_sub, show g (toClosure ℓ a) = toClosure ℓ a from g.commutes _] at le'
    exact sub_eq_zero.1 (h.root_eq_zero_of_norm_le (sub_mem_smallRoots hg hx) (by simpa using sub le le'))
  have one : ‖y‖ ≤ 1 := by
    simpa using sub ((norm_toClosure a).trans_le a.norm_le_one)
      (le.trans (pow_le_one₀ (by positivity) (inv_prime_mem ℓ).2.le))
  obtain ⟨b, rfl⟩ : ∃ b : ℤ_[ℓ], b = y := ⟨⟨y, one⟩, rfl⟩
  refine ⟨b, (map_mem_smallRoots_iff toClosure_injective).1 hx, ?_⟩
  rwa [pow_dvd_iff_norm_le, ← norm_toClosure, map_sub]

open Polynomial in
theorem exists_of_dvd_eval (h : Free t (σ (s + 10)) N) {Q : ℤ_[ℓ][X]} (ne : Q ≠ 0)
    (hQ : Q ∈ smallPolyValues (σ s) (insert X (C '' range t))) (dvd : (ℓ : ℤ_[ℓ]) ^ (N + N * σ s) ∣ Q.eval a) :
    ∃ b ∈ smallRoots (σ s) (range t), (ℓ : ℤ_[ℓ]) ^ N ∣ a - b := by
  obtain ⟨pos, lt⟩ := inv_prime_mem ℓ
  suffices ∃ x ∈ (Q.map (toClosure ℓ)).roots, ‖toClosure ℓ a - x‖ ≤ (ℓ : ℝ)⁻¹ ^ N by
    obtain ⟨x, hx, le⟩ := this
    refine h.exists_of_norm_le ⟨Q.map (toClosure ℓ), ?_, mem_roots'.1 hx⟩ le
    rw [← image_polynomialMap_smallPolyValues]
    exact mem_image_of_mem _ hQ
  by_contra! far
  refine leadingCoeff_ne_zero.2 ne (h.value_eq_zero
    (mem_smallPolyValues_of_le (polynomial_coeff_mem_smallPolyValues hQ _) (by omega)) ?_)
  rw [pow_dvd_iff_norm_le] at dvd ⊢
  rw [← norm_toClosure, ← eval_map_apply, (IsAlgClosed.splits _).eval_eq_prod_roots, norm_mul,
    leadingCoeff_map_of_injective toClosure_injective, norm_toClosure, pow_add, pow_mul] at dvd
  refine le_of_mul_le_mul_right (le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) dvd) (by positivity)
  have card : (Q.map (toClosure ℓ)).roots.card ≤ σ s :=
    (card_roots' _).trans (natDegree_map_le.trans (natDegree_le_of_mem_smallPolyValues hQ))
  refine (pow_le_pow_of_le_one (by positivity) (pow_le_one₀ pos.le lt.le) card).trans ?_
  clear card dvd
  generalize (Q.map (toClosure ℓ)).roots = m at far
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact mul_le_mul (far x (by simp)).le (ih fun y hy => far y (by simp [hy])) (by positivity) (norm_nonneg _)

open MvPolynomial in
theorem exists_near {k : ℕ} {t : Fin k → ℤ_[ℓ]} (h : Free t (σ (s + 10)) N) (le : N + N * σ s ≤ L)
    (bound : ¬Free (Fin.cons a t : Fin (k + 1) → ℤ_[ℓ]) (σ s) L) :
    ∃ b ∈ smallRoots (σ s) (range t), (ℓ : ℤ_[ℓ]) ^ N ∣ a - b := by
  simp only [Free, not_forall] at bound
  obtain ⟨P, size, dvd, ne⟩ := bound
  have hP : finSuccEquiv ℤ k P ∈ smallPolyValues (σ s) 
      (insert Polynomial.X (Polynomial.C '' range (X : Fin k → MvPolynomial (Fin k) ℤ))) := by
    refine map_mem_smallPolyValues _ ?_ (mem_smallPolyValues_range_X.2 size)
    rintro _ ⟨i, rfl⟩
    induction i using Fin.cases with
    | zero => exact .inl finSuccEquiv_X_zero
    | succ i => exact .inr ⟨_, mem_range_self i, finSuccEquiv_X_succ.symm⟩
  refine h.exists_of_dvd_eval (Q := (finSuccEquiv ℤ k P).map (aeval t).toRingHom) (fun zero => ne ?_) ?_ ?_
  · refine (map_eq_zero_iff _ (finSuccEquiv ℤ k).injective).1 (Polynomial.ext fun i => ?_)
    refine h _ ((mem_smallPolyValues_range_X.1 (polynomial_coeff_mem_smallPolyValues hP i)).mono (by small)) ?_
    have := congr(($zero).coeff i)
    rw [Polynomial.coeff_map] at this
    exact ⟨0, by rwa [mul_zero]⟩
  · have := mem_image_of_mem (Polynomial.map (aeval (R := ℤ) t).toRingHom) hP
    rwa [image_polynomialMap_smallPolyValues, ← range_comp,
      show (aeval (R := ℤ) t).toRingHom ∘ X = t from funext (aeval_X t)] at this
  · refine ((pow_dvd_pow _ le).trans dvd).trans (dvd_of_eq ?_)
    clear size dvd ne hP
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add P Q hP hQ => simp [hP, hQ]
    | mul_X P i hP => induction i using Fin.cases <;> simp [hP, finSuccEquiv_X_zero, finSuccEquiv_X_succ]

theorem of_isEmpty [IsEmpty ι] (t : ι → ℤ_[ℓ]) (lt : H < L) : Free t H L := by
  intro P size dvd
  obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective ι P
  have le := size.natAbs_coeff_le 0
  rw [CompatibilityTheory.MvPolynomial.coeff_zero_C] at le
  rw [MvPolynomial.aeval_C, eq_intCast, PadicInt.pow_p_dvd_int_iff] at dvd
  rw [Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd, map_zero]
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  exact (le.trans_lt (Nat.pow_lt_pow_right one_lt_two lt)).trans_le
    (Nat.pow_le_pow_left (Fact.out : ℓ.Prime).two_le _)

end Free

theorem le_pow_size (σ : GrowthScale) (x s : ℕ) : x + 2 ≤ σ.pow x s :=
  Nat.le_self_pow (by have := σ.two_le s; omega) _

theorem frequently_free (h : Transcendental ℤ a) (σ : GrowthScale) (s : ℕ) :
    ∃ᶠ x in atTop, Free ![a] (σ.pow x s) (σ.pow x (s + 20)) := by
  intro bound
  obtain ⟨x₀, bound⟩ := eventually_atTop.1 bound
  have near x (hx : x₀ ≤ x) : ∃ b ∈ smallRoots (σ.pow x s) (range ![]), (ℓ : ℤ_[ℓ]) ^ σ.pow x (s + 12) ∣ a - b :=
    (Free.of_isEmpty _ ((σ.pow x).strictMono (by omega))).exists_near (by small) (bound x hx)
  obtain ⟨b, hb, dvd⟩ := near x₀ le_rfl
  have mono {x y} (le : x ≤ y) s : σ.pow x s ≤ σ.pow y s := Nat.pow_le_pow_left (by omega) _
  have all x (hx : x₀ ≤ x) : (ℓ : ℤ_[ℓ]) ^ σ.pow x (s + 12) ∣ a - b := by
    induction x, hx using Nat.le_induction with
    | base => exact dvd
    | succ x hx ih =>
      obtain ⟨c, hc, dvd⟩ := near (x + 1) (by omega)
      have step : σ.pow (x + 1) s ≤ σ.pow x (s + 1) := by
        refine le_trans ?_ ((σ.pow x).mul_self_le s)
        exact (Nat.pow_le_pow_left (by nlinarith) _).trans_eq (mul_pow (x + 2) (x + 2) (σ s))
      rwa [(Free.of_isEmpty _ ((σ.pow x).strictMono (by omega))).eq_of_near
        (smallRoots_mono ((mono (by omega) s).trans step) le_rfl hb) (smallRoots_mono step le_rfl hc) ih
        ((pow_dvd_pow _ (mono x.le_succ _)).trans dvd)]
  have : a - b = 0 := norm_le_zero_iff.1 <| ge_of_tendsto
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_prime_mem ℓ).1.le (inv_prime_mem ℓ).2) <|
    eventually_atTop.2 ⟨x₀, fun x hx => pow_dvd_iff_norm_le.1
      ((pow_dvd_pow _ (by have := le_pow_size σ x (s + 12); omega)).trans (all x hx))⟩
  exact h (sub_eq_zero.1 this ▸ isAlgebraic_of_mem_smallRoots_of_isAlgebraic (by simp) hb)

theorem exists_independent [Fintype ι] (t : ι → ℤ_[ℓ]) (L : ℕ) :
    ∃ t' : ι → ℤ_[ℓ], AlgebraicIndependent ℤ t' ∧ ∀ i, (ℓ : ℤ_[ℓ]) ^ L ∣ t i - t' i := by
  obtain ⟨pos, lt⟩ := inv_prime_mem ℓ
  have eval (P : MvPolynomial ι ℤ) (z : ι → ℤ_[ℓ]) : MvPolynomial.aeval z P = (P.map (algebraMap ℤ _)).eval z := by
    rw [MvPolynomial.eval_map]; rfl
  have : Countable (MvPolynomial ι ℤ) := Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans (by simp))
  have dense : Dense (⋂ P : {P : MvPolynomial ι ℤ // P ≠ 0}, {z : ι → ℤ_[ℓ] | MvPolynomial.aeval z P.1 ≠ 0}) := by
    simp only [eval]
    refine dense_iInter_of_isOpen (fun P => isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)
      fun P => Metric.dense_iff.2 fun z r hr => ?_
    by_contra empty
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr lt
    refine P.2 (MvPolynomial.map_injective (algebraMap ℤ ℤ_[ℓ]) Int.cast_injective ?_)
    refine MvPolynomial.funext_set (fun i => range fun w => z i + (ℓ : ℤ_[ℓ]) ^ n * w)
      (fun i => infinite_range_of_injective fun _ _ e => by simpa [(Fact.out : ℓ.Prime).ne_zero] using e) fun w hw => ?_
    rw [map_zero, map_zero]
    by_contra ne
    refine empty ⟨w, (dist_pi_lt_iff hr).2 fun i => ?_, ne⟩
    obtain ⟨c, hc⟩ := hw i trivial
    rw [dist_eq_norm, ← hc]
    exact (pow_dvd_iff_norm_le.1 (by simp)).trans_lt hn
  obtain ⟨t', mem, near⟩ := dense.exists_dist_lt t (pow_pos pos L)
  refine ⟨t', algebraicIndependent_iff.2 fun P zero => by_contra fun ne => mem_iInter.1 mem ⟨P, ne⟩ zero, fun i => ?_⟩
  rw [pow_dvd_iff_norm_le, ← dist_eq_norm]
  exact (dist_le_pi_dist t t' i).trans near.le

theorem exists_maximal_free [Fintype κ] {G : κ → ℤ_[ℓ]} (card : Fintype.card κ ≤ σ.dim 0)
    (ha : a ∈ boundedFractions (σ 0) (range G))
    (free : Free ![a] (σ (200 * (Fintype.card κ + 1))) (σ (200 * (Fintype.card κ + 1) + 20))) :
    ∃ d < Fintype.card κ, ∃ (t : Fin (d + 1) → ℤ_[ℓ]) (s u : ℕ), s + 200 ≤ u ∧ u < 400 * (Fintype.card κ + 1) ∧
      AlgebraicIndependent ℤ t ∧ (ℓ : ℤ_[ℓ]) ^ σ u ∣ a - t 0 ∧ Free t (σ (s + 200)) (σ u) ∧
      ∀ b ∈ boundedFractions (σ 0) (range G), ∃ c ∈ smallRoots (σ s) (range t), (ℓ : ℤ_[ℓ]) ^ σ (u + 1) ∣ b - c := by
  set k := Fintype.card κ
  by_contra none
  have all d (hd : d ≤ k) : ∃ t : Fin (d + 1) → ℤ_[ℓ], t 0 = a ∧ (∀ i, t i ∈ boundedFractions (σ 0) (range G)) ∧
      Free t (σ (200 * (k + 1 - d))) (σ (200 * (k + 2 + d))) := by
    induction d with
    | zero => exact ⟨![a], rfl, by simpa, free.mono le_rfl (σ.mono (by omega))⟩
    | succ d ih =>
      obtain ⟨t, rfl, mem, free⟩ := ih (by omega)
      by_contra longest
      obtain ⟨s, hs⟩ : ∃ s, s = 200 * (k - d) := ⟨_, rfl⟩
      obtain ⟨u, hu⟩ : ∃ u, u = 200 * (k + 2 + d) := ⟨_, rfl⟩
      obtain ⟨t', independent, near⟩ := exists_independent t (σ (u + 200))
      have near' i := (pow_dvd_pow _ (σ.mono (u.le_add_right 200))).trans (near i)
      have free' : Free t' (σ (s + 200)) (σ u) := (free.mono (σ.mono (by omega)) (σ.mono hu.ge)).congr near'
      have su : σ s ≤ σ u := σ.mono (by omega)
      refine none ⟨d, hd, t', s, u, by omega, by omega, independent, near' 0, free', fun b hb => ?_⟩
      refine (free'.mono (σ.mono (by omega)) (σ.mono (by omega))).exists_near (L := σ (u + 200))
        (by grw [su]; small) fun more => longest ?_
      have mem' : ∀ i, (Fin.cons b t : Fin (d + 2) → ℤ_[ℓ]) i ∈ boundedFractions (σ 0) (range G) := Fin.cases hb mem
      refine ⟨(Fin.cons b t : Fin (d + 2) → ℤ_[ℓ]) ∘ Equiv.swap 0 1, by simp, fun i => mem' _, .comp ?_ (Equiv.injective _)⟩
      exact (more.congr (Fin.cases (by simp) fun i => dvd_sub_comm.1 (near i))).mono (σ.mono (by omega)) (σ.mono (by omega))
  obtain ⟨t, -, mem, free⟩ := all k le_rfl
  let e : Option κ ≃ Fin (k + 1) := Fintype.equivFinOfCardEq Fintype.card_option
  obtain ⟨P, ne, size, zero⟩ := hasSmallRelation_empty_iff_exceptional.1 <|
    hasSmallRelation_option (σ := σ) (s := 1) (x := G) (t := t ∘ e) (card.trans (σ.dim_mono zero_le_one)) fun o => by
      simpa using mem_smallRoots_of_mem_boundedFractions (mem (e o))
  exact ne (free.comp e.injective P (size.mono (σ.mono (by omega))) (zero ▸ dvd_zero _))

end FontaineMazurTheory.DeRham.Algebraic.Stage
