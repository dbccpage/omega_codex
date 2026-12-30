import Mathlib

set_option autoImplicit false
namespace SiegelEffective.IntegralNullstellensatz
open MvPolynomial Finset
variable {σ τ : Type}

def len (p : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ p.support, (p.coeff m).natAbs

def DegreeLengthBound (d L : ℕ) (p : MvPolynomial σ ℤ) : Prop := p.totalDegree ≤ d ∧ len p ≤ L

theorem len_eq {p : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)} (h : p.support ⊆ S) :
    len p = ∑ m ∈ S, (p.coeff m).natAbs :=
  sum_subset h fun m _ hm => by simp [notMem_support_iff.1 hm]

theorem DegreeLengthBound.mono {d L d' L' : ℕ} {p : MvPolynomial σ ℤ} (h : DegreeLengthBound d L p) (hd : d ≤ d') (hL : L ≤ L') : DegreeLengthBound d' L' p :=
  ⟨h.1.trans hd, h.2.trans hL⟩

theorem DegreeLengthBound.zero (d L : ℕ) : DegreeLengthBound d L (0 : MvPolynomial σ ℤ) := ⟨by simp, by simp [len]⟩

theorem DegreeLengthBound.add {d L L' : ℕ} {p q : MvPolynomial σ ℤ} (hp : DegreeLengthBound d L p) (hq : DegreeLengthBound d L' q) : DegreeLengthBound d (L + L') (p + q) := by
  classical
  refine ⟨(totalDegree_add p q).trans (max_le hp.1 hq.1), le_trans ?_ (add_le_add hp.2 hq.2)⟩
  rw [len_eq (support_add (p := p) (q := q)), len_eq (p := p) (subset_union_left (s₂ := q.support)),
    len_eq (p := q) (subset_union_right (s₁ := p.support)), ← sum_add_distrib]
  exact sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (p.coeff m) (q.coeff m)

theorem DegreeLengthBound.smul {d L : ℕ} {p : MvPolynomial σ ℤ} (hp : DegreeLengthBound d L p) (a : ℤ) : DegreeLengthBound d (a.natAbs * L) (a • p) := by
  refine ⟨(totalDegree_smul_le a p).trans hp.1, le_trans ?_ (Nat.mul_le_mul_left _ hp.2)⟩
  rw [len_eq (support_smul (a := a) (f := p)), len, mul_sum]
  exact sum_le_sum fun m _ => by rw [coeff_smul, smul_eq_mul, Int.natAbs_mul]

theorem DegreeLengthBound.sum {ι : Type} {d : ℕ} {L : ι → ℕ} {p : ι → MvPolynomial σ ℤ} (S : Finset ι)
    (h : ∀ i ∈ S, DegreeLengthBound d (L i) (p i)) : DegreeLengthBound d (∑ i ∈ S, L i) (∑ i ∈ S, p i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using DegreeLengthBound.zero d 0
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem DegreeLengthBound.monomial (m : σ →₀ ℕ) : DegreeLengthBound (m.sum fun _ e => e) 1 (monomial m (1 : ℤ)) := by
  classical
  refine ⟨(totalDegree_monomial m one_ne_zero).le, ?_⟩
  rw [len_eq (support_monomial_subset)]; simp

theorem DegreeLengthBound.lin {d L d' M : ℕ} {p : MvPolynomial σ ℤ} (hp : DegreeLengthBound d L p) (ψ : MvPolynomial σ ℤ →+ MvPolynomial τ ℤ)
    (h : ∀ m : σ →₀ ℕ, (m.sum fun _ e => e) ≤ d → DegreeLengthBound d' M (ψ (MvPolynomial.monomial m 1))) : DegreeLengthBound d' (L * M) (ψ p) := by
  have e : ψ p = ∑ m ∈ p.support, p.coeff m • ψ (MvPolynomial.monomial m 1) := by
    conv_lhs => rw [p.as_sum, map_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [← map_zsmul, smul_monomial, smul_eq_mul, mul_one]
  rw [e]
  refine (DegreeLengthBound.sum _ fun m hm => (h m ((le_totalDegree hm).trans hp.1)).smul _).mono le_rfl ?_
  rw [← sum_mul]; exact Nat.mul_le_mul_right _ hp.2

theorem DegreeLengthBound.mul {d L d' L' : ℕ} {p q : MvPolynomial σ ℤ} (hp : DegreeLengthBound d L p) (hq : DegreeLengthBound d' L' q) :
    DegreeLengthBound (d + d') (L * L') (p * q) := by
  refine hp.lin (AddMonoidHom.mulRight q) fun m hm => ?_
  have := hq.lin (d' := d + d') (M := 1) (AddMonoidHom.mulLeft (MvPolynomial.monomial m 1)) fun m' hm' => by
    have h := DegreeLengthBound.monomial (m + m')
    rw [Finsupp.sum_add_index' (by simp) (by simp)] at h
    simpa [monomial_mul] using h.mono (add_le_add hm hm') le_rfl
  simpa using this

theorem DegreeLengthBound.one : DegreeLengthBound 0 1 (1 : MvPolynomial σ ℤ) := by simpa using DegreeLengthBound.monomial (0 : σ →₀ ℕ)

theorem DegreeLengthBound.X (i : σ) : DegreeLengthBound 1 1 (X i : MvPolynomial σ ℤ) := by
  simpa [MvPolynomial.X] using DegreeLengthBound.monomial (Finsupp.single i 1)

theorem DegreeLengthBound.neg {d L : ℕ} {p : MvPolynomial σ ℤ} (hp : DegreeLengthBound d L p) : DegreeLengthBound d L (-p) := by simpa using hp.smul (-1)

theorem DegreeLengthBound.sub {d L L' : ℕ} {p q : MvPolynomial σ ℤ} (hp : DegreeLengthBound d L p) (hq : DegreeLengthBound d L' q) : DegreeLengthBound d (L + L') (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg

theorem DegreeLengthBound.pow {d L : ℕ} {p : MvPolynomial σ ℤ} (hp : DegreeLengthBound d L p) (n : ℕ) : DegreeLengthBound (n * d) (L ^ n) (p ^ n) := by
  induction n with
  | zero => simpa using DegreeLengthBound.one
  | succ n ih => rw [pow_succ, pow_succ, add_mul, one_mul]; exact ih.mul hp

theorem DegreeLengthBound.prod {ι : Type} {d L : ι → ℕ} {p : ι → MvPolynomial σ ℤ} (S : Finset ι)
    (h : ∀ i ∈ S, DegreeLengthBound (d i) (L i) (p i)) : DegreeLengthBound (∑ i ∈ S, d i) (∏ i ∈ S, L i) (∏ i ∈ S, p i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using DegreeLengthBound.one
  | insert a S ha ih =>
    rw [sum_insert ha, prod_insert ha, prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem DegreeLengthBound.aeval {d L M : ℕ} {p : MvPolynomial σ ℤ} (hp : DegreeLengthBound d L p) {g : σ → MvPolynomial τ ℤ} (hM : 1 ≤ M)
    (hg : ∀ i, DegreeLengthBound 1 M (g i)) : DegreeLengthBound d (L * M ^ d) (aeval g p) := by
  refine hp.lin (MvPolynomial.aeval g).toRingHom.toAddMonoidHom fun m hm => ?_
  have := DegreeLengthBound.prod m.support fun i _ => (hg i).pow (m i)
  rw [prod_pow_eq_pow_sum] at this
  show DegreeLengthBound d (M ^ d) (MvPolynomial.aeval g (MvPolynomial.monomial m 1))
  rw [aeval_monomial, map_one, one_mul]
  exact this.mono (by simpa [Finsupp.sum] using hm) (Nat.pow_le_pow_right hM hm)

theorem DegreeLengthBound.det {n : Type} [Fintype n] [DecidableEq n] {d L : ℕ} {A : Matrix n n (MvPolynomial σ ℤ)}
    (h : ∀ i j, DegreeLengthBound d L (A i j)) :
    DegreeLengthBound (Fintype.card n * d) ((Fintype.card n).factorial * L ^ Fintype.card n) A.det := by
  rw [Matrix.det_apply]
  have := DegreeLengthBound.sum (univ : Finset (Equiv.Perm n)) fun π _ =>
    (DegreeLengthBound.prod (univ : Finset n) fun i _ => h (π i) i).smul ((Equiv.Perm.sign π : ℤˣ) : ℤ)
  simpa [Fintype.card_perm, Units.smul_def] using this

theorem DegreeLengthBound.coeff {r d L : ℕ} {p : MvPolynomial (Fin (r + 1)) ℤ} (hp : DegreeLengthBound d L p) (i : ℕ) :
    DegreeLengthBound d L ((finSuccEquiv ℤ r p).coeff i) := by
  classical
  constructor
  · by_cases h : (finSuccEquiv ℤ r p).coeff i = 0
    · simp [h]
    · exact le_trans (Nat.le_add_right _ _) ((totalDegree_coeff_finSuccEquiv_add_le p i h).trans hp.1)
  · refine le_trans ?_ hp.2
    have hinj : Function.Injective fun m : Fin r →₀ ℕ => m.cons i := Finsupp.cons_right_injective i
    simp only [len, finSuccEquiv_coeff_coeff]
    rw [← sum_image (f := fun m => (p.coeff m).natAbs) (hinj.injOn)]
    refine sum_le_sum_of_subset fun m hm => ?_
    obtain ⟨m', hm', rfl⟩ := mem_image.1 hm
    exact mem_support_coeff_finSuccEquiv.1 hm'

theorem pow_mul_aeval_mem {K : Type} [Field K] (A : Subring K) {π : K} (hπ : π ∈ A) {x : σ → K}
    (hx : ∀ i, π * x i ∈ A) {p : MvPolynomial σ ℤ} {d : ℕ} (hp : p.totalDegree ≤ d) : π ^ d * aeval x p ∈ A := by
  rw [p.as_sum, map_sum, mul_sum]
  refine A.sum_mem fun m hm => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ((le_totalDegree hm).trans hp)
  have : π ^ ((m.sum fun _ e => e) + k) * MvPolynomial.aeval x (MvPolynomial.monomial m (p.coeff m)) =
      ((p.coeff m : ℤ) : K) * π ^ k * ∏ i ∈ m.support, (π * x i) ^ m i := by
    simp only [aeval_monomial, Finsupp.prod, Finsupp.sum, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, pow_add,
      eq_intCast]
    ring
  rw [this]
  exact A.mul_mem (A.mul_mem (intCast_mem A _) (A.pow_mem hπ _)) (A.prod_mem fun i _ => A.pow_mem (hx i) _)

end SiegelEffective.IntegralNullstellensatz
