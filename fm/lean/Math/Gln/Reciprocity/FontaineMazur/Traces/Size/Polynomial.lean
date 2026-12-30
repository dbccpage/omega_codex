import Mathlib
import Gln.ForMathlib.Compatibility.ShortNames

noncomputable section

open MvPolynomial Finset

namespace FontaineMazurTheory.Traces.Size

variable {σ : Type*} {f g : MvPolynomial σ ℤ} {D H D' H' : ℕ}

def length (f : MvPolynomial σ ℤ) : ℕ := ∑ n ∈ f.support, (f.coeff n).natAbs

theorem length_eq_sum {s : Finset (σ →₀ ℕ)} (h : f.support ⊆ s) :
    length f = ∑ n ∈ s, (f.coeff n).natAbs :=
  sum_subset h fun n _ hn => by simpa using hn

@[simp] theorem length_zero : length (0 : MvPolynomial σ ℤ) = 0 := by simp [length]

@[simp] theorem length_neg : length (-f) = length f := by simp [length]

@[simp] theorem length_monomial (n : σ →₀ ℕ) (c : ℤ) : length (monomial n c) = c.natAbs := by
  classical
  simp [length_eq_sum (support_monomial_subset (s := n) (a := c))]

theorem natAbs_coeff_le_length (f : MvPolynomial σ ℤ) (n : σ →₀ ℕ) :
    (f.coeff n).natAbs ≤ length f := by
  classical
  rw [length_eq_sum (subset_insert n f.support)]
  exact single_le_sum (f := fun n => (f.coeff n).natAbs) (by simp) (mem_insert_self ..)

theorem length_add_le (f g : MvPolynomial σ ℤ) : length (f + g) ≤ length f + length g := by
  classical
  rw [length_eq_sum support_add, length_eq_sum (subset_union_left (s₂ := g.support)),
    length_eq_sum (subset_union_right (s₁ := f.support)), ← sum_add_distrib]
  exact sum_le_sum fun n _ => by rw [CompatibilityTheory.MvPolynomial.coeff_add]; exact Int.natAbs_add_le ..

theorem length_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    length (∑ i ∈ s, f i) ≤ ∑ i ∈ s, length (f i) :=
  le_sum_of_subadditive length (by simp) length_add_le s f

theorem length_mul_le (f g : MvPolynomial σ ℤ) : length (f * g) ≤ length f * length g := by
  conv_lhs => rw [f.as_sum, g.as_sum, sum_mul_sum]
  conv_rhs => rw [length, length, sum_mul_sum]
  refine (length_sum_le ..).trans (sum_le_sum fun a _ => (length_sum_le ..).trans ?_)
  simp [monomial_mul, Int.natAbs_mul]

variable (σ) in
theorem exists_linearOrder_wellFoundedGT [Finite σ] : ∃ _ : LinearOrder σ, WellFoundedGT σ := by
  obtain ⟨_, -⟩ := exists_wellOrder σ
  exact ⟨‹_›, inferInstance⟩

theorem length_le_of_mul [Finite σ] (hg : g ≠ 0) {n : ℕ} (hf : #f.support ≤ n) :
    length f ≤ (2 + length g) ^ n * length (f * g) := by
  obtain ⟨_, _⟩ := exists_linearOrder_wellFoundedGT σ
  let m : MonomialOrder σ := .lex
  induction n generalizing f with
  | zero => simp_all
  | succ n ih =>
    rcases eq_or_ne f 0 with rfl | ne
    · simp
    set t := monomial (m.degree f) (m.leadingCoeff f) with ht
    have lead : length t ≤ length (f * g) := by
      refine le_trans ?_ (natAbs_coeff_le_length _ (m.degree (f * g)))
      rw [show (f * g).coeff (m.degree (f * g)) = m.leadingCoeff (f * g) from rfl, m.leadingCoeff_mul, Int.natAbs_mul, length_monomial]
      exact Nat.le_mul_of_pos_right _ (by simpa using hg)
    have sub : (f - t).support ⊆ f.support.erase (m.degree f) := fun k hk => by
      rcases eq_or_ne (m.degree f) k with rfl | h
      · simp [ht, MonomialOrder.leadingCoeff] at hk
      · simpa [ht, coeff_monomial, h, h.symm] using hk
    have rest := ih (f := f - t) ((card_le_card sub).trans (by
      rw [card_erase_of_mem (m.degree_mem_support ne)]; omega))
    have prod : length ((f - t) * g) ≤ length (f * g) + length (f * g) * length g := by
      rw [sub_mul, sub_eq_add_neg]
      grw [length_add_le, length_neg, length_mul_le t, lead]
    calc length f ≤ length (f - t) + length t := by simpa using length_add_le (f - t) t
      _ ≤ (2 + length g) ^ n * (length (f * g) + length (f * g) * length g) +
          (2 + length g) ^ n * length (f * g) :=
        add_le_add (by grw [rest, prod]) (lead.trans (Nat.le_mul_of_pos_left _ (by positivity)))
      _ = _ := by ring

section Exponents

variable [Fintype σ]

variable (σ) in
open Classical in
def exponents (D : ℕ) : Finset (σ →₀ ℕ) :=
  (Fintype.piFinset fun _ : σ => range (D + 1)).map Finsupp.equivFunOnFinite.symm.toEmbedding

@[simp] theorem mem_exponents {n : σ →₀ ℕ} : n ∈ exponents σ D ↔ ∀ i, n i ≤ D := by
  simp [exponents]

@[simp] theorem card_exponents : #(exponents σ D) = (D + 1) ^ Fintype.card σ := by
  simp [exponents]

end Exponents

structure Bounded (f : MvPolynomial σ ℤ) (D H : ℕ) : Prop where
  degreeOf_le : ∀ i, f.degreeOf i ≤ D
  length_le : length f ≤ 2 ^ H

theorem eventually_bounded (f : MvPolynomial σ ℤ) : ∀ᶠ D in Filter.atTop, Bounded f D D := by
  filter_upwards [Filter.eventually_ge_atTop f.totalDegree, Filter.eventually_ge_atTop (length f)]
    with D h h'
  exact ⟨fun i => (degreeOf_le_totalDegree f i).trans h, h'.trans Nat.lt_two_pow_self.le⟩

namespace Bounded

theorem mono (h : Bounded f D H) (hD : D ≤ D') (hH : H ≤ H') : Bounded f D' H' :=
  ⟨fun i => (h.1 i).trans hD, h.2.trans (Nat.pow_le_pow_right two_pos hH)⟩

protected theorem monomial {n : σ →₀ ℕ} {c : ℤ} (hn : ∀ i, n i ≤ D) (hc : c.natAbs ≤ 2 ^ H) :
    Bounded (monomial n c) D H :=
  ⟨fun i => degreeOf_le_iff.2 fun _ hm => mem_singleton.1 (support_monomial_subset hm) ▸ hn i,
    by rwa [length_monomial]⟩

@[simp] protected theorem zero : Bounded (0 : MvPolynomial σ ℤ) D H := ⟨by simp, by simp⟩

@[simp] protected theorem one : Bounded (1 : MvPolynomial σ ℤ) D H :=
  Bounded.monomial (n := 0) (c := 1) (by simp) Nat.one_le_two_pow

protected theorem neg (h : Bounded f D H) : Bounded (-f) D H :=
  ⟨by simpa using h.1, by simpa using h.2⟩

protected theorem mul (h : Bounded f D H) (h' : Bounded g D' H') :
    Bounded (f * g) (D + D') (H + H') :=
  ⟨fun i => (degreeOf_mul_le i f g).trans (add_le_add (h.1 i) (h'.1 i)),
    by grw [length_mul_le, h.2, h'.2, pow_add]⟩

protected theorem sum {ι : Type*} {s : Finset ι} {f : ι → MvPolynomial σ ℤ} {c : ℕ}
    (h : ∀ i ∈ s, Bounded (f i) D H) (hs : #s ≤ 2 ^ c) : Bounded (∑ i ∈ s, f i) D (H + c) :=
  ⟨fun j => (degreeOf_sum_le j s f).trans (Finset.sup_le fun i hi => (h i hi).1 j), by
    grw [length_sum_le, sum_le_card_nsmul s _ _ fun i hi => (h i hi).2, smul_eq_mul, hs, pow_add,
      mul_comm]⟩

protected theorem prod {ι : Type*} {s : Finset ι} {f : ι → MvPolynomial σ ℤ}
    (h : ∀ i ∈ s, Bounded (f i) D H) : Bounded (∏ i ∈ s, f i) (#s * D) (#s * H) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [forall_mem_cons] at h
    rw [prod_cons, card_cons]
    exact (h.1.mul (ih h.2)).mono (by linarith) (by linarith)

protected theorem pow (h : Bounded f D H) (n : ℕ) : Bounded (f ^ n) (n * D) (n * H) := by
  simpa using Bounded.prod (s := range n) fun _ _ => h

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (MvPolynomial σ ℤ)}

protected theorem det (h : ∀ i j, Bounded (M i j) D H) :
    Bounded M.det (Fintype.card ι * D) (Fintype.card ι * H + Fintype.card (Equiv.Perm ι)) := by
  rw [Matrix.det_apply]
  refine .sum (fun π _ => ?_) Nat.lt_two_pow_self.le
  have := Bounded.prod (s := univ) fun i _ => h (π i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e | e
  · simpa [e] using this
  · simpa [e] using this.neg

protected theorem adjugate (h : ∀ i j, Bounded (M i j) D H) (i j : ι) : Bounded (M.adjugate i j)
    (Fintype.card ι * D) (Fintype.card ι * H + Fintype.card (Equiv.Perm ι)) := by
  rw [Matrix.adjugate_apply]
  refine .det fun a b => ?_
  rw [Matrix.updateRow_apply, Pi.single_apply]
  split_ifs <;> simp [h]

theorem abs_coeff_le (h : Bounded f D H) (n : σ →₀ ℕ) : |f.coeff n| ≤ 2 ^ H := by
  have := (natAbs_coeff_le_length f n).trans h.2
  zify at this
  exact this

variable [Fintype σ]

theorem support_subset (h : Bounded f D H) : f.support ⊆ exponents σ D := fun n hn =>
  mem_exponents.2 fun i => degreeOf_le_iff.1 (h.1 i) n hn

theorem of_mul (h : Bounded (f * g) D H) (hg : Bounded g D' H') (ne : g ≠ 0) :
    Bounded f D ((H' + 2) * (D + 1) ^ Fintype.card σ + H) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have deg (i) : f.degreeOf i ≤ D := by
    have := h.1 i
    rw [degreeOf_mul_eq hf ne] at this
    omega
  have card := card_le_card (support_subset ⟨deg, Nat.lt_two_pow_self.le⟩)
  have : 2 + length g ≤ 2 ^ (H' + 2) := by
    have := hg.2
    have := H'.one_le_two_pow
    rw [pow_add]
    omega
  exact ⟨deg, by grw [length_le_of_mul ne card, card_exponents, this, h.2, ← pow_mul, ← pow_add]⟩

theorem mul_card_le (h : Bounded f D H) (ne : f ≠ 0) {t : Multiset (MvPolynomial σ ℤ)} {τ : ℕ}
    (dvd : t.prod ∣ f) (large : ∀ c : ℤ, C c ∈ t → 2 ^ τ ≤ c.natAbs) :
    τ * t.card ≤ H + τ * (Fintype.card σ * D) := by
  obtain ⟨_, _⟩ := exists_linearOrder_wellFoundedGT σ
  let m : MonomialOrder σ := .lex
  let ν : MvPolynomial σ ℤ →* ℕ :=
    { toFun f := (m.leadingCoeff f).natAbs * (2 ^ τ) ^ ∑ i, m.degree f i
      map_one' := by simp
      map_mul' f g := by
        rcases eq_or_ne f 0 with rfl | hf
        · simp
        rcases eq_or_ne g 0 with rfl | hg
        · simp
        simp only [m.leadingCoeff_mul, m.degree_mul hf hg, Finsupp.add_apply, sum_add_distrib,
          Int.natAbs_mul]
        ring }
  have hν (f) : ν f = (m.leadingCoeff f).natAbs * (2 ^ τ) ^ ∑ i, m.degree f i := rfl
  have each (π) (hπ : π ∈ t) : 2 ^ τ ≤ ν π := by
    rw [hν]
    by_cases h0 : m.degree π = 0
    · simpa [h0] using large (m.leadingCoeff π) (m.eq_C_of_degree_eq_zero h0 ▸ hπ)
    · have : π ≠ 0 := by rintro rfl; simp at h0
      refine le_trans (Nat.le_self_pow ?_ _) (Nat.le_mul_of_pos_left _ (by simpa using this))
      simpa [Finsupp.ext_iff] using h0
  rw [← Nat.pow_le_pow_iff_right one_lt_two, pow_add, pow_mul, pow_mul]
  calc (2 ^ τ) ^ t.card ≤ ν t.prod := by
        simpa [map_multiset_prod] using
          Multiset.pow_card_le_prod (s := t.map ν) (a := 2 ^ τ) (by simpa using each)
    _ ≤ ν f := Nat.le_of_dvd (by simpa [hν] using ne) (map_dvd ν dvd)
    _ ≤ _ := Nat.mul_le_mul ((natAbs_coeff_le_length ..).trans h.2)
        (Nat.pow_le_pow_right (by positivity) (sum_le_card_nsmul _ _ D fun i _ =>
          mem_exponents.1 (h.support_subset (m.degree_mem_support ne)) i))

theorem card_le (h : Bounded f D H) (ne : f ≠ 0) {t : Multiset (MvPolynomial σ ℤ)}
    (dvd : t.prod ∣ f) (irreducible : ∀ π ∈ t, Irreducible π) :
    t.card ≤ H + Fintype.card σ * D := by
  refine (one_mul _).ge.trans ((h.mul_card_le (τ := 1) ne dvd fun c hc => ?_).trans (by simp))
  have h0 : c ≠ 0 := fun e => (irreducible _ hc).ne_zero (by simp [e])
  have h1 : c.natAbs ≠ 1 := fun e =>
    (irreducible _ hc).not_isUnit ((Int.isUnit_iff_natAbs_eq.2 e).map _)
  omega

end Bounded

def IsModerate (f : ℕ → ℕ) : Prop := ∃ C : ℕ, ∀ n, f n ≤ (n + 2) ^ C

namespace IsModerate

variable {f g : ℕ → ℕ}

protected theorem id : IsModerate fun n => n := ⟨1, by simp⟩

protected theorem const (c : ℕ) : IsModerate fun _ => c :=
  ⟨c, fun _ => (Nat.lt_pow_self (by omega)).le⟩

protected theorem mul (hf : IsModerate f) (hg : IsModerate g) : IsModerate fun n => f n * g n := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun n => by grw [pow_add, ← ha, ← hb]⟩

protected theorem add (hf : IsModerate f) (hg : IsModerate g) : IsModerate fun n => f n + g n := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b + 1, fun n => ?_⟩
  have h : f n ≤ (n + 2) ^ (a + b) := (ha n).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h' : g n ≤ (n + 2) ^ (a + b) := (hb n).trans (Nat.pow_le_pow_right (by omega) (by omega))
  rw [pow_succ]
  nlinarith

protected theorem pow (hf : IsModerate f) (k : ℕ) : IsModerate fun n => f n ^ k := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a * k, fun n => by grw [pow_mul, ← ha]⟩

theorem eventually_le_two_pow (hf : IsModerate f) : ∀ᶠ n in Filter.atTop, f n ≤ 2 ^ n := by
  obtain ⟨a, ha⟩ := hf
  have := (tendsto_pow_const_div_const_pow_of_one_lt a (r := 2) one_lt_two).comp
    (Filter.tendsto_add_atTop_nat 2)
  filter_upwards [this.eventually_le_const (u := 1 / 4) (by norm_num)] with n hn
  refine (ha n).trans ?_
  rw [Function.comp, div_le_iff₀ (by positivity), pow_add] at hn
  rify
  push_cast at hn
  linarith

end IsModerate

macro "moderate" : tactic => `(tactic| repeat' with_reducible first
  | exact IsModerate.id | exact IsModerate.const _ | assumption
  | apply IsModerate.add | apply IsModerate.mul | apply IsModerate.pow)

end FontaineMazurTheory.Traces.Size
