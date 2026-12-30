import Gln.GaussianModel.Ramanujan.Module.ProjectiveSpace
import Mathlib.RingTheory.Noetherian.Orzech

noncomputable section
namespace RamanujanBound.Symmetric
open MvPolynomial Axes Finset

abbrev Poly (r : ℕ) := MvPolynomial (Fin r × Fin 2) ℤ

abbrev Exp (r : ℕ) := Fin r × Fin 2 →₀ ℕ

variable {r : ℕ} (e : Fin r → ℤ) {d d' : Exp r} {S S' : Finset (Fin r)} {i k : Fin r} {m : ℤ}

theorem weight_apply (d : Exp r) (i) :
    Finsupp.weight (fun s : Fin r × Fin 2 => (Pi.single s.1 1 : Fin r → ℤ)) d i = d (i, 0) + d (i, 1) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_prod_type, Pi.single_apply, sum_add_distrib]

def Valid (m : ℤ) (d : Exp r) : Prop := ∀ i, (d (i, 0) + d (i, 1) : ℤ) = m - e i

theorem valid_iff : Valid e m d ↔ Finsupp.weight (fun s : Fin r × Fin 2 => (Pi.single s.1 1 : Fin r → ℤ)) d = m • 1 - e := by
  simp [funext_iff, weight_apply, Valid]

theorem Valid.mem {e} (h : Valid e m d) (c : ℤ) : monomial d c ∈ linesDeg r (m • 1 - e) :=
  isWeightedHomogeneous_monomial _ _ _ ((valid_iff e).1 h)

theorem valid_finite (m : ℤ) : {d | Valid e m d}.Finite :=
  (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun s => (m - e s.1).toNat)).subset fun d h ⟨i, b⟩ => by
    have := h i
    fin_cases b <;> simp <;> omega

theorem linesDeg_le (m : ℤ) {N : Submodule ℤ (Poly r)} (h : ∀ d, Valid e m d → monomial d 1 ∈ N) : linesDeg r (m • 1 - e) ≤ N := by
  intro t ht
  induction ht using IsWeightedHomogeneous.induction_on with
  | zero => exact zero_mem _
  | add _ _ _ _ a b => exact add_mem a b
  | monomial d c w => simpa only [smul_monomial, smul_eq_mul, mul_one] using N.smul_mem c (h d ((valid_iff e).2 w))

def term (S : Finset (Fin r)) : Exp r := Finsupp.equivFunOnFinite.symm fun s => if s.1 ∈ S ↔ s.2 = 1 then 1 else 0

@[simp] theorem term_zero : term S (i, 0) = if i ∈ S then 0 else 1 := by simp [term]
@[simp] theorem term_one : term S (i, 1) = if i ∈ S then 1 else 0 := by simp [term]

theorem valid_add : Valid e (m + 1) (d + term S) ↔ Valid e m d := forall_congr' fun i => by
  by_cases h : i ∈ S <;> simp [h] <;> omega

theorem elementary_eq (j : ℕ) : elementary r j = ∑ S ∈ powersetCard j univ, monomial (term S) 1 := by
  have h (S : Finset (Fin r)) : monomial (term S) (1 : ℤ) = (∏ i ∈ S, X (i, 1)) * ∏ i ∈ univ \ S, X (i, 0) := by
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_pow, Fintype.prod_prod_type, ← prod_mul_prod_compl S]
    congr 1 <;> exact prod_congr rfl fun i h => by simp_all
  simp only [elementary, add_comm (Polynomial.C _), prod_add, Polynomial.finsetSum_coeff, prod_mul_distrib, ← map_prod, prod_const,
    Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, powersetCard_eq_filter, sum_filter, h]
  simp [eq_comm]

def invIndexAddThree (i : Fin r) : ℚ := (i + 3 : ℚ)⁻¹

theorem tie_pos_and_lt_half (i : Fin r) : 0 < invIndexAddThree i ∧ invIndexAddThree i < 2⁻¹ :=
  ⟨by unfold invIndexAddThree; positivity, inv_strictAnti₀ two_pos (by have := Nat.cast_nonneg (α := ℚ) i; linarith)⟩

def height (d : Exp r) (i : Fin r) : ℚ := (2 * d (i, 1) + e i : ℤ) + invIndexAddThree i

theorem height_add : height e (d + term S) i = height e d i + if i ∈ S then 2 else 0 := by
  by_cases h : i ∈ S <;> simp [height, h]; ring

variable {e} in
theorem le_of_height_le (h : height e d k ≤ height e d i) : 2 * d (k, 1) + e k ≤ 2 * d (i, 1) + e i := by
  rw [← Int.lt_add_one_iff, ← Int.cast_lt (R := ℚ), Int.cast_add _ 1]
  have := tie_pos_and_lt_half i; have := tie_pos_and_lt_half k
  unfold height at h; grind

theorem height_injective (d : Exp r) : (height e d).Injective := fun i k h => by
  have := (le_of_height_le h.le).antisymm (le_of_height_le h.ge)
  rw [height, height, this] at h
  simpa [invIndexAddThree, Fin.ext_iff] using h

def Top (d : Exp r) (S : Finset (Fin r)) : Prop := ∀ i ∈ S, ∀ k ∉ S, height e d k < height e d i

variable {e}

theorem Top.subset (h : Top e d S) (h' : Top e d S') (c : #S ≤ #S') : S ⊆ S' := fun i hi => by
  by_contra n
  have : S' ⊆ S := fun k hk => by_contra fun n' => (h i hi k n').asymm (h' k hk i n)
  exact n (eq_of_subset_of_card_le this c ▸ hi)

theorem Top.unique (h : Top e d S) (h' : Top e d S') (c : #S = #S') : S = S' := (h.subset h' c.le).antisymm (h'.subset h c.ge)

theorem Top.add (h : Top e d S) (h' : Top e d S') : Top e (d + term S) S' := fun i hi k hk => by
  have := h' i hi k hk; have := fun a => h k a i
  simp only [height_add]; grind

theorem top_of_max (h : ∀ S', #S' = #S → ∑ i ∈ S', height e d i ≤ ∑ i ∈ S, height e d i) : Top e d S := fun i hi k hk => by
  refine lt_of_le_of_ne ?_ ((height_injective e d).ne (by grind))
  have := h (insert k (S.erase i)) (by grind)
  rw [sum_insert (by simp [hk]), sum_erase_eq_sub hi] at this
  linarith

variable (e) in
theorem exists_top (d : Exp r) (j : Fin (r + 1)) :
    ∃ S, #S = j ∧ Top e d S ∧ ∀ S', #S' = j → S' ≠ S → ∑ i ∈ S', height e d i < ∑ i ∈ S, height e d i := by
  obtain ⟨S, c, h⟩ := (powersetCard j univ).exists_max_image (∑ i ∈ ·, height e d i) (by simpa using j.is_le)
  simp only [mem_powersetCard_univ] at c h
  have t : Top e d S := top_of_max (c ▸ h)
  refine ⟨S, c, t, fun S' c' n => lt_of_not_ge fun l => n (Top.unique (top_of_max fun U u => ?_) t (by omega))⟩
  exact (h U (by omega)).trans l

variable (e) in
def top (d : Exp r) (j : Fin (r + 1)) : Finset (Fin r) := (exists_top e d j).choose

@[simp] theorem card_top (j) : #(top e d j) = j := (exists_top e d j).choose_spec.1

theorem top_top (j) : Top e d (top e d j) := (exists_top e d j).choose_spec.2.1

variable (e) in
def lead (j : Fin (r + 1)) (d : Exp r) : Exp r := d + term (top e d j)

@[simp] theorem top_lead (j) : top e (lead e j d) = top e d := funext fun k => (top_top k).unique ((top_top j).add (top_top k)) (by simp)

theorem lead_injective (j) : (lead e j).Injective := fun d d' h => by
  have : top e d = top e d' := by simpa using congr(top e $h)
  simpa [lead, this] using h

theorem lead_confluent (he : ∀ i, e i = 0 ∨ e i = 1) (v : Valid e m d) {j j'} (n : j ≠ j') (h : lead e j' d' = lead e j d) :
    ∃ c, lead e j' c = d := by
  have t : top e d' = top e d := by simpa using congr(top e $h)
  have T := top_top (e := e) (d := d) j; have T' := top_top (e := e) (d := d) j'; have T'' := top_top (e := e) (d := d') j'
  have c := card_top (e := e) (d := d) j; have c' := card_top (e := e) (d := d) j'
  rw [lead, lead, t] at h; rw [t] at T''
  generalize top e d j = S at *; generalize top e d j' = S' at *
  have h0 (i) := congr($h (i, 0)); have h1 (i) := congr($h (i, 1)); have hh (i) := congr(height e $h i)
  simp only [Finsupp.add_apply, term_zero, term_one, height_add] at h0 h1 hh
  obtain ⟨l, hl⟩ : ∃ l, ¬ (l ∈ S ↔ l ∈ S') := not_forall.1 fun a => n (Fin.ext (by rw [← c, ← c', Finset.ext a]))
  have le : term S' ≤ d := fun ⟨i, b⟩ => by
    have := fun a b => le_of_height_le (T i a l b).le; have := fun a b => le_of_height_le (T l a i b).le
    have := fun a b => le_of_height_le (T'' i a l b).le; have := fun a b => le_of_height_le (T'' l a i b).le
    have := fun a b c d => (T i a l b).asymm (T' l c i d); have := fun a b c d => (T l a i b).asymm (T' i c l d)
    have := h0 i; have := h1 i; have := h0 l; have := h1 l; have := v i; have := v l; have := he i; have := he l
    clear h0 h1 hh he
    fin_cases b <;> simp <;> grind
  obtain ⟨a, rfl⟩ := le_iff_exists_add'.1 le
  suffices Top e a S' from ⟨a, by rw [lead, (top_top j').unique this (by simp [c'])]⟩
  intro i hi k hk
  have := hh i; have := hh k; have := hh l; have := T'' i hi k hk; have := T'' i hi l; have := fun a => T'' l a k hk
  have p := fun a => T i a l; have q := fun a => T l a k; have p' := fun a => T l a i; have q' := fun a => T k a l
  clear h0 h1 hh he
  simp only [height_add] at *
  grind

variable (e) in
def leads (k : Multiset (Fin (r + 1))) (d : Exp r) : Exp r := d + (k.map fun j => term (top e d j)).sum

@[simp] theorem leads_zero : leads e 0 d = d := by simp [leads]

theorem leads_cons (j k) : leads e (j ::ₘ k) d = lead e j (leads e k d) := by
  have h (j k) (t : top e (leads e k d) = top e d) : leads e (j ::ₘ k) d = lead e j (leads e k d) := by
    rw [lead, t]; simp [leads]; abel
  refine h j k ?_
  induction k using Multiset.induction with
  | empty => simp
  | cons j k t => rw [h j k t, top_lead, t]

theorem Valid.leads (v : Valid e m d) (k) : Valid e (m + Multiset.card k) (leads e k d) := by
  induction k using Multiset.induction with
  | empty => simpa
  | cons j k t => simpa [leads_cons, ← add_assoc, lead, valid_add]

variable (e) in
def Reduced (d : Exp r) : Prop := ∀ j c, lead e j c ≠ d

theorem Reduced.mem (he : ∀ i, e i = 0 ∨ e i = 1) (b : Reduced e d) (v : Valid e m d) {j k} (h : lead e j d' = leads e k d) : j ∈ k := by
  induction k using Multiset.induction generalizing d' with
  | empty => exact (b j d' (by simpa using h)).elim
  | cons i k t =>
    by_cases n : i = j
    · simp [n]
    obtain ⟨c, h⟩ := lead_confluent he (v.leads k) n (h.trans (leads_cons ..))
    exact Multiset.mem_cons_of_mem (t h)

theorem Reduced.unique (he : ∀ i, e i = 0 ∨ e i = 1) (b : Reduced e d) (v : Valid e m d) (b' : Reduced e d') {m'} (v' : Valid e m' d') {k k'}
    (h : leads e k d = leads e k' d') : k = k' ∧ d = d' := by
  induction k using Multiset.induction generalizing k' with
  | empty =>
    induction k' using Multiset.induction with
    | empty => simpa using h
    | cons j k => exact (b j _ (by simpa [leads_cons] using h.symm)).elim
  | cons j k t =>
    rw [leads_cons] at h
    obtain ⟨k', rfl⟩ := Multiset.exists_cons_of_mem (b'.mem he v' h)
    simpa using t (lead_injective j (h.trans (leads_cons ..)))

theorem Reduced.le (he : ∀ i, e i = 0 ∨ e i = 1) (b : Reduced e d) (v : Valid e m d) : m ≤ r := by
  by_contra! l
  obtain ⟨c, hc, n⟩ := exists_mem_notMem_of_card_lt_card (s := univ.image fun i => d (i, 1) + e i) (t := Ioc 0 m)
    (card_image_le.trans_lt (by simpa))
  simp only [mem_image, mem_univ, true_and, not_exists, mem_Ioc] at n hc
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin r), ∀ i, i ∈ S ↔ c < d (i, 1) + e i := ⟨univ.filter fun i => c < d (i, 1) + e i, by simp⟩
  have le : term S ≤ d := fun ⟨i, b⟩ => by
    have := v i; have := he i; have := n i; have := hS i
    fin_cases b <;> simp <;> grind
  obtain ⟨a, rfl⟩ := le_iff_exists_add'.1 le
  suffices Top e a S from b ⟨#S, by simpa using card_le_univ S⟩ a (by rw [lead, (top_top _).unique this (card_top _)])
  refine fun i hi k hk => lt_of_not_ge fun h => ?_
  have := le_of_height_le h; have p := hS i; have q := hS k; have s := n k; have := he i; have := he k
  simp [hi, hk] at p q s
  omega

end RamanujanBound.Symmetric
