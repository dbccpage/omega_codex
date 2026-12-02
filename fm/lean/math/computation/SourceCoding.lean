import computation.BinaryCoding

/-!
# Kraft's inequality and the single-shot source coding bound over integer counts

Spine rung 4 (Information), exit test "Shannon's source coding bound recovered in the Codex's
terms". DAG nodes DER-501 (Kraft) and DER-502 (integer Shannon bound and attainment).

Source: new derivation. No legacy Lean is reconstructed; the legacy trees read for this slice
(anomalon@cdbd787a9f011d6e3391db12a04d3c9e5436e8a5 `omega_engine/crates_rs/omega_finite_probability`,
TFQM@e45ed2e133920aa3790af8c5e072ee9829898490 `code/rust/src/finite_probability`) carry no Kraft
inequality and no source coding statement. Literature results proved here in integer form: Kraft
1949 (prefix codes), Shannon 1948 Theorem 9 in its single-shot form (expected length of a prefix
code is at least the entropy, and Shannon lengths come within one bit per symbol). McMillan 1956
(the same inequality for every uniquely decodable code) is not carried.

Layer: structural obstruction (`kraft`, `shannon_bound`, `source_coding_bound`) and operational
specification (`kraftCode`, `shLen`, `shannon_code_exists`). No performed witnessing, no physical
reading.

## How the logarithms are cleared

A source is a finite list of positive integer counts `n₁ … n_k` with total `n`; the letter `i`
has relative frequency `nᵢ / n`. A code gives letter `i` a length `lᵢ`. With
`H = Σ (nᵢ/n) log₂ (n/nᵢ)` the real inequality `H ≤ Σ (nᵢ/n) lᵢ` is, after multiplying by `n`
and exponentiating to base 2, the natural-number inequality

  `n ^ n ≤ 2 ^ (Σ nᵢ lᵢ) * Π nᵢ ^ nᵢ`.

Both sides are naturals, so no real-number host is used. The same clearing turns
`Σ (nᵢ/n) lᵢ < H + 1` into `2 ^ (Σ nᵢ lᵢ) * Π nᵢ ^ nᵢ < 2 ^ n * n ^ n`.

## Minimum: task, comparison class, cost measure

* Task: single-shot coding of the letters of the declared source, or coding with an externally
  known symbol count, by a prefix-free binary code. Arbitrary-length streams decode uniquely
  only when the empty codeword is absent (`prefix_decode_unique`). The singleton empty code
  remains allowed for the single-shot / known-count bound.
* Comparison class: every prefix-free list of `Bool` codewords (`source_coding_bound`); more
  widely every length vector whose Kraft sum at some level `L` is at most `2 ^ L`
  (`shannon_bound`).
* Cost measure: the total length `Σ nᵢ lᵢ` in bits over the `n` occurrences counted by the source.
* Excluded costs: the codebook (the table from letters to codewords), the counts themselves, and
  any cost of running the encoder or decoder, and framing or supplying the symbol count.
* Value: the floor is `n ^ n ≤ 2 ^ cost * Π nᵢ ^ nᵢ`; Shannon lengths meet it within the factor
  `2 ^ n` (strictly), and a prefix-free code with those lengths exists (`shannon_code_exists`).
  The exact minimum (Huffman) is not computed here.

## Admissions, by name

* `S0_lean_core_host`: Lean 4 core is the host logic.
* `integer_count_source`: the source is supplied as a list of positive natural counts. A source
  whose probabilities are not rational is outside this statement.
* `two_separated_marks`: the code alphabet is `Bool`, the two marks of DER-01, as in DER-184.

## Not recovered

No limit theorem, no typical-set or block-coding asymptotics, no real-valued entropy function, no
channel coding. Those stay with OWE-59.

Core Lean 4 only.
-/

namespace OmegaCodex.Computation.SourceCoding

open OmegaCodex.Computation.BinaryCoding

set_option linter.unusedSimpArgs false

/-! ## 0. Sums and products of lists of naturals -/

/-- Sum of a list of naturals. -/
def lsum : List Nat → Nat
  | [] => 0
  | x :: l => x + lsum l

/-- Product of a list of naturals. -/
def lprod : List Nat → Nat
  | [] => 1
  | x :: l => x * lprod l

theorem lsum_append (a b : List Nat) : lsum (a ++ b) = lsum a + lsum b := by
  induction a with
  | nil => simp [lsum]
  | cons x a ih => simp only [List.cons_append, lsum, ih]; omega

theorem lprod_append (a b : List Nat) : lprod (a ++ b) = lprod a * lprod b := by
  induction a with
  | nil => simp [lprod]
  | cons x a ih => simp only [List.cons_append, lprod, ih, Nat.mul_assoc]

theorem lsum_replicate (n a : Nat) : lsum (List.replicate n a) = n * a := by
  induction n with
  | zero => simp [lsum]
  | succ n ih => simp only [List.replicate_succ, lsum, ih, Nat.succ_mul]; omega

theorem lprod_replicate (n a : Nat) : lprod (List.replicate n a) = a ^ n := by
  induction n with
  | zero => simp [lprod]
  | succ n ih => simp only [List.replicate_succ, lprod, ih, Nat.pow_succ, Nat.mul_comm]

theorem lsum_perm {a b : List Nat} (h : a.Perm b) : lsum a = lsum b := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [lsum, ih]
  | swap x y l => simp only [lsum]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem lprod_perm {a b : List Nat} (h : a.Perm b) : lprod a = lprod b := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [lprod, ih]
  | swap x y l => simp only [lprod]; exact Nat.mul_left_comm _ _ _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem le_lsum_of_mem {m : Nat} : ∀ {l : List Nat}, m ∈ l → m ≤ lsum l
  | [], h => by cases h
  | x :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (le_lsum_of_mem h) (Nat.le_add_left _ _)

theorem pow_self_pos (n : Nat) : 0 < n ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · decide
  · exact Nat.pow_pos h

/-! ## 1. Prefix-free codes and Kraft's inequality (DER-501) -/

/-- A list of codewords is prefix-free: no codeword is a prefix of a codeword at another position.
Two equal codewords at different positions are excluded, since a word is a prefix of itself. -/
def PrefixFree (C : List (List Bool)) : Prop :=
  C.Pairwise (fun a b => ¬ a <+: b ∧ ¬ b <+: a)

instance (C : List (List Bool)) : Decidable (PrefixFree C) := by
  unfold PrefixFree; infer_instance

/-- Kraft sum of a list of lengths, scaled to level `L`: `Σ 2 ^ (L - l)`. -/
def kraftL (L : Nat) (ls : List Nat) : Nat := lsum (ls.map (fun l => 2 ^ (L - l)))

/-- Kraft sum of a code at level `L`. -/
def kraftSum (L : Nat) (C : List (List Bool)) : Nat := kraftL L (C.map List.length)

theorem kraftL_cons (L l : Nat) (ls : List Nat) : kraftL L (l :: ls) = 2 ^ (L - l) + kraftL L ls :=
  rfl

theorem kraftL_perm (L : Nat) {a b : List Nat} (h : a.Perm b) : kraftL L a = kraftL L b :=
  lsum_perm (h.map _)

/-- The codewords that start with the bit `b`, with that bit removed. -/
def branch (b : Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | [] :: C => branch b C
  | (x :: t) :: C => if x = b then t :: branch b C else branch b C

theorem mem_branch {b : Bool} {t : List Bool} :
    ∀ {C : List (List Bool)}, t ∈ branch b C ↔ (b :: t) ∈ C
  | [] => by simp [branch]
  | [] :: C => by
    have ih := mem_branch (b := b) (t := t) (C := C)
    simp [branch, ih]
  | (x :: u) :: C => by
    have ih := mem_branch (b := b) (t := t) (C := C)
    by_cases h : x = b
    · subst h; simp [branch, ih]
    · have h' : ¬ b = x := fun e => h e.symm
      simp [branch, h, h', ih]

theorem prefixFree_branch (b : Bool) {C : List (List Bool)} (h : PrefixFree C) :
    PrefixFree (branch b C) := by
  unfold PrefixFree at h ⊢
  induction C with
  | nil => exact List.Pairwise.nil
  | cons c C ih =>
    have hC := List.pairwise_cons.1 h
    cases c with
    | nil => exact ih hC.2
    | cons x u =>
      by_cases hx : x = b
      · subst hx
        simp only [branch, if_true]
        refine List.pairwise_cons.2 ⟨fun t ht => ?_, ih hC.2⟩
        have := hC.1 _ (mem_branch.1 ht)
        simp only [List.cons_prefix_cons, true_and] at this
        exact this
      · simp only [branch, hx, if_false]
        exact ih hC.2

/-- A prefix-free code that contains the empty word is exactly `[[]]`. -/
theorem prefixFree_nil_mem {C : List (List Bool)} (h : PrefixFree C) (hm : [] ∈ C) :
    C = [[]] := by
  unfold PrefixFree at h
  cases C with
  | nil => cases hm
  | cons c C =>
    have hC := List.pairwise_cons.1 h
    cases C with
    | nil =>
      rcases List.mem_cons.1 hm with e | e
      · rw [← e]
      · cases e
    | cons d D =>
      exfalso
      cases c with
      | nil => exact (hC.1 d List.mem_cons_self).1 List.nil_prefix
      | cons x u =>
        rcases List.mem_cons.1 hm with e | e
        · cases e
        · exact (hC.1 [] e).2 List.nil_prefix

theorem kraftSum_split (L : Nat) : ∀ (C : List (List Bool)), [] ∉ C →
    kraftSum (L + 1) C = kraftSum L (branch false C) + kraftSum L (branch true C)
  | [], _ => rfl
  | [] :: C, h => absurd List.mem_cons_self h
  | (x :: t) :: C, h => by
    have ih := kraftSum_split L C (fun hm => h (List.mem_cons_of_mem _ hm))
    have e : L + 1 - (t.length + 1) = L - t.length := by omega
    cases x
    · show 2 ^ (L + 1 - (t.length + 1)) + kraftSum (L + 1) C =
        (2 ^ (L - t.length) + kraftSum L (branch false C)) + kraftSum L (branch true C)
      rw [e, ih]; omega
    · show 2 ^ (L + 1 - (t.length + 1)) + kraftSum (L + 1) C =
        kraftSum L (branch false C) + (2 ^ (L - t.length) + kraftSum L (branch true C))
      rw [e, ih]; omega

/-- **Kraft's inequality.** For a prefix-free list of codewords of length at most `L`,
`Σ 2 ^ (L - lᵢ) ≤ 2 ^ L`. -/
theorem kraft : ∀ (L : Nat) (C : List (List Bool)), PrefixFree C → (∀ c ∈ C, c.length ≤ L) →
    kraftSum L C ≤ 2 ^ L := by
  intro L
  induction L with
  | zero =>
    intro C hpf hlen
    by_cases hm : [] ∈ C
    · rw [prefixFree_nil_mem hpf hm]; decide
    · cases C with
      | nil => decide
      | cons c C =>
        exfalso; apply hm
        have h0 := hlen c List.mem_cons_self
        have hc : c = [] := List.length_eq_zero_iff.1 (by omega)
        rw [hc]; exact List.mem_cons_self
  | succ L ih =>
    intro C hpf hlen
    by_cases hm : [] ∈ C
    · rw [prefixFree_nil_mem hpf hm]
      show 2 ^ (L + 1 - 0) + 0 ≤ 2 ^ (L + 1)
      exact Nat.le_refl _
    · rw [kraftSum_split L C hm]
      have h0 := ih (branch false C) (prefixFree_branch false hpf) (fun t ht => by
        have := hlen _ (mem_branch.1 ht)
        simp only [List.length_cons] at this; omega)
      have h1 := ih (branch true C) (prefixFree_branch true hpf) (fun t ht => by
        have := hlen _ (mem_branch.1 ht)
        simp only [List.length_cons] at this; omega)
      rw [Nat.pow_succ]; omega

/-- In a prefix-free code, a codeword that is a prefix of a codeword is that codeword. -/
theorem prefixFree_eq {C : List (List Bool)} (h : PrefixFree C) {a b : List Bool}
    (ha : a ∈ C) (hb : b ∈ C) (hab : a <+: b) : a = b := by
  unfold PrefixFree at h
  induction C with
  | nil => cases ha
  | cons c C ih =>
    have hC := List.pairwise_cons.1 h
    rcases List.mem_cons.1 ha with ea | ha' <;> rcases List.mem_cons.1 hb with eb | hb'
    · rw [ea, eb]
    · subst ea; exact absurd hab (hC.1 b hb').1
    · subst eb; exact absurd hab (hC.1 a ha').2
    · exact ih hC.2 ha' hb'

/-- Lossless: over a prefix-free code without the empty word, a concatenation of codewords
determines the sequence of codewords. -/
theorem prefix_decode_unique {C : List (List Bool)} (hpf : PrefixFree C) (hnil : [] ∉ C) :
    ∀ (u v : List (List Bool)), (∀ w ∈ u, w ∈ C) → (∀ w ∈ v, w ∈ C) →
      u.flatten = v.flatten → u = v := by
  intro u
  induction u with
  | nil =>
    intro v _ hv h
    cases v with
    | nil => rfl
    | cons b v =>
      exfalso
      have hb : b = [] := by
        have h' : b ++ v.flatten = [] := by simpa using h.symm
        exact (List.append_eq_nil_iff.1 h').1
      exact hnil (hb ▸ hv b List.mem_cons_self)
  | cons a u ih =>
    intro v hu hv h
    cases v with
    | nil =>
      exfalso
      have ha : a = [] := by
        have h' : a ++ u.flatten = [] := by simpa using h
        exact (List.append_eq_nil_iff.1 h').1
      exact hnil (ha ▸ hu a List.mem_cons_self)
    | cons b v =>
      have h' : a ++ u.flatten = b ++ v.flatten := by simpa using h
      have haC := hu a List.mem_cons_self
      have hbC := hv b List.mem_cons_self
      have hab : a = b := by
        have p1 : a <+: b ++ v.flatten := h' ▸ List.prefix_append a u.flatten
        have p2 : b <+: b ++ v.flatten := List.prefix_append b v.flatten
        rcases List.prefix_or_prefix_of_prefix p1 p2 with p | p
        · exact prefixFree_eq hpf haC hbC p
        · exact (prefixFree_eq hpf hbC haC p).symm
      subst hab
      have ht := ih v (fun w hw => hu w (List.mem_cons_of_mem _ hw))
        (fun w hw => hv w (List.mem_cons_of_mem _ hw)) (List.append_cancel_left h')
      rw [ht]

/-! ## 2. Converse of Kraft: the canonical code of a length vector -/

theorem ofBits_append (a b : List Bool) :
    ofBits (a ++ b) = ofBits a + 2 ^ a.length * ofBits b := by
  induction a with
  | nil => simp [ofBits]
  | cons x a ih =>
    have e : 2 * (2 ^ a.length * ofBits b) = 2 ^ a.length * 2 * ofBits b := by
      rw [Nat.mul_comm (2 ^ a.length) 2, Nat.mul_assoc]
    cases x
    · show 0 + 2 * ofBits (a ++ b) = (0 + 2 * ofBits a) + 2 ^ (a.length + 1) * ofBits b
      rw [ih, Nat.pow_succ]; omega
    · show 1 + 2 * ofBits (a ++ b) = (1 + 2 * ofBits a) + 2 ^ (a.length + 1) * ofBits b
      rw [ih, Nat.pow_succ]; omega

/-- Big-endian value of a word. -/
def bval (w : List Bool) : Nat := ofBits w.reverse

/-- The big-endian word of length `l` with value `v`. -/
def word (l v : Nat) : List Bool := (toBits l v).reverse

/-- Left end, at level `L`, of the block of length-`L` words that extend `w`. -/
def start (L : Nat) (w : List Bool) : Nat := bval w * 2 ^ (L - w.length)

theorem word_length (l v : Nat) : (word l v).length = l := by
  simp [word, toBits_length]

theorem bval_word {l v : Nat} (h : v < 2 ^ l) : bval (word l v) = v := by
  simp [bval, word, ofBits_toBits, Nat.mod_eq_of_lt h]

theorem bval_lt (w : List Bool) : bval w < 2 ^ w.length := by
  have := ofBits_lt w.reverse
  simpa [bval] using this

theorem bval_append (c e : List Bool) : bval (c ++ e) = bval e + 2 ^ e.length * bval c := by
  simp [bval, ofBits_append]

/-- A word and a word it is a prefix of have nested blocks at level `L`. -/
theorem start_of_prefix {L : Nat} {c d : List Bool} (h : c <+: d) (hd : d.length ≤ L) :
    start L c ≤ start L d ∧ start L d < start L c + 2 ^ (L - c.length) := by
  obtain ⟨e, rfl⟩ := h
  have hv := bval_lt e
  have hlen : (c ++ e).length = c.length + e.length := List.length_append
  have hk : L - c.length = e.length + (L - (c ++ e).length) := by omega
  have hT : 0 < 2 ^ (L - (c ++ e).length) := Nat.two_pow_pos _
  unfold start
  rw [bval_append, hk, Nat.pow_add]
  generalize 2 ^ (L - (c ++ e).length) = T at hT ⊢
  generalize 2 ^ e.length = P at hv ⊢
  generalize bval c = u
  generalize bval e = v at hv ⊢
  have e1 : (v + P * u) * T = v * T + u * (P * T) := by
    rw [Nat.add_mul, Nat.mul_comm P u, Nat.mul_assoc]
  have e2 : v * T < P * T := Nat.mul_lt_mul_of_pos_right hv hT
  rw [e1]
  constructor <;> omega

/-- Canonical code of a list of labelled lengths, read in the given order: each codeword is the
big-endian word of the next free block at level `L`. -/
def canon {α : Type} (L : Nat) : Nat → List (α × Nat) → List (α × List Bool)
  | _, [] => []
  | a, (x, l) :: r => (x, word l (a / 2 ^ (L - l))) :: canon L (a + 2 ^ (L - l)) r

theorem canon_spec {α : Type} (L : Nat) : ∀ (src : List (α × Nat)) (a : Nat),
    src.Pairwise (fun p q => p.2 ≤ q.2) → (∀ p ∈ src, p.2 ≤ L) →
    (∀ p ∈ src, 2 ^ (L - p.2) ∣ a) → a + kraftL L (src.map Prod.snd) ≤ 2 ^ L →
    (canon L a src).map (fun p => (p.1, p.2.length)) = src ∧
    (∀ p ∈ canon L a src, p.2.length ≤ L ∧ a ≤ start L p.2) ∧
    PrefixFree ((canon L a src).map Prod.snd)
  | [], a, _, _, _, _ => ⟨rfl, fun p hp => (by cases hp), List.Pairwise.nil⟩
  | (x, l) :: r, a, hs, hL, hdvd, hk => by
    have hs' := List.pairwise_cons.1 hs
    have hl : l ≤ L := hL (x, l) List.mem_cons_self
    have hd : 2 ^ (L - l) ∣ a := hdvd (x, l) List.mem_cons_self
    have hpos : 0 < 2 ^ (L - l) := Nat.two_pow_pos _
    have hk0 : a + (2 ^ (L - l) + kraftL L (r.map Prod.snd)) ≤ 2 ^ L := hk
    have hk' : a + 2 ^ (L - l) + kraftL L (r.map Prod.snd) ≤ 2 ^ L := by omega
    obtain ⟨ih1, ih2, ih3⟩ := canon_spec L r (a + 2 ^ (L - l)) hs'.2
      (fun p hp => hL p (List.mem_cons_of_mem _ hp))
      (fun p hp => by
        have hle : l ≤ p.2 := hs'.1 p hp
        have h1 : 2 ^ (L - p.2) ∣ 2 ^ (L - l) := Nat.pow_dvd_pow 2 (by omega)
        exact Nat.dvd_add (hdvd p (List.mem_cons_of_mem _ hp)) h1)
      hk'
    have hv : a / 2 ^ (L - l) < 2 ^ l := by
      rw [Nat.div_lt_iff_lt_mul hpos, ← Nat.pow_add]
      have e : l + (L - l) = L := by omega
      rw [e]; omega
    have hstart : start L (word l (a / 2 ^ (L - l))) = a := by
      unfold start
      rw [bval_word hv, word_length]
      exact Nat.div_mul_cancel hd
    refine ⟨?_, ?_, ?_⟩
    · show (x, (word l (a / 2 ^ (L - l))).length) ::
        (canon L (a + 2 ^ (L - l)) r).map (fun p => (p.1, p.2.length)) = (x, l) :: r
      rw [word_length, ih1]
    · intro p hp
      have hp' : p = (x, word l (a / 2 ^ (L - l))) ∨ p ∈ canon L (a + 2 ^ (L - l)) r :=
        List.mem_cons.1 hp
      rcases hp' with rfl | hp'
      · refine ⟨?_, ?_⟩
        · show (word l (a / 2 ^ (L - l))).length ≤ L
          rw [word_length]; exact hl
        · show a ≤ start L (word l (a / 2 ^ (L - l)))
          rw [hstart]; exact Nat.le_refl _
      · have := ih2 p hp'
        exact ⟨this.1, by omega⟩
    · show PrefixFree (word l (a / 2 ^ (L - l)) :: (canon L (a + 2 ^ (L - l)) r).map Prod.snd)
      refine List.pairwise_cons.2 ⟨?_, ih3⟩
      intro w hw
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
      have hp2 := ih2 p hp
      constructor
      · intro hpre
        have := (start_of_prefix hpre hp2.1).2
        rw [hstart, word_length] at this; omega
      · intro hpre
        have := (start_of_prefix hpre (by rw [word_length]; exact hl)).1
        rw [hstart] at this; omega

/-- Insert a labelled length into a list sorted by length. -/
def ins {α : Type} (p : α × Nat) : List (α × Nat) → List (α × Nat)
  | [] => [p]
  | q :: r => if p.2 ≤ q.2 then p :: q :: r else q :: ins p r

/-- Insertion sort of labelled lengths by length. -/
def isort {α : Type} : List (α × Nat) → List (α × Nat)
  | [] => []
  | p :: r => ins p (isort r)

theorem ins_perm {α : Type} (p : α × Nat) : ∀ r : List (α × Nat), (ins p r).Perm (p :: r)
  | [] => List.Perm.refl _
  | q :: r => by
    by_cases h : p.2 ≤ q.2
    · simp only [ins, h, if_true]; exact List.Perm.refl _
    · simp only [ins, h, if_false]
      exact ((ins_perm p r).cons q).trans (List.Perm.swap p q r)

theorem isort_perm {α : Type} : ∀ r : List (α × Nat), (isort r).Perm r
  | [] => List.Perm.refl _
  | p :: r => (ins_perm p (isort r)).trans ((isort_perm r).cons p)

theorem ins_sorted {α : Type} (p : α × Nat) : ∀ r : List (α × Nat),
    r.Pairwise (fun a b => a.2 ≤ b.2) → (ins p r).Pairwise (fun a b => a.2 ≤ b.2)
  | [], _ => List.pairwise_singleton _ _
  | q :: r, h => by
    have h' := List.pairwise_cons.1 h
    by_cases hle : p.2 ≤ q.2
    · simp only [ins, hle, if_true]
      refine List.pairwise_cons.2 ⟨fun b hb => ?_, h⟩
      rcases List.mem_cons.1 hb with e | hb
      · rw [e]; exact hle
      · exact Nat.le_trans hle (h'.1 b hb)
    · simp only [ins, hle, if_false]
      refine List.pairwise_cons.2 ⟨fun b hb => ?_, ins_sorted p r h'.2⟩
      rcases List.mem_cons.1 ((ins_perm p r).mem_iff.1 hb) with e | hb
      · rw [e]; omega
      · exact h'.1 b hb

theorem isort_sorted {α : Type} : ∀ r : List (α × Nat),
    (isort r).Pairwise (fun a b => a.2 ≤ b.2)
  | [] => List.Pairwise.nil
  | p :: r => ins_sorted p (isort r) (isort_sorted r)

/-- The canonical prefix code of a list of labelled lengths at level `L`: sort by length, then
hand out consecutive blocks. The labels travel with their codewords. -/
def kraftCode {α : Type} (L : Nat) (src : List (α × Nat)) : List (α × List Bool) :=
  canon L 0 (isort src)

/-- **Converse of Kraft.** Lengths at most `L` whose Kraft sum is at most `2 ^ L` are the lengths
of a prefix-free code, and `kraftCode` is one: its codewords are prefix-free and, with their
labels, have the given lengths up to the order of the list. -/
theorem kraft_converse {α : Type} (L : Nat) (src : List (α × Nat)) (hL : ∀ p ∈ src, p.2 ≤ L)
    (hk : kraftL L (src.map Prod.snd) ≤ 2 ^ L) :
    PrefixFree ((kraftCode L src).map Prod.snd) ∧
      ((kraftCode L src).map (fun p => (p.1, p.2.length))).Perm src := by
  have hp := isort_perm src
  have hk' : 0 + kraftL L ((isort src).map Prod.snd) ≤ 2 ^ L := by
    rw [Nat.zero_add, kraftL_perm L (hp.map Prod.snd)]; exact hk
  obtain ⟨h1, _, h3⟩ := canon_spec L (isort src) 0 (isort_sorted src)
    (fun p h => hL p (hp.mem_iff.1 h)) (fun p _ => Nat.dvd_zero _) hk'
  refine ⟨h3, ?_⟩
  show ((canon L 0 (isort src)).map (fun p => (p.1, p.2.length))).Perm src
  rw [h1]; exact hp

/-- Kraft, both directions, on length vectors: lengths at most `L` are the lengths of some
prefix-free code exactly when their Kraft sum at level `L` is at most `2 ^ L`. -/
theorem kraft_iff (L : Nat) (ls : List Nat) (hL : ∀ l ∈ ls, l ≤ L) :
    (∃ C : List (List Bool), PrefixFree C ∧ (C.map List.length).Perm ls) ↔
      kraftL L ls ≤ 2 ^ L := by
  constructor
  · rintro ⟨C, hpf, hperm⟩
    have h := kraft L C hpf (fun c hc =>
      hL _ (hperm.mem_iff.1 (List.mem_map.2 ⟨c, hc, rfl⟩)))
    rw [← kraftL_perm L hperm]; exact h
  · intro hk
    have hmap : (ls.map (fun l => ((), l))).map Prod.snd = ls := by
      rw [List.map_map]; exact List.map_id' ls
    have := kraft_converse L (ls.map (fun l => ((), l)))
      (fun p hp => by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hp
        exact hL l hl)
      (by rw [hmap]; exact hk)
    refine ⟨(kraftCode L (ls.map (fun l => ((), l)))).map Prod.snd, this.1, ?_⟩
    have h2 := this.2.map Prod.snd
    rw [List.map_map, hmap] at h2
    rw [List.map_map]
    exact h2

/-! ## 3. Integer AM-GM -/

theorem two_mul_le_sq (a b : Nat) : a * b + a * b ≤ a * a + b * b := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have := Nat.mul_comm d a
    simp only [Nat.mul_add, Nat.add_mul]; omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have := Nat.mul_comm d b
    simp only [Nat.mul_add, Nat.add_mul]; omega

/-- Bernoulli's inequality in homogeneous natural-number form. -/
theorem bernoulli (a b : Nat) :
    ∀ n : Nat, (n + 1) * (a * b ^ n) ≤ a ^ (n + 1) + n * b ^ (n + 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := Nat.mul_le_mul_left a ih
    have h2 := Nat.mul_le_mul_left ((n + 1) * b ^ n) (two_mul_le_sq a b)
    simp only [Nat.pow_succ, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc,
      Nat.mul_comm, Nat.mul_left_comm] at h1 h2 ⊢
    omega

/-- The two-value step of AM-GM: `(n+1)^(n+1) S^n x ≤ n^n (S+x)^(n+1)`. -/
theorem amgm_step (n S x : Nat) :
    (n + 1) ^ (n + 1) * S ^ n * x ≤ n ^ n * (S + x) ^ (n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.zero_add, Nat.pow_zero, Nat.pow_one, Nat.one_mul, Nat.mul_one]; omega
  · have hb := bernoulli (n * (S + x)) ((n + 1) * S) n
    have e1 : ((n + 1) * S) ^ (n + 1) = (n + 1) ^ n * S ^ n * ((n + 1) * S) := by
      rw [Nat.pow_succ, Nat.mul_pow]
    have e2 : (n * (S + x)) ^ (n + 1) = n * (n ^ n * (S + x) ^ (n + 1)) := by
      rw [Nat.mul_pow, Nat.pow_succ n n]; ac_rfl
    have e3 : (n + 1) ^ (n + 1) = (n + 1) ^ n * (n + 1) := Nat.pow_succ _ _
    rw [e1, e2, Nat.mul_pow] at hb
    rw [e3]
    refine Nat.le_of_mul_le_mul_left (c := n) ?_ hn
    generalize (n + 1) ^ n = P at hb ⊢
    generalize S ^ n = Q at hb ⊢
    generalize (S + x) ^ (n + 1) = R at hb ⊢
    generalize n ^ n = N at hb ⊢
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc,
      Nat.mul_comm, Nat.mul_left_comm] at hb ⊢
    omega

/-- **Integer AM-GM.** For a list `y` of `n` naturals, `n ^ n * Π y ≤ (Σ y) ^ n`. -/
theorem amgm : ∀ y : List Nat, y.length ^ y.length * lprod y ≤ lsum y ^ y.length
  | [] => by decide
  | x :: ys => by
    have ih := amgm ys
    have hk := amgm_step ys.length (lsum ys) x
    show (ys.length + 1) ^ (ys.length + 1) * (x * lprod ys) ≤ (x + lsum ys) ^ (ys.length + 1)
    have hpos := pow_self_pos ys.length
    refine Nat.le_of_mul_le_mul_left (c := ys.length ^ ys.length) ?_ hpos
    generalize ys.length = n at ih hk ⊢
    generalize lsum ys = S at ih hk ⊢
    generalize lprod ys = P at ih ⊢
    calc n ^ n * ((n + 1) ^ (n + 1) * (x * P))
        = (n + 1) ^ (n + 1) * x * (n ^ n * P) := by ac_rfl
      _ ≤ (n + 1) ^ (n + 1) * x * S ^ n := Nat.mul_le_mul_left _ ih
      _ = (n + 1) ^ (n + 1) * S ^ n * x := by ac_rfl
      _ ≤ n ^ n * (S + x) ^ (n + 1) := hk
      _ = n ^ n * (x + S) ^ (n + 1) := by rw [Nat.add_comm]

/-! ## 4. Integer Gibbs inequality -/

/-- Two-point Gibbs inequality: weights `N`, `m` and masses `Q`, `q`. -/
theorem gibbs_two (N m Q q : Nat) (hm : 0 < m) :
    (N + m) ^ (N + m) * (Q ^ N * q ^ m) ≤ (Q + q) ^ (N + m) * (N ^ N * m ^ m) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul]
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_left q Q) m)
  · have h := amgm (List.replicate N (Q * m) ++ List.replicate m (q * N))
    simp only [List.length_append, List.length_replicate, lsum_append, lsum_replicate,
      lprod_append, lprod_replicate] at h
    have e : N * (Q * m) + m * (q * N) = N * m * (Q + q) := by
      simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] <;> omega
    rw [e, Nat.mul_pow (N * m), Nat.mul_pow N m, Nat.pow_add N, Nat.pow_add m,
      Nat.mul_pow Q m N, Nat.mul_pow q N m] at h
    have hpos : 0 < m ^ N * N ^ m := Nat.mul_pos (Nat.pow_pos hm) (Nat.pow_pos hN)
    refine Nat.le_of_mul_le_mul_left (c := m ^ N * N ^ m) ?_ hpos
    calc m ^ N * N ^ m * ((N + m) ^ (N + m) * (Q ^ N * q ^ m))
        = (N + m) ^ (N + m) * (Q ^ N * m ^ N * (q ^ m * N ^ m)) := by ac_rfl
      _ ≤ N ^ N * N ^ m * (m ^ N * m ^ m) * (Q + q) ^ (N + m) := h
      _ = m ^ N * N ^ m * ((Q + q) ^ (N + m) * (N ^ N * m ^ m)) := by ac_rfl

/-- Total count of a list of (count, value) pairs. -/
def total (src : List (Nat × Nat)) : Nat := lsum (src.map Prod.fst)

/-- `Π nᵢ ^ nᵢ` over the counts. -/
def selfProd (src : List (Nat × Nat)) : Nat := lprod (src.map (fun p => p.1 ^ p.1))

/-- Sum of the second components. -/
def wsum (src : List (Nat × Nat)) : Nat := lsum (src.map Prod.snd)

/-- `Π qᵢ ^ nᵢ` for pairs `(nᵢ, qᵢ)`. -/
def wprod (src : List (Nat × Nat)) : Nat := lprod (src.map (fun p => p.2 ^ p.1))

/-- **Integer Gibbs inequality.** For pairs `(nᵢ, qᵢ)` with positive counts and `n = Σ nᵢ`,
`n ^ n * Π qᵢ ^ nᵢ ≤ (Σ qᵢ) ^ n * Π nᵢ ^ nᵢ`. With logarithms this reads
`Σ (nᵢ/n) log (qᵢ / (nᵢ/n)) ≤ log Σ qᵢ`. -/
theorem gibbs : ∀ (src : List (Nat × Nat)), (∀ p ∈ src, 0 < p.1) →
    total src ^ total src * wprod src ≤ wsum src ^ total src * selfProd src
  | [], _ => by decide
  | (m, q) :: r, h => by
    have ih := gibbs r (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have hm : 0 < m := h (m, q) List.mem_cons_self
    have g2 := gibbs_two (total r) m (wsum r) q hm
    show (m + total r) ^ (m + total r) * (q ^ m * wprod r) ≤
      (q + wsum r) ^ (m + total r) * (m ^ m * selfProd r)
    rw [Nat.add_comm m, Nat.add_comm q]
    have hc := pow_self_pos (total r)
    refine Nat.le_of_mul_le_mul_left (c := total r ^ total r) ?_ hc
    generalize total r = N at ih g2 ⊢
    generalize wsum r = Q at ih g2 ⊢
    generalize wprod r = Pq at ih ⊢
    generalize selfProd r = Pn at ih ⊢
    calc N ^ N * ((N + m) ^ (N + m) * (q ^ m * Pq))
        = (N + m) ^ (N + m) * q ^ m * (N ^ N * Pq) := by ac_rfl
      _ ≤ (N + m) ^ (N + m) * q ^ m * (Q ^ N * Pn) := Nat.mul_le_mul_left _ ih
      _ = (N + m) ^ (N + m) * (Q ^ N * q ^ m) * Pn := by ac_rfl
      _ ≤ (Q + q) ^ (N + m) * (N ^ N * m ^ m) * Pn := Nat.mul_le_mul_right _ g2
      _ = N ^ N * ((Q + q) ^ (N + m) * (m ^ m * Pn)) := by ac_rfl

/-! ## 5. The integer Shannon bound (DER-502) -/

/-- Total code length `Σ nᵢ lᵢ` of a list of (count, length) pairs, in bits. -/
def cost (src : List (Nat × Nat)) : Nat := lsum (src.map (fun p => p.1 * p.2))

/-- Replace each length `l` by its Kraft weight `2 ^ (L - l)`. -/
def weights (L : Nat) (src : List (Nat × Nat)) : List (Nat × Nat) :=
  src.map (fun p => (p.1, 2 ^ (L - p.2)))

theorem total_weights (L : Nat) : ∀ src : List (Nat × Nat), total (weights L src) = total src
  | [] => rfl
  | p :: r => by
    show p.1 + total (weights L r) = p.1 + total r
    rw [total_weights L r]

theorem selfProd_weights (L : Nat) :
    ∀ src : List (Nat × Nat), selfProd (weights L src) = selfProd src
  | [] => rfl
  | p :: r => by
    show p.1 ^ p.1 * selfProd (weights L r) = p.1 ^ p.1 * selfProd r
    rw [selfProd_weights L r]

theorem wsum_weights (L : Nat) :
    ∀ src : List (Nat × Nat), wsum (weights L src) = kraftL L (src.map Prod.snd)
  | [] => rfl
  | p :: r => by
    show 2 ^ (L - p.2) + wsum (weights L r) = 2 ^ (L - p.2) + kraftL L (r.map Prod.snd)
    rw [wsum_weights L r]

theorem wprod_cost (L : Nat) : ∀ (src : List (Nat × Nat)), (∀ p ∈ src, p.2 ≤ L) →
    wprod (weights L src) * 2 ^ cost src = 2 ^ (L * total src)
  | [], _ => rfl
  | (m, l) :: r, h => by
    have ih := wprod_cost L r (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have hl : l ≤ L := h (m, l) List.mem_cons_self
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hl
    have hsub : L - l = d := by omega
    show (2 ^ (L - l)) ^ m * wprod (weights L r) * 2 ^ (m * l + cost r) =
      2 ^ (L * (m + total r))
    have e : L * (m + total r) = d * m + m * l + L * total r := by
      rw [hd]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm] <;> omega
    rw [hsub, e, Nat.pow_add 2 (d * m + m * l) (L * total r), Nat.pow_add 2 (d * m) (m * l),
      ← ih, Nat.pow_add 2 (m * l) (cost r), Nat.pow_mul 2 d m]
    ac_rfl

/-- **Integer Shannon bound on length vectors.** For positive counts `nᵢ` with total `n` and
lengths `lᵢ ≤ L` whose Kraft sum at level `L` is at most `2 ^ L`,
`n ^ n ≤ 2 ^ (Σ nᵢ lᵢ) * Π nᵢ ^ nᵢ`. This is `H ≤ Σ (nᵢ/n) lᵢ` with the logarithms cleared. -/
theorem shannon_bound (L : Nat) (src : List (Nat × Nat)) (hpos : ∀ p ∈ src, 0 < p.1)
    (hL : ∀ p ∈ src, p.2 ≤ L) (hk : kraftL L (src.map Prod.snd) ≤ 2 ^ L) :
    total src ^ total src ≤ 2 ^ cost src * selfProd src := by
  have g := gibbs (weights L src) (fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact hpos q hq)
  rw [total_weights, selfProd_weights, wsum_weights] at g
  have h1 : kraftL L (src.map Prod.snd) ^ total src ≤ 2 ^ (L * total src) := by
    rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hk _
  have hw := wprod_cost L src hL
  have hp : 0 < 2 ^ (L * total src) := Nat.two_pow_pos _
  refine Nat.le_of_mul_le_mul_left (c := 2 ^ (L * total src)) ?_ hp
  calc 2 ^ (L * total src) * total src ^ total src
      = total src ^ total src * wprod (weights L src) * 2 ^ cost src := by
        rw [← hw]; ac_rfl
    _ ≤ kraftL L (src.map Prod.snd) ^ total src * selfProd src * 2 ^ cost src :=
        Nat.mul_le_mul_right _ g
    _ ≤ 2 ^ (L * total src) * selfProd src * 2 ^ cost src :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
    _ = 2 ^ (L * total src) * (2 ^ cost src * selfProd src) := by ac_rfl

/-- The (count, length) pairs of a list of (count, codeword) pairs. -/
def lens (cs : List (Nat × List Bool)) : List (Nat × Nat) :=
  cs.map (fun p => (p.1, p.2.length))

/-- Largest element of a list of naturals (0 on the empty list). -/
def maxLen : List Nat → Nat
  | [] => 0
  | l :: ls => max l (maxLen ls)

theorem le_maxLen {l : Nat} : ∀ {ls : List Nat}, l ∈ ls → l ≤ maxLen ls
  | [], h => by cases h
  | x :: ls, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_maxLen h) (Nat.le_max_right _ _)

theorem lens_snd : ∀ cs : List (Nat × List Bool),
    (lens cs).map Prod.snd = (cs.map Prod.snd).map List.length
  | [] => rfl
  | p :: r => by
    show p.2.length :: (lens r).map Prod.snd = p.2.length :: (r.map Prod.snd).map List.length
    rw [lens_snd r]

/-- **Integer Shannon bound for prefix codes.** A source of positive counts `nᵢ` with total `n`,
coded by a prefix-free list of codewords, satisfies `n ^ n ≤ 2 ^ (Σ nᵢ |cᵢ|) * Π nᵢ ^ nᵢ`.
Task: lossless prefix coding of the declared source. Comparison class: every prefix-free code
over `Bool`. Cost: total length in bits. The codebook is not priced. -/
theorem source_coding_bound (cs : List (Nat × List Bool)) (hpos : ∀ p ∈ cs, 0 < p.1)
    (hpf : PrefixFree (cs.map Prod.snd)) :
    total (lens cs) ^ total (lens cs) ≤ 2 ^ cost (lens cs) * selfProd (lens cs) := by
  have hmem : ∀ p ∈ lens cs, p.2 ≤ maxLen ((lens cs).map Prod.snd) := fun p hp =>
    le_maxLen (List.mem_map.2 ⟨p, hp, rfl⟩)
  refine shannon_bound (maxLen ((lens cs).map Prod.snd)) (lens cs) ?_ hmem ?_
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact hpos q hq
  · rw [lens_snd]
    refine kraft _ _ hpf (fun c hc => ?_)
    exact le_maxLen (List.mem_map.2 ⟨c, hc, rfl⟩)

/-! ## 6. Attainment within one bit per symbol: Shannon lengths -/

/-- Search for the least `l` with `N ≤ m * 2 ^ l`, with fuel. -/
def shAux (N m : Nat) : Nat → Nat → Nat
  | 0, l => l
  | f + 1, l => if N ≤ m * 2 ^ l then l else shAux N m f (l + 1)

/-- Shannon length of a letter of count `m` in a source of total `N`: the least `l` with
`N ≤ m * 2 ^ l`, that is `⌈log₂ (N / m)⌉`, computed without logarithms. -/
def shLen (N m : Nat) : Nat := shAux N m N 0

theorem shAux_spec (N m : Nat) : ∀ (f l : Nat), (∀ j, j < l → m * 2 ^ j < N) →
    N ≤ m * 2 ^ (l + f) →
    N ≤ m * 2 ^ shAux N m f l ∧ ∀ j, j < shAux N m f l → m * 2 ^ j < N
  | 0, _, h1, h2 => ⟨h2, h1⟩
  | f + 1, l, h1, h2 => by
    by_cases h : N ≤ m * 2 ^ l
    · have e : shAux N m (f + 1) l = l := by simp only [shAux]; rw [if_pos h]
      rw [e]; exact ⟨h, h1⟩
    · have e : shAux N m (f + 1) l = shAux N m f (l + 1) := by
        simp only [shAux]; rw [if_neg h]
      rw [e]
      refine shAux_spec N m f (l + 1) (fun j hj => ?_) ?_
      · by_cases hjl : j = l
        · subst hjl; omega
        · exact h1 j (by omega)
      · have e : l + 1 + f = l + (f + 1) := by omega
        rw [e]; exact h2

theorem shLen_spec {N m : Nat} (hm : 0 < m) :
    N ≤ m * 2 ^ shLen N m ∧ ∀ j, j < shLen N m → m * 2 ^ j < N := by
  refine shAux_spec N m N 0 (fun j hj => absurd hj (Nat.not_lt_zero _)) ?_
  rw [Nat.zero_add]
  have h1 : N < 2 ^ N := Nat.lt_two_pow_self
  have h2 : 2 ^ N ≤ m * 2 ^ N := Nat.le_mul_of_pos_left _ hm
  omega

theorem shLen_upper {N m : Nat} (hm : 0 < m) (hmN : m ≤ N) : m * 2 ^ shLen N m < 2 * N := by
  have hs := (shLen_spec (N := N) hm).2
  generalize shLen N m = s at hs
  cases s with
  | zero => simp only [Nat.pow_zero, Nat.mul_one]; omega
  | succ j =>
    have := hs j (Nat.lt_succ_self j)
    rw [Nat.pow_succ, ← Nat.mul_assoc]; omega

/-- A source of counts with the Shannon length of each letter against total `N`. -/
def shSrc (N : Nat) (ns : List Nat) : List (Nat × Nat) := ns.map (fun m => (m, shLen N m))

/-- The Shannon (count, length) pairs of a list of counts. -/
def shannonSrc (ns : List Nat) : List (Nat × Nat) := shSrc (lsum ns) ns

theorem total_shSrc (N : Nat) : ∀ ns : List Nat, total (shSrc N ns) = lsum ns
  | [] => rfl
  | m :: r => by
    show m + total (shSrc N r) = m + lsum r
    rw [total_shSrc N r]

theorem shSrc_fst (N : Nat) : ∀ ns : List Nat, (shSrc N ns).map Prod.fst = ns
  | [] => rfl
  | m :: r => by
    show m :: (shSrc N r).map Prod.fst = m :: r
    rw [shSrc_fst N r]

theorem kraft_of_dominated (N L : Nat) : ∀ src : List (Nat × Nat),
    (∀ p ∈ src, p.2 ≤ L ∧ N ≤ p.1 * 2 ^ p.2) →
    N * kraftL L (src.map Prod.snd) ≤ 2 ^ L * total src
  | [], _ => Nat.le_refl _
  | (m, l) :: r, h => by
    have ih := kraft_of_dominated N L r (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have hh := h (m, l) List.mem_cons_self
    have hl : l ≤ L := hh.1
    have hN : N ≤ m * 2 ^ l := hh.2
    show N * (2 ^ (L - l) + kraftL L (r.map Prod.snd)) ≤ 2 ^ L * (m + total r)
    have e : 2 ^ L = 2 ^ l * 2 ^ (L - l) := by
      rw [← Nat.pow_add]
      have : l + (L - l) = L := by omega
      rw [this]
    have h1 : N * 2 ^ (L - l) ≤ 2 ^ L * m := by
      rw [e]
      calc N * 2 ^ (L - l) ≤ m * 2 ^ l * 2 ^ (L - l) := Nat.mul_le_mul_right _ hN
        _ = 2 ^ l * 2 ^ (L - l) * m := by ac_rfl
    rw [Nat.mul_add, Nat.mul_add]; omega

/-- Shannon lengths satisfy Kraft at every level that bounds them. -/
theorem shannon_lengths_kraft (ns : List Nat) (hne : ns ≠ []) (hpos : ∀ m ∈ ns, 0 < m) (L : Nat)
    (hL : ∀ p ∈ shannonSrc ns, p.2 ≤ L) :
    kraftL L ((shannonSrc ns).map Prod.snd) ≤ 2 ^ L := by
  have hN : 0 < lsum ns := by
    cases ns with
    | nil => exact absurd rfl hne
    | cons m r =>
      have := hpos m List.mem_cons_self
      show 0 < m + lsum r
      omega
  have h := kraft_of_dominated (lsum ns) L (shannonSrc ns) (fun p hp => by
    refine ⟨hL p hp, ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hp
    exact (shLen_spec (hpos m hm)).1)
  have ht : total (shannonSrc ns) = lsum ns := total_shSrc _ ns
  rw [ht, Nat.mul_comm (2 ^ L)] at h
  exact Nat.le_of_mul_le_mul_left h hN

theorem cost_upper_le (N : Nat) : ∀ src : List (Nat × Nat),
    (∀ p ∈ src, p.1 * 2 ^ p.2 < 2 * N) →
    2 ^ cost src * selfProd src ≤ (2 * N) ^ total src
  | [], _ => Nat.le_refl _
  | (m, l) :: r, h => by
    have ih := cost_upper_le N r (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have hh : m * 2 ^ l < 2 * N := h (m, l) List.mem_cons_self
    show 2 ^ (m * l + cost r) * (m ^ m * selfProd r) ≤ (2 * N) ^ (m + total r)
    have h1 : (m * 2 ^ l) ^ m ≤ (2 * N) ^ m := Nat.pow_le_pow_left (Nat.le_of_lt hh) m
    rw [Nat.pow_add, Nat.pow_add, Nat.mul_comm m l, Nat.pow_mul]
    calc (2 ^ l) ^ m * 2 ^ cost r * (m ^ m * selfProd r)
        = (m * 2 ^ l) ^ m * (2 ^ cost r * selfProd r) := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ (2 * N) ^ m * (2 * N) ^ total r := Nat.mul_le_mul h1 ih

theorem cost_upper_lt (N : Nat) (src : List (Nat × Nat)) (hne : src ≠ [])
    (h : ∀ p ∈ src, 0 < p.1 ∧ p.1 * 2 ^ p.2 < 2 * N) :
    2 ^ cost src * selfProd src < (2 * N) ^ total src := by
  cases src with
  | nil => exact absurd rfl hne
  | cons p r =>
    obtain ⟨m, l⟩ := p
    have ih := cost_upper_le N r (fun p hp => (h p (List.mem_cons_of_mem _ hp)).2)
    have hh := h (m, l) List.mem_cons_self
    have hm : 0 < m := hh.1
    have hlt : m * 2 ^ l < 2 * N := hh.2
    show 2 ^ (m * l + cost r) * (m ^ m * selfProd r) < (2 * N) ^ (m + total r)
    have h1 : (m * 2 ^ l) ^ m < (2 * N) ^ m := Nat.pow_lt_pow_left hlt (by omega)
    have hN : 0 < 2 * N := by omega
    rw [Nat.pow_add, Nat.pow_add, Nat.mul_comm m l, Nat.pow_mul]
    calc (2 ^ l) ^ m * 2 ^ cost r * (m ^ m * selfProd r)
        = (m * 2 ^ l) ^ m * (2 ^ cost r * selfProd r) := by rw [Nat.mul_pow]; ac_rfl
      _ < (2 * N) ^ m * (2 * N) ^ total r :=
        Nat.mul_lt_mul_of_lt_of_le h1 ih (Nat.pow_pos hN)

/-- **Shannon lengths come within one bit per symbol.** For a non-empty source of positive counts
with total `n`, the lengths `lᵢ = shLen n nᵢ` satisfy `2 ^ (Σ nᵢ lᵢ) * Π nᵢ ^ nᵢ < 2 ^ n * n ^ n`,
which is `Σ (nᵢ/n) lᵢ < H + 1` with the logarithms cleared. -/
theorem shannon_lengths_cost (ns : List Nat) (hne : ns ≠ []) (hpos : ∀ m ∈ ns, 0 < m) :
    2 ^ cost (shannonSrc ns) * selfProd (shannonSrc ns) < 2 ^ lsum ns * lsum ns ^ lsum ns := by
  have hne' : shannonSrc ns ≠ [] := by
    cases ns with
    | nil => exact absurd rfl hne
    | cons m r => intro h; cases h
  have h := cost_upper_lt (lsum ns) (shannonSrc ns) hne' (fun p hp => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hp
    exact ⟨hpos m hm, shLen_upper (hpos m hm) (le_lsum_of_mem hm)⟩)
  have ht : total (shannonSrc ns) = lsum ns := total_shSrc _ ns
  rw [ht, Nat.mul_pow] at h
  exact h

/-- **Single-shot source coding theorem over integer counts.** For a non-empty source of positive
counts `ns` with total `n` there is a prefix-free binary code, one codeword per letter with the
Shannon length of its count, whose total length `c = Σ nᵢ |cᵢ|` satisfies
`n ^ n ≤ 2 ^ c * Π nᵢ ^ nᵢ < 2 ^ n * n ^ n`; by `source_coding_bound` no prefix-free code is
below the left inequality. -/
theorem shannon_code_exists (ns : List Nat) (hne : ns ≠ []) (hpos : ∀ m ∈ ns, 0 < m) :
    ∃ cs : List (Nat × List Bool),
      (cs.map Prod.fst).Perm ns ∧ PrefixFree (cs.map Prod.snd) ∧
      (∀ p ∈ cs, p.2.length = shLen (lsum ns) p.1) ∧
      lsum ns ^ lsum ns ≤ 2 ^ cost (lens cs) * selfProd (lens cs) ∧
      2 ^ cost (lens cs) * selfProd (lens cs) < 2 ^ lsum ns * lsum ns ^ lsum ns := by
  let L := maxLen ((shannonSrc ns).map Prod.snd)
  have hL : ∀ p ∈ shannonSrc ns, p.2 ≤ L := fun p hp =>
    le_maxLen (List.mem_map.2 ⟨p, hp, rfl⟩)
  obtain ⟨hpf, hperm⟩ := kraft_converse L (shannonSrc ns) hL
    (shannon_lengths_kraft ns hne hpos L hL)
  have hperm' : (lens (kraftCode L (shannonSrc ns))).Perm (shannonSrc ns) := hperm
  have hcost : cost (lens (kraftCode L (shannonSrc ns))) = cost (shannonSrc ns) :=
    lsum_perm (hperm'.map _)
  have hself : selfProd (lens (kraftCode L (shannonSrc ns))) = selfProd (shannonSrc ns) :=
    lprod_perm (hperm'.map _)
  have hfst : ((kraftCode L (shannonSrc ns)).map Prod.fst).Perm ns := by
    have h := hperm'.map Prod.fst
    have e1 : (lens (kraftCode L (shannonSrc ns))).map Prod.fst =
        (kraftCode L (shannonSrc ns)).map Prod.fst := by
      unfold lens; rw [List.map_map]; rfl
    have e2 : (shannonSrc ns).map Prod.fst = ns := shSrc_fst _ ns
    rw [e1, e2] at h
    exact h
  have hposc : ∀ p ∈ kraftCode L (shannonSrc ns), 0 < p.1 := fun p hp =>
    hpos p.1 (hfst.mem_iff.1 (List.mem_map.2 ⟨p, hp, rfl⟩))
  have hlow := source_coding_bound (kraftCode L (shannonSrc ns)) hposc hpf
  have htot : total (lens (kraftCode L (shannonSrc ns))) = lsum ns := by
    have h1 : total (lens (kraftCode L (shannonSrc ns))) = total (shannonSrc ns) :=
      lsum_perm (hperm'.map _)
    rw [h1]; exact total_shSrc _ ns
  rw [htot] at hlow
  refine ⟨kraftCode L (shannonSrc ns), hfst, hpf, ?_, hlow, ?_⟩
  · intro p hp
    have hm : (p.1, p.2.length) ∈ lens (kraftCode L (shannonSrc ns)) :=
      List.mem_map.2 ⟨p, hp, rfl⟩
    obtain ⟨m, _, hm'⟩ := List.mem_map.1 (hperm'.mem_iff.1 hm)
    have e1 : m = p.1 := congrArg Prod.fst hm'
    have e2 : shLen (lsum ns) m = p.2.length := congrArg Prod.snd hm'
    rw [← e2, e1]
  · rw [hcost, hself]
    exact shannon_lengths_cost ns hne hpos

/-! ## 7. Decided fixtures -/

/-- The code `0, 10, 11` is prefix-free and its Kraft sum at level 2 is exactly `2 ^ 2`. -/
theorem fixture_code_prefix_free :
    PrefixFree [[false], [true, false], [true, true]] ∧
      kraftSum 2 [[false], [true, false], [true, true]] = 2 ^ 2 := by decide

/-- Counts `(2, 1, 1)` with lengths `(1, 2, 2)`: the bound holds with equality, `4 ^ 4 = 2 ^ 6 * 4`.
The source is dyadic, so entropy (1.5 bits per symbol) is met exactly. -/
theorem fixture_dyadic_equality :
    total [(2, 1), (1, 2), (1, 2)] ^ total [(2, 1), (1, 2), (1, 2)] =
      2 ^ cost [(2, 1), (1, 2), (1, 2)] * selfProd [(2, 1), (1, 2), (1, 2)] := by decide

/-- The Shannon lengths of counts `(2, 1, 1)` are `(1, 2, 2)`, and the canonical code is
`0, 10, 11`. -/
theorem fixture_dyadic_shannon :
    shannonSrc [2, 1, 1] = [(2, 1), (1, 2), (1, 2)] ∧
      kraftCode 2 (shannonSrc [2, 1, 1]) =
        [(2, [false]), (1, [true, false]), (1, [true, true])] := by decide

/-- Counts `(3, 1)`: Shannon lengths `(1, 2)`, total length 5, and
`4 ^ 4 = 256 ≤ 2 ^ 5 * 27 = 864 < 2 ^ 4 * 4 ^ 4 = 4096`. The one-bit code `0, 1` has total length
4 and `256 ≤ 2 ^ 4 * 27 = 432`, so Shannon lengths are within the stated window and not optimal. -/
theorem fixture_three_one :
    shannonSrc [3, 1] = [(3, 1), (1, 2)] ∧ cost (shannonSrc [3, 1]) = 5 ∧
      4 ^ 4 ≤ 2 ^ 5 * selfProd (shannonSrc [3, 1]) ∧
      2 ^ 5 * selfProd (shannonSrc [3, 1]) < 2 ^ 4 * 4 ^ 4 ∧
      cost [(3, 1), (1, 1)] = 4 ∧ 4 ^ 4 ≤ 2 ^ 4 * selfProd [(3, 1), (1, 1)] := by decide

/-- Lengths `(1, 1, 2)` break Kraft at level 2 (`2 + 2 + 1 = 5 > 4`), the code `0, 1, 10` with
those lengths is not prefix-free, and for counts `(2, 1, 1)` the conclusion of the bound fails
there: `4 ^ 4 = 256 > 2 ^ 5 * 4 = 128`. So the Kraft hypothesis of `shannon_bound` is used. -/
theorem fixture_kraft_needed :
    ¬ kraftL 2 [1, 1, 2] ≤ 2 ^ 2 ∧ ¬ PrefixFree [[false], [true], [true, false]] ∧
      ¬ total [(2, 1), (1, 1), (1, 2)] ^ total [(2, 1), (1, 1), (1, 2)] ≤
        2 ^ cost [(2, 1), (1, 1), (1, 2)] * selfProd [(2, 1), (1, 1), (1, 2)] := by decide

/-- Uniform source of 8 letters, one occurrence each: Shannon lengths are all 3, and the bound is
an equality `8 ^ 8 = 2 ^ 24`, the fixed-width count of DER-184 at `N = 2 ^ 3`. -/
theorem fixture_uniform_eight :
    shannonSrc [1, 1, 1, 1, 1, 1, 1, 1] = [(1, 3), (1, 3), (1, 3), (1, 3), (1, 3), (1, 3), (1, 3), (1, 3)] ∧
      8 ^ 8 = 2 ^ cost (shannonSrc [1, 1, 1, 1, 1, 1, 1, 1]) *
        selfProd (shannonSrc [1, 1, 1, 1, 1, 1, 1, 1]) := by decide

/-- Positivity of the counts is used by the Shannon length: for a zero count no length meets
`N ≤ 0 * 2 ^ l`, and the search returns its fuel, here `shLen 4 0 = 4`, without meeting it. -/
theorem fixture_zero_count : shLen 4 0 = 4 ∧ ¬ 4 ≤ 0 * 2 ^ shLen 4 0 := by decide

end OmegaCodex.Computation.SourceCoding
