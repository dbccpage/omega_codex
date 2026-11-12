import WitnessedDifference.PauliStrings
import WitnessedDifference.WdpBatch6
import WitnessedDifference.ToricSyndromeCorrespondence

/-!
# Stabilizer codes and syndrome decoding: the recovery criterion, unique decoding within
capacity for classes, and the [[5,1,3]] code with its six-leg Choi state

Sources (read-only references; the statements are reconstructed, no proof is copied):
* TFQM at revision `127b1519ded2786543d727ecb666dcdf079c1795`:
  `lean4/FrontierFiveQubitPerfectTensor.lean`, `lean4/FrontierLogicalReconstruction.lean`
  (bitmask enumerations, re-expressed here on the `PauliStrings` carrier),
  `dag/derivations/19_finite_qg/sources/frontier_finite_targets_proofs.md` section 3 (the
  weight bound through the Choi group and the cleaning argument),
  `dag/derivations/32_ads_cft/tfq_2208_ads_five_qubit_perfect_tensor_target.md`,
  `dag/derivations/32_ads_cft/tfq_2210_ads_logical_reconstruction_target.md`,
  `dag/derivations/28_majorana/tfq_1147_maj_syndrome_recovery_criterion.md` (the criterion,
  recorded there in prose only), and `code/rust/src/majorana/tetron.rs` (the tetron cylinder
  layout used for the 2 x 2 fixture).
* PFP at revision `8050c66900899771766f33e8f5fdd200b7dd9120`:
  `code/rust/core_majorana/src/repair_limit.rs` (the capacity `t = floor((d - 1) / 2)`),
  `code/rust/core_quantum_physics/src/stabilizer_code_distance.rs` (distance by search,
  weight enumerators).

Layer: formal distinction (sections 1 and 2: statements for every F2 space, every syndrome
map and every list of admitted errors) and structural obstruction (sections 3 to 7: finite
carriers decided by evaluation). No physical noise model, no threshold, no Hilbert-space
statement and no reading of the six-leg state as a bulk/boundary dictionary.

Content.
* Section 1. `XorSpace`: an F2 space given by its addition. A syndrome-only decoder
  `D : S → V` recovers `e` when `e + D (Q e)` lies in `B` (`Recovers`). For an admitted
  list `E` and `B` closed under addition: some decoder recovers every admitted error iff
  admitted errors with equal syndrome differ by elements of `B` (`syndrome_recovery_iff`;
  necessity `decoder_forces_pairs`, sufficiency `firstDecoder_recovers` with the decoder
  given as data: the first admitted error with the observed syndrome, so no choice is
  used). For an additive `Q` the pair condition is `(E + E) ∩ ker Q ⊆ B`
  (`pairs_iff_kernel`). Unique decoding within capacity: if every closed vector of weight
  below `d` lies in `B` and `2 t < d`, two errors of weight at most `t` with one syndrome
  differ by an element of `B` (`unique_class_within_capacity`, `capacity_radius` for
  `t = floor((d - 1) / 2)`, `bounded_decoder_recovers` for any decoder whose corrections
  have the right syndrome and weight at most `t`). TASK: decide which errors a syndrome-only
  decoder can return to `B`. COMPARISON CLASS: deterministic decoders that see only the
  syndrome. COST MEASURE: Hamming weight (`wt`, subadditive by hypothesis).
* Section 2. Bit lists of length `n` as an `XorSpace` (`listSpace`, from the `xorL` laws of
  `PauliStrings`), Hamming weight `wtL` with `wtL_xorL_le`, matrix syndromes `syn` with
  `syn_xorL`, coboundaries `InIm` with `inIm_add` and the enumeration test `inImB_iff`;
  `cochain_unique_class` is the capacity statement on a cochain complex.
* Section 3. The three-bond meron carrier of `WdpBatch6`: faults of weight at most one are
  recoverable and the native adapter recovers them (`meron_weight_one_recoverable`); no
  syndrome-only decoder recovers all faults of weight at most two
  (`meron_weight_two_unrecoverable`); modulo the gauge generator `(1,1,1)` all eight are
  recoverable (`meron_gauge_all_recoverable`); `meron_unique_within_capacity` instantiates
  the capacity statement with `d = 3`, `t = 1`.
* Section 4. The 2 x 2 tetron cylinder (`cylD0`, `cylD1`): `d1 d0 = 0`, every closed
  1-cochain of weight below 3 is a coboundary and a closed weight-3 cochain is not
  (`cylinder_distance_three`, so `d = 3`, `t = 1`); two distinct weight-1 errors with one
  syndrome differ by a coboundary (`cylinder_class_not_vector`): within capacity the
  correction is unique as a class, not as a vector.
* Section 5. Pauli strings modulo phase (phase dropped, `symp` from `PauliStrings`): the
  stabilizer of `XZZXI` and its cyclic shifts has 16 elements, the identity and 15 of weight
  4 (`five_qubit_stabilizer`); no string of weight at most 2 is a nontrivial logical
  operator and `IZZIY` is one of weight 3 (`five_qubit_distance_three`, for every string of
  length 5 through `words_cover`); all 105 non-identity strings of weight at most 2
  anticommute with a generator (`two_qubit_erasure_detectable`); no pair supports a logical
  representative (`no_pair_supports_logical`); every triple supports one of each class
  (`every_triple_reconstructs`); the stabilizer restricted to any pair is onto its 16
  strings (`cleaning_restriction_onto`). Distance: TASK, a nontrivial logical operator;
  COMPARISON CLASS, Pauli strings on 5 sites modulo phase; COST MEASURE, the number of
  non-identity sites.
* Section 6. The Choi state (`g ⊗ I`, `X̄ ⊗ X`, `Z̄ ⊗ Z`): 64 distinct commuting elements
  with weights 1, 45, 18 in weights 0, 4, 6 (`choi_perfect_tensor`); on every one of the 20
  cuts 3|3 the supported subgroup is trivial and the restricted generators have rank 6
  (`choi_cuts_maximal`; entropies kept as the integers `|A| - log2 |G_A| = 3` and
  `rank - |A| = 3`, the stabilizer entropy dictionary itself is not formalised); the weight
  bound `wt L ≥ 3` follows from the Choi bound for every element of the three classes
  (`logical_weight_from_choi`, `coset_logical_weight`).
* Section 7. Over all 1024 strings: 64 commute with the generators, 48 are nontrivial
  logical operators, the weight enumerators are `A = (1,0,0,0,15,0)` and
  `B = (1,0,0,30,15,18)`, and every commuting string lies in `S ∪ X̄S ∪ Z̄S ∪ ȲS`
  (`normalizer_census`, `normalizer_is_four_cosets`).

Admissions: `S0_lean_core_host`; the `PauliStrings` carrier and its reading; the
`WdpBatch6` meron carrier; `ToricSyndromeCorrespondence.matrixRank` as the rank of the
restricted generators; Pauli operators taken modulo phase; the fixture tables (generators,
the cylinder `d0` and `d1`) as declared data; the distance hypothesis of the capacity
statements stated as "every closed vector of weight below `d` lies in `B`".

Restated: the PFP capacity code counts uniqueness over vectors in `e + ker d1`; the
statement here is uniqueness of the class modulo `B`, and the cylinder fixture shows that
vector uniqueness fails within capacity. The TFQM syndrome criterion is stated for a
finite admitted list so that sufficiency needs no choice. The meron carrier is the one of
`WdpBatch6` section 2.

Not carried: distances of the Shor, Steane and [[4,2,2]] codes, the MacWilliams identity,
entropy vectors and the tetron distance families (the Python check
`scripts/check_stabilizer_codes.py`); the general stabilizer entropy dictionary; the
statement that `N(S) / S` has dimension `2k` for every code; any reading as AdS/CFT bulk
reconstruction.
-/

namespace WitnessedDifference.StabilizerCodeDecoding

open WitnessedDifference.PauliStrings

/-! ## 1. Syndrome-only decoding on an F2 space -/

/-- An F2 vector space given by its addition. -/
structure XorSpace (V : Type) where
  add : V → V → V
  zero : V
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_self : ∀ a, add a a = zero

namespace XorSpace

variable {V : Type} (X : XorSpace V)

theorem zero_add (a : V) : X.add X.zero a = a := by
  rw [X.add_comm, X.add_zero]

/-- `(e + c) + (f + c) = e + f`: a common correction cancels. -/
theorem pair_cancel (e f c : V) : X.add (X.add e c) (X.add f c) = X.add e f := by
  rw [X.add_assoc, X.add_comm f c, ← X.add_assoc c c f, X.add_self, X.zero_add]

/-- In an F2 space `a + b = 0` forces `a = b`. -/
theorem eq_of_add_eq_zero {a b : V} (h : X.add a b = X.zero) : a = b := by
  have : X.add (X.add a b) b = a := by
    rw [X.add_assoc, X.add_self, X.add_zero]
  rw [h, X.zero_add] at this
  exact this.symm

end XorSpace

variable {V S : Type}

/-- The decoder `D` sees only the syndrome `Q e` and applies the correction `D (Q e)`;
it recovers `e` when the residual `e + D (Q e)` lies in the harmless set `B`. -/
def Recovers (X : XorSpace V) (Q : V → S) (B : V → Prop) (D : S → V) (e : V) : Prop :=
  B (X.add e (D (Q e)))

/-- Any two admitted errors with the same syndrome differ by an element of `B`. -/
def PairCondition (X : XorSpace V) (Q : V → S) (B : V → Prop) (E : List V) : Prop :=
  ∀ e, e ∈ E → ∀ f, f ∈ E → Q e = Q f → B (X.add e f)

/-- The first entry of `E` satisfying `p`. -/
def firstWith (p : V → Bool) : List V → Option V
  | [] => none
  | f :: fs => if p f then some f else firstWith p fs

theorem firstWith_spec (p : V → Bool) :
    ∀ (E : List V) (f : V), firstWith p E = some f → f ∈ E ∧ p f = true
  | [], f, h => by simp [firstWith] at h
  | g :: gs, f, h => by
      simp only [firstWith] at h
      cases hg : p g with
      | true =>
          rw [hg] at h
          simp only [if_true, Option.some.injEq] at h
          subst h
          exact ⟨List.mem_cons_self, hg⟩
      | false =>
          rw [hg] at h
          simp only [Bool.false_eq_true, if_false] at h
          have := firstWith_spec p gs f h
          exact ⟨List.mem_cons_of_mem g this.1, this.2⟩

theorem firstWith_some (p : V → Bool) :
    ∀ (E : List V) (e : V), e ∈ E → p e = true → ∃ f, firstWith p E = some f
  | [], e, he, _ => absurd he List.not_mem_nil
  | g :: gs, e, he, hp => by
      simp only [firstWith]
      cases hg : p g with
      | true => exact ⟨g, by simp⟩
      | false =>
          simp only [Bool.false_eq_true, if_false]
          cases List.mem_cons.1 he with
          | inl h => subst h; rw [hp] at hg; cases hg
          | inr h => exact firstWith_some p gs e h hp

/-- The decoder that, for each syndrome, applies the first admitted error with that
syndrome (and the zero correction for a syndrome no admitted error has). It is built
from the finite list `E`, so no choice is used. -/
def firstDecoder [DecidableEq S] (X : XorSpace V) (Q : V → S) (E : List V) (s : S) : V :=
  match firstWith (fun f => decide (Q f = s)) E with
  | some f => f
  | none => X.zero

/-- Necessity: if one syndrome-only decoder recovers every admitted error and `B` is
closed under addition, then any two admitted errors with equal syndrome differ by an
element of `B`. -/
theorem decoder_forces_pairs (X : XorSpace V) (Q : V → S) (B : V → Prop)
    (hB : ∀ a b, B a → B b → B (X.add a b)) (E : List V) (D : S → V)
    (hD : ∀ e, e ∈ E → Recovers X Q B D e) : PairCondition X Q B E := by
  intro e he f hf hs
  have h := hB _ _ (hD e he) (hD f hf)
  unfold Recovers at h
  rw [hs, X.pair_cancel] at h
  exact h

/-- Sufficiency, with the decoder as data: under the pair condition the first-entry
decoder recovers every admitted error. -/
theorem firstDecoder_recovers [DecidableEq S] (X : XorSpace V) (Q : V → S) (B : V → Prop)
    (E : List V) (h : PairCondition X Q B E) :
    ∀ e, e ∈ E → Recovers X Q B (firstDecoder X Q E) e := by
  intro e he
  obtain ⟨f, hf⟩ := firstWith_some (fun f => decide (Q f = Q e)) E e he (by simp)
  have hspec := firstWith_spec _ E f hf
  unfold Recovers firstDecoder
  rw [hf]
  exact h e he f hspec.1 (of_decide_eq_true hspec.2).symm

/-- Syndrome recovery criterion: some syndrome-only decoder recovers every admitted error
exactly when admitted errors with equal syndromes differ by elements of `B`. -/
theorem syndrome_recovery_iff [DecidableEq S] (X : XorSpace V) (Q : V → S) (B : V → Prop)
    (hB : ∀ a b, B a → B b → B (X.add a b)) (E : List V) :
    (∃ D : S → V, ∀ e, e ∈ E → Recovers X Q B D e) ↔ PairCondition X Q B E :=
  ⟨fun ⟨D, hD⟩ => decoder_forces_pairs X Q B hB E D hD,
   fun h => ⟨firstDecoder X Q E, firstDecoder_recovers X Q B E h⟩⟩

/-- For an additive syndrome map, the pair condition is `(E + E) ∩ ker Q ⊆ B`. -/
theorem pairs_iff_kernel (X : XorSpace V) (Y : XorSpace S) (Q : V → S) (B : V → Prop)
    (hQ : ∀ a b, Q (X.add a b) = Y.add (Q a) (Q b)) (E : List V) :
    PairCondition X Q B E ↔
      ∀ e, e ∈ E → ∀ f, f ∈ E → Q (X.add e f) = Y.zero → B (X.add e f) := by
  constructor
  · intro h e he f hf hk
    rw [hQ] at hk
    exact h e he f hf (Y.eq_of_add_eq_zero hk)
  · intro h e he f hf hs
    apply h e he f hf
    rw [hQ, hs, Y.add_self]

/-- Unique decoding within capacity, for classes: if every closed vector of weight below
`d` lies in `B` and `2 t < d`, two errors of weight at most `t` with the same syndrome
differ by an element of `B`. -/
theorem unique_class_within_capacity (X : XorSpace V) (Y : XorSpace S) (Q : V → S)
    (hQ : ∀ a b, Q (X.add a b) = Y.add (Q a) (Q b)) (wt : V → Nat)
    (hwt : ∀ a b, wt (X.add a b) ≤ wt a + wt b) (B : V → Prop) (d t : Nat)
    (hd : ∀ c, Q c = Y.zero → wt c < d → B c) (ht : 2 * t < d) (e e' : V)
    (he : wt e ≤ t) (he' : wt e' ≤ t) (hs : Q e = Q e') : B (X.add e e') := by
  apply hd
  · rw [hQ, hs, Y.add_self]
  · have := hwt e e'
    omega

/-- `t = floor((d - 1) / 2)` satisfies `2 t < d` once `d ≥ 1`. -/
theorem capacity_radius (d : Nat) (hd : 1 ≤ d) : 2 * ((d - 1) / 2) < d := by
  omega

/-- A decoder whose correction for the syndrome of an error of weight at most `t` has
that syndrome and weight at most `t` (a minimum-weight decoder, for instance) recovers
every error of weight at most `t`, as a class. -/
theorem bounded_decoder_recovers (X : XorSpace V) (Y : XorSpace S) (Q : V → S)
    (hQ : ∀ a b, Q (X.add a b) = Y.add (Q a) (Q b)) (wt : V → Nat)
    (hwt : ∀ a b, wt (X.add a b) ≤ wt a + wt b) (B : V → Prop) (d t : Nat)
    (hd : ∀ c, Q c = Y.zero → wt c < d → B c) (ht : 2 * t < d) (D : S → V)
    (hD : ∀ e, wt e ≤ t → wt (D (Q e)) ≤ t ∧ Q (D (Q e)) = Q e) (e : V) (he : wt e ≤ t) :
    Recovers X Q B D e :=
  unique_class_within_capacity X Y Q hQ wt hwt B d t hd ht e (D (Q e)) he (hD e he).1
    (hD e he).2.symm

/-! ## 2. Bit lists: the F2 space of a fixed length, weight and syndrome maps -/

/-- The F2 space of bit lists of length `n`, with the sitewise xor of `PauliStrings`. -/
def listSpace (n : Nat) : XorSpace {v : List Bool // v.length = n} where
  add u v := ⟨xorL u.1 v.1, length_xorL_eq u.2 v.2⟩
  zero := ⟨List.replicate n false, List.length_replicate⟩
  add_assoc u v w := Subtype.ext (xorL_assoc _ _ _)
  add_comm u v := Subtype.ext (xorL_comm _ _)
  add_zero u := Subtype.ext (by
    show xorL u.1 (List.replicate n false) = u.1
    have h := xorL_zero_right u.1
    rw [u.2] at h
    exact h)
  add_self u := Subtype.ext (by
    show xorL u.1 u.1 = List.replicate n false
    rw [xorL_self, u.2])

/-- Hamming weight: the number of `true` entries. -/
def wtL : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + wtL bs

theorem wtL_xorL_le : ∀ u v : List Bool, wtL (xorL u v) ≤ wtL u + wtL v
  | [], _ => by simp [xorL, wtL]
  | _ :: _, [] => by simp [xorL, wtL]
  | a :: as, b :: bs => by
      have ih := wtL_xorL_le as bs
      simp only [xorL, wtL]
      cases a <;> cases b <;> simp <;> omega

/-- The syndrome of `v` under the matrix with rows `M`: one parity per row. -/
def syn (M : List (List Bool)) (v : List Bool) : List Bool := M.map (fun r => dot r v)

theorem length_syn (M : List (List Bool)) (v : List Bool) : (syn M v).length = M.length :=
  List.length_map _

/-- The syndrome map is additive on lists of equal length. -/
theorem syn_xorL (M : List (List Bool)) (u v : List Bool) (h : u.length = v.length) :
    syn M (xorL u v) = xorL (syn M u) (syn M v) := by
  induction M with
  | nil => rfl
  | cons r rs ih =>
      simp only [syn, List.map_cons, xorL] at ih ⊢
      rw [dot_xorL_right r u v h, ih]

/-- `c` is a coboundary: `c = d0 a` for some 0-cochain `a` of length `nV`. -/
def InIm (d0 : List (List Bool)) (nV : Nat) (c : List Bool) : Prop :=
  ∃ a : List Bool, a.length = nV ∧ syn d0 a = c

/-- Coboundaries are closed under addition. -/
theorem inIm_add (d0 : List (List Bool)) (nV : Nat) (u v : List Bool)
    (hu : InIm d0 nV u) (hv : InIm d0 nV v) : InIm d0 nV (xorL u v) := by
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := hv
  exact ⟨xorL a b, length_xorL_eq ha hb, syn_xorL d0 a b (ha.trans hb.symm)⟩

/-- All bit lists of length `n`. -/
def vecs : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (vecs n).flatMap (fun v => [false :: v, true :: v])

theorem mem_vecs : ∀ v : List Bool, v ∈ vecs v.length
  | [] => List.mem_singleton.2 rfl
  | b :: bs => by
      simp only [List.length_cons, vecs, List.mem_flatMap]
      exact ⟨bs, mem_vecs bs, by cases b <;> simp⟩

/-- The bit lists of length `n` and weight at most `k`. -/
def lowVecs : Nat → Nat → List (List Bool)
  | 0, _ => [[]]
  | n + 1, 0 => (lowVecs n 0).map (false :: ·)
  | n + 1, k + 1 => (lowVecs n (k + 1)).map (false :: ·) ++ (lowVecs n k).map (true :: ·)

theorem mem_lowVecs : ∀ (v : List Bool) (k : Nat), wtL v ≤ k → v ∈ lowVecs v.length k
  | [], _, _ => by simp [lowVecs]
  | false :: bs, 0, h => by
      simp only [wtL, Bool.false_eq_true, if_false, Nat.zero_add] at h
      simp only [List.length_cons, lowVecs, List.mem_map]
      exact ⟨bs, mem_lowVecs bs 0 h, rfl⟩
  | true :: bs, 0, h => by simp [wtL] at h
  | false :: bs, k + 1, h => by
      simp only [wtL, Bool.false_eq_true, if_false, Nat.zero_add] at h
      simp only [List.length_cons, lowVecs, List.mem_append, List.mem_map]
      exact Or.inl ⟨bs, mem_lowVecs bs (k + 1) h, rfl⟩
  | true :: bs, k + 1, h => by
      simp only [wtL, if_true] at h
      simp only [List.length_cons, lowVecs, List.mem_append, List.mem_map]
      exact Or.inr ⟨bs, mem_lowVecs bs k (by omega), rfl⟩

/-- Coboundary test by enumeration of the 0-cochains. -/
def inImB (d0 : List (List Bool)) (nV : Nat) (c : List Bool) : Bool :=
  (vecs nV).any (fun a => syn d0 a == c)

theorem length_of_mem_vecs : ∀ (n : Nat) (v : List Bool), v ∈ vecs n → v.length = n
  | 0, v, h => by simp [vecs] at h; simp [h]
  | n + 1, v, h => by
      simp only [vecs, List.mem_flatMap] at h
      obtain ⟨w, hw, hv⟩ := h
      have := length_of_mem_vecs n w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      cases hv with
      | inl h => subst h; simp [this]
      | inr h => subst h; simp [this]

theorem inImB_iff (d0 : List (List Bool)) (nV : Nat) (c : List Bool) :
    inImB d0 nV c = true ↔ InIm d0 nV c := by
  unfold inImB InIm
  rw [List.any_eq_true]
  constructor
  · intro ⟨a, ha, h⟩
    exact ⟨a, length_of_mem_vecs nV a ha, beq_iff_eq.1 h⟩
  · intro ⟨a, ha, h⟩
    refine ⟨a, ?_, beq_iff_eq.2 h⟩
    rw [← ha]; exact mem_vecs a

/-- Unique decoding within capacity on a cochain complex: if every closed 1-cochain of
length `nE` and weight below `d` is a coboundary and `2 t < d`, two 1-cochains of weight
at most `t` with the same syndrome are cohomologous. -/
theorem cochain_unique_class (d0 d1 : List (List Bool)) (nV nE d t : Nat)
    (hd : ∀ c : List Bool, c.length = nE → syn d1 c = List.replicate d1.length false →
      wtL c < d → InIm d0 nV c)
    (ht : 2 * t < d) (e e' : List Bool) (hle : e.length = nE) (hle' : e'.length = nE)
    (he : wtL e ≤ t) (he' : wtL e' ≤ t) (hs : syn d1 e = syn d1 e') :
    InIm d0 nV (xorL e e') := by
  let Q : {v : List Bool // v.length = nE} → {v : List Bool // v.length = d1.length} :=
    fun v => ⟨syn d1 v.1, length_syn d1 v.1⟩
  have hQ : ∀ a b, Q ((listSpace nE).add a b) = (listSpace d1.length).add (Q a) (Q b) :=
    fun a b => Subtype.ext (syn_xorL d1 a.1 b.1 (a.2.trans b.2.symm))
  exact unique_class_within_capacity (listSpace nE) (listSpace d1.length) Q hQ
    (fun v => wtL v.1) (fun a b => wtL_xorL_le a.1 b.1) (fun v => InIm d0 nV v.1) d t
    (fun c hc hw => hd c.1 c.2 (congrArg Subtype.val hc) hw) ht ⟨e, hle⟩ ⟨e', hle'⟩
    he he' (Subtype.ext hs)

/-! ## 3. The three-bond meron carrier of `WdpBatch6` -/

open WitnessedDifference.WdpBatch6 (BondConfig3 bondXor bondWeight meronPlaquetteSyndrome
  meronNativeRepairAdapter)

/-- The bond configurations with componentwise xor. -/
def bondSpace : XorSpace BondConfig3 where
  add := bondXor
  zero := (false, false, false)
  add_assoc a b c := by simp only [bondXor, Bool.xor_assoc]
  add_comm a b := by simp only [bondXor, Bool.xor_comm]
  add_zero a := by simp only [bondXor, Bool.xor_false]
  add_self a := by simp only [bondXor, Bool.xor_self]

/-- The plaquette syndromes with componentwise xor. -/
def plaqSpace : XorSpace (Bool × Bool) where
  add s t := (s.1 ^^ t.1, s.2 ^^ t.2)
  zero := (false, false)
  add_assoc a b c := by simp only [Bool.xor_assoc]
  add_comm a b := by simp only [Bool.xor_comm]
  add_zero a := by simp only [Bool.xor_false]
  add_self a := by simp only [Bool.xor_self]

theorem meron_syndrome_additive (a b : BondConfig3) :
    meronPlaquetteSyndrome (bondSpace.add a b) =
      plaqSpace.add (meronPlaquetteSyndrome a) (meronPlaquetteSyndrome b) := by
  rcases a with ⟨a1, a2, a3⟩
  rcases b with ⟨b1, b2, b3⟩
  cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

theorem bondWeight_add_le (a b : BondConfig3) :
    bondWeight (bondSpace.add a b) ≤ bondWeight a + bondWeight b := by
  rcases a with ⟨a1, a2, a3⟩
  rcases b with ⟨b1, b2, b3⟩
  cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- The eight bond configurations. -/
def allBonds : List BondConfig3 :=
  [(false, false, false), (true, false, false), (false, true, false), (false, false, true),
   (true, true, false), (true, false, true), (false, true, true), (true, true, true)]

/-- The configurations of weight at most `k`. -/
def bondsUpTo (k : Nat) : List BondConfig3 := allBonds.filter (fun b => decide (bondWeight b ≤ k))

/-- Recovery in the vector sense: the residual is zero. -/
def bondZero (b : BondConfig3) : Prop := b = (false, false, false)

theorem bondZero_add (a b : BondConfig3) (ha : bondZero a) (hb : bondZero b) :
    bondZero (bondSpace.add a b) := by
  unfold bondZero at *
  subst ha; subst hb; rfl

/-- Every fault of weight at most one is recovered exactly by some syndrome-only decoder
(the criterion holds), and the native adapter is such a decoder. -/
theorem meron_weight_one_recoverable :
    (∃ D : Bool × Bool → BondConfig3, ∀ e, e ∈ bondsUpTo 1 →
      Recovers bondSpace meronPlaquetteSyndrome bondZero D e) ∧
    ∀ e, e ∈ bondsUpTo 1 →
      Recovers bondSpace meronPlaquetteSyndrome bondZero meronNativeRepairAdapter e :=
  ⟨(syndrome_recovery_iff bondSpace meronPlaquetteSyndrome bondZero bondZero_add _).2
      (by unfold PairCondition bondZero; decide),
   by unfold Recovers bondZero; decide⟩

/-- No syndrome-only decoder at all recovers every fault of weight at most two exactly:
`(1,0,0)` and `(0,1,1)` share a syndrome. -/
theorem meron_weight_two_unrecoverable :
    ¬ ∃ D : Bool × Bool → BondConfig3, ∀ e, e ∈ bondsUpTo 2 →
      Recovers bondSpace meronPlaquetteSyndrome bondZero D e := by
  rw [syndrome_recovery_iff bondSpace meronPlaquetteSyndrome bondZero bondZero_add]
  unfold PairCondition bondZero
  decide

/-- Modulo the gauge generator `(1,1,1)` every configuration is recovered. -/
theorem meron_gauge_all_recoverable :
    ∃ D : Bool × Bool → BondConfig3, ∀ e, e ∈ allBonds →
      Recovers bondSpace meronPlaquetteSyndrome
        (fun b => b = (false, false, false) ∨ b = (true, true, true)) D e :=
  ⟨_, firstDecoder_recovers bondSpace meronPlaquetteSyndrome _ allBonds
    (by unfold PairCondition; decide)⟩

/-- On the meron carrier every closed configuration of weight below 3 is zero. -/
theorem meron_closed_light_is_zero (c : BondConfig3)
    (hc : meronPlaquetteSyndrome c = plaqSpace.zero) (hw : bondWeight c < 3) : bondZero c := by
  revert hc hw
  rcases c with ⟨c1, c2, c3⟩
  cases c1 <;> cases c2 <;> cases c3 <;> (unfold bondZero; decide)

/-- Hence, by `unique_class_within_capacity` with `d = 3` and `t = 1`, two faults of
weight at most one with one syndrome are equal. -/
theorem meron_unique_within_capacity (e e' : BondConfig3) (he : bondWeight e ≤ 1)
    (he' : bondWeight e' ≤ 1)
    (hs : meronPlaquetteSyndrome e = meronPlaquetteSyndrome e') : e = e' :=
  bondSpace.eq_of_add_eq_zero
    (unique_class_within_capacity bondSpace plaqSpace meronPlaquetteSyndrome
      meron_syndrome_additive bondWeight bondWeight_add_le bondZero 3 1
      meron_closed_light_is_zero (by decide) e e' he he' hs)

/-! ## 4. The 2 x 2 tetron cylinder: capacity holds for classes, not for vectors -/

/-- `d0` of the 2 x 2 tetron cylinder (periodic in columns): 6 modes, 10 channels; rows are
channels, the six horizontal channels first (two per mode row, a double bond), then the
four vertical ones. -/
def cylD0 : List (List Bool) :=
  [[true, true, false, false, false, false], [true, true, false, false, false, false],
   [false, false, true, true, false, false], [false, false, true, true, false, false],
   [false, false, false, false, true, true], [false, false, false, false, true, true],
   [true, false, true, false, false, false], [false, true, false, true, false, false],
   [false, false, true, false, true, false], [false, false, false, true, false, true]]

/-- `d1` of the 2 x 2 tetron cylinder: 4 islands, each bounded by four channels. -/
def cylD1 : List (List Bool) :=
  [[true, false, true, false, false, false, true, true, false, false],
   [false, true, false, true, false, false, true, true, false, false],
   [false, false, true, false, true, false, false, false, true, true],
   [false, false, false, true, false, true, false, false, true, true]]

/-- The unit 1-cochain on channel `i` of 10. -/
def unit10 (i : Nat) : List Bool := (List.range 10).map (fun j => j == i)

/-- The cochain law and the distance: `d1 d0 = 0` on all 64 0-cochains, every closed
1-cochain of weight below 3 is a coboundary, and one horizontal channel per mode row
(weight 3) is closed and not a coboundary. -/
theorem cylinder_distance_three :
    ((vecs 6).all fun a => syn cylD1 (syn cylD0 a) == List.replicate 4 false) = true ∧
    (∀ c : List Bool, c.length = 10 → syn cylD1 c = List.replicate cylD1.length false →
      wtL c < 3 → InIm cylD0 6 c) ∧
    syn cylD1 (xorL (xorL (unit10 1) (unit10 3)) (unit10 5)) = List.replicate 4 false ∧
    wtL (xorL (xorL (unit10 1) (unit10 3)) (unit10 5)) = 3 ∧
    ¬ InIm cylD0 6 (xorL (xorL (unit10 1) (unit10 3)) (unit10 5)) := by
  have hall : ((lowVecs 10 2).all fun c => !(syn cylD1 c == List.replicate 4 false) ||
      inImB cylD0 6 c) = true := by decide
  refine ⟨by decide, ?_, by decide, by decide, ?_⟩
  · intro c hc hz hw
    have hm : c ∈ lowVecs 10 2 := hc ▸ mem_lowVecs c 2 (by omega)
    have := List.all_eq_true.1 hall c hm
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at this
    rcases this with h | h
    · exact absurd hz h
    · exact (inImB_iff _ _ _).1 h
  · rw [← inImB_iff]; decide

/-- Uniqueness within capacity is a statement about classes: on the cylinder (`d = 3`,
`t = 1`) the two vertical channels of the first row are distinct errors of weight 1 with
one syndrome; their sum is the coboundary of the two modes of the first mode row. -/
theorem cylinder_class_not_vector :
    unit10 6 ≠ unit10 7 ∧ wtL (unit10 6) = 1 ∧ wtL (unit10 7) = 1 ∧
    syn cylD1 (unit10 6) = syn cylD1 (unit10 7) ∧ InIm cylD0 6 (xorL (unit10 6) (unit10 7)) :=
  ⟨by decide, by decide, by decide, by decide,
   cochain_unique_class cylD0 cylD1 6 10 3 1 cylinder_distance_three.2.1 (by decide)
     (unit10 6) (unit10 7) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-! ## 5. The [[5,1,3]] code on Pauli strings modulo phase -/

/-- Support weight of the pair of bit lists `(x, z)`: sites where either bit is set. -/
def wtXZ : List Bool → List Bool → Nat
  | a :: as, b :: bs => (if a || b then 1 else 0) + wtXZ as bs
  | _, _ => 0

/-- Weight of a string: the number of non-identity sites; the phase is ignored. -/
def pwt (p : Pauli) : Nat := wtXZ p.x p.z

/-- Product modulo phase. -/
def pmul (a b : Pauli) : Pauli := ⟨0, xorL a.x b.x, xorL a.z b.z⟩

/-- The string of a word, phase dropped. -/
def word (s : List Site) : Pauli := ⟨0, (ofWord s).x, (ofWord s).z⟩

/-- Equality modulo phase. -/
def sameXZ (a b : Pauli) : Bool := a.x == b.x && a.z == b.z

/-- Membership modulo phase. -/
def memXZ (G : List Pauli) (p : Pauli) : Bool := G.any (sameXZ p)

/-- The group generated by a list of strings, modulo phase, on `n` sites. -/
def spanP : List Pauli → Nat → List Pauli
  | [], n => [ident n]
  | g :: gs, n => let s := spanP gs n; s ++ s.map (pmul g)

/-- Generators `XZZXI` and its cyclic shifts. -/
def gens5 : List Pauli :=
  [word [.X, .Z, .Z, .X, .I], word [.I, .X, .Z, .Z, .X], word [.X, .I, .X, .Z, .Z],
   word [.Z, .X, .I, .X, .Z]]

def stab5 : List Pauli := spanP gens5 5
def xBar : Pauli := word [.X, .X, .X, .X, .X]
def zBar : Pauli := word [.Z, .Z, .Z, .Z, .Z]
def yBar : Pauli := word [.Y, .Y, .Y, .Y, .Y]

/-- Commutes with every generator. -/
def normalXZ (x z : List Bool) : Bool := gens5.all (fun g => !symp g ⟨0, x, z⟩)

/-- A nontrivial logical operator: commutes with every generator, not a stabilizer. -/
def logicalXZ (x z : List Bool) : Bool := normalXZ x z && !memXZ stab5 ⟨0, x, z⟩

def isLogical (p : Pauli) : Bool := logicalXZ p.x p.z

/-- The three nontrivial logical classes `X̄ S`, `Z̄ S`, `Ȳ S`. -/
def cosetX : List Pauli := stab5.map (pmul xBar)
def cosetZ : List Pauli := stab5.map (pmul zBar)
def cosetY : List Pauli := stab5.map (pmul yBar)

/-- Words of length `n` with at most `k` non-identity letters. -/
def words : Nat → Nat → List (List Site)
  | 0, _ => [[]]
  | n + 1, 0 => (words n 0).map (.I :: ·)
  | n + 1, k + 1 =>
      (words n (k + 1)).map (.I :: ·) ++
        (words n k).flatMap (fun w => [.X :: w, .Y :: w, .Z :: w])

theorem words_letter (n k : Nat) (w : List Site) (hw : w ∈ words n k) (s : Site)
    (hs : s ≠ .I) : s :: w ∈ words (n + 1) (k + 1) := by
  simp only [words, List.mem_append, List.mem_map, List.mem_flatMap]
  refine Or.inr ⟨w, hw, ?_⟩
  cases s <;> simp_all

/-- Every pair of bit lists of one length and weight at most `k` is the pair of a word with
at most `k` letters. -/
theorem words_cover : ∀ (x z : List Bool) (k : Nat), x.length = z.length → wtXZ x z ≤ k →
    ∃ w, w ∈ words x.length k ∧ (word w).x = x ∧ (word w).z = z
  | [], [], _, _, _ => ⟨[], by cases ‹Nat› <;> simp [words], rfl, rfl⟩
  | [], _ :: _, _, h, _ => absurd h.symm (Nat.succ_ne_zero _)
  | _ :: _, [], _, h, _ => absurd h (Nat.succ_ne_zero _)
  | a :: as, b :: bs, k, h, hw => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      cases a <;> cases b
      · simp only [wtXZ, Bool.or_self, Bool.false_eq_true, if_false, Nat.zero_add] at hw
        obtain ⟨w, hw', hx, hz⟩ := words_cover as bs k h hw
        refine ⟨.I :: w, ?_, by simp [word, ofWord] at hx ⊢; exact hx,
          by simp [word, ofWord] at hz ⊢; exact hz⟩
        cases k <;> simp [words, hw']
      · simp only [wtXZ, Bool.or_true, if_true] at hw
        cases k with
        | zero => omega
        | succ k =>
            obtain ⟨w, hw', hx, hz⟩ := words_cover as bs k h (by omega)
            simp only [word] at hx hz
            exact ⟨.Z :: w, words_letter _ _ w hw' .Z (by decide),
              by simp [word, ofWord, hx], by simp [word, ofWord, hz]⟩
      · simp only [wtXZ, Bool.true_or, if_true] at hw
        cases k with
        | zero => omega
        | succ k =>
            obtain ⟨w, hw', hx, hz⟩ := words_cover as bs k h (by omega)
            simp only [word] at hx hz
            exact ⟨.X :: w, words_letter _ _ w hw' .X (by decide),
              by simp [word, ofWord, hx], by simp [word, ofWord, hz]⟩
      · simp only [wtXZ, Bool.or_self, if_true] at hw
        cases k with
        | zero => omega
        | succ k =>
            obtain ⟨w, hw', hx, hz⟩ := words_cover as bs k h (by omega)
            simp only [word] at hx hz
            exact ⟨.Y :: w, words_letter _ _ w hw' .Y (by decide),
              by simp [word, ofWord, hx], by simp [word, ofWord, hz]⟩

theorem logicalXZ_word {p : Pauli} {w : List Site} (hx : (word w).x = p.x)
    (hz : (word w).z = p.z) : isLogical p = isLogical (word w) := by
  unfold isLogical; rw [hx, hz]

theorem symp_congr (g : Pauli) {p q : Pauli} (hx : q.x = p.x) (hz : q.z = p.z) :
    symp g p = symp g q := by
  unfold symp; rw [hx, hz]

theorem pwt_congr {p q : Pauli} (hx : q.x = p.x) (hz : q.z = p.z) : pwt p = pwt q := by
  unfold pwt; rw [hx, hz]

/-- The stabilizer: the generators commute; the group has 16 distinct elements, the
identity and 15 of weight 4; `X̄` and `Z̄` are logical, anticommute, and `Ȳ = X̄ Z̄`
modulo phase. -/
theorem five_qubit_stabilizer :
    (gens5.all fun a => gens5.all fun b => !symp a b) = true ∧
    stab5.length = 16 ∧ stab5.Nodup ∧
    (stab5.filter fun s => pwt s == 0).length = 1 ∧
    (stab5.filter fun s => pwt s == 4).length = 15 ∧
    isLogical xBar = true ∧ isLogical zBar = true ∧ symp xBar zBar = true ∧
    sameXZ yBar (pmul xBar zBar) = true := by decide

/-- Distance 3: no string of weight at most 2 on five sites is a nontrivial logical
operator, and `IZZIY` is one of weight 3. -/
theorem five_qubit_distance_three :
    (∀ p : Pauli, p.x.length = 5 → p.z.length = 5 → pwt p ≤ 2 → isLogical p = false) ∧
    isLogical (word [.I, .Z, .Z, .I, .Y]) = true ∧ pwt (word [.I, .Z, .Z, .I, .Y]) = 3 := by
  have hall : ((words 5 2).all fun w => !isLogical (word w)) = true := by decide
  refine ⟨?_, by decide, by decide⟩
  intro p hx hz hw
  obtain ⟨w, hw', ex, ez⟩ := words_cover p.x p.z 2 (hx.trans hz.symm) hw
  rw [hx] at hw'
  have := List.all_eq_true.1 hall w hw'
  rw [logicalXZ_word ex ez]
  simpa using this

/-- Two-qubit erasure is detectable: every one of the 105 non-identity strings of weight
at most 2 anticommutes with some generator. -/
theorem two_qubit_erasure_detectable :
    ((words 5 2).filter fun w => pwt (word w) != 0).length = 105 ∧
    ∀ p : Pauli, p.x.length = 5 → p.z.length = 5 → 1 ≤ pwt p → pwt p ≤ 2 →
      ∃ g, g ∈ gens5 ∧ symp g p = true := by
  have hall : ((words 5 2).all fun w =>
      pwt (word w) == 0 || gens5.any fun g => symp g (word w)) = true := by decide
  refine ⟨by decide, ?_⟩
  intro p hx hz h1 hw
  obtain ⟨w, hw', ex, ez⟩ := words_cover p.x p.z 2 (hx.trans hz.symm) hw
  rw [hx] at hw'
  have := List.all_eq_true.1 hall w hw'
  rw [pwt_congr ex ez] at h1
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at this
  rcases this with h | ⟨g, hg, hs⟩
  · omega
  · exact ⟨g, hg, (symp_congr g ex ez).trans hs⟩

/-- The `k`-element sublists of a list, in order. -/
def choose : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, a :: as => (choose k as).map (a :: ·) ++ choose (k + 1) as

/-- The string is the identity outside the sites `A`. -/
def supportedIn (A : List Nat) (p : Pauli) : Bool :=
  (List.range p.x.length).all fun i => A.contains i || !(p.x.getD i false || p.z.getD i false)

/-- The restriction of a string to the sites `A`, in the order of `A`. -/
def restrict (A : List Nat) (p : Pauli) : Pauli :=
  ⟨0, A.map (p.x.getD · false), A.map (p.z.getD · false)⟩

/-- No pair of sites supports a representative of a nontrivial logical class. -/
theorem no_pair_supports_logical :
    (choose 2 (List.range 5)).length = 10 ∧
    ((choose 2 (List.range 5)).all fun A =>
      !((cosetX ++ cosetZ ++ cosetY).any (supportedIn A))) = true := by decide

/-- Every one of the ten triples of sites supports a representative of each of the three
nontrivial logical classes. -/
theorem every_triple_reconstructs :
    (choose 3 (List.range 5)).length = 10 ∧
    ((choose 3 (List.range 5)).all fun A =>
      cosetX.any (supportedIn A) && cosetZ.any (supportedIn A) &&
        cosetY.any (supportedIn A)) = true := by decide

/-- Cleaning: on every pair of sites the restriction of the stabilizer is onto the 16
strings of that pair. -/
theorem cleaning_restriction_onto :
    ((choose 2 (List.range 5)).all fun A => ((words 2 2).map word).all fun P =>
      stab5.any fun s => sameXZ (restrict A s) P) = true ∧
    ((words 2 2).map word).length = 16 := by decide

/-! ## 6. The six-leg Choi state -/

/-- Generators `g ⊗ I` for the four code generators, `X̄ ⊗ X` and `Z̄ ⊗ Z`. -/
def gens6 : List Pauli :=
  [word [.X, .Z, .Z, .X, .I, .I], word [.I, .X, .Z, .Z, .X, .I], word [.X, .I, .X, .Z, .Z, .I],
   word [.Z, .X, .I, .X, .Z, .I], word [.X, .X, .X, .X, .X, .X], word [.Z, .Z, .Z, .Z, .Z, .Z]]

def choi : List Pauli := spanP gens6 6

/-- The Choi group: commuting generators, 64 distinct elements with weight distribution
1, 45, 18 in weights 0, 4, 6, so every non-identity element has weight at least 4. -/
theorem choi_perfect_tensor :
    (gens6.all fun a => gens6.all fun b => !symp a b) = true ∧
    choi.length = 64 ∧ choi.Nodup ∧
    (List.range 7).map (fun k => (choi.filter fun g => pwt g == k).length) =
      [1, 0, 0, 0, 45, 0, 18] ∧
    ∀ g, g ∈ choi → pwt g = 0 ∨ 4 ≤ pwt g := by
  have hw : (choi.all fun g => pwt g == 0 || decide (4 ≤ pwt g)) = true := by decide
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro g hg
  have := List.all_eq_true.1 hw g hg
  simpa using this

/-- Every 3|3 cut: the Choi elements supported on the three legs `A` are the identity
alone (`|G_A| = 1`), and the six generators restricted to `A` have rank 6, so
`|A| - log2 |G_A| = 3 - 0` and `rank - |A| = 6 - 3` agree. -/
theorem choi_cuts_maximal :
    (choose 3 (List.range 6)).length = 20 ∧
    ((choose 3 (List.range 6)).all fun A =>
      (choi.filter (supportedIn A)).length == 1 &&
      ToricSyndromeCorrespondence.matrixRank
        (gens6.map fun g => (restrict A g).x ++ (restrict A g).z) == 6) = true := by decide

theorem wtXZ_append : ∀ (x z : List Bool) (a b : Bool), x.length = z.length →
    wtXZ (x ++ [a]) (z ++ [b]) = wtXZ x z + (if a || b then 1 else 0)
  | [], [], _, _, _ => by simp [wtXZ]
  | [], _ :: _, _, _, h => absurd h.symm (Nat.succ_ne_zero _)
  | _ :: _, [], _, _, h => absurd h (Nat.succ_ne_zero _)
  | c :: cs, d :: ds, a, b, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.cons_append, wtXZ, wtXZ_append cs ds a b h]
      omega

/-- The weight bound from the Choi group, without enumerating the normalizer: if `L`
extended by a non-identity reference letter lies in a group whose non-identity elements
have weight at least 4, then `L` has weight at least 3. -/
theorem logical_weight_from_choi (G : List Pauli) (hG : ∀ g, g ∈ G → pwt g = 0 ∨ 4 ≤ pwt g)
    (L : Pauli) (hL : L.x.length = L.z.length) (a b : Bool) (hab : (a || b) = true)
    (hmem : memXZ G ⟨0, L.x ++ [a], L.z ++ [b]⟩ = true) : 3 ≤ pwt L := by
  unfold memXZ at hmem
  obtain ⟨g, hg, hs⟩ := List.any_eq_true.1 hmem
  simp only [sameXZ, Bool.and_eq_true, beq_iff_eq] at hs
  have hw : pwt g = pwt L + 1 := by
    unfold pwt
    rw [← hs.1, ← hs.2, wtXZ_append L.x L.z a b hL, hab]
    rfl
  rcases hG g hg with h | h <;> omega

/-- Every element of the three nontrivial logical classes has weight at least 3: each
`L ⊗ P` with `P` the matching reference letter lies in the Choi group. -/
theorem coset_logical_weight :
    ∀ L, L ∈ cosetX ++ cosetZ ++ cosetY → 3 ≤ pwt L := by
  have hX : (cosetX.all fun L => L.x.length == L.z.length &&
      memXZ choi ⟨0, L.x ++ [true], L.z ++ [false]⟩) = true := by decide
  have hZ : (cosetZ.all fun L => L.x.length == L.z.length &&
      memXZ choi ⟨0, L.x ++ [false], L.z ++ [true]⟩) = true := by decide
  have hY : (cosetY.all fun L => L.x.length == L.z.length &&
      memXZ choi ⟨0, L.x ++ [true], L.z ++ [true]⟩) = true := by decide
  intro L hL
  simp only [List.mem_append] at hL
  rcases hL with (h | h) | h
  · have := List.all_eq_true.1 hX L h
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact logical_weight_from_choi choi choi_perfect_tensor.2.2.2.2 L this.1 _ _ rfl this.2
  · have := List.all_eq_true.1 hZ L h
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact logical_weight_from_choi choi choi_perfect_tensor.2.2.2.2 L this.1 _ _ rfl this.2
  · have := List.all_eq_true.1 hY L h
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact logical_weight_from_choi choi choi_perfect_tensor.2.2.2.2 L this.1 _ _ rfl this.2

/-! ## 7. The normalizer census over all 1024 strings -/

/-- The 1024 strings on five sites, phase 0. -/
def paulis5 : List Pauli := (vecs 5).flatMap fun x => (vecs 5).map fun z => ⟨0, x, z⟩

def weightCounts (G : List Pauli) : List Nat :=
  (List.range 6).map fun k => (G.filter fun g => pwt g == k).length

set_option maxRecDepth 20000 in
/-- Of the 1024 strings, 64 commute with every generator and 48 are nontrivial logical
operators, all of weight at least 3 with 30 of weight 3. Weight enumerators:
`A = (1, 0, 0, 0, 15, 0)` for the stabilizer, `B = (1, 0, 0, 30, 15, 18)` for the
normalizer. Every commuting string lies in `S ∪ X̄ S ∪ Z̄ S ∪ Ȳ S`. -/
theorem normalizer_census :
    (paulis5.filter fun p => normalXZ p.x p.z).length = 64 ∧
    (paulis5.filter isLogical).length = 48 ∧
    weightCounts stab5 = [1, 0, 0, 0, 15, 0] ∧
    weightCounts (paulis5.filter fun p => normalXZ p.x p.z) = [1, 0, 0, 30, 15, 18] ∧
    ((paulis5.filter isLogical).all fun p => decide (3 ≤ pwt p)) = true ∧
    (paulis5.all fun p => !normalXZ p.x p.z ||
      memXZ (stab5 ++ cosetX ++ cosetZ ++ cosetY) p) = true := by decide

/-- For every string on five sites: if it commutes with the generators it lies in the
stabilizer or one of the three classes, and then a nontrivial logical has weight at
least 3 by `coset_logical_weight`. -/
theorem normalizer_is_four_cosets (p : Pauli) (hx : p.x.length = 5) (hz : p.z.length = 5)
    (hn : normalXZ p.x p.z = true) : memXZ (stab5 ++ cosetX ++ cosetZ ++ cosetY) p = true := by
  have hp : (⟨0, p.x, p.z⟩ : Pauli) ∈ paulis5 := by
    simp only [paulis5, List.mem_flatMap, List.mem_map]
    exact ⟨p.x, hx ▸ mem_vecs p.x, p.z, hz ▸ mem_vecs p.z, rfl⟩
  have := List.all_eq_true.1 normalizer_census.2.2.2.2.2 _ hp
  simp only [hn, Bool.not_true, Bool.false_or] at this
  exact this

end WitnessedDifference.StabilizerCodeDecoding
