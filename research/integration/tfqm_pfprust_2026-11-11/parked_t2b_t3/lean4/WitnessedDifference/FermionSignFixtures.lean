/-!
# Fermion sign fixtures: the free two-fermion triangle and the meron orbit character sum

Source: TFQM at revision `127b1519ded2786543d727ecb666dcdf079c1795`, paths
`dag/derivations/26_fsp/tfq_1191_fsp_free_triangle_representation.md`,
`dag/derivations/26_fsp/tfq_1220_fsp_master_dichotomy_refuted.md`,
`code/python/src/fsp/fermionic_hamiltonian.py` (`DiscreteFermionicHamiltonian`,
`generate_sample_paths`, `free_triangle_analytics`), `code/rust/src/fsp/fock.rs`,
`dag/derivations/26_fsp/tfq_0407_fsp_meron_character_cancellation.md` and
`dag/derivations/26_fsp/sources/fermion_sign_and_majorana_proofs.md` (section 1.2), and the
legacy Lean files `lean4/FrustratedSpectrumObstruction.lean` and `lean4/MeronCharacter.lean`
(identical code under `papers/core/fsp/lean4/`). This module is a Lean 4.33 core-only
reconstruction from the stated claims, not a copy, and imports neither legacy file.

Comparison with the legacy Lean. `disjoint_spectra_obstructs_map` restates
`FrustratedSpectrumObstruction.disjoint_spectra_obstructs_involution` for an arbitrary map
(no involution law) whose weight preservation and sign reversal are required only at one
negative path, with Int weights instead of Nat weights and Jordan-Wigner signs; the
legacy theorem supplies disjointness as a hypothesis and has no triangle instance, and here
`triangle_disjoint_spectra` decides it for the 27-path fixture. `meron_orbit_cancels`,
`zero_meron_orbit` and `compression_preserves_partition` carry the statements of the
`MeronCharacter` theorems of the same names (`zero_meron_orbit_positive` there), with the
orbit enumerated as subset masks (`masks`, `charProd`) instead of the doubled sign list
`orbitSigns`. Not carried, with reasons: `bipartite_pair_exact_cancellation` (the pair
identity of a weight-preserving sign-reversing involution; Omega carries it and the
summed form in `InvolutionCancellation`, DER-156), `disjoint_pair_residual_nonzero` (a
two-term arithmetic step, used here only inside the proof of the obstruction),
`unequal_three_term_cancellation` (the [2, -1, -1] countermodel; `InvolutionCancellation`
carries it with its no-pairing statement), `observable_doublet_counterexample` (a literal
arithmetic identity 1 - 1 = 0, 1 + 1 = 2 with no orbit or observable carrier; the orbit-level
counterpart here is `unequal_weights_do_not_cancel`, on weights rather than observables).
The legacy audit in tfq_1191 already records that the cited
`representation_dependent_sign_solvability` does not exist.

Layer: the triangle part is a structural obstruction on one declared finite fixture (no
weight-preserving sign-reversing map of its 27 Euler paths); the meron part is a formal
distinction (an identity of signed sums over subsets). Neither is an operational
specification, a sampler, or a performed witnessing.

Content, triangle. Two spinless fermions on the triangle K3, hopping t = 1, U = 0, in the
occupation basis {0,1}, {0,2}, {1,2} with the ordered-occupancy hop sign. `hMat` is the
3 x 3 integer Hamiltonian; `h_min_poly` states (H + I)(H - 2I) = 0 and `h_eigenbasis`
gives three integer eigenvectors with eigenvalues -1, -1, 2 and nonzero determinant -3, so
the two-particle spectrum is {-1, -1, 2}. `tMat` is the Euler transfer for beta = 2 and
three slices, scaled by 3: 3T = 3I - 2H (`t_eq`). A closed path is a triple (a, b, c) of
basis states, weight `weight a b c` = (3T)_{ba} (3T)_{cb} (3T)_{ac}, that is 27 times
the Euler path weight. `path_census`: of the 27 paths, 3 have weight 27, 18 have weight 12
and 6 have weight -8 (the 1, 4/9 and -8/27 of the source, times 27).
`weight_neg_iff_three_cycle`: a path is negative exactly when it visits three distinct
states. `three_cycle_frustrated`: the product of the off-diagonal entries of -H around the
triangle is -1 (no plus-or-minus-one diagonal basis change makes all off-diagonal entries of H
nonpositive; checked in the Python companion). `euler_trace`: the path sum is 249, equal
to the trace of (3T)^3 and to 2 * 5^3 + (-1)^3 from the eigenvalues 5, 5, -1 of 3T.
`triangle_disjoint_spectra`: no positive path has the absolute weight of a negative one
(positive weights {27, 12}, absolute negative weight 8). `disjoint_spectra_obstructs_map`:
on any type, disjoint spectra and one negative path rule out a map that preserves the
absolute weight and sends that path to a positive one. `no_sign_reversing_weight_map`:
on the triangle no map of paths, involution or not and with any fixed points, preserves
the absolute weight and reverses the sign at the negative paths.

Content, meron orbit. Flags `fs : List Bool` (true = meron), `eps true = -1`,
`eps false = 1`. `masks n` lists the subsets of n clusters as Bool lists by doubling;
`masks_length`, `mem_masks_iff` and `masks_nodup` state that it lists each length-n list
exactly once. `charProd fs m` is the product of `eps` over the selected clusters.
`orbit_sum_eq_prod`: the sum of `charProd fs m` over all masks equals the product of
(1 + eps f). `meron_orbit_cancels`: it is 0 when a meron is present;
`zero_meron_orbit`: it is 2^k when none is. `charProd_xor`: the character is
multiplicative under symmetric difference of masks (the character law checked on data in
the Python companion). `weighted_orbit_sum`: with one common weight w on every orbit
member the signed sum is w times the product. `unequal_weights_do_not_cancel`: with
weights 2 and 1 on the two members of a one-meron orbit the signed sum is 1, so the
common-weight hypothesis cannot be dropped.

Admissions: `S0_lean_core_host`; the carrier (basis states as `Fin 3`, matrices as
`List (List Int)` read by `ent`, paths as triples, flags and masks as `List Bool`); the
ordered-occupancy hop sign that produces `hMat` (it is built and compared in the Python
companion `scripts/check_fermion_sign_fixtures.py`, from Omega's
`check_exchange_sign_index.hop_amplitude`); the scaling of T by 3 (path weights by 27);
`DecidableEq` on `Fin 3`, `Int`, `Bool`.

Restated: (1) the legacy statement for the triangle is stated at weights 1, 4/9, -8/27;
here it is carried at 27, 12, -8. (2) The legacy "in the one-body eigenbasis H is diagonal
with E in {-1,-1,2} and Z = 2e^2 + e^-4" is carried as the integer eigenbasis only; Z needs
exp and is doc text. The Euler sum is not sign-free in that eigenbasis: 3T has eigenvalue
-1, so its eigenbasis sum has the negative term (-1)^3 (the legacy "single-particle basis
has none" holds for exp(-beta H), not for the Euler transfer). (3) The legacy disjoint-spectra lemma is carried in the weaker-hypothesis form above.
(4) The legacy meron identity
is carried for arbitrary flag lists, with subsets as masks rather than finsets.

Left out: the exponential partition function; frustration for other graphs and occupation
numbers (see `scripts/check_exchange_sign_index.py`); any statement that a basis change or
a meron reduction removes a sign problem for a model family; the physical meron model
itself (orbit magnitudes and the character law on breakup graphs are checked on data only,
in the Python companion).

Negative fixtures: `unequal_weights_do_not_cancel` (common orbit weight needed); `weight_neg_iff_three_cycle` records
that the six three-cycles are the only negative paths.

No minimum or bound is claimed.
-/

namespace WitnessedDifference.FermionSignFixtures

/-! ## The free two-fermion triangle -/

/-- Entry `(i, j)` of an integer matrix given by rows. -/
def ent (M : List (List Int)) (i j : Fin 3) : Int := (M.getD i.val []).getD j.val 0

/-- Two-fermion Hamiltonian on K3, t = 1, basis {0,1}, {0,2}, {1,2}. -/
def hMat : List (List Int) :=
  [[0, -1, 1], [-1, 0, -1], [1, -1, 0]]

/-- The Euler transfer I - (2/3) H scaled by 3. -/
def tMat : List (List Int) :=
  [[3, 2, -2], [2, 3, 2], [-2, 2, 3]]

/-- Product of two 3 x 3 matrices given by entry functions. -/
def mm (A B : Fin 3 → Fin 3 → Int) (i j : Fin 3) : Int :=
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

/-- Kronecker delta on `Fin 3`. -/
def kd (i j : Fin 3) : Int := if i = j then 1 else 0

theorem t_eq : ∀ i j : Fin 3, ent tMat i j = 3 * kd i j - 2 * ent hMat i j := by decide

theorem h_symm : ∀ i j : Fin 3, ent hMat i j = ent hMat j i := by decide

theorem h_min_poly :
    ∀ i j : Fin 3, mm (fun a b => ent hMat a b + kd a b) (fun a b => ent hMat a b - 2 * kd a b) i j = 0 := by
  decide

/-- Integer eigenbasis of `hMat`: columns (1,1,0), (1,0,-1), (1,-1,1). -/
def eVec : Fin 3 → Fin 3 → Int
  | 0 => fun k => [1, 1, 0].getD k.val 0
  | 1 => fun k => [1, 0, -1].getD k.val 0
  | 2 => fun k => [1, -1, 1].getD k.val 0

/-- Eigenvalues for `eVec`. -/
def eVal : Fin 3 → Int
  | 0 => -1
  | 1 => -1
  | 2 => 2

/-- Determinant of a 3 x 3 matrix whose rows are `v 0`, `v 1`, `v 2`. -/
def det3 (v : Fin 3 → Fin 3 → Int) : Int :=
  v 0 0 * (v 1 1 * v 2 2 - v 1 2 * v 2 1) - v 0 1 * (v 1 0 * v 2 2 - v 1 2 * v 2 0) +
    v 0 2 * (v 1 0 * v 2 1 - v 1 1 * v 2 0)

theorem h_eigenbasis :
    (∀ n i : Fin 3, ent hMat i 0 * eVec n 0 + ent hMat i 1 * eVec n 1 + ent hMat i 2 * eVec n 2 =
      eVal n * eVec n i) ∧ det3 eVec = -3 := by
  refine ⟨?_, ?_⟩ <;> decide

theorem three_cycle_frustrated : (-ent hMat 0 1) * (-ent hMat 1 2) * (-ent hMat 2 0) = -1 := by
  decide

/-- Scaled weight (times 27) of the closed Euler path a → b → c → a. -/
def weight (a b c : Fin 3) : Int := ent tMat b a * ent tMat c b * ent tMat a c

/-- The three basis states. -/
def states : List (Fin 3) := [0, 1, 2]

/-- All 27 closed paths of three slices. -/
def paths : List (Fin 3 × Fin 3 × Fin 3) :=
  states.flatMap fun a => states.flatMap fun b => states.map fun c => (a, b, c)

/-- Path weights in enumeration order. -/
def pathWeights : List Int := paths.map fun p => weight p.1 p.2.1 p.2.2

theorem path_census :
    paths.length = 27 ∧
    (pathWeights.filter (· == 27)).length = 3 ∧
    (pathWeights.filter (· == 12)).length = 18 ∧
    (pathWeights.filter (· == -8)).length = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem weight_values : ∀ a b c : Fin 3, weight a b c = 27 ∨ weight a b c = 12 ∨ weight a b c = -8 := by
  decide

theorem weight_neg_iff_three_cycle :
    ∀ a b c : Fin 3, weight a b c < 0 ↔ (a ≠ b ∧ b ≠ c ∧ a ≠ c) := by
  decide

theorem euler_trace :
    pathWeights.sum = 249 ∧
    mm (fun i j => ent tMat i j) (mm (fun i j => ent tMat i j) (fun i j => ent tMat i j)) 0 0 +
      mm (fun i j => ent tMat i j) (mm (fun i j => ent tMat i j) (fun i j => ent tMat i j)) 1 1 +
      mm (fun i j => ent tMat i j) (mm (fun i j => ent tMat i j) (fun i j => ent tMat i j)) 2 2 = 249 ∧
    2 * 5 ^ 3 + (-1 : Int) ^ 3 = 249 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Scaled weight of a path given as a triple. -/
def pw (p : Fin 3 × Fin 3 × Fin 3) : Int := weight p.1 p.2.1 p.2.2

theorem triangle_disjoint_spectra :
    ∀ a b c a' b' c' : Fin 3, weight a b c < 0 → 0 < weight a' b' c' →
      (weight a' b' c').natAbs ≠ (weight a b c).natAbs := by
  decide

/-- Disjoint spectra: one negative point has no image of equal absolute weight and
positive sign. No involution law and no condition at other points is used. -/
theorem disjoint_spectra_obstructs_map {P : Type} (w : P → Int)
    (hdisj : ∀ p q, w p < 0 → 0 < w q → (w q).natAbs ≠ (w p).natAbs)
    (f : P → P) (p : P) (hp : w p < 0)
    (hw : (w (f p)).natAbs = (w p).natAbs) (hs : 0 < w (f p)) : False :=
  hdisj p (f p) hp hs hw

/-- No map of paths preserves the absolute weight and reverses the sign at the
negative paths. -/
theorem no_sign_reversing_weight_map (f : Fin 3 × Fin 3 × Fin 3 → Fin 3 × Fin 3 × Fin 3)
    (hw : ∀ p, pw p < 0 → (pw (f p)).natAbs = (pw p).natAbs)
    (hs : ∀ p, pw p < 0 → 0 < pw (f p)) : False :=
  have hneg : pw (0, 1, 2) < 0 := by decide
  disjoint_spectra_obstructs_map pw
    (fun p q => triangle_disjoint_spectra p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2)
    f (0, 1, 2) hneg (hw _ hneg) (hs _ hneg)

/-! ## The meron orbit character sum -/

/-- Meron flag sign: -1 for a meron, 1 otherwise. -/
def eps : Bool → Int
  | true => -1
  | false => 1

/-- All subsets of `n` clusters, as Bool masks, built by doubling. -/
def masks : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (masks n).map (false :: ·) ++ (masks n).map (true :: ·)

/-- Product of `eps` over the clusters selected by a mask. -/
def charProd : List Bool → List Bool → Int
  | f :: fs, s :: ss => (if s then eps f else 1) * charProd fs ss
  | _, _ => 1

/-- Signed orbit sum of a flag list. -/
def orbitSum (fs : List Bool) : Int := ((masks fs.length).map (charProd fs)).sum

theorem masks_length (n : Nat) : (masks n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [masks, ih, Nat.pow_succ, Nat.mul_two]

theorem mem_masks_iff : ∀ (n : Nat) (m : List Bool), m ∈ masks n ↔ m.length = n
  | 0, [] => ⟨fun _ => rfl, fun _ => List.mem_singleton.2 rfl⟩
  | 0, _ :: _ => ⟨fun h => absurd (List.mem_singleton.1 h) (List.cons_ne_nil _ _),
      fun h => absurd h (Nat.succ_ne_zero _)⟩
  | n + 1, [] => by
    refine ⟨fun h => ?_, fun h => by cases h⟩
    rcases List.mem_append.1 h with h | h <;>
      obtain ⟨_, _, e⟩ := List.mem_map.1 h <;> cases e
  | n + 1, b :: m => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨y, hy, e⟩ := List.mem_map.1 h
        cases e
        exact congrArg (· + 1) ((mem_masks_iff n _).1 hy)
      · obtain ⟨y, hy, e⟩ := List.mem_map.1 h
        cases e
        exact congrArg (· + 1) ((mem_masks_iff n _).1 hy)
    · have hm : m ∈ masks n := (mem_masks_iff n m).2 (Nat.succ.inj h)
      cases b
      · exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨m, hm, rfl⟩))
      · exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨m, hm, rfl⟩))

theorem nodup_map_cons (b : Bool) (l : List (List Bool)) (h : l.Nodup) :
    (l.map (b :: ·)).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons, List.mem_map, List.cons.injEq, true_and]
    exact ⟨fun ⟨y, hy, e⟩ => h.1 (e ▸ hy), ih h.2⟩

theorem masks_nodup (n : Nat) : (masks n).Nodup := by
  induction n with
  | zero => exact List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩
  | succ n ih =>
    rw [masks, List.nodup_append]
    refine ⟨nodup_map_cons false _ ih, nodup_map_cons true _ ih, ?_⟩
    intro a ha b hb e
    simp only [List.mem_map] at ha hb
    obtain ⟨x, _, rfl⟩ := ha
    obtain ⟨y, _, rfl⟩ := hb
    cases e

theorem sum_map_mul {α : Type} (c : Int) (g : α → Int) (l : List α) :
    (l.map fun x => c * g x).sum = c * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.sum_cons, ih, Int.mul_add]

theorem orbit_sum_eq_prod (fs : List Bool) : orbitSum fs = (fs.map fun b => 1 + eps b).prod := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    unfold orbitSum at ih ⊢
    simp only [List.length_cons, masks, List.map_append, List.map_map, List.sum_append,
      List.map_cons, List.prod_cons]
    have e0 : (charProd (f :: fs) ∘ (false :: ·)) = fun m => 1 * charProd fs m := by
      funext m; simp [charProd]
    have e1 : (charProd (f :: fs) ∘ (true :: ·)) = fun m => eps f * charProd fs m := by
      funext m; simp [charProd]
    rw [e0, e1, sum_map_mul, sum_map_mul, ih, Int.add_mul]

theorem meron_orbit_cancels (fs : List Bool) (h : true ∈ fs) : orbitSum fs = 0 := by
  rw [orbit_sum_eq_prod]
  induction fs with
  | nil => cases h
  | cons f fs ih =>
    rw [List.map_cons, List.prod_cons]
    cases f with
    | true => simp [eps]
    | false =>
      have h' : true ∈ fs := by
        rcases List.mem_cons.1 h with e | e
        · cases e
        · exact e
      rw [ih h', Int.mul_zero]

theorem zero_meron_orbit (fs : List Bool) (h : ∀ b ∈ fs, b = false) :
    orbitSum fs = 2 ^ fs.length := by
  rw [orbit_sum_eq_prod]
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have hf : f = false := h f (List.mem_cons_self ..)
    rw [List.map_cons, List.prod_cons, ih fun b hb => h b (List.mem_cons_of_mem _ hb), hf,
      List.length_cons, Int.pow_succ]
    simp [eps, Int.mul_comm]

theorem compression_preserves_partition (fs : List Bool) :
    orbitSum fs = if true ∈ fs then 0 else 2 ^ fs.length := by
  by_cases h : true ∈ fs
  · rw [if_pos h]
    exact meron_orbit_cancels fs h
  · rw [if_neg h]
    refine zero_meron_orbit fs fun b hb => ?_
    cases b
    · rfl
    · exact absurd hb h

theorem eps_mul_self (b : Bool) : eps b * eps b = 1 := by cases b <;> rfl

theorem charProd_xor (fs m m' : List Bool) (h : m.length = fs.length)
    (h' : m'.length = fs.length) :
    charProd fs (List.zipWith (· != ·) m m') = charProd fs m * charProd fs m' := by
  induction fs generalizing m m' with
  | nil =>
    cases m <;> cases m' <;> simp_all [charProd]
  | cons f fs ih =>
    cases m with
    | nil => cases h
    | cons s m =>
      cases m' with
      | nil => cases h'
      | cons s' m' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h h'
        simp only [List.zipWith_cons_cons, charProd, ih m m' h h']
        have key : (if (s != s') = true then eps f else 1) =
            (if s = true then eps f else 1) * (if s' = true then eps f else 1) := by
          cases s <;> cases s' <;> simp [eps_mul_self]
        rw [key, Int.mul_assoc, Int.mul_left_comm _ (charProd fs m), ← Int.mul_assoc]

theorem weighted_orbit_sum (w : Int) (fs : List Bool) :
    ((masks fs.length).map fun m => w * charProd fs m).sum = w * (fs.map fun b => 1 + eps b).prod := by
  rw [sum_map_mul]
  exact congrArg (w * ·) (orbit_sum_eq_prod fs)

/-- Weights 2 and 1 on the two members of a one-meron orbit do not cancel. -/
theorem unequal_weights_do_not_cancel :
    (List.zipWith (fun w m => w * charProd [true] m) [2, 1] (masks 1)).sum = 1 := by decide

end WitnessedDifference.FermionSignFixtures

