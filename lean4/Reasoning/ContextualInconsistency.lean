/-!
# Pairwise-consistent local claims failing global gluing, and tree-interface sufficiency (Milestone 10.4)

Core-only Lean 4.33 module (zero imports; finite Boolean claim assignments, zero floats; axioms
within `propext` and `Quot.sound`).

Layer: structural obstruction and operational Woland consistency check on collections of local
context claims.

Setting. A set of `n` Boolean propositions has global truth assignments `allAssign n` (`2^n` lists
of length `n`). Each local context claim `c : LocalClaim` constrains assignments via an executable
predicate `c.accepts : List Bool → Bool`.

Main results:
1. **Global consistency implies pairwise and `k`-wise consistency**:
   * `wolandGlobalOk n cs = true` guarantees an assignment accepted by every local claim in `cs`,
     which implies `pairwiseOk n cs = true` (`global_implies_pairwise`).
2. **Pairwise consistency does NOT imply global consistency**:
   * Three-context loop `frustratedTriangle` (`x0 = x1`, `x1 = x2`, `x2 ≠ x0`): every pair of
     claims has two common models (`pairwiseOk = true`), yet `wolandGlobalOk = false`
     (`frustrated_triangle_obstruction`). A reasoning gate that checks claims only in pairs admits
     globally contradictory books; `wolandGlobalOk` refuses them.
   * Four-context parity cycle `frustratedSquare`: every 3-subset of claims is jointly consistent
     (`threeWiseOk = true`), yet the 4-claim book has no global model (`frustrated_square_obstruction`).
3. **Tree-interface gluing criterion**:
   * Two claim tables `R01 : A → B → Bool` and `R12 : B → C → Bool` meeting only along a finite
     middle carrier `bs : List B` glue to a global triple `(a, b, c)` whenever some `(a, b)` in
     `as × bs` satisfies `R01 a b` and every `b ∈ bs` accepted by `R01` has a continuation `c ∈ cs`
     accepted by `R12` (`two_stage_interface_glues`).
-/
set_option autoImplicit false

namespace OmegaCodex.Reasoning.ContextualInconsistency

def allAssign : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    let rest := allAssign n
    (rest.map (false :: ·)) ++ (rest.map (true :: ·))

theorem allAssign_length (n : Nat) : (allAssign n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold allAssign
    simp only [List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem mem_allAssign : ∀ (n : Nat) (a : List Bool), a.length = n → a ∈ allAssign n
  | 0, [], _ => List.Mem.head []
  | n + 1, false :: rest, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    unfold allAssign
    exact List.mem_append_left _ (List.mem_map.mpr ⟨rest, mem_allAssign n rest h, rfl⟩)
  | n + 1, true :: rest, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    unfold allAssign
    exact List.mem_append_right _ (List.mem_map.mpr ⟨rest, mem_allAssign n rest h, rfl⟩)

def wolandGlobalOk (n : Nat) (cs : List (List Bool → Bool)) : Bool :=
  (allAssign n).any (fun a => cs.all (fun c => c a))

def pairwiseOk (n : Nat) (cs : List (List Bool → Bool)) : Bool :=
  cs.all (fun c1 => cs.all (fun c2 => (allAssign n).any (fun a => c1 a && c2 a)))

def threeWiseOk (n : Nat) (cs : List (List Bool → Bool)) : Bool :=
  cs.all (fun c1 => cs.all (fun c2 => cs.all (fun c3 =>
    (allAssign n).any (fun a => c1 a && c2 a && c3 a))))

theorem global_implies_pairwise (n : Nat) (cs : List (List Bool → Bool))
    (hg : wolandGlobalOk n cs = true) : pairwiseOk n cs = true := by
  unfold wolandGlobalOk at hg
  obtain ⟨a, ha_mem, hall⟩ := List.any_eq_true.mp hg
  have hall' := List.all_eq_true.mp hall
  unfold pairwiseOk
  apply List.all_eq_true.mpr
  intro c1 hc1
  apply List.all_eq_true.mpr
  intro c2 hc2
  exact List.any_eq_true.mpr ⟨a, ha_mem, by
    simp only [Bool.and_eq_true]
    exact ⟨hall' c1 hc1, hall' c2 hc2⟩⟩

theorem wolandGlobalOk_iff_exists (n : Nat) (cs : List (List Bool → Bool)) :
    wolandGlobalOk n cs = true ↔
      ∃ a : List Bool, a.length = n ∧ ∀ c ∈ cs, c a = true := by
  unfold wolandGlobalOk
  constructor
  · intro hg
    obtain ⟨a, ha_mem, hall⟩ := List.any_eq_true.mp hg
    have hlen : ∀ m (b : List Bool), b ∈ allAssign m → b.length = m := by
      intro m
      induction m with
      | zero =>
        intro b hb
        simp only [allAssign, List.mem_singleton] at hb
        subst hb; rfl
      | succ m ih =>
        intro b hb
        unfold allAssign at hb
        rcases List.mem_append.mp hb with hL | hR
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
          simp [ih r hr]
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hR
          simp [ih r hr]
    exact ⟨a, hlen n a ha_mem, List.all_eq_true.mp hall⟩
  · rintro ⟨a, hlen, hall⟩
    exact List.any_eq_true.mpr ⟨a, mem_allAssign n a hlen, List.all_eq_true.mpr hall⟩

/-! ## Cohomological obstruction fixtures -/

def bitAt (a : List Bool) (i : Nat) : Bool := a.getD i false

def frustratedTriangle : List (List Bool → Bool) :=
  [fun a => bitAt a 0 == bitAt a 1,
   fun a => bitAt a 1 == bitAt a 2,
   fun a => bitAt a 2 != bitAt a 0]

theorem frustrated_triangle_obstruction :
    pairwiseOk 3 frustratedTriangle = true ∧
    wolandGlobalOk 3 frustratedTriangle = false ∧
    ¬ ∃ a : List Bool, a.length = 3 ∧ ∀ c ∈ frustratedTriangle, c a = true := by
  refine ⟨by decide, by decide, ?_⟩
  intro hex
  have hg := (wolandGlobalOk_iff_exists 3 frustratedTriangle).mpr hex
  have hf : wolandGlobalOk 3 frustratedTriangle = false := by decide
  rw [hf] at hg
  cases hg

def frustratedSquare : List (List Bool → Bool) :=
  [fun a => bitAt a 0 == bitAt a 1,
   fun a => bitAt a 1 == bitAt a 2,
   fun a => bitAt a 2 == bitAt a 3,
   fun a => bitAt a 3 != bitAt a 0]

theorem frustrated_square_obstruction :
    pairwiseOk 4 frustratedSquare = true ∧
    threeWiseOk 4 frustratedSquare = true ∧
    wolandGlobalOk 4 frustratedSquare = false := by
  exact ⟨by decide, by decide, by decide⟩

/-! ## Tree-interface gluing criterion -/

theorem two_stage_interface_glues {A B C : Type}
    (as : List A) (bs : List B) (cs : List C)
    (R01 : A → B → Bool) (R12 : B → C → Bool)
    (hnonempty : ∃ a ∈ as, ∃ b ∈ bs, R01 a b = true)
    (hcont : ∀ b ∈ bs, (∃ a ∈ as, R01 a b = true) → ∃ c ∈ cs, R12 b c = true) :
    ∃ a ∈ as, ∃ b ∈ bs, ∃ c ∈ cs, R01 a b = true ∧ R12 b c = true := by
  obtain ⟨a, ha, b, hb, hr01⟩ := hnonempty
  obtain ⟨c, hc, hr12⟩ := hcont b hb ⟨a, ha, hr01⟩
  exact ⟨a, ha, b, hb, c, hc, hr01, hr12⟩

end OmegaCodex.Reasoning.ContextualInconsistency
