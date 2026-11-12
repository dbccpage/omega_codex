/-!
# Telling vertices apart by marked neighbourhoods, and graph symmetries

AuthorityEffect: None.

Third slice of the study "Three action principles, one witness?" of 2026-11-11. New
statements; nothing is copied from a legacy repository and no other module is imported.

Source. J. Barbour and L. Smolin, "Extremal variety as the foundation of a cosmological
quantum theory", arXiv:hep-th/9203041, version 1 (17 March 1992), Section 4. The text was
not available to this slice word for word: the definitions below follow a paraphrase and
three short quoted fragments, recorded in `docs/wdp_leibnizian_graph.md`. They are
Supplied, and each reading chosen here is declared there.

Declared presentation. A graph is a symmetric Boolean adjacency table on `Fin n` with a
false diagonal. `Within G m i v` says that `v` is reached from `i` in at most `m` steps.
The marked `m`-step neighbourhood of `i` is read as the induced table on those vertices,
with `i` marked. A marked isomorphism between two such neighbourhoods is a pair of maps,
inverse to each other on the two neighbourhoods, sending the mark to the mark and keeping
adjacency.

Stated here.
* `aut_gives_nbhdIso`: a symmetry sending `i` to `j` gives a marked isomorphism at every `m`.
* `nbhdIso_gives_aut`: when every vertex is within `m` steps of `i` and of `j`, a marked
  isomorphism at `m` is a symmetry sending `i` to `j`.
* `leibnizian_iff_asymmetric`: for a connected graph, every two distinct vertices are told
  apart at some `m` if and only if the only symmetry is the identity.
* `variety_le`: when each vertex `i` has an absolute indifference `r i`, the sum of the
  `1 / r i`, kept as a numerator and a denominator, is at most `n`.

Not stated here: that the first telling-apart step exists as a number (this needs a
decision procedure for marked isomorphism), the sharp bound `n - 1` on that step, and the
case of graphs that are not connected. These are formal distinctions on a finite table.
None is an operational specification or a performed witnessing, and none is a statement
about a physical system.
-/

namespace WitnessedDifference.LeibnizianGraph

/-- A finite simple graph: a symmetric adjacency table with a false diagonal. -/
structure Graph (n : Nat) where
  /-- The adjacency table. -/
  adj : Fin n → Fin n → Bool
  /-- Lines have no direction. -/
  symm : ∀ a b, adj a b = adj b a
  /-- No vertex is joined to itself. -/
  irrefl : ∀ a, adj a a = false

variable {n : Nat}

/-- `v` is reached from `i` in at most `m` steps. -/
def Within (G : Graph n) : Nat → Fin n → Fin n → Prop
  | 0, i, v => v = i
  | m + 1, i, v => Within G m i v ∨ ∃ u, Within G m i u ∧ G.adj u v = true

theorem within_zero (G : Graph n) (i v : Fin n) : Within G 0 i v ↔ v = i := Iff.rfl

theorem within_succ (G : Graph n) (m : Nat) (i v : Fin n) :
    Within G (m + 1) i v ↔ (Within G m i v ∨ ∃ u, Within G m i u ∧ G.adj u v = true) :=
  Iff.rfl

/-- More steps reach at least as much. -/
theorem within_add (G : Graph n) (m : Nat) (i v : Fin n) (h : Within G m i v) :
    ∀ k, Within G (m + k) i v
  | 0 => h
  | k + 1 => Or.inl (within_add G m i v h k)

/-- A symmetry of the graph, given with its inverse. -/
structure IsAut (G : Graph n) (σ τ : Fin n → Fin n) : Prop where
  /-- `τ` undoes `σ`. -/
  left : ∀ a, τ (σ a) = a
  /-- `σ` undoes `τ`. -/
  right : ∀ a, σ (τ a) = a
  /-- Adjacency is kept. -/
  adj : ∀ a b, G.adj (σ a) (σ b) = G.adj a b

/-- The inverse of a symmetry is a symmetry. -/
theorem IsAut.inv {G : Graph n} {σ τ : Fin n → Fin n} (h : IsAut G σ τ) : IsAut G τ σ := by
  refine ⟨h.right, h.left, fun a b => ?_⟩
  have key := h.adj (τ a) (τ b)
  rw [h.right, h.right] at key
  exact key.symm

/-- A symmetry carries the vertices within `m` steps of `i` to those within `m` steps of
its image. -/
theorem IsAut.within {G : Graph n} {σ τ : Fin n → Fin n} (h : IsAut G σ τ) :
    ∀ (m : Nat) (i v : Fin n), Within G m i v → Within G m (σ i) (σ v)
  | 0, i, v, hv => by
      have e : v = i := hv
      rw [e]
      exact rfl
  | m + 1, i, v, hv => by
      cases hv with
      | inl h1 => exact Or.inl (h.within m i v h1)
      | inr h2 =>
        cases h2 with
        | intro u hu =>
          refine Or.inr ⟨σ u, h.within m i u hu.1, ?_⟩
          rw [h.adj]
          exact hu.2

/-- A marked isomorphism between the `m`-step neighbourhoods of `i` and `j`, given by a
map `f` and its inverse `g` on the two neighbourhoods. -/
structure IsNbhdIso (G : Graph n) (m : Nat) (i j : Fin n) (f g : Fin n → Fin n) : Prop where
  /-- The mark goes to the mark. -/
  mark : f i = j
  /-- `f` lands in the neighbourhood of `j`. -/
  maps : ∀ v, Within G m i v → Within G m j (f v)
  /-- `g` lands in the neighbourhood of `i`. -/
  back : ∀ w, Within G m j w → Within G m i (g w)
  /-- `g` undoes `f` on the neighbourhood of `i`. -/
  left : ∀ v, Within G m i v → g (f v) = v
  /-- `f` undoes `g` on the neighbourhood of `j`. -/
  right : ∀ w, Within G m j w → f (g w) = w
  /-- Adjacency is kept on the neighbourhood of `i`. -/
  adj : ∀ v w, Within G m i v → Within G m i w → G.adj (f v) (f w) = G.adj v w

/-- The marked `m`-step neighbourhoods of `i` and `j` are isomorphic. -/
def NbhdIso (G : Graph n) (m : Nat) (i j : Fin n) : Prop :=
  ∃ f g : Fin n → Fin n, IsNbhdIso G m i j f g

/-- At zero steps every two marked neighbourhoods are isomorphic: each is one vertex. -/
theorem nbhdIso_zero (G : Graph n) (i j : Fin n) : NbhdIso G 0 i j := by
  refine ⟨fun _ => j, fun _ => i, rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro v hv
    exact (show v = i from hv).symm
  · intro w hw
    exact (show w = j from hw).symm
  · intro v w hv hw
    have ev : v = i := hv
    have ew : w = i := hw
    rw [ev, ew, G.irrefl, G.irrefl]

/-- Statement 1. A symmetry sending `i` to `σ i` gives a marked isomorphism of their
`m`-step neighbourhoods for every `m`. No connectedness is used. -/
theorem aut_gives_nbhdIso {G : Graph n} {σ τ : Fin n → Fin n} (h : IsAut G σ τ)
    (i : Fin n) (m : Nat) : NbhdIso G m i (σ i) := by
  refine ⟨σ, τ, rfl, h.within m i, ?_, fun v _ => h.left v, fun w _ => h.right w,
    fun v w _ _ => h.adj v w⟩
  intro w hw
  have key := h.inv.within m (σ i) w hw
  rw [h.left] at key
  exact key

/-- Every vertex is within `m` steps of `i`. -/
def Covers (G : Graph n) (m : Nat) (i : Fin n) : Prop := ∀ v, Within G m i v

/-- Statement 2. When every vertex is within `m` steps of `i` and of `j`, a marked
isomorphism of their `m`-step neighbourhoods is a symmetry of the graph sending `i` to `j`. -/
theorem nbhdIso_gives_aut {G : Graph n} {m : Nat} {i j : Fin n}
    (hi : Covers G m i) (hj : Covers G m j) (h : NbhdIso G m i j) :
    ∃ σ τ : Fin n → Fin n, IsAut G σ τ ∧ σ i = j := by
  cases h with
  | intro f hf =>
    cases hf with
    | intro g hfg =>
      exact ⟨f, g, ⟨fun a => hfg.left a (hi a), fun a => hfg.right a (hj a),
        fun a b => hfg.adj a b (hi a) (hi b)⟩, hfg.mark⟩

/-- A family of statements that only grows with `m`, each vertex having some `m`, has one
`m` good for all vertices. -/
theorem bound_all (P : Nat → Fin n → Prop) (mono : ∀ m k a, P m a → P (m + k) a)
    (h : ∀ a, ∃ m, P m a) : ∃ d, ∀ a, P d a := by
  have step : ∀ k, k ≤ n → ∃ d, ∀ a : Fin n, a.val < k → P d a := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨0, fun a ha => absurd ha (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      cases ih (Nat.le_of_succ_le hk) with
      | intro d hd =>
        cases h ⟨k, hk⟩ with
        | intro m hm =>
          refine ⟨d + m, fun a ha => ?_⟩
          cases Nat.lt_or_ge a.val k with
          | inl hlt => exact mono d m a (hd a hlt)
          | inr hge =>
            have e : a = ⟨k, hk⟩ := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ ha) hge)
            rw [e, Nat.add_comm]
            exact mono m d _ hm
  cases step n (Nat.le_refl n) with
  | intro d hd => exact ⟨d, fun a => hd a a.isLt⟩

/-- Connected: every vertex is reached from every vertex in some number of steps. -/
def Connected (G : Graph n) : Prop := ∀ a b, ∃ m, Within G m a b

/-- A connected graph has one number of steps within which every vertex reaches every
vertex. -/
theorem connected_covers {G : Graph n} (hc : Connected G) : ∃ d, ∀ a, Covers G d a := by
  refine bound_all (fun d a => Covers G d a) ?_ ?_
  · intro m k a ha v
    exact within_add G m a v (ha v) k
  · intro a
    exact bound_all (fun m b => Within G m a b) (fun m k b hb => within_add G m a b hb k)
      (hc a)

/-- Every two distinct vertices are told apart at some number of steps. The source uses
the word "Leibnizian" for its ring model; applying it to graphs is this slice's reading. -/
def Leibnizian (G : Graph n) : Prop := ∀ i j, i ≠ j → ∃ m, ¬ NbhdIso G m i j

/-- The only symmetry is the identity. -/
def Asymmetric (G : Graph n) : Prop := ∀ σ τ : Fin n → Fin n, IsAut G σ τ → ∀ a, σ a = a

/-- If every two distinct vertices are told apart, the only symmetry is the identity. No
connectedness is used. -/
theorem leibnizian_asymmetric {G : Graph n} (hL : Leibnizian G) : Asymmetric G := by
  intro σ τ h a
  refine Decidable.byContradiction fun hne => ?_
  cases hL a (σ a) (fun e => hne e.symm) with
  | intro m hm => exact hm (aut_gives_nbhdIso h a m)

/-- In a connected graph whose only symmetry is the identity, every two distinct vertices
are told apart. -/
theorem asymmetric_leibnizian {G : Graph n} (hc : Connected G) (hA : Asymmetric G) :
    Leibnizian G := by
  intro i j hij
  cases connected_covers hc with
  | intro d hd =>
    refine ⟨d, fun hiso => ?_⟩
    cases nbhdIso_gives_aut (hd i) (hd j) hiso with
    | intro σ hσ =>
      cases hσ with
      | intro τ hστ =>
        have e : σ i = i := hA σ τ hστ.1 i
        exact hij (e.symm.trans hστ.2)

/-- Statement 3. For a connected graph, every two distinct vertices are told apart at some
number of steps if and only if the only symmetry is the identity. -/
theorem leibnizian_iff_asymmetric {G : Graph n} (hc : Connected G) :
    Leibnizian G ↔ Asymmetric G :=
  ⟨leibnizian_asymmetric, asymmetric_leibnizian hc⟩

/-- `k` is the relative indifference of `i` and `j`: the first number of steps at which
their marked neighbourhoods are not isomorphic. -/
def IsK (G : Graph n) (i j : Fin n) (k : Nat) : Prop :=
  ¬ NbhdIso G k i j ∧ ∀ m, m < k → NbhdIso G m i j

/-- A relative indifference is at least 1. -/
theorem isK_pos {G : Graph n} {i j : Fin n} {k : Nat} (h : IsK G i j k) : 1 ≤ k := by
  cases k with
  | zero => exact absurd (nbhdIso_zero G i j) h.1
  | succ k => exact Nat.succ_le_succ (Nat.zero_le k)

/-- A pair has at most one relative indifference. -/
theorem isK_unique {G : Graph n} {i j : Fin n} {k k' : Nat} (h : IsK G i j k)
    (h' : IsK G i j k') : k = k' := by
  cases Nat.lt_trichotomy k k' with
  | inl hlt => exact absurd (h'.2 k hlt) h.1
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt => exact absurd (h.2 k' hgt) h'.1

/-- `r` is the absolute indifference of `i`: the largest relative indifference of `i` and
another vertex. -/
def IsR (G : Graph n) (i : Fin n) (r : Nat) : Prop :=
  (∀ j, j ≠ i → ∃ k, IsK G i j k) ∧
  (∃ j, j ≠ i ∧ IsK G i j r) ∧ ∀ j k, j ≠ i → IsK G i j k → k ≤ r

/-- An absolute indifference is at least 1. -/
theorem isR_pos {G : Graph n} {i : Fin n} {r : Nat} (h : IsR G i r) : 1 ≤ r := by
  cases h.2.1 with
  | intro j hj => exact isK_pos hj.2

/-- The sum of `1 / r` over a list of naturals, kept as (numerator, denominator) with no
reduction: adding `1 / r` to `a / b` gives `(a * r + b) / (b * r)`. -/
def harm : List Nat → Nat × Nat
  | [] => (0, 1)
  | r :: rs => ((harm rs).1 * r + (harm rs).2, (harm rs).2 * r)

/-- When every entry is at least 1, the sum of the `1 / r` is at most the number of
entries, and its denominator is positive. -/
theorem harm_le : ∀ rs : List Nat, (∀ r, r ∈ rs → 1 ≤ r) →
    (harm rs).1 ≤ rs.length * (harm rs).2 ∧ 1 ≤ (harm rs).2
  | [], _ => ⟨Nat.le_refl 0, Nat.le_refl 1⟩
  | r :: rs, h => by
      have hr : 1 ≤ r := h r (List.mem_cons_self ..)
      have ih := harm_le rs (fun x hx => h x (List.mem_cons_of_mem r hx))
      have hb : (harm rs).2 ≤ (harm rs).2 * r := Nat.le_mul_of_pos_right _ hr
      refine ⟨?_, Nat.le_trans ih.2 hb⟩
      show (harm rs).1 * r + (harm rs).2 ≤ (rs.length + 1) * ((harm rs).2 * r)
      rw [Nat.succ_mul, ← Nat.mul_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul_right r ih.1) hb

/-- Statement 4. When each vertex `i` has absolute indifference `r i`, the variety
`V′ = Σ 1 / r i`, kept as numerator over denominator, is at most `n`: numerator
`≤ n * denominator`, with a positive denominator. -/
theorem variety_le {G : Graph n} (r : Fin n → Nat) (h : ∀ i, IsR G i (r i)) :
    (harm (List.ofFn r)).1 ≤ n * (harm (List.ofFn r)).2 ∧ 1 ≤ (harm (List.ofFn r)).2 := by
  have key := harm_le (List.ofFn r) (fun x hx => by
    cases (List.mem_ofFn).1 hx with
    | intro i hi => rw [← hi]; exact isR_pos (h i))
  rw [List.length_ofFn] at key
  exact key

end WitnessedDifference.LeibnizianGraph
