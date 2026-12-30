import Gln.GaussianModel.SteinbergRankThree.Adic.OrdinaryOperatorLaws

namespace SteinbergRankThree.OpSites
open GaussianFoundations Maass Maass.Sites RankTwoForms ValuedField ValuedField.Lies Half

variable {u : Ultrafilter Site} {S : Set Site} {g : Equiv.Perm Site} {K : Lin} [Tensor K] {σ : Scale} {ι κ : σ → Type} {R : Chart ι} {R' : Chart κ}

theorem finset_of_test {S T : Finset Site} (h : Disjoint (S : Set Site) T) : Disjoint S T := Finset.disjoint_coe.1 h

theorem not_hits_of_disjoint₂ {S T : Finset Site} (t : Test u) (h : Disjoint S T) : Hits u S → ¬Hits u T := not_hits_of_disjoint t (Finset.disjoint_coe.2 h)
grind_pattern not_hits_of_disjoint₂ => Disjoint S T, Test u

theorem hits_tens {d} : Hits u (R.tens R' d).sites ↔ Hits u R.sites ∨ Hits u R'.sites := by simp [hits_union]

theorem hits_move : Hits u (R.move g).sites ↔ Hits (back g u) R.sites := by rw [← hits_image, ← Finset.coe_image]; rfl

theorem hits_comap {e : ∀ i, κ i ↪ ι i} : Hits u (R.comap e).sites ↔ Hits u R.sites := .rfl

section
variable {α β γ : Type} [Finite α] [Finite β] [Finite γ] {a b : K.Map α β}

theorem map_zero : Avoids u (0 : K.Map α β).graph := Class.HasMap.zero (P := avoiding u)
grind_pattern map_zero => Avoids u (0 : K.Map α β).graph

theorem map_one : Avoids u (1 : K.Map α α).graph := Class.HasMap.one (P := avoiding u)
grind_pattern map_one => Avoids u (1 : K.Map α α).graph

theorem map_add : Avoids u a.graph → Avoids u b.graph → Avoids u (a + b).graph := Class.HasMap.add (P := avoiding u)
grind_pattern map_add => Avoids u (a + b).graph

theorem map_sub : Avoids u a.graph → Avoids u b.graph → Avoids u (a - b).graph := Class.HasMap.sub (P := avoiding u)
grind_pattern map_sub => Avoids u (a - b).graph

theorem map_neg : Avoids u a.graph → Avoids u (-a).graph := Class.HasMap.neg (P := avoiding u)
grind_pattern map_neg => Avoids u (-a).graph

theorem map_comp {b : K.Map γ α} : Avoids u a.graph → Avoids u b.graph → Avoids u (a.comp b).graph := Class.HasMap.comp (P := avoiding u)
grind_pattern map_comp => Avoids u (a.comp b).graph

theorem map_mul {a b : K.Map α α} : Avoids u a.graph → Avoids u b.graph → Avoids u (a * b).graph := map_comp
grind_pattern map_mul => Avoids u (a * b).graph

theorem map_perm (h : Avoids (back g u) a.graph) : Avoids u ((perm g).onMap a).graph := by simpa using avoids_perm h
grind_pattern map_perm => Avoids u ((perm g).onMap a).graph

theorem map_ord [Datum] [AdicAction σ K] {a} : Hits u R.sites ∨ Avoids u (ordMap K R a).graph := hits_or_avoids_of_on (on_ordMap R a)
grind_pattern map_ord => Avoids u (ordMap K R a).graph

theorem map_act [ValuedField K] {M : K.Mod α} : Avoids u a.graph → Misses u M → Misses u (a.act M) := by
  rw [act_eq_relImage]; exact fun h => misses_relImage (misses_sub h)
grind_pattern map_act => Misses u (a.act M)

end

variable [ValuedField K] {a b : Bop K}

theorem op_of_test (h : On S a.val.graph) : a.On S := h

theorem hits_or_avoids_graph (h : a.On S) : Hits u S ∨ Avoids u a.val.graph := hits_or_avoids_of_on h
grind_pattern hits_or_avoids_graph => a.On S, Avoids u a.val.graph

theorem op_zero : Avoids u (0 : Bop K).val.graph := map_zero
grind_pattern op_zero => Avoids u (0 : Bop K).val.graph

theorem op_one : Avoids u (1 : Bop K).val.graph := map_one
grind_pattern op_one => Avoids u (1 : Bop K).val.graph

theorem op_add : Avoids u a.val.graph → Avoids u b.val.graph → Avoids u (a + b).val.graph := map_add
grind_pattern op_add => Avoids u (a + b).val.graph

theorem op_sub : Avoids u a.val.graph → Avoids u b.val.graph → Avoids u (a - b).val.graph := map_sub
grind_pattern op_sub => Avoids u (a - b).val.graph

theorem op_mul : Avoids u a.val.graph → Avoids u b.val.graph → Avoids u (a * b).val.graph := map_mul
grind_pattern op_mul => Avoids u (a * b).val.graph

theorem op_neg : Avoids u a.val.graph → Avoids u (-a).val.graph := map_neg
grind_pattern op_neg => Avoids u (-a).val.graph

theorem op_pow {n : ℕ} : Avoids u a.val.graph → Avoids u (a ^ n).val.graph := fun ⟨S, s, h⟩ => ⟨S, s, Bop.On.pow h n⟩
grind_pattern op_pow => Avoids u (a ^ n).val.graph

theorem op_sum {α : Type*} {s : Finset α} {a : α → Bop K} : (∀ j ∈ s, Avoids u (a j).val.graph) → Avoids u (s.sum a).val.graph :=
  Finset.sum_induction a (fun a => Avoids u a.val.graph) (fun _ _ => op_add) op_zero
grind_pattern op_sum => Avoids u (s.sum a).val.graph

theorem op_perm : Avoids (back g u) a.val.graph → Avoids u (g • a).val.graph := map_perm
grind_pattern op_perm => Avoids u (g • a).val.graph

theorem op_power {t} : Avoids u (Bop.power K t).1.val.graph := (hits_or_avoids_graph (Bop.on_power ∅ t)).resolve_left hits_empty
grind_pattern op_power => Avoids u (Bop.power K t).1.val.graph

theorem op_lattice (h : Avoids u a.val.graph) : Misses u a.lattice := map_act h misses_ball
grind_pattern op_lattice => Misses u a.lattice

variable [Datum] [AdicField σ K]

theorem op_ord {a} : Hits u R.sites ∨ Avoids u (ordOp K R a).val.graph := map_ord
grind_pattern op_ord => Avoids u (ordOp K R a).val.graph

theorem op_scalar {c} : Avoids u (scalarOp K c).val.graph := (hits_or_avoids_graph (on_scalarOp ∅ c)).resolve_left hits_empty
grind_pattern op_scalar => Avoids u (scalarOp K c).val.graph

macro_rules
  | `(tactic| sites) => `(tactic| (
    try with_reducible intros
    try with_reducible first | apply op_of_test | apply finset_of_test
    sites using [usr not_hits_of_disjoint₂, = hits_tens, = hits_move, = hits_comap, usr OpSites.map_zero, usr OpSites.map_one, usr OpSites.map_add,
      usr OpSites.map_sub, usr OpSites.map_neg, usr OpSites.map_comp, usr OpSites.map_mul, usr OpSites.map_perm, usr map_ord, usr OpSites.map_act,
      usr hits_or_avoids_graph, usr OpSites.op_zero, usr OpSites.op_one, usr OpSites.op_add, usr OpSites.op_sub, usr OpSites.op_mul, usr OpSites.op_neg,
      usr OpSites.op_pow, usr OpSites.op_sum, usr op_perm, usr op_power, usr op_lattice, usr op_ord, usr op_scalar]))

example (h : a.On S) (d m) : (a * ordOp K (R.tens R' d) m ^ 2 - 1).On (R'.sites ∪ S ∪ R.sites) := by sites

example (h : a.On S) (d : Disjoint S R.sites) (m) : (g • a).On (↑(R.move g).sites)ᶜ ∧ Lies Sᶜ (ordOp K R m).lattice := by constructor <;> sites

example {a : ℕ → Bop K} (h : ∀ n, (a n).On S) (s c) : (∑ n ∈ s, scalarOp K c * a n * a (n + 1)).On S := by sites

example (R'' : Chart ι) (d) (e : Disjoint R.sites R''.sites) (f : Disjoint (S ∪ R''.sites) R'.sites) : Disjoint (R.tens R' d).sites R''.sites := by sites

example (d : Disjoint R.sites R'.sites) (m n) : Indep (ordMap K R m * ordMap K R m + 1).range (ordMap K R' n).graph := by sites

end SteinbergRankThree.OpSites
