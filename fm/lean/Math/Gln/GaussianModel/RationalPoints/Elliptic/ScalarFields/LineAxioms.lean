import Gln.GaussianModel.RationalPoints.Elliptic.ScalarFields.IntegerMatrixFormulas

noncomputable section
namespace GaussianFoundations.Points
open Lin.Sub
variable {V : Type} [AddCommGroup V]

def LineStep (X : Set (Fin 4 → V)) (a b : V) : Prop := ∃ v ∈ X, ∃ w ∈ X, v 0 + w 1 = a ∧ v 1 + w 2 = b

def LineChain (X : Set (Fin 4 → V)) (d : ℕ) (u : ℕ → V) : Prop := ∀ n < d, LineStep X (u n) (u (n + 1))

structure IsLine (W : Set V) (X : Set (Fin 4 → V)) : Prop where
  mem {v} : v ∈ X → ∀ i, v i ∈ W
  exists_y {a b c} : LineStep X a b → LineStep X b c → ∃ e, ![a, b, c, e] ∈ X
  unique_y {e} : ![0, 0, 0, e] ∈ X → e = 0
  comm {a b c d e f} : ![a, b, c, e] ∈ X → ![b, c, d, f] ∈ X → LineStep X e f
  sq {a b c d d' e f g} : ![a, b, c, e] ∈ X → ![b, c, d, f] ∈ X → ![c, d, d', g] ∈ X → ![e, f, g, d - b] ∈ X
  eq_zero {d u} : LineChain X d u → u 0 = 0 → u d = 0 → ∀ n ≤ d, u n = 0
  onto {d u} : u 0 ∈ W → LineChain X d u → ∃ a b, LineChain X (d + 1) a ∧ LineChain X (d + 1) b ∧ ∀ n ≤ d, u n = a n + b (n + 1)

namespace IntTerm
variable {L : Lin} {ι : Type} [Finite ι] {X : L.Sub (Fin 4)} {x : ι → L.M}

def four (a b c e : ι) : IntTerm ι := var.comap (.pull ![a, b, c, e])

@[simp] theorem mem_four {a b c e : ι} : x ∈ (four a b c e).eval X ↔ ![x a, x b, x c, x e] ∈ X := by
  simp only [four, eval, mem_comap, Mat.pull_app]; congr!; rename_i i; fin_cases i <;> rfl

def step (a b : ι) : IntTerm ι :=
  (((var.comap .fst).inf (var.comap .snd)).map (.pull ![.inl 0, .inl 1] + .pull ![.inr 1, .inr 2])).comap (.pull ![a, b])

@[simp] theorem mem_step {a b : ι} : x ∈ (step a b).eval X ↔ LineStep X (x a) (x b) := by
  simp only [step, eval, mem_comap, mem_map, mem_inf, Mat.pull_app, Mat.add_app, funext_iff, Fin.forall_fin_two]
  exact ⟨fun ⟨_, h, e⟩ => ⟨_, h.1, _, h.2, e⟩, fun ⟨v, hv, w, hw, e⟩ => ⟨Sum.elim v w, ⟨hv, hw⟩, e⟩⟩

def chain (e : ℕ → ι) : ℕ → IntTerm ι
  | 0 => bot.comap (0 : Mat ι ι)
  | d + 1 => (chain e d).inf (step (e d) (e (d + 1)))

@[simp] theorem mem_chain {e : ℕ → ι} {d} : x ∈ (chain e d).eval X ↔ LineChain X d fun n => x (e n) := by
  induction d with
  | zero => simp [chain, LineChain]
  | succ d h => simp only [chain, eval, mem_inf, h, mem_step, LineChain, Nat.forall_lt_succ_right]

def rule : ℕ → IntRule
  | 0 => ⟨Fin 3, (step 0 1).inf (step 1 2), (four 0 1 2 (3 : Fin 4)).map (.pull ![0, 1, 2])⟩
  | 1 => ⟨Fin 2, (four 0 0 0 1).inf (bot.comap (.pull ![0])), bot.comap (.pull ![1])⟩
  | 2 => ⟨Fin 6, (four 0 1 2 4).inf (four 1 2 3 5), step 4 5⟩
  | 3 => ⟨Fin 9, ((four 0 1 2 5).inf (four 1 2 3 6)).inf ((four 2 3 4 7).inf (bot.comap (.pull ![3] - .pull ![1] - .pull ![8]))), four 5 6 7 8⟩
  | d + 4 => ⟨Fin (d + 1), chain (Fin.ofNat _) d, ((chain (fun n => Sum.inl (Fin.ofNat (d + 2) n)) (d + 1)).inf
      (chain (fun n => .inr (Fin.ofNat (d + 2) n)) (d + 1))).map (.pull (fun n => .inl (.ofNat _ n)) + .pull fun n => .inr (.ofNat _ (n + 1)))⟩

theorem holds_mk {s t : IntTerm ι} : IntRule.Holds ⟨ι, s, t⟩ X ↔ ∀ x ∈ s.eval X, x ∈ t.eval X := .rfl

theorem rule_zero : (rule 0).Holds X ↔ ∀ a b c : L.M, LineStep X a b → LineStep X b c → ∃ e, ![a, b, c, e] ∈ X := by
  rw [rule, holds_mk]
  simp only [eval, mem_inf, mem_step, mem_map, mem_four, Mat.pull_app]
  refine ⟨fun h a b c m m' => ?_, fun h x m => ?_⟩
  · obtain ⟨x, hx, e⟩ := h ![a, b, c] ⟨m, m'⟩
    obtain ⟨rfl, rfl, rfl⟩ : x 0 = a ∧ x 1 = b ∧ x 2 = c := ⟨congrFun e 0, congrFun e 1, congrFun e 2⟩
    exact ⟨_, hx⟩
  · obtain ⟨e, m⟩ := h _ _ _ m.1 m.2
    exact ⟨![x 0, x 1, x 2, e], m, by ext i; fin_cases i <;> rfl⟩

theorem rule_one : (rule 1).Holds X ↔ ∀ e, ![0, 0, 0, e] ∈ X → e = 0 := by
  rw [rule, holds_mk]; simp [funext_iff]
  exact ⟨fun h e m => h ![0, e] m rfl, fun h x m e => h _ (by rwa [e] at m)⟩

theorem rule_two : (rule 2).Holds X ↔ ∀ a b c d e f : L.M, ![a, b, c, e] ∈ X → ![b, c, d, f] ∈ X → LineStep X e f := by
  rw [rule, holds_mk]; simp
  exact ⟨fun h a b c d e f => h ![a, b, c, d, e, f], fun h x => h _ _ _ _ _ _⟩

theorem rule_three : (rule 3).Holds X ↔ ∀ a b c d d' e f g, ![a, b, c, e] ∈ X → ![b, c, d, f] ∈ X → ![c, d, d', g] ∈ X → ![e, f, g, d - b] ∈ X := by
  rw [rule, holds_mk]; simp [funext_iff, sub_eq_zero]
  exact ⟨fun h a b c d d' e f g p q r => h ![a, b, c, d, d', e, f, g, d - b] p q r rfl, fun h x p q r e => e ▸ h _ _ _ _ _ _ _ _ p q r⟩

theorem chain_ofNat {d} {u : ℕ → L.M} (h : LineChain X d u) : LineChain X d fun n => u (Fin.ofNat (d + 1) n) := fun n l => by
  simpa (disch := omega) only [Fin.val_ofNat, Nat.mod_eq_of_lt] using h n l

theorem rule_onto (d) : (rule (d + 4)).Holds X ↔
    ∀ u : ℕ → L.M, LineChain X d u → ∃ a b, LineChain X (d + 1) a ∧ LineChain X (d + 1) b ∧ ∀ n ≤ d, u n = a n + b (n + 1) := by
  rw [rule, holds_mk]
  simp only [eval, mem_chain, mem_map, mem_inf, Mat.add_app, Mat.pull_app, funext_iff, Pi.add_apply]
  refine ⟨fun h u l => ?_, fun h x l => ?_⟩
  · obtain ⟨y, h, e⟩ := @h (u ·) (chain_ofNat l)
    exact ⟨_, _, h.1, h.2, fun n l => (e ⟨n, by omega⟩).symm⟩
  · obtain ⟨a, b, ha, hb, e⟩ := h _ l
    refine ⟨Sum.elim (a ·) (b ·), ⟨chain_ofNat ha, chain_ofNat hb⟩, fun n => ?_⟩
    simp (disch := omega) only [Sum.elim_inl, Sum.elim_inr, Fin.val_ofNat, Nat.mod_eq_of_lt, ← e]; simp

def ruleEnds (d : ℕ) : IntRule := ⟨Fin (d + 1), (chain (Fin.ofNat _) d).inf (bot.comap (.pull ![0, .last d])), bot⟩

theorem rule_ends (d) : (ruleEnds d).Holds X ↔ ∀ u : ℕ → L.M, LineChain X d u → u 0 = 0 → u d = 0 → ∀ n ≤ d, u n = 0 := by
  rw [ruleEnds, holds_mk]
  simp only [eval, mem_chain, mem_inf, mem_comap, mem_bot, Mat.pull_app, funext_iff, Fin.forall_fin_two]
  exact ⟨fun h u c a b n l => h (u ·) ⟨chain_ofNat c, a, b⟩ ⟨n, by omega⟩, fun h x m n => by simpa using h _ m.1 m.2.1 (by simpa using m.2.2) n n.is_le⟩

end IntTerm

open IntTerm in
theorem exists_lineRules : ∃ r : ℕ → IntRule, ∀ (L : Lin) (X : L.Sub (Fin 4)), IsLine .univ (X : Set (Fin 4 → L.M)) ↔ ∀ n, (r n).Holds X := by
  refine ⟨fun n => Sum.elim rule ruleEnds (Equiv.natSumNatEquivNat.symm n), fun L X => ?_⟩
  rw [Equiv.natSumNatEquivNat.surjective.forall]
  simp only [Equiv.symm_apply_apply, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun h => ⟨fun n => ?_, fun d => (rule_ends d).2 fun _ => h.eq_zero⟩, fun ⟨h, e⟩ => ⟨by simp, @(rule_zero.1 (h _)), @(rule_one.1 (h _)),
    @(rule_two.1 (h _)), @(rule_three.1 (h _)), (rule_ends _).1 (e _) _, fun _ => (rule_onto _).1 (h _) _⟩⟩
  obtain _ | _ | _ | _ | d := n
  exacts [rule_zero.2 @h.exists_y, rule_one.2 @h.unique_y, rule_two.2 @h.comm, rule_three.2 @h.sq, (rule_onto d).2 fun _ => h.onto trivial]

def lineRule : ℕ → IntRule := exists_lineRules.choose

theorem isLine_iff {L : Lin} {X : L.Sub (Fin 4)} : IsLine .univ (X : Set (Fin 4 → L.M)) ↔ ∀ n, (lineRule n).Holds X := exists_lineRules.choose_spec L X

end GaussianFoundations.Points
