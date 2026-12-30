import Gln.GaussianModel.MaassForms.HardSubspace.Conditioning.FlagLimits

noncomputable section
namespace Maass.HardSubspace₂.Condition
open GaussianFoundations GaussianFoundations.TestsBoundedBy Lin.Sub Equiv Filter
variable {Γ : Task} {n : ℕ}

inductive Term (Γ : Task) : ℕ → Type
  | bot {n : ℕ} : Term Γ n
  | graph : Γ.R → Term Γ 2
  | step {n : ℕ} : Site → ℝ → Mat (Fin n) Γ.ι → Term Γ n
  | inf {n : ℕ} : Term Γ n → Term Γ n → Term Γ n
  | comap {n m : ℕ} : Mat (Fin n) (Fin m) → Term Γ m → Term Γ n
  | perm {n : ℕ} : Perm Site → Term Γ n → Term Γ n
  | name {n : ℕ} (D : Fin n → Γ.𝒟.group) (m : Bool → ℕ) (S : ∀ b, Term Γ (m b)) (p : ∀ b, Mat (Fin (m b)) (Fin n)) (a : NNReal) (w β : ℝ) :
    0 < β → Term Γ n

structure Name (Γ : Task) where
  n : ℕ
  D : Fin n → Γ.𝒟.group
  m : Bool → ℕ
  S (b) : Term Γ (m b)
  p (b) : Mat (Fin (m b)) (Fin n)
  a : NNReal
  w : ℝ
  β : ℝ
  pos : 0 < β

def Name.term (r : Name Γ) : Term Γ r.n := .name r.D r.m r.S r.p r.a r.w r.β r.pos

structure Flagged (Γ : Task) extends Approx Γ.toRules where
  F : Flags Γ L
  bd_y (s u) : Bd (F.y s u)

def base : Site := (0 : ℝ)

namespace Term

def size : ∀ {n}, Term Γ n → ℕ
  | _, .bot | _, .graph _ | _, .step .. => 0
  | _, .inf s t => s.size + t.size
  | _, .comap _ t | _, .perm _ t => t.size
  | _, .name _ _ S .. => (S true).size + (S false).size + 1

def supp : ∀ {n}, Term Γ n → Set Site
  | _, .bot => ∅
  | _, .graph a => (Γ.exists_on a).choose
  | _, .step s .. => {s}
  | _, .inf s t => s.supp ∪ t.supp
  | _, .comap _ t => t.supp
  | _, .perm g t => g '' t.supp
  | _, .name _ _ S .. => more (⋃ b, (S b).supp)

theorem countable (t : Term Γ n) : t.supp.Countable := by
  induction t with
  | name _ _ _ _ _ _ _ _ h => exact ((exists_more _).choose_spec (Set.countable_iUnion h)).1
  | perm g _ h => exact h.image g
  | graph => exact Finset.countable_toSet _
  | _ => simp [supp, *]

@[simp] def eval (ω : Flagged Γ) (X : ∀ r : Name Γ, ω.L.Sub (Fin r.n)) : ∀ {n}, Term Γ n → ω.L.Sub (Fin n)
  | _, .bot => ⊥
  | _, .graph a => (ω.graph a).comap (.pull (Sum.elim (fun _ => 0) fun _ => 1))
  | _, .step s u f => (ω.F.y s u).comap f
  | _, .inf s t => s.eval ω X ⊓ t.eval ω X
  | _, .comap f t => (t.eval ω X).comap f
  | _, .perm g t => Sited.perm g (t.eval ω X)
  | n, .name D m S p a w β h => X ⟨n, D, m, S, p, a, w, β, h⟩

theorem eval_congr {ω : Flagged Γ} {X Y} (t : Term Γ n) (h : ∀ r : Name Γ, r.term.size ≤ t.size → X r = Y r) : t.eval ω X = t.eval ω Y := by
  induction t with
  | inf s t a b => rw [eval, eval, a fun r l => h r (by rw [size]; omega), b fun r l => h r (by rw [size]; omega)]
  | comap _ _ a | perm _ _ a => rw [eval, eval, a h]
  | name D m S p a w β q => exact h ⟨_, D, m, S, p, a, w, β, q⟩ le_rfl
  | _ => rfl

end Term

structure ApproximationWithSubspaces (Γ : Task) extends Flagged Γ where
  good : toApprox.Good
  X (r : Name Γ) : L.Sub (Fin r.n)
  bd_X (r) : Bd (X r)
  on_X (r) : On r.term.supp (X r)

def Stage (Γ : Task) := Option (Name Γ)

def Stage.first : Stage Γ := none
def Name.stage (r : Name Γ) : Stage Γ := some r
def Stage.key (i : Stage Γ) : ℕ ×ₗ Cardinal := toLex (Option.elim i 0 (·.term.size), embeddingToCardinal i)

instance : LinearOrder (Stage Γ) := .lift' Stage.key fun _ _ h => embeddingToCardinal.injective congr((ofLex $h).2)
instance : WellFoundedLT (Stage Γ) := StrictMono.wellFoundedLT (f := Stage.key) fun _ _ => id

theorem Stage.not_lt_first (i : Stage Γ) : ¬i < .first := fun h => by
  obtain _ | r := i; exacts [lt_irrefl _ h, Nat.not_succ_le_zero _ (Prod.Lex.monotone_fst _ _ h.le)]

namespace ApproximationWithSubspaces
variable (ω : ApproximationWithSubspaces Γ) (r : Name Γ)

abbrev val (t : Term Γ n) : ω.L.Sub (Fin n) := t.eval ω.toFlagged ω.X

theorem on_val (t : Term Γ n) : On t.supp (ω.val t) := by
  induction t with
  | bot => exact (On _).bot
  | graph a => exact (On _).comap (ω.on_graph (Γ.exists_on a).choose_spec)
  | step s u => exact (On _).comap (ω.F.on_y s u)
  | inf _ _ a b => exact (On _).inf (On.inl a) (On.inr b)
  | comap _ _ a => exact (On _).comap a
  | perm g _ a => exact On.image a g
  | name D m S p a w β q => exact ω.on_X ⟨_, D, m, S, p, a, w, β, q⟩

theorem bd_val (t : Term Γ n) : Bd (ω.val t) := by
  induction t with
  | bot => exact Bd.bot
  | graph a => exact Bd.comap (ω.bd_graph a)
  | step s u => exact Bd.comap (ω.bd_y s u)
  | inf _ _ a b => exact Bd.inf a b
  | comap _ _ a => exact Bd.comap a
  | perm g _ a => exact bd_perm g a
  | name D m S p a w β q => exact ω.bd_X ⟨_, D, m, S, p, a, w, β, q⟩

def objectiveFunctional (Y : ω.L.Sub (Fin r.n)) : ℝ := dg r.D Y + r.a * ∑ b, rk (ω.val (r.S b) ⊓ Y.comap (r.p b)) + r.w * rk Y + r.β * rk Y ^ 2

def tilt : Tilt Γ.𝒟 ω.L (Fin r.n) := ⟨r.D, fun b => (ω.val (r.S b)).map (r.p b), r.a, r.w⟩

theorem objectiveFunctional_eq (Y) : ω.objectiveFunctional r Y = (ω.tilt r).val Y + r.a * ∑ b, rk (ω.val (r.S b) ⊓ ker (r.p b)) + r.β * rk Y ^ 2 := by
  have e b : rk (ω.val (r.S b) ⊓ Y.comap (r.p b)) = rk (ω.val (r.S b) ⊓ ker (r.p b)) + rk (Y ⊓ (ω.val (r.S b)).map (r.p b)) := by
    rw [← rk_exact (r.p b), map_inf_comap, inf_assoc, inf_eq_right.2 (Lin.Sub.comap_mono (r.p b) (bot_le (a := Y))), inf_comm Y]
  simp only [objectiveFunctional, tilt, Tilt.val, e, Fintype.sum_bool]; ring

theorem exists_objectiveFunctional_le : ∃ M, ∀ ω : ApproximationWithSubspaces Γ, Err ω.L 1 → ∀ Y, Bd Y → ω.objectiveFunctional r Y ≤ M :=
  ⟨(spread r.D + 1) * Nat.card (Fin r.n) + r.a * ∑ b, (Nat.card (Fin (r.m b)) : ℝ) + |r.w| * Nat.card (Fin r.n) + r.β * Nat.card (Fin r.n) ^ 2,
    fun ω e Y h => by
      have := r.pos
      unfold objectiveFunctional; grw [e.subDegree_le_spread_mul_card r.D h]; gcongr <;> simp only [rk_le_card, le_abs_self, rk_nonneg]⟩

def score : Stage Γ → ApproximationWithSubspaces Γ → ℝ
  | none, ω => ‖ω.F.y base‖ ^ 2
  | some r, ω => ω.objectiveFunctional r (ω.X r)

def sharp : Filter (ApproximationWithSubspaces Γ) := ⨅ (p : Site × ℝ) (ε > 0), 𝓟 {ω | Err ω.L ε ∧ -ε ≤ dg (fun _ => 0) (ω.F.y p.1 p.2)}

theorem eventually_sharp (s u) {ε : ℝ} (p : 0 < ε) : ∀ᶠ ω : ApproximationWithSubspaces Γ in sharp, Err ω.L ε ∧ -ε ≤ dg (fun _ => 0) (ω.F.y s u) :=
  le_principal_iff.1 (iInf_le_of_le (s, u) (iInf₂_le ε p))

theorem eventually_err {ε : ℝ} (p : 0 < ε) : ∀ᶠ ω : ApproximationWithSubspaces Γ in sharp, Err ω.L ε := (eventually_sharp base 0 p).mono fun _ => And.left

class IsExact : Prop where
  exact : Exact ω.L
  degree_flagStep_nonneg (s u) : 0 ≤ dg (fun _ => 0) (ω.F.y s u)

attribute [instance] IsExact.exact

theorem le_sharp (e : Err ω.L 0) (h : ∀ s u, 0 ≤ dg (fun _ => 0) (ω.F.y s u)) : pure ω ≤ sharp :=
  le_iInf fun _ => le_iInf₂ fun _ p => le_principal_iff.2 ⟨e.mono p.le, (neg_nonpos.2 p.le).trans (h ..)⟩

theorem exists_rename (Y : ∀ ω : ApproximationWithSubspaces Γ, ω.L.Sub (Fin r.n)) (h : ∀ ω, Bd (Y ω)) : ∃ u : ApproximationWithSubspaces Γ → ApproximationWithSubspaces Γ, Tendsto u sharp sharp ∧
    (∀ i < r.stage, ∀ ω, score i (u ω) = score i ω) ∧ ∀ ω, score r.stage (u ω) = ω.objectiveFunctional r (Y ω) := by
  classical
  choose g f o using fun ω => ((exists_more _).choose_spec (Set.countable_iUnion fun b => (r.S b).countable)).2 (Y ω)
  let u (ω : ApproximationWithSubspaces Γ) : ApproximationWithSubspaces Γ := { ω with
    X := Function.update ω.X r (perm (g ω) (Y ω))
    bd_X := (Function.forall_update_iff ω.X fun _ X => Bd X).2 ⟨bd_perm _ (h ω), fun s _ => ω.bd_X s⟩
    on_X := (Function.forall_update_iff ω.X fun r X => On r.term.supp X).2 ⟨o ω, fun s _ => ω.on_X s⟩ }
  have e (ω : ApproximationWithSubspaces Γ) (s : Name Γ) (l : s.stage ≤ r.stage) b Z :
      (s.S b).eval ω.toFlagged (Function.update ω.X r Z) = (s.S b).eval ω.toFlagged ω.X :=
    Term.eval_congr _ fun k m => Function.update_of_ne (fun x => by
      have : (s.S true).size + (s.S false).size + 1 ≤ r.term.size := Prod.Lex.monotone_fst _ _ l
      subst x; cases b <;> omega) ..
  refine ⟨u, tendsto_iInf_iInf fun _ => tendsto_iInf_iInf fun _ => tendsto_iInf_iInf fun _ => tendsto_principal_principal.2 fun _ h => h, ?_, fun ω => ?_⟩
  · rintro (_ | s) l ω; rfl
    simp only [score, objectiveFunctional, u, val, e ω s l.le, Function.update_of_ne (show s ≠ r from fun x => l.ne (x ▸ rfl))]
  · have k b : rk (ω.val (r.S b) ⊓ (perm (g ω) (Y ω)).comap (r.p b)) = rk (ω.val (r.S b) ⊓ (Y ω).comap (r.p b)) := by
      rw [← (perm (g ω)).rk_eq (_ ⊓ (Y ω).comap _), Hom.map_inf, Hom.map_comap, On.fixed (ω.on_val _) fun s m => f ω s (Set.mem_iUnion.2 ⟨b, m⟩)]
    simp only [score, Name.stage, objectiveFunctional, u, val, e ω r le_rfl, Function.update_self, degreePerm _ _ (h ω), k, Emb.rk_eq]

variable {ω}

theorem eventually_objectiveFunctional_le (h : Optimal sharp score ω) {c} (l : ω.objectiveFunctional r (ω.X r) < c) :
    ∀ᶠ B in lexNearMaxFilter sharp score ω r.stage, ∀ Y, Bd Y → B.objectiveFunctional r Y ≤ c := by
  have (B : ApproximationWithSubspaces Γ) : ∃ Y, Bd Y ∧ (B.objectiveFunctional r Y ≤ c → ∀ Y, Bd Y → B.objectiveFunctional r Y ≤ c) := by
    by_cases! x : ∀ Y, Bd Y → B.objectiveFunctional r Y ≤ c
    exacts [⟨⊥, Bd.bot, fun _ => x⟩, x.imp fun _ x => ⟨x.1, fun y => (x.2.not_ge y).elim⟩]
  choose Y b H using this
  obtain ⟨u, t, e, k⟩ := exists_rename r Y b
  exact ((tendsto_lexNearMaxFilter _ _ ω _ t e).eventually (h r.stage c l)).mono fun B m => H B (k B ▸ m)

theorem objectiveFunctional_le [ω.IsExact] (h : Optimal sharp score ω) {Y} (b : Bd Y) : ω.objectiveFunctional r Y ≤ ω.objectiveFunctional r (ω.X r) := by
  have : pure ω ≤ lexNearMaxFilter sharp score ω r.stage := by
    simp only [lexNearMaxFilter, le_inf_iff, le_iInf_iff, le_principal_iff]
    exact ⟨ω.le_sharp Exact.err IsExact.degree_flagStep_nonneg, fun _ _ _ => le_of_lt⟩
  exact le_of_forall_gt_imp_ge_of_dense fun c l => this (eventually_objectiveFunctional_le r h l) Y b

theorem max_X [ω.IsExact] (h : Optimal sharp score ω) : (ω.tilt r).Max (-(2 * r.β * rk (ω.X r))) (ω.X r) := ⟨ω.bd_X r, fun Y b => by
  have := objectiveFunctional_le r h b
  rw [objectiveFunctional_eq, objectiveFunctional_eq] at this; linarith [mul_nonneg r.pos.le (sq_nonneg (rk Y - rk (ω.X r)))]⟩

end ApproximationWithSubspaces
end Maass.HardSubspace₂.Condition
