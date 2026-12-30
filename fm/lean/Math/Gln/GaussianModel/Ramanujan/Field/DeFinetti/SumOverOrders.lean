import Gln.GaussianModel.Ramanujan.Field.DeFinetti.Defs
import Gln.GaussianModel.Ramanujan.Field.Spaces.Rank
import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.ExactMaps

noncomputable section
namespace RamanujanBound.DeFinettiTheory
open GaussianFoundations Lin.Sub Filter Topology Equiv
open GaussianFoundations.Laurent (Op OpField)
open SteinbergRankThree.Bundles.DeFinettiTheory (diag mem_graph)
open scoped BigOperators

section
variable {N : Lin} {α ι κ : Type} [Fintype α] [Finite ι] [Finite κ]

variable (N α) in
abbrev power : Lin where
  M := α → N.M
  IsSub {ι} A := ∃ X : N.Sub (ι × α), ∀ x, x ∈ A ↔ (fun p => x p.1 p.2) ∈ X
  top := ⟨⊤, by simp⟩
  inf := fun ⟨X, h⟩ ⟨Y, k⟩ => ⟨X ⊓ Y, by simp [h, k]⟩
  map f _ := fun ⟨X, h⟩ => ⟨X.map (Subquot.mat α f), fun y => by
    have e (x : _ → α → N.M) (k a) : f.app (x · a) k = f.app x k a := f.app_natural (Pi.evalAddMonoidHom _ a) x k
    simp only [AddSubgroup.mem_map, Lin.Sub.mem_map, h, funext_iff, Subquot.mat_app, ← e, Prod.forall]
    exact (Equiv.curry ..).surjective.exists⟩
  comap f _ := fun ⟨X, h⟩ => ⟨X.comap (Subquot.mat α f), fun x => by
    have e (k a) : f.app (x · a) k = f.app x k a := f.app_natural (Pi.evalAddMonoidHom _ a) x k
    simp [h, e]⟩

namespace Power

def flat (X : (power N α).Sub ι) : N.Sub (ι × α) := X.isSub.choose

omit [Finite ι] in
@[simp] theorem mem_flat {X : (power N α).Sub ι} {x} : x ∈ flat X ↔ (fun i a => x (i, a)) ∈ X := (X.isSub.choose_spec fun i a => x (i, a)).symm

def curry (X : N.Sub (ι × α)) : (power N α).Sub ι := ⟨X.group.comap (.mk' (fun x p => x p.1 p.2) fun _ _ => rfl), X, fun _ => .rfl⟩

omit [Finite ι] in
@[simp] theorem mem_curry {X : N.Sub (ι × α)} {x} : x ∈ curry X ↔ (fun p => x p.1 p.2) ∈ X := .rfl

def sum (P : α → N.Sub Unit) : (power N α).Sub Unit := curry ((diag P).right Unit)

@[simp] theorem mem_sum {P : α → N.Sub Unit} {x} : x ∈ sum P ↔ ∀ a, (fun _ => x () a) ∈ P a := by simp [sum, Unique.forall_iff]

def op (r : α → Op N) (e : α → α) : Op (power N α) := ⟨AddMonoidHom.mk' (fun x a => r a (x (e a))) fun _ _ => by ext; simp,
  curry (inter fun a => (r a).graph.comap (.pull (Sum.elim (.inl ·, e a) (.inr ·, a)))), fun v w => by
    simp [Lin.Sub.Rel, mem_graph, funext_iff, Unique.forall_iff]; rfl⟩

@[simp] theorem op_apply (r : α → Op N) (e : α → α) (x a) : op r e x a = r a (x (e a)) := rfl

theorem op_mul (r s : α → Op N) (e f) : op r e * op s f = op (fun a => r a * s (e a)) fun a => f (e a) := rfl

variable (α) in
def hom : Op N →+* Op (power N α) := ⟨⟨⟨fun r => op (fun _ => r) id, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

theorem hom_eq (r : Op N) : hom α r = op (fun _ => r) id := rfl

variable (P Q : α → N.Sub Unit)

theorem sum_sup : sum P ⊔ sum Q = sum fun a => P a ⊔ Q a := by
  ext x; simp only [mem_sum, Lin.Sub.mem_sup]
  refine ⟨fun ⟨a, p, b, q, e⟩ k => ⟨_, p k, _, q k, e ▸ rfl⟩, fun h => ?_⟩
  choose a p b q e using h
  exact ⟨fun _ k => a k (), p, fun _ k => b k (), q, funext₂ fun _ k => congrFun (e k) ()⟩

theorem listSup_sum {β : Type} (s : List β) (P : β → α → N.Sub Unit) : listSup s (fun b => sum (P b)) = sum fun a => listSup s (P · a) := by
  induction s with
  | nil => ext; simp [funext_iff, Unique.forall_iff]; rfl
  | cons _ _ h => simp [h, sum_sup]

theorem range_op (r : α → Op N) : (op r id).range = sum fun a => (r a).range := by ext; simp [funext_iff, Classical.skolem]; rfl

variable [Ranked N] [Nonempty α]

instance : Ranked (power N α) := .of (fun X => rk (flat X) / Fintype.card α) (by rw [show flat (⊤ : (power N α).Sub Unit) = ⊤ by ext; simp]; simp)
  (fun f X => by
    have e (x : _ → α → N.M) (k a) : f.app x k a = f.app (x · a) k := (f.app_natural (Pi.evalAddMonoidHom _ a) x k).symm
    rw [← add_div, ← rk_exact (Subquot.mat α f) (flat X)]; congr 3 <;> ext <;> simp [funext_iff, e]
    exacts [fun _ => .rfl, (Equiv.curry ..).surjective.exists])
  fun {_} _ X Y l => div_lt_div_of_pos_right (rk_strictMono (lt_of_le_not_ge (fun _ m => mem_flat.2 (l.le (mem_flat.1 m)))
    fun h => l.not_ge fun x m => mem_flat.1 (@h (fun p => x p.1 p.2) (mem_flat.2 m)))) (by positivity)

theorem rk_sum : rk (sum P) = 𝔼 a, rk (P a) := by
  rw [show rk (sum P) = rk (flat (sum P)) / Fintype.card α from dite_eq_left (c := Finite Unit) inferInstance,
    show flat (sum P) = (diag P).right Unit by ext; simp [Unique.forall_iff], Fintype.expect_eq_sum_div_card]; simp [diag]

end Power
end

def moved (π : Perm Site) : Set Site := {s | π s ≠ s}

def orders (I : Finset Site) : Subgroup (Perm Site) := (Perm.ofSubtype (p := (· ∈ I))).range

instance (I) : Fintype (orders I) := @Fintype.ofFinite _ (Set.finite_range _).to_subtype

theorem eventually_mem_orders {π : Perm Site} (h : (moved π).Finite) : ∀ᶠ I in atTop, π ∈ orders I :=
  (eventually_ge_atTop h.toFinset).mono fun I l =>
    have m (s) (n : π s ≠ s) : s ∈ I := l (h.mem_toFinset.2 n)
    ⟨π.subtypePerm fun s => by by_cases e : π s = s; exacts [by rw [e], iff_of_true (m _ (by simpa)) (m _ e)], Perm.ofSubtype_subtypePerm _ m⟩

variable {R G J : Type} [OpField R] [MulAction (Perm Site) G] {l : Filter J} {N : J → Lin} [∀ i, Ranked (N i)] (Z : Registers R G l N)

structure Limit where
  L : Lin
  [ranked : Ranked L]
  ρ : R →+* Op L
  op : G → Op L
  τ : Perm Site → Op L
  τ_one : τ 1 = 1
  τ_mul {π σ} : (moved π).Finite → (moved σ).Finite → τ π * τ σ = τ (π * σ)
  τ_op {π} (x) : (moved π).Finite → τ π * op x = op (π • x) * τ π
  ρ_τ (a π) : Commute (ρ a) (τ π)
  rel (w) : (∀ g : Perm Site, ∀ᶠ i in l, FreeRing.lift (Sum.elim (Z.ρ i) fun x => Z.op i (g • x)) w = 0) → FreeRing.lift (Sum.elim ρ op) w = 0
  indep {s : List (G × ℝ)} : (∀ t ∈ s, Z.Test t.1 t.2) → s.Pairwise (fun t u => Disjoint (Z.supp t.1) (Z.supp u.1)) →
    1 - rk (listSup s fun t => (op t.1).range) ≤ (s.map (1 - ·.2)).prod

attribute [instance] Limit.ranked

theorem Limit.nonempty [l.NeBot] : Nonempty (Limit Z) := by
  classical
  obtain ⟨𝒰, ev⟩ : ∃ 𝒰 : Ultrafilter (Finset Site × J), ∀ {p : Finset Site × J → Prop}, (∀ᶠ I in atTop, ∀ᶠ i in l, p (I, i)) → ∀ᶠ j in 𝒰, p j :=
    ⟨(Ultrafilter.of atTop).bind fun I => (Ultrafilter.of l).map (I, ·), fun h => Ultrafilter.of_le atTop (h.mono fun _ h => Ultrafilter.of_le l h)⟩
  obtain ⟨L, _, ⟨Λ⟩⟩ := Ultra.exists 𝒰 fun j => power (N j.2) (orders j.1)
  obtain ⟨ψ, e⟩ := exists_action_lim Λ (Pi.evalRingHom _) fun _ => trivial
  have eq {x y} (h : ∀ᶠ I in atTop, ∀ᶠ i in l, x (I, i) = y (I, i)) : ψ x = ψ y :=
    Op.graph_inj.1 (by rw [e, e]; exact Λ.lim_congr ((ev (p := fun j => x j = y j) h).mono fun _ => congrArg _))
  refine ⟨L, ψ.comp (RingHom.pi fun j => (Power.hom _).comp (Z.ρ j.2)), fun x => ψ fun j => Power.op (fun π => Z.op j.2 (π.1 • x)) id,
    fun σ => ψ fun j => Power.op 1 fun π => if h : σ ∈ orders j.1 then π * ⟨σ, h⟩ else π, ?_, fun p q => ?_, fun x p => ?_,
    fun a π => Commute.map (by exact rfl) ψ, fun w h => ?_, fun {s} t d => le_of_forall_pos_le_add fun ε p => ?_⟩
  · exact (congrArg ψ (funext fun j => by simp [one_mem]; rfl)).trans ψ.map_one
  · rw [← map_mul]; refine eq ?_
    filter_upwards [eventually_mem_orders p, eventually_mem_orders q] with I p q
    simp [Power.op_mul, p, q, mul_mem p q, mul_assoc, Pi.one_def]
  · rw [← map_mul, ← map_mul]
    exact eq ((eventually_mem_orders p).mono fun I p => by simp [Power.op_mul, p, mul_smul])
  · trans ψ fun j => Power.op (fun π => FreeRing.lift (Sum.elim (Z.ρ j.2) fun x => Z.op j.2 (π.1 • x)) w) id
    · clear h
      induction w with
      | neg_one => simp only [map_neg, RingHom.map_one]; exact .symm ((ψ.map_neg 1).trans (by simp))
      | of x => simp only [FreeRing.lift_of]; cases x <;> rfl
      | add x y a b => simp only [map_add, a, b]; exact (ψ.map_add ..).symm
      | mul x y a b => simp only [map_mul, a, b]; exact (ψ.map_mul ..).symm
    refine .trans (eq (.of_forall fun I => (eventually_all.2 fun π : orders I => h π).mono fun i h => ?_)) ψ.map_zero
    simp only [h]; rfl
  have (f : G × ℝ → _) : listSup s (fun t => (ψ (f t)).range) = Λ.lim fun j => listSup s fun t => (f t j).range := by
    clear t d; induction s <;> simp [*]; simp [Op.range, e]
  rw [this]
  refine le_of_tendsto ((Λ.tendsto_rk _).const_sub 1) (ev (.of_forall fun I => ?_))
  filter_upwards [eventually_all.2 fun π : orders I => Z.indep (s := s.map fun t => (π.1 • t.1, t.2))
    (List.forall_mem_map.2 fun u m => Z.test_smul _ (t u m)) (d.map _ fun _ _ h => by simpa [Z.supp_smul, Finset.disjoint_image π.1.injective]) ε p] with i h
  simp only [Power.range_op, Power.listSup_sum, Power.rk_sum]
  rw [sub_le_comm]
  exact Finset.le_expect Finset.univ_nonempty fun π _ => sub_le_comm.1 (by simpa only [listSup_map, List.map_map, Function.comp_def] using h π)

end RamanujanBound.DeFinettiTheory
