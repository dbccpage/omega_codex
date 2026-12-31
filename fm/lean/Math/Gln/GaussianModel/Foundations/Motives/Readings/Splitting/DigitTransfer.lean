import Gln.GaussianModel.Foundations.Motives.Readings.Probabilities

noncomputable section
namespace GaussianFoundations.Motives.Split
open Set Function
variable {I I' A : Type} {p p' : I → I'} {S S' T T' : Set I} {γ γ' : Gate I A} {δ δ' : Gate I' A} {c c' : I →₀ ℝ}

def Takes (γ : Gate I A) (S S' : Set I) : Prop := ∀ x y, EqOn x y S ↔ EqOn (γ.1 x) (γ.1 y) S'

def Relates (γ : Gate I A) (c c' : I →₀ ℝ) : Prop := ∀ τ, Takes γ {i | τ ≤ c i} {i | τ ≤ c' i}

theorem Relates.inv (h : Relates γ c c') : Relates γ⁻¹ c' c := fun τ x y => by simpa using (h τ (γ⁻¹.1 x) (γ⁻¹.1 y)).symm

theorem Takes.inter (h : Takes γ S S') (g : GateOn T γ.1) : Takes γ (S ∩ T) (S' ∩ T) := fun x y => by
  classical
  have e := g.reads (T.piecewise_eqOn y x)
  refine Iff.trans (forall_congr' fun i => ?_) ((h x (T.piecewise y x)).trans (forall_congr' fun i => ?_)) <;> by_cases m : i ∈ T
  exacts [by simp [m], by simp [m], by simp [m, e m], by simp [m, g.writes]]

theorem Takes.of_inter (h : Takes γ (S ∩ T) (S' ∩ T)) (g : GateOn T γ.1) (e : ∀ i ∉ T, i ∈ S ↔ i ∈ S') : Takes γ S S' := fun x y => by
  rw [← inter_union_compl S T, ← inter_union_compl S' T, eqOn_union, eqOn_union, h x y]
  exact and_congr_right' (forall_congr' fun i => by by_cases m : i ∈ T <;> simp [m, e, g.writes])

theorem relates_self (g : GateOn T γ.1) (e : ∀ i ∈ T, ∀ j ∈ T, c i = c j) : Relates γ c c := fun τ => by
  refine .of_inter ?_ g (by simp)
  obtain h | h : {i | τ ≤ c i} ∩ T = ∅ ∨ {i | τ ≤ c i} ∩ T = T := (eq_empty_or_nonempty _).imp_right fun ⟨i, m⟩ => by grind
  all_goals simp [h, Takes, g.eqOn]

theorem relates_perm (σ : Equiv.Perm I) (h : ∀ x, γ.1 x ∘ σ = x) : Relates γ c (c.equivMapDomain σ) := fun τ x y => by
  have h x i : γ.1 x (σ i) = x i := congrFun (h x) i
  exact σ.forall_congr (by simp [h])

theorem exists_gate_comp_perm_eq (σ : Equiv.Perm I) {T : Finset I} (h : ∀ i ∉ T, σ i = i) : ∃ γ : Gate I A, ∀ x, γ.1 x ∘ σ = x :=
  ⟨⟨σ.arrowCongr (.refl _), T, T.finite_toSet, fun x i m => congrArg x (σ.symm_apply_eq.2 (h i m).symm),
    fun e i m => e (by_contra fun n => n (by rwa [← h _ n, Equiv.apply_symm_apply]))⟩, fun x => by ext; simp⟩

theorem commute_gates (h : GateOn S γ.1) (h' : GateOn T γ'.1) (d : Disjoint S T) : Commute γ γ' := by
  have k {S T} {γ δ : Equiv.Perm (I → A)} (h : GateOn S γ) (h' : GateOn T δ) (d : Disjoint S T) x i (m : i ∈ S) : γ (δ x) i = δ (γ x) i :=
    (h.reads (fun _ m => h'.writes x _ (d.notMem_of_mem_left m)) m).trans (h'.writes _ _ (d.notMem_of_mem_left m)).symm
  ext x i
  by_cases s : i ∈ S; exact k h h' d x i s
  by_cases t : i ∈ T; exact (k h' h d.symm x i t).symm
  simp [h.writes _ _ s, h'.writes _ _ t]

instance [Countable I] [Finite A] [Nonempty A] : Countable (Gate I A) := by
  classical
  exact Surjective.countable (f := fun x : Σ T : Finset I, _ => Gate.ofPerm (A := A) x.1 x.2) fun γ =>
    let ⟨T, h⟩ := Gate.exists_finset γ; let ⟨σ, e⟩ := h.exists_perm; ⟨⟨T, σ⟩, e⟩

structure Moves (p : I → I') (T : Set I) (γ : Gate I A) (δ : Gate I' A) : Prop where
  lies : GateOn T γ.1
  writes (x) : ∀ j ∉ p '' T, δ.1 x j = x j
  apply (x) : ∀ i ∈ T, δ.1 x (p i) = γ.1 (x ∘ p) i

theorem exists_moves (g : GateOn T γ.1) (f : T.Finite) (inj : InjOn p T) : ∃ δ, Moves p T γ δ := by
  let w (γ : Gate I A) (x : I' → A) := extend (fun i : T => p i) (γ.1 (x ∘ p) ·) x
  have a γ x : EqOn (w γ x ∘ p) (γ.1 (x ∘ p)) T := fun i m => inj.injective.extend_apply (γ.1 (x ∘ p) ·) x ⟨i, m⟩
  have b γ x j (m : j ∉ p '' T) : w γ x j = x j := extend_apply' _ _ _ fun ⟨i, e⟩ => m ⟨i, i.2, e⟩
  have inv {γ : Gate I A} (g : GateOn T γ.1) x : w γ⁻¹ (w γ x) = x := funext fun j => by
    obtain ⟨i, m, rfl⟩ | m := em (j ∈ p '' T)
    exacts [(a _ _ m).trans ((g.inv.reads (a γ x) m).trans (by simp)), by rw [b _ _ _ m, b _ _ _ m]]
  exact ⟨⟨⟨w γ, w γ⁻¹, inv g, inv (γ := γ⁻¹) g.inv⟩, _, f.image p, b γ, fun e => forall_mem_image.2 <|
    (a ..).trans ((g.reads fun i m => e ⟨i, m, rfl⟩).trans (a ..).symm)⟩, g, b γ, fun x _ m => a γ x m⟩

namespace Moves
variable (h : Moves p T γ δ)
include h

theorem gateOn_image : GateOn (p '' T) δ.1 := ⟨h.writes, fun e => forall_mem_image.2 fun i m => by
  rw [h.apply _ i m, h.apply _ i m]; exact h.lies.reads (fun i m => e ⟨i, m, rfl⟩) m⟩

theorem unique (k : Moves p' T γ δ') (e : EqOn p p' T) : δ = δ' := by
  ext x j
  obtain ⟨i, m, rfl⟩ | m := em (j ∈ p '' T)
  · rw [h.apply _ i m, e m, k.apply _ i m]; exact h.lies.reads e.comp_left m
  · rw [h.writes _ _ m, k.writes _ _ (e.image_eq ▸ m)]

theorem mul (k : Moves p T γ' δ') : Moves p T (γ * γ') (δ * δ') :=
  ⟨h.lies.mul k.lies, fun x j m => (h.writes _ j m).trans (k.writes x j m), fun x i m => (h.apply _ i m).trans (h.lies.reads (k.apply x) m)⟩

theorem comp {I'' : Type} {q : I' → I''} {ε : Gate I'' A} (k : Moves q (p '' T) δ ε) : Moves (q ∘ p) T γ ε :=
  ⟨h.lies, image_comp q p T ▸ k.writes, fun x i m => (k.apply x _ ⟨i, m, rfl⟩).trans (h.apply _ i m)⟩

theorem change (g : GateOn T' γ.1) (inj : InjOn p (T ∪ T')) : Moves p T' γ δ := by
  refine ⟨g, fun x j n => ?_, fun x i m => ?_⟩
  · obtain ⟨i, m, rfl⟩ | m := em (j ∈ p '' T); exacts [(h.apply x i m).trans (g.writes _ _ fun k => n ⟨i, k, rfl⟩), h.writes x j m]
  · by_cases k : i ∈ T; exact h.apply x i k
    rw [h.lies.writes _ _ k, h.writes _ _ fun ⟨j, n, e⟩ => k (inj (.inl n) (.inr m) e ▸ n), comp_apply]

theorem relates (inj : InjOn p T) (s : ↑c.support ⊆ T) (s' : ↑c'.support ⊆ T) (r : Relates γ c c') :
    Relates δ (c.mapDomain p) (c'.mapDomain p) := fun τ => by
  classical
  have a {c : I →₀ ℝ} (s : ↑c.support ⊆ T) : {j | τ ≤ c.mapDomain p j} ∩ p '' T = p '' ({i | τ ≤ c i} ∩ T) := by
    have e i (m : i ∈ T) := Finsupp.mapDomain_apply' T c s inj m
    grind
  have b {c : I →₀ ℝ} (s : ↑c.support ⊆ T) {j} (m : j ∉ p '' T) : c.mapDomain p j = 0 :=
    Finsupp.notMem_support_iff.1 fun k => m (image_mono s (by simpa using Finsupp.mapDomain_support k))
  refine .of_inter (fun x y => ?_) h.gateOn_image fun j m => by simp [b s m, b s' m]
  rw [a s, a s', ← eqOn_comp_right_iff, ← eqOn_comp_right_iff, (r τ).inter h.lies]
  exact forall₂_congr fun i m => by simp [h.apply _ i m.2]

end Moves

def push (p : I → I') (γ : Gate I A) : Gate I' A := Classical.epsilon (Moves p (Gate.exists_finset γ).choose γ)

theorem exists_push (γ : Gate I A) : ∃ S : Finset I, ∀ {p : I → I'} {T}, GateOn T γ.1 → InjOn p (S ∪ T) → Moves p T γ (push p γ) :=
  ⟨_, fun g inj => (Classical.epsilon_spec (exists_moves (Gate.exists_finset γ).choose_spec (by simp) (inj.mono subset_union_left))).change g inj⟩

theorem moves_push (e : I ↪ I') (g : GateOn T γ.1) : Moves e T γ (push e γ) := (exists_push γ).choose_spec g e.injective.injOn

theorem gateOn_univ_of_gate (γ : Gate I A) : GateOn univ γ.1 := γ.2.choose_spec.2.mono (subset_univ _)

def pushHom (e : I ↪ I') : Gate I A →* Gate I' A := .mk' (push e) fun _ _ =>
  (moves_push e (gateOn_univ_of_gate _)).unique ((moves_push e (gateOn_univ_of_gate _)).mul (moves_push e (gateOn_univ_of_gate _))) (eqOn_refl ..)

end GaussianFoundations.Motives.Split
