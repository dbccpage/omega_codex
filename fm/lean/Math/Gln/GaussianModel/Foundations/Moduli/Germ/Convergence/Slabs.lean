import Gln.GaussianModel.Foundations.Moduli.Germ.Defs
import Gln.GaussianModel.Foundations.Moduli.Tripod.Basic

noncomputable section
namespace GaussianFoundations.Moduli.Germ
open Lin.Sub Filter Topology Set
variable {α β γ : Type} {ε r r' q : ℝ}

namespace Slabs
variable (V V' : Slabs α)

@[simps toCuts ρ x y u s] def map (f : α → β) (r : ℝ) : Slabs β := ⟨V.toCuts, r * V.ρ, fun a => f (V.x a), fun a => f (V.y a), fun a => f (V.u a), fun a => f (V.s a)⟩

def All (P : α → Prop) : Prop := ∀ a, P (V.x a) ∧ P (V.y a) ∧ P (V.u a) ∧ P (V.s a)

theorem map_map (f : α → β) (g : β → γ) : (V.map f r).map g r' = V.map (fun X => g (f X)) (r' * r) := by simp [map, mul_assoc]

theorem unit_map (f : α → β) : (V.map f r).unit = r * V.unit := by simp only [unit, map]; ring

variable {V} in
theorem All.map_congr {P} {f g : α → β} (h : V.All P) (e : ∀ X, P X → f X = g X) (e' : r = r') : V.map f r = V.map g r' := by
  simp only [All, forall_and] at h; simp [map, e, e', h]

variable {V} in
theorem All.imp {P Q : α → Prop} (h : V.All P) (l : ∀ X, P X → Q X) : V.All Q := fun a => ⟨l _ (h a).1, l _ (h a).2.1, l _ (h a).2.2.1, l _ (h a).2.2.2⟩

variable {V} in
theorem All.map {P Q} {f : α → β} (h : V.All P) (l : ∀ X, P X → Q (f X)) : (V.map f r).All Q := h.imp l

end Slabs

variable [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]

structure Scales (j : α → β) (r : ℝ) : Prop where
  pos : 0 < r
  inf (X Y) : j (X ⊓ Y) = j X ⊓ j Y
  rk_eq (X) : rk (j X) = r * rk X

namespace Scales
variable {j : α → β} (h : Scales j r) {V V' : Slabs α}
include h

theorem mono : Monotone j := fun X Y l => by rw [← inf_eq_left, ← h.inf, inf_eq_left.2 l]
theorem bot : j ⊥ = ⊥ := by simpa using h.rk_eq ⊥

theorem sup (X Y) : j (X ⊔ Y) = j X ⊔ j Y := .symm <| eq_of_le_of_rk_le (h.mono.le_map_sup X Y) <| by
  have := rk_sup_add_inf (j X) (j Y)
  simp only [← h.inf, h.rk_eq] at this ⊢
  linear_combination r * rk_sup_add_inf X Y - this

theorem excess_eq_mul (X Y) : exc (j X) (j Y) = r * exc X Y := by simp [exc, ← h.sup, h.rk_eq, mul_sub]

theorem continuous : Continuous j := (LipschitzWith.of_dist_le' (K := r) fun X Y => by simp [dist_eq_excess_add_excess, h.excess_eq_mul, mul_add]).continuous

theorem induce (i Y) : (V.map j q).induce i (j Y) = j (V.induce i Y) := by simp [Slabs.induce, Slabs.zero, h.inf, h.sup]
theorem A (i) : (V.map j q).A i = fun t => j (V.A i t) := funext fun _ => h.induce ..
theorem X (i) : (V.map j q).X i = fun t => j (V.X i t) := funext fun _ => h.induce ..
theorem M (i) : (V.map j q).M i = fun t => j (V.M i t) := funext fun _ => h.induce ..

theorem near : (V.map j r).Near ε ↔ V.Near ε := by
  have z i : (V.map j r).zero i = j (V.zero i) := rfl
  simp only [Slabs.Near, h.A, h.X, h.M, z, ← h.inf, h.excess_eq_mul, ← Finset.mul_sum, Slabs.unit_map, mul_div_mul_left _ _ h.pos.ne', Slabs.map_toCuts]

variable [CompleteSpace α] [CompleteSpace β]

theorem plus (y z : ℝ → α) (t) : Germ.plus (fun a => j (y a)) (fun a => j (z a)) t = j (Germ.plus y z t) := by
  simp only [Germ.plus, Tripod.map_lub h.continuous h.bot h.sup, h.inf]

theorem isGraph {G} {q q' : ℝ} (g : V.IsGraph V' ε G) (e : q * q' = r) : (V.map j q).IsGraph (V'.map j q') ε fun c i k => j (G c i k) := by
  have (Y Z : ℕ → ℕ → α) : (V.map j q).excess (V'.map j q') (fun i k => j (Y i k)) (fun i k => j (Z i k)) = V.excess V' Y Z := by
    have z (V : Slabs α) q i : (V.map j q).zero i = j (V.zero i) := rfl
    simp only [Slabs.excess, z, ← h.sup, h.excess_eq_mul, ← Finset.mul_sum, Slabs.unit_map, mul_mul_mul_comm q _ q', e, mul_div_mul_left _ _ h.pos.ne',
      Slabs.map_toCuts]
  have b : (⊥ : ℕ → ℕ → β) = fun i k => j ((⊥ : ℕ → ℕ → α) i k) := by ext; simp [h.bot]
  refine ⟨fun _ _ l i k => h.mono (g.1 l i k), ?_⟩
  simpa only [h.A, h.X, h.M, h.plus, ← h.inf, b, this] using g.2

end Scales

variable {Ω : Lin} {ι κ : Type} [Finite ι] [Finite κ] {m n : ℕ}

theorem scales_left [Ranked Ω] [Nonempty κ] : Scales (fun X : Ω.Sub ι => X.left κ) (Nat.card κ) :=
  ⟨Nat.cast_pos.2 Nat.card_pos, fun _ _ => left_inf .., fun _ => rk_left _⟩

theorem scales_right [Ranked Ω] [Nonempty κ] : Scales (fun X : Ω.Sub ι => X.right κ) (Nat.card κ) :=
  ⟨Nat.cast_pos.2 Nat.card_pos, fun _ _ => right_inf .., fun _ => rk_right _⟩

def blocks (m n : ℕ) (Y : ℕ → ℕ → Ω.Sub (ι × κ)) : Ω.Sub ((Fin m × ι) × Fin n × κ) :=
  (Lin.Sub.pi fun p : Fin m × Fin n => Y p.1 p.2).reindex (.prodProdProdComm ..)

section
variable (Y Z : ℕ → ℕ → Ω.Sub (ι × κ))

theorem blocks_inf : blocks m n Y ⊓ blocks m n Z = blocks m n fun i k => Y i k ⊓ Z i k := by simp only [blocks, pi_inf, reindex_inf]
theorem blocks_sup : blocks m n Y ⊔ blocks m n Z = blocks m n fun i k => Y i k ⊔ Z i k := by simp only [blocks, pi_sup, reindex_sup]
theorem blocks_bot : blocks m n (⊥ : ℕ → ℕ → Ω.Sub (ι × κ)) = ⊥ := by simp [blocks]

theorem left_eq_blocks (X : ℕ → Ω.Sub ι) : (Lin.Sub.pi fun i : Fin m => X i).left (Fin n × κ) = blocks m n fun i _ => (X i).left κ := by
  ext; simp only [blocks, mem_left, Lin.Sub.mem_pi, mem_reindex, Prod.forall, Equiv.prodProdProdComm_apply]; tauto

theorem right_eq_blocks (X : ℕ → Ω.Sub κ) : (Lin.Sub.pi fun i : Fin n => X i).right (Fin m × ι) = blocks m n fun _ k => (X k).right ι := by
  ext; simp only [blocks, mem_right, Lin.Sub.mem_pi, mem_reindex, Prod.forall, Equiv.prodProdProdComm_apply]; tauto

variable [Ranked Ω]

theorem excess_blocks : exc (blocks m n Y) (blocks m n Z) = ∑ i ∈ .range m, ∑ k ∈ .range n, exc (Y i k) (Z i k) := by
  simp [blocks, Fintype.sum_prod_type, Finset.sum_range]

theorem total_eq_blocks [Complete Ω] (y : ℕ → ℝ → Ω.Sub ι) (z : ℕ → ℝ → Ω.Sub κ) (t) :
    total (fun a => .pi fun i : Fin m => y i a) (fun a => .pi fun i : Fin n => z i a) t =
      blocks m n fun i k => plus (fun a => (y i a).left κ) (fun a => (z k a).right ι) t := by
  refine tendsto_nhds_unique (Flag.tendsto_lub _) ((((Lin.Sub.continuous_reindex _).tendsto _).comp (tendsto_piSub fun _ => Flag.tendsto_lub _)).congr fun s => ?_)
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sup_cons, ← ih, tens, left_eq_blocks (y · _), right_eq_blocks (z · _), blocks_inf]; simp [blocks, pi_sup, reindex_sup]

end

namespace Slabs

def rough (V : Slabs (Ω.Sub ι)) : Rough Ω (Fin V.n × ι) :=
  ⟨.pi fun i => V.zero i, V.unit, fun t => .pi fun i => V.A i t, fun t => .pi fun i => V.X i t, fun t => .pi fun i => V.M i t⟩

variable [Tensor Ω] {V : Slabs (Ω.Sub ι)} {V' : Slabs (Ω.Sub κ)}

theorem Near.rough (h : V.Near ε) (v : V.rough.Valid) : V.rough.Near ε := ⟨v, by simpa only [Near, Slabs.rough, ← pi_inf, excess_pi₂, Finset.sum_range] using h⟩

theorem IsGraph.rough [Complete Ω] {G} (g : (V.map (·.left κ) 1).IsGraph (V'.map (·.right ι) 1) ε G) :
    Rough.IsGraph ε V.rough V'.rough fun c => blocks _ _ (G c) := by
  have (Y Z : ℕ → ℕ → Ω.Sub (ι × κ)) : exc (blocks V.n V'.n Y) (blocks _ _ Z ⊔ (V.rough.zero.left _ ⊔ V'.rough.zero.right _)) / (V.rough.unit * V'.rough.unit) =
      (V.map (·.left κ) 1).excess (V'.map (·.right ι) 1) Y Z := by
    simp only [Slabs.rough, left_eq_blocks, right_eq_blocks, blocks_sup, excess_blocks, excess, unit_map, one_mul]; rfl
  have l i Y : (V.induce i Y).left κ = (V.map (·.left κ) 1).induce i (Y.left κ) := by simp [induce, zero, left_inf, left_sup]
  have r i Y : (V'.induce i Y).right ι = (V'.map (·.right ι) 1).induce i (Y.right ι) := by simp [induce, zero, right_inf, right_sup]
  refine ⟨fun _ _ l => reindex_mono (Lin.Sub.pi_mono fun _ => g.1 l _ _), fun t m c k => ?_⟩
  beta_reduce
  rw [show total V.rough.A V'.rough.A t = _ from total_eq_blocks V.A V'.A t, show total V.rough.x V'.rough.x t = _ from total_eq_blocks V.X V'.X t,
    show total V.rough.m V'.rough.m t = _ from total_eq_blocks V.M V'.M t, ← blocks_bot, blocks_inf, this, this, this]
  simp only [A, X, M, l, r]
  exact g.2 t m c k

end Slabs
end GaussianFoundations.Moduli.Germ
