import Gln.GaussianModel.SteinbergForms.Lifting.Koszul.ApproximateExactness
import Gln.GaussianModel.SteinbergForms.Lifting.Koszul.FreeModules
import Mathlib.Data.Fin.Tuple.NatAntidiagonal

universe u v

noncomputable section

namespace SteinbergForms.Lifting.Degrees.Grid
open CategoryTheory Limits RamanujanBound Finset

variable (κ : Type) [Fintype κ] [DecidableEq κ] (n H : ℕ)

def count : ℕ := #(Fintype.piFinset fun _ : κ => Nat.antidiagonalTuple n H) + 2

theorem two_le_count : 2 ≤ count κ n H := Nat.le_add_left ..

instance : NeZero (count κ n H) := ⟨Nat.succ_ne_zero _⟩

variable [NeZero n]

theorem exists_exps : ∃ f : Fin (count κ n H) → κ → Fin n → ℕ, Set.range f = {e | deg e = fun _ => H} := by
  let S := Fintype.piFinset fun _ : κ => Nat.antidiagonalTuple n H
  have m (e) : e ∈ S ↔ deg e = fun _ => H := by simp [S, Nat.mem_antidiagonalTuple, funext_iff, deg_apply]
  have : Nonempty S := ⟨fun _ => Pi.single 0 H, (m _).2 (by ext; simp [deg_apply])⟩
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := S) (β := Fin (count κ n H)) (by rw [Fintype.card_coe, Fintype.card_fin]; exact Nat.le_add_right ..)
  exact ⟨Subtype.val ∘ Function.invFun f, by rw [(Function.invFun_surjective f.injective).range_comp, Subtype.range_val_subtype]; simp only [m]⟩

def exps : Fin (count κ n H) → κ → Fin n → ℕ := (exists_exps κ n H).choose

theorem deg_exps (i) : deg (exps κ n H i) = fun _ => H := (exists_exps κ n H).choose_spec.le ⟨i, rfl⟩

attribute [irreducible] count

variable {κ n} {B J Γ : Type} [Ring B] [Algebra ℚ B] {A : Degrees B J} (g : A.Grid κ n) {C : Type*} [Category* C] [Abelian C]

def net (i : Fin (count κ n H)) : B := g.mono (exps κ n H i)

theorem net_mem (a i) : g.net H i ∈ A.hom a (g.add a fun _ => H) := deg_exps κ n H i ▸ g.mono_mem a _

theorem exists_net {e} (h : deg e = fun _ => H) : ∃ i, g.net H i = g.mono e := ((exists_exps κ n H).choose_spec.ge h).imp fun _ => congrArg g.mono

abbrev level (a : J) (l : ℕ) : J := g.add a fun _ => H * l

theorem isNet_net (a l) : g.IsNet H (fun j => g.level H a (l + j)) (g.net H) :=
  g.isNet_of_pure a (g.net_mem H a) (fun _ _ => g.mono_comm ..) (fun _ => g.exists_net H (by ext; simp [deg_apply])) fun _ => rfl

omit [Fintype κ] [NeZero n] in
theorem level_mem {a b d l s} (m : s ∈ A.hom a (g.level H b d)) : s ∈ A.hom (g.level H a l) (g.level H b (l + d)) :=
  g.shift m (funext fun _ => (mul_add ..).symm)

def eval : MvPolynomial (Fin (count κ n H)) ℚ →ₐ[ℚ] B :=
  (Subalgebra.center ℚ B).val.comp (MvPolynomial.aeval fun i => ⟨g.net H i, Subalgebra.mem_center_iff.2 fun s => (g.mono_comm _ s).symm⟩)

@[simp] theorem eval_X (i) : g.eval H (.X i) = g.net H i := by simp [eval]

theorem eval_comm (p s) : Commute (g.eval H p) s := (Subalgebra.mem_center_iff.1 (Subtype.property _) s).symm

theorem eval_hom (a) {k l p} (m : p ∈ (poly _).hom k l) : g.eval H p ∈ A.hom (g.level H a k) (g.level H a l) := by
  replace m := Forms.hom_cases m
  obtain rfl | ⟨d, rfl, h⟩ := m; · simp
  apply level_mem
  dsimp only at h
  rw [← MvPolynomial.homogeneousSubmodule_one_pow] at h
  induction h using Submodule.pow_induction_on_left' with
  | algebraMap c => rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, show g.level H a 0 = a from g.add_zero a]; exact Submodule.smul_mem _ c (A.one_mem a)
  | add _ _ _ _ _ h k => simpa using add_mem h k
  | mem_mul x m l _ _ h =>
    rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X] at m
    rw [map_mul]
    exact A.mul_mem (Submodule.span_le (p := (A.hom _ _).comap (g.eval H).toLinearMap).2
      (Set.range_subset_iff.2 fun i => by simpa using g.shift (e := fun _ => H * l) (f := fun _ => H * l.succ) (g.net_mem H a i) rfl) m) h

abbrev ray (N : A.Mod C) (a : J) : (poly (count κ n H)).Mod C := N.comap _ (g.eval H).toRingHom (g.level H a) (g.eval_hom H a)

abbrev rays (N : A.Mod C) : A.Mod ((poly (count κ n H)).Mod C) :=
  .ofPartial (g.ray H N) (fun a b s h => ⟨fun _ => N.act _ _ s, fun m =>
      N.act_comm (g.eval_comm H _ s) (g.eval_hom H a m) (g.hom_le _ h) (g.hom_le _ h) (g.eval_hom H b m)⟩) (fun _ => Mod.hom_ext fun _ => N.act_one _)
    (fun h k => Mod.hom_ext fun _ => N.act_add (g.hom_le _ h) (g.hom_le _ k)) fun h k => Mod.hom_ext fun _ => N.act_mul (g.hom_le _ h) (g.hom_le _ k)

theorem rays_act (N : A.Mod C) {a b s} (h : s ∈ A.hom a b) (l) : ((g.rays H N).act a b s).app l = N.act _ _ s := by simp [h]

theorem homology_ray [SemiLength C] (N : A.Mod C) (a l) : (g.ray H N a).homology l .X = N.homology (fun j => g.level H a (l j)) (g.net H) :=
  congrArg (N.homology fun j => g.level H a (l j)) (funext (g.eval_X H))

variable (κ n) in
theorem defect_ray (w : ℕ) : ∃ W : ℕ, ∀ {B J : Type} [Ring B] [Algebra ℚ B] {A : Degrees B J} (g : A.Grid κ n) {C : Type u} [Category.{v} C] [Abelian C]
    [SemiLength C] (N : A.Mod C) (a), poly.defect w (g.ray H N a) ≤ W * g.defect W N a := by
  obtain ⟨V, k⟩ := homology_le.{u, v} κ n (count κ n H) H
  by_contra! h
  choose B J _ _ A g C _ _ _ N a h using h
  obtain ⟨p, q⟩ := Nets.regular_of_lt (A := fun i => (g i).nets) (N := fun i => (N i).comap _ (.id _) ((g i).add (a i)) fun h => ((g i).nets_hom _ h).1) h
  refine q (.sum fun l _ => .of_le (.mul (.sum fun j _ => .sum fun d _ => .sum fun k _ => ?_) _) (fun _ => Mod.homology_nonneg _ (poly.isChain _ l))
    fun i => (homology_ray ..).trans_le (k (g i) (N i) ((g i).isNet_net H (a i) l)))
  simp only [add_add, ← add_assoc]; exact p _ k

def Generates (c : Γ → J) : Prop := ∀ α β d k, (∀ k, H ≤ d k) → ∀ s ∈ A.hom (c α) (g.add (c β) (d + Pi.single k 1)),
  ∃ t : Fin n → B, (∀ i, t i ∈ A.hom (c α) (g.add (c β) d)) ∧ s = ∑ i, g.x k i * t i

variable {g H} {c : Γ → J} (h : g.Generates H c)

omit [NeZero n] in
include h in
theorem Generates.mem {α β f} (l : ∀ k, H ≤ f k) (d) : ∀ S : AddSubmonoid B, (∀ e, deg e = d → ∀ t ∈ A.hom (c α) (g.add (c β) f), g.mono e * t ∈ S) →
    ∀ s ∈ A.hom (c α) (g.add (c β) (f + d)), s ∈ S := by
  induction d using degree_induction with
  | zero => exact fun S k => by simpa using k 0
  | step d k ih =>
    intro S p s m
    obtain ⟨t, q, rfl⟩ := h α β (f + d) k (fun k => le_add_right (l k)) s (by rwa [add_assoc])
    exact sum_mem fun i _ => ih (S.comap (AddMonoidHom.mulLeft (g.x k i)))
      (fun e z => by
        have := p (Pi.single k (Pi.single i 1) + e) (by rw [map_add, z, deg_single, add_comm])
        rw [mono_add, mono_single] at this; simpa [mul_assoc]) _ (q i)

abbrev Generates.levels : Levels Γ (count κ n H) where
  B := B
  sec α β d := A.hom (c α) (g.level H (c β) d)
  one_mem γ := by rw [show g.level H (c γ) 0 = _ from g.add_zero _]; exact A.one_mem _
  mul_mem p q := by rw [add_comm]; exact A.mul_mem (g.level_mem H p) q
  x := g.net H
  x_mem γ i := by simpa [level] using g.net_mem H (c γ) i
  x_comm _ := g.mono_comm _
  generates {α β d} l := h.mem (f := fun _ => H * d) (fun _ => Nat.le_mul_of_pos_right _ l) (fun _ => H)
    (linearCombinations₂ _ _).toAddSubmonoid
    fun _ e t m => (g.exists_net H e).elim fun i e => ⟨Pi.single i t, fun j => by by_cases z : j = i <;> simp [z, m], by simp [Pi.single_apply, e]⟩

abbrev Generates.mod (N : A.Mod C) : h.levels.Mod C := N.comap _ (.id B) (fun p => g.level H (c p.1) p.2) <| by
  rintro ⟨α, a⟩ ⟨β, b⟩ s m
  obtain rfl | ⟨d, rfl, k⟩ := Levels.hom_cases m
  exacts [zero_mem _, g.level_mem H k]

theorem Generates.ray (N : A.Mod C) (γ) : h.levels.ray (h.mod N) γ = g.ray H N (c γ) := rfl

theorem Generates.sec_zero (α β) : h.levels.sec α β 0 = A.hom (c α) (c β) := congrArg _ (g.add_zero _)

theorem Generates.isNet {m r} {γ : ℕ → Γ} {y : Fin r → B} (p : g.IsNet m (fun j => c (γ j)) y) (l : n * m < H) : h.levels.IsNet γ y := by
  refine ⟨fun k l => (h.sec_zero ..).ge (p.mem k l), p.comm, fun i => ?_⟩
  obtain ⟨t, f, e⟩ := exists_pure (m := m) (e := exps κ n H i) (by simp [deg_exps, l])
  obtain ⟨s, u, v, w⟩ := p.generates t
  refine ⟨fun k => s k * g.mono f, ?_, fun k l => (v k l).mul_left (g.mono_comm ..), fun k j l => A.mul_mem (g.shift (w k j l) ?_) (g.mono_mem _ f)⟩
  · simp only [← mul_assoc, ← sum_mul, ← u]; rw [pure, ← mono_add, add_comm, ← e]; rfl
  · rw [mul_one, ← deg_exps κ n H i, e, map_add]; ext; simp [deg_apply]

end Degrees.Grid

namespace Nets
open Degrees Grid
variable {κ Γ : Type} [Fintype κ] [DecidableEq κ] {n H : ℕ} (A : Nets κ n)

omit [Fintype κ] in
theorem grid_generates {c : Γ → κ → ℕ} (h : ∀ γ k, c γ k + n < H) : A.grid.Generates H c := fun α β d k l s m => by
  have e : c α + (c β + d - c α) = c β + d := funext fun k => by have := h α k; have := l k; simp; omega
  dsimp only at m ⊢
  rw [A.hom_eq (d := c β + d - c α + Pi.single k 1) (by rw [← add_assoc, e, add_assoc])] at m
  rw [A.hom_eq e]
  exact A.generates k (fun k => by have := h α k; have := l k; simp; omega) s m

end SteinbergForms.Lifting.Nets
