import Gln.GaussianModel.Varieties.Heart.StabilityCondition.Excess

namespace GaussianVarieties.Heart
open GaussianCohomology Submodule Marked
variable {R V V' W W' N : Type} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W']
  [Fintype N] (ht : N → ℕ) (c : N → W →ₗ[R] V) (c' : N → W' →ₗ[R] V')

def From (k : ℕ) (w : W) : Prop := ∀ j, ht j < k → c j w = 0

def Tri (f : W →ₗ[R] W') (f₀ : V →ₗ[R] V') : Prop := ∀ w i, From ht c (ht i) w → c' i (f w) = f₀ (c i w)

def Leads (A : Submodule R W) (B : N → Submodule R V) : Prop := ∀ w ∈ A, ∀ i, From ht c (ht i) w → c i w ∈ B i

def Fills (A : Submodule R W) (B : N → Submodule R V) : Prop := ∀ (k) (v : N → V), (∀ i, ht i = k → v i ∈ B i) → ∃ w ∈ A, From ht c k w ∧ ∀ i, ht i = k → c i w = v i

variable {ht c c'} {f : W →ₗ[R] W'} {f₀ : V →ₗ[R] V'} {A : Submodule R W} {B : N → Submodule R V}

omit [Fintype N] in
theorem From.mono {k l w} (h : From ht c k w) (le : l ≤ k) : From ht c l w := fun j m => h j (m.trans_le le)

theorem Tri.start (h : Tri ht c c' f f₀) {k w} (z : From ht c k w) : From ht c' k (f w) := fun j l => by rw [h w j (z.mono l.le), z j l, map_zero]

theorem Leads.ker (h : Leads ht c A B) (t : Tri ht c c' f f₀) : Leads ht c (A ⊓ f.ker) (B · ⊓ f₀.ker) :=
  fun w m i z => ⟨h w m.1 i z, (t w i z).symm.trans ((congrArg _ m.2).trans (map_zero _))⟩

theorem Fills.map (h : Fills ht c A B) (t : Tri ht c c' f f₀) : Fills ht c' (A.map f) fun i => (B i).map f₀ := fun k v m => by
  choose! u m e using m
  obtain ⟨w, m, z, s⟩ := h k u m
  exact ⟨_, mem_map_of_mem m, t.start z, fun i l => by rw [t w i (l ▸ z), s i l, e i l]⟩

theorem Leads.rows (h : Leads ht c A B) (ι : Type) : Leads ht (c · |>.compLeft ι) (rows ι A) (rows ι <| B ·) :=
  fun _ m i z k t => h _ (m k t) i fun j l => congrFun (z j l) k

theorem Fills.rows (h : Fills ht c A B) (ι : Type) : Fills ht (c · |>.compLeft ι) (rows ι A) (rows ι <| B ·) := fun k v m => by
  choose w m z e using fun a => h k (v · a) fun i l => m i l a trivial
  exact ⟨w, fun a _ => m a, fun j l => funext (z · j l), fun j l => funext (e · j l)⟩

theorem Leads.map (h : Leads ht c A B) (t : Tri ht c c' f f₀) {D E} (fill : Fills ht c D E) (le : D ≤ A ⊓ f.ker) (ex : ∀ i, B i ⊓ f₀.ker ≤ E i) :
    Leads ht c' (A.map f) fun i => (B i).map f₀ := fun y hy i z => by
  have all (k) (l : k ≤ ht i) : ∃ w ∈ A, From ht c k w ∧ f w = y := by
    induction k with
    | zero => exact hy.imp fun _ h => ⟨h.1, nofun, h.2⟩
    | succ k ih =>
      obtain ⟨w, m, s, rfl⟩ := ih (by omega)
      obtain ⟨u, n, s', e⟩ := fill k (c · w) fun j e => ex j ⟨h w m j (e ▸ s), (t w j (e ▸ s)).symm.trans (z j (by omega))⟩
      exact ⟨w - u, sub_mem m (le n).1, fun j l => (Nat.lt_succ_iff_lt_or_eq.1 l).elim (fun l => by simp [s j l, s' j l]) fun l => by simp [e j l], by simpa using (le n).2⟩
  obtain ⟨w, m, s, rfl⟩ := all _ le_rfl
  exact ⟨_, h w m i s, (t w i s).symm⟩

theorem Leads.le (h : Leads ht c A B) {D E} (fill : Fills ht c D E) (le : D ≤ A) (ex : B ≤ E) (inj : ∀ w, (∀ i, c i w = 0) → w = 0) : A ≤ D := fun y hy => by
  have all (k) : ∃ w ∈ D, From ht c k (y - w) := k.rec ⟨0, zero_mem _, nofun⟩ fun k ⟨w, m, s⟩ => by
    obtain ⟨u, n, s', e⟩ := fill k (c · (y - w)) fun j e => ex j (h _ (sub_mem hy (le m)) j (e ▸ s))
    refine ⟨w + u, add_mem m n, fun j l => ?_⟩
    rw [← sub_sub, map_sub, sub_eq_zero]
    exact (Nat.lt_succ_iff_lt_or_eq.1 l).elim (fun l => by rw [s j l, s' j l]) fun l => (e j l).symm
  obtain ⟨k, l⟩ := Finite.exists_le ht
  obtain ⟨w, m, s⟩ := all (k + 1)
  rwa [sub_eq_zero.1 (inj _ fun i => s i (Nat.lt_succ_of_le (l i)))]

variable (ht B) in
theorem leads_pi : Leads ht .proj (pi .univ B) B := fun _ m i _ => m i trivial

variable (ht B) in
theorem fills_pi : Fills ht .proj (pi .univ B) B := fun k v m =>
  ⟨fun i => if ht i = k then v i else 0, fun i _ => by dsimp only; split <;> simp [*], fun _ l => ite_eq_right l.ne, fun _ l => ite_eq_left l⟩

variable [Norm R] [Neumann R]

theorem Leads.rdim_le_sum_of_leads (h : Leads ht c A B) [FinDim R A] [∀ i, FinDim R (B i)] (inj : ∀ w, (∀ i, c i w = 0) → w = 0) : rdim R A ≤ ∑ i, rdim R (B i) := by
  classical
  have all (s : Finset N) : ∀ A' ≤ A, (∀ w ∈ A', ∀ i ∉ s, c i w = 0) → rdim R A' ≤ ∑ i ∈ s, rdim R (B i) := by
    induction s using Finset.induction_on_min_value ht with
    | empty => exact fun A' _ z => by rw [A'.eq_bot_iff.2 fun w m => inj w (by simpa using z w m)]; simp
    | insert i s n min ih =>
      intro A' l z
      have := finDim_of_le l
      rw [← realModuleDim_inf_ker_add_map (c i), Finset.sum_insert n, add_comm]
      exact add_le_add (realModuleDim_mono (map_le_iff_le_comap.2 fun w m => h w (l m) i fun j _ => z w m j (by grind)))
        (ih _ (inf_le_left.trans l) fun w m j n => (eq_or_ne j i).elim (· ▸ m.2) fun e => z w m.1 j (by simp [e, n]))
  exact all _ A le_rfl (by simp)

theorem Tri.rank_le {f : (N → V) →ₗ[R] N → V'} (t : Tri ht .proj .proj f f₀) (B : N → Submodule R V) [∀ i, FinDim R (B i)] :
    ∑ i, rdim R ((B i).map f₀) ≤ rdim R ((pi .univ B).map f) := by
  have e := realModuleDim_inf_ker_add_map f (pi .univ B)
  simp only [rdim_submodule_pi_eq_sum, ← fun i => realModuleDim_inf_ker_add_map f₀ (B i), Finset.sum_add_distrib] at e
  linarith [(Leads.ker (A := pi .univ B) (B := B) (fun _ m i _ => m i trivial) t).rdim_le_sum_of_leads fun _ => funext]

end GaussianVarieties.Heart
