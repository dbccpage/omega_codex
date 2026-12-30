import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Converse.Modules
import Gln.GaussianModel.Foundations.Classes.Metric

noncomputable section
namespace GaussianFoundations.Laurent
open Lin.Sub MulOpposite Filter Topology
variable {R : Type} [OpField R] {ι κ : Type}

def Converse.linear (f : Mat ι κ) : (ι → R) →ₗ[Rᵐᵒᵖ] κ → R :=
  { f.app with map_smul' := fun a v => funext (f.app_natural (.mulRight a.unop) v) }

variable (R) in
abbrev lin : Lin where
  M := R
  IsSub {ι} X := ∃ N : Submodule Rᵐᵒᵖ (ι → R), N.FG ∧ N.toAddSubgroup = X
  top := ⟨⊤, have : Module.Finite Rᵐᵒᵖ R := .equiv (opLinearEquiv Rᵐᵒᵖ (M := R)).symm; Module.Finite.fg_top, rfl⟩
  inf := by rintro ι _ _ _ ⟨N, h, rfl⟩ ⟨N', k, rfl⟩; exact ⟨_, Converse.fg_inf_comap h k .id, rfl⟩
  map := by rintro ι κ _ _ f _ ⟨N, h, rfl⟩; exact ⟨_, h.map (Converse.linear f), rfl⟩
  comap := by
    rintro ι κ _ _ f _ ⟨N, h, rfl⟩
    have : Module.Finite Rᵐᵒᵖ R := .equiv (opLinearEquiv Rᵐᵒᵖ (M := R)).symm
    exact ⟨N.comap (Converse.linear f), by simpa using Converse.fg_inf_comap Module.Finite.fg_top h (Converse.linear f), rfl⟩

namespace Converse
variable {X Y : (lin R).Sub ι} {u v w : ι → R}

theorem mul_mem (h : v ∈ X) (a : R) : (fun i => v i * a) ∈ X := by obtain ⟨_, N, _, rfl⟩ := X; exact N.smul_mem (op a) h

def mod (X : (lin R).Sub ι) : Submodule Rᵐᵒᵖ (ι → R) := { X.group with smul_mem' := fun a _ h => mul_mem h a.unop }

@[simp] theorem mem_mod : v ∈ mod X ↔ v ∈ X := .rfl
theorem fg_mod (X : (lin R).Sub ι) : (mod X).FG := by
  obtain ⟨N, h, e⟩ := X.isSub; rwa [← Submodule.toAddSubgroup_injective (a₂ := mod X) e]

def line (v : ι → R) : (lin R).Sub ι := ⟨_, _, Submodule.fg_span_singleton v, rfl⟩

theorem mem_line : w ∈ line v ↔ ∃ a, ∀ i, v i * a = w i := Submodule.mem_span_singleton.trans (by simp [funext_iff])
@[simp] theorem self_mem_line : v ∈ line v := mem_line.2 ⟨1, by simp⟩
@[simp] theorem line_le : line v ≤ X ↔ v ∈ X := Submodule.span_singleton_le_iff_mem v (mod X)

theorem dim_line (v : Unit → R) : dim (mod (line v)) = ‖v ()‖ := by
  rw [show dim (mod (line v)) = lead (mod (line v)) (.proj ()) by simp [dim, coords, Subsingleton.elim (Fintype.ofFinite Unit) inferInstance]]
  refine (lead_le.2 fun w m => ?_).antisymm (le_lead (v := v) (.proj ()) (mem_mod.2 (self_mem_line (v := v))))
  obtain ⟨a, e⟩ := mem_line.1 m
  simpa [← e] using rank_mul_le_left _ a

open Classical in
instance : Ranked (lin R) where
  rank {ι} X := if _ : Finite ι then dim (mod X) else 0
  rank_top := by
    rw [show (⊤ : (lin R).Sub Unit) = line 1 from (top_unique fun v _ => mem_line.2 ⟨v (), by simp⟩).symm]
    simp [dim_line, Finite.of_fintype Unit]
  rank_exact {_ _ i k} f X := by simp only [i, k, dite_true]; exact dim_exact (fg_mod X) (linear f)
  rank_strictMono {_ i} X Y l := by simp only [i, dite_true]; exact dim_lt (fg_mod X) (fg_mod Y) (lt_of_le_not_ge l.le l.not_ge)

variable [Finite ι]

theorem rk_eq_dim (X : (lin R).Sub ι) : rk X = dim (mod X) := dite_eq_left_of_eq_true (eq_true ‹_›)
@[simp] theorem rk_line (v : Unit → R) : rk (line v) = ‖v ()‖ := (rk_eq_dim _).trans (dim_line v)

theorem continuous_line : Continuous (line : (ι → R) → _) := by
  have := Fintype.ofFinite ι
  have k (v w : ι → R) : exc (line v) (line w) ≤ Nat.card ι * dist v w := by
    have l : line v ≤ line (v - w) ⊔ line w := line_le.2 (mem_sup.2 ⟨v - w, by simp, w, by simp⟩)
    grw [l, excess_sup_le₂, excess_self₃, add_zero, excess_le_rk₂, rk_eq_dim]
    refine dim_le fun u m i => ?_
    obtain ⟨a, e⟩ := mem_line.1 m
    grw [← e, rank_mul_le_left, norm_le_pi_norm (v - w), dist_eq_norm]
  refine (LipschitzWith.of_dist_le_mul (K := 2 * Nat.card ι) fun v w => ?_).continuous
  rw [dist_eq_excess_add_excess]; push_cast; linarith [k v w, dist_comm w v ▸ k w v]

theorem eq_sup_line [Fintype ι] [DecidableEq ι] {p : Module.End Rᵐᵒᵖ (ι → R)} (h : LinearMap.IsProj (mod X) p) :
    X = Finset.univ.sup fun i => line (p (Pi.single i 1)) := by
  refine le_antisymm (fun v m => mem_finsetSup.2 ⟨fun i => p (op (v i) • Pi.single i 1), fun i => ?_, ?_⟩) (Finset.sup_le fun _ _ => line_le.2 (h.map_mem _))
  · exact mem_line.2 ⟨v i, by simp⟩
  · simpa [← map_sum, ← Pi.single_smul, Finset.univ_sum_single] using h.map_id v m

theorem exists_lines (X : (lin R).Sub ι) : ∃ (s : Finset ι) (v : ι → ι → R), s.sup (fun i => line (v i)) = X := by
  have := Fintype.ofFinite ι
  classical exact let ⟨_, h⟩ := exists_proj (fg_mod X); ⟨_, _, (eq_sup_line h).symm⟩

theorem norm_le_excess (f : Module.End Rᵐᵒᵖ (ι → R)) (k : ∀ w ∈ Y, f w = 0) (m : v ∈ X) (i) : ‖f v i‖ ≤ exc X Y := by
  rw [excess_eq_rank_sub_rank_inf₂, le_sub_iff_add_le, rk_eq_dim, rk_eq_dim]
  exact norm_le_dim (fg_mod X) (N := mod (X ⊓ Y)) (fun _ h => h.1) (φ := .proj i ∘ₗ f) (fun w h => congrFun (k w h.2) i) m

theorem exists_near {p : Module.End Rᵐᵒᵖ (ι → R)} (h : LinearMap.IsProj (mod X) p) (Y : (lin R).Sub ι) :
    ∃ q : Module.End Rᵐᵒᵖ (ι → R), LinearMap.IsProj (mod Y) q ∧ ∀ v i, dist (p v i) (q v i) ≤ dist X Y := by
  obtain ⟨q, k⟩ := exists_proj (fg_mod Y)
  refine ⟨q * (p + (1 - p) * q), ⟨fun _ => k.map_mem _, fun v m => by simp [k.map_id v m]⟩, fun v i => ?_⟩
  refine le_of_eq_of_le ?_ (norm_sub_le_of_le (norm_le_excess (1 - q) (fun w m => by simp [k.map_id w m]) (h.map_mem v) i)
    (norm_le_excess (q * (1 - p)) (fun w m => by simp [h.map_id w m]) (k.map_mem v) i))
  simp [dist_eq_norm, sub_sub]

instance : Complete (lin R) := by
  classical
  refine ⟨fun {ι} _ => Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2) ^ n) (by simp) fun X c => ?_⟩
  have := Fintype.ofFinite ι
  choose! f h d using fun n p h => exists_near (X := X n) (p := p) h (X (n + 1))
  obtain ⟨q, k⟩ := exists_proj (fg_mod (X 0))
  let p : ℕ → Module.End Rᵐᵒᵖ (ι → R) := Nat.rec q f
  have e n : LinearMap.IsProj (mod (X n)) (p n) := by induction n with | zero => exact k | succ n k => exact h n _ k
  choose w l using fun v i => cauchySeq_tendsto_of_complete <| cauchySeq_of_dist_le_of_summable (f := fun n => p n v i) _
    (fun n => (d n _ (e n) v i).trans (c n _ _ le_rfl n.le_succ).le) summable_geometric_two
  exact ⟨_, (Tendsto.finset_sup_nhds_apply fun i _ => (continuous_line.tendsto _).comp (tendsto_pi_nhds.2 (l (Pi.single i 1)))).congr
    fun n => (eq_sup_line (e n)).symm⟩

end Converse
end GaussianFoundations.Laurent
