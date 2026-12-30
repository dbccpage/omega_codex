import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.Families
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.AlgebraicIndependent.Defs

noncomputable section

namespace RamanujanBound.Lift
open Variety TensorProduct
open scoped PowerSeries

variable {k : Type} [Field k] {P : Variety k} {g : P.G} {y : k⟦X⟧ ⊗[k] P.A}

variable (P) in
def special : k⟦X⟧ ⊗[k] P.A →ₐ[k] P.A :=
  Algebra.TensorProduct.productMap ((Algebra.ofId k P.A).comp ⟨PowerSeries.constantCoeff, by simp⟩) (.id k P.A)

@[simp] theorem special_tmul (l : k⟦X⟧) (x : P.A) : special P (l ⊗ₜ x) = l.constantCoeff • x := (Algebra.smul_def ..).symm

@[simp] theorem special_smul (l : k⟦X⟧) (y : k⟦X⟧ ⊗[k] P.A) : special P (l • y) = l.constantCoeff • special P y := by
  induction y <;> simp [smul_tmul', mul_smul, *]

theorem special_surjective : Function.Surjective (special P) := fun x => ⟨1 ⊗ₜ x, by simp⟩

theorem special_mem (h : y ∈ (P.extend k⟦X⟧).deg g) : special P y ∈ P.deg g := by
  obtain ⟨y, rfl⟩ := h
  induction y with
  | tmul l x => simpa using Submodule.smul_mem _ _ x.2
  | add _ _ a b => simpa using add_mem a b

theorem exists_eq_special (y : k⟦X⟧ ⊗[k] P.A) : ∃ z, y = 1 ⊗ₜ special P y + (.X : k⟦X⟧) • z := by
  induction y with
  | tmul l x =>
    refine ⟨(.mk fun p => l.coeff (p + 1)) ⊗ₜ x, ?_⟩
    rw [special_tmul, ← smul_tmul, smul_tmul', ← add_tmul, add_comm, PowerSeries.smul_eq_C_mul 1, mul_one]
    exact congrArg (· ⊗ₜ x) l.eq_X_mul_shift_add_const
  | add y z a b =>
    obtain ⟨⟨u, a⟩, v, b⟩ := And.intro a b
    exact ⟨u + v, (congrArg₂ _ a b).trans (by rw [map_add, tmul_add, smul_add]; abel)⟩

section
variable {Q : Variety k⟦X⟧} {I I' : Ideal Q.A}

def saturate (I : Ideal Q.A) : Ideal Q.A where
  carrier := {y | ∃ e : ℕ, (.X : k⟦X⟧) ^ e • y ∈ I}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨d, a⟩ ⟨e, b⟩ => ⟨d + e, by
    rw [smul_add, pow_add, mul_smul, mul_smul, smul_comm]; exact add_mem (I.smul_of_tower_mem _ a) (I.smul_of_tower_mem _ b)⟩
  smul_mem' c y := .imp fun _ h => smul_comm c (_ : k⟦X⟧) y ▸ I.smul_mem c h

theorem le_saturate : I ≤ saturate I := fun _ h => ⟨0, by simpa⟩
theorem saturate_mono (l : I ≤ I') : saturate I ≤ saturate I' := fun _ => .imp fun _ h => l h

instance [Q.Homog I] : Q.Homog (saturate I) := .of_mod <| Mod.homog_of_proj _ fun g _ => .imp fun _ h =>
  (Q.O.proj g).map_smul .. ▸ Q.O.proj_mem_of_mem (S := I) h g

theorem homog_map (f : Q.A →+* P.A) (mem : ∀ s : Q.Form, ∃ g, f s.val ∈ P.deg g) [Q.Homog I] : P.Homog (I.map f) := .of_mod <|
  P.O.homog_of_le fun _ h => Ideal.map_le_iff_le_comap.2 <| le_of_forms fun s hs => h _ _ (mem s).choose_spec (Ideal.mem_map_of_mem _ hs)

end

variable {I : Ideal (P.extend k⟦X⟧).A}

theorem exists_relation {ι : Type} [Fintype ι] {y : ι → k⟦X⟧ ⊗[k] P.A} (h : Ideal.span (.range y) = saturate I) {c : ι → P.A}
    (e : ∑ i, c i * special P (y i) = 0) : ∃ r : ι → k⟦X⟧ ⊗[k] P.A, ∑ i, r i * y i = 0 ∧ ∀ i, special P (r i) = c i := by
  obtain ⟨z, hz⟩ := exists_eq_special (∑ i, 1 ⊗ₜ c i * y i)
  replace hz : ∑ i, 1 ⊗ₜ c i * y i = (.X : k⟦X⟧) • z := by simpa [e] using hz
  obtain ⟨n, m⟩ := h.le (Ideal.mem_span_range_iff_exists_fun.2 ⟨_, hz⟩)
  obtain ⟨d, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 (h.ge (show z ∈ _ from ⟨n + 1, by rwa [pow_succ, mul_smul]⟩))
  refine ⟨fun i => 1 ⊗ₜ c i - (.X : k⟦X⟧) • d i, ?_, fun i => by simp⟩
  simp only [sub_mul, Finset.sum_sub_distrib, hz, sub_eq_zero, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => (@Algebra.smul_mul_assoc _ _ _ _ (P.extend k⟦X⟧).algebra ..).symm

variable (B : P.Params) (a : B.τ → k⟦X⟧) (J : Ideal P.A)

structure IsArc {ι : Type} (a : ι → k⟦X⟧) : Prop where
  zero (v) : (a v).constantCoeff = 0
  independent : AlgebraicIndependent k a

@[simps] def arcForm (v : B.τ) : (P.extend k⟦X⟧).Form := ⟨B.deg (B.block v), 1 ⊗ₜ B.eqn v - a v ⊗ₜ B.lead (B.block v),
  sub_mem (Submodule.tmul_mem_baseChange_of_mem _ (B.eqn_mem v)) (Submodule.tmul_mem_baseChange_of_mem _ (B.lead_mem _))⟩

abbrev arcIdeal : Ideal (P.extend k⟦X⟧).A := .span (.range fun v => (arcForm B a v).val)

def model : Ideal (P.extend k⟦X⟧).A := saturate (J.map (P.extendMap k⟦X⟧).ring ⊔ arcIdeal B a)

instance [P.Homog J] : (P.extend k⟦X⟧).Homog (model B a J) := by unfold model; infer_instance

instance [(P.extend k⟦X⟧).Homog I] : P.Homog (I.map (special P)) := homog_map (Q := P.extend k⟦X⟧) (special P).toRingHom fun s => ⟨_, special_mem s.mem⟩

abbrev flatLimit : Ideal P.A := (model B a J).map (special P)

variable {B a J}

theorem arcIdeal_le : arcIdeal B a ≤ model B a J := le_sup_right.trans le_saturate
theorem map_le_model : J.map (P.extendMap k⟦X⟧).ring ≤ model B a J := le_sup_left.trans le_saturate
theorem model_mono {J'} (l : J ≤ J') : model B a J ≤ model B a J' := saturate_mono (sup_le_sup_right (Ideal.map_mono l) _)

theorem special_arcForm (h : IsArc a) (v) : special P (arcForm B a v).val = B.eqn v := by simp [h.zero]

theorem special_arcIdeal (h : IsArc a) : (arcIdeal B a).map (special P) = B.ideal := by
  rw [Ideal.map_span, ← Set.range_comp]; exact congrArg (Ideal.span <| .range ·) (funext (special_arcForm h))

theorem ideal_le_flatLimit (h : IsArc a) : B.ideal ≤ flatLimit B a J := (special_arcIdeal h).ge.trans (Ideal.map_mono arcIdeal_le)

theorem le_flatLimit : J ≤ flatLimit B a J := fun x h => by
  exact Ideal.subset_span ⟨_, map_le_model (B := B) (a := a) (Ideal.mem_map_of_mem _ h), (special_tmul 1 x).trans (by simp)⟩

end RamanujanBound.Lift
