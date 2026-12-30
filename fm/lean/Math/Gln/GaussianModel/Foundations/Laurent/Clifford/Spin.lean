import Gln.GaussianModel.Foundations.Laurent.Clifford.IrreducibleRepresentations
import Gln.GaussianModel.Foundations.CompactLieGroups.LieAlgebra

namespace GaussianFoundations.Laurent.Clifford
open GaussianFoundations.Lie Module Complex
open scoped Matrix.Norms.L2Operator RealInnerProductSpace Matrix

theorem ladder {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V] {H E F : End ℂ V} {c : ℂ}
    (he : H * E = E * H + E) (hf : H * F = F * H - F) (ef : E * F = H * H - H - c • 1) (fe : F * E = H * H + H - c • 1)
    (irr : ∀ W : Submodule ℂ V, W ≤ W.comap H → W ≤ W.comap E → W ≤ W.comap F → W = ⊥ ∨ W = ⊤) : 4 * c + 1 = finrank ℂ V ^ 2 := by
  classical
  obtain ⟨μ, m, top⟩ := Set.exists_max_image _ re H.finite_hasEigenvalue H.exists_eigenvalue
  obtain ⟨v, hv⟩ := End.HasEigenvalue.exists_hasEigenvector m
  have ev : E v = 0 := by_contra fun n => by
    have := top (μ + 1) (End.hasEigenvalue_of_hasEigenvector ⟨by simpa [hv.apply_eq_smul, add_smul] using congr($he v), n⟩)
    norm_num at this
  obtain ⟨w, rfl, s⟩ : ∃ w : ℕ → V, w 0 = v ∧ ∀ k, F (w k) = w (k + 1) := ⟨fun k => (F ^ k) v, rfl, by simp [pow_succ']⟩
  have h (k : ℕ) : H (w k) = (μ - k) • w k := by
    induction k with
    | zero => simpa using hv.apply_eq_smul
    | succ k i => rw [← s, ← End.mul_apply, hf]; simp [i]; module
  have e (k : ℕ) : E (w (k + 1)) = ((μ - k) * (μ - k - 1) - c) • w k := by rw [← s, ← End.mul_apply, ef]; simp [h]; module
  have ind (n) (z : ∀ k < n, w k ≠ 0) : LinearIndependent ℂ fun k : Fin n => w k :=
    H.eigenvectors_linearIndependent' (fun k : Fin n => μ - k) (fun _ _ => by simp [Fin.ext_iff]) _ fun k => ⟨End.mem_eigenspace_iff.2 (h k), z k k.2⟩
  have ex : ∃ n, w n = 0 := by by_contra! z; simpa using (ind (finrank ℂ V + 1) fun k _ => z k).fintype_card_le_finrank
  obtain ⟨n, z, i⟩ : ∃ n, w n = 0 ∧ LinearIndependent ℂ fun k : Fin n => w k := ⟨_, Nat.find_spec ex, ind _ fun _ => Nat.find_min ex⟩
  let W := Submodule.span ℂ (.range fun k : Fin n => w k)
  have mem (k : ℕ) : w k ∈ W := (lt_or_ge k n).elim (fun l => Submodule.subset_span ⟨⟨k, l⟩, rfl⟩) fun l => by
    simp [Nat.le_induction (P := fun k _ => w k = 0) z (fun k _ i => by simp [← s, i]) k l]
  have inv {A : End ℂ V} (a : ∀ k, A (w k) ∈ W) : W ≤ W.comap A := Submodule.span_le.2 (Set.range_subset_iff.2 fun k => a k)
  have all := (irr W (inv fun k => h k ▸ W.smul_mem _ (mem k)) (inv fun | 0 => by simp [ev] | k + 1 => e k ▸ W.smul_mem _ (mem k))
    (inv fun k => s k ▸ mem _)).resolve_left fun b => hv.2 (by simpa [b] using mem 0)
  rw [finrank_eq_card_basis (.mk i all.ge), Fintype.card_fin]
  rcases n with _ | n
  · exact (hv.2 z).elim
  have a := (smul_eq_zero_iff_left (i.ne_zero (.last n))).1 ((e n).symm.trans (by simp [z]))
  have b : μ * μ + μ - c = 0 := (smul_eq_zero_iff_left hv.2).1 (by simpa [h, ev, sub_smul, add_smul, mul_smul] using congr($fe (w 0)).symm)
  have : 2 * μ = n := mul_left_cancel₀ (Nat.cast_add_one_ne_zero n) (by linear_combination b - a)
  push_cast
  rw [← this]; linear_combination -4 * b

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G] [ConnectedSpace G]

theorem irreducible_diff (ρ : Irrep G) (W : Submodule ℂ (Fin ρ.dim → ℂ)) (h : ∀ X, ∀ v ∈ W, diff ρ.hom X *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  let A : Subalgebra ℂ (Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) :=
    { carrier := {A | ∀ v ∈ W, A *ᵥ v ∈ W}
      mul_mem' := fun a b v m => by simpa using a _ (b v m)
      add_mem' := fun a b v m => by simpa [Matrix.add_mulVec] using add_mem (a v m) (b v m)
      algebraMap_mem' := fun c v m => by simpa [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec] using W.smul_mem c m }
  have m (X : Alg G) : ρ.hom (Exp X) ∈ A :=
    map_Exp ρ.continuous X ▸ NormedSpace.exp_mem (R := ℂ) (s := A) A.toSubmodule.closed_of_finiteDimensional (h X)
  have := eq_top_of_Exp_mem (S := A.toSubmonoid.units.comap ρ.hom.toHomUnits) fun X => ⟨m X, show ρ.hom (Exp X)⁻¹ ∈ A from Exp_neg X ▸ m _⟩
  exact ρ.irreducible W fun g => ((Subgroup.eq_top_iff' _).1 this g).1

theorem casimir_eq (ρ : Irrep G) {X Y Z : Alg G} (x : ⁅Y, Z⁆ = X) (y : ⁅Z, X⁆ = Y) (z : ⁅X, Y⁆ = Z) (s : ∀ W, ∃ a b c : ℝ, W = a • X + b • Y + c • Z) {c : ℂ}
    (h : diff ρ.hom X * diff ρ.hom X + diff ρ.hom Y * diff ρ.hom Y + diff ρ.hom Z * diff ρ.hom Z = -(c • 1)) : 4 * c + 1 = ρ.dim ^ 2 := by
  have := NeZero.of_pos ρ.dim_pos
  obtain ⟨d, e⟩ : ∃ d : Alg G → End ℂ (Fin ρ.dim → ℂ), ∀ X, Matrix.toLinAlgEquiv' (diff ρ.hom X) = d X := ⟨_, fun _ => rfl⟩
  have b {X Y Z : Alg G} (z : ⁅X, Y⁆ = Z) : d X * d Y - d Y * d X = d Z := by simp [← e, ← z, diff_lie ρ.continuous]
  have h : d X * d X + d Y * d Y + d Z * d Z = -(c • 1) := by simpa [e] using congrArg Matrix.toLinAlgEquiv' h
  refine (ladder (H := I • d Z) (E := d X + I • d Y) (F := d X - I • d Y) ?_ ?_ ?_ ?_ fun W p q r => irreducible_diff ρ W fun A v m => ?_).trans (by simp)
  any_goals simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, I_mul_I]
  · linear_combination (norm := module) I • b y + b x
  · linear_combination (norm := module) I • b y - b x
  · linear_combination (norm := module) h - I • b z
  · linear_combination (norm := module) h + I • b z
  obtain ⟨a, b, c, rfl⟩ := s A
  convert add_mem (add_mem (W.smul_mem (c / I) (p m)) (W.smul_mem ((a + b / I) / 2) (q m))) (W.smul_mem ((a - b / I) / 2) (r m)) using 1
  simp only [← e, map_add, map_smul, Matrix.add_mulVec, Matrix.smul_mulVec, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Matrix.toLinAlgEquiv'_apply]
  match_scalars <;> simp <;> grind [I_mul_I]

variable {S : Alg G →ₗ[ℝ] Alg G} (i : ∀ X u : Alg G, S ⁅X, u⁆ = ⁅X, S u⁆) (h : ∀ X v w : Alg G, ⁅X, ⁅v, S w⁆⁆ = ⟪w, X⟫ • v - ⟪v, X⟫ • w)
include i h

omit [ConnectedSpace G] in
theorem proportional (X Y : Alg G) (z : ⁅X, Y⁆ = 0) (n : X ≠ 0) : ∃ c : ℝ, Y = c • X := by
  have := (h X X Y).symm
  rw [← i, z, map_zero, lie_zero, sub_eq_zero] at this
  exact ⟨⟪X, X⟫⁻¹ * ⟪Y, X⟫, by rw [mul_smul, this, inv_smul_smul₀ (inner_self_ne_zero.2 n)]⟩

theorem exists_triple (z : Subgroup.center G = ⊥) :
    ∃ X Y Z : Alg G, ⁅Y, Z⁆ = X ∧ ⁅Z, X⁆ = Y ∧ ⁅X, Y⁆ = Z ∧ ∀ W, S W = ⟪X, W⟫ • X + ⟪Y, W⟫ • Y + ⟪Z, W⟫ • Z := by
  by_cases! a : ∀ v w : Alg G, ⁅v, w⁆ = 0
  · refine ⟨0, 0, 0, a .., a .., a .., fun W => eq_of_Exp_eq fun t => ?_⟩
    simpa [z] using eq_top_of_Exp_mem (S := .centralizer {Exp (t • S W)}) fun X => Subgroup.mem_centralizer_singleton_iff.2 (commute_Exp (a ..))
  obtain ⟨v, w, p, q, o⟩ : ∃ v w : Alg G, v ≠ 0 ∧ w ≠ 0 ∧ ⟪v, w⟫ = 0 :=
    have ⟨v, w, n⟩ := a
    ⟨v, _, fun e => by simp [e] at n, n, by simp [← inner_lie]⟩
  obtain ⟨s, rfl⟩ := S.exists_eq_smul_id_of_forall_notLinearIndependent fun X l =>
    have ⟨c, e⟩ := proportional i h X (S X) (by simp [← i]) (l.ne_zero 0)
    (LinearIndependent.pair_iff' (l.ne_zero 0)).1 l c e.symm
  simp only [LinearMap.smul_apply, End.one_apply, lie_smul] at h ⊢
  have pos : 0 < s := pos_of_mul_pos_left (b := ⟪⁅v, w⁆, ⁅v, w⁆⟫) (by
    rw [inner_lie, ← inner_smul_right, h]; simp [o, inner_smul_right]; positivity) real_inner_self_nonneg
  obtain ⟨X, Y, x, y, o⟩ : ∃ X Y : Alg G, ⟪X, X⟫ = s ∧ ⟪Y, Y⟫ = s ∧ ⟪X, Y⟫ = 0 :=
    ⟨(√s / ‖v‖) • v, (√s / ‖w‖) • w, by simp [norm_smul, p, pos.le], by simp [norm_smul, q, pos.le], by simp [inner_smul_left, inner_smul_right, o]⟩
  have a : ⁅Y, ⁅X, Y⁆⁆ = X := (smul_right_inj pos.ne').1 (by rw [h, y, o]; simp)
  have b : ⁅⁅X, Y⁆, X⁆ = Y := (smul_right_inj pos.ne').1 (by rw [← lie_skew, smul_neg, h, x, real_inner_comm, o]; simp)
  refine ⟨X, Y, _, a, b, rfl, fun W => ?_⟩
  have := h ⁅X, Y⁆ W ⁅X, Y⁆
  rw [← lie_smul, h, lie_sub, lie_smul, lie_smul, b, ← lie_skew ⁅X, Y⁆ Y, inner_lie, a, x, real_inner_comm _ W] at this
  linear_combination (norm := module) -this

end GaussianFoundations.Laurent.Clifford
