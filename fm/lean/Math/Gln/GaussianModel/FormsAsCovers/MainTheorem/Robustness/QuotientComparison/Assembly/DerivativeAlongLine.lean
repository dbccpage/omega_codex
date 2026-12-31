import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.DyadicRates
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.HilbertPolynomial
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.Pencil

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Top
open Summit.Fibres Polynomial
variable {P ι : Type} [Grand.Limit.Divisors P] {d C : ℕ} {X₁ : Summit.Model P d} {Y : X₁.Over} {H : (convex P).Convex} {u : Deg H} {χ : Deg H → ℝ}

variable (u χ) in
def IsAffine : Prop := ∀ a, χ (a + u + u) - χ (a + u) = χ (a + u) - χ a

theorem isAffine {R : Type} [Ring R] [RamanujanBound.BigLength R] (h : Fibres.Finer.FibreRefinement.IsLeg X₁ u.1) (E : (Y.all.axes H).Mod R) : IsAffine u E.obj.chi := fun a => by
  obtain ⟨x, y, e, f, no⟩ := Summit.Strong.isPencil_leg (Y := Y) h
  simpa only [e, f] using Far.Line.chi_pair no E a

theorem sq_dvd_log (one : 1 ≤ C) : X ^ 2 ∣ X * (FormsAsCovers.Tests.exists_logPoly (2 * C)).choose - X := by
  have r : AdjoinRoot.root (X ^ 2 : ℝ[X]) ^ 2 = 0 := (map_pow (AdjoinRoot.mk _) X 2).symm.trans AdjoinRoot.mk_self
  have e := (FormsAsCovers.Tests.exists_logPoly (2 * C)).choose_spec _ _ (pow_eq_zero_of_le (by omega) r)
  rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, map_sub, map_mul, aeval_X]
  generalize AdjoinRoot.root (X ^ 2 : ℝ[X]) = x at r e ⊢
  have := (Grand.GradedComplexes.nilLog_spec (u := 1 - x) ⟨2, by simpa using r⟩).2
  rw [e, IsNilpotent.exp_eq_sum (k := 2) (by simp [mul_pow, r])] at this
  simp [Finset.sum_range_succ] at this
  linear_combination -this

theorem IsAffine.derive (h : IsAffine u χ) (one : 1 ≤ C) : derive H C (.X u.1) χ = fun a => χ (a + u) - χ a := by
  obtain ⟨p, e⟩ := sq_dvd_log one
  have step (χ) : translate H (difference H u.1) χ = fun a => χ a - χ (a - u) := funext fun a => by
    simp [Fibres.difference, Fibres.translate, sub_eq_neg_add a u]; rfl
  have first : translate H (difference H u.1) χ = fun a => χ (a + u) - χ a := (step χ).trans (funext fun a => by simpa using (h (a - u)).symm)
  have zero : translate H (difference H u.1) (fun a => χ (a + u) - χ a) = 0 := (step _).trans (funext fun a => sub_eq_zero.2 (by simpa using h (a - u)))
  rw [Fibres.derive, AlgHom.comp_apply, MvPolynomial.aeval_X, eq_add_of_sub_eq e, mul_comm, sq]
  simp only [map_add, map_mul, aeval_X, LinearMap.add_apply, Module.End.mul_apply, first, zero, map_zero, zero_add]

theorem derive_lines [DecidableEq ι] (one : 1 ≤ C) {u : ι → Deg H} (h : ∀ i, IsAffine (u i) χ) (s : Finset ι) :
    derive H C (∏ i ∈ s, .X (u i).1) χ = fun a => ∑ t ∈ s.powerset, (-1) ^ (s.card + t.card) * χ (a + ∑ i ∈ t, u i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s new ih =>
    rw [Finset.prod_insert new, map_mul, Module.End.mul_apply, ih, IsAffine.derive (fun a => ?_) one]
    · refine funext fun a => ?_
      rw [Finset.sum_powerset_insert new, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t m => ?_
      have out := Finset.notMem_of_mem_powerset_of_notMem m new
      rw [Finset.card_insert_of_notMem new, Finset.card_insert_of_notMem out, Finset.sum_insert out, add_assoc a]; ring
    simp only [← Finset.sum_sub_distrib, ← mul_sub, add_right_comm _ (u i) (∑ _ ∈ _, _), h i _]

theorem IsAffine.line (h : IsAffine u χ) (a) (k : ℕ) : χ (a + k • u) = χ a + k * (χ (a + u) - χ a) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih => rw [succ_nsmul', ← add_assoc, ih, h]; push_cast; ring

theorem IsAffine.nsmul (h : IsAffine u χ) (k : ℕ) : IsAffine (k • u) χ := fun a => by rw [add_assoc, ← add_nsmul, h.line, h.line]; push_cast; ring

theorem derive_stretch [DecidableEq ι] (one : 1 ≤ C) {u : ι → Deg H} (h : ∀ i, IsAffine (u i) χ) (k : ℕ) (s : Finset ι) :
    derive H C (∏ i ∈ s, .X (k • u i).1) χ = (k ^ s.card : ℝ) • derive H C (∏ i ∈ s, .X (u i).1) χ := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s new ih =>
    have e : derive H C (.X (k • u i).1) χ = (k : ℝ) • derive H C (.X (u i).1) χ := by
      rw [((h i).nsmul k).derive one, (h i).derive one]; exact funext fun a => sub_eq_of_eq_add' ((h i).line a k)
    rw [Finset.prod_insert new, map_mul, Module.End.mul_apply, ih, LinearMap.map_smul, ← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, e, LinearMap.map_smul,
      ← Module.End.mul_apply, ← map_mul, mul_comm, Finset.prod_insert new, Finset.card_insert_of_notMem new, pow_succ, mul_smul]

end FormsAsCovers.Summit.Robustness.Top
