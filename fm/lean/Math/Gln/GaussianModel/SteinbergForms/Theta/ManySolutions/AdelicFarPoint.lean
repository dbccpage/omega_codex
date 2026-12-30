import Gln.GaussianModel.SteinbergForms.Theta.ManySolutions.Main
import Gln.GaussianModel.SteinbergForms.Legs.Points.CommonSize

noncomputable section
namespace SteinbergForms.CM
open Abelian Theta Filter
open GaussianFoundations (Lin World)
open Maass (Scale AllFields)
open scoped Classical

variable [Datum]

theorem exists_stabiliser : ∃ O : Submodule ℤ D, O.IsLattice ℚ ∧ ∀ g, ∀ d ∈ O, ∀ a ∈ lattice g, d * a ∈ lattice g := by
  choose N z h using exists_smul_mul_lattice
  obtain ⟨s, e⟩ := (point ∅).finite.fg_top
  refine ⟨.span ℤ ((fun d => N d • d) '' s), ⟨Submodule.fg_span (s.finite_toSet.image _), top_unique (e.ge.trans (Submodule.span_le.2 fun d m => ?_))⟩, fun g d m a i => ?_⟩
  · rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 (z d)), Nat.cast_smul_eq_nsmul]
    exact Submodule.subset_span (Submodule.subset_span (Set.mem_image_of_mem (fun d => N d • d) m))
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨d, -, rfl⟩ := m; exact h d g a i
  | zero => rw [zero_mul]; exact zero_mem _
  | add _ _ _ _ x y => rw [add_mul]; exact add_mem x y
  | smul k _ _ x => rw [smul_mul_assoc]; exact zsmul_mem x k

theorem isGrid_torsion {α : Type} [AddCommGroup α] {q} {a : α → D} (h : IsGrid q (lattice 1) a) (g) : IsGrid q (lattice g) fun i => torsion g (a i) := by
  let f (g : (Full D)ˣ) : D →+ Full D ⧸ integers := (QuotientAddGroup.mk' _).comp ((AddMonoidHom.mulRight g.1).comp (Alg.of FullAdeleRing).toAddMonoidHom)
  have mem (g v) : v ∈ lattice g ↔ f g v = 0 := mem_lattice.trans (QuotientAddGroup.eq_zero_iff _).symm
  have e (b) : f g (torsion g b) = f 1 b := QuotientAddGroup.eq_iff_sub_mem.2 (by simpa using torsion_spec g b)
  have onto (v) : ∃ b, f 1 b = f g v := (exists_torsion 1 _).imp fun _ => QuotientAddGroup.eq_iff_sub_mem.2
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  simp only [mem, map_sub, map_add, map_nsmul] at h₁ h₂ h₃ h₄
  constructor <;> simp only [mem, map_sub, map_add, map_nsmul, e]
  exacts [h₁, h₂, h₃, fun v => let ⟨b, e⟩ := onto v; e ▸ h₄ b]

theorem many_solutions {τ : Scale} {L : Lin} [World L] [GaussianFoundations.Motives.HasReadings L] (W : AllFields τ L) [HasAdic W] {w ϱ : ℝ} (pw : 0 < w) (r : 0 < ϱ) :
    ∃ s > 0, ∀ δ > 0, ∀ q : ℕ, 1 < q → ∀ᶠ k in atTop, ∃ (α : Type) (_ : AddCommGroup α) (_ : Fintype α) (a : α → D) (Y : α → L.Sub Unit),
      IsGrid (q ^ k) (lattice 1) a ∧ Fintype.card α = (q ^ k) ^ (2 * Fintype.card Ix) ∧ Balanced Y ϱ δ ∧ ∀ g B t, 1 ≤ modulus g → 1 ≤ modulus g * .exp t →
        s ≤ ((family W ∅ g B 1 t (w * (q ^ k) ^ 2)).comap fun i => (a i, 1)).count Y := by
  obtain ⟨O, _, stable⟩ := exists_stabiliser
  have pos : 0 < (polarised ∅ 1 1).size := mul_pos (Torus.vol_pos (Polarised.posDef _)) (Finset.prod_pos fun _ _ => Polarised.weight_pos ..)
  refine (Theta.many_solutions W O (mul_pos (pow_pos pw (Fintype.card Ix)) pos) r).imp fun s => .imp_right fun h δ p q o => ?_
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt o).eventually (h δ p q)] with k h
  have : NeZero q := .of_gt o
  obtain ⟨Y, bal, h⟩ := h fun p prime d => Nat.le_of_dvd (NeZero.pos q) (prime.dvd_of_dvd_pow d)
  obtain ⟨a, grid⟩ := exists_grid (lattice 1) ((point ∅).finrank_eq.trans (Fintype.card_fin _).symm) (q ^ k)
  refine ⟨_, _, _, a, Y, grid, by rw [Fintype.card_pi_const, ZMod.card], bal, fun g B t long big => ?_⟩
  let x : Many.Far :=
    { Λ := lattice g, g := √(w * .exp t) • realMat g.1, unit := (g.isUnit.map _).smul (Units.mk0 √(w * .exp t) (by positivity))
      B v := if v = place then B else 1, inv := Pi.isUnit_iff.2 fun v => by split <;> simp
      S := {column}, l := (modulus g)⁻¹ / .exp t, s := 1 / .exp t, pos := by positivity
      le := by grw [← long, inv_one] }
  have pol : x.toPol.pol = w • ((polarised ∅ g B).scale t).pol := by rw [Many.Far.toPol_pol, Many.polar_smul, Real.sq_sqrt (by positivity), mul_smul]; simp
  have weight : x.toPol.weight = ((polarised ∅ g B).scale t).weight := by ext; simp [x, ite_div]
  have frame : x.toPol.frame = ((polarised ∅ g B).scale t).frame := by ext; simp [x, Many.right, axes]
  refine (h x (stable g) ?_ (by change (modulus g)⁻¹ / _ ≤ _; field_simp; exact big) _ (isGrid_torsion grid g)).trans
    (Polarised.solutions_le (z := (polarised ∅ g B).scale t) (w' := w * (q ^ k) ^ 2) (by positivity) (by positivity) rfl ?_ ?_)
  · rw [← size_eq (s := ∅) (g := g) (by simp) B t, Polarised.size, weight, pol, Torus.vol_smul, mul_assoc]; rfl
  · rw [pol, smul_smul, mul_comm, Nat.cast_pow]
  · ext; simp only [Polarised.mem_ideal, weight, frame]

end SteinbergForms.CM
