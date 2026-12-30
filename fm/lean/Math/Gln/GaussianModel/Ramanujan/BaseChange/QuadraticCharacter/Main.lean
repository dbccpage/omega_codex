import Gln.GaussianModel.Ramanujan.BaseChange.QuadraticCharacter.IdeleCharacter
import Gln.GaussianModel.Ramanujan.BaseChange.QuadraticCharacter.TotallyPositivePrime

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped ENNReal NNReal
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E}

open Classical in
structure Twist (S : Finset (Place E)) where
  c : E
  u : Place E
  notMem : u ∉ S
  integral (p : Place E) : ‖algebraMap E (Loc p) c‖ ≤ 1
  unit (p : Place E) : p ≠ u → ‖1 + 4 * algebraMap E (Loc p) c‖ = 1
  arch : ∃ r, r * r = mixedEmbedding E c + r
  split (p) : p ∈ S → ∃ r, r * r = algebraMap E (Loc p) c + r
  char : Idele E →* ℂ
  char_diag (a : Eˣ) : char (GaussianFoundations.Ideles.diag a) = 1
  char_sq (x) : char x ^ 2 = 1
  char_eq (x) : char x = char (atFin u (fin u x)) * ∏ᶠ p, if p = u then 1 else sign (algebraMap E (Loc p) c) (ev p x.1)
  tame (x : (Loc u)ˣ) : ‖x.1 - 1‖ < 1 → char (atFin u x) = 1
  ramified : ∃ x : (Loc u)ˣ, ‖x.1‖ = 1 ∧ char (atFin u x) = -1

theorem exists_twist {S : Finset (Place E)} (m : v ∉ S) : ∃ T : Twist S, T.u ≠ v ∧ ∀ r, r * r ≠ algebraMap E (Loc v) T.c + r := by
  classical
  obtain ⟨ϖ, e⟩ : ∃ ϖ : Eˣ, ‖algebraMap E (Loc v) ϖ‖ = (pnorm v : ℝ)⁻¹ :=
    ⟨.mk0 _ ((map_ne_zero _).1 (norm_pos_iff.1 ((inv_pos.2 (pnorm_pos v)).trans_eq (norm_uniformiser v).symm))), norm_uniformiser v⟩
  obtain ⟨T, out⟩ : ∃ T : Finset (Place E), ∀ p ∉ T, ‖algebraMap E (Loc p) ϖ‖ = 1 :=
    ⟨(eventually_cofinite.1 (eventually_norm_eq_one ϖ.ne_zero)).toFinset, fun p m => not_not.1 fun h => m ((Set.Finite.mem_toFinset _).2 h)⟩
  obtain ⟨c, u, off, ne, odd, nz, unit, real, split, no⟩ := Quadratic.exists_discriminant v (S ∪ T)
  obtain ⟨χ, val, two, tame⟩ := Quadratic.exists_symbol odd nz (norm_int_le · c) unit real
  rw [Finset.notMem_union] at off
  have loc (x) : (χ.comp (fin u) * Quadratic.signs (c : E) u) (atFin u x) = χ x := by
    rw [MonoidHom.mul_apply, MonoidHom.comp_apply, fin_self, Quadratic.signs_apply,
      finprod_eq_one_of_forall_eq_one fun p => ite_eq_left_iff.2 fun h => Quadratic.sign_unit (by rw [ev_atFin_other h, norm_one]), mul_one]
  refine ⟨⟨c, u, off.1, (norm_int_le · c), unit, real, fun p h => split p (Finset.mem_union_left _ h) (ne_of_mem_of_not_mem h m),
    χ.comp (fin u) * Quadratic.signs (c : E) u, fun a => ?_, fun x => ?_, fun x => ?_, fun x h => (loc x).trans (tame x h),
    fin u (GaussianFoundations.Ideles.diag ϖ), out u off.2, ?_⟩, ne, no⟩
  · rw [MonoidHom.mul_apply, MonoidHom.comp_apply, val, ← sq, Quadratic.signs_sq]
  · rw [MonoidHom.mul_apply, MonoidHom.comp_apply, mul_pow, two, Quadratic.signs_sq, mul_one]
  · rw [loc]; rfl
  rw [loc, val, Quadratic.signs_apply]
  simp only [diag_val, ev_algebraMap]
  rw [finprod_eq_single _ v fun p h => ite_eq_left_iff.2 fun _ => ?_, ite_eq_right ne.symm, Quadratic.sign_inert no (k := -1) (by rw [e, _root_.zpow_neg_one])]
  · simp
  by_cases k : p ∈ T
  exacts [Quadratic.sign_split (split p (Finset.mem_union_right _ k) h), Quadratic.sign_unit (out p k)]

end RamanujanBound.Change
