import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.Links.Defs
import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.GradedFlagDegree.OnePosition
import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.Family.Degrees
import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.ConfigurationSubsheaf

noncomputable section
namespace GaussianFoundations.Points.Construction.GaussianMixingBounds.Setup
open Finset Lin.Sub Recording Vars Loss
variable {k : Type} [Field k] [Ground k] [Uncountable k] [CharZero k] {L : Lin} [World L] [Module k L.M] [Scalars k L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z}
  [c.Spectral] {C : ℝ} {n N : ℕ} {b : WeightedConfiguration.Bond c.spectrum} (s : Setup b C n N)

theorem layout_mem {P : Class (Fam (s.Pt k) L)} (h : ∀ π, P (Fam.const _ (s.h.H π))) (bond : ∀ ℓ i j, P (Fam.const _ (s.bond ℓ i j)))
    (line : ∀ i j, P (s.line k i j)) : Layout.Related (fun X _ => P X) (s.layout k) (s.layout k) where
  bot := P.bot
  top := P.top
  sup := P.sup
  inf := P.inf
  H π := by simpa only [layout, Lax.map_pow] using P.pow (h π)
  link
    | none, i, j => P.inter fun _ => P.comap (line i j)
    | some ℓ, i, j => by simpa only [layout, Lax.map_pow] using P.pow (bond ℓ i j)

variable (k) in
theorem layout_fin (t) : Layout.Related (fun X _ => Fam.Fin t X) (s.layout k) (s.layout k) :=
  s.layout_mem (fun _ => Fam.fin_const _) (fun _ _ _ => Fam.fin_const _) fun i j => by
    have m : Morphism fun p : s.Pt k => p (false, i) - p (true, j) := by fun_prop
    have one {u : M k} (z : u ≠ 0) : pen u 0 = 1 := by cases u using M.cases <;> simp_all
    refine Fam.finite_of_fibre_eq_scalarMap (Y := (⊤ : (Fam (s.Pt k) L).Sub Unit)) (Class.top _)
      (A := fun p => .of fun a _ => bif a.1 then pen (p (false, i) - p (true, j)) 1 / pen (p (false, i) - p (true, j)) 0 else 1) ?_ ?_ <;>
      filter_upwards [(m.general (s.surjective_sub k i j)).eventually (general_ne 0), s.fibre_line k i j, Fam.fibre_top (s.Pt k) Unit L] with p z e f
    · rintro ⟨_ | _, _⟩ _
      exacts [.const _, RegularAt.comp (φ := fun p : s.Pt k => p (false, i) - p (true, j)) (regularAt_x z) m]
    · rw [e, f, lineAt]; congr; ext ⟨_ | _, _⟩ <;> simp [lineVector, one z]

theorem coef_of_on (A) {X : L.Sub Unit} (h : c.C X) (o : On s.S X) : (s.vars A).Coef X :=
  have d : Disjoint s.S (s.vars A).sites := by simp only [Vars.sites, vars_axes, Set.disjoint_iUnion₂_right, forall_mem_image, s.apart, implies_true]
  ⟨h, On.mono o d.subset_compl_right⟩

variable [c.spectrum.Growth]

theorem bond_fin (A x ℓ i j) : (s.vars A).Fin x (s.bond ℓ i j) := by
  refine ⟨subsheafClass_freeze (vars_le s A.subset_univ) (sh_bond s ℓ i j), moving_of_subsheaf (subsheafClass_freeze (vars_le s A.subset_univ) (sh_bond s ℓ i j)), ?_⟩
  let D F := if F ∈ (s.vars A).axes then (s.vars A).lift x F else 0
  have f B : (s.vars B).Fits D := by
    refine ⟨fun {F} _ => ?_, fun {F} m => ?_⟩ <;> simp only [D] <;> split_ifs with a
    exacts [((s.vars A).lifts x).fits.smooth a, .zero, (ite_eq_left m).trans (ite_eq_left a).symm |> fun e : (s.vars B).w F = (s.vars A).w F =>
      e ▸ ((s.vars A).lifts x).lt a, ((s.vars B).fits_zero).lt m]
  let V := s.vars {(false, ℓ, i), (true, ℓ, j)}
  have l : s.axis (false, ℓ, i) ∈ V.axes := by simp [V]
  have r : s.axis (true, ℓ, j) ∈ V.axes := by simp [V]
  have w := AllWidths.link l r ((axis_inj s).ne (by simp)) b.divisor.smooth
  have e : s.bond ℓ i j = (s.axis (true, ℓ, j)).Γ ((s.axis (false, ℓ, i)).K b.ψ) ⊓ V.amb := by simp [bond, V, amb, width_eq]
  beta_reduce
  rw [ev_congr (v := D) fun F m => (ite_eq_left m).symm, ← (f univ).ev_freeze (vars_le s A.subset_univ) (fun _ _ m => ite_eq_right m) (moving_of_subsheaf (sh_bond s ℓ i j)),
    (f univ).ev_extend (V' := V) (vars_le s (subset_univ _)) (moving_of_subsheaf (e ▸ w.sh rfl))
      (On.mono (s.on_bond ℓ i j) fun _ m k => k.2 (Set.union_subset (V.sites_subset l) (V.sites_subset r) m)), e, w.ev (f _), (f _).eval_ambient]
  exact Class.inf _ (by in_class) (Class.finsetInf _ fun F m => F.bundle_kernel_inf_truncation ((f _).smooth m) _)

variable [c.C.toClass.HasScalars k] {U : Type} [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U]

theorem allFin_F₁ {A ρ} {π : ShiftEquivariantMap U _} (h : (s.vars A).AllFin π ((s.layout k).upper ρ)) (u) : (s.vars A).AllFin π (s.F₁ k ρ u).1 := by
  refine ⟨fun x => famFin_iff.2 ⟨?_, (s.F₁ k ρ u).le.trans h.le_ambient_pow⟩, fun t => (s.layout_fin k t).grade ρ (Y := ⊥) (Fam.fin_const _)⟩
  exact (s.layout_mem (P := ((s.vars A).Fin (π x)).fam _) (fun a => Class.fam_const.2 (fin_of_coef (s.coef_of_on A (s.const_H a) (s.on_H a))))
    (fun _ _ _ => Class.fam_const.2 (s.bond_fin ..)) fun i j => (s.fibre_line k i j).mono fun _ e => e ▸ lineAt_mem ..).grade ρ (Y := ⊥)
    (Class.fam_const.2 (Class.pow _ (fin_of_coef (s.coef_of_on A (s.const_F u) (s.on_F u)))))

end GaussianFoundations.Points.Construction.GaussianMixingBounds.Setup
