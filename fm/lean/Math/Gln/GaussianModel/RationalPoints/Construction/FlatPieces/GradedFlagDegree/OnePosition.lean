import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.Positions
import Gln.GaussianModel.RationalPoints.Construction.Sheaf.Main

noncomputable section
namespace GaussianFoundations.Points.Construction.GaussianMixingBounds.Loss
open Finset Lin.Sub Recording Vars
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {C : ℝ} {n N : ℕ} {b : WeightedConfiguration.Bond c.spectrum}
  (s : Setup b C n N) (l : Lines c s.h.R) (ρ : Rec N s.h.R)

theorem axis_inj : s.axis.Injective := fun v w e => by_contra fun k => by
  have r := (s.axis v).rk_T (w := 1) (by simp [s.width])
  have := (On.indep ((s.axis v).on_T (w := 1) le_rfl) ((s.axis w).on_T (w := 1) le_rfl) (s.disjoint k)).rk_inf
  rw [← e, inf_idem] at this; rw [s.width, max_eq_left zero_le_one] at r; nlinarith

theorem width_eq {A v} (m : v ∈ A) : (s.vars A).w (s.axis v) = 1 := ite_eq_left (mem_image_of_mem _ m)

theorem vars_le {A B} (k : A ⊆ B) : s.vars A ≤ s.vars B := fun F h => by
  obtain ⟨v, m, rfl⟩ := mem_image.1 h
  exact ⟨mem_image_of_mem _ (k m), by rw [width_eq s m, width_eq s (k m)]⟩

theorem upper_le : (s.fibre l).upper ρ ≤ (s.vars (active ρ)).amb.pow _ := Finset.sup_le fun π f => inf_le_left.trans fun x k =>
  Lin.Sub.mem_pow.2 fun a => mem_finsetInf.2 fun F h => by
    obtain ⟨⟨σ, ℓ, i⟩, m, rfl⟩ := mem_image.1 h
    have k {i} (m : (some ℓ, i) ∈ ρ.left) : _ ∈ s.bond ℓ i (π i) := Lin.Sub.mem_pow.1 (mem_finsetInf.1 k _ m) a
    rw [width_eq s m]
    cases σ
    · exact (k (by simpa [active, kept, side] using m)).2.1
    · obtain ⟨i, rfl⟩ := π.surjective i
      exact (k (by simpa [active, kept, side, Record.mem_fits.1 f] using m)).2.2

variable [c.spectrum.Growth]

theorem sh_bond (ℓ i j) : (s.vars univ).SubsheafClass (s.bond ℓ i j) := by
  have new : (s.vars {(true, ℓ, j)}ᶜ).New (s.axis (true, ℓ, j)) 1 :=
    ⟨Set.disjoint_iUnion₂_left.2 (forall_mem_image.2 fun v m => s.disjoint (by simpa using m)), mt (axis_inj s).mem_finset_image.1 (by simp), one_pos,
      by simp [s.width]⟩
  have m : (false, ℓ, i) ∈ ({(true, ℓ, j)}ᶜ : Finset _) := by simp
  have d : Disjoint (s.axis (false, ℓ, i)).sites (s.axis (true, ℓ, j)).sites := s.disjoint (by simp)
  have := new.sh_sections (moving_K_inf_T (mem_image_of_mem _ m) b.divisor.profile) (by in_class) (Axis.bundle_kernel_inf_truncation _ b.divisor.smooth _)
  rw [width_eq s m, Axis.Γ_inf, Axis.Γ_const _ (Axis.const_T ..) (by in_class), pow_unit, inf_assoc] at this
  refine subsheafClass_freeze (fun F h => ?_) this
  obtain ⟨v, k, rfl⟩ := mem_image.1 h
  rw [width_eq s k, New.vars_axes, New.vars_w]
  obtain rfl | e := eq_or_ne v (true, ℓ, j)
  · simp
  have m : v ∈ ({(true, ℓ, j)}ᶜ : Finset _) := by simpa
  exact ⟨mem_insert_of_mem (mem_image_of_mem _ m), by rw [Function.update_of_ne ((axis_inj s).ne e), width_eq s m]⟩

omit [c.spectrum.Growth] in
theorem sh_const {ι : Type} [Finite ι] {X : L.Sub ι} (k : c.C X) (o : On s.S X) : (s.vars univ).SubsheafClass X :=
  sh_of_coef ⟨k, On.mono o <| Disjoint.subset_compl_right <| by
    simp only [Vars.sites, Setup.vars_axes, Set.disjoint_iUnion_right, forall_mem_image, s.apart, implies_true]⟩

theorem sh_layout : Layout.Related (fun X _ : L.Sub s.ι => (s.vars univ).SubsheafClass X) (s.fibre l).toLayout (s.fibre l).toLayout := by
  refine ⟨Class.bot _, Class.top _, Class.sup _, Class.inf _, fun π => Class.pow _ (sh_const s (s.const_H π) (s.on_H π)), ?_⟩
  rintro (_ | ℓ) i j
  exacts [Class.inter _ fun _ => Class.comap _ (sh_const s (l.const i j) (On.mono (l.on i j) (by simp))), Class.pow _ (sh_bond s ℓ i j)]

theorem deg_eq (z σ i) {Y : L.Sub s.ι} (h : (s.vars univ).SubsheafClass Y) (p : Y ≤ (s.fibre l).upper ρ) {V x} (v : V = s.vars ((kept ρ (σ, i)).image fun ℓ => (σ, ℓ, i)))
    (e : x = s.probe z (σ, i) (kept ρ (σ, i))) (f : V.Fin x (Y ⊓ V.amb.pow _)) : V.deg x (Y ⊓ V.amb.pow _) = (s.vars (active ρ)).deg x Y := by
  have le : V ≤ s.vars (active ρ) := v ▸ vars_le s (by simp [image_subset_iff, active])
  have a := agree_freeze (ι := s.ι) (x := x) le fun F _ k => by
    subst e v; exact ite_eq_right fun ⟨ℓ, m, e⟩ => k (e ▸ mem_image_of_mem _ (mem_image_of_mem _ m))
  have k := And.intro (subsheafClass_freeze (vars_le s (subset_univ (active ρ))) h) (p.trans (upper_le s l ρ))
  have amb : (s.vars (active ρ)).amb ≤ V.amb := Finset.le_inf fun F m => (le m).2 ▸ Finset.inf_le (le m).1
  rw [inf_eq_left.2 (k.2.trans (pow_mono amb))] at f ⊢
  exact a.deg k ((a.fin k).1 f)

end GaussianFoundations.Points.Construction.GaussianMixingBounds.Loss
