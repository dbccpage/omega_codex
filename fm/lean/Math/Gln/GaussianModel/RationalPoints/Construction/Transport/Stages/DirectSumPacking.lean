import Gln.GaussianModel.RationalPoints.Construction.Sheaf.Main
import Gln.GaussianModel.Foundations.Slopes.Packing

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport.Packing
open Lin.Sub MeasureTheory Vars
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {ι κ α : Type} [Finite ι] [Finite κ] [Fintype α]
  {V : Vars c} {x : Axis c → c.spectrum.N} {X X' : L.Sub ι} {Y Y' : α → L.Sub ι}

theorem isSubbundlePair_ev_lift₂ (h : V.IsFiniteDegreeSubquotient x X' X) : GaussianFoundations.IsSubbundlePair (V.ev (V.lift x) X') (V.ev (V.lift x) X) :=
  ⟨h.left.2.2, h.right.2.2, PHom.mono _ h.left.2.1 h.right.2.1 h.le⟩

theorem deg_reindex (h : V.Fin x X) (e : ι ≃ κ) : V.deg x (X.reindex e) = V.deg x X := by simp [Vars.deg, h.2.1, ht_reindex e h.2.2]

theorem subquotient_pi (h : ∀ a, V.IsFiniteDegreeSubquotient x (Y' a) (Y a)) : V.IsFiniteDegreeSubquotient x (pi Y') (pi Y) :=
  ⟨Class.pi _ fun a => (h a).left, Class.pi _ fun a => (h a).right, fun _ m => mem_pi.2 fun a => (h a).le (mem_pi.1 m a),
    fun _ m => mem_pow.2 fun p => mem_pow.1 ((h p.1).le_ambient_pow (mem_pi.1 m p.1)) p.2⟩

theorem slopes_pi (h : ∀ a, V.IsFiniteDegreeSubquotient x (Y' a) (Y a)) : V.slopes x (pi Y') (pi Y) = ∑ a, V.slopes x (Y' a) (Y a) := by
  have i a := integrable_slopes (isSubbundlePair_ev_lift₂ (h a))
  rw [Vars.slopes, slopes_eq (isSubbundlePair_ev_lift₂ (subquotient_pi h)) (integrable_finsetSum_measure.2 fun a (_ : a ∈ Finset.univ) => i a) fun w => ?_]
  · simp only [Vars.slopes, ← Measure.mapₗ_apply_of_measurable (measurable_add_const _), map_sum]
  · rw [integral_finsetSum_measure (f := fun x => max (x + w) 0) fun a _ => ((i a).add (integrable_const w)).pos_part]
    simp [(h _).left.2.1, (h _).right.2.1, h0_pi fun a => isSubbundlePair_ev_lift₂ (h a), ← h0_eq_integral (isSubbundlePair_ev_lift₂ (h _))]

variable (V) in
structure Off (S : Set Site) (Ψ : L.Sub (ι ⊕ κ)) (Q : L.Sub Unit) : Prop where
  packs : Packs Ψ Q
  const : c.C Ψ
  subset : V.sites ⊆ S
  off : On Sᶜ Ψ
  off_base : On Sᶜ Q

namespace Off
variable [c.spectrum.Growth] {S : Set Site} {Ψ : L.Sub (ι ⊕ κ)} {Q : L.Sub Unit} (p : Off V S Ψ Q)
include p

omit [c.Spectral] [c.spectrum.Growth] in
theorem coef : V.Coef Ψ := ⟨p.const, On.mono p.off (Set.compl_subset_compl.2 p.subset)⟩

theorem ev (h : V.Fin x X) : V.ev (V.lift x) (pack Ψ X) = pack Ψ (V.ev (V.lift x) X) := by
  have m := moving_of_rational (rat_of_coef p.coef)
  rw [pack, PHom.map_map _ _ (Class.inf _ m (Class.comap _ h.2.1)), PHom.map_inf _ m (Class.comap _ h.2.1), PHom.map_comap _ _ h.2.1]
  exact congrArg (pack · _) (ev_rat (rat_of_coef p.coef))

theorem isSubbundlePair_pack (h : V.IsFiniteDegreeSubquotient x X' X) : V.IsFiniteDegreeSubquotient x (pack Ψ X') (pack Ψ X) :=
  ⟨Class.pack _ (fin_of_coef p.coef) h.left, Class.pack _ (fin_of_coef p.coef) h.right, pack_mono h.le,
    (pack_mono h.le_ambient_pow).trans (p.packs.pack_pow (On.indep_compl (Class.finsetInf _ fun F m => F.on_T ((V.sites_subset m).trans p.subset)) p.off).symm).le⟩

theorem indep (h : V.Fin x X) (o : On S X) : Indep (V.ev (V.lift x) X) Q := On.indep_compl ((V.lifts x).fits.on_ev h.2.1 p.subset o) p.off_base

variable [Nonempty ι]

theorem deg (h : V.Fin x X) (o : On S X) : V.deg x (pack Ψ X) = rk Q * V.deg x X := by
  rw [Vars.deg, p.ev h, p.packs.ht_pack (c.C.neutral p.const) h.2.2 (p.indep h o), p.packs.rk_pack (On.indep_compl o p.off_base), Vars.deg]; ring

theorem slopes (h : V.IsFiniteDegreeSubquotient x X' X) (o' : On S X') (o : On S X) : V.slopes x (pack Ψ X') (pack Ψ X) = ENNReal.ofReal (rk Q) • V.slopes x X' X := by
  rw [Vars.slopes, p.ev h.left, p.ev h.right, (p.packs.alike (c.C.neutral p.const) (isSubbundlePair_ev_lift₂ h) (p.indep h.left o') (p.indep h.right o)).slopes_eq,
    Measure.map_smul, Vars.slopes]
  fun_prop

end Off
end GaussianFoundations.Points.Construction.Transport.Packing
