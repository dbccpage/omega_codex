import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.ConfigurationSubsheaf
import Gln.GaussianModel.RationalPoints.Construction.Peeling.AxisSlopeBounds

noncomputable section
namespace GaussianFoundations.Points.Construction.Vars
open Finset Lin.Sub Filter Topology Regular
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {ι : Type} [Finite ι]
  {V : Vars c} {Y Y' : L.Sub ι} {D : Axis c → Z → ℝ} {x : Axis c → c.spectrum.N} {χ χ' : (Axis c → c.spectrum.N) → (Axis c → c.spectrum.N) → ℝ}

namespace Exact
variable (h : V.Exact Y χ)
include h

theorem bounded_single (v) : (V.single ι v).Bounded Y := let ⟨_, a, b⟩ := (h.bounded v).exists; Vars.bounded_single (h.fin v) h.le a b

theorem q_eq (d : V.Lifts x D) : ∀ᶠ a in atTop, ∀ v, d.fits.q Y a v 0 = a * V.deg v Y + χ x v := by
  filter_upwards [(tendsto_atTop_add_const_right _ (V.ν D) tendsto_id).eventually ((h.sections d).and (eventually_gt_atTop 0))] with a ⟨k, p⟩ v
  obtain ⟨F, n, k, o⟩ := exists_fresh (k.and (eventually_off (V.ev D Y))) d.fits.wide p
  exact (n.q_eq (d.fits.moving_eval (moving_of_subsheaf h.sh)) o ((d.fin_iff h.sh h.le).1 (h.fin x)) (h.ev_le.trans (pow_mono d.fits.eval_ambient_le_wide))
    (k n v).1).symm.trans (by simpa using (k n v).2)

theorem roch (h' : V.Exact Y' χ') (l : Y ≤ Y') : V.Roch Y Y' (χ' - χ) := ⟨l, h.bounded_single, h'.bounded_single, fun d v δ p => by
  filter_upwards [h.q_eq d, h'.q_eq d] with a e e'
  simp only [e, e', Pi.sub_apply]; linarith⟩

end Exact

theorem exact_ambient : V.Exact (V.amb.pow ι) (V.euler (V.amb.pow ι)) := V.isRegularSubobject_ambient.exact.pow.self

protected theorem Exact.bot : V.Exact (⊥ : L.Sub ι) 0 := by
  simpa using V.isRegularSubobject_ambient.exact.const_inf (Y := (⊥ : L.Sub ι)) (Class.bot _) .bot_right

theorem exists_riemannRoch_ambient : ∃ χ, V.Roch ⊥ (V.amb.pow ι) χ := ⟨_, Exact.bot.roch exact_ambient bot_le⟩

theorem Lifts.finite_sections_ambient_pow {F w} (d : V.Lifts x D) (n : d.fits.wide.New F w) (v) : n.vars.Fin v (F.Γ (V.ev D (V.amb.pow ι)) ⊓ (F.T w).pow ι) := by
  have h : AllWidths n.vars.axes (V.axes.inf fun G => F.Γ (G.K (D G))) := .finsetInf fun G m =>
    .link (mem_insert_of_mem m) (mem_insert_self ..) (ne_of_mem_of_not_mem m n.2) (d.fits.smooth m)
  have e : V.ev D V.amb = (V.axes.inf fun G => G.K (D G)) ⊓ d.fits.wide.amb := by
    rw [d.fits.eval_ambient, amb, d.fits.wide_axes, ← Finset.inf_inf]; exact inf_congr rfl fun G m => by simp [d.fits.wide_w m]
  rw [eval_ambient_pow, Lax.map_pow, ← pow_inf, e, Axis.Γ_inf, Axis.Γ_finsetInf, F.Γ_const (const_of_sh (subsheaf_ambient _)) (On.compl (on_ambient _) n.1.symm),
    inf_assoc, inf_comm _ (F.T w), ← n.newVars_ambient]
  refine Class.pow _ ⟨h.sh rfl, moving_of_subsheaf (h.sh rfl), show Bdl _ from ?_⟩
  rw [h.ev (lifts ..).fits]
  exact Class.inf _ (by in_class) Vars.finite_ambient.2.2

end GaussianFoundations.Points.Construction.Vars
