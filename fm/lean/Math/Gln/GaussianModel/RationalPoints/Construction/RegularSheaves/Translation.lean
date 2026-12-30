import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.ExactSubsheaves

noncomputable section
namespace GaussianFoundations.Points.Construction.Vars
open Finset Lin.Sub Filter Topology Function Regular
open Rules (mass comass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {ι : Type} [Finite ι]
  {V : Vars c} {Y : L.Sub ι} {D : Axis c → Z → ℝ} {y : c.Point} {x : Axis c → c.spectrum.N} {χ : (Axis c → c.spectrum.N) → (Axis c → c.spectrum.N) → ℝ}

theorem Exact.tame_tr (h : V.Exact Y χ) (f : V.Fits D) (g : y.General) (x) :
    Tame (f.wide.ev (f.wide.lift x) f.wide.amb) (f.wide.ev (f.wide.lift x) (V.tr y D Y)) := by
  obtain ⟨K, lo, hi⟩ := (h.bounded x).exists
  have a := f.agree (ι := ι) g x
  have u : V.Fin x (V.amb.pow ι) := Class.pow _ finite_ambient
  have b := (a.fin ⟨h.sh, h.le⟩).2 (h.fin x)
  have b' := (a.fin ⟨u.1, le_rfl⟩).2 u
  rw [← a.h1 ⟨Class.bot _, bot_le⟩ ⟨h.sh, h.le⟩ ⟨Class.bot _, h.fin x, bot_le, h.le⟩, Vars.h1, PHom.map_bot, PHom.map_bot, ← neg_neg (K + _)] at lo
  rw [← a.h0 ⟨h.sh, h.le⟩ ⟨u.1, le_rfl⟩ ⟨h.fin x, u, h.le, le_rfl⟩, Vars.h0, ← neg_neg (-K + _)] at hi
  have q : GaussianFoundations.IsSubbundlePair _ _ := ⟨b.2.2, b'.2.2, PHom.mono _ b.2.1 b'.2.1 (PHom.mono _ (moving_of_subsheaf h.sh) u.2.1 h.le)⟩
  have k := (f.wide.lifts x).fits
  have n : Neutral ((V.axes.inf fun F => F.value y (D F)).pow ι) := by in_class
  have A := Class.pow (κ := ι) _ (finite_ambient (V := f.wide) (x := x)).2.2
  have e : f.wide.ev (f.wide.lift x) (V.tr y D (V.amb.pow ι)) = (f.wide.ev (f.wide.lift x) f.wide.amb).pow ι ⊓ (V.axes.inf fun F => F.value y (D F)).pow ι := by
    have t F (m : F ∈ V.axes) := moving_of_subsheaf (sh_T m)
    rw [PHom.map_pow _ (moving_of_subsheaf V.subsheaf_ambient), PHom.map_pow _ (f.moving_translate g (moving_of_subsheaf V.subsheaf_ambient)), ← pow_inf, k.eval_ambient, amb, PHom.map_finsetInf _ t,
      PHom.map_finsetInf _ fun F m => f.moving_translate g (t F m), f.wide_axes, ← Finset.inf_inf]
    refine congrArg _ (inf_congr rfl fun F m => ?_)
    rw [f.tr_T g m, ← f.wide_w m, k.ev_value g m (f.smooth m)]; exact inf_comm ..
  refine ⟨b.2.2, ⟨_, (slopesGe_iff (isSubbundlePair_bot b.2.2)).2 lo.le⟩, _, (((slopesLe_iff q).2 hi.le).mono (le_max_left _ 0)).trans ?_ q ⟨q.2, A, e.le.trans inf_le_left⟩⟩
  exact ((slopesLe_neutral n ⊤).of_inf (isSubbundlePair_top n.1) A le_top e.symm).mono (le_max_right ..)

protected theorem Exact.tr (h : V.Exact Y χ) (f : V.Fits D) (g : y.General) : f.wide.Exact (V.tr y D Y) χ := by
  have m := moving_of_subsheaf h.sh
  have u := moving_of_subsheaf V.subsheaf_ambient
  refine ⟨f.sh_tr g h.sh, (PHom.mono _ m (Class.pow _ u) h.le).trans (by rw [PHom.map_pow _ u]; exact pow_mono (f.translate_ambient_le_wide g)), h.tame_tr f g,
    fun {x E} d => ?_⟩
  have lt {F} (m : F ∈ V.axes) : V.w F + mass (D F) + mass (E F) < F.width := f.wide_w m ▸ d.lt m
  have d' : V.Lifts x E := ⟨d.1, d.2, fun m => by linarith [lt m, (f.smooth m).profile.mass_nonneg]⟩
  filter_upwards [h.sections d'] with w k
  filter_upwards [k, eventually_off (V.ev E Y)] with F k o n v
  have n' : d'.fits.wide.New F w := ⟨n.1, n.2, n.3, n.4⟩
  have all {P : Axis c → Prop} (a : P F) (b : ∀ G ∈ V.axes, G ≠ F → P G) : ∀ G ∈ n'.vars.axes, P G :=
    forall_mem_insert .. |>.2 ⟨a, fun G m => b G m fun e => n.2 (e ▸ m)⟩
  have f' : n'.vars.Fits (update D F 0) := by
    constructor <;> refine @all _ ?_ fun G m e => ?_
    · simpa using n'.vars.fits_zero.1 (mem_insert_self ..)
    · simpa [e] using f.1 m
    · simpa using n.4
    · simp [e, d'.fits.wide_w m]; linarith [lt m]
  have e : f'.wide = n.vars := Vars.ext rfl fun G m => (f'.wide_w m).trans <| by
    revert G; exact all (by simp) fun G m e => by simp [e, d'.fits.wide_w m, d.fits.wide_w m, f.wide_w m]; ring
  have t := n'.tr_sections (d'.fits.moving_eval m) o ((d'.fin_iff h.sh h.le).1 (h.fin x)) f' g
  rw [tr_congr (V := d'.fits.wide) (v := D) fun G m => update_of_ne (ne_of_mem_of_not_mem m n'.2) .., ← f.ev_tr g d'.fits (f.add d.fits) m] at t
  simp only [update_self, F.value_zero g.fine, Rules.mass_zero, add_zero, top_inf_eq] at t
  obtain ⟨b, q⟩ := k n' v
  have a := f'.agree (ι := ι) g (update v F 0)
  have l : F.Γ (V.ev E Y) ⊓ (F.T w).pow ι ≤ n'.vars.amb.pow ι := by
    grw [n'.newVars_ambient, pow_inf, h.ev_le, d'.fits.eval_ambient_le_wide,
      F.Γ_const (Class.pow _ (const_of_sh (subsheaf_ambient _))) (Class.pow _ (On.compl (on_ambient _) n'.1.symm)), inf_comm]
  rw [e] at a
  rw [New.q, ← t, a.fin ⟨b.1, l⟩, a.deg ⟨b.1, l⟩ b, (f.agree g v).deg ⟨h.sh, h.le⟩ (h.fin v)]
  exact ⟨b, q⟩

end GaussianFoundations.Points.Construction.Vars
