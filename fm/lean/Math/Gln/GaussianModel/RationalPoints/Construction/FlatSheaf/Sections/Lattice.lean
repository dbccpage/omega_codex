import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.ExactWidth
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.TwoLattices

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Spot
open Lin.Sub Rules Function
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U ι : Type} [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [Finite ι] {σ : Spot c U} {s : Finset ℕ} {w a : ℝ} {l : σ.grid.ε < w} {l' : w < σ.F.width} {ξ : Z → ℝ}
  {D : Axis c → Z → ℝ} {X : L.Sub ι}

theorem ev_values (f : σ.vars.Fits D) (h : σ.Has X) : σ.vars.ev D (σ.Φ s X) =
    σ.wide.ev D (σ.wide.amb.pow ι) ⊓ (σ.F.K (D σ.F) ⊓ σ.F.T (σ.w + mass (D σ.F))).pow ι ⊓ s.inf fun k => (σ.grid.J k σ.F).pow ι ⊔ σ.wide.ev D (σ.val k X) := by
  have g : σ.wide.Fits D := ⟨fun m => f.smooth (σ.new.le m).1, fun m => (σ.new.le m).2 ▸ f.lt (σ.new.le m).1⟩
  rw [inf_eq_box (S := σ.F.sites) (J := (σ.grid.J · σ.F)) (by in_class) (fun _ => σ.F.on_value le_rfl) fun k =>
    g.on_ev (Vars.moving_of_subsheaf (h.sh_val k)) σ.new.disjoint.subset_compl_right (h.off_val k), Φ, values_eq fun _ => h]
  exact ev_onGrid σ.good h.off_val f h.sh_val

section
variable (f : σ.vars.Fits D) (t : Smooth ξ) (e : w + mass ξ = σ.w)
include f t e

omit t e in
private theorem smooth : Smooth (D σ.F) := f.smooth (Finset.mem_insert_self ..)

private theorem total : w + mass (D σ.F + ξ) = σ.w + mass (D σ.F) := by rw [(smooth f).profile.mass_add t.profile]; linarith

omit e in
private theorem kernel_le : (σ.F.K (D σ.F + ξ)).pow ι ≤ (σ.F.K (D σ.F)).pow ι :=
  pow_mono (σ.F.K_anti (smooth f).profile ((smooth f).add t).profile (le_add_of_nonneg_right t.profile.nonneg))

theorem fits_twist : (σ.narrow w l l').vars.Fits (update D σ.F (D σ.F + ξ)) where
  smooth {G} m := by by_cases n : G = σ.F <;> simp [n, (smooth f).add t, f.smooth m]
  lt {G} m := by by_cases n : G = σ.F <;> simpa [n, total f t e] using f.lt m

theorem ev_twist_Φ (h : σ.Has X) :
    (σ.narrow w l l').vars.ev (update D σ.F (D σ.F + ξ)) ((σ.narrow w l l').Φ s X) = σ.vars.ev D (σ.Φ s X) ⊓ (σ.F.K (D σ.F + ξ)).pow ι := by
  rw [ev_values (fits_twist f t e) h.narrow, ev_values f h,
    Vars.ev_congr (V := σ.wide) (x := update D σ.F (D σ.F + ξ)) (v := D) fun G m => update_of_ne (ne_of_mem_of_not_mem m σ.notMem) ..,
    inf_right_comm _ (s.inf _), inf_assoc (σ.wide.ev D _) _ (pow ι _)]
  congr 2
  have := kernel_le (ι := ι) f t
  simp only [update_self, total f t e, pow_inf]; order

theorem ev_twist_sec (h : σ.Has X) (b : σ.P.vars.Fin (σ.P.probe σ.x) X) :
    (σ.narrow w l l').vars.ev (update D σ.F (D σ.F + ξ)) ((σ.narrow w l l').sec X) = σ.vars.ev D (σ.sec X) ⊓ (σ.F.K (D σ.F + ξ)).pow ι := by
  have m : σ.wide.Mov (σ.movingSubsheaf X) := (σ.lifts.moving_and_subquotient_poleSheaf (h.isSubbundlePair_piece_bot b) (σ.has_bot.off_pole h)).1
  have n : σ.wide.New σ.F (σ.w + mass (D σ.F)) :=
    ⟨σ.new.disjoint, σ.notMem, add_pos_of_pos_of_nonneg σ.new.pos (smooth f).profile.mass_nonneg, by simpa using f.lt (Finset.mem_insert_self ..)⟩
  refine ((σ.narrow w l l').new.ev_sections m h.off_movingSubsheaf.2 (h.bundle_movingSubsheaf b) (fits_twist f t e) (by simpa only [update_self, total f t e] using n)).trans ?_
  rw [sec, σ.new.ev_sections m h.off_movingSubsheaf.2 (h.bundle_movingSubsheaf b) f n, inf_assoc, inf_eq_right.2 (kernel_le (ι := ι) f t :)]
  have same {u} (n' : σ.wide.New σ.F u) (k : u = σ.w + mass (D σ.F)) (x) (Y : L.Sub ι) : n'.vars.ev x Y = n.vars.ev x Y := by subst k; rfl
  simp only [update_self, total f t e, update_idem]
  exact congrArg (· ⊓ _) (same _ (by simp only [update_self, total f t e]) ..)

end

variable {N : Submodule ℝ c.spectrum.N} [IsProbeSpace N] (θ : ShiftEquivariantMap U c.spectrum.N) {p p' : U × N}

variable (σ p ξ) in
def kernel : L.Sub Unit := σ.F.K (σ.vars.lift (σ.probe N θ p) σ.F + ξ)

variable (σ p ξ) in
def twist : Axis c → Z → ℝ := update (σ.vars.lift (σ.probe N θ p)) σ.F (σ.vars.lift (σ.probe N θ p) σ.F + ξ)

theorem kernel_add {ξ' : Z → ℝ} (t : Smooth ξ) (t' : Smooth ξ') (d : ξ ⊓ ξ' = 0) : σ.kernel (ξ + ξ') θ p = σ.kernel ξ θ p ⊓ σ.kernel ξ' θ p := by
  have f := smooth (σ.vars.lifts (σ.probe N θ p)).fits
  rw [kernel, kernel, kernel, ← σ.F.K_sup (f.add t).profile (f.add t').profile, ← add_sup, ← inf_add_sup ξ ξ', d, zero_add]

theorem inside (t : c.spectrum.Divisor ξ) (e : w + mass ξ = σ.w) (e₁ : p'.1 = p.1) (e₂ : p'.2.1 = p.2.1 + c.spectrum.classOf ξ) :
    ((σ.narrow w l l').piece N θ s).Inside p' (σ.piece N θ s) p (σ.kernel ξ θ p) (comass ξ) ((σ.narrow w l l').vars.ev (σ.twist ξ θ p)) := by
  have d := σ.vars.lifts (σ.probe N θ p)
  have d' : (σ.narrow w l l').vars.Lifts ((σ.narrow w l l').probe N θ p') (σ.twist ξ θ p) := by
    refine ⟨fun {G} m => ?_, fun {G} m => ?_, (fits_twist d.fits t.smooth e).lt⟩ <;> rcases eq_or_ne G σ.F with rfl | n
    · simpa [twist] using (d.divisor m).add t
    · simpa [twist, n] using d.divisor m
    · rw [twist, update_self, Zeros.Spectrum.classOf_add (d.divisor m).1 t.1, d.classOf m]; simp [testMap_eq_update, e₁, e₂, sub_add_eq_add_sub]
    · rw [twist, update_of_ne n, d.classOf m]; simp [testMap_eq_update, n, e₁]
  have ν : (σ.narrow w l l').vars.ν (σ.twist ξ θ p) = σ.vars.ν (σ.vars.lift (σ.probe N θ p)) + comass ξ := by
    simp only [Vars.ν, Vars.New.vars_axes, Vars.Fits.wide_axes, Finset.sum_insert σ.notMem]
    rw [twist, update_self, (smooth d.fits).profile.comass_add t.profile, add_right_comm]
    congr 2
    exact Finset.sum_congr rfl fun G m => by rw [update_of_ne (ne_of_mem_of_not_mem m σ.notMem)]
  refine ⟨(ev_twist_Φ d.fits t.smooth e σ.has_lo).trans (by simp [kernel]), (ev_twist_Φ d.fits t.smooth e σ.has_hi).trans (by simp [kernel]),
    fun x y l => d'.isFiniteDegreeSubquotient_eval (x.isSubbundlePair_of_fin y l p'),
    fun x y l t => (d'.h0_eq (x.isSubbundlePair_of_fin y l p') _).trans (congrArg _ ?_), fun x y l t => (d'.h1_eq (x.isSubbundlePair_of_fin y l p') _).trans (congrArg _ ?_)⟩ <;>
    simp only [ν, Piece.shift, Form.comap_apply, ShiftEquivariantMap.fst_apply, e₁] <;> ring

theorem map_Ψ (φ : PartialRankEmbedding σ.vars.Mov L) (e : σ.w = σ.width a) (h : σ.Has X) (b : σ.P.vars.Fin (σ.P.probe σ.x) X) :
    φ (σ.Ψ s a X) = φ (σ.sec X) ⊓ φ (σ.Φ s σ.P.top) ⊔ φ (σ.Φ s σ.P.bot) := by
  have v {X : L.Sub ι} (x : σ.Has X) : σ.vars.Mov (σ.Φ s X) := Vars.moving_of_subsheaf (sh_values fun _ => x)
  have u : σ.vars.Mov (σ.sec X) := by simpa [H, van_eq_top e] using Vars.moving_of_subsheaf (h.sh_H b a)
  rw [Ψ, van_eq_top e, Lin.Sub.pow_top, inf_top_eq, induce, φ.map_sup (Class.inf _ u (v σ.has_top)) (v σ.has_bot), φ.map_inf u (v σ.has_top)]

end GaussianFoundations.Points.Construction.Flat.Spot
