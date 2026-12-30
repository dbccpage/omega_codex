import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Restriction.QuotientSubbundle
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Restriction.Bound
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.RiemannRoch
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.PieceSections

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Filter Topology MeasureTheory Rules Lin.Sub Function
open scoped RealInnerProductSpace
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι] {ξ ψ : Z → ℝ} {P : Piece c U} {X Y : L.Sub ι} {S : Set Site} {b T ε : ℝ}

variable (c) in
def layerSlope (a : ℝ) (ξ : Z → ℝ) (z : Z) : ℝ := (a - mass ξ) * Z.exp z + 2 * (c.spectrum.classOf ξ).eval z + -comass ξ

theorem continuous_layerSlope (a ξ) : Continuous (layerSlope c a ξ) := by
  have := (c.spectrum.classOf ξ).continuous_eval
  unfold layerSlope; fun_prop

variable [c.spectrum.Growth]

theorem Piece.Moderate.cut (m : P.Moderate) (h : P.Fin X) (h' : P.Fin Y) (l : X ≤ Y) (sub : P.vars.sites ⊆ S) (lo : On S P.lo) (hi : On S P.hi) (o : On S X) (o' : On S Y)
    (f : c.spectrum.Divisor ξ) (s : c.spectrum.Divisor ψ) (x v : U) (g : Form U) (a : ℝ) (big : |b| ≤ T) (pos : 0 < ε) :
    ∃ r, ∀ σ : Spot c U, σ.P = P → σ.x = x → σ.S = S → r ≤ σ.pole.order → σ.w = σ.width a → ∀ D, σ.vars.Lifts (update (P.probe v) σ.F (0 - g.kappa x v)) D →
      let H (X : L.Sub ι) := σ.vars.ev D (σ.sec X)
      let K := (σ.F.K (D σ.F + ξ)).pow ι
      let K' := (σ.F.K (D σ.F + (ξ + ψ))).pow ι
      let d (t : ℝ) (A : L.Sub ι) := (σ.vars.ν D - P.form v + t) * rk A - ht A
      let mean (ξ) := ∫ z, P.weighted X Y b T (Probe.shift z x + v) (layerSlope c a ξ z - 2 * (g - P.form).bil (Probe.shift z x) v) ∂graphs ψ
      ∀ A, Bdl A → A ≤ H P.top ⊓ K → 2 * σ.F.width * (d (-T) A - d (-T) (A ⊓ K') + (T - b) * (rk (A ⊓ H X) - rk (A ⊓ K' ⊓ H X)) +
        (b + T) * (rk (A ⊓ H Y) - rk (A ⊓ K' ⊓ H Y)) - (d T (H P.bot ⊓ K) - d T (H P.bot ⊓ K'))) ≤ (mean ξ + mean (ξ + ψ)) / 2 + ε := by
  let C : ℕ → L.Sub ι := fun | 0 => P.bot | 1 => X | 2 => Y | _ + 3 => P.top
  let u : ℕ → ℝ := fun | 0 => T | 1 => T | 2 => b | _ + 3 => -T
  have fin : ∀ j, P.Fin (C j) := fun | 0 => P.fin_bot | 1 => h | 2 => h' | _ + 3 => P.fin_top
  have site : ∀ j, On S (C j) := fun | 0 => Class.pow _ lo | 1 => o | 2 => o' | _ + 3 => Class.pow _ hi
  have mono : Monotone C := monotone_nat_of_le_succ fun | 0 => h.bot_le | 1 => l | 2 => h'.le_top | _ + 3 => le_rfl
  have anti : Antitone u := antitone_nat_of_succ_le fun | 0 => le_rfl | 1 => (abs_le.1 big).2 | 2 => (abs_le.1 big).1 | _ + 3 => le_rfl
  have e (y) := (Vars.form_apply (P.fin_bot (ι := ι)).fin P.has_bot.le_ambient_pow y).symm
  have int (ξ) := (integrable_graphs s).1 (h.integrable_weighted h' l b T s x v (continuous_layerSlope (c := c) a ξ) (integrable_affine s ..) (g - P.form))
  have ev_add (p q : c.spectrum.N) (z) : (p + q).eval z = p.eval z + q.eval z := by simp [Zeros.Spectrum.N.eval]
  have ev_sub (p q : c.spectrum.N) (z) : (p - q).eval z = p.eval z - q.eval z := by simp [Zeros.Spectrum.N.eval]
  obtain ⟨r, main⟩ := eventually_atTop.1 <| eventually_comap.1 <| (P.vars.lifts (P.probe x)).chain_cut (v := v) (Y := C) (m := 3) (a := a - mass ξ - P.form x)
    (φ := c.spectrum.classOf ξ - g.kappa x v) (fun i j l => (fin i).isSubbundlePair_of_fin (fin j) (mono l)) sub site (anti.add_const (-P.form v - comass ξ)) e s
    (by
      convert ((m.tendsto_bot ι x v (c.spectrum.classOf ξ - g.kappa x v) e).sub ((m.tendsto_bot ι x v (c.spectrum.classOf ξ - g.kappa x v + c.spectrum.classOf ψ) e).comp
        (tendsto_atTop_add_const_right _ (-mass ψ) tendsto_id))).add_const (mass ψ * P.vars.form P.probe (P.bot : L.Sub ι) v) using 2
      · simp only [comp_apply, id, ← sub_eq_add_neg, C]; ring
      · simp only [inner_add_right, C]; ring)
    (int ξ) (int (ξ + ψ))
    (fun z => by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Piece.weighted, Piece.h0, layerSlope, C, u, ev_sub, Form.eval_kappa, P.form.apply_add, Form.apply_shift,
        map_sub, LinearMap.sub_apply]; ring_nf; rfl)
    (fun z => by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Piece.weighted, Piece.h0, layerSlope, C, u, ev_sub, ev_add, Form.eval_kappa, P.form.apply_add, Form.apply_shift,
        map_sub, LinearMap.sub_apply, f.test.mass_add s.test, f.test.comass_add s.test, c.spectrum.classOf_add f.fin s.fin]; ring_nf; rfl) pos
  refine ⟨r, ?_⟩
  rintro σ rfl rfl rfl large width D k H K K' d mean A bA le
  have mem : σ.F ∈ σ.vars.axes := by simp
  have div := k.divisor mem
  have ne {G} (m : G ∈ σ.P.vars.axes) : G ≠ σ.F := ne_of_mem_of_not_mem m σ.notMem
  have k' : σ.wide.Lifts (σ.P.probe v) D := ⟨fun m => k.divisor (Finset.mem_insert_of_mem m),
    fun m => (k.classOf (Finset.mem_insert_of_mem m)).trans (update_of_ne (ne m) ..), fun m => by simpa [ne m] using k.lt (Finset.mem_insert_of_mem m)⟩
  have N : σ.wide.New σ.F (σ.w + mass (D σ.F)) := ⟨σ.new.1, σ.new.2, add_pos_of_pos_of_nonneg σ.new.pos div.profile.mass_nonneg, by simpa using k.lt mem⟩
  have eH (j) : H (C j) = Cut.along N D (σ.movingSubsheaf (C j)) ⊓ (σ.F.K (D σ.F)).pow ι := by
    have has : σ.Has (C j) := ⟨(fin j).toHas, site j⟩
    have q := σ.lifts.moving_and_subquotient_poleSheaf (σ.P.fin_bot.isSubbundlePair_of_fin (fin j) (fin j).bot_le σ.x) (b := σ.pole) ⟨σ.S, sub, site 0, site j, σ.pole_off⟩
    have mov : Cut.Moving σ.wide σ.F (σ.movingSubsheaf (C j)) := ⟨q.1, has.off_movingSubsheaf.2, q.2.2, sup_le σ.has_bot.ev_le (inf_le_of_left_le has.ev_le)⟩
    simpa only [update_eq_self] using! mov.ev_eq N k'.fits σ.new div.smooth rfl
  have small {χ ξ} (p : c.spectrum.Divisor χ) (q : c.spectrum.Divisor ξ) : (σ.F.K (χ + ξ)).pow ι ≤ (σ.F.K χ).pow ι :=
    pow_mono (σ.F.K_anti p.profile (p.add q).profile (le_add_of_nonneg_right q.nonneg))
  have l₁ : K ≤ _ := small div f
  have l₂ : K' ≤ K := by simpa only [add_assoc] using small (div.add f) s
  have e₁ (j) {A : L.Sub ι} (l : A ≤ K) : A ⊓ Cut.along N D (σ.movingSubsheaf (C j)) = A ⊓ H (C j) := by rw [eH]; order
  have e₂ (j) : Cut.along N D (σ.movingSubsheaf (C j)) ⊓ K = H (C j) ⊓ K := by rw [eH]; order
  have ν : σ.vars.ν D = comass (D σ.F) + σ.P.vars.ν D := Finset.sum_insert σ.notMem
  have := main _ large σ.pole rfl σ.pole_off N k' (div.add f) (by rw [c.spectrum.classOf_add div.fin f.fin, k.classOf mem, update_self]; abel) σ.disjoint σ.pole_on
    (by rw [div.test.mass_add f.test, width, Spot.width]; ring) ((congrArg Bdl.Mem (e₂ 0)).mpr
      (Bdl.inf (k.isFiniteDegreeSubquotient_eval (σ.subquotient_sections_bot_top ι v _ m)).1 (Bdl.pow (σ.F.bundle_kernel (div.add f).smooth)))) A bA (le.trans (e₂ 3).ge)
  have fold (j) : σ.pole.sheaf (σ.P.vars.ev σ.D (C 0)) (σ.P.vars.ev σ.D (C j)) = σ.movingSubsheaf (C j) := rfl
  simp only [Cut.weighted, Finset.sum_range_succ, Finset.sum_range_zero, fold, add_assoc (D σ.F), show (σ.F.K (D σ.F + ξ)).pow ι = K from rfl,
    show (σ.F.K (D σ.F + (ξ + ψ))).pow ι = K' from rfl, e₂, e₁ _ (le.trans inf_le_right), e₁ _ (inf_le_of_right_le l₂ : A ⊓ K' ≤ K), ← integral_graphs s,
    div.test.comass_add f.test, inf_assoc _ K K', inf_of_le_right l₂] at this
  simp only [C, u] at this
  simp only [d, mean, ν]; linarith

end GaussianFoundations.Points.Construction.Flat
