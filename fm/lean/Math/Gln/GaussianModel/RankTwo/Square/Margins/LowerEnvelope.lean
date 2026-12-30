import Gln.GaussianModel.Foundations.Zeros.ThetaDivisor.SlopeLowerBound
import Gln.GaussianModel.Foundations.Zeros.ThetaDivisor.Factors

namespace RankTwoForms.Square.Margins
open GaussianFoundations GaussianFoundations.Rules Filter Topology
open Zeros.ThetaDivisorTraces (Tr Test)
variable {L : Lin} [World L] {Z : Flow} {C : Rules.Square L Z} {F : Rules.Factor C} {a b w : ℝ} {φ ψ ρ : Z → ℝ}

variable (F) in
structure Good (w b : ℝ) (φ : Z → ℝ) : Prop where
  profile : IsProfile φ
  bdl : Bdl (F.K φ ⊓ F.T w)
  ge : SlopesGe 0 ⊥ (F.K φ ⊓ F.T w) (-b)

theorem K_inf (l : w ≤ F.width) (p : IsProfile φ) (q : IsProfile ψ) (m : Rules.mass (φ ⊔ ψ) ≤ w) :
    F.K φ ⊓ F.T w ⊔ F.K ψ ⊓ F.T w = F.K (φ ⊓ ψ) ⊓ F.T w := by
  refine F.eq_of_le (sup_le (inf_le_inf_right _ (F.K_anti (p.inf q) p inf_le_left)) (inf_le_inf_right _ (F.K_anti (p.inf q) q inf_le_right))) ?_
  have e := congrArg (F.width * ·) (rk_sup_add_inf (F.K φ ⊓ F.T w) (F.K ψ ⊓ F.T w))
  have r {χ} (k : IsProfile χ) (x : χ ≤ φ ⊔ ψ) := (F.rk_K_T k l).trans (max_eq_left (sub_nonneg.2 ((Rules.mass_mono k (p.sup q) x).trans m)))
  rw [← inf_inf_distrib_right, ← F.K_sup p q] at e
  have := Rules.mass_add (p.inf q) (p.sup q)
  rw [inf_add_sup, Rules.mass_add p q] at this
  linarith [r p le_sup_left, r q le_sup_right, r (p.sup q) le_rfl, r (p.inf q) inf_le_sup]

theorem width_mul_exc_le_mass_sub (p : IsProfile φ) (q : IsProfile ψ) (l : φ ≤ ψ) : F.width * exc (F.K φ ⊓ F.T w) (F.K ψ ⊓ F.T w) ≤ Rules.mass ψ - Rules.mass φ := by
  have := F.width_pos
  grw [excess_inf_inf]; simpa [l] using F.width_mul_excess_kernel_le p q

theorem good_of_fits [C.Wide] {T : Tr Z} (H : ∀ A : Test Z, 0 ≤ A → C.Fin A ∧ C.E A = T.E A) {f : Test Z} (h : T.Fits f a b) (n : 0 ≤ f)
    (la : a ≤ w) (l : w ≤ F.width) : Good F w b f := by
  have k := (F.bundle_kernel_inf_truncation (H f n).1 l).1
  have pos := F.width_pos
  have q := isSubbundlePair_bot k
  suffices ∀ v > b, SlopesGe 0 ⊥ (F.K f ⊓ F.T w) (-v) by
    refine ⟨(H f n).1.profile, k, ?_⟩
    simp only [slopesGe_iff q, neg_neg] at this ⊢
    exact le_of_tendsto (continuous_h1 q).continuousWithinAt (eventually_nhdsWithin_of_forall (s := .Ioi b) this)
  refine fun v lv => (step_eq_right q).1 ((step_le q _).antisymm (excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' ?_)))
  refine le_of_forall_gt_imp_ge_of_dense fun η p => ?_
  obtain ⟨η', p', span⟩ := h.span n pos p
  have gap := mul_pos pos (sub_pos.2 lv)
  refine span _ (mul_pos gap p') (fun φ => exc (F.K φ ⊓ F.T w) _) (fun A B p q m => ?_) (fun A p m => ?_) fun g m x y e => ?_
  · rw [← K_inf l p.profile q.profile (m.trans la)]; exact excess_sup_le₂ ..
  · exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.2 (excess_triangle₄ ..)) pos.le).trans (width_mul_exc_le_mass_sub (H f n).1.profile p.profile m)
  obtain ⟨fin, E⟩ := H g (n.trans m)
  obtain ⟨bdl, ht⟩ := F.bundle_kernel_inf_truncation fin l
  have := Zeros.ThetaDivisorTraces.excess_step_le₅ (a := Rules.comass g) ⟨bdl, k, inf_le_inf_right _ (F.K_anti (H f n).1.profile fin.profile m)⟩
    (slopesLe_zero.2 fun X b _ l => by simpa using F.comass_mul_le fin.1 b (l.trans inf_le_left)) (y.trans lv.le)
  rw [← F.rk_K_T fin.profile l] at ht
  replace this := (mul_le_mul_of_nonneg_right (sub_le_sub_left y v) (exc_nonneg ..)).trans this
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left this pos.le]) gap

theorem exists_fits_smul (T : Tr Z) (f : Test Z) : ∃ C > 0, ∀ {c t : ℝ}, |c| ≤ t → T.Fits (c • f) (t * C) (t * C) := by
  have (f : Test Z) : ∀ᶠ C in atTop, T.Fits f C C := let ⟨b, h⟩ := T.exists_fits (f := f) (lt_add_one _)
    ((eventually_ge_atTop _).and (eventually_ge_atTop b)).mono fun _ l => h.mono l.1 l.2
  obtain ⟨C, p, h, k⟩ := ((eventually_gt_atTop 0).and ((this f).and (this (-f)))).exists
  refine ⟨C, p, fun {c t} l => .mono (a := |c| * C) (b := |c| * C) ?_ (by gcongr) (by gcongr)⟩
  rcases abs_choice c with e | e
  exacts [by simpa [e] using h.smul (abs_nonneg c), by simpa [e] using k.smul (abs_nonneg c)]

variable (C) in
def MarginsBoundedOnTests : Prop := ∀ (κ : Type) [Fintype κ] (f : κ → Z → ℝ), (∀ i, f i ∈ Zeros.flowTestFunctions Z) → ∃ B, ∀ (c : κ → ℝ) (t : ℝ), 0 ≤ t → (∀ i, |c i| ≤ t) →
  0 ≤ ∑ i, c i • f i → ∀ (F : Rules.Factor C) (w : ℝ), B * t ≤ w → w ≤ F.width → Good F w (B * t) (∑ i, c i • f i)

theorem marginsBoundedOnTests_of_tr [C.Wide] (T : Tr Z) (H : ∀ A : Test Z, 0 ≤ A → C.Fin A ∧ C.E A = T.E A) : MarginsBoundedOnTests C := fun κ _ f m => by
  choose B _ fits using fun i => exists_fits_smul T (.mk _ (m i))
  refine ⟨∑ i, B i, fun c t _ b n F w l l' => ?_⟩
  have k (s : Finset κ) : ∃ g : Test Z, ⇑g = ∑ i ∈ s, c i • f i ∧ T.Fits g ((∑ i ∈ s, B i) * t) ((∑ i ∈ s, B i) * t) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨0, rfl, T.fits_zero (by simp) (by simp)⟩
    | cons i s _ k =>
      obtain ⟨g, e, k⟩ := k
      simp only [Finset.sum_cons]
      exact ⟨c i • .mk _ (m i) + g, by simp [e], ((fits i (b i)).add k).mono (by linarith) (by linarith)⟩
  obtain ⟨g, e, k⟩ := k .univ
  exact e ▸ good_of_fits H k (n.trans e.ge) l l'

theorem Good.mono (h : Good F w a φ) (l : a ≤ b) : Good F w b φ := ⟨h.1, h.2, h.3.mono (neg_le_neg l)⟩

theorem Good.inf (h : Good F w b φ) (k : Good F w b ψ) (l : w ≤ F.width) (m : Rules.mass φ + Rules.mass ψ ≤ w) : Good F w b (φ ⊓ ψ) := by
  have e := K_inf l h.1 k.1 ((Rules.mass_mono (h.1.sup k.1) (h.1.add k.1) fun σ => max_le_add_of_nonneg (h.1.1 σ) (k.1.1 σ)).trans
    ((Rules.mass_add h.1 k.1).trans_le m))
  exact ⟨h.1.inf k.1, e ▸ Class.sup _ h.2 k.2, by simpa [e] using h.3.sup k.3 (isSubbundlePair_bot h.2) (isSubbundlePair_bot k.2)⟩

theorem good_of_approx (p : IsProfile φ) (h : ∀ ε > 0, ∃ ψ, Good F w b ψ ∧ φ ≤ ψ ∧ Rules.mass ψ ≤ Rules.mass φ + ε) : Good F w b φ := by
  have near (ε) (e : 0 < ε) : ∃ X, Bdl X ∧ SlopesGe 0 ⊥ X (-b) ∧ X ≤ F.K φ ⊓ F.T w ∧ exc (F.K φ ⊓ F.T w) X ≤ ε :=
    let ⟨ψ, g, l, m⟩ := h _ (mul_pos F.width_pos e)
    ⟨_, g.2, g.3, inf_le_inf_right _ (F.K_anti p g.1 l), le_of_mul_le_mul_left ((width_mul_exc_le_mass_sub p g.1 l).trans (by linarith)) F.width_pos⟩
  have k : Bdl (F.K φ ⊓ F.T w) := (bdl_and_height_le_of_approximation (a := |b|) fun ε e => (near ε e).imp fun X ⟨k, g, l, x⟩ => ⟨k, by
    rwa [dist_of_le l, ← excess_of_ge₂ l], by
    have := slopesGe_zero.1 g ⊥ (Class.bot _) le_rfl bot_le; have := rk_le_card X
    simp at *; nlinarith [le_abs_self b, abs_nonneg b, rk_nonneg X]⟩).1
  have q := isSubbundlePair_bot k
  refine ⟨p, k, (step_eq_right q).1 ((step_le q _).antisymm (excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' ?_)))⟩
  exact le_of_forall_gt_imp_ge_of_dense fun ε e => let ⟨X, b, g, l, x⟩ := near ε e; (excess_mono₃ le_rfl (g.le_step q (isSubbundlePair_bot b) bot_le l)).trans x

theorem good_of_envelope (l : w ≤ F.width) (r : IsProfile ρ) (p : IsProfile φ) (c : Continuous φ) (e : ρ * φ = φ)
    (h : ∀ y, ∃ q, Continuous q ∧ Good F w b (ρ * q) ∧ φ ≤ q ∧ 2 * Rules.mass (ρ * q) ≤ w ∧ (y ∈ tsupport ρ → q y = φ y)) : Good F w b φ := by
  refine good_of_approx p fun ε pos => ?_
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt pos (Rules.mass ρ)
  obtain ⟨q, g, le, -, near⟩ : ∃ q, Good F w b (ρ * q) ∧ φ ≤ q ∧ 2 * Rules.mass (ρ * q) ≤ w ∧ ∀ y ∈ tsupport ρ, q y < φ y + δ := by
    refine IsCompact.induction_on (p := fun S => ∃ q, Good F w b (ρ * q) ∧ φ ≤ q ∧ 2 * Rules.mass (ρ * q) ≤ w ∧ ∀ y ∈ S, q y < φ y + δ) r.compact
      ((h 1).imp (by simp +contextual)) (fun S T s => .imp fun q h => ⟨h.1, h.2.1, h.2.2.1, fun y m => h.2.2.2 y (s m)⟩) ?_ fun y m => ?_
    · rintro S T ⟨q, g, le, m, k⟩ ⟨q', g', le', m', k'⟩
      have e : ρ * (q ⊓ q') = ρ * q ⊓ (ρ * q') := funext fun σ => mul_min_of_nonneg _ _ (r.1 σ)
      exact ⟨q ⊓ q', e ▸ g.inf g' l (by linarith), le_inf le le', by rw [e]; linarith [Rules.mass_mono (g.1.inf g'.1) g.1 inf_le_left],
        fun y m => min_lt_iff.2 (m.imp (k y) (k' y))⟩
    · obtain ⟨q, k, g, le, x, e⟩ := h y
      exact ⟨{y | q y < φ y + δ}, mem_nhdsWithin_of_mem_nhds ((isOpen_lt k (by fun_prop)).mem_nhds (by simpa [e m])), q, g, le, x, fun _ => id⟩
  refine ⟨_, g, e.ge.trans (mul_le_mul_of_nonneg_left le r.1), (Rules.mass_mono g.1 (p.add (r.smul pos.le)) fun y => ?_).trans ?_⟩
  · have := congrFun e y
    by_cases z : ρ y = 0
    exacts [by simpa [z] using p.1 y, by simp at this ⊢; nlinarith [near y (subset_tsupport _ z), r.1 y]]
  · rw [Rules.mass_add p (r.smul pos.le), Rules.mass_smul]; linarith

end RankTwoForms.Square.Margins
