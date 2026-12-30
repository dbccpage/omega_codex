import Gln.GaussianModel.Varieties.Rounding.RegularCore
import Gln.GaussianModel.Varieties.Rounding.WeightExtension

set_option maxHeartbeats 800000
namespace GaussianVarieties.Round
open CategoryTheory Limits RamanujanBound Finset Filter Topology GaussianVarieties.Round.Graded
open scoped ModuleCat.Algebra
variable {r w k : ℕ} {B : Graded r} {L : B.Kernel w} {κ : Fin (r + 1) → ℝ} {C A : ℝ} {π : CatCenter B.Space} {v : Values} {φ : Weight (B.Window w)}

structure Filtered {v : Values} (M D : ℕ → B.Window w ⥤ v.C) (m : ℕ) : Prop where
  zero : B.size w (ranks (M 0)) = 0
  step : ∀ i < m, ∃ (f : M i ⟶ M (i + 1)) (g : M (i + 1) ⟶ D i) (z : f ≫ g = 0), ∀ P, ((ShortComplex.mk f g z).map ((evaluation _ _).obj P)).ShortExact

theorem Tame.of_modules (a : Adds φ) (A0 : 0 ≤ A) (h : ∀ (v : Values) (M : B.Window w ⥤ v.C) [M.Additive], Kills π (ranks M) → B.defect w (ranks M) = 0 →
    |φ (ranks M)| ≤ A * B.size w (ranks M)) : Tame π A φ := ⟨a, A0, fun _ ⟨m, k, d⟩ => by obtain ⟨v, M, _, rfl⟩ := exists_module m; exact h v M k d⟩

theorem Graded.Near.of_zero {K ε} (h : Near 0 K ε φ) : Near π K ε φ := by
  rintro x ⟨D, X, Y, Z, f, g, ⟨-, -, -, z⟩, e⟩
  exact h x ⟨D, X, Y, Z, f, g, ⟨kills_zero X, kills_zero Y, kills_zero Z, z⟩, e⟩

namespace Cores
variable (c : Cores L κ C π k v) (t : Tame π A φ)
include c t

theorem rounds (C0 : 0 ≤ C) : ∃ μ : (_ ⥤ v.C) → ℝ, Rounds (π ^ k) (2 * C * A) (φ ∘L L.smooth κ) μ := by
  obtain ⟨u, le⟩ := Ultrafilter.exists_le cuts
  have A0 := t.nonneg
  have ex (M : B.Window w ⥤ v.C) (_ : M.Additive) (z : Kills (π ^ k) (ranks M)) : ∃ x ∈ Set.Icc (-(A * (C * len M))) (A * (C * len M)), Tendsto (fun θ => φ (c.core M θ)) u (𝓝 x) :=
    isCompact_Icc.ultrafilter_le_nhds (u.map _) (le_principal_iff.2 (le ((c.near M z).mono fun θ ⟨_, s, _, b, _⟩ => abs_le.1 (by grw [b t, s]))))
  choose! μ b lim using ex
  refine ⟨μ, fun M a z => (abs_le.2 (b M a z)).trans (by linarith only [mul_nonneg A0 (mul_nonneg C0 (len_nonneg M))]), fun {S} e s => ?_, fun M a z d => ?_⟩
  · obtain ⟨x, y, z, -⟩ := id s
    refine le_of_tendsto (((lim _ ‹_› y).sub (lim _ ‹_› x)).sub (lim _ ‹_› z)).abs (le ?_)
    filter_upwards [c.add e s, c.near _ x, c.near _ y] with θ h ⟨_, _, p, _⟩ ⟨_, _, q, _⟩
    grw [h t, le_of_abs_le q, ← (abs_le.1 p).1, (defect_three S.zero).2, gap_eq_zero e]; exact le_of_eq (by ring)
  · refine eq_of_forall_dist_le fun ε pos => ?_
    obtain ⟨δ, δ0, l⟩ := exists_pos_mul_lt pos (C * len M)
    obtain ⟨K, K0, n⟩ := t.adds.near (π ^ k) δ0
    exact le_of_tendsto ((lim M a z).sub_const _).abs (le ((c.near M z).mono fun θ h => (h.2.2.2.2 φ K K0 δ δ0.le n).trans (by rw [d]; linarith only [l])))

theorem filtered (C0 : 0 ≤ C) {μ : Weight (B.Window w)} {K ε : ℝ} (K0 : 0 ≤ K)
    (near : ∀ (M : B.Window w ⥤ v.C) [M.Additive], Kills (π ^ k) (ranks M) → ∀ᶠ θ in cuts, |μ (ranks M) - φ (c.core M θ)| ≤ K * B.defect w (ranks M) + ε * len M)
    {M D : ℕ → B.Window w ⥤ v.C} [∀ i, (M i).Additive] [∀ i, (D i).Additive] {m} (f : Filtered M D m) (z : Kills (π ^ k) (ranks (M m))) :
    |μ (ranks (M m)) - ∑ i ∈ range m, μ (ranks (D i))| ≤ 2 * (K + C * A) * ∑ i ∈ range m, B.defect w (ranks (D i)) + 2 * ε * len (M m) := by
  have A0 := t.nonneg
  suffices B.defect w (ranks (M m)) ≤ ∑ i ∈ range m, B.defect w (ranks (D i)) ∧ ∀ᶠ θ in cuts, |φ (c.core (M m) θ) - ∑ i ∈ range m, μ (ranks (D i))| ≤
      (K + C * A) * ∑ i ∈ range m, B.defect w (ranks (D i)) + ε * len (M m) + A * c.potential (M m) θ by
    obtain ⟨θ, a, b, -, -, p, -⟩ := (this.2.and ((near _ z).and (c.near _ z))).exists
    grw [abs_sub_le _ (φ (c.core (M m) θ)), a, b, le_of_abs_le p, this.1]; exact le_of_eq (by ring)
  induction m with
  | zero =>
    have e := size_ranks (M 0) ▸ f.zero; have d := ((defect_le (M 0)).trans (by simp [e])).antisymm (defect_nonneg _)
    refine ⟨d.le, (c.near _ z).mono fun θ ⟨_, s, p, b, _⟩ => ?_⟩
    rw [d, mul_zero, abs_nonpos_iff] at p
    grw [sum_range_zero, sub_zero, b t, s, e, p]; simp
  | succ m ih =>
    obtain ⟨i, p, o, e⟩ := f.step m m.lt_succ_self
    replace e : (ShortComplex.mk i p o).ShortExact := .mk' (((ShortComplex.mk i p o).exact_iff_isZero_homology.2 (Functor.isZero _ fun P =>
      ((ShortComplex.exact_iff_isZero_homology _).1 (e P).exact).of_iso (ShortComplex.mapHomologyIso _ ((evaluation _ _).obj P)).symm)))
      (@NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun P => (e P).mono_f) (@NatTrans.epi_of_epi_app _ _ _ _ _ _ _ fun P => (e P).epi_g)
    have s := Short.of_exact e z
    obtain ⟨d, ih⟩ := ih ⟨f.zero, fun i l => f.step i (by omega)⟩ s.kills₁
    simp only [sum_range_succ]
    refine ⟨by grw [(defect_three o).2, gap_eq_zero e, d]; simp, ?_⟩
    filter_upwards [ih, c.add e s, near (D m) s.kills₃] with θ x y z
    replace y := y t
    rw [len_add _ e]; dsimp only at y ⊢; rw [abs_le] at x y z ⊢; constructor <;> linarith only [x, y, z]

end Cores

theorem exists_near (c : ∀ v, Cores L κ C π k v) (t : Tame π A φ) (C0 : 0 ≤ C) {ε : ℝ} (pos : 0 < ε) : ∃ μ : Weight (B.Window w), ∀ v (M : B.Window w ⥤ Values.C v) [M.Additive],
    Kills (π ^ k) (ranks M) → ∀ᶠ θ in cuts, |μ (ranks M) - (φ ∘L L.smooth κ) ((c v).core M θ)| ≤ 12 * C ^ 2 * (5 + 4 * terms r w) * A * B.defect w (ranks M) + ε * len M := by
  have := t.nonneg; have := terms_pos (r := r) (w := w)
  obtain ⟨δ, δ0, l⟩ := exists_pos_mul_lt pos (2 * C)
  obtain ⟨χ, n, e⟩ := exists_weight (by positivity) (fun v => ((c v).rounds t C0).imp fun _ h => h.nearly (by positivity)) δ0
  refine ⟨χ ∘L L.smooth κ, fun v M _ z => ((c v).near M z).mono fun θ ⟨m, s, _, _, h⟩ => ?_⟩
  have := len_nonneg M
  grw [abs_sub_le _ (χ ((c v).core M θ)), e _ m, s, abs_sub_comm, ContinuousLinearMap.comp_apply, h χ _ (by positivity) δ δ0.le n, ← l]; exact le_of_eq (by ring)

theorem exists_rounding (r : ℕ) [NeZero r] : ∃ l, ∀ w, ∃ (N : ℕ) (κ : Fin (r + 1) → ℝ), 0 < ∑ n, κ n ∧ ∀ C₀, ∃ C > 0,
    ∀ (B : Graded r) (L : B.Kernel w), L.Bounded l N C₀ → ∀ φ, Adds φ → ∀ ε > 0, ∃ K > 0, ∀ π, L.Scalar π → ∀ A ≥ 0,
    (∀ (v : Values) (M : B.Window w ⥤ v.C) [M.Additive], Kills π (ranks M) → B.defect w (ranks M) = 0 → |φ (ranks M)| ≤ A * B.size w (ranks M)) →
    ∀ k : ℕ, ∃ μ : Weight (B.Window w), ∀ v : Values,
      (∀ (M : B.Window w ⥤ v.C) [M.Additive], Kills (π ^ k) (ranks M) → |μ (ranks M)| ≤ (C * A + ε) * B.size w (ranks M) ∧
        |μ (ranks M) - φ (L.smooth κ (L.smooth κ (ranks M)))| ≤ ε * B.size w (ranks M) + K * B.defect w (ranks M)) ∧
      ∀ (M D : ℕ → B.Window w ⥤ v.C) [∀ i, (M i).Additive] [∀ i, (D i).Additive] (m), Filtered M D m → Kills (π ^ k) (ranks (M m)) →
        |μ (ranks (M m)) - ∑ i ∈ range m, μ (ranks (D i))| ≤ C * A * ∑ i ∈ range m, B.defect w (ranks (D i)) + ε * B.size w (ranks (M m)) := by
  refine ⟨2 * r + 4, fun w => ?_⟩
  obtain ⟨s, cores⟩ := exists_cores r w
  refine ⟨reach s w, kappa s, FormsAsCovers.Shear.sum_re_coef_pos s, fun C₀ => ?_⟩
  obtain ⟨C, C1, cores⟩ := cores C₀
  have t0 := terms_pos (r := r) (w := w); have C0 := zero_le_one.trans C1
  obtain ⟨D, D0, hD⟩ : ∃ D > 0, 12 * C ^ 2 * (5 + 4 * terms r w) = D := ⟨_, by positivity, rfl⟩
  refine ⟨D * (2 + terms r w) + 4 * C ^ 2, by positivity, fun B L h φ adds ε pos => ?_⟩
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt (half_pos pos) C
  obtain ⟨K, K0, near⟩ := (h.adds adds (kappa s)).near 0 δ0
  obtain ⟨A₀, A0, plain⟩ := ((isCone_regulars w (0 : CatCenter B.Space)).compact.bddAbove_image φ.continuous.abs.continuousOn).exists_ge 0
  refine ⟨D * (A₀ + 1) + C * K, by positivity, fun π sc A' pA bound k => ?_⟩
  obtain ⟨A, t, l, l'⟩ : ∃ A, Tame π A φ ∧ A ≤ A' ∧ A ≤ A₀ + 1 := (le_total A' A₀).elim (fun l => ⟨_, .of_modules adds pA bound, le_rfl, by linarith⟩) fun l =>
    ⟨_, .of_modules adds A0 fun v M _ _ d => by
      simpa using (isCone_regulars w 0).abs_le (f := φ) (c := 0) (ε := A₀) (fun x m => by simpa using plain _ ⟨x, m, rfl⟩) ⟨mem_realised M, kills_zero M, d⟩, l, by linarith⟩
  have c (k v) := (cores h sc k v).some; have := t.nonneg
  have t' : Tame π (2 * C * A) (φ ∘L L.smooth (kappa s)) := .of_modules (h.adds adds _) (by positivity) fun v M _ z d => by
    obtain ⟨μ, m⟩ := (c 1 v).rounds t C0
    rw [pow_one] at m; rw [← m.regular M z d, size_ranks]; exact m.bound M z
  obtain ⟨μ, main⟩ := exists_near (c k) t C0 (half_pos pos)
  rw [hD] at main
  refine ⟨μ, fun v => ⟨fun M _ z => ?_, fun M E _ _ m f z => ?_⟩⟩ <;> rw [size_ranks]
  · obtain ⟨θ, x, -, sz, -, b, y⟩ := ((main v M z).and ((c k v).near M z)).exists
    have d := defect_nonneg M; have := len_nonneg M
    constructor
    · grw [sub_le_iff_le_add.1 (abs_sub_abs_le_abs_sub _ ((φ ∘L L.smooth (kappa s)) ((c k v).core M θ))), x, b t', sz, defect_le, ← l]
      linarith only [show 0 ≤ ((2 * D + 2 * C ^ 2) * A + ε / 2) * len M by positivity]
    · grw [abs_sub_le _ ((φ ∘L L.smooth (kappa s)) ((c k v).core M θ)), x, ← ContinuousLinearMap.comp_apply φ, y _ K K0 δ δ0.le near.of_zero, l']
      linarith only [mul_le_mul_of_nonneg_right small.le this]
  · have d : 0 ≤ ∑ i ∈ range m, B.defect w (ranks (E i)) := sum_nonneg fun _ _ => defect_nonneg _
    grw [(c k v).filtered t' C0 (by positivity) (main v) f z, ← l]
    linarith only [mul_nonneg (show 0 ≤ D * terms r w * A by positivity) d]

end GaussianVarieties.Round
