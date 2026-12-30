import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.FrobeniusOnArcs
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.NearlyConstantFactor

noncomputable section
namespace SteinbergRankThree.Gauss.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Separation.Tubes

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {R : 𝓜.S.Laws} {k : Kernel R} {ε : ℝ}

def Path.share (π : Path 𝓜) (D A : 𝓜.Fn.Sub Unit) (θ : ℝ) : ℝ := excMod θ (π.x D) (π.x A)

namespace Kernel.Diagonal
variable (d : k.Diagonal ε)

def A : 𝓜.Fn.Sub Unit := d.T.K 𝓜.v.pt d.α

def ρ : ℝ := d.T.unit * d.α.area

theorem pos : 0 < d.ρ := mul_pos d.T.unit_pos (Divisor.area_pos.2 d.ne_zero)

theorem isSlim : d.A ∈ contactElements R := frame_kernel_mem_slim d.mem d.fits

theorem eventually_share (e : 0 < ε) (g) : ∀ᶠ q in near R ×ˢ large W, ∀ γ, dist (q.1.y (tr 𝓜 γ d.A)) (q.1.y (𝓜.act q.2 d.A)) ≤ d.ρ * ε →
    dist (tr 𝓜 γ k.B) (tr 𝓜 g k.B) ≤ ε → ∀ θ > 0, q.1.far (tr 𝓜 g k.B) θ ≤ k.a / 2 → ∀ s ∈ Set.Ioc 0 (2 * θ),
      |q.1.share d.D (𝓜.act q.2 d.A ⊔ tr 𝓜 g k.B) s - d.ρ * q.1.far (tr 𝓜 g k.B) s| ≤ d.ρ * (6 * ε) := by
  filter_upwards [k.frozen g d.isSlim (mul_pos d.pos e) 2, ((eventually_isPair d.generates).filter_mono (f₁ := near R) inf_le_left).prod_inl _]
    with ⟨π, φ⟩ frozen ⟨t, gen, pair⟩ γ slip close θ p l s i
  have q := i.1
  let y := (π.move (translation W γ)).y
  have onA : On d.T.sites d.A := d.T.on_K ..
  have onY := On.compl d.on d.sites
  have onB : On d.T.sitesᶜ (tr 𝓜 g k.B) := (tr 𝓜 g).on (On.compl (k.T.on_K ..) d.sites)
  have h := excMod_frozen q (y.on d.T.on_space) (y.on onA) (y.on onY) (π.x.on onB) (y.mono (d.T.K_le _ _)) (π.x.on ((𝓜.act φ).on onA))
    (y.mono d.le_space) ((y.mono d.le).trans_eq (y.map_sup_of_indep ⟨_, onA, onY⟩))
  replace gen : d.ρ * (rk d.Y - 2 * ε) ≤ exc (red (y d.D)) (red (y d.A)) := gen _ _ (pair (translation W γ)).left (pair _).keeps
  have same : y d.D = π.x d.D := (congrArg (fun X => π.y X) (tr_const γ d.const)).trans (π.const d.const)
  rw [show exc (y d.T.space) (y d.A) = d.ρ from y.isValue.excess_kernel_of_isValue d.mem (d.fits.fits d.mem), y.rk_eq] at h
  rw [Path.share, π.x.map_sup_of_indep ⟨_, (𝓜.act φ).on onA, onB⟩, ← same, abs_le]
  have near : dist (y d.Y) (π.y (tr 𝓜 g k.B)) ≤ 2 * ε :=
    (π.y.dist_le (tr 𝓜 γ d.Y) _).trans (by grw [dist_triangle _ (tr 𝓜 γ k.B), close, (tr 𝓜 γ).dist_eq, d.close, two_mul])
  change dist (y d.A) _ ≤ _ at slip
  rw [dist_eq_excess_add_excess] at slip near
  replace frozen := frozen θ p l s i
  have swap := π.far_swap (𝓜.act φ d.A) q
  simp only [Path.far] at frozen swap slip ⊢
  generalize π.y (𝓜.act φ d.A) = A₀, π.x (𝓜.act φ d.A) = A₁, π.y (tr 𝓜 g k.B) = B₀, π.x (tr 𝓜 g k.B) = B₁ at frozen swap slip near h ⊢
  have a := excMod_triangle (y d.Y) B₀ B₁ q; have b := excMod_triangle B₀ (y d.Y) B₁ q
  grw [(reducedExcess_le_excess (y d.Y) B₀ q).trans (show _ ≤ 2 * ε by linarith [exc_nonneg B₀ (y d.Y)])] at a
  grw [(reducedExcess_le_excess B₀ (y d.Y) q).trans (show _ ≤ 2 * ε by linarith [exc_nonneg (y d.Y) B₀])] at b
  constructor <;> linarith [mul_le_mul_of_nonneg_left a d.pos.le, mul_le_mul_of_nonneg_left b d.pos.le, excMod_triangle (y d.A) A₀ A₁ q,
    excMod_triangle A₁ A₀ (y d.A) q, reducedExcess_le_excess (y d.A) A₀ q, reducedExcess_le_excess A₀ (y d.A) q, exc_nonneg A₀ (y d.A), exc_nonneg (y d.A) A₀]

theorem eventually_ordOf (d : k.Diagonal (k.a / 100)) (g) : ∀ᶠ q in near R ×ˢ large W, ∀ γ,
    dist (q.1.y (tr 𝓜 γ d.A)) (q.1.y (𝓜.act q.2 d.A)) ≤ d.ρ * (k.a / 100) → dist (tr 𝓜 γ k.B) (tr 𝓜 g k.B) ≤ k.a / 100 →
      .ofReal d.ρ⁻¹ * ordOf (d.ρ * (k.a / 6)) (q.1.share d.D (𝓜.act q.2 d.A ⊔ tr 𝓜 g k.B)) ∈
        Set.Icc (ordOf (k.a / 10) (q.1.far (tr 𝓜 g k.B))) (ordOf (k.a / 4) (q.1.far (tr 𝓜 g k.B))) := by
  have a := k.pos; have r := d.pos
  filter_upwards [d.eventually_share (by positivity) g, (eventually_gap (ε := k.a / 4) (tr_mem_slim k.isSlim g) (by positivity)).prod_inl _]
    with ⟨π, φ⟩ h gap γ slip close
  specialize h γ slip close
  have same θ (p : 0 < θ) l := abs_le.1 (h θ p l θ ⟨p, by linarith⟩)
  constructor
  · rw [ENNReal.ofReal_inv_of_pos r, ← ENNReal.mul_le_iff_le_inv (by simpa) (by simp)]
    exact ordOf_le_ordOf r.le fun θ p l => by linarith [(same θ p (by linarith)).2, mul_pos r a]
  refine ordOf_le_ordOf (by positivity) fun θ p l => (inv_mul_le_iff₀ r).2 ?_
  suffices π.far (tr 𝓜 g k.B) θ ≤ k.a / 2 by linarith [(same θ p this).1, mul_pos r a]
  by_contra n
  obtain ⟨s, q, le, yes, no⟩ := exists_doubling (P := (π.far (tr 𝓜 g k.B) · ≤ k.a / 2))
    ((tendsto_excMod_zero _ _).eventually_le_const (gap.trans_lt (by linarith))) p n
  have mono : π.share d.D (𝓜.act φ d.A ⊔ tr 𝓜 g k.B) (2 * s) ≤ π.share d.D (𝓜.act φ d.A ⊔ tr 𝓜 g k.B) θ := excMod_mono _ _ le
  linarith [(abs_le.1 (h s q yes _ ⟨by positivity, le_rfl⟩)).1, mul_pos r a, mul_lt_mul_of_pos_left (not_le.1 no) r]

end Kernel.Diagonal

theorem Kernel.eventually_inf_le (k : Kernel R) (g) {A : 𝓜.Fn.Sub Unit} (s : A ∈ contactElements R) (e : 0 < ε) {C : ℝ} (c : 0 < C) :
    ∀ᶠ q in near R ×ˢ large W, ∀ {S} {N A₁ A' Y D : 𝓜.Fn.Sub Unit} (z : Galois.Point 𝓜.Fn q.1.L), On S N → On S A → On S A₁ → On Sᶜ Y → On Sᶜ A' →
      A₁ ≤ N → D ≤ N → D ≤ A₁ ⊔ Y → z D = q.1.x D → exc (z A₁) (q.1.y (𝓜.act q.2 A)) ≤ ε / 2 → ∀ r,
        .ofReal (exc (z N) (z A₁)) * ordOf r (excMod · (z Y) (q.1.x A')) ⊓ .ofReal C * ordOf (k.a / 10) (q.1.far (tr 𝓜 g k.B)) ≤
          ordOf (exc (z N) (z A₁) * r + 2 * ε) (q.1.share D (𝓜.act q.2 A ⊔ A')) := by
  have pos := k.pos
  filter_upwards [k.frozen g s (half_pos e) (C * (k.a / 10) / ε)] with ⟨π, φ⟩ frozen S N A₁ A' Y D z n a a₁ y a' le source sub same slip r
  rw [show C = C * (k.a / 10) / ε * ε / (k.a / 10) by field_simp]
  refine inf_le_ordOf (exc_nonneg ..) (by positivity) e.le (by positivity) (fun _ p _ _ l => excMod_mono _ _ l p) (fun _ p => excMod_nonneg _ _ p.le)
    fun θ p l s i => ?_
  have q := i.1
  rw [Path.share, π.x.map_sup_of_indep ⟨_, (𝓜.act φ).on a, a'⟩, ← same]
  refine (excMod_frozen q (z.on n) (z.on a₁) (z.on y) (π.x.on a') (z.mono le) (π.x.on ((𝓜.act φ).on a)) (z.mono source)
    ((z.mono sub).trans_eq (z.map_sup_of_indep ⟨_, a₁, y⟩))).1.trans (add_le_add le_rfl ?_)
  exact (excMod_triangle _ (π.y (𝓜.act φ A)) _).trans
    ((add_le_add ((reducedExcess_le_excess ..).trans slip) (frozen θ p (by linarith) s i)).trans_eq (add_halves ε))

theorem Kernel.exists_ordOf_le (k : Kernel R) (g) {X : 𝓜.Fn.Sub Unit} (s : X ∈ contactElements R) (e : 0 < ε) : ∃ C > 0, ∀ᶠ π in soundPaths 𝓜,
    ∀ r ≤ k.a / 2, ∀ r', π.gap X + ε ≤ r' → ordOf r (π.far (tr 𝓜 g k.B)) ≤ .ofReal C * ordOf r' (π.far X) := by
  obtain ⟨c, pos, h⟩ := k.deep g s (half_pos e)
  have a := k.pos
  refine ⟨(c * ε / k.a)⁻¹, by positivity, h.mono fun π h r le r' big => ?_⟩
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.mul_le_iff_le_inv (by positivity) (by simp)]
  refine mul_ordOf_le (by positivity) fun θ p l => le_ordOf (mul_pos pos p) ?_
  have low : 0 ≤ π.far (tr 𝓜 g k.B) θ := excMod_nonneg ..
  calc _ ≤ c * ε / k.a * (θ * (k.a / 2)) := by gcongr; linarith
    _ = c * θ * (ε / 2) := by field_simp
    _ ≤ _ := by gcongr; linarith [h θ p (by linarith)]

end SteinbergRankThree.Gauss.Count
