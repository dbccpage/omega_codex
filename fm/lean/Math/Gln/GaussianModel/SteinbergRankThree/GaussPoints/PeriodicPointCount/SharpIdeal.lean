import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.SimpleZeros
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.Lagrange.Main
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Cells.Image

noncomputable section
namespace SteinbergRankThree.Gauss.Count
open GaussianFoundations GaussianFoundations.Galois Maass Divisor Filter Topology RankTwoForms RankTwoForms.ValuedField Separation.Tubes
open scoped NNReal ENNReal

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {R : 𝓜.S.Laws} (k : Kernel R)

def Kernel.cell (g : 𝔾) : Cell 𝓜.Fn := .piece ⊤ (tr 𝓜 g k.B) (tr 𝓜 g k.B) (k.a / 20)

theorem Kernel.exists_vanishes : ∃ c > 0, ∀ g, ∃ E, (k.cell g).Vanishes 𝓜.v E ∧ c < E 1 := by
  have a := k.pos
  obtain ⟨η, pos, near⟩ := ((k.T.tendsto_K_lower 𝓜.v.pt k.ψ).eventually (Metric.ball_mem_nhds (ε := k.a / 20) _ (by positivity))).exists_gt
  obtain ⟨V, v, δ, d, h⟩ := eventually_thin.1 ((k.ψ.inside_lower pos).margin_right.and (thin_support (interior_mem_nhds.2 𝓜.S.nhd_mem)))
  obtain ⟨β, one, supp, le⟩ := exists_profile_nhds v
  have top : (δ • β) 1 = δ := by rw [Divisor.smul_apply, one.self_of_nhds, max_eq_left d.le, mul_one]
  obtain ⟨margin, small⟩ := h (δ • β) (fun z => d.ne (by rwa [z] at top)) (fun _ m => supp (right_ne_zero_of_mul m)) fun u => by
    rw [Divisor.smul_apply, max_eq_left d.le]; exact mul_le_of_le_one_right d.le (le u)
  have f := k.fits.fits k.mem
  have room : 0 < k.a / 20 - exc (k.T.K 𝓜.v.pt (k.ψ.lower η)) k.B := sub_pos.2 ((excess_le_dist₂ ..).trans_lt near)
  refine ⟨_, half_pos (mul_pos room d), fun g => ?_⟩
  have z := (Cell.Vanishes.piece (N := ⊤) (A := k.B) (r := k.a / 20) (𝓜.v.vanishes_K k.mem f (f.lower η) margin)).map
    (Cell.carries_act 𝓜.v 𝓜.field_eq (σ := tr 𝓜 g) (𝓜.act_translate rfl))
    (subset_interior_iff_mem_nhdsSet.1 ((tsupport_smul_subset _ _).trans small))
  rw [Cell.map, (tr 𝓜 g).map_top] at z
  refine ⟨_, z, (half_lt_self (mul_pos room d)).trans_eq ?_⟩
  rw [Scaling.app_apply, map_one, Divisor.smul_apply, top, max_eq_left room.le, Scaling.inner_scale, one_mul]

structure Sharp where
  d : k.Diagonal (k.a / 100)
  T : Frame 𝓜.Fn 𝔾 𝓜.P
  (α Ψ : Profile 𝔾)
  ε : ℝ
  L : Lagrange 𝓜.v T α Ψ {u | dist (tr 𝓜 u k.B) k.B ≤ k.a / 100} ε
  mem : T ∈ 𝓜.v.frames
  fits : R.Fits T α
  ne_zero : α ≠ 0
  fits' : R.Fits L.T' L.β
  small : ε ≤ 1 / 100
  support : tsupport Ψ ⊆ Set.range G.toGt
  area : 99 / 100 ≤ Ψ.area
  cls : Forward ((101 / 100 : ℝ) • 𝓜.v.H - 𝓜.v.variety.cls (𝓜.v.pad T α))
  t : ℝ≥0
  crude {x} (𝓢 : Setting 𝓜 x) (φ) : Within 𝓢 (t • d.ρ⁻¹.toNNReal • plain 𝓢 (𝓜.act φ d.A)) (Z.exp φ.1.1 / 100)
  vanishes (g) : ∃ E, (Cell.smul t (k.cell g)).Vanishes 𝓜.v E ∧ ε < E 1

theorem Kernel.nonempty_sharp : Nonempty (Sharp k) := by
  have a := k.pos
  obtain ⟨d⟩ := k.nonempty_diagonal (ε := k.a / 100) (by positivity)
  have r := d.pos
  obtain ⟨C, big, crude⟩ := exists_plain d.isSlim (r.trans_le d.le_excess_top)
  obtain ⟨c, pos, cell⟩ := k.exists_vanishes
  obtain ⟨t, eq⟩ : ∃ t : ℝ≥0, t = d.ρ / (100 * C) := ⟨⟨_, by positivity⟩, rfl⟩
  have pt : (0 : ℝ) < t := eq ▸ by positivity
  obtain ⟨T, m, w⟩ := 𝓜.v.exists_frame one_pos
  have near := (𝓜.v.tower.tendsto_pad m).const_sub ((101 / 100 : ℝ) • 𝓜.v.H)
  rw [← sub_smul] at near
  let y := (Classical.arbitrary Special).point
  obtain ⟨α, ⟨Ψ, supp, area, L, β⟩, fits, ne, near⟩ := ((exists_lagrange 𝓜.v (H := G.toGt.range) G.isOpenEmbedding_toGt.isOpen_range (𝓜.rational y)
    ((𝓜.dense_G y).mono fun _ ⟨g, e⟩ => ⟨_, ⟨g, rfl⟩, e⟩) m (eventually_dist_tr (ε := k.a / 100) k.B (by positivity))
    (ε := min (1 / 100) (t * c)) (by positivity) (thin_fits R)).and_eventually
      ((thin_fits R T).and (thin_ne_zero.and ((near.eventually (eventually_forward (by linarith))).filter_mono Level.thin_bot.ge)))).exists
  refine ⟨d, T, α, Ψ, _, L, m, fits, ne, β, min_le_left .., supp, by grw [← area, w, min_le_left]; norm_num, near, t,
    fun 𝓢 φ => (((crude 𝓢 φ).smul _).smul t).mono (le_of_eq ?_), fun g => let ⟨E, z, l⟩ := cell g; ⟨_, z.smul t, ?_⟩⟩
  · rw [Real.coe_toNNReal _ (by positivity), eq]; field_simp
  · rw [Divisor.smul_apply, max_eq_left pt.le]; exact min_lt_of_right_lt (mul_lt_mul_of_pos_left l pt)

namespace Sharp
variable {k} (s : Sharp k)

def A : 𝓜.Fn.Sub Unit := s.T.K 𝓜.v.pt s.α
def A' : 𝓜.Fn.Sub Unit := s.L.T'.K 𝓜.v.pt s.L.β

def ρ : ℝ := s.T.unit * s.α.area
def ρ' : ℝ := s.L.T'.unit * s.L.β.area

theorem pos : 0 < s.ρ := mul_pos s.T.unit_pos (area_pos.2 s.ne_zero)
theorem pos' : 0 < s.ρ' := mul_pos s.L.T'.unit_pos (area_pos.2 s.L.ne_zero)

theorem on_A : On s.T.sites s.A := s.T.on_K ..
theorem on_K (E) : On s.T.sitesᶜ (s.L.T'.K 𝓜.v.pt E) := On.compl (s.L.T'.on_K ..) s.L.sites

structure Bump (γ : 𝔾) (j : Fin s.L.n) (E : Profile 𝔾) : Prop where
  close : dist (tr 𝓜 γ k.B) (tr 𝓜 (s.L.g j) k.B) ≤ k.a / 100
  unit : 99 / 100 * (s.ρ * s.ρ') ≤ exc (s.L.Z j) (tr 𝓜 γ s.A ⊔ s.A')
  le : ∀ i ≠ j, s.L.Z i ≤ tr 𝓜 γ s.A ⊔ s.L.T'.K 𝓜.v.pt E
  vanishes {χ : Profile 𝔾} : tsupport χ ⊆ s.L.V → (∀ u, χ u ≤ 1) → 𝓜.v.Vanishes (s.Ψ γ • χ) (s.L.T'.K 𝓜.v.pt E) s.A'

theorem exists_bump {γ} (m : γ ∈ tsupport s.Ψ) : ∃ j E, s.Bump γ j E := by
  obtain ⟨j, E, close, fits, unit, le, margin⟩ := s.L.cover m
  rw [← 𝓜.v.act_K γ s.mem, ← tr_eq] at unit le
  refine ⟨j, E, ?_, le_trans ?_ (unit.trans_eq ?_), fun i n => (le i n).trans (sup_le_sup inf_le_left inf_le_right), fun {χ} a b =>
    𝓜.v.vanishes_K s.L.mem fits s.L.fits (margin_mono (margin χ a b) le_rfl (le_def.2 fun u => ?_) le_rfl)⟩
  · rwa [Set.mem_ofPred, ← (tr 𝓜 (s.L.g j)).dist_eq, ← (tr 𝓜).mul_apply, inv_mul_cancel_right] at close
  · exact mul_le_mul_of_nonneg_right (by linarith [s.small]) (mul_pos s.pos s.pos').le
  · have l : tr 𝓜 γ (s.T.K 𝓜.v.pt s.α) ≤ s.T.space := by rw [tr_eq, 𝓜.v.act_K γ s.mem]; exact s.T.K_le _ _
    rw [← sup_comm (s.T.space ⊓ _), ← sup_inf_assoc_of_le _ (inf_le_of_right_le (s.L.T'.K_le _ _)), inf_sup_assoc_of_le _ l, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂,
      inf_right_comm, ← inf_assoc, inf_of_le_left (s.L.le j), sup_comm]; rfl
  · exact mul_le_mul_of_nonneg_right (max_le_max (by linarith [s.L.pos]) le_rfl) (χ.nonneg u)

def order (π : Path 𝓜) (φ : W.pairs) : ℝ≥0∞ := ⨅ j,
  .ofReal (s.ρ * (95 / 100 * s.ρ'))⁻¹ * ordOf (97 / 100 * (s.ρ * s.ρ')) (π.share (s.L.Z j) (𝓜.act φ s.A ⊔ s.A')) +
    s.t * (.ofReal s.d.ρ⁻¹ * ordOf (s.d.ρ * (k.a / 6)) (π.share s.d.D (𝓜.act φ s.d.A ⊔ tr 𝓜 (s.L.g j) k.B)))

theorem eventually_order_le : ∀ᶠ q in near R ×ˢ large W, ∀ {γ j E}, s.Bump γ j E → (∀ X ∈ contactElements R, q.1.y (tr 𝓜 γ X) = q.1.y (𝓜.act q.2 X)) →
    98 / 100 * (s.ρ * s.ρ') ≤ exc (q.1.y (s.L.Z j)) (q.1.y (tr 𝓜 γ s.A ⊔ s.A')) →
      s.order q.1 q.2 ≤ s.t * ordOf (k.a / 4) (q.1.far (tr 𝓜 (s.L.g j) k.B)) := by
  have e : 0 < s.ρ * s.ρ' / 200 := div_pos (mul_pos s.pos s.pos') (by simp)
  filter_upwards [eventually_all.2 fun j => s.d.eventually_ordOf (s.L.g j), frozen_gap (X := s.A) (frame_kernel_mem_slim s.mem s.fits) e,
    (eventually_gap (X := s.A') (frame_kernel_mem_slim s.L.mem s.fits') e).prod_inl _] with ⟨π, φ⟩ crude slow fast γ j E b slip unit
  have zero : ordOf (97 / 100 * (s.ρ * s.ρ')) (π.share (s.L.Z j) (𝓜.act φ s.A ⊔ s.A')) = 0 := by
    refine bot_unique (iSup₂_le fun θ p => (ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos p.le (sub_nonpos.2 ?_))).le)
    have i (φ) : Indep (𝓜.act φ s.A) s.A' := ⟨_, (𝓜.act φ).on s.on_A, s.on_K _⟩
    replace unit := unit.trans (π.flat ..)
    rw [π.y.map_sup_of_indep (Q := tr 𝓜 γ s.A) (i _), slip s.A (frame_kernel_mem_slim s.mem s.fits), red.map_sup_of_indep (π.y.indep (i _))] at unit
    grw [excess_triangle₄ _ (red (π.x (𝓜.act φ s.A)) ⊔ red (π.x s.A')), excess_sup_sup] at unit
    have swap (X : 𝓜.Fn.Sub Unit) : exc (red (π.x X)) (red (π.y X)) = π.gap X := by simp [Path.gap, excess_swap₂ (red (π.y X))]
    rw [swap, swap] at unit
    grw [Path.share, ← red_le_excMod, ← π.const (s.L.const j), π.x.map_sup_of_indep (i _), red.map_sup_of_indep (π.x.indep (i _))]
    linarith
  refine iInf_le_of_le j ?_
  rw [zero, mul_zero, zero_add]
  exact mul_le_mul' le_rfl (crude j γ ((dist_eq_zero.2 (slip _ s.d.isSlim)).trans_le (by linarith [mul_pos s.d.pos k.pos])) b.close).2

theorem eventually_le_order : ∀ᶠ q in near R ×ˢ large W, ∀ {γ j E}, s.Bump γ j E → (∀ X ∈ contactElements R, q.1.y (tr 𝓜 γ X) = q.1.y (𝓜.act q.2 X)) →
    ∀ z : Galois.Point 𝓜.Fn q.1.L, (∀ i, z (s.L.Z i) = q.1.x (s.L.Z i)) → exc (z (tr 𝓜 γ s.A)) (q.1.y (tr 𝓜 γ s.A)) ≤ s.ρ * s.ρ' / 100 / 2 →
      exc (q.1.y (tr 𝓜 (s.L.g j) k.B)) (z (tr 𝓜 (s.L.g j) k.B)) ≤ k.a / 20 →
        .ofReal (95 / 100 * s.ρ')⁻¹ * ordOf (95 / 100 * s.ρ') (excMod · (z (s.L.T'.K 𝓜.v.pt E)) (q.1.x s.A')) ⊓
          s.t * ordOf (k.a / 20) (excMod · (z (tr 𝓜 (s.L.g j) k.B)) (q.1.x (tr 𝓜 (s.L.g j) k.B))) ≤ s.order q.1 q.2 := by
  have r := s.pos; have r' := s.pos'
  filter_upwards [eventually_all.2 fun j => s.d.eventually_ordOf (s.L.g j), eventually_all.2 fun j => k.eventually_inf_le (s.L.g j) (A := s.A)
    (frame_kernel_mem_slim s.mem s.fits) (ε := s.ρ * s.ρ' / 100) (by positivity) (C := s.ρ * (95 / 100 * s.ρ') * (s.t + 1)) (by positivity)]
    with ⟨π, φ⟩ crude sharp γ j E b slip z const slow fast
  have h := ordOf_le_ordOf (r := k.a / 20) (r' := k.a / 10) (f := (excMod · (z (tr 𝓜 (s.L.g j) k.B)) (π.x (tr 𝓜 (s.L.g j) k.B))))
    (g := π.far (tr 𝓜 (s.L.g j) k.B)) zero_le_one fun θ p _ => by
      grw [Path.far, excMod_triangle (π.y _) (z (tr 𝓜 (s.L.g j) k.B)), reducedExcess_le_excess (π.y _), fast]; linarith
  rw [ENNReal.ofReal_one, one_mul] at h
  refine (inf_le_inf le_rfl (mul_le_mul' le_rfl h)).trans (le_iInf fun i => ?_)
  obtain rfl | ne := eq_or_ne i j
  · exact inf_le_of_right_le (le_add_left (mul_le_mul' le_rfl
      (crude i γ ((dist_eq_zero.2 (slip _ s.d.isSlim)).trans_le (by linarith [mul_pos s.d.pos k.pos])) b.close).1))
  have space := tr_const γ (𝓜.v.const_space s.mem)
  have key := sharp j z s.T.on_space s.on_A ((tr 𝓜 γ).on s.on_A) (s.on_K E) (s.on_K s.L.β) (((tr 𝓜 γ).mono (s.T.K_le _ _)).trans_eq space)
    ((s.L.le i).trans inf_le_left) (b.le i ne) (const i) (slip s.A (frame_kernel_mem_slim s.mem s.fits) ▸ slow) (95 / 100 * s.ρ')
  rw [show exc (z s.T.space) _ = s.ρ from space ▸ (z.comp (tr 𝓜 γ).toPoint).isValue.excess_kernel_of_isValue s.mem (s.fits.fits s.mem),
    show s.ρ * _ + 2 * _ = 97 / 100 * (s.ρ * s.ρ') by ring] at key
  refine le_add_right (le_trans ?_ (mul_le_mul' le_rfl key))
  rw [mul_min, ← mul_assoc (ENNReal.ofReal _), ← mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel_left₀ (by positivity), mul_inv_rev s.ρ, inv_mul_cancel_right₀ r.ne']
  exact inf_le_inf le_rfl (mul_le_mul' (ENNReal.ofReal_coe_nnreal.ge.trans (ENNReal.ofReal_le_ofReal (by simp))) le_rfl)

end Sharp

end SteinbergRankThree.Gauss.Count
