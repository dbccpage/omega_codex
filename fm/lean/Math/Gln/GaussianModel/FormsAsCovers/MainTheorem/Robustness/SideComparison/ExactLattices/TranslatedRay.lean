import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ExactLattices.LatticeQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.FasterModelRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.SlowerModelLevels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.TestRayHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.FullNorm

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Whole.Data
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Polytopes
open Covers (Cvx In cvx Turning)
open Summit.Transport (Dom IsAmple cost)
open FormsAsCovers.Cover.Model (Special)
open FormsAsCovers.Blur.True (thetas)
open Diagonal (IsLarge flatGroundFieldEmbedding)
open scoped Pointwise NNReal Grand.Volume
variable {P : Type} [Divisors P] {d n N k K : ℕ} [NeZero d] {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready L n} (D : Data X c) {H : (convex P).Convex}
open Join (fibre)
variable {γ : Special n} {h : P → ℝ}

omit [NeZero (2 * frank n - 2)] in
theorem exists_G_turn (χ : Chain n) (g : GL (Fin n) 𝔸) : ∃ k, ∀ φ ∈ thetas n, (g⁻¹ • χ).G φ = χ.G (g • φ) + k := by
  obtain e | ⟨ψ, i⟩ := (thetas n).eq_empty_or_nonempty; · simp [e]
  exact ⟨(g⁻¹ • χ).G ψ - χ.G (g • ψ), fun φ m => by simp only [Chain.smul_G, m.2.1, m.2.2, i.2.1, i.2.2, inv_inv]; ring⟩

theorem polar_turn {g : c.𝔾} (e : resGL n γ.toGL = g.1⁻¹) (κ : ℚ) (j i) :
    ((1 - κ : ℝ) • D.π (c.Θ.Q D.χ j) + D.tilt κ i g) ∘ D.turn γ = D.π (c.Θ.polar D.χ (resGL n γ.toGL) j κ 0 i) := funext fun p => by
  obtain ⟨k, G⟩ := exists_G_turn (D.χ (D.pr p)) (resGL n γ.toGL)
  have χ : D.χ (D.pr (D.turn γ p)) = (resGL n γ.toGL)⁻¹ • D.χ (D.pr p) := by rw [D.pr_action, D.χ_smul, map_inv, map_inv]
  have low : sInf (((resGL n γ.toGL)⁻¹ • D.χ (D.pr p)).G '' c.Θ.Φ j) = sInf ((D.χ (D.pr p)).G '' (resGL n γ.toGL • c.Θ.Φ j)) + k := by
    refine .trans (congrArg _ ?_) ((OrderIso.addRight k).map_csInf' ((c.Θ.nonempty j).smul_set.image _) ((c.Θ.finite j).smul_set.image _).bddBelow).symm
    rw [← image_smul, image_image, image_image]; exact image_congr fun φ m => G φ (c.Θ.subset j m)
  have back := G _ (smul_mem_thetas (Blur.True.absDet_special _ (c.le g.2)) (c.Θ.mem 0))
  rw [show resGL n γ.toGL • g.1 • c.Θ.γ 0 = c.Θ.γ 0 by rw [e, inv_smul_smul]] at back
  simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, LinearMap.funLeft_apply, Thetas.polar, Thetas.Q, Thetas.div, Polytopes.hull, pole, χ, ← c.terms,
    map_sub, low, back, G _ (c.Θ.mem _)]
  ring

def turning (m : γ ∈ D.labels) (same : SameDegrees H H (D.turn γ)) : Turning X D.slow H (D.turn γ) := ⟨D.shift m, same, (Diagonal.Seeds.twice (D.label γ)).toRingHom, fun s =>
  (UltraPower.map_mk ..).trans (UltraPower.mk_congr Variety.late (Eventually.filter_mono Nat.hyperfilter_le_atTop ((D.shift_ring m).mono fun _ k => (k s).symm)))⟩

theorem isTurn (m : γ ∈ D.labels) : Values.IsTurn (D.shift m) := ⟨⟨_, D.shift_ring m⟩, D.shift_const m, D.shift_smul m⟩

theorem large_turn (m : γ ∈ D.labels) (large : IsLarge h) : IsLarge (h ∘ D.turn γ) :=
  let ⟨t, z, l⟩ := ((eventually_gt_atTop 0).and (large.eventually_le ((D.shift (inv_mem m)).isPull.convex Divisors.majorant_mem))).exists
  ⟨t, z, fun p => le_of_eq_of_le (congrArg majorant (congrFun ((D.turn_mul γ γ⁻¹).symm.trans (by rw [mul_inv_cancel, D.turn_one] : _ = id)) p).symm) (l (D.turn γ p))⟩

theorem turn_base (m : h ∈ D.bases) (γ) : h ∘ D.turn γ = h := m.1.fixed fun _ => γ

theorem origin_unit (g t) : (Join.origins D g t).2 ∈ X.self.secs 0 ∧ (Join.origins D g t).2 * (Join.origins D g (-t)).2 = 1 := by
  obtain ⟨m, φ, eq, val⟩ := D.scalar D.labels.one_mem (c.mem 0)
  have := Far.Halves.scalar_mem (X := X) (t • φ)
  rw [eq, D.label_one] at this
  refine ⟨Summit.Model.Over.IsCleared.sections_le_of_le (fun p => ?_) (mem_of_eq_of_mem (congrArg D.hosts.fn ?_) this), (Join.originUnit D.hosts.fn t).val_inv⟩
  · simp [map_rat_smul, val, c.terms]
  rw [Far.Halves.Kept.letter, map_one, mul_one]

theorem eventually_zeros : ∀ᶠ H in Summit.Fibres.polars P, ∀ x, D.zeros x ∈ Deg H := have := D.countable; eventually_countable_forall.2 fun _ =>
  Summit.Fibres.polars_mem (Submodule.subset_span (Divisors.sup_mem (D.toModel.isPull.convex (isHull_hull D.shtukas.units (c.Θ.finite _).smul_set (c.Θ.nonempty _).smul_set _).convex)
    (convex P).Convex.zero_mem))

theorem large_mono {h' : P → ℝ} (le : h ≤ h') : IsLarge h → IsLarge h' := .imp fun _ k => ⟨k.1, k.2.trans (smul_le_smul_of_nonneg_left le k.1.le)⟩

theorem large_smul {y : ℝ} (pos : 0 < y) : IsLarge h → IsLarge (y • h) | ⟨t, z, l⟩ => ⟨t / y, by positivity, by rwa [smul_smul, div_mul_cancel₀ _ pos.ne']⟩

theorem exists_fixed {v Z : Deg H} (am : IsAmple (X.self.all.rich H) v) (cv : Cvx Z) (a) : ∃ k ≥ (1 : ℝ), ∀ M ≥ (2 : ℝ), ∀ M' ≥ M - 1, In k (v + M' • Z) (a + M • Z) := by
  obtain ⟨k, two, (dom : In k v a)⟩ := ((eventually_ge_atTop 2).and (am.eventually a)).exists
  exact ⟨k, by linarith, fun M l M' l' => ⟨(dom.1.add (cv.smul (x := k * M' + M) (by nlinarith))).congr, (dom.2.add (cv.smul (x := k * M' - M) (by nlinarith))).congr⟩⟩

variable {D} (p : PolarisationData D H)

theorem large_ray (large : IsLarge p.h.1) {M : ℝ} (z : 0 ≤ M) : IsLarge (fibre p + M • p.Z).1 ∧ IsLarge (p.Q + p.h + M • p.Z).1 :=
  have base := smul_nonneg z (nonneg p.base)
  ⟨large_mono (le_add_of_nonneg_right base) (Join.large_fibre large), large_mono (le_add_of_le_of_nonneg (le_add_of_nonneg_left fun _ => c.Θ.Q_nonneg D.χ _ _) base) large⟩

theorem deg_ray (e : Turning X D.slow H (D.turn γ)) (v) (M : ℝ) : e.deg (v + M • p.Z) = e.deg v + M • p.Z :=
  Subtype.ext (congrArg (v.1 ∘ D.turn γ + M • ·) (D.turn_base p.base γ))

variable (D) in
theorem exists_under : ∃ β ∈ D.small, ∀ x > (0 : ℝ), ∀ᶠ j in atTop, ∀ {H} (p : PolarisationData D H), p.j = j → IsLarge p.h.1 → ∀ᶠ ξ : ℝ in 𝓝[>] 0,
    ∀ γ ∈ β, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Inner.Cover X} {o term idx} {v : InteriorAlongRays.Degs C}, InteriorAlongRays.IsPolar D.χ c.Θ D.π 𝒰 C p.j o p.Z term idx →
    (∀ i, IsConvex (v i).1 ∧ (v i).1 = (fibre p).1 ∘ D.turn γ) → Inner.Slight 𝒰 C fun i => ξ • (v i).1 - x • (C i).e.1 :=
  D.exists_close.imp fun β => .imp_right fun close x x0 => (close x x0).exists.elim fun κ close => close.mono fun j close H p e large => by
    subst e
    obtain ⟨y, close, (y0 : 0 < y)⟩ := (close.and self_mem_nhdsWithin).exists
    obtain ⟨M, M0, le⟩ := ((eventually_gt_atTop 0).and (IsLarge.eventually_le (H := majorant) ⟨1, one_pos, (one_smul ..).ge⟩ (Join.ample_fibre p).nef)).exists
    filter_upwards [Ioc_mem_nhdsGT (div_pos y0 M0)] with ξ m γ mem ι 𝒰 C o term idx v polar k
    refine (close polar p.base γ mem _ (.head _) (fun i => (C i).q + ξ • v i) fun i => ⟨IsConvex.add (C i).q_nef ((k i).1.const_mul m.1.le), ?_⟩).3.le fun _ _ => by dsimp; linarith only
    rw [sub_self, map_zero, sub_zero, Submodule.coe_add, add_sub_cancel_left, Submodule.coe_smul, (k i).2]
    refine ⟨(neg_nonpos.2 (nonneg p.base)).trans (smul_nonneg m.1.le fun q => (Join.large_fibre large).nonneg (D.turn γ q)), fun q => (mul_le_mul_of_nonneg_left (le (D.turn γ q)) m.1.le).trans ?_⟩
    exact (mul_assoc ..).ge.trans (mul_le_mul ((le_div_iff₀ M0).1 m.2) (le_add_of_nonneg_left (majorant_pos q).le) (majorant_pos _).le y0.le)

end FormsAsCovers.Summit.Robustness.Whole.Data
