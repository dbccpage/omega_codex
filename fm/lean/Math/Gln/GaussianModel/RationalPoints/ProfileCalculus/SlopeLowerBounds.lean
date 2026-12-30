import Gln.GaussianModel.RationalPoints.ProfileCalculus.AbelTheorem
import Gln.GaussianModel.RationalPoints.ProfileCalculus.Crossing
import Gln.GaussianModel.RationalPoints.TestFunctions.Main

noncomputable section
namespace GaussianFoundations.Points
open Lin.Sub Rules Filter Topology MeasureTheory GaussianFoundations.Flow
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {A P R U β φ χ : Z → ℝ} {a a' m m' s s' t w ε : ℝ} {z : Z}

def thinAt (z : Z) : Filter (Z → ℝ) := ⨅ δ > 0, 𝓟 {β | Smooth β ∧ Thin δ z β}

theorem hasBasis_thinAt (z : Z) : (thinAt z).HasBasis (0 < ·) fun δ => {β | Smooth β ∧ Thin δ z β} :=
  hasBasis_biInf_principal' (fun _ p _ q => ⟨_, lt_min p q, fun _ h => ⟨h.1, h.2.mono (min_le_left ..)⟩, fun _ h => ⟨h.1, h.2.mono (min_le_right ..)⟩⟩)
    ⟨1, one_pos⟩

namespace thinAt

theorem thin (p : 0 < ε) : ∀ᶠ β in thinAt z, Thin ε z β := (hasBasis_thinAt z).eventually_iff.2 ⟨ε, p, fun _ h => h.2⟩
theorem smooth : ∀ᶠ β in thinAt z, Smooth β := (hasBasis_thinAt z).eventually_iff.2 ⟨1, one_pos, fun _ h => h.1⟩

theorem mass_lt (p : 0 < ε) : ∀ᶠ β in thinAt z, mass β < ε :=
  let ⟨_, q, h⟩ := Thin.mass_le Z (half_pos p); (thin q).mono fun β t => (h z β t).trans_lt (half_lt_self p)

theorem support {p : Z → Prop} (h : ∀ᶠ x in 𝓝 z, p x) : ∀ᶠ β in thinAt z, ∀ x, β x ≠ 0 → p x :=
  let ⟨_, q, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h; (thin q).mono fun _ t _ n => h (t.near n)

theorem le (c : Continuous φ) (n : 0 ≤ φ) (p : 0 < φ z) : ∀ᶠ β in thinAt z, β ≤ φ := by
  filter_upwards [thin (half_pos p), support ((c.tendsto z).eventually_const_le (half_lt_self p))] with β t h x
  by_cases e : β x = 0
  exacts [e ▸ n x, (t.le x).trans (h x e)]

theorem disjoint (n : 0 ≤ φ) (h : z ∉ tsupport φ) : ∀ᶠ β in thinAt z, β ⊓ φ = 0 := by
  filter_upwards [smooth, support (notMem_tsupport_iff_eventuallyEq.1 h)] with β s h
  ext x; by_cases e : β x = 0
  · simpa [e] using n x
  · simpa [h x e] using s.2 x

theorem mean {f : Z → ℝ} (c : Continuous f) (p : 0 < ε) : ∀ᶠ β in thinAt z, |(∫ x, β x * f x) - mass β * f z| ≤ mass β * ε := by
  filter_upwards [thin one_pos, support ((c.tendsto z).eventually (Metric.closedBall_mem_nhds _ p))] with β t h
  rw [mass, ← integral_mul_const, ← integral_mul_const, ← integral_sub (by simpa only [mul_comm] using t.1.integrable_mul c) (t.1.2.mul_const _)]
  refine norm_integral_le_of_norm_le (G := ℝ) (t.1.2.mul_const _) (.of_forall fun x => ?_)
  by_cases e : β x = 0; simp [e]
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg (t.1.1 x)]; exact mul_le_mul_of_nonneg_left (h x e) (t.1.1 x)

theorem comass (p : 0 < ε) : ∀ᶠ β in thinAt z, |comass β - mass β * Z.exp z| ≤ mass β * ε :=
  (mean Z.continuous_exp p).mono fun β h => by simpa only [Rules.comass, mul_comm (β _)] using h

theorem frequently_pos (lie : Z.Lie) : ∃ᶠ β in thinAt z, 0 < mass β := by
  refine (hasBasis_thinAt z).frequently_iff.2 fun δ p => ?_
  obtain ⟨ψ, s, k, sub, le, one⟩ := exists_smooth_bump lie isCompact_singleton Metric.isOpen_ball (Set.singleton_subset_iff.2 (Metric.mem_ball_self (x := z) p))
  have q := s.profile.isProfile k
  exact ⟨δ • ψ, ⟨s.smul p.le, q.smul p.le, fun x => mul_le_of_le_one_right p.le (le x),
    fun n => le_of_lt (sub (subset_tsupport _ (right_ne_zero_of_mul n)))⟩, by simpa [p] using mass_pos q s.continuous (one z rfl ▸ one_pos)⟩

end thinAt

variable (c) in
def LayerAbove (φ β : Z → ℝ) (a s : ℝ) : Prop := ∀ (F : Axis c) {w}, mass φ + a ≤ w → w ≤ F.width →
  SlopesGe 0 (F.K (φ + β) ⊓ F.T w) (F.K φ ⊓ F.T w) (s - comass φ)

theorem LayerAbove.mono (h : LayerAbove c φ β a s) (l : a ≤ a') (l' : s' ≤ s) : LayerAbove c φ β a' s' :=
  fun F _ m k => (h F (by linarith) k).mono (by linarith)

variable [c.Spectral] [c.spectrum.Growth]

theorem Axis.subquotient_of_smooth (F : Axis c) (q : Smooth φ) (b : Smooth β) (w : ℝ) : IsSubbundlePair (F.K (φ + β) ⊓ F.T w) (F.K φ ⊓ F.T w) :=
  ⟨F.bundle_kernel_inf_truncation (q.add b) w, F.bundle_kernel_inf_truncation q w, inf_le_inf_right _ (F.K_anti q.profile (q.add b).profile (le_add_of_nonneg_right b.2))⟩

theorem Axis.slopesGe_abel (F G : Axis c) (r : Smooth R) (p : c.spectrum.Principal R) (q : Smooth φ) (b : Smooth β) (l : w + mass R ≤ F.width)
    (l' : w ≤ G.width) : SlopesGe 0 (F.K (R + φ + β) ⊓ F.T (w + mass R)) (F.K (R + φ) ⊓ F.T (w + mass R)) (s - comass (R + φ)) ↔
      SlopesGe 0 (G.K (φ + β) ⊓ G.T w) (G.K φ ⊓ G.T w) (s - comass φ) := by
  have h := Matched.K (F := F) (G := G) (w := w) r.profile (q.add b).profile; have k := Matched.K (F := F) (G := G) (w := w) r.profile q.profile
  have u := G.subquotient_of_smooth q b w
  rw [slopesGe_iff (F.subquotient_of_smooth (r.add q) b _), slopesGe_iff u, ← mul_le_mul_iff_right₀ F.width_pos, ← mul_le_mul_iff_right₀ G.width_pos (c := 0),
    mul_zero, mul_zero, add_assoc, r.profile.comass_add q.profile, show -(s - (comass R + comass φ)) = -(s - comass φ) + comass R by ring]
  have e (X Y : L.Sub Unit) t := eq_sub_of_add_eq' (sub_eq_iff_eq_add.1 (h0_sub_h1 X Y t)).symm
  refine Eq.to_iff (congrArg (· ≤ (0 : ℝ)) ?_)
  rw [e, e]
  linear_combination h.h0_eq r p l l' k u (-(s - comass φ)) - h.ht_eq r p l l' u.1 + k.ht_eq r p l l' u.2 +
    (-(s - comass φ) + comass R) * (h.rk_eq r l l' - k.rk_eq r l l')

namespace LayerAbove

theorem congr (h : LayerAbove c φ β a s) (p : Smooth φ) (q : Smooth χ) (b : Smooth β) (e : c.spectrum.Principal (χ - φ)) : LayerAbove c χ β a s := by
  intro F w m l
  obtain ⟨R, r, pr, le⟩ := c.spectrum.exists_principal_ge e.1
  obtain ⟨R', r', pr', e⟩ : ∃ R', Smooth R' ∧ c.spectrum.Principal R' ∧ R' + φ = R + χ :=
    ⟨_, ⟨(pr.add e).1, fun z => neg_le_iff_add_nonneg'.1 (abs_le.1 (le z)).1⟩, pr.add e, by ring⟩
  have μ := congrArg mass e; rw [r.profile.mass_add q.profile, r'.profile.mass_add p.profile] at μ
  have := r'.profile.mass_nonneg
  obtain ⟨G, k, -⟩ := Axis.exists_wide c Set.countable_empty (w + mass R)
  have g := (G.slopesGe_abel G (w := w + mass R - mass R') r' pr' p b (by linarith) (by linarith)).2 (h G (by linarith) (by linarith))
  rwa [sub_add_cancel, e, G.slopesGe_abel F r pr q b k l] at g

theorem margin (h : LayerAbove c φ β a s) (p : Smooth φ) (q : Smooth χ) (b : Smooth β) (n : 0 ≤ a) (e : c.spectrum.Margin (χ - φ) m m') :
    LayerAbove c χ β (a + m) (s - m') := by
  intro F w r l
  obtain ⟨M, pM, μ, ν, e⟩ := e
  have sq := F.subquotient_of_smooth q b w; have o := q.profile
  refine (step_eq_right sq).1 (F.eq_of_le (step_le sq _) (le_of_forall_pos_le_add fun ε pos => ?_))
  obtain ⟨u, ⟨⟨k, -⟩, -, le⟩, small⟩ := exists_mass_le
    (U := {u | (Profile u ∧ Continuous u) ∧ u ≤ M ∧ F.K (χ + u) ⊓ F.T w ≤ step (F.K (χ + β) ⊓ F.T w) (F.K χ ⊓ F.T w) (s - m' - comass χ)})
    (fun u ⟨⟨k, i⟩, j, le⟩ u' ⟨⟨k', i'⟩, j', le'⟩ => ⟨⟨k.inf k', i.inf i'⟩, inf_le_of_left_le j, by
      rw [add_inf, F.K_inf (o.add k) (o.add k') _ l]
      · exact sup_le le le'
      · grw [← add_sup, o.mass_add (k.sup k'), (k.sup k').mass_mono pM (sup_le j j')]; linarith⟩) (fun _ h => h.1)
    (fun z => (e z).imp fun u ⟨k, j, z, i⟩ => ⟨⟨⟨k.profile, k.continuous⟩, j, by
      have g := h.congr p (q.add k) b (by rwa [add_sub_right_comm]) F (by grw [o.mass_add k.profile, k.profile.mass_mono pM j]; linarith) l
      refine (g.mono ?_).le_step sq (F.subquotient_of_smooth (q.add k) b w) (le_trans ?_ (le_step sq _)) (F.subquotient_of_smooth q k w).3
      · grw [o.comass_add k.profile, k.profile.comass_mono pM j]; linarith
      · rw [add_right_comm]; exact (F.subquotient_of_smooth (q.add b) k w).3⟩, z⟩) pos
  have := F.width_pos
  grw [← le, F.rk_K_T o l, F.rk_K_T (o.add k) l, o.mass_add k]
  exact max_le (by linarith [le_max_left (w - (mass χ + mass u)) 0]) (by positivity)

variable (c) in
theorem zero (p : 0 < a) (lt : s < Z.exp z * a) : ∀ᶠ β in thinAt z, LayerAbove c 0 β a s := by
  obtain ⟨G, k, -⟩ := Axis.exists_wide c Set.countable_empty a
  obtain ⟨δ, q, h⟩ := G.factor.slopesGe_jets p k ((div_lt_iff₀' (Z.exp_pos z)).2 lt)
  filter_upwards [thinAt.thin q, thinAt.smooth, thinAt.mass_lt p] with β t b small F w m l
  have h := h z β t (G.K_eq t.1 ▸ G.bundle_kernel b)
  rw [← G.K_eq t.1, mul_div_cancel₀ _ (Z.exp_pos z).ne'] at h; rw [mass_zero, zero_add] at m
  have g := (F.slopesGe_abel G (s := s) .zero .zero .zero b (by simpa using m.trans l) k).2 (by simpa using h)
  have sq := F.subquotient_of_smooth .zero b a
  simp only [add_zero, zero_add, mass_zero, comass_zero, sub_zero, Axis.K_zero, top_inf_eq] at g sq ⊢
  refine g.of_sup sq (F.bundle_kernel_inf_truncation b w) (inf_le_inf_left _ (F.T_mono m)) (F.eq_of_le (sup_le (F.T_mono m) inf_le_right) ?_)
  have r := rk_sup_add_inf (F.T a) (F.K β ⊓ F.T w)
  rw [inf_left_comm, inf_of_le_left (F.T_mono m)] at r
  linear_combination -F.width * r + (F.rk_T l).trans (max_eq_left (by linarith)) - (F.rk_T (m.trans l)).trans (max_eq_left p.le) +
    (F.rk_K_T b.profile (m.trans l)).trans (max_eq_left (by linarith)) - (F.rk_K_T b.profile l).trans (max_eq_left (by linarith))

theorem le_cross (q : Smooth P) (k : HasCompactSupport P) (lt : t < comass P + Z.exp z * mass P - 2 * c.spectrum.eval P z) :
    ∀ᶠ β in thinAt z, t * mass β ≤ c.square.cross 0 β P := by
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) (mass P + 2)
  filter_upwards [thinAt.smooth, thinAt.thin one_pos, thinAt.comass p, thinAt.mean (c.spectrum.continuous_eval q.1) p] with β b th ν e
  rw [c.spectrum.integral_eval q.1 b.1, c.spectrum.pair_comm] at e
  simp only [Square.cross, zero_add, Square.E_zero, (q.square_fin c k).2, (b.square_fin c th.1.3).2, ((b.add q).square_fin c (th.1.3.add k)).2,
    c.spectrum.energy_add b.1 q.1]
  have := b.profile.mass_nonneg; have := q.profile.mass_nonneg
  linear_combination mass β * small.le + mass P * (abs_le.1 ν).1 + 2 * (abs_le.1 e).2

theorem cross (sA : Smooth A) (kA : HasCompactSupport A) (sU : Smooth U) (kU : HasCompactSupport U) (sP : Smooth P) (within : Within P U)
    (far : z ∉ tsupport U) (p : 0 < a) (lt : t < comass P + Z.exp z * mass P - 2 * c.spectrum.eval P z) :
    ∀ᶠ β in thinAt z, LayerAbove c (A + U) β a s → LayerAbove c A β (a + mass U) (s - comass U + t) := by
  have fA := (sA.square_fin c kA).1; have fU := (sU.square_fin c kU).1; have fP := (sP.square_fin c within.1.3).1
  obtain ⟨δ, pos, fits⟩ := c.square.exists_fits within fU.1
  obtain ⟨P', d⟩ := (c.square.eventually_diagonal pos).exists
  obtain ⟨χ, -, inside, lim⟩ := d.fin.1.exists_seq
  obtain ⟨n, one⟩ := ((lim 1).eventually_const_lt d.pos).exists
  obtain ⟨δ', pos', fits'⟩ := c.square.exists_fits (inside n) d.fin.1
  have w := (inside n).adj.shift z
  obtain ⟨B', m', sB', tB', le, dis, long⟩ := ((thinAt.frequently_pos (z := z) (Zeros.Spectrum.Growth.lie c.spectrum)).and_eventually <|
    thinAt.smooth.and <| (thinAt.thin one_pos).and <| (thinAt.le w.2 w.1.1 (by simpa [Flow.shift, Flow.adj])).and <|
    (thinAt.disjoint sP.2 fun h => far (Zeros.tsupport_subset_of_le sP.2 (within.le fU.1) h)).and (le_cross (c := c) sP within.1.3 lt)).exists
  filter_upwards [thinAt.smooth, thinAt.thin pos', thinAt.disjoint sU.2 far, thinAt.mass_lt p] with β b th dis' small h F w m l
  have μ := sA.profile.mass_add sU.profile
  have g := h F (by linarith) l
  rw [add_right_comm, F.K_eq ((fA.profile.add th.1).add fU.profile), F.K_eq (fA.profile.add fU.profile), sA.profile.comass_add sU.profile] at g
  rw [F.K_eq fA.profile, F.K_eq (fA.profile.add th.1)]
  have f := fits' 1 z β th; simp only [shift_one] at f
  exact (Cross.Crossing.slopesGe ⟨fA, (b.square_fin c th.1.3).1, fU, dis'⟩ ⟨.zero, (sB'.square_fin c tB'.1.3).1, fP, dis⟩ d.fin
    (fun σ ϑ => c.square.box_le le_rfl le_rfl (mul_le_mul_of_nonneg_left (le ϑ) (inv_pos.2 (Z.exp_pos σ)).le) (f σ ϑ))
    (by simpa using fits 1 1 P' d.thin) F.factor (by rw [add_right_comm, (sA.add sU).profile.mass_add b.profile]; linarith) l m' long g).mono (by linarith)

end LayerAbove
end GaussianFoundations.Points
