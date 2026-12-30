import Gln.GaussianModel.RationalPoints.Construction.Sheaf.TranslationSlopes

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Rules Filter Topology Grid
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι κ : Type} [Finite ι] [Finite κ] {c : Curve L Z}
  [c.Spectral] [c.spectrum.Growth] {V : Vars c} {F G : Axis c} {D : Axis c → Z → ℝ} {A : L.Sub ι} {S : Set Site} {ψ : Z → ℝ} {w η : ℝ}

namespace Vars

theorem matched_sections (f : V.Fits D) (d : Disjoint V.sites F.sites) (d' : Disjoint V.sites G.sites) (h : V.Mov A) (o : On F.sitesᶜ A) (o' : On G.sitesᶜ A)
    (b : Bdl A) (p : Profile ψ) (w : ℝ) : Matched F G 0 w (V.ev D (F.Γ A) ⊓ (F.K ψ ⊓ F.T w).pow ι) (V.ev D (G.Γ A) ⊓ (G.K ψ ⊓ G.T w).pow ι) := by
  have K {φ} (p : Profile φ) : Matched F G 0 w (F.K φ ⊓ F.T w) (G.K φ ⊓ G.T w) := by simpa using Matched.K (F := F) (G := G) (w := w) .zero p
  have closed : IsClosed {x : L.Sub ι × L.Sub ι | Matched F G 0 w x.1 x.2} := IsSeqClosed.isClosed fun _ _ m t => .lim m t.fst_nhds t.snd_nhds
  have on {F : Axis c} (d : Disjoint V.sites F.sites) (o : On F.sitesᶜ A) (k) := f.on_ev (moving_shift h (offset Z k)) d.subset_compl_right (c.on_tr _ o)
  have lim {F : Axis c} (d : Disjoint V.sites F.sites) (o : On F.sitesᶜ A) : Tendsto (fun q => net (F.K ψ ⊓ F.T w) (fun k => F.K (spot q.2 k) ⊓ (F.K ψ ⊓ F.T w))
      (fun k => V.ev D (c.tr (offset Z k) A) ⊓ (F.K ψ ⊓ F.T w).pow ι) (.range ⌊q.1 / mass q.2⌋₊)) (long c) (𝓝 (V.ev D (F.Γ A) ⊓ (F.K ψ ⊓ F.T w).pow ι)) :=
    ((tendsto_subst d h o b _).inf_nhds tendsto_const_nhds).congr fun q => by
      rw [← net_eq (S := F.sites) (by in_class) (fun _ => F.on_K subset_rfl) (on d o), net, net, pow_top, top_inf_eq, inf_comm]; rfl
  refine (closed.mem_of_tendsto ((lim d o).prodMk_nhds (lim d' o')) (long_smooth.mono fun q s => matched_net (K p) (fun k => ?_) (on d o) (on d' o')) :)
  convert (K (s.profile.shift (offset Z k))).inf (K p) using 1 <;> simp only [spot] <;> order

theorem exists_sections_near (f : V.Fits D) (d : Disjoint V.sites F.sites) (d' : Disjoint V.sites G.sites) (n : Disjoint F.sites G.sites) (h : V.Mov A)
    (o : On F.sitesᶜ A) (o' : On G.sitesᶜ A) (b : Bdl A) (s : Smooth ψ) (bdl : Bdl (V.ev D (F.Γ A) ⊓ (F.K ψ ⊓ F.T w).pow ι))
    (sub : V.sites ⊆ S) (sub' : G.sites ⊆ S) (on : On S A) (p : 0 < η) :
    ∃ B, F.Off B ∧ Bdl B ∧ On S B ∧ dist (G.Γ (V.ev D (F.Γ A) ⊓ (F.K ψ ⊓ F.T w).pow ι)) (F.Γ B ⊓ (F.T w).pow ι) < η := by
  have sh := subsheaf_sections_of_bundle d h o b
  have oN : G.Off (V.ev D (F.Γ A)) := ⟨f.alg_ev (moving_of_subsheaf sh), f.on_ev (moving_of_subsheaf sh) d'.subset_compl_right (by in_class)⟩
  have oP : G.Off ((F.K ψ ⊓ F.T w).pow ι) := by in_class
  have ΓP : G.Γ ((F.K ψ ⊓ F.T w).pow ι) = F.Γ ((G.K (Z.adj ψ)).pow ι) ⊓ (F.T w).pow ι := by
    rw [Lax.map_pow, Lax.map_pow, G.Γ_inf, Axis.symm n s.isOpen, G.Γ_const (F.const_T w) (by in_class), pow_inf]
  have values := f.val_ev sh
  generalize V.ev D (F.Γ A) = N, (F.K ψ ⊓ F.T w).pow ι = P at *
  replace p : 0 < η / 3 := by positivity
  obtain ⟨q, a, e₁, e₂, e₃⟩ := (long_smooth.and <| ((tendsto_excess₂ oN).eventually_lt_const p).and <| ((tendsto_excess₂ oP).eventually_lt_const p).and <|
    Metric.tendsto_nhds.1 (tendsto_approx (Class.inf _ oN oP) bdl) _ p).exists
  have le : approx G P q ⊓ approx G N q ≤ approx G (N ⊓ P) q := by
    have i {X : L.Sub ι} (o : G.Off X) (z φ) : Indep (c.tr z X) (G.K φ) := (On.indep_compl (G.on_K subset_rfl) (c.on_tr z o.2)).symm
    simp only [net, pow_top, top_inf_eq, sup_comm (Lin.Sub.pow ..), PHom.map_inf _ oN.1 oP.1, inf_sup_pow (i oN _ _) (i oP _ _)]
    exact (inf_comm ..).trans_le Finset.inf_inf.ge
  have near : dist (G.Γ (N ⊓ P)) (approx G N q ⊓ G.Γ P) < η := by
    have u := excess_inf_right_le (G.Γ N) (approx G N q) (G.Γ P)
    have v := (excess_mono₃ (inf_comm ..).le le).trans (excess_inf_right_le (G.Γ P) _ _)
    rw [← G.Γ_inf] at u
    rw [dist_eq_excess_add_excess]
    linarith [excess_triangle₄ (approx G N q ⊓ G.Γ P) (approx G (N ⊓ P) q) (G.Γ (N ⊓ P)), excess_le_dist₂ (approx G (N ⊓ P) q) (G.Γ (N ⊓ P))]
  obtain ⟨y, ⟨dom, e⟩, g, K, c₁, c₂⟩ := (values.and <| Curve.general.and <| G.eventually_value.and <| (val_const (G.const_Γ (N ⊓ P))).and (val_const (G.const_Γ P))).exists
  obtain ⟨j, e'⟩ := forall_and.1 fun k => K _ (a.profile.shift (offset Z k))
  have m : y.Dom (approx G N q) := net_mem _ (Class.top _) j fun _ => y.dom_tr _ dom
  rw [← y.emb.dist_eq c₁.1 (Class.inf _ m c₂.1), PHom.map_inf _ m c₂.1, c₁.2, c₂.2, map_net _ (Class.top _) j fun _ => y.dom_tr _ dom, ΓP] at near
  have off (k) := (f.shift (offset Z k)).off_tr d h o g
  have J (k) : F.Γ ((G.value y (spot q.2 k)).pow ι ⊔ V.tr y (fun F => Z.shift (offset Z k) (D F)) A) = _ := (congrArg _ (sup_comm ..)).trans <|
    (F.Γ_sup_pow (off k) (by in_class) (by in_class) (On.indep_compl (G.on_value subset_rfl) ((f.shift _).off_tr d' h o' g).2).symm).trans (sup_comm ..)
  refine ⟨net ⊤ (G.value y <| spot q.2 ·) (fun k => V.tr y (fun F => Z.shift (offset Z k) (D F)) A) (.range ⌊q.1 / mass q.2⌋₊) ⊓ (G.K (Z.adj ψ)).pow ι,
    Class.inf _ (net_mem _ (Class.top _) (fun _ => by in_class) off) (by in_class),
    Class.inf _ (net_mem _ (Class.top _) (fun _ => by in_class) fun _ => ((f.shift _).ht_tr g h b).1) (Bdl.pow (G.bundle_kernel s.adj)),
    Class.inf _ (net_mem _ (Class.top _) (fun _ => by in_class) fun _ => (f.shift _).on_tr g h sub on) (by in_class), ?_⟩
  simpa only [net, e, e', PHom.map_top, pow_top, top_inf_eq, F.Γ_inf, F.Γ_finsetInf, J, inf_assoc, (f.shift _).translate_sections_of_bundle d h o g b] using near

namespace New
variable (n : V.New F w) (h : V.Mov A) (o : On F.sitesᶜ A) (b : Bdl A)
include n

theorem sections_le (l : A ≤ V.amb.pow ι) : F.Γ A ⊓ (F.T w).pow ι ≤ n.vars.amb.pow ι := by
  grw [n.newVars_ambient, pow_inf, l, Lax.map_pow, F.Γ_const (const_of_sh V.subsheaf_ambient) (On.compl V.on_sites_ambient n.disjoint.symm), inf_comm]

include h o b

theorem numbers {v} (l : A ≤ V.amb.pow ι) (d : V.Lifts v D) (s : c.spectrum.Divisor ψ) (r : w + mass ψ < F.width) :
    let X := V.ev D (F.Γ A) ⊓ (F.K ψ ⊓ F.T (w + mass ψ)).pow ι; let Y := F.Γ A ⊓ (F.T w).pow ι; let x := Function.update v F (c.spectrum.classOf ψ)
    (n.vars.Fin x Y ↔ Bdl X) ∧ (Bdl X → n.vars.deg x Y = (V.ν D + comass ψ) * rk X - ht X) ∧ ∀ a, n.vars.h0 x ⊥ Y a = GaussianFoundations.h0 ⊥ X (a + (V.ν D + comass ψ)) := by
  have ne {G} (m : G ∈ V.axes) := ne_of_mem_of_not_mem m n.notMem
  have k : n.vars.Lifts (Function.update v F (c.spectrum.classOf ψ)) (Function.update D F ψ) := by
    constructor <;> intro G m <;> obtain rfl | k := Finset.mem_insert.1 m
    all_goals first | simp [ne k, d.divisor k, d.classOf k, d.lt k] | simp [s, r]
  have ν : n.vars.ν (Function.update D F ψ) = V.ν D + comass ψ := by
    rw [Vars.ν, vars_axes, Finset.sum_insert n.notMem, Function.update_self, add_comm, Vars.ν]
    congr! 3 with G m; rw [Function.update_of_ne (ne m)]
  have e := n.ev_sections_eq h o b k.fits
  have sh := n.sh_sections h o b
  rw [ev_congr fun _ m => Function.update_of_ne (ne m) ψ D, Function.update_self] at e
  have fin := k.fin_iff sh (n.sections_le l)
  simp only [← e, ← ν, PartialRankEmbedding.rk_eq _ (moving_of_subsheaf sh)]
  exact ⟨fin, fun b => k.deg_eq (fin.2 b) (n.sections_le l), k.h0_bot_eq sh (n.sections_le l)⟩

omit h o b in
theorem exists_twist {w'} (n' : V.New G w') (φ : c.spectrum.N) : ∃ ψ, c.spectrum.Divisor ψ ∧ c.spectrum.classOf ψ = φ ∧ w + mass ψ < F.width ∧ w' + mass ψ < G.width := by
  obtain ⟨ε, p, l⟩ := exists_between (lt_min (sub_pos.2 n.lt) (sub_pos.2 n'.lt))
  exact (Zeros.Spectrum.exists_divisor_high φ 0 p).imp fun _ ⟨d, e, m, _⟩ => ⟨d, e, by grind⟩

theorem deg_axis (n' : V.New G w) (o' : On G.sitesᶜ A) (l : A ≤ V.amb.pow ι) {v : Axis c → c.spectrum.N} {φ : c.spectrum.N}
    (f : n.vars.Fin (Function.update v F φ) (F.Γ A ⊓ (F.T w).pow ι)) :
    n'.vars.Fin (Function.update v G φ) (G.Γ A ⊓ (G.T w).pow ι) ∧ G.width * n'.vars.deg (Function.update v G φ) (G.Γ A ⊓ (G.T w).pow ι) =
      F.width * n.vars.deg (Function.update v F φ) (F.Γ A ⊓ (F.T w).pow ι) := by
  obtain ⟨ψ, s, rfl, r, r'⟩ := n.exists_twist n' φ
  obtain ⟨a, e, -⟩ := n.numbers h o b l (V.lifts v) s r
  obtain ⟨a', e', -⟩ := n'.numbers h o' b l (V.lifts v) s r'
  have m := matched_sections (V.lifts v).fits n.disjoint n'.disjoint h o o' b s.profile (w + mass ψ)
  have k := (m.bundle_iff_of_matched .zero .zero (by simpa using r.le) r'.le).1 (a.1 f)
  have t := m.ht_eq .zero .zero (by simpa using r.le) r'.le k
  rw [comass_zero] at t
  exact ⟨a'.2 k, by rw [e (a.1 f), e' k]; linear_combination t - (V.ν (V.lift v) + comass ψ) * m.rk_eq .zero (by simpa using r.le) r'.le⟩

theorem h0_axis (n' : V.New G w) (o' : On G.sitesᶜ A) (l : A ≤ V.amb.pow ι) (v : Axis c → c.spectrum.N) (φ : c.spectrum.N) (a : ℝ) :
    G.width * n'.vars.h0 (Function.update v G φ) ⊥ (G.Γ A ⊓ (G.T w).pow ι) a = F.width * n.vars.h0 (Function.update v F φ) ⊥ (F.Γ A ⊓ (F.T w).pow ι) a := by
  obtain ⟨ψ, s, rfl, r, r'⟩ := n.exists_twist n' φ
  rw [(n.numbers h o b l (V.lifts v) s r).2.2, (n'.numbers h o' b l (V.lifts v) s r').2.2,
    ← (matched_sections (V.lifts v).fits n.disjoint n'.disjoint h o o' b s.profile _).h0_bot_eq .zero .zero (by simpa using r.le) r'.le, comass_zero, add_zero]

theorem deg_pole {Q : L.Sub Unit} {t : ℝ} {v : Axis c → c.spectrum.N} (n' : V.New F (w + t)) (p : 0 ≤ t) (l : A ≤ V.amb.pow ι)
    (r : V.Rat Q) (q : On F.sitesᶜ Q) (i : Indep A Q) (e : ∀ a, GaussianFoundations.h0 ⊥ Q a = rk Q * max (a - t) 0) (f : n'.vars.Fin v (F.Γ A ⊓ (F.T (w + t)).pow ι)) :
    n.vars.Fin v (F.Γ A ⊓ (F.T w).pow ι) ∧ n'.vars.Fin v (F.Γ (A ⊓ Q.pow ι) ⊓ (F.T (w + t)).pow ι) ∧
      n'.vars.deg v (F.Γ (A ⊓ Q.pow ι) ⊓ (F.T (w + t)).pow ι) = rk Q * n.vars.deg v (F.Γ A ⊓ (F.T w).pow ι) := by
  obtain ⟨ψ, s, cls, room, -⟩ := n'.exists_twist n' (v F)
  have bQ : Bdl Q := (subbundle_of_h0_bound (c := t * rk Q) ((eventually_ge_atTop t).mono fun a l => by rw [e, max_eq_left (sub_nonneg.2 l)]; linarith)).1
  have law := GaussianFoundations.slopes_eq (isSubbundlePair_bot bQ) (m := (rk Q).toNNReal • MeasureTheory.Measure.dirac (-t))
    (MeasureTheory.integrable_dirac (by simp)).smul_measure_nnreal fun a => by simp [e, neg_add_eq_sub, NNReal.smul_def]
  have d := V.lifts v
  obtain ⟨a₁, e₁, -⟩ := n.numbers h o b l d s (by linarith)
  obtain ⟨a₂, -⟩ := n'.numbers h o b l d s room
  obtain ⟨a₃, e₃, -⟩ := n'.numbers (Class.inf _ h (Class.pow _ (moving_of_rational r))) (by in_class) (by in_class) (inf_le_of_left_le l) d s room
  have coef : V.Rat ((F.Γ Q).pow ι) := ⟨by in_class, Class.pow _ (F.on_Γ n.disjoint.subset_compl_left r.2)⟩
  have T : (F.T (w + mass ψ)).pow ι ≤ (F.T (w + t + mass ψ)).pow ι := pow_mono (F.T_mono (by linarith))
  rw [cls, Function.update_eq_self] at a₁ a₂ a₃ e₁ e₃
  set X := V.ev (V.lift v) (F.Γ A) ⊓ (F.K ψ ⊓ F.T (w + t + mass ψ)).pow ι with hX
  rw [show V.ev (V.lift v) (F.Γ A) ⊓ (F.K ψ ⊓ F.T (w + mass ψ)).pow ι = X ⊓ (F.T (w + mass ψ)).pow ι by simp only [X, pow_inf]; order] at a₁ e₁
  have sh := moving_of_subsheaf (subsheaf_sections_of_bundle n.disjoint h o b)
  rw [show V.ev (V.lift v) (F.Γ (A ⊓ Q.pow ι)) ⊓ _ = X ⊓ (F.Γ Q).pow ι by
    rw [F.Γ_inf, Lax.map_pow, PHom.map_inf _ sh (moving_of_rational coef), ev_rat coef, inf_right_comm]] at a₃ e₃
  have x := a₂.1 f
  have main (a) : GaussianFoundations.h0 ⊥ (X ⊓ (F.Γ Q).pow ι) a = rk Q * GaussianFoundations.h0 ⊥ (X ⊓ (F.T (w + mass ψ)).pow ι) a := by
    obtain ⟨S, oS, qS⟩ := i
    obtain ⟨S', k, s₁, s₂, oA, oQ, oX⟩ := Site.exists_large ((Site.eventually_subset V.countable).and <| (Site.eventually_subset F.countable).and <|
      (eventually_on A).and <| (eventually_on Q).and (eventually_on X))
    obtain ⟨G, wide, dis⟩ := Axis.exists_wide c k a
    replace oQ := On.compl oQ dis.symm
    have dF := dis.mono_left s₂
    have off : G.Off X := ⟨Class.inf _ (d.fits.alg_ev sh) (by in_class), On.compl oX dis.symm⟩
    rw [← G.rk_Γ_T (by in_class) wide, ← G.rk_Γ_T (by in_class) wide, mul_left_comm, G.Γ_inf X, G.Γ_inf X, G.Γ_const (X := .pow ..) (by in_class) (by in_class),
      G.Γ_const (X := .pow ..) (by in_class) (by in_class)]
    congr 1
    refine (isClosed_eq (f := fun M : L.Sub ι => rk (M ⊓ (F.Γ Q).pow ι ⊓ (G.T a).pow ι)) (g := fun M => rk Q * rk (M ⊓ (F.T (w + mass ψ)).pow ι ⊓ (G.T a).pow ι))
      (by fun_prop) (by fun_prop)).closure_subset (Metric.mem_closure_iff.2 fun η p => ?_)
    obtain ⟨B, oB, _, on, near⟩ := exists_sections_near (S := V.sites ∪ (G.sites ∪ S)) d.fits n.disjoint (dis.mono_left s₁) dF h o (On.compl oA dis.symm) b s.smooth x
      (by simp) (by grind) (On.inr (On.inr oS)) p
    refine ⟨_, mul_left_cancel₀ F.width_pos.ne' ?_, near⟩
    have _ := r.1
    have ΓT : F.Γ (G.T a) = G.T a := F.Γ_const (by in_class) (by in_class)
    have r₁ := F.rk_Γ_T (A := B ⊓ (G.T a).pow ι ⊓ Q.pow ι) (by in_class) room.le
    have r₂ := F.rk_Γ_T (A := B ⊓ (G.T a).pow ι) (w := w + mass ψ) (by in_class) (by linarith)
    have j : Indep (B ⊓ (G.T a).pow ι) Q := ⟨_, Class.inf _ on (On.inr (On.inl (by in_class))), by
      rw [Set.compl_union, Set.compl_union]; exact On.inter r.2 (On.inter oQ qS)⟩
    have k := (adds_pow_sub (isSubbundlePair_bot (Y := B ⊓ (G.T a).pow ι) (by in_class)) bQ (Class.prod (Apart Q) (Class.bot _) j)).symm.h0_eq (w + t + mass ψ)
    rw [law, MeasureTheory.integral_smul_nnreal_measure, MeasureTheory.integral_dirac, NNReal.smul_def, Real.coe_toNNReal _ (rk_nonneg Q), bot_inf_eq] at k
    rw [k, show -t + (w + t + mass ψ) = w + mass ψ by ring, ← r₂, smul_eq_mul, mul_left_comm] at r₁
    simp only [F.Γ_inf, Lax.map_pow, ΓT] at r₁
    beta_reduce
    rw [inf_assoc (F.Γ B) _ ((F.T _).pow ι), inf_eq_right.2 T, inf_right_comm _ ((F.T (w + mass ψ)).pow ι), ← r₁]
    congr 2; ac_rfl
  have x₁ : Bdl (X ⊓ (F.T (w + mass ψ)).pow ι) := Bdl.inf x (by in_class)
  have x₃ : Bdl (X ⊓ (F.Γ Q).pow ι) := Bdl.inf x (by in_class)
  have lim {Y : L.Sub ι} (b : Bdl Y) : Tendsto (fun a => GaussianFoundations.h0 ⊥ Y a / a) atTop (𝓝 (rk Y)) :=
    sub_zero (rk Y) ▸ (((tendsto_sub_h0 b).div_atTop tendsto_id).const_sub (rk Y)).congr' ((eventually_ne_atTop 0).mono fun a _ => by simp [field])
  have rank := tendsto_nhds_unique (lim x₃) (((lim x₁).const_mul (rk Q)).congr fun a => by rw [main, mul_div_assoc])
  exact ⟨a₁.2 x₁, a₃.2 x₃, by rw [e₁ x₁, e₃ x₃, (ht_of_h0 x₁ rank main).2, rank]; ring⟩

end New
end Vars
end GaussianFoundations.Points.Construction
