import Gln.GaussianModel.MaassForms.Classes.Hull.ThinCells
import Gln.GaussianModel.MaassForms.Classes.Hull.LinearSystems
import Gln.GaussianModel.MaassForms.Variety.Degree.SystemHeight

noncomputable section
namespace Maass.Product
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function
open Hull

theorem Hull.isEven_of {L : Lin} [World L] {K I N : L.Sub Unit} {w x ε : ℝ} (b : Degrees.Bdl K) (n : Neutral N) (l : K ≤ I) (l' : I ≤ N) (e : 0 < ε) (p : 0 ≤ w)
    (ker : h1 ⊥ K (ε / 2) ≤ x) (top : h0 K N (-w) ≤ x) (deg : w * (rk N - rk K) ≤ Degrees.ht K + x) (near : rk I - rk K ≤ x)
    (small : (6 + 2 * (w + 1) / ε) * x ≤ ε * exc N I) : IsEven N I w ε ε := by
  have q : IsSubbundlePair ⊥ K := ⟨Class.bot _, b, bot_le⟩
  have q' : IsSubbundlePair K N := ⟨b, n.1, l.trans l'⟩
  have le := step_le q (-ε); have x0 := (h1_nonneg q _).trans ker
  have d : rk K - rk (step ⊥ K (-ε)) ≤ 2 * x / ε := by rw [le_div_iff₀ e]; linarith [mul_quot_step_le q (-ε) (ε / 2)]
  have d' := (le_div_iff₀ e).1 d
  have : 0 ≤ 2 * x / ε := by positivity
  rw [show (6 + 2 * (w + 1) / ε) * x = 6 * x + w * (2 * x / ε) + 2 * x / ε by ring] at small
  refine ⟨_, bundle_step q (-ε), le.trans (l.trans l'), ?_, slopesGe_step q _, ?_⟩
  · rw [inf_of_le_right l', dist_of_le (le.trans l)]; linarith [mul_nonneg p this]
  have s := h1_step q (-ε)
  rw [neg_neg] at s
  linarith [h0_subadd (subquotient_step_right q (-ε)) q' (-w), (slopesLe_step q (-ε)).h0_eq (subquotient_step_right q _) (w := -w) (by linarith), h0_sub_h1 (step ⊥ K (-ε)) N (-w), n.2,
    h1_anti q (half_le_self e.le), mul_le_mul_of_nonneg_left d p]

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι κ : Type} [Finite κ] {V : Product Ω ι} {X : Sys Ω} {i : ι} {ε t : ℝ} {T : Frame Ω (V.curve i).G (V.curve i).P}
  {I : Profile (V.curve i).G → Ω.Sub Unit}

theorem Hull.exists_low {C : AnyCurve Ω} {v : C.out.Var} {K N : Ω.Sub Unit} {S : Set Site} (b : v.Subbundle₃ K) (n : v.const N) (l : K ≤ N) (o : On S K) (o' : On S N)
    (p : 0 ≤ t) : ∃ I, K ≤ I ∧ I ≤ N ∧ On S I ∧ Low v I t ∧ t * (rk I - rk K) ≤ v.ht K - v.ht I := by
  have := C.rich
  obtain ⟨L, _, _, Q, _, _, ⟨s⟩⟩ := v.exists_small
  have e {X : Ω.Sub Unit} (x : v.Subbundle₃ X) : ∃ Y, s.ext.emb Y = X := (SitedFieldEmbedding.range_apply _).1 (s.range_eq ▸ x.1)
  have b' := (v.const_iff.1 n).1
  obtain ⟨K, rfl⟩ := e b; obtain ⟨N, rfl⟩ := e b'
  have q : IsSubbundlePair K N := ⟨s.bdl_iff.1 b, s.bdl_iff.1 b', by simpa using l⟩
  have le := s.ext.emb.mono (step_le q t)
  refine ⟨s.ext.emb (step K N t), s.ext.emb.mono (le_step q t), le, s.ext.emb.on (on_step q (by simpa using o) (by simpa using o') t),
    .of_le (s.bdl_iff.2 (bundle_step q t)) p n le fun B y k k' => ?_, by simp [s.ht_eq]; linarith [ht_step_le_left q t]⟩
  obtain ⟨B, rfl⟩ := e y
  simpa [s.ht_eq] using slopesLe_zero.1 (slopesLe_step q t) B (s.bdl_iff.1 y) (by simpa using k) (by simpa using k')

theorem sectionRankOn_singleton {A : Ω.Sub κ} (x : V.field A) (a : ι → ℝ) : V.sectionRankOn {i} A a = (V.var i).h0 A (a i) := by
  classical
  obtain ⟨T, m, w, o⟩ := V.exists_frame_off i (a i) A
  simpa [(V.var i).rk_Γ (V.frames_subset i m) (dom x o), T.unit_pos.ne', w] using sectionRankOn_insert (s := ∅) (by simp) m w x o

theorem even_of_const (x : X.Over V.const (V.fieldOn {i}ᶜ)) {t η} (p : 0 ≤ t) (q : 0 ≤ η) : (V.height i).Even X 0 t η := by
  have n := (V.height i).neutral x.source
  have y := V.fieldOn_le _ x.kernel
  have a := Class.inf _ n (show Neutral _ from ⟨((V.isVar i).bdl_iff y).2 (V.var_bdl_of_notMem x.kernel (by simp)), ((V.isVar i).ht_eq y).trans (V.ht_eq_zero x.kernel (by simp))⟩)
  have z := h0_neutral a n inf_le_left 0
  have z' := h0_sub_h1 ((V.height i).emb X.source ⊓ (V.height i).emb X.kernel) ((V.height i).emb X.source) 0
  simp [z, a.2, n.2] at z'
  exact ⟨_, a.1, inf_le_left, by simp [mul_nonneg, q], slopesGe_zero.2 fun _ b _ l => by nlinarith [a.2, ht_nonneg b, rk_mono l],
    by simp [z, z', mul_nonneg, p]⟩

section
variable (m : T ∈ V.frames i) (w : 0 < T.width) (e : 0 < ε)
include m w e

theorem Hull.thin_h0_le (p : 0 < t) : ∀ᶠ α : Profile _ in thin _, ∀ B, V.field B → T.K (α.about (V.pt i)) ≤ B → B ≤ T.K 0 →
    (V.var i).h0 B t ≤ t * rk B - T.width * (rk (T.K 0) - rk B) + ε * (T.unit * α.mass) := by
  classical
  filter_upwards [thin_transport (a := fun _ => t) m w (Finset.mem_singleton_self i) p (half_pos e), tendsto_mass_thin.eventually_le_const (half_pos e)]
    with α ⟨E, f, h⟩ small B y l l'
  have h := (abs_sub_le_iff.1 (h ⊤ B (Class.top _) (Class.top _) y l)).2
  have x : exc (T.K E) B = rk (T.K 0) - rk B := by have := f.sup_eq; rw [exc]; congr 2; order
  have := mul_le_mul small ((excess_le_rk₂ _ B).trans f.rk_eq.le) (exc_nonneg ..) (half_pos e).le
  grw [top_inf_eq, top_inf_eq, ← le_hilbertOn f.const y, hilbertOn_eq (by inside) y, inf_of_le_right l', sectionRankOn_singleton y] at h
  simp only [room, Finset.prod_singleton, Pi.add_apply, Pi.single_eq_same] at h
  rw [max_eq_left p.le, max_eq_left (by linarith [f.mass, E.mass_nonneg])] at h
  rw [x] at h this; linarith

theorem Hull.thin_ht_le : ∀ᶠ α : Profile _ in thin _, V.ht i (T.K (α.about (V.pt i))) ≤ (T.width + ε) * (T.unit * α.mass) ∧
    rk (T.K 0) = rk (T.K (α.about (V.pt i))) + T.unit * α.mass := by
  classical
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (V.curve i).out.bound
  filter_upwards [(exists_fills m w).choose_spec.2.2, thin_le d] with α ⟨_, _, f⟩ l
  have := T.unit_pos; have := (V.curve i).out.bound_nonneg; have := f.pos
  refine ⟨((V.var i).ht_K_le (V.frames_subset i m) w.le α).trans ?_, by rw [← f.excess_kernel_about_eq, excess_of_ge₂ (T.K_le _)]; ring⟩
  have : ∫ g, α g ^ 2 ≤ δ * α.mass := by
    rw [Divisor.mass_eq_integral, ← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((α.continuous.integrable_of_hasCompactSupport α.hasCompactSupport).const_mul δ)
      (.of_forall fun g => (sq _).trans_le (mul_le_mul_of_nonneg_right (l g) (α.nonneg g)))
  grw [this, ← small]; linarith

theorem eventually_ht_cell : ∀ᶠ α : Profile _ in thin _, ∀ B, (V.var i).Subbundle₃ B → T.K (α.about (V.pt i)) ≤ B → B ≤ T.K 0 →
    V.ht i (T.K (α.about (V.pt i))) - V.ht i B ≤ T.width * (rk B - rk (T.K (α.about (V.pt i)))) + ε * (T.unit * α.mass) := by
  filter_upwards [thin_ht_le m w (half_pos e), thin_h0_le m w (half_pos e) one_pos] with α h k B b l l'
  linear_combination h.1 - T.width * h.2 + k B (V.var_field i ▸ b.1) l l' + (V.var i).le_ht b 1

end

theorem Hull.IsKernel.even (h : IsKernel V i T I) (e : 0 < ε) : ∀ᶠ α in thin _, (V.height i).Even (sys (T.K 0) (I α)) T.width ε ε := by
  classical
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (half_pos e) (6 + 2 * (T.width + 1) / ε)
  have m := h.mem; have v := V.isVar i
  filter_upwards [thin_ht_le m h.pos (half_pos d), thin_h0_le m h.pos (half_pos d) (half_pos e), eventually_ht_cell m h.pos d, thin_mass_pos,
    h.tendsto.eventually_le_const d, h.tendsto_rank.eventually_const_le one_half_lt_one] with α ⟨up, r⟩ low top p near big
  have q := mul_pos T.unit_pos p
  have k := Hull.field_K m α; have y := V.fieldOn_le _ (h.field α); have n := V.const_le (V.const_K_zero m)
  have b : (V.var i).Subbundle₃ (T.K (α.about (V.pt i))) := (V.var i).subbundle_kernel (V.frames_subset i m) α
  have neutral := (V.height i).neutral (V.const_K_zero m)
  replace low := low _ k le_rfl (T.K_le _)
  rw [r] at low
  rw [Height.even_sys _ (V.const_K_zero m) y]
  refine isEven_of (x := δ * (T.unit * α.mass)) ((v.bdl_iff k).2 b) neutral ((V.height i).emb.mono k y (h.ge α)) ((V.height i).emb.mono y n (h.le α)) e h.pos.le ?_ ?_ ?_ ?_ ?_
  · have := h0_sub_h1 ⊥ ((V.height i).emb (T.K (α.about (V.pt i)))) (ε / 2)
    rw [v.h0_eq b, v.ht_eq k, (V.height i).emb.rk_eq k, ht_bot, rk_bot] at this; linarith
  · refine GaussianFoundations.h0_le ⟨(v.bdl_iff k).2 b, neutral.1, (V.height i).emb.mono k n (T.K_le _)⟩ fun B b l l' => ?_
    obtain ⟨B, x, rfl⟩ := v.surjective B
    rw [v.ht_eq k, v.ht_eq x, (V.height i).emb.rk_eq k, (V.height i).emb.rk_eq x]
    linarith [top B ((v.bdl_iff x).1 b) (((V.height i).emb.le_iff k x).1 l) (((V.height i).emb.le_iff x n).1 l')]
  · rw [v.ht_eq k, (V.height i).emb.rk_eq k, (V.height i).emb.rk_eq n, r]; linarith [(V.var i).le_ht b (ε / 2), mul_pos d q]
  · rwa [(V.height i).emb.rk_eq k, (V.height i).emb.rk_eq y, ← excess_of_ge₂ (h.ge α), ← div_le_iff₀ q]
  · grw [(V.height i).emb.exc_apply_apply n y, ← mul_assoc, small, ← (le_div_iff₀ q).1 big]; linarith

theorem eventually_even_cell (m : T ∈ V.frames i) (w : 0 < T.width) (e : 0 < ε) :
    ∀ᶠ α in thin _, (V.cell i T α).Over V.const (V.fieldOn {i}) ∧ (V.height i).Even (V.cell i T α) T.width ε ε := by
  classical exact (isKernel m w).over.and ((isKernel m w).even e)

theorem Hull.exists_tidy [Fintype ι] (m : T ∈ V.frames i) (w : 0 < T.width) (e : 0 < ε) :
    ∃ I, IsKernel V i T I ∧ ∀ᶠ α in thin _, V.IsCell i (sys (T.K 0) (I α)) T.width ε := by
  classical
  have g : (V.axis i).2.Generic V.const := by simpa using V.generic_fieldOn (R := ∅) id
  have n := V.const_K_zero m; have := (V.curve i).rich; have := T.unit_pos
  have L : g.var.Le (V.var i).toGround := ⟨V.const_le_var i, V.frames_subset i⟩
  choose I l l' o low gain using fun α : Profile _ => exists_low (v := g.var) (g.var.subbundle_kernel m α) n (T.K_le _) (T.on_K _) (T.on_K _) (add_pos w e).le
  have low' α := (low α).enlarge L rfl
  have h : IsKernel V i T I := by
    refine ⟨m, w, fun α => V.fieldOn_singleton i ▸ (low α).bdl.1, o, l, l', Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun δ d => ?_⟩
    filter_upwards [eventually_ht_cell m w (mul_pos e d), thin_mass_pos] with α h p
    have gain := gain α
    rw [← Curve.Var.ht_of_le L rfl (low α).bdl.1, ← Curve.Var.ht_of_le L rfl (g.var.field_K m α), g.var_pt] at gain
    rw [Metric.mem_closedBall, Real.dist_0_eq_abs, abs_of_nonneg (div_nonneg (exc_nonneg ..) (by positivity)), div_le_iff₀ (by positivity), excess_of_ge₂ (by exact l α)]
    exact le_of_mul_le_mul_left (by linarith [h _ (low' α).bdl (l α) (l' α)]) e
  refine ⟨I, h, ?_⟩
  filter_upwards [h.over, h.even e, thin_h0_le m w (half_pos e) one_pos, h.tendsto_rank.eventually_const_le one_half_lt_one, thin_mass_pos] with α x even k big p
  have y := V.fieldOn_le _ (h.field α)
  have lin {t : ι → ℝ} (p : 0 ≤ t) (q : T.width + ε ≤ t i) : V.Linear (sys (T.K 0) (I α)) t := by
    refine linear_iff.2 ⟨n, y, fun j => if j = i then I α else ⊥, ⟨fun j k n => ?_, fun j => ?_, fun j => ?_⟩, 
      congrArg _ (le_antisymm (Finset.le_sup_of_le (Finset.mem_univ i) (by simp)) (Finset.sup_le fun _ _ => by split <;> simp))⟩
    · dsimp only; split_ifs with a b; exacts [(n (a.trans b.symm)).elim, by simp, by simp, by simp]
    · split_ifs with a; exacts [a ▸ h.field α, Class.bot _]
    · split_ifs with a; exacts [a ▸ (low' α).mono q, (Low.of_const (Class.bot _)).mono (p j)]
  have lin' := lin (t := fun _ => T.width + ε) (fun _ => (add_pos w e).le) le_rfl
  refine ⟨x, lin'.fixed x.pos, even, abs_sub_le_iff.2 ⟨by linarith [lin'.degree_le i], ?_⟩, lin⟩
  rw [le_div_iff₀ (by positivity), excess_of_ge₂ (l' α)] at big
  rw [Curve.Var.degree_sys, inf_of_le_right (l' α), sub_le_comm, le_div_iff₀ (by simpa using x.pos), excess_of_ge₂ (l' α)]
  linear_combination k _ y (l α) (l' α) + (V.var i).le_ht (low' α).bdl 1 + ε * big

end Maass.Product
