import Gln.GaussianModel.QuaternionForms.GlobalCurve.Chart.EntireAction
import Gln.GaussianModel.QuaternionForms.GlobalCurve.PolynomialRules.Crossing

noncomputable section
namespace QuaternionForms.Global.Charts
open GaussianFoundations.Laurent Set Function MulOpposite Filter Topology MeasureTheory
open GaussianFoundations (Flow)
open scoped ENNReal Pointwise
variable {L : Type} [CField L] {Z : Flow} {α : Translations L Z} {κ : Measure Z} {T : Kernels α} {K : Set Z}

theorem colength_eq_zero {c : Entire L} {w J} (t : (c : L) ∈ T.tame) (p : c ⫫ T.frame) (h : ∀ φ, φ ∈ Rk.closure (zeros T c))
    (m : ∀ n < w, .single n c ∈ J) : T.colength w J = 0 := by
  refine Rk.le_closure_iff.1 fun d k => ?_
  have : d = ∑ n ∈ .range w, Pi.single n (d n) := funext fun n => by
    simp only [Finset.sum_apply, Finset.sum_pi_single, Finset.mem_range, left_eq_ite_iff, not_lt]
    exact fun l => Finsupp.ext fun i => let ⟨v, m, e⟩ := (mem_box.1 k).1 i; (e n).symm.trans (mem_width.1 m n l)
  rw [this]
  refine sum_mem fun n l => map_mem_cl (h _) (.single _ (fun _ => Poly (Const L)) n) fun _ k => Rk.le_closure _ ?_
  refine (Submodule.span_le (p := (T.sections J).comap (.single _ (fun _ => Poly (Const L)) n))).2 ?_ k
  rintro ψ ⟨r, a, φ, o, v⟩
  refine Submodule.subset_span ⟨r, fun i => op (a i) • .single n c, φ, fun _ => J.smul_mem _ (m n (by simpa using l)), fun i j => ?_, fun j => ?_⟩ <;>
    obtain rfl | e := eq_or_ne j n
  · simpa using ⟨mul_mem t (o i).1, mul_apart p (o i).2⟩
  · simp [e]
  · simpa using v
  · simp [e, ← embed_apply, ← Kernels.mem_vanishing]

theorem exists_expansion (R : Rules α κ) (h : κ {1}ᶜ ≠ 0) (c : IsCompact K) (o : 1 ∉ K) :
    ∃ b : Entire L, (b : L) ∈ R.tame ∧ (∀ z ∈ α.periodic K, z.rank b < 1) ∧ Nonempty (Expansion R.T b) := by
  obtain ⟨θ, n, s⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h (ae_restrict_of_ae κ.support_mem_ae)
  obtain ⟨U, V, u, v, mu, mv, d⟩ := t2_separation (Ne.symm n)
  obtain ⟨B₀, b₀, l, -⟩ := Profile.exists_bump isCompact_singleton u (singleton_subset_iff.2 mu)
  obtain ⟨B₁, b₁, lu⟩ := Profile.exists_inside_subset u l
  obtain ⟨C₀, c₀, l, -⟩ := Profile.exists_bump isCompact_singleton v (singleton_subset_iff.2 mv)
  obtain ⟨C₁, c₁, lv⟩ := Profile.exists_inside_subset v l
  obtain ⟨B, mb, C, mc, -, -, cross⟩ := R.crossing b₁ c₁ (d.mono lu lv)
  have pos : 0 < B.adj.conv C θ := by
    simpa using Profile.conv_pos (B := B.adj) (σ := 1) (by simpa using (b₀ 1 rfl ▸ one_pos : 0 < B₀ 1).trans_le (mb.1 1))
      (subset_tsupport C ((c₀ θ rfl ▸ one_pos : 0 < C₀ θ).trans_le (mc.1 θ)).ne')
  obtain ⟨a, u, z⟩ := exists_singular α (c.union (B.adj.conv C).compact) (ε := 1 / 2) (not_or.2 ⟨o, by
    rw [Profile.tsupport_conv]; rintro ⟨x, a, y, b, e⟩
    exact d.notMem_of_mem_left (lu (Profile.tsupport_mono mb.2 (by simpa [eq_inv_of_mul_eq_one_left e] using a))) (lv (Profile.tsupport_mono mc.2 b))⟩) (by simp)
  obtain ⟨b, t, u, l⟩ := exists_tame_unit R.T u (ε := 1 / 2) (by simp)
  obtain ⟨g, p⟩ := exists_apart_copy b (R.frame, R.swap • R.frame)
  replace z {K'} (s : K' ⊆ K ∪ tsupport (B.adj.conv C)) x (m : x ∈ α.periodic K') : x.rank (g • b) < 1 := by
    have : x.rank (g • b) = x.rank b := by obtain ⟨_, _, x, rfl⟩ := x.exists_eq_type; simp
    linarith [z x (m.imp fun _ => And.imp_left (s ·)), (abs_le.1 (x.abs_rank_sub_le a b)).1]
  replace t : ((g • b : Entire L) : L) ∈ R.tame := R.tame.smul_mem g t
  obtain ⟨S⟩ := nonempty_stage R t (isUnit_copy_iff.2 u) p
  refine ⟨_, t, z subset_union_left, (S.nonempty_rescaled fun e => ?_).elim (·.nonempty_expansion R)⟩
  obtain ⟨n, k⟩ := cross _ t (z subset_union_right) 0 <| (lintegral_pos_iff_support (by fun_prop)).2 <|
    (Measure.mem_support_iff_forall _).1 s _ (((B.adj.conv C).continuous.tendsto θ).eventually_const_lt pos |>.mono fun _ l => (ENNReal.ofReal_pos.2 l).ne')
  obtain ⟨m, c, l, p, o, s⟩ := S.kernel n
  obtain ⟨m, rfl⟩ := exists_add_of_le l
  obtain ⟨c, d, pc, pd, -, rfl, a, b⟩ := p.split (o.of_frame (S.apart.symm.prod S.apart'.symm)).symm
  obtain ⟨w, k⟩ := (k c pc (by apart!) (by apart!)).exists
  refine k.ne' (colength_eq_zero (pow_mem p t) (by apart!) (fun φ => Rk.closure_mono s ?_) fun i l => Submodule.mem_sup_right ?_)
  · exact (Rk.closure_comap ..).ge (Rk.le_closure_iff.2 (by simp [S.rk_pow, e]) (S.poly φ))
  · exact Finsupp.smul_single (op d) i c ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, l, rfl⟩)

end QuaternionForms.Global.Charts
