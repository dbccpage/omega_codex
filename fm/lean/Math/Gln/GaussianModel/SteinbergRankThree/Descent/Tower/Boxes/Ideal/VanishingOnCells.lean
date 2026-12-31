import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.Ideal.ChainInequality
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Defs
import Gln.GaussianModel.SteinbergRankThree.Surface.Uniqueness.Product

namespace SteinbergRankThree.Descent.Base
open GaussianFoundations GaussianFoundations.Galois Maass Divisor Filter Topology Hodge Hodge.Variety Finset
variable {G : HaarGroup} {B : Base G} {T : Frame B.Ω G B.P} {x : B.P} {ζ φ : Profile G} {e : B.SurfaceClass} {t ε : ℝ}

theorem IsCell.divides (h : B.IsCell x ζ e) (r : B.v.Rational x) (s : tsupport ⇑(t • ζ) ⊆ B.S.nhd) (t0 : 0 ≤ t) (i : (t • ζ).Inside φ) (m : T ∈ B.v.frames) :
    ∀ᶠ α in thin G, ∀ C ≤ T.K x φ, On T.sites C → 0 < exc C (T.K B.v.pt α) → B.V.Divides B.H (t • e) T.sites C T.space (T.K B.v.pt α) := by
  obtain ⟨c, h⟩ := h
  obtain ⟨w, w₁, w₂, w₃⟩ := ((eventually_ge_atTop T.width).and ((eventually_ge_atTop (c * t)).and (eventually_ge_atTop (B.S.bound * (t • ζ).peak)))).exists
  filter_upwards [Uniqueness.thin_outside ((B.S.thin_fits (B.v.subset m)).and i.margin_left)] with α a C le o pos
  obtain ⟨ψ, ⟨f, margin⟩, inside, -⟩ := a 1 one_pos
  refine ⟨w, T.width_pos.le.trans w₁, fun Z z => ?_⟩
  obtain ⟨L, l, rfl, d⟩ := B.v.exists_frame_off (z.union T.countable) (T.width_pos.trans_le w₁)
  rw [Set.disjoint_union_right] at d
  have g := f.of_width_le (B.v.subset l) w₁
  refine ((B.v.tower.tendsto_pad l).mono_left Level.thin_bot.ge |>.prodMk_nhds (h L l t t0 w₂)).frequently (Eventually.frequently ?_)
  filter_upwards [inside.inGraphs, Level.thin_bot.ge (B.v.tower.thin_fits l)] with β graphs (b : B.v.tower.Fits L β)
  have rel : L.D T ψ ≤ T.K B.v.pt α ⊔ L.K B.v.pt β := (L.D_le_box T B.v.pt graphs).trans (by grw [Frame.box, inf_le_left, inf_le_right, sup_comm])
  have div : C ⊓ L.space ≤ T.space ⊓ L.K x (t • ζ) ⊔ L.D T ψ := by
    grw [le, inf_comm, sup_comm, inf_comm T.space, ← L.K_zero x]
    exact B.S.le_D_sup g f d.2 ⟨g.mem, s, w₃⟩ x (margin_mono margin le_rfl tsub_le_self le_rfl)
  refine ⟨L.sites, _, _, _, _, d.1.symm, ⟨L.countable, ⟨L.on_space, L.on_K .., L.on_K .., Set.union_comm .. ▸ L.on_D T ψ⟩,
    ⟨B.v.const_space l, r L l _, B.v.const_D l m d.2 g f⟩, b.finite, L.K_le .., ?_, rel, div⟩, rfl⟩
  have : exc (C ⊓ L.space) (T.K B.v.pt α ⊔ (L.K B.v.pt β ⊔ L.K x (t • ζ))) = 0 := excess_eq_zero₂.2 (by grw [div, rel, inf_le_right, sup_comm, sup_assoc])
  rw [excess_inf_sup_of_on_compl₂ o (T.on_K ..) (On.compl L.on_space d.2.symm) (On.compl (Class.sup _ (L.on_K ..) (L.on_K ..)) d.2.symm), Hulls.exc_sup_eq_sub_of_le (L.K_le ..)] at this
  exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left pos.ne')).symm

theorem Packings.exists_divides (R : B.Packings) (i) (m : T ∈ B.v.frames) (q : ℕ) (p : 0 < ε) : ∃ C ≤ T.space, B.v.const C ∧ On T.sites C ∧
    exc T.space C ≤ T.unit * (∑ n ∈ range q, R.thick i n ^ 2 * R.cell.area + ε) ∧ ∀ᶠ α in thin G, ∀ Y ≤ C, On T.sites Y → 0 < exc Y (T.K B.v.pt α) →
      B.V.Divides B.H (∑ n ∈ range q, R.thick i n • R.e n) T.sites Y T.space (T.K B.v.pt α) := by
  have := T.unit_pos
  induction q generalizing ε with
  | zero => exact ⟨_, le_rfl, B.v.const_space m, T.on_space, by simp; positivity, .of_forall fun _ _ l _ _ => .of_le l⟩
  | succ q ih =>
    obtain ⟨C, le, c, o, rank, h⟩ := ih (half_pos p)
    have t0 := R.thick_nonneg i q
    obtain ⟨φ, inside, -, -, area⟩ := exists_outside (R.thick i q • R.cell) univ_mem (half_pos p)
    refine ⟨C ⊓ T.K (R.point q) φ, inf_le_left.trans le, Class.inf _ c ((R.fixes q).rational T m φ), Class.inf _ o (T.on_K ..), ?_, ?_⟩
    · grw [Hulls.excess_inf_eq_add₂, excess_mono₃ (inf_le_left (b := C)) le_rfl, rank, T.excess_space_le₂, area, area_smul, max_eq_left t0, sum_range_succ]
      linarith
    filter_upwards [h, (R.isCell q).divides (R.fixes q).rational
      ((closure_mono (Function.support_subset_iff'.2 fun u z => by simp [Function.notMem_support.1 z])).trans (R.small.trans interior_subset)) t0 inside m]
      with α h k Y l o pos
    rw [sum_range_succ]
    exact (h Y (l.trans inf_le_left) o pos).add (k Y (l.trans inf_le_right) o pos) B.v.tower.nef_H B.v.tower.H_dot_H (by simp [dot_sum, R.H_dot])
      (by simp [R.H_dot]) (by simp [sum_dot, R.e_dot]) T.countable o T.on_space

theorem Packings.exists_chern_le (R : B.Packings) (i) (m : T ∈ B.v.frames) (p : 0 < ε) : ∃ C ≤ T.space, B.v.const C ∧ On T.sites C ∧
    exc T.space C ≤ T.unit * (1 + ε) ∧ ∃ e, B.H ⬝ e = 0 ∧ 1 - ε ≤ R.N i ⬝ e ∧ ∀ᶠ α in thin G, ∀ ⦃M A Y⦄, On T.sitesᶜ M → B.v.const M →
      B.V.Finite (sys (T.space ⊓ M) A) → T.K B.v.pt α ≤ A → B.v.const Y → Y ≤ C ⊓ M →
        B.V.chern (sys Y A) + B.V.chern (sys (T.space ⊓ M) (A ⊔ Y)) + exc Y A • e ≤ B.V.chern (sys (T.space ⊓ M) A) := by
  obtain ⟨q, near⟩ := (((((continuous_const (y := R.N i)).hodgeDot continuous_id).tendsto _).comp (R.hasSum i).tendsto_sum_nat).eventually_const_le
    (u := 1 - ε) (by simpa [(R.isNull i).null, dot_comm _ B.H, (R.isNull i).degree])).exists
  obtain ⟨C, le, c, o, rank, h⟩ := R.exists_divides i m q p
  have := T.unit_pos
  refine ⟨C, le, c, o, by grw [rank, sum_le_hasSum _ (fun _ _ => mul_nonneg (sq_nonneg _) R.cell.area_nonneg) (R.full i)], _, by simp [dot_sum, R.H_dot], near,
    h.mono fun α h M A Y off k x ge y l => ?_⟩
  obtain z | z := (exc_nonneg C (T.K B.v.pt α)).eq_or_lt'
  · rw [excess_eq_zero₂.2 (l.trans (inf_le_left.trans ((excess_eq_zero₂.1 z).trans ge))), zero_smul, add_zero]
    exact chern_add_le x y (by grw [l, le])
  · exact (h C le_rfl o z).chern_le T.on_space off k x ge y l le

theorem eventually_rawHull_pad_le (m : T ∈ B.v.frames) (p : 0 < ε) (p1 : ε ≤ 1) : ∀ᶠ η in 𝓝[>] 0, ∀ᶠ α in thin G, ∀ᶠ q in B.V.pads η, ∀ C Λ, On T.sites C → 0 ≤ Λ →
    (q.1 * B.v.pad T α).raw B.V.const Λ ≤
      (q.1 * sys C (T.K B.v.pt α)).raw B.V.const Λ + q.2 * (exc T.space C / T.unit + 3 * ε * T.width ^ 2) * (q.1 * B.v.pad T α).rank := by
  have := T.width_pos
  have := T.unit_pos
  filter_upwards [Ioc_mem_nhdsGT (show 0 < ε / 8 * T.width by positivity)] with η ⟨n, narrow⟩
  obtain ⟨L₀, l, rfl⟩ := B.S.exists_frame n
  obtain ⟨E, E₀, h⟩ := Uniqueness.exists_sizes (T := T) (ψ := Empty.elim) nofun l p p1 narrow
  filter_upwards [h] with α ⟨α', γ, c, ⟨_, c1⟩, h⟩
  refine B.v.tower.eventually_pads.2 fun L l w => Level.thin_bot.le ?_
  wlog d : Disjoint T.sites L.sites generalizing L
  · obtain ⟨g, d, -⟩ := Frame.exists_moves T.countable fun _ : Unit => L
    simpa only [Surface.Var.pad_move] using this _ (B.v.move_mem l (g ())) w (d ()).symm
  filter_upwards [h] with β s C Λ o z
  replace s := s.of_width (B.v.subset m) (B.v.subset l) rfl w
  obtain ⟨Q, D, f⟩ := s.fills m l d (Class.top _) Set.countable_empty (Class.top _) (by simp) (by simp)
  have b0 := s.pos
  have le := f.le
  have few := f.excess_le_three_mul
  have rank := f.rank
  have mul {N} (n : On T.sites N) := sys_mul_of_disjoint d.symm L.on_space (L.on_K B.v.pt β) n (T.on_K B.v.pt α)
  rw [inf_top_eq] at le few
  rw [← s.price, show rk (⊤ : B.Ω.Sub Unit) = 1 by simp] at few rank
  rw [(On.indep_compl T.on_space f.off).rk_inf, T.rk_space] at rank
  have : exc (T.space ⊓ Q ⊔ D) (L.space ⊓ C ⊔ D) ≤ exc T.space C * rk Q := by
    grw [← excess_inf_eq_mul_rk₂ T.on_space o f.off, ← Hulls.excess_inf_right_of_le₂ (le.trans inf_le_left) C]
    exact (le_add_of_nonneg_right (exc_nonneg ..)).trans ((Hulls.excess_submodular₄ ..).trans (by simp))
  rw [Sys.rank_mul, B.v.rank_pad s.thin.1, B.v.rank_pad (s.fits_thin (B.v.subset m))]
  simp only [Surface.Var.pad, mul o, mul T.on_space, Sys.raw_sys_eq_unnormalisedHull]
  grw [rawHull_le_add_excess z _ (L.space ⊓ C ⊔ D), unnormalisedHull_sup_of_le (k := B.V.const) f.const_D z f.relations, excess_triangle₄ _ (T.space ⊓ Q ⊔ D), few, this]
  have := exc_nonneg T.space C
  have := L.unit_pos
  have := α.area_nonneg
  linear_combination (norm := (apply le_of_eq; simp; field)) exc T.space C / (T.unit * T.width ^ 2) * rank +
    (exc T.space C + 3 * ε * T.width ^ 2 * T.unit) * L.unit * α.area * c1

end SteinbergRankThree.Descent.Base
