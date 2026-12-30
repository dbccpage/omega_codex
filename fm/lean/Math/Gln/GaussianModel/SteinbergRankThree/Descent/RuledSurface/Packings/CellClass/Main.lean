import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.CellClass.CauchyNet

noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Hodge.Variety
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor Ω'] [Complete Ω'] [IsRich Ω'] {G : HaarGroup} {P P' : Type} [MulAction G P]
  [MulAction G P'] {S : Surface Ω G P} {S' : Surface Ω' G P'} {v : S.Var} {v' : S'.Var} [v.Pointed] [v'.Pointed] {x : P} {x' : P'} {ζ : Profile G}
  (r : v.Rational x) (s : tsupport ζ ⊆ interior S.nhd)
include r s

omit [IsRich Ω] [v.Pointed] in
theorem cellFits {T} {t : ℝ} (m : T ∈ v.frames) (p : 0 < t) (l : S.bound * ζ.peak * t ≤ T.width) : v.CellFits T x ζ t :=
  ⟨r, m, p, v.subset m, (Divisor.tsupport_smul_subset ..).trans (s.trans interior_subset), by rw [Divisor.peak_smul, max_eq_left p.le]; linarith⟩

omit [IsRich Ω] [v.Pointed] in
theorem exists_cellFits (C : ℝ) : ∃ T, v.CellFits T x ζ 1 ∧ C ≤ T.width := by
  obtain ⟨w, p, a, b⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop (S.bound * ζ.peak * 1)).and (eventually_ge_atTop C))).exists
  obtain ⟨T, m, rfl⟩ := v.exists_frame p
  exact ⟨T, cellFits r s m one_pos a, b⟩

omit [IsRich Ω] [v.Pointed] in
theorem rank_cell {T} {t : ℝ} (m : T ∈ v.frames) (n : 0 ≤ t) (l : S.bound * ζ.peak * t ≤ T.width) :
    ∀ᶠ α in thin G, (sys (T.K x (t • ζ)) (T.K v.pt α)).rank = (v.pad T α).rank := by
  filter_upwards [S.thin_fits (v.subset m), (hasProductCorankLeCost_K (C := t • ζ) r m ⟨v.subset m, (Divisor.tsupport_smul_subset ..).trans (s.trans interior_subset),
    by rw [Divisor.peak_smul, max_eq_left n]; linarith⟩).generates] with α f e
  rw [Sys.rank_sys, e, v.rank_pad f]

theorem tendsto_cell {T} {t : ℝ} (m : T ∈ v.frames) (n : 0 ≤ t) (l : S.bound * ζ.peak * t ≤ T.width) :
    Tendsto (v.kernelClass T x (t • ζ)) (thin G) (𝓝 (T.width • v.H - t • v.cell x ζ)) := by
  obtain ⟨e, h⟩ := (exists_cellFits r s 0).choose_spec.1.exists_limit (s.trans interior_subset)
  have k T (m : T ∈ v.frames) (t : ℝ) (n : 0 ≤ t) (l : S.bound * ζ.peak * t ≤ T.width) :
      Tendsto (v.kernelClass T x (t • ζ)) (thin G) (𝓝 (T.width • v.H - t • e)) := by
    obtain rfl | p := n.eq_or_lt
    · unfold kernelClass
      simpa [show (0 : ℝ) • ζ = 0 by ext; simp, T.K_zero, pad] using v.tower.tendsto_pad m
    · simpa [cellTerm, p.ne'] using ((h (cellFits r s m p l)).const_smul t).const_sub (T.width • v.H)
  obtain ⟨C, c⟩ : v.IsCellClass x ζ (v.cell x ζ) := Classical.epsilon_spec ⟨e, _, k⟩
  obtain ⟨T', f, w⟩ := exists_cellFits r s (max C (S.bound * ζ.peak) * 1)
  obtain rfl : e = v.cell x ζ := by
    simpa using tendsto_nhds_unique (k T' f.mem 1 zero_le_one (le_trans (by simp) w)) (c T' f.mem 1 zero_le_one (le_trans (by simp) w))
  exact k T m t n l

theorem isCellClass : v.IsCellClass x ζ (v.cell x ζ) := ⟨_, fun _ m _ => tendsto_cell r s m⟩

theorem exists_tendsto_cellTerm (C : ℝ) : ∃ T, v.CellFits T x ζ 1 ∧ C ≤ T.width ∧ Tendsto (v.cellTerm T x ζ 1) (thin G) (𝓝 (v.cell x ζ)) :=
  (exists_cellFits r s C).imp fun T ⟨f, w⟩ => ⟨f, w, by
    unfold cellTerm
    simpa using (tendsto_cell r s f.mem zero_le_one (by simpa using f.fits.wide)).const_sub (T.width • v.H)⟩

theorem nef_sub_cell {w t : ℝ} (p : 0 < w) (n : 0 ≤ t) (l : S.bound * ζ.peak * t ≤ w) : Nef (w • v.H - t • v.cell x ζ) := by
  obtain ⟨T, m, rfl⟩ := v.exists_frame p
  exact isClosed_nef.mem_of_tendsto (tendsto_cell r s m n l) (.of_forall fun _ => nef_cls _)

theorem cell_nonneg : 0 ≤ v.cell x ζ := by
  obtain ⟨T, f, -⟩ := exists_cellFits r s 0
  exact one_smul ℝ (v.cell x ζ) ▸ (sub_le_self_iff _).1 (le_of_tendsto_of_tendsto (tendsto_cell r s f.mem zero_le_one (by simpa using f.fits.wide))
    (Level.thin_bot (G := G) ▸ v.tower.tendsto_pad f.mem) (by
      filter_upwards [S.thin_fits f.fits.mem, thin_ne_zero, f.hasProductCorankLeCost_sq_mul_area.generates] with α a z using cls_generating_le f.mem a z f.hasProductCorankLeCost_sq_mul_area.const f.hasProductCorankLeCost_sq_mul_area.le))

theorem H_dot_cell : v.H ⬝ v.cell x ζ = 0 :=
  let ⟨_, f, _, l⟩ := exists_tendsto_cellTerm r s 0
  tendsto_nhds_unique (((continuous_const.hodgeDot continuous_id).tendsto _).comp l) f.tendsto_degree

theorem cell_dot_self : v.cell x ζ ⬝ v.cell x ζ = -ζ.area := by
  obtain ⟨T, f, -, l⟩ := exists_tendsto_cellTerm r s 0
  have := ((continuous_id.hodgeDot continuous_id).tendsto _).comp l
  exact le_antisymm (le_of_forall_pos_le_add fun _ e => le_of_tendsto this (f.dot_le f (s.trans interior_subset) e).diag_of_prod)
    (le_of_forall_pos_le_add fun _ e => sub_le_iff_le_add.1 (ge_of_tendsto this (f.le_dot_self e)))

theorem Map.cl_cell {τ : Scaling G} (φ : v.Map v' τ) (a : ∀ ψ, τ.app ψ = τ.scale • ψ) (r' : v'.Rational x') (s' : tsupport ζ ⊆ interior S'.nhd)
    (h : ∀ T ∈ v.frames, ∃ T' ∈ v'.frames, T'.width = τ.scale * T.width ∧
      ∀ ψ, φ.emb (T.K v.pt ψ) = T'.K v'.pt (τ.app ψ) ∧ φ.emb (T.K x ψ) = T'.K x' (τ.app ψ)) :
    φ.towerHom.cl (v.cell x ζ) = τ.scale • v'.cell x' ζ := by
  obtain ⟨T, f, w⟩ := exists_cellFits r s (S'.bound * ζ.peak)
  obtain ⟨T', m, width, e⟩ := h T f.mem
  have p := τ.scale_pos.le
  have := tendsto_nhds_unique_of_eventuallyEq
    ((φ.towerHom.cl.continuous.tendsto _).comp (tendsto_cell r s f.mem zero_le_one (by simpa using f.fits.wide)))
    ((tendsto_cell r' s' m p (by rw [width, mul_comm]; gcongr)).comp τ.tendsto_app_thin) (f.hasProductCorankLeCost_sq_mul_area.finite.mono fun α k => by
      refine (φ.cl_cls _ k).trans (congrArg _ ((Sys.map_sys _ (v.const_le f.hasProductCorankLeCost_sq_mul_area.const) (v.field_K f.mem α)).trans ?_))
      exact congrArg₂ sys ((e _).2.trans (by simp [a])) (e _).1)
  simpa [width, smul_smul, mul_comm] using this

end SteinbergRankThree.Surface.Var
