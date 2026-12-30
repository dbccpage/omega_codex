import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Wronskians.InclusionCriterion

noncomputable section

namespace SteinbergRankThree.Twists
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Stars Wronskian Including

variable {K Ω : Lin} [Tensor K] [Complete K] [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P P' : Type} [MulAction G P] [MulAction G P']
  {S : Surface K G P} {S' : Surface Ω G P'} {e : S.Ext S'} {v : S'.Var} {β ψ : Profile G} {ε : ℝ}

theorem excess_sup_le_generic {T} (m : T ∈ v.frames) (f : S'.Fits T β) {X C : Ω.Sub Unit} (x : v.const X) (c : v.const C) (l : X ≤ T.space)
    (o : On T.sitesᶜ C) (y) : exc X (T.K y β ⊔ C) ≤ exc X (T.K v.pt β ⊔ C) := by
  have k (y) : exc (X ⊔ T.space ⊓ C) (T.K y β) = exc X (T.K y β ⊔ C) + T.unit * β.area * rk C := by
    have a := excess_inf_sup_of_on_compl₂ T.on_space (T.on_K y β) o (Class.bot _)
    rw [sup_bot_eq, excess_bot₂, S'.exc_K f] at a
    have b : exc X (T.K y β ⊔ C) = exc X (T.K y β ⊔ C ⊓ T.space) := by
      rw [← sup_inf_assoc_of_le _ (T.K_le ..), excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm _ T.space, ← inf_assoc, inf_eq_left.2 l]
    rw [← a, b, inf_comm C, sup_comm (T.K y β)]; simp only [exc, sup_assoc]; ring
  simpa [kernels, k] using v.excess_kernels_le_generic (L := fun _ : Unit => T) (fun _ => m) (fun _ => f) Subsingleton.pairwise
    (Class.sup _ x (Class.inf _ (v.const_space m) c)) y

omit [IsRich Ω] in
theorem const_into {k : SubField Ω} (r : k.Rich) {N C : Ω.Sub Unit} (n : k N) (c : k C) (p : 0 < exc N C) : Into k 0 (sys N C) 1 := by
  obtain ⟨Q, q, i⟩ := r.exists_isCompl (le_baseConstantPart c)
  have m := hasMap_projAlong i.symm q c
  have z : (projAlong i.symm).preimage ⊥ = C := ker_projAlong _
  have e : exc N C = exc ((projAlong i.symm).image N) ⊥ := by rw [excess_image_eq_excess_preimage₄, z]
  rw [← into_mul_const_right (Class.relImage _ m n) fun h => p.ne' (e.trans (excess_eq_zero₂.2 h.le)), one_mul]
  exact into_sys m le_rfl e (by simp [z])

theorem into_of_gathers (u : e.Under v) {T₀ T U : Frame K G P} (a : S.Fits T₀ β) (b : S.Fits T ψ) (w : S.Fits U β) (z : β ≠ 0) (z' : ψ ≠ 0)
    (d : Disjoint T₀.sites T.sites) {N C : K.Sub Unit} (n : On U.sitesᶜ N) (o : On U.sitesᶜ C) (j : U.unit * exc N C = T₀.unit * (T.unit * ψ.area))
    (p : 0 ≤ ε) {f : K.Map Unit Unit} (space : f.image (T₀.space ⊓ T.space) ≤ U.space ⊓ N)
    (kernel : ∀ x, f.image (T₀.space ⊓ T.space ⊓ (T₀.K x β ⊔ T.K x ψ)) ≤ U.K x β ⊔ C) {y}
    (onto : (1 - ε) * (T₀.unit * β.area * (T.unit * ψ.area)) ≤ exc (f.image (T₀.space ⊓ T.space)) (U.K y β ⊔ C)) :
    Into v.const (12 * ε) (v.pad (e.frame T₀) β * v.pad (e.frame T) ψ) (v.pad (e.frame U) β) := by
  have c {κ : Type} [Finite κ] (X : K.Sub κ) : v.const (e.emb X) := u.const ⟨X, trivial, rfl⟩
  have D := (e.disjoint a.mem b.mem).2 d
  have := T₀.unit_pos; have := T.unit_pos; have := Divisor.area_pos.2 z; have := Divisor.area_pos.2 z'
  have last := (const_into v.rich (c N) (c C) (by rw [e.emb.excess_hom_eq]; exact pos_of_mul_pos_right (by rw [j]; positivity) U.unit_pos.le)).mul_left
    (v.pad (e.frame U) β)
  rw [mul_one] at last
  rw [← add_zero (12 * ε)]
  refine .trans ?_ last
  rw [← e.sites_eq w.mem] at n o
  have r := Sys.rank_mul (v.pad (e.frame T₀) β) (v.pad (e.frame T) ψ)
  have r' := Sys.rank_mul (v.pad (e.frame U) β) (sys (e.emb N) (e.emb C))
  rw [v.rank_pad (e.fits a), v.rank_pad (e.fits b), e.unit_eq a.mem, e.unit_eq b.mem] at r
  rw [v.rank_pad (e.fits w), e.unit_eq w.mem, Sys.rank_sys, e.emb.excess_hom_eq, mul_right_comm, j, mul_right_comm] at r'
  simp only [Surface.Var.pad, sys_mul (e.frame T₀).on_space (Frame.on_K ..) (On.compl (Frame.on_space _) D) (On.compl (Frame.on_K ..) D),
    sys_mul (e.frame U).on_space (Frame.on_K ..) (e.emb.on n) (e.emb.on o), Sys.rank_sys] at r r' ⊢
  have m (X Y : K.Sub Unit) : e.emb X ⊓ e.emb Y = e.emb (X ⊓ Y) := by simp
  simp only [e.space_eq a.mem, e.space_eq b.mem, e.space_eq w.mem, m] at r r' ⊢
  have i (X) : (e.emb f.graph).relImage (e.emb X) = e.emb (f.image X) := by simp [Lin.Map.image]
  refine into_of_rel_onto v.rich (c _) (by rw [r']; positivity) (c f.graph) ?_ ?_ ?_ (by rw [r, r']; exact mul_le_of_le_one_left (by positivity) (by linarith))
  · rw [r, excess_eq_zero₂.2 (by simpa [Lin.Map.preimage] using e.emb.mono (Lin.Map.image_le_iff.1 space))]; positivity
  · have l := hasValue_image u f ((u.hasValue (T₀.space ⊓ T.space)).inf ((u.hasValue_K a.mem β).sup (u.hasValue_K b.mem ψ)))
    grw [r, inf_le_right (a := e.emb (U.space ⊓ N))]
    exact le_of_tendsto' (l.tendsto_excess₂ ((u.hasValue_K w.mem β).sup (u.hasValue C))) fun x => (excess_eq_zero₂.2 (kernel x)).trans_le (by positivity)
  have l := excess_sup_le_generic (u.frames w.mem) (e.fits w) (c _) (c C) ((e.emb.mono (space.trans inf_le_left)).trans (e.space_eq w.mem).ge) (e.emb.on o) (e.pt y)
  rw [e.K_eq w.mem, show e.emb (U.K y β) ⊔ e.emb C = e.emb (U.K y β ⊔ C) by simp, e.emb.excess_hom_eq] at l
  rw [i, inf_eq_right.2 (e.emb.mono space), r]
  linarith [excess_sup_add_of_le (e.emb.mono space) ((e.frame U).K v.pt β ⊔ e.emb C)]

end SteinbergRankThree.Twists
