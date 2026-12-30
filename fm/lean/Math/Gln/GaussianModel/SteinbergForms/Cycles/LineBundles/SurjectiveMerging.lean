import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.StarJets
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.FormProperties

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Stars
open Lin.Map (mem_image mem_preimage image_le_iff)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P J μ : Type} [MulAction G P] [Fintype J] [Fintype μ] {S : Variety Ω G P} {F : S.Ground}
  {T M : Frame Ω G P} {L : J → Frame Ω G P} {α : J → Cell G} {δ : ℝ} {U : Set Site}

theorem exists_onto {k : SubField Ω} {f : Ω.Map μ Unit} {A B} (r : k.Rich) (c : k.HasMap f) (a : k A) (b : k B) (l : rk B ≤ rk A) :
    ∃ g : Ω.Map μ Unit, k.HasMap g ∧ g.image A = B ∧ ∀ Z ≤ A, exc (g.image Z) (f.image Z) ≤ dist (f.image A) B := by
  have a' := k.inf a (c.preimage b)
  obtain ⟨C, cc, lc, -, sc, rc⟩ := r.exists_compl_in (le_baseConstantPart (c.image a')) b
  obtain ⟨D, cd, ld, -, sd, rd⟩ := r.exists_compl_in (le_baseConstantPart (c.preimage k.bot)) a'
  have e₁ : exc A (f.preimage B) = exc (f.image A) B := excess_preimage₃ ..
  have e₂ := f.image_inf_preimage A B
  rw [← f.rk_image, e₂] at rd
  rw [e₂, excess_inf_eq_of_le₂ le_rfl] at rc
  obtain ⟨N, cn, lo, hi, rn⟩ := r.exists_between (t := min (rk (A ⊓ f.preimage B)) (rk A - rk C)) cd a' ld
    (le_min (rk_mono ld) (by rw [rd, rc, excess_eq_rank_sub_rank_inf₂, inf_comm]; linarith)) (min_le_left ..)
  obtain ⟨E, ce, i⟩ := r.exists_isCompl (le_baseConstantPart cn)
  have sum : N ⊔ E ⊓ A = A := by rw [← sup_inf_assoc_of_le _ (hi.trans inf_le_left), i.sup_eq_top, top_inf_eq]
  have re := rk_sup_le N (E ⊓ A)
  obtain ⟨h, ch, rh, ih⟩ := r.exists_general_map (fun _ : Unit => le_baseConstantPart (k.inf ce a)) cc
  replace ih : h.image (E ⊓ A) = C := eq_of_le_of_rk_le ((h.image_mono le_top).trans rh) (by
    grw [sum, rn, min_le_right] at re; rw [ih ()]; exact le_min (by linarith) le_rfl)
  have p := hasMap_projAlong i cn ce
  obtain ⟨g, cg, gf, gh⟩ : ∃ g, k.HasMap g ∧ (∀ x ∈ N, g x = f x) ∧ ∀ x ∈ E ⊓ A, g x = h x := ⟨_, ((c.sub ch).comp p).add ch,
    fun x m => by simp [(projAlong_eq_self i).2 m], fun x m => by simp [(projAlong_eq_zero i).2 m.1]⟩
  have eq {f : Ω.Map μ Unit} {Z} (h : ∀ x ∈ Z, g x = f x) : g.image Z = f.image Z := by ext; simp only [Lin.Map.mem_image]; grind
  refine ⟨g, cg, ?_, fun Z z => ?_⟩
  · rw [← sum, g.image_sup, eq gf, eq gh, ih]
    refine le_antisymm (sup_le (by grw [hi, e₂, inf_le_right]) lc) (sc.ge.trans (sup_le_sup_right (le_trans (b := f.image (A ⊓ f.preimage B)) (by order) ?_) _))
    grw [← lo, show A ⊓ f.preimage B ≤ f.preimage ⊥ ⊔ D by order, f.image_sup, f.image_preimage]; simp
  grw [← inf_le_left (a := Z) (b := N) |> f.image_mono, ← eq (Z := Z ⊓ N) fun x m => gf x m.2, g.excess_image_le₄, inf_comm, excess_inf_eq_of_le₂ le_rfl, z,
    excess_of_ge₂ (hi.trans inf_le_left),
    dist_eq_excess_add_excess, ← e₁, ← rc, rn]
  exact _root_.sub_le_comm.1 (le_min (by linarith [excess_eq_rank_sub_rank_inf₂ A (f.preimage B), rk_nonneg C]) (by linarith [exc_nonneg A (f.preimage B)]))

theorem exists_merge {C C' : Ω.Sub Unit} {f : Ω.Map μ Unit} {cells} (u : U.Countable) (sub : ∀ j, (Option.elim' T L j).sites ⊆ U) (sub' : M.sites ⊆ U)
    (c : F.const C ∧ F.const C' ∧ F.const f.graph) (ct : F.const (T.space ⊓ spaces L)) (cm : F.const M.space)
    (o : On Uᶜ C ∧ On Uᶜ C') (pos : 0 < rk C') (r : Nat.card μ * rk C * (T.unit * Stars.jets L α) = rk C' * M.unit)
    (big : G.vol M.width * (T.unit * Stars.jets L α) ≤ rk (T.space ⊓ spaces L))
    (onto : dist (f.image ((C ⊓ T.space ⊓ spaces L).pow μ)) (C' ⊓ M.space) ≤ δ * (rk C' * M.unit))
    (zero : rk (f.image ((C ⊓ T.space ⊓ spaces L ⊓ starRelations T L α).pow μ)) ≤ δ * (rk C' * M.unit))
    (count : exc (T.space ⊓ spaces L) (starRelations T L α) ≤ (G.vol M.width + δ) * (T.unit * Stars.jets L α))
    (h : ∀ j x, ∀ ψ ∈ cells, letI V := Option.elim' T L j; S.Fits V ψ → S.Fits M ψ ∧
      exc (f.image ((C ⊓ T.space ⊓ spaces L ⊓ V.K x ψ).pow μ)) (M.K x ψ) ≤ δ * (rk C' * M.unit) ∧
      exc (T.space ⊓ spaces L) (T.space ⊓ spaces L ⊓ V.K x ψ ⊔ starRelations T L α) ≤ (ψ.area + δ) * (T.unit * Stars.jets L α)) :
    ∃ m : F.Merge T L α M cells (7 * δ), On Uᶜ m.C ∧ On Uᶜ m.C' := by
  obtain ⟨⟨oc, oc'⟩, cc, cc', cf⟩ := And.intro o c
  have ot : On U (T.space ⊓ spaces L) := Class.inf _ (On.mono T.on_space (sub none)) (Class.finsetInf _ fun j _ => On.mono (Frame.on_space _) (sub j))
  have od : On U (starRelations T L α) := Class.finsetSup _ fun j _ => On.mono (T.on_D ..) (Set.union_subset (sub none) (sub j))
  have om := On.mono M.on_space sub'
  have rm : rk (C' ⊓ M.space) = G.vol M.width * (rk C' * M.unit) := by rw [Indep.rk_inf (by sites), M.rk_space]; ring
  have nc : 0 ≤ Nat.card μ * rk C := by have := rk_nonneg C; positivity
  have cost {Z t} (z : On U Z) (l : exc (T.space ⊓ spaces L) Z ≤ t * (T.unit * Stars.jets L α)) :
      exc ((C ⊓ T.space ⊓ spaces L).pow μ) ((C ⊓ Z).pow μ) ≤ t * (rk C' * M.unit) := by
    rw [excess_pow₄, inf_assoc, excess_inf_left₄ oc (by sites) (by sites), ← r]; nlinarith
  obtain ⟨g, cg, e, near⟩ := exists_onto (A := (C ⊓ T.space ⊓ spaces L).pow μ) (B := C' ⊓ M.space) F.rich cf (by rw [inf_assoc]; in_class) (by in_class)
    (by rw [rm, rk_pow, inf_assoc, Indep.rk_inf (by sites), ← r]; nlinarith)
  replace near (Z B) : exc (g.image ((C ⊓ T.space ⊓ spaces L ⊓ Z).pow μ)) B ≤ δ * (rk C' * M.unit) + exc (f.image ((C ⊓ T.space ⊓ spaces L ⊓ Z).pow μ)) B :=
    (excess_triangle₄ ..).trans (add_le_add ((near _ (by grw [inf_le_left (b := Z)])).trans onto) le_rfl)
  replace zero := (near _ ⊥).trans (add_le_add le_rfl ((excess_bot₂ _).trans_le zero))
  replace onto := dist_nonneg.trans onto
  have n : (1 : ℝ) ≤ Nat.card μ := Nat.one_le_cast_iff_ne_zero.2 fun z => (mul_pos pos M.unit_pos).ne (by rw [← r, z]; simp)
  obtain ⟨W, w, o₁, o₂, o₃⟩ := Site.exists_large ((eventually_on C).and ((eventually_on C').and (eventually_on g.graph)))
  obtain ⟨Q, cq, oq, rq⟩ := exists_rk_off (a := Unit) (t := (Nat.card μ : ℝ)⁻¹) F.rich (u.union w) (by positivity) ((inv_le_one_of_one_le₀ n).trans (by simp))
  obtain ⟨b, -, rb, hb⟩ := exists_mat_eq (b := Unit) (B := Q.pow μ) F.rich (u.union w) (Class.bot _) (Class.pow _ cq) (Class.bot _) (Class.pow _ oq)
    (by rw [rk_pow, rq, mul_inv_cancel₀ (by positivity)]; simp [rk_bot])
  have im {Z} (z : On U Z) : (g.comp (mat b)).image (C ⊓ Z) = Q ⊓ g.image ((C ⊓ Z).pow μ) := by
    conv_lhs => rw [← top_inf_eq (C ⊓ Z), ← pow_unit (C ⊓ Z)]
    rw [Lin.Map.image_comp, image_inf_pow (by sites [show On _ (mat b).graph from hasMap_mat fun p q => (hb p q).2]) .top_left, ← Lin.Map.range.eq_1, rb, inf_comm,
      image_inf_pow (by sites) (by sites), pow_unit, inf_comm]
  have on {Z} (z : On U Z) : On (U ∪ W)ᶜᶜ (g.image ((C ⊓ Z).pow μ)) := Class.HasMap.image (by unfold Class.HasMap; sites) (by sites)
  have rk' {Z} (z : On (U ∪ W)ᶜᶜ Z) : rk (Q ⊓ Z) = rk Q * rk Z := (On.indep_compl oq z).rk_inf
  have q : 0 < rk Q := by rw [rq]; positivity
  replace rq : rk Q * Nat.card μ = 1 := by rw [rq, inv_mul_cancel₀ (by positivity)]
  simp only [inf_assoc C, inf_assoc (C ⊓ _), ← inf_assoc T.space, excess_bot₂] at e near zero h cost
  refine ⟨⟨C, Q ⊓ C', g.comp (mat b), ⟨cc, by in_class, cg.comp (hasMap_mat fun p q => (hb p q).1)⟩,
    ⟨On.mono oc (Set.compl_subset_compl.2 (Set.union_subset (sub none) (Set.iUnion_subset (sub <| some ·)))), by sites⟩, ?_, ?_, ?_, ?_, ?_, fun j x ψ m f => ?_⟩, oc, by dsimp only; sites⟩
  all_goals simp only [inf_assoc C, inf_assoc Q, rk' (Z := C') (by sites)]
  · positivity
  · linear_combination rk Q * r - rk C * (T.unit * Stars.jets L α) * rq
  · rw [im ot, e]
  · rw [im (by in_class), rk' (on (by in_class))]; nlinarith
  · have a := (g.comp (mat b)).rk_image (C ⊓ (T.space ⊓ spaces L))
    have c := (g.comp (mat b)).rk_image (C ⊓ (T.space ⊓ spaces L ⊓ starRelations T L α))
    replace count := mul_le_mul_of_nonneg_left (cost od count) q.le
    rw [im ot, e, rk' (by sites), rm] at a
    rw [im (by in_class), rk' (on (by in_class))] at c
    rw [excess_pow₄, ← mul_assoc, rq, inf_comm C (starRelations ..), excess_inf_eq_of_le₂ inf_le_left] at count
    simp only [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_comm (starRelations ..)] at a c count zero ⊢; nlinarith
  obtain ⟨f, a, b⟩ := h j x ψ m f
  have ok := On.mono (Frame.on_K _ x ψ) (sub j)
  generalize (Option.elim' T L j).K x ψ = K at a b ok
  have le : g.image ((C ⊓ (T.space ⊓ spaces L ⊓ K)).pow μ) ≤ C' ⊓ M.space := by grw [← e, inf_le_left (b := K)]
  rw [← excess_inf_eq_of_le₂ le_rfl, sup_inf_assoc_of_le _ inf_le_left, inf_comm (starRelations ..)] at b
  replace b := (g.excess_image_le₄ ..).trans (cost (by in_class) b)
  replace a := (excess_inf_eq_of_le₂ (le.trans inf_le_left)).trans_le ((near ..).trans (add_le_add le_rfl a))
  have c := excess_inf_left₄ (Z := M.space) (Z' := M.K x ψ) oc' (by sites) (by sites [M.on_K x ψ])
  rw [S.exc_K f, excess_of_ge₂ (by grw [M.K_le])] at c
  grw [e, Indep.inf_sup (by sites) (by sites), pow_sup, g.image_sup, excess_eq_rank_sub_rank_inf₂, inf_le_right (a := C' ⊓ M.space), rk_sup_le] at b
  rw [im (by in_class), dist_eq_excess_add_excess, excess_inf_left₄ oq (on (by in_class)) (by sites [M.on_K x ψ]), excess_inf_left₄ oq (by sites [M.on_K x ψ]) (on (by in_class)),
    excess_swap₂ _ (C' ⊓ _), inf_comm C' (M.K ..)]
  rw [inf_comm C' (M.K ..)] at c; nlinarith

variable [DecidableEq J]

theorem _root_.SteinbergForms.Variety.thin_inside_fits (S : Variety Ω G P) (m : T ∈ S.frames) : ∀ᶠ α : Cell G in G.thin, 
    ∀ ε > 0, ∃ χ, α.Inside χ ∧ S.Fits T χ ∧ χ.area ≤ α.area + ε := by
  have : ∀ᶠ δ : ℝ in 𝓝 0, ∀ k, S.bound * (δ + δ) ≤ T.width k := eventually_all.2 fun k =>
    ((show Continuous fun δ : ℝ => S.bound * (δ + δ) by fun_prop).tendsto' 0 0 (by simp)).eventually_le_const (T.width_pos k)
  obtain ⟨δ, p, l⟩ := this.exists_gt
  filter_upwards [Cell.thin_support (interior_mem_nhds.2 S.nhd_mem),
    eventually_all.2 fun k => (tendsto_pi_nhds.1 Cell.tendsto_peak_thin k).eventually_le_const p] with α a b ε e
  obtain ⟨χ, i, c, d, r⟩ := α.exists_outside (subset_interior_iff_mem_nhdsSet.1 a) (lt_min p e)
  exact ⟨χ, i, ⟨m, c, fun k => by have := S.bound_pos; dsimp; grw [d, b, min_le_left, l]⟩, by grw [r, min_le_right]⟩

theorem thin_excess_merging_le (f : S.IsFamily (Option.elim' T L)) (j) {ψ} (g : S.Fits (Option.elim' T L j) ψ) (p : 0 < δ) : ∀ᶠ α in Filter.pi fun _ : J => G.thin,
    S.IsStar T L α → ∀ x, exc (T.space ⊓ spaces L) (T.space ⊓ spaces L ⊓ (Option.elim' T L j).K x ψ ⊔ starRelations T L α) ≤ (ψ.area + δ) * (T.unit * Stars.jets L α) := by
  have := T.unit_pos
  rcases j with _ | a
  · refine .of_forall fun α s x => (excess_mono₃ le_rfl ?_).trans ((quotRank_root_le_prod s g x univ).trans ?_)
    · have := T.K_le x ψ; dsimp [spaces, starRelations]; order
    change _ * Stars.jets L α ≤ _; nlinarith [mul_nonneg this.le (Stars.jets_nonneg L α)]
  have t := Cell.tendsto_star_thin.comp (tendsto_eval_pi (fun _ : J => G.thin) a)
  filter_upwards [t.eventually (S.thin_fits g.mem), t.eventually (S.thin_inside_fits (f.mem none)), eventually_pi fun _ => Cell.thin_ne_zero] with α f h z s x
  obtain ⟨ε, q, l⟩ := exists_pos_mul_lt (mul_pos p (Cell.area_pos.2 (z a))) ψ.area
  obtain ⟨φ, i, k, r⟩ := h ε q
  refine (excess_mono₃ le_rfl ?_).trans ((excess_leaf_le s g f k i x).trans ?_)
  · rw [show spaces L = (L a).space ⊓ (univ.erase a).inf (L · |>.space) by rw [← inf_insert (f := (L · |>.space)), insert_erase (mem_univ a)]; rfl]
    have := (L a).K_le x ψ; dsimp; order
  have := ψ.area_nonneg; have u := (L a).unit_pos
  have v := prod_nonneg (s := univ.erase a) fun b _ => mul_nonneg (L b).unit_pos.le (α b).area_nonneg
  grw [r, Function.comp, Stars.jets, ← mul_prod_erase _ _ (mem_univ a), Cell.area_star]
  linear_combination (L a).unit * T.unit * (∏ b ∈ univ.erase a, (L b).unit * (α b).area) * l.le

end SteinbergForms.Twigs
