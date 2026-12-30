import Gln.GaussianModel.SteinbergRankThree.Surface.Copies
import Gln.GaussianModel.SteinbergRankThree.Surface.FunctionField
noncomputable section
namespace SteinbergRankThree.Surface
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
open scoped Pointwise

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {T T' W : Frame Ω G P}
  {α β φ ψ χ : Profile G} {ε : ℝ}

theorem excess_le_of_tendsto (f : S.Fits T α) (f' : S.Fits T' α) (t : Tendsto (fun x => exc (T.K x α) (T'.K x α)) S.generic (𝓝 ε)) (y) :
    exc (T.K y α) (T'.K y α) ≤ ε := by
  let d : Mat Unit (Bool × Unit) := .pull fun _ => ()
  have e (x) : rk (Frame.block (fun b => cond b T T') (fun _ => α) x ⊓ (⊤ : Ω.Sub Unit).map d) = rk (T.K x α ⊓ T'.K x α) := by
    have a : Frame.block (fun b => cond b T T') (fun _ => α) x ⊓ (⊤ : Ω.Sub Unit).map d = (T.K x α ⊓ T'.K x α).map d := by
      ext; simp [Frame.block, d]; aesop
    have b (X : Ω.Sub Unit) : (X.map d).map (.pull fun _ => (true, ())) = X := by ext; simp [d, Function.comp_def]
    exact a ▸ le_antisymm (rk_map_le ..) ((congrArg rk (b _)).ge.trans (rk_map_le ..))
  have m := S.isMeet_block (T := fun b => cond b T T') (ψ := fun _ => α) (Bool.rec f'.toWide f.toWide) ((⊤ : Ω.Sub Unit).map d)
  refine le_of_forall_pos_le_add fun δ p => ge_of_tendsto (t.add_const δ) ((m.eventually_le p).mono fun x h => ?_)
  simp only [e, excess_eq_rank_sub_rank_inf₂, S.rk_K f] at h ⊢
  linarith [h y]

theorem excess_kernel_mul_le (f : S.Fits W ψ) (a : S.Fits T α.star) (b : S.Fits W α.star) (a' : S.Fits T' α) (b' : S.Fits W α)
    (d : Disjoint T.sites W.sites) (d' : Disjoint T'.sites W.sites) (s : T.space = T'.space) (i : β.Inside α) (m : Margin α.star ψ χ)
    (m' : Margin α φ ψ) (x) : exc (T.K x χ) (T'.K x φ) * (W.unit * β.area) ≤ exc (T.D W α) (T'.D W α) := by
  have h := (Generation.shareLe_diagonal a' b' d' i m' x).le (On.compl (T.on_K x χ) d.symm)
  have l : T.K x χ ⊓ W.space ≤ T.D W α ⊔ T'.space ⊓ W.K x ψ := by
    simpa [W.K_zero, inf_comm, s] using S.le_D_sup (A := 0) b a d.symm f x (by rwa [tsub_zero])
  have k := excess_sup_sup (T.D W α) (T'.space ⊓ W.K x ψ) (T'.D W α) (T'.space ⊓ W.K x ψ)
  have j := excess_inf_inf (T.D W α ⊔ T'.space ⊓ W.K x ψ) (T.K x χ) (T'.D W α ⊔ T'.space ⊓ W.K x ψ) (T.K x χ)
  have r : exc (T.K x χ ⊓ W.space) (T'.K x φ) = exc (T.K x χ) (T'.K x φ) * rk W.space := by
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_right_comm, (On.indep (T.on_K ..) W.on_space d).rk_inf, sub_mul,
      (On.indep (Class.inf _ (On.inl (T.on_K ..)) (On.inr (T'.on_K ..))) W.on_space (d.union_left d')).rk_inf]
  simp only [Generation.pow_unit, excess_self₃, W.rk_space] at h k j r
  linarith [excess_eq_zero₂.2 (le_inf l inf_le_left), excess_triangle₄ (T.K x χ ⊓ W.space) ((T.D W α ⊔ T'.space ⊓ W.K x ψ) ⊓ T.K x χ) (T'.K x φ),
    excess_triangle₄ ((T.D W α ⊔ T'.space ⊓ W.K x ψ) ⊓ T.K x χ) ((T'.D W α ⊔ T'.space ⊓ W.K x ψ) ⊓ T.K x χ) (T'.K x φ)]

omit [Complete Ω] in
theorem _root_.SteinbergRankThree.Frame.IsCopy.unit_of_top (h : T.IsCopy T') (s : T'.space = ⊤) : T'.unit = (T.width ^ 2)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by simp [← h.width, ← T'.rk_space, s])

theorem exists_boxes_copies [IsRich Ω] (d : Disjoint T.sites W.sites) (α) (e : 0 < ε) :
    ∃ s : Finset {p : P × Profile G × Profile G // InGraphs α p.2.1 p.2.2 ∧ p.2.2 ≠ 0}, ∀ U U' V : Frame Ω G P, T.IsCopy U' → W.IsCopy V →
      Disjoint U'.sites V.sites → U.space = U'.space →
        exc (U.D V α) (U'.D V α) ≤ ∑ p ∈ s, exc (U.K p.1.1 p.1.2.1) (U'.K p.1.1 p.1.2.1) + ε * (U'.unit * V.unit) := by
  let b (U V : Frame Ω G P) (p : {p : P × Profile G × Profile G // InGraphs α p.2.1 p.2.2 ∧ p.2.2 ≠ 0}) := U.box V p.1.1 p.1.2.1 p.1.2.2
  have le : T.space ⊓ W.space ⊓ ⨅ p, b T W p ≤ T.D W α := Frame.le_D.2 ⟨inf_le_left, fun x A B i => by
    obtain rfl | n := eq_or_ne B 0
    exacts [inf_le_left.trans (Frame.box_zero_right ..).ge, inf_le_of_right_le (iInf_le (b T W) ⟨(x, A, B), i, n⟩)]⟩
  have t : Tendsto (fun s => exc (T.space ⊓ W.space ⊓ Finset.inf s (b T W)) (T.D W α) / (T.unit * W.unit)) atTop (𝓝 0) :=
    (Continuous.tendsto' (f := fun X => exc (T.space ⊓ W.space ⊓ X) (T.D W α) / (T.unit * W.unit)) (by fun_prop) _ _ (by
      rw [excess_eq_zero₂.2 le, zero_div])).comp (tendsto_finsetInf (b T W))
  refine (t.eventually (ge_mem_nhds e)).exists.imp fun s h U U' V c c' d' sp => ?_
  have k := (c.pair c' d d').excess_eq_of_same (X := T.space ⊓ W.space ⊓ s.inf (b T W)) (Y := U'.space ⊓ V.space ⊓ s.inf (b U' V)) (X' := T.D W α)
    (Y' := U'.D V α) (by unfold b; same_expr) (by same_expr) (by simp only [Frame.joint_pair, Generation.pow_unit, inf_le_left])
    (by simp only [Frame.joint_pair, Generation.pow_unit, inf_le_left])
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at k
  rw [← k, div_le_iff₀ (mul_pos U'.unit_pos V.unit_pos)] at h
  have l : U.D V α ≤ U'.space ⊓ V.space ⊓ s.inf (b U V) := le_inf (sp ▸ U.D_le V α) (Finset.le_inf fun p _ => U.D_le_box V _ p.2.1)
  have j : exc (s.inf (b U V)) (s.inf (b U' V)) ≤ ∑ p ∈ s, exc (U.K p.1.1 p.1.2.1) (U'.K p.1.1 p.1.2.1) :=
    (GaussianFoundations.exc_finsetInf_le_sum₂ ..).trans (sum_le_sum fun p _ => (excess_sup_sup ..).trans (by simpa [sp] using excess_inf_inf _ V.space _ V.space))
  linarith [excess_eq_zero₂.2 l, excess_inf_inf (U'.space ⊓ V.space) (s.inf (b U V)) (U'.space ⊓ V.space) (s.inf (b U' V)), excess_self₃ (U'.space ⊓ V.space),
    excess_triangle₄ (U.D V α) (U'.space ⊓ V.space ⊓ s.inf (b U V)) (U'.D V α),
    excess_triangle₄ (U'.space ⊓ V.space ⊓ s.inf (b U V)) (U'.space ⊓ V.space ⊓ s.inf (b U' V)) (U'.D V α)]

theorem thin_forall_le {p : Profile G → Prop} (h : ∀ᶠ α in thin G, p α) : ∀ᶠ α in thin G, ∀ β ≤ α, β ≠ 0 → p β :=
  have ⟨V, n, δ, d, h⟩ := eventually_thin.1 h
  eventually_thin.2 ⟨V, n, δ, d, fun _ _ s t β l z => h β z
    (fun g m => s fun e => m (le_antisymm (e ▸ Divisor.le_def.1 l g) (β.nonneg g))) fun g => (Divisor.le_def.1 l g).trans (t g)⟩

variable {J : Type*} {l : Filter J} {U U' : J → Frame Ω G P}

def Below (l : Filter J) (U U' : J → Frame Ω G P) (ψ : Profile G) : Prop := ∀ ε > 0, ∀ᶠ j in l, ∀ x, exc ((U j).K x ψ) ((U' j).K x ψ) ≤ ε

namespace Below

theorem about (h : Below l U U' ψ) (g : G) : Below l U U' (ψ.about g) := fun ε e =>
  (h ε e).mono fun j h x => by simpa only [Frame.K_smul] using h (g • x)

theorem sup (h : Below l U U' ψ) (k : Below l U U' φ) : Below l U U' (ψ ⊔ φ) := fun ε e => by
  filter_upwards [h _ (half_pos e), k _ (half_pos e)] with j h k x
  rw [Frame.K_sup, Frame.K_sup]
  exact (excess_inf_inf ..).trans (by linarith [h x, k x])

theorem of_small {V : Set G} (v : V ∈ 𝓝 1) (h : ∀ ψ : Profile G, tsupport ψ ⊆ V → Below l U U' ψ) (ψ) : Below l U U' ψ := by
  rw [← Divisor.star_star ψ]
  refine Generation.profile_induction (p := fun ψ => Below l U U' ψ.star) (U := ⊥) (nhdsSet_singleton.le (inv_mem_nhds_one G v))
    (fun ψ φ a b => by convert a.sup b; ext; simp) (fun g φ _ s _ => ?_) Level.bot_fixes
  convert (h φ.star (by simpa [Divisor.tsupport_star_eq, Set.inv_subset] using s)).about g⁻¹
  ext; simp

theorem boxes (s : ∀ j, (U j).space = (U' j).space) (h : ∀ᶠ α in thin G, Below l U U' α) :
    ∀ᶠ α in thin G, ∀ A B, InGraphs α A B → B ≠ 0 → ∀ x, Tendsto (fun j => exc ((U j).K x A) ((U' j).K x A)) l (𝓝 0) := by
  filter_upwards [tendsto_star_thin.eventually (thin_forall_le h)] with α h A B i n x
  obtain ⟨g, p⟩ : ∃ g, 0 < B g := by contrapose! n; exact Divisor.ext fun g => le_antisymm (n g) (B.nonneg g)
  have le : A.about g⁻¹ ≤ α.star := Divisor.le_def.2 fun u => by
    obtain z | z := (A.nonneg (u * g)).eq_or_lt
    · simp [← z]
    · simpa using (le_add_of_nonneg_right p.le).trans (i _ _ z p)
  have k : Below l U U' (A.about g⁻¹) := (eq_or_ne (A.about g⁻¹) 0).elim (fun z ε e => by simp [z, Frame.K_zero, s, e.le]) (h _ le)
  have e : (A.about g⁻¹).about g = A := by ext; simp
  exact Metric.tendsto_nhds.2 fun ε q => ((e ▸ k.about g) _ (half_pos q)).mono fun j h => by
    rw [Real.dist_0_eq_abs, abs_of_nonneg (exc_nonneg ..)]; linarith [h x]

end Below

theorem Below.of_thin [IsRich Ω] (m : T ∈ S.frames) (c : ∀ j, T.IsCopy (U j) ∧ (U j).space = ⊤) (c' : ∀ j, T.IsCopy (U' j) ∧ (U' j).space = ⊤)
    (h : ∀ᶠ α in thin G, Below l U U' α) (ψ) : Below l U U' ψ := by
  have sp (j) := (c j).2.trans (c' j).2.symm
  refine Below.of_small S.nhd_mem (fun ψ small ε e => ?_) ψ
  obtain ⟨W, f, -, d⟩ := S.exists_fits_off T.countable small 0
  have w := T.width_pos; have u := W.unit_pos
  have e' : 0 < ε / 4 * T.width ^ 2 := by positivity
  obtain ⟨δ, p, low⟩ := ψ.exists_lower_area e'
  obtain ⟨χ, out, -, -, high⟩ := ψ.exists_outside univ_mem e'
  obtain ⟨α, boxes, a, b, ⟨a', b', margin'⟩, z, margin⟩ := ((Below.boxes sp h).and ((S.thin_fits m).and ((S.thin_fits f.mem).and
    ((tendsto_star_thin.eventually ((S.thin_fits m).and ((S.thin_fits f.mem).and out.margin_left))).and
      (thin_ne_zero.and (ψ.inside_lower p).margin_left))))).exists
  obtain ⟨η, q, large⟩ := α.exists_lower_area (half_pos (Divisor.area_pos.2 z))
  have r : 0 < (α.lower η).area := by linarith [Divisor.area_pos.2 z]
  obtain ⟨s, H⟩ := exists_boxes_copies d.symm α (mul_pos e' r)
  have t : 0 < ε / 4 * (W.unit * (α.lower η).area) := by positivity
  filter_upwards [(tendsto_finsetSum s fun p _ => boxes _ _ p.2.1 p.2.2 p.1.1).eventually (ge_mem_nhds (sum_const_zero.trans_lt t))] with j sum x
  obtain ⟨g, o, -⟩ := Frame.exists_moves ((U j).countable.union (U' j).countable) fun _ : Unit => W
  have ⟨o, o'⟩ := Set.disjoint_union_left.1 (o ()).symm
  have fits {T V φ} (f : S.Fits T φ) (c : T.IsCopy V) : S.full.Fits V φ := ⟨⟨T, f.mem, c⟩, f.small, f.wide.trans c.width.ge⟩
  have k := Frame.IsCopy.move W (g ())
  have h₁ := (excess_kernel_mul_le (fits f k) (fits a' (c j).1) (fits b' k) (fits a (c' j).1) (fits b k) o o' (sp j) (α.inside_lower q) margin' margin x).trans
    (H _ _ _ (c' j).1 k o' (sp j))
  have h₂ := (U j).exc_le x out.le
  have h₃ := (U' j).exc_le x (ψ.inside_lower p).le
  rw [(c j).1.unit_of_top (c j).2] at h₂
  rw [(c' j).1.unit_of_top (c' j).2] at h₁ h₃
  have h₁ : exc ((U j).K x χ) ((U' j).K x (ψ.lower δ)) ≤ ε / 2 := le_of_mul_le_mul_right
    (h₁.trans ((add_le_add sum le_rfl).trans_eq (by rw [Frame.move_unit]; field_simp; ring))) (mul_pos u r)
  have h₂ := h₂.trans ((inv_mul_le_iff₀' (a := ε / 4) (by positivity)).2 (by linarith))
  have h₃ := h₃.trans ((inv_mul_le_iff₀' (a := ε / 4) (by positivity)).2 (by linarith))
  linarith [excess_triangle₄ ((U j).K x ψ) ((U j).K x χ) ((U' j).K x ψ), excess_triangle₄ ((U j).K x χ) ((U' j).K x (ψ.lower δ)) ((U' j).K x ψ)]

end SteinbergRankThree.Surface
