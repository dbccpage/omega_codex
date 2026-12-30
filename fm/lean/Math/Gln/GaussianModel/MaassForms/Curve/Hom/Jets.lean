import Gln.GaussianModel.MaassForms.Curve.Values
import Gln.GaussianModel.MaassForms.Curve.Hom.Haar
import Gln.GaussianModel.MaassForms.Curve.Divisor.DisjointCells

noncomputable section

namespace Maass.Morphisms

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι : Type} [Finite ι]
  {C : Curve Ω G P} (v : C.Var) {T U : Frame Ω G P} {E E' : Divisor G P} {A S X : Ω.Sub ι} {w ε : ℝ} {y : P}

theorem indep_K (o : On T.sitesᶜ X) (E) : Indep X (T.K E) := On.indep o (T.on_K E) disjoint_compl_left

theorem mark_anti (h : E ≤ E') : T.mark E' X ≤ T.mark E X := sup_le_sup_right (pow_mono (T.K_anti h)) _

theorem mark_sup (o : On T.sitesᶜ X) : T.mark (E ⊔ E') X = T.mark E X ⊓ T.mark E' X := by
  refine eq_of_le_of_rk_le (le_inf (mark_anti le_sup_left) (mark_anti le_sup_right)) ?_
  have r {Q} (q : On T.sites Q) (l : Q ≤ T.K 0) := rk_layer_pow (indep_K o 0) (On.indep o q disjoint_compl_left) l
  rw [eq_sub_of_add_eq' (rk_sup_add_inf (T.mark E X) _)]
  simp only [Frame.mark, ← sup_sup_distrib_right, ← Lin.Sub.pow_sup, r (T.on_K _) (T.K_le _),
    r (Class.sup _ (T.on_K E) (T.on_K E')) (sup_le (T.K_le _) (T.K_le _))]
  rw [T.K_sup, eq_sub_of_add_eq' (rk_sup_add_inf (T.K E) _)]; linarith

theorem excess_inf_finsetInf_le {I : Type} {Y : Ω.Sub ι} (l : S ≤ Y) (s : Finset I) (X : I → Ω.Sub ι) : exc S (Y ⊓ s.inf X) ≤ ∑ i ∈ s, exc S (X i) := by
  induction s using Finset.cons_induction with
  | empty => simp [excess_eq_zero₂.2 l]
  | cons i s n h => rw [Finset.inf_cons, Finset.sum_cons, inf_left_comm]; linarith [excess_inf_le₂ S (X i) (Y ⊓ s.inf X)]

theorem mark_finsetSup (o : On T.sitesᶜ X) {I : Type} (s : Finset I) (E : I → Divisor G P) :
    T.mark (s.sup E) X = (T.K 0).pow ι ⊓ s.inf fun i => T.mark (E i) X := by
  induction s using Finset.cons_induction with
  | empty => simp [Frame.mark]
  | cons i s n h => rw [Finset.inf_cons, Finset.sup_cons, inf_left_comm, mark_sup o, h]

theorem field_mark (m : T ∈ v.frames) (a : v.field A) (ψ : Profile G) : v.field (T.mark (ψ.about v.pt) A) := by
  have := v.field_K m ψ; have := v.const_le m.2.K_zero
  unfold Frame.mark; in_class

theorem exists_frame (A : Ω.Sub ι) (w) {R : Set Site} (c : R.Countable) : ∃ T ∈ v.frames, T.width = w ∧ On T.sitesᶜ A ∧ Disjoint T.sites R := by
  obtain ⟨S, s, o⟩ := exists_on A
  obtain ⟨T, m, e, d⟩ := v.exists_frame w (s.union c)
  exact ⟨T, m, e, On.compl o (d.mono_right (by simp)), d.mono_right (by simp)⟩

theorem exists_disjoint_finset_orbit (x : P) (M : ℝ) {α : Profile G} (p : 0 < α.mass) (l : α.mass ≤ 1) : ∃ s : Finset P, ↑s ⊆ MulAction.orbit G x ∧
    (s : Set P).PairwiseDisjoint α.about ∧ (s.card * α.mass : ℝ) ∈ Set.Icc M (max M 0 + 1) := by
  classical
  obtain ⟨z, o, d⟩ := Divisor.exists_disjoint_cells α (Points.unbounded (G := G) x)
  have i : Injective z := fun a b e => by_contra fun n => p.ne' (by simpa using congrArg Divisor.mass ((d n).eq_bot_of_le (e ▸ le_rfl)))
  refine ⟨(Finset.range ⌈max M 0 / α.mass⌉₊).image z, by simp [Set.subset_def, o], (d.range_pairwise (r := (Disjoint on α.about))).mono (by simp), ?_⟩
  rw [Finset.card_image_of_injective _ i, Finset.card_range]
  refine ⟨(le_max_left M 0).trans ((div_le_iff₀ p).1 (Nat.le_ceil _)), ?_⟩
  grw [Nat.ceil_lt_add_one (by positivity), add_mul, div_mul_cancel₀ _ p.ne', one_mul, l]

variable [Complete Ω]

theorem h0_sub_le (a : v.field A) (w t) : v.h0 A w - v.h0 A (w - t) ≤ t * rk (v.step A w) := by
  linarith [v.h0_eq_step a w, v.le_ht (v.subbundle_step a w) (w - t), v.h0_mono (v.mem_field_of_bdl (v.subbundle_step a w)) a (v.step_le a w) (w - t)]

variable [IsRich Ω]

theorem excess_sections_mark_le_of_low_divisor (a : v.field A) (p : 0 < ε) : ∃ δ > 0, ∀ T ∈ v.frames, On T.sitesᶜ A → ∀ (E : Divisor G P) X, (∀ x, E x ≤ δ) → On T.sitesᶜ X →
    (∀ x, 0 < E x → exc (v.val x A) X ≤ ε) → exc (v.Γ T A) (T.mark E X) ≤ 2 * ε * T.unit * E.mass := by
  refine (Divisor.exists_thin_packing (P := P) (v.jets_Γ_val a p)).imp fun δ => And.imp_right fun h T m o E X l x e => le_of_forall_pos_le_add fun η q => ?_
  have u := T.unit_pos
  obtain ⟨θ, t, small⟩ := exists_pos_mul_lt q (Nat.card ι * T.unit)
  obtain ⟨n, α, z, c, d, le, fill⟩ := h E l θ t
  set F := ∑ i, (α i).about (z i) with f
  have mass : F.mass = ∑ i, (α i).mass := by simp [f]
  refine (excess_triangle₄ _ (T.mark F X) _).trans (add_le_add ?_ ?_)
  · grw [← Divisor.mass_mono le, mass, f, Divisor.sum_eq_sup fun i _ j _ n => Divisor.disjoint_about (d n), mark_finsetSup x,
      excess_inf_finsetInf_le (v.Γ_le T A), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := T.jets_triangle ((v.val (z i)).on a o) x ((α i).about (z i)) (v.Γ T A)
    grw [(c i).1 T m o, e _ (c i).2, Frame.jets, div_le_iff₀ u, Divisor.mass_about] at this
    · linarith
    · simp
  · refine (excess_sup_right_le ..).trans (le_trans ?_ small.le)
    grw [excess_pow, T.excess_kernel_le, Divisor.mass_sub le, mul_assoc]
    gcongr; linarith

theorem rk_Γ_sup (m : T ∈ v.frames) (a : v.dom T A) (E : Divisor G P) :
    rk (v.Γ T A ⊔ (T.K E).pow ι) = T.unit * (v.h0 A T.width - v.h0 A (T.width - E.mass) + Nat.card ι * max (T.width - E.mass) 0) := by
  rw [eq_sub_of_add_eq (rk_sup_add_inf (v.Γ T A) _), v.rk_Γ_inf m a, v.rk_Γ m a, rk_pow, T.rk_K]; ring

theorem rk_step_le (a : v.field A) {r : ℝ} (h : ∀ t, v.h0 A w - v.h0 A (w - t) ≤ t * r) : rk (v.step A w) ≤ r := by
  obtain n | p := le_or_gt w 0
  · have := h 1
    grw [v.step_le_of_h0 a v.field.bot bot_le (by simp [v.h0_of_nonpos _ n])]
    simpa [v.h0_of_nonpos A n, v.h0_of_nonpos A (w := w - 1) (by linarith), rk_bot] using this
  obtain ⟨T, m, rfl, o, -⟩ := exists_frame v A w Set.countable_empty
  suffices T.unit * (rk (v.step A T.width) - r) ≤ 0 by nlinarith [T.unit_pos]
  refine ge_of_tendsto (v.tendsto_dist_step m ⟨a, o⟩) ?_
  filter_upwards [thin_mass_pos, tendsto_mass_thin.eventually_le_const p] with α q l
  grw [le_div_iff₀ q, ← abs_rk_sub_le, ← neg_le_abs, rk_Γ_sup v m ⟨a, o⟩, T.rk_mark (v.on_step a o _) (by simpa), Divisor.mass_about,
    max_eq_left (by linarith)]
  nlinarith [h α.mass, T.unit_pos]

theorem excess_step_kernel_le (m : U ∈ v.frames) {α : Profile G} (l : α.mass ≤ U.width) (w) :
    (w - α.mass) * exc (U.K (α.about v.pt)) (v.step (U.K (α.about v.pt)) w) ≤ U.unit * (α.mass ^ 2 + C.bound * ∫ g, α g ^ 2) := by
  have k := v.field_K m α
  obtain ⟨T, t, e, d⟩ := v.exists_frame α.mass U.countable
  have z : v.h0 (U.K (α.about v.pt)) α.mass = 0 := by
    have := v.rk_Γ t ⟨k, On.compl (U.on_K _) d⟩
    rw [v.Γ_K t m d, ← inf_eq_left.2 ((U.D_le T α).trans inf_le_right), Frame.D_inf_K d.symm (by simp [e]), rk_bot, e] at this
    simpa [T.unit_pos.ne'] using this.symm
  have a := h0_sub_le v k w (w - α.mass)
  have b := (v.le_ht (v.subbundle_kernel m α) w).trans (v.ht_K_le m (α.mass_nonneg.trans l) α)
  rw [sub_sub_cancel, z] at a
  rw [excess_of_ge₂ (v.step_le k w)]
  rw [U.rk_K_of_le (by simpa), Divisor.mass_about] at b ⊢
  linarith

variable {v} (p : PPoint v.field Ω') (σ : PartialFieldEmb (v.adjoin y) Ω') (c : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, v.const X → σ X = p X)
include c

theorem point_step (m : T ∈ v.frames) (w : 0 < T.width) (a : v.dom T A)
    (h : Tendsto (fun α : Profile G => exc (σ (T.K (α.about y))) (p (T.K (α.about v.pt))) / α.mass) (thin G) (𝓝 0)) :
    p (v.step A T.width) = σ (v.val y (v.step A T.width)) := by
  let q := σ.toPPoint.comp (v.val y) fun _ _ _ => v.val_mem y
  have b := v.mem_field_of_bdl (v.subbundle_step a.1 T.width)
  have o := v.on_step a.1 a.2 T.width
  have t := ((v.tendsto_dist_step m a).const_mul 2).add (h.const_mul (Nat.card ι : ℝ))
  generalize v.step A T.width = B at *
  suffices T.unit * exc (q B) (p B) ≤ 0 from
    (eq_of_le_of_rk_le (a := q B) (excess_eq_zero₂.1 (by nlinarith [T.unit_pos, exc_nonneg (q B) (p B)])) ((p.rk_eq b).trans (q.rk_eq b).symm).le).symm
  refine (ge_of_tendsto t ?_).trans (by simp)
  filter_upwards [thin_mass_pos, tendsto_mass_thin.eventually_le_const w] with α pos l
  have k := v.field_K m α
  have z := v.const_le m.2.K_zero
  have g := v.const_Γ T A
  have j := v.field.sup (v.const_le g) (v.field.pow (κ := ι) k)
  have n := field_mark v m b α
  have mark (x : PPoint v.field Ω') : x (T.mark (α.about v.pt) B) = _ := x.map_layer_pow b z k (indep_K o _) (indep_K o _) (T.K_le _)
  have i (x : PPoint v.field Ω') {E} (e : v.field (T.K E)) := On.indep (x.on b o) (p.on e (T.on_K E)) disjoint_compl_left
  set J := v.Γ T A ⊔ (T.K (α.about v.pt)).pow ι
  set M := T.mark (α.about v.pt) B
  have e₁ : T.unit * α.mass * exc (q B) (p B) ≤ exc (q M) (p M) := by
    have := exc_pow_sup_inf_pow (i q z) (i q k) (i p z) (i p k) (p.mono k z (T.K_le _))
    rw [p.rk_eq z, p.rk_eq k, T.rk_K_of_le (by simpa using w.le), T.rk_K_of_le (by simpa), ← mark p] at this
    refine le_trans (by simp; linarith) (this.symm.trans_le ((excess_sup_le₂ ..).trans ?_))
    rw [excess_eq_zero₂.2 (mark p ▸ le_sup_left), zero_add, mark q, show q (T.K 0) = p (T.K 0) from (congrArg _ (v.val_const y m.2.K_zero)).trans (c m.2.K_zero)]
    exact excess_mono₃ le_sup_right le_rfl
  have e₂ : exc (q J) (p J) ≤ Nat.card ι * exc (σ (T.K (α.about y))) (p (T.K (α.about v.pt))) := by
    have k' := (v.adjoin_le.1 (le_refl (v.adjoin y))).2 T m α
    have : v.val y J = v.Γ T A ⊔ (T.K (α.about y)).pow ι := (v.val y).eq_of_ge j
      (le_trans (by rw [(v.val y).map_pow k, v.val_K y m, v.val_const y g]) ((v.val y).sup_le (v.const_le g) (v.field.pow k))) (by simp [J, rk_Γ_sup v m a])
    change exc (σ (v.val y J)) _ ≤ _
    grw [this, σ.map_sup (v.const_le_adjoin y g) (Class.pow _ k'), σ.map_pow k', c g, ← excess_pow, ← p.map_pow k]
    exact (excess_mono₃ le_rfl (p.sup_le (v.const_le g) (v.field.pow k))).trans ((excess_sup_sup ..).trans (by simp))
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, le_div_iff₀ pos]
  linarith [excess_triangle₄ (q M) (q J) (p M), excess_triangle₄ (q J) (p J) (p M), q.exc_value_le₂ n j, p.exc_value_le₂ j n, dist_eq_excess_add_excess J M, dist_nonneg (x := J) (y := M)]

theorem point_eq (m : T ∈ v.frames) (w : 0 < T.width) (h : ∀ ψ : Profile G, p (T.K (ψ.about v.pt)) = σ (T.K (ψ.about y))) (a : v.field A) :
    p A = σ (v.val y A) := by
  let q := σ.toPPoint.comp (v.val y) fun _ _ _ => v.val_mem y
  have closed : IsClosed {A : Ω.Sub ι | v.field A ∧ p A = q A} := (v.field.closed ι).isClosed_eq p.continuousOn q.continuousOn
  refine (closed.closure_subset (Metric.mem_closure_iff.2 fun ε e => (v.exists_subbundle_dist_lt₃ a e).imp fun B => And.imp_left fun b => ?_)).2
  have f := v.mem_field_of_bdl b
  refine closed.mem_of_tendsto (v.tendsto_step b) ((eventually_gt_atTop 0).mono fun W pos => ⟨v.mem_field_of_bdl (v.subbundle_step f W), ?_⟩)
  obtain ⟨U, u, rfl, o, d⟩ := exists_frame v B W T.countable
  have t := ((tendsto_mass_thin.add ((tendsto_integral_sq (G := G)).const_mul C.bound)).const_mul U.unit).div
    (tendsto_mass_thin.const_sub T.width) (by linarith)
  simp only [mul_zero, add_zero, zero_div] at t
  refine point_step p σ c u pos ⟨f, o⟩ (squeeze_zero' (.of_forall fun α => div_nonneg (by simp) (by simp)) ?_ t)
  filter_upwards [thin_mass_pos, tendsto_mass_thin.eventually_le_const pos, tendsto_mass_thin.eventually_lt_const w] with α n l l'
  have k := v.field_K u α
  have s := v.mem_field_of_bdl (v.subbundle_step k T.width)
  have : exc (σ (U.K (α.about y))) (p (U.K (α.about v.pt))) ≤ _ := le_trans (excess_mono₃ (by rw [← v.val_K y u]; rfl)
    ((point_step p σ c m w ⟨k, On.compl (U.on_K _) d.symm⟩ (by simp [h, tendsto_const_nhds])).ge.trans (p.mono s k (v.step_le k _)))) (q.exc_value_le₂ k s)
  have r := sub_pos.2 l'
  grw [Pi.div_apply, div_le_div_iff₀ n r, this, mul_comm, excess_step_kernel_le v u l]
  exact le_of_eq (by field_simp)

end Maass.Morphisms
