import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Lelong
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.VarietyAxioms
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.OneStage

noncomputable section

namespace SteinbergForms.Atom

open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub FilledFibreForms Cover Cover.Lengths
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep IsProj)
open SteinbergRankThree.Datum (ℓ)
open Tame (wt)
open Maass.Reduction.ValuationRanks.Valuations (diag)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K]

theorem exists_onto {S : Set Site} {N A : K.Sub Unit} {k : ℕ} (s : S.Countable) (o : On Sᶜ N) (a : On Sᶜ A) (l : A ≤ N) (big : 1 ≤ k * exc N A) :
    ∃ c w : Fin k → Bop K, (∀ j, (‖c j‖ ≤ 1 ∧ (c j).On Sᶜ) ∧ (Bop.val (c j)).image A = ⊥) ∧ (∀ j, (‖w j‖ ≤ 1 ∧ (w j).On Sᶜ) ∧ rg (w j) ≤ N) ∧ ∑ j, c j * w j = 1 := by
  obtain ⟨p, op, ip, dp, rfl⟩ := Bop.exists_proj_off s o
  obtain ⟨q, oq, iq, dq, rfl⟩ := Bop.exists_proj_off s a
  have pq : p * q = q := Bop.val_injective (Lin.Map.ext fun x => by
    obtain ⟨z, -, e⟩ := Lin.Map.mem_image.1 (l (Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩))
    simpa [e] using congr(Bop.val $dp z))
  have proj : IsProj (p - q * p) := ⟨(Bop.deep_zero_iff.2 ip).sub ((Bop.deep_zero_iff.2 iq).mul (Bop.deep_zero_iff.2 ip)),
    by simp [IsIdempotentElem, mul_sub, sub_mul, mul_assoc, ← mul_assoc p, ← mul_assoc q q, pq, dp, dq]⟩
  have rank : 1 ≤ k * (p - q * p).rank := by
    have := Bop.rank_add_le (p - q * p) (q * p)
    grw [sub_add_cancel, q.rank_mul_le_left] at this; grw [big, exc, sup_eq_left.2 l]; gcongr; exact sub_le_iff_le_add.2 this
  obtain ⟨U, sub, u, on⟩ := On.exists_countable (op.sub (oq.mul op))
  obtain ⟨F, -, inf, d⟩ := Stage.exists_room (s.union u)
  obtain ⟨π, h, r⟩ := Limit.exists_blocks_le (K := K) (m := fun _ : Unit => (k * (p - q * p).rank)⁻¹) inf (fun _ => by positivity)
    (by simpa only [Fintype.sum_unique] using inv_le_one_of_one_le₀ rank)
  rw [Set.disjoint_union_left] at d
  have comm := Bop.On.commute on (h.on ()) d.2
  obtain ⟨C, o⟩ := Bop.Copies.exists_off (k := k) (e := 1) (U := (p - q * p) * π ()) ⟨proj.deep.mul (h.proj ()).deep, IsIdempotentElem.mul_of_commute comm proj.idem (h.proj ()).idem⟩
    ⟨.one, mul_one _⟩ (by rw [Bop.On.rank_mul on (h.on ()) d.2, r, ← mul_assoc, mul_inv_cancel₀ (by positivity), Bop.rank_one]) s
    ((op.sub (oq.mul op)).mul ((h.on ()).mono d.1.subset_compl_left)) .one
  refine ⟨C.v, C.w, fun j => ⟨⟨Bop.deep_zero_iff.1 (C.deep_v j), (o j).1⟩, ?_⟩, fun j => ⟨⟨Bop.deep_zero_iff.1 (C.deep_w j), (o j).2⟩, ?_⟩, C.sum⟩
  · rw [← range_mul_eq_image, show C.v j * q = 0 by rw [← C.v_mul]; generalize C.v j = v; rw [comm.eq]; simp [mul_assoc, sub_mul, pq, dq]]
    rw [rg, ← Bop.span_lattice, Bop.lattice_zero, span_eq_bot]
  rw [show C.w j = p * C.w j by rw [← C.mul_w]; simp only [← mul_assoc, mul_sub, pq, dp], range_mul_eq_image]; exact Lin.Map.image_mono _ le_top

variable {G I O P : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I} {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O}
  {b : O → Leaf.Roots SteinbergRankThree.Half.Cl} {Y : Filled Γ V out b} {A : Y.Pt → V.K.Sub Unit} {κ κ' ε δ t : ℝ} {H : DimGroup} [MulAction H P] {S : Variety V.K H P}
  {pt : Y.Pt → P} (F : Framed Y.toFibre S pt) {ψ χ : Cell H} {D : Filling.Divisor n}

theorem IsSlow.mono (p : 0 < κ) (l : κ ≤ κ') : IsSlow Y κ' ε A → IsSlow Y κ ε A
  | ⟨w, s, m, near, U, u, a, h⟩ => ⟨w, s, m, near, U, u, a, fun g i => (h g i).mono fun y h => by
    have q := p.trans_le l
    filter_upwards [(tendsto_id.const_mul_atTop (div_pos p q)).eventually h, eventually_ge_atTop 0] with c h o
    rw [id, ← mul_assoc, mul_div_cancel₀ _ q.ne'] at h
    exact h.mono fun x h k => h (Eventually.mono k fun _ => .imp_right (Cells.antitone_shell _ _ (mul_le_of_le_one_left o ((div_le_one q).2 l)) ·))⟩

protected theorem IsSlow.perm (g : Equiv.Perm Site) : IsSlow Y κ ε A → IsSlow Y κ ε fun y => perm g (A y)
  | ⟨w, s, m, near, h⟩ => ⟨w, s.map (MulAction.toPerm g).toEmbedding, Finset.forall_mem_map.2 fun a i => Y.perm_mem g (m a i), by
    have a (y) : ((s.map (MulAction.toPerm g).toEmbedding).sup fun a => (Bop.val (a y)).range) = perm g (s.sup fun a => rg (a y)) := by
      rw [Finset.sup_map, Hom.map_finsetSup]; exact congrArg _ (funext fun _ => operatorRange_perm_smul ..)
    have b (x y t) : len ((s.map (MulAction.toPerm g).toEmbedding).sup fun a => (a x).lattice) (sub (perm g (A y)) ⊔ ball t) =
        len (s.sup fun a => (a x).lattice) (sub (A y) ⊔ ball t) := by
      rw [← len_move g (s.sup _), Hom.map_finsetSup, Hom.map_sup, move_sub, move_ball, Finset.sup_map]; simp only [← Bop.lattice_perm, Function.comp_def]; rfl
    simp only [a, b, Emb.excess_hom_eq]; exact ⟨near, h⟩⟩

theorem Controls.mono {Z X} (p : 0 < κ) (l : κ ≤ κ') (le : ∀ y, X y ≤ Z y) : Controls Y κ' ε t Z → Controls Y κ ε t X
  | ⟨J, i, A, e, h, s, k⟩ => ⟨J, i, A, e, fun j => ⟨(h j).1, (h j).2.1, (h j).2.2.mono p l⟩, s, fun y => (k y).imp fun _ => .imp_right (le y).trans⟩

theorem Controls.sup {Z X} (a : Controls Y κ ε t Z) (b : Controls Y κ δ t X) : Controls Y κ (ε + δ) t fun y => Z y ⊔ X y := by
  obtain ⟨⟨J, _, A, e, h, s, k⟩, J', _, A', e', h', s', k'⟩ := And.intro a b
  refine ⟨J ⊕ J', inferInstance, Sum.elim A A', Sum.elim e e', Sum.forall.2 ⟨h, h'⟩, by simpa using add_le_add s s', fun y => ?_⟩
  obtain ⟨⟨c, o, l⟩, c', o', l'⟩ := And.intro (k y) (k' y)
  refine ⟨Sum.elim c c', Sum.forall.2 ⟨o, o'⟩, ?_⟩
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]; simp only [Sum.elim_inl, Sum.elim_inr]; exact sup_le_sup l l'

omit [SteinbergRankThree.Datum] in
theorem exists_centred {M : Set H} (m : M ∈ 𝓝 1) : ∃ (α : Cell H) (a : _), (1, a) ∈ α ∧ α.supp ⊆ M ∧ ∀ p ∈ α, ∀ i, p.2 i < 1 := by
  obtain ⟨U, u, h⟩ := exists_nhds_split_inv m
  obtain ⟨α, z, s, low⟩ := (Cell.thin_ne_zero.and ((Cell.thin_support u).and (Cell.thin_forall (q := fun p => ∀ i, p.2 i < 1)
    (eventually_all.2 fun i => (((continuous_apply i).comp continuous_snd).tendsto _).eventually_lt_const one_pos)))).exists
  obtain ⟨g, a, m⟩ : ∃ g a, (g, a) ∈ α := by contrapose! z; ext; simp [z]
  exact ⟨α.about g⁻¹, a, by simpa, fun x i => by simpa using h _ (s ((α.supp_about_eq _).le i)) g (s (subset_closure ⟨a, m⟩)), fun (u, c) i => low (u * g⁻¹⁻¹, c) (Cell.mem_about.1 i)⟩

theorem eventually_fits (h : D.Ample) (l : ψ.supp ⊆ S.nhd) : ∀ᶠ τ : ℝ in 𝓝[>] 0, F.Fits D (τ • ψ) := nhdsWithin_le_nhds <|
  (eventually_all.2 fun i => ((by fun_prop : Continuous fun τ : ℝ => S.bound * (max τ 0 * ψ.peak i)).tendsto' 0 0 (by simp)).eventually_le_const (F.width_pos h i)).mono
    fun _ k => ⟨h, (Cell.supp_smul_subset ..).trans l, by rw [Cell.peak_smul]; exact k⟩

theorem Z_inf_le (h : F.Fits D ψ) (k : F.Fits D χ) (x) : F.Z D x (ψ ⊓ χ) ≤ F.Z D x ψ ⊔ F.Z D x χ := by
  have o : 0 ≤ S.bound := zero_le_one.trans S.one_le_bound
  have a := F.excess_frame_Z_eq_degree_mul_area (ψ := ψ ⊔ χ) ⟨h.1, by simp [Cell.supp_sup_eq, h.2, k.2], fun i => by
    rw [Cell.peak_sup]; exact (mul_max_of_nonneg _ _ o).trans_le (max_le (h.3 i) (k.3 i))⟩ x
  have b := F.excess_frame_Z_eq_degree_mul_area (ψ := ψ ⊓ χ) ⟨h.1, (Cell.supp_subset inf_le_left).trans h.2, (smul_le_smul_of_nonneg_left (Cell.peak_mono inf_le_left) o).trans h.3⟩ x
  have c := F.excess_frame_Z_eq_degree_mul_area h x; have d := F.excess_frame_Z_eq_degree_mul_area k x
  simp only [exc, sup_eq_left.2 (F.le ..)] at a b c d; rw [F.Z_sup h.1] at a
  exact (eq_of_le_of_rk_le (sup_le (F.Z_anti h.1 x inf_le_left) (F.Z_anti h.1 x inf_le_right))
    (by linarith [rk_sup_add_inf (F.Z D x ψ) (F.Z D x χ), congr(F.degree * $(ψ.area_sup_add_inf χ))])).ge

theorem controls_of_slow {T α} (f : F.Fits (wt n t) ψ) (f' : F.Fits (wt n t) ψ.star) (a : S.Fits T ψ) (m : ψ.star.Margin ψ α) (e : 0 < ε) {k : ℕ}
    (big : 1 ≤ k * (T.unit * ψ.area)) (l : k * ε ≤ δ) (slow : IsSlow Y κ ε fun y => T.K (pt y) ψ) : Controls Y κ δ t fun y => F.Z _ (pt y) α := by
  wlog d : Disjoint Y.sites T.sites generalizing T
  · obtain ⟨g, d, -⟩ := Frame.exists_moves Y.countable fun _ : Unit => T
    exact this (a.move (g ())) big (slow.perm _) (d ()).symm
  have full {ψ} (h : S.Fits T ψ) : S.full.Fits T ψ := ⟨S.subset_full h.1, h.2, h.3⟩
  refine ⟨Fin k, inferInstance, _, fun _ => ε, fun _ => ⟨e, ⟨F.algebraic a.1 ψ, _, T.countable, d, fun _ => T.on_K ..⟩, slow⟩, by simpa, fun y => ?_⟩
  obtain ⟨v, w, hv, hw, sum⟩ := exists_onto Y.countable (On.compl T.on_space d) (On.compl (T.on_K (pt y) ψ) d) (T.K_le ..) (S.exc_K a (pt y) ▸ big)
  refine ⟨v, hv, fun x mem => ?_⟩
  rw [show x = ∑ j, diag _ (Bop.val (v j)) (diag _ (Bop.val (w j)) x) by simpa using congr(diag _ (Bop.val $sum) x).symm]
  refine sum_mem fun j i => SetLike.le_def.1 (Finset.le_sup_of_le i ?_) (Lin.Map.mem_image.2 ⟨_, Lin.Map.mem_image.2 ⟨x, mem, rfl⟩, rfl⟩)
  have : (diag _ (Bop.val (w j))).image (F.Z (wt n t) (pt y) α) ≤ F.Z _ (pt y) α ⊓ T.space.pow _ :=
    le_inf (by simpa only [act_sub, sub_le_sub_iff_le] using diag_le_self (M := sub (F.Z (wt n t) (pt y) α)) (hw j).1.2 (hw j).1.1 (by have := F.on (wt n t) (pt y) α; sites))
      (by grw [← (hw j).2, rg, Lin.Map.range, ← diag_image_le]; exact Lin.Map.image_mono _ (by simp))
  grw [this, F.Z_le (F.algebraic a.1) d f (full a) f' (full (a.star f'.2)) (full a) m, Lin.Map.image_sup, inf_le_right (a := Y.frame _), diag_image_le, (hv j).2]
  simp only [pow_bot, sup_bot_eq]
  exact Lin.Map.image_le_iff.2 fun z m => Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨z, m, by
    obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 (mem_inf.1 m).1
    rw [← Lin.Map.comp_apply, (Frames.Acts.const (hv j).1.2).comp_one, Y.act_const _ (hv j).1.2, Lin.Map.comp_apply]⟩)

variable {E : S.Ground} (slow : SlowKernels Y E pt)
include slow

theorem SlowKernels.controls {α : Cell H} {c} (z : (1, c) ∈ α) (e : 0 < ε) :
    ∃ κ > 0, ∃ 𝓣 ≤ 𝓝[>] (0 : ℝ), 𝓣.NeBot ∧ ∀ t > 0, ∀ᶠ τ in 𝓣, Controls Y (τ * κ) ε t fun y => F.Z _ (pt y) (τ • α) := by
  obtain ⟨δ, p, m⟩ := Cell.exists_add_mem z
  obtain ⟨ψ, pos, sub, a, a', margin⟩ := (Cell.thin_ne_zero.and ((Cell.thin_le_cell (ψ := α.lower δ) (a := c) ⟨Cell.pos z, by simpa [p.le] using m⟩).and
    ((Cell.thin_support S.nhd_mem).and (Cell.tendsto_star_thin.eventually ((Cell.thin_support S.nhd_mem).and (α.inside_lower p).margin_left))))).exists
  replace pos := Cell.area_pos.2 pos
  obtain ⟨w, h, w0, wide⟩ := ((slow ψ a).and_eventually ((eventually_gt_atTop 0).and (eventually_all.2 fun i => eventually_ge_atTop (S.bound * ψ.peak i)))).exists
  have vol : 0 < H.vol fun _ => w := H.vol_pos fun _ => w0
  obtain ⟨κ, k, h⟩ := h (ε * ψ.area / (2 * H.vol fun _ => w)) (by positivity)
  refine ⟨κ, k, _, inf_le_left, frequently_iff_neBot.1 h, fun t t0 => eventually_inf_principal.2 ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_fits F (Atom.ample_wt t0) a, eventually_fits F (Atom.ample_wt t0) a'] with τ (q : 0 < τ) f f' ⟨T, m, width, h⟩
  have star : τ • ψ.star = (τ • ψ).star := by ext; simp
  have c : S.Fits T (τ • ψ) := ⟨E.subset m, f.2, fun i => by simpa [Cell.peak_smul, width, q.le, q, mul_left_comm S.bound] using wide i⟩
  have := T.unit_pos
  have rank : rk T.space = T.unit * (τ ^ (2 * H.m) * H.vol fun _ => w) := by rw [T.rk_space, width, ← H.vol_smul]; rfl
  have area : (τ • ψ).area = τ ^ (2 * H.m) * ψ.area := by rw [Cell.area_smul, max_eq_left q.le]
  have jets : 0 < T.unit * (τ • ψ).area := by rw [area]; positivity
  refine controls_of_slow F f (star ▸ f') c (star ▸ (margin.mono le_rfl sub le_rfl).smul τ) (by rw [rank]; positivity) ((div_le_iff₀ jets).1 (Nat.le_ceil _)) ?_ h
  have le := (S.exc_K c (pt Y.gauss.mean.nonempty.some)).ge.trans ((excess_le_rk₂ ..).trans (rk_le_one _))
  grw [Nat.ceil_le_two_mul (two_inv_lt_one.le.trans ((one_le_div jets).2 le))]
  exacts [by rw [area, rank]; apply le_of_eq; field_simp, by rw [rank]; positivity]

theorem SlowKernels.tiles (e : 0 < ε) : ∃ κ > 0, ∃ 𝓣 ≤ 𝓝[>] (0 : ℝ), 𝓣.NeBot ∧ ∀ M ∈ 𝓝 (1 : H), ∀ t > 0, ∀ᶠ τ in 𝓣, ∃ β : Cell H,
    (∀ p ∈ β, p.1 ∈ M ∧ ∀ i, p.2 i < τ) ∧ Controls Y (τ * κ) ε t fun y => F.Z _ (pt y) β := by
  obtain ⟨α, _, z, s, low⟩ := exists_centred S.nhd_mem
  obtain ⟨κ, k, 𝓣, le, ne, h⟩ := slow.controls F z (half_pos e)
  refine ⟨κ, k, 𝓣, le, ne, fun M m t p => ?_⟩
  obtain ⟨χ, _, z, sub, -⟩ := exists_centred (inter_mem S.nhd_mem m)
  obtain ⟨s', sub⟩ := Set.subset_inter_iff.1 sub
  obtain ⟨κ', k', _, le', _, h'⟩ := slow.controls F z (half_pos e)
  obtain ⟨ρ, h', f, (q : 0 < ρ)⟩ := ((h' t p).and (((eventually_fits F (Atom.ample_wt p) s').and self_mem_nhdsWithin).filter_mono le')).exists
  filter_upwards [h t p, le (eventually_fits F (Atom.ample_wt p) s), le (Ioo_mem_nhdsGT (div_pos (mul_pos q k') k))] with τ h f' ⟨o, l⟩
  refine ⟨τ • α ⊓ ρ • χ, fun (u, a) m => ⟨sub (subset_closure ⟨_, (Cell.mem_smul.1 m.2).2⟩), fun i => (div_lt_one o).1 (low _ (Cell.mem_smul.1 m.1).2 i)⟩, ?_⟩
  exact add_halves ε ▸ (h.sup (h'.mono (mul_pos o k) ((le_div_iff₀ k).1 l.le) fun _ => le_rfl)).mono (mul_pos o k) le_rfl fun _ => Z_inf_le F f' f _

end SteinbergForms.Atom
