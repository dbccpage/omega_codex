import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.KernelProducts
import Gln.GaussianModel.SteinbergForms.Variety.Sections
import Gln.GaussianModel.SteinbergForms.Variety.Extension.GenericPoints

namespace SteinbergForms.HodgeMetricFramesVote

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell Variety

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : DimGroup} {P P' : Type} [MulAction G P] [MulAction G P'] {S : Variety Ω G P}
  {S' : Variety Ω' G P'} {W T T' : Frame Ω G P} {A B C α : Cell G} {η : ℝ}

theorem room_scale (h : α.Room B A C) {t : Width} (p : t.Pos) : (t • α).Room (t • B) (t • A) (t • C) := fun u v x y a m => by
  refine mem_scale.2 ⟨p, ?_⟩
  convert h u v (supp_scale_subset _ _ x) (supp_scale_subset _ _ y) (a / t) (m.imp (by rintro rfl; ext; simp) fun m => (mem_scale.1 m).2) using 2
  ext i; have := p i
  simp only [peak_scale p, Pi.div_apply, Pi.add_apply, Pi.smul_apply, Pi.sup_apply, Pi.mul_apply, ← mul_max_of_nonneg _ _ this.le, smul_eq_mul]
  field_simp

variable (S) in
structure Wider (η : ℝ) (W T : Frame Ω G P) : Prop where
  mem : W ∈ S.frames
  small : η ∈ Set.Icc 0 1
  le : T.width ≤ η • W.width
  apart : Disjoint W.sites T.sites

theorem Wider.fits (w : Wider S η W T) (f : S.Fits T A) : S.Fits W A := f.of_width_le w.mem (w.le.trans (smul_le_of_le_one_left W.width_pos.le w.small.2))

noncomputable def failure (W T T' : Frame Ω G P) (A B C α : Cell G) : ℝ := exc (W.D T C ⊓ T'.space) (T.D T' α ⊓ W.space ⊔ W.D T A ⊓ W.D T' B)

variable (S) in
def NearlyGenerates : Prop := ∀ ⦃W T T' A B C α η⦄, Wider S η W T → Wider S η W T' → S.Fits T C → S.Fits T' B → S.Fits T α → S.Fits T' α →
  Disjoint T.sites T'.sites → A ≤ C → α.Room B A C →
    failure W T T' A B C α ≤ rk W.space * (2 * (((1 + 2 * η) ^ (2 * G.m) - 1) * (rk T.space * rk T'.space)))

theorem NearlyGenerates.like (H : NearlyGenerates S) (h : S'.Like S) : NearlyGenerates S' := by
  intro W T T' A B C α η w w' c b a a' d l r
  obtain ⟨J, M, -⟩ := h.exists_mirror (U := ![W, T, T']) ⟨by simp [Fin.forall_fin_succ, w.mem, a.mem, b.mem],
    by simp [Pairwise, Fin.forall_fin_succ, w.apart, w.apart.symm, w'.apart, w'.apart.symm, d, d.symm]⟩
  have wide (j i) (n : 0 ≠ i) (w : Wider S' η W (![W, T, T'] i)) : Wider S η (M.frame j 0) (M.frame j i) :=
    ⟨M.mem .., w.small, by rw [M.width, M.width, ← mul_smul_comm]; exact mul_le_mul_of_nonneg_left w.le (M.pos j).le, M.sites j n⟩
  have k (j) := H (wide j 1 nofun w) (wide j 2 nofun w') (M.fits j 1 c) (M.fits j 2 b) (M.fits j 1 a) (M.fits j 2 a') (M.sites j nofun) (scale_mono _ l)
    (room_scale r (M.pos j))
  have := w.fits c; have := w.fits (c.mono l); have := w'.fits b; have := c.mono l
  unfold failure at k ⊢
  refine M.excess_le_of_parallel k ?_ fun j => ?_
  · rw [pow_unit]; intro x m; simpa [Fin.forall_fin_succ] using ⟨Frame.D_le_left _ _ _ m.1, Frame.D_le_right _ _ _ m.1, m.2⟩
  · simp [Frame.rk_space, M.width, G.vol_mul, Fin.prod_univ_three]; ring

variable [IsRich Ω] (v : S.Var)

theorem Γ_K_inf (w : Wider S η W T) (d : Disjoint W.sites T'.sites) (m : W ∈ v.frames) (n : T ∈ v.frames) (n' : T' ∈ v.frames) (f : S.Fits T A) :
    v.Γ W (T.K v.pt A ⊓ T'.space) = W.D T A ⊓ T'.space := by
  have o := On.compl T'.on_space d
  rw [v.Γ_inf m (v.dom_K n w.apart _) (v.dom_const (v.const_space n') o), v.Γ_K m n w.apart (w.fits f) f, v.Γ_const m (v.const_space n') o, pow_unit,
    ← inf_assoc, inf_right_comm, inf_eq_left.2 (Frame.D_le_left ..)]

theorem deficit_K_inf (w : Wider S η W T) (d : Disjoint W.sites T'.sites) (e : Disjoint T.sites T'.sites) (m : W ∈ v.frames) (n : T ∈ v.frames)
    (n' : T' ∈ v.frames) (f : S.Fits T A) : v.deficit W (T.K v.pt A ⊓ T'.space) ≤ ((1 + 2 * η) ^ (2 * G.m) - 1) * (rk T.space * rk T'.space) := by
  have a := S.excess_diagonal_le₃ (w.fits f) f w.apart
  have μ := mul_nonneg T.unit_pos.le A.area_nonneg
  have u := W.unit_pos
  grw [excess_of_ge₂ (W.D_le ..), (On.indep W.on_space T.on_space w.apart).rk_inf, G.vol_mono (b := (1 + 2 * η) • W.width)
    (add_nonneg (add_nonneg W.width_pos.le T.width_pos.le) (smul_nonneg S.bound_pos.le A.peak_nonneg)) (by grw [f.wide, w.le]; exact Eq.le (by module)),
    G.vol_smul, mul_left_comm W.unit, ← W.rk_space, ← S.rk_sub_rk_K f v.pt] at a
  rw [Var.deficit, Γ_K_inf v w d m n n' f, (On.indep (T.on_K ..) T'.on_space e).rk_inf, (On.indep (W.on_D ..) T'.on_space (d.union_left e)).rk_inf,
    sub_le_comm, le_div_iff₀ W.rk_pos]
  have q : 0 ≤ (1 + 2 * η) ^ (2 * G.m) - 1 := sub_nonneg.2 (one_le_pow₀ (by linarith [w.small.1]))
  linarith [mul_le_mul_of_nonneg_right a T'.rk_pos.le, mul_nonneg (mul_nonneg q (rk_nonneg (T.K v.pt A))) (mul_pos W.rk_pos T'.rk_pos).le]

theorem abs_failure (w : Wider S η W T) (w' : Wider S η W T') (d : Disjoint T.sites T'.sites) (m : W ∈ v.frames) (n : T ∈ v.frames) (n' : T' ∈ v.frames)
    (c : S.Fits T C) (b : S.Fits T' B) (a : S.Fits T α) (a' : S.Fits T' α) (l : A ≤ C) :
    |failure W T T' A B C α - rk W.space * exc (T.K v.pt C ⊓ T'.space) (T.D T' α ⊔ T.K v.pt A ⊓ T'.K v.pt B)| ≤
      rk W.space * (2 * (((1 + 2 * η) ^ (2 * G.m) - 1) * (rk T.space * rk T'.space))) := by
  have k := v.dom_K n w.apart; have k' := v.dom_K n' w'.apart
  have t := T.K_zero v.pt ▸ k 0; have t' := T'.K_zero v.pt ▸ k' 0
  have const := v.const_D n n' d a a'
  have dom := v.dom_const const (On.compl (T.on_D ..) (w.apart.union_right w'.apart))
  have x := deficit_K_inf v w w'.apart d m n n' c
  have y : v.deficit W (T.K v.pt A ⊓ T'.K v.pt B) ≤ 2 * (((1 + 2 * η) ^ (2 * G.m) - 1) * (rk T.space * rk T'.space)) := by
    have := v.deficit_sup_inf m (Class.inf _ (k A) t') (Class.inf _ (k' B) t)
    rw [inf_comm _ T.space, inf_inf_inf_comm, inf_eq_left.2 (T.K_le ..), inf_eq_right.2 (T'.K_le ..), inf_comm T.space] at this
    linarith [deficit_K_inf v w w'.apart d m n n' (c.mono l), deficit_K_inf v w' w.apart d.symm m n' n b,
      v.deficit_nonneg m (Class.sup _ (Class.inf _ (k A) t') (Class.inf _ (k' B) t))]
  have z := (v.deficit_const m const dom.2).le
  have q := mul_nonneg W.rk_pos.le ((v.deficit_nonneg m (Class.inf _ (k C) t')).trans x)
  rw [failure, ← Γ_K_inf v w w'.apart m n n' c, ← v.Γ_K m n w.apart (w.fits (c.mono l)) (c.mono l), ← v.Γ_K m n' w'.apart (w'.fits b) b,
    ← v.Γ_inf m (k A) (k' B), show T.D T' α ⊓ W.space = v.Γ W (T.D T' α) by rw [v.Γ_const m const dom.2, pow_unit]]
  have dx := Class.inf _ (k C) t'; have dy := Class.inf _ (k A) (k' B)
  generalize T.K v.pt C ⊓ T'.space = X, T.K v.pt A ⊓ T'.K v.pt B = Y, T.D T' α = Z at *
  rw [Var.deficit, sub_le_comm, le_div_iff₀ W.rk_pos] at x y z
  have le {U V : Ω.Sub Unit} (l : U ≤ v.Γ W V) (d : v.dom W V) := (rk_mono l).trans (v.rk_Γ_le m d)
  have s := Monotone.le_map_sup (f := v.Γ W (ι := Unit)) fun _ _ => v.Γ_mono W
  have p := le ((sup_le_sup_left (s Z Y) _).trans (s X _)) (by in_class)
  have r := le (v.Γ_inf m dom dy).ge (by in_class)
  have u := le ((inf_le_inf_left _ (s Z Y)).trans (v.Γ_inf m dx (Class.sup _ dom dy)).ge) (by in_class)
  refine abs_le.2 ⟨by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith, ?_⟩
  unfold exc; linarith [rk_sup_add_inf (v.Γ W Z) (v.Γ W Y), congr(rk W.space * $(rk_sup_add_inf Z Y))]

theorem nearlyGenerates (H : ∀ x, S.GeneratesAt .univ x) : NearlyGenerates S := by
  obtain ⟨_, _, _, _, _, _, S', e, v, -, all, frames⟩ := S.exists_var
  refine .like (S := S') (fun W T T' A B C α η w w' c b a a' d l r => ?_) e.source_like
  have n := all.ge a.mem; have n' := all.ge b.mem
  have h := (abs_le.1 (abs_failure v w w' d (all.ge w.mem) n n' c b a a' l)).2
  have t := (v.tendsto_excess₂ ((v.values_K n C).inf (v.values_const (v.const_space n')))
    ((v.values_const (v.const_D n n' d a a')).sup ((v.values_K n A).inf (v.values_K n' B)))).comp e.tendsto_generic
  rwa [tendsto_nhds_unique t (tendsto_const_nhds (x := 0) |>.congr fun x => ?_), mul_zero, sub_zero] at h
  obtain ⟨T, m, rfl⟩ := frames.le a.mem
  obtain ⟨T', m', rfl⟩ := frames.le b.mem
  rw [e.fits_iff ‹_›] at c b a a'
  rw [e.disjoint m m'] at d
  refine (excess_eq_zero₂.2 ?_).symm
  simpa [-le_inf_iff, e.K_eq m, e.K_eq m', e.space_eq m', e.D_eq m m' d] using e.emb.mono (H x trivial trivial c b a a' d l r)

theorem _root_.SteinbergForms.Variety.Ground.Generic.generatesAt [s : S.Generating] {F : S.Ground} {x} (g : F.Generic x) : S.GeneratesAt F.frames x := by
  obtain ⟨_, _, _, _, _, _, S₀, like, H⟩ := s.out
  intro T T' A B C α n n' c b a a' d l r
  refine excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' (ge_of_tendsto (x := 𝓝[>] 0) (f := fun η : ℝ => 4 * (((1 + 2 * η) ^ (2 * G.m) - 1) * (rk T.space * rk T'.space)))
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) ?_))
  filter_upwards [Ioo_mem_nhdsGT one_pos] with η p
  obtain ⟨W, m, width, e⟩ := F.exists_frame_off (T.countable.union T'.countable) ((T.width_pos.add T'.width_pos.le).smul (inv_pos.2 p.1))
  rw [eq_inv_smul_iff₀ p.1.ne'] at width
  rw [Set.disjoint_union_right] at e
  have w : Wider S η W T := ⟨F.subset m, ⟨p.1.le, p.2.le⟩, width ▸ le_add_of_nonneg_right T'.width_pos.le, e.1⟩
  have w' : Wider S η W T' := ⟨w.mem, w.small, width ▸ le_add_of_nonneg_left T.width_pos.le, e.2⟩
  exact le_of_mul_le_mul_left (by linarith [(nearlyGenerates H).like like w w' c b a a' d l r,
    (abs_le.1 (abs_failure ⟨F, x, g⟩ w w' d m n n' c b a a' l)).1]) W.rk_pos

end SteinbergForms.HodgeMetricFramesVote
