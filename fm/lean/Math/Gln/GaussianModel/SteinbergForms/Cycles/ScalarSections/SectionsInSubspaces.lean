import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.ForestRank

noncomputable section

namespace SteinbergForms

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Function SteinbergForms.Cube SteinbergForms.Frame Scalar

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {G : DimGroup} {P P' V E I K ι : Type} [MulAction G P] [MulAction G P'] [Fintype I] [Fintype ι]

namespace Choice

variable {U : I → Set Site} {N N' D : I → Ω.Sub Unit} {r r' : I → ℝ} {J : Ω.Sub ι} {p : ι → Finset I} {ε : ℝ}

theorem exists_near (x : Choice U N r) (h : Room U N') (o : ∀ i, On (U i) (D i)) (l : J ≤ cond D p) {R : Set Site} (c : R.Countable)
    (f : ∀ i, Disjoint R (x.spare i)) (e : 0 ≤ ε) (ex : ∀ i, ∃ Y ≤ N' i, rk Y = r' i ∧ exc (Y ⊓ D i) (x.sub i) ≤ ε) :
    ∃ y : Choice U N' r', (∀ i, Disjoint R (y.spare i)) ∧ y.meet J p ≤ x.meet J p + Fintype.card ι * Fintype.card I * ε := by
  obtain ⟨Q, d, q⟩ := exists_pairwise_disjoint (p := fun i Q => Q.Countable ∧ (Disjoint R Q ∧ ∀ j, Disjoint (U j) Q ∧ Disjoint (x.spare j) Q) ∧
      ∃ Y ≤ N' i, On (U i ∪ (x.spare i ∪ Q)) Y ∧ rk Y = r' i ∧ exc (Y ⊓ D i) (x.sub i) ≤ ε) fun i A a => by
    obtain ⟨Y, l, r, e⟩ := ex i
    obtain ⟨g, Q, fix, cQ, -, d, k⟩ := exists_perm_fresh ((h.countable i).union (x.countable i))
      (a.union (c.union (Set.countable_iUnion fun j => (h.countable j).union (x.countable j)))) Y
    simp only [Set.disjoint_union_left, Set.disjoint_iUnion_left] at d
    rw [← (perm g).excess_hom_eq, Hom.map_inf, On.fixed (On.inl (o i)) fix, On.fixed (x.on_sub i) fix] at e
    exact ⟨Q, cQ, d.1, cQ, d.2, _, ((perm g).mono l).trans_eq (On.fixed (On.inl (h.on_space i)) fix), Set.union_assoc .. ▸ k, by simpa, e⟩
  choose cQ fresh Y le oY rY near using q
  refine ⟨⟨Y, _, fun i => (x.countable i).union (cQ i), fun i j => (x.fresh i j).union_right ((fresh j).2 i).1, fun i j n =>
    ((x.disjoint n).union_right ((fresh j).2 i).2).union_left (((fresh i).2 j).2.symm.union_right (d n)), oY, le, rY⟩, fun i => (f i).union_right (fresh i).1, ?_⟩
  have k : exc (cond (Y ⊓ D) p) (cond x.sub p) ≤ Fintype.card ι * Fintype.card I * ε := by
    simp only [excess_eq_rank_sub_rank_inf₂, Cube.cond, sum_inf, rk_sum, ← sum_sub_distrib]
    refine (sum_le_card_nsmul _ _ (Fintype.card I * ε) fun a _ => ?_).trans (by simp [mul_assoc])
    have := Stars.exc_inf_finsetInf_le (p a) ⊤ (Y ⊓ D) x.sub
    simp only [top_inf_eq] at this
    grw [← excess_eq_rank_sub_rank_inf₂, this, sum_le_card_nsmul _ _ ε fun i _ => by exact near i, nsmul_eq_mul, card_le_univ]
  have := (excess_mono₃ (show J ⊓ cond Y p ≤ cond (Y ⊓ D) p from fun v m => mem_cond.2 fun a i k => ⟨mem_cond.1 m.2 a i k, mem_cond.1 (l m.1) a i k⟩)
    le_rfl).trans k
  grw [excess_eq_rank_sub_rank_inf₂, inf_right_comm, rk_mono (inf_le_left : J ⊓ cond x.sub p ⊓ _ ≤ _), sub_le_iff_le_add'] at this
  exact this

end Choice

namespace Twigs

variable [Fintype V] [Complete Ω] [Complete Ω'] [IsRich Ω] [IsRich Ω'] (F : Twigs G V E I)

def MeetLe (T : V → Frame Ω G P) (N : I → Ω.Sub Unit) (κ : I → ℝ) (J : Ω.Sub ι) (p : ι → Finset I) (c : ℝ) : Prop :=
  ∃ x : Choice (F.sites T) N fun i => κ i * rk (F.space T i), (∀ v i, Disjoint (T v).sites (x.spare i)) ∧ x.meet J p ≤ c * rk (joint T)

variable {F} {T : V → Frame Ω G P} {κ κ' : I → ℝ} {p : ι → Finset I} {c δ : ℝ}

omit [IsRich Ω] [Complete Ω] in
theorem share_eq (d : Pairwise fun u v => Disjoint (T u).sites (T v).sites) {i X} (l : X ≤ F.space T i) (o : On (F.sites T i) X) :
    share (fun v => (T v).space) X * rk (F.space T i) = rk X := by
  have j := rk_joint_pos d
  have p := (j.trans_le (rk_mono (F.joint_le_space T i))).ne'
  have := (F.room_block d).rk_section (z := some i) (G := X) (X := (⊤ : Ω.Sub Unit)) (κ := rk X / rk (F.space T i)) (by simpa) (by simpa)
    (by rw [block_some, div_mul_cancel₀ _ p]) (by simp)
  simp only [Lin.Sub.pow_unit, inf_block, top_inf_eq] at this
  rw [share, Lin.Sub.pow_unit, ← joint, inf_comm, this]; field_simp

theorem MeetLe.of_like [IsAddTorsionFree Ω.M] {S : Variety Ω G P} {S' : Variety Ω' G P'} (like : S'.Like S) {T'} (fam : S'.IsFamily T')
    (N : I → Scalar.Expr G Unit S'.bound (fun v => (T' v).width) .univ) (J : Scalar.Expr G ι S'.bound (fun v => (T' v).width) .univ)
    (X : K → Scalar.Expr G Unit S'.bound (fun v => (T' v).width) .univ)
    (inside : ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type} [MulAction G P] (T : V → Frame Ω G P) t,
      J.val T t ≤ (joint T).pow ι ⊓ cond (fun i => (N i).val T t) p ∧ ∀ i, (N i).val T t ≤ F.space T i ∧ On (F.sites T i) ((N i).val T t))
    {O} (near : O ∈ 𝓝 fun k => share (fun v => (T' v).space) ((X k).val T' 1)) (pos : 0 < δ)
    (h : ∀ (t : Width) T, t.Pos → S.IsFamily T → (∀ v, (T v).width = t * (T' v).width) → (fun k => share (fun v => (T v).space) ((X k).val T t)) ∈ O →
      F.MeetLe T (fun i => (N i).val T t) κ (J.val T t) p c) : F.MeetLe T' (fun i => (N i).val T' 1) κ (J.val T' 1) p (c + δ) := by
  let s (i) := share (fun v => (T' v).space) ((N i).val T' 1)
  have j := rk_joint_pos fam.sites
  have bounds (i) : κ i ∈ Set.Icc 0 (s i) := by
    obtain ⟨_, M, -⟩ := like.exists_mirror fam
    have := M.neBot
    have t (X : Scalar.Expr G Unit S'.bound (fun v => (T' v).width) .univ) :=
      tendsto_share M M.space le_rfl (fun _ => le_rfl) j (X.parallel M rfl injective_id fun _ => rfl)
    refine (isClosed_const.inter isClosed_Ici).mem_of_tendsto (t (N i)) (((tendsto_pi_nhds.2 (t <| X ·)).eventually_mem near).mono fun j o => ?_)
    obtain ⟨x, -⟩ := h _ _ (M.pos j) (M.isFamily j) (M.width j) o
    have p := (rk_joint_pos (M.sites j)).trans_le (rk_mono (F.joint_le_space _ i))
    exact ⟨nonneg_of_mul_nonneg_left (x.rk_sub i ▸ rk_nonneg _) p, le_of_mul_le_mul_right
      ((x.rk_sub i).ge.trans ((rk_mono (x.le i)).trans (share_eq (M.sites j) ((inside ..).2 i).1 ((inside ..).2 i).2).ge)) p⟩
  obtain ⟨ε, ε₀, small⟩ := exists_pos_mul_lt (mul_pos pos j) (rk (joint T') + Fintype.card ι * Fintype.card I)
  let κ' (i) := (κ i + 1 - s i - ε) ⊔ 0
  have sh {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type} [MulAction G P] (T : V → Frame Ω G P) (t Y) :
      share (F.block T) (J.val T t ⊓ Y) = rk (J.val T t ⊓ Y) / rk (joint T) := by
    rw [share, inf_block, inf_of_le_left (inf_le_of_left_le ((inside T t).1.trans inf_le_left))]
  have k := transfer like fam (col := F.colour) (F.blockExpr _ _) J (Sum.elim X N) (fun T _ v => inf_le (by simp))
    (fun i => j.trans_le (rk_mono (F.inf_block.ge.trans (inf_le (mem_univ i))))) (κ := κ') (fun _ => le_sup_right)
    (fun i => sup_le (show _ ≤ (1 : ℝ) by linarith [(bounds i).2]) zero_le_one) (O := {a | a ∘ .inl ∈ O ∧ ∀ i, a (.inr i) < s i + ε})
    (inter_mem (ContinuousAt.preimage_mem_nhds (Pi.continuous_precomp Sum.inl).continuousAt near)
      (eventually_all.2 fun i => (continuousAt_apply ..).eventually_lt_const (lt_add_of_pos_right _ ε₀))) p 
    (lt_add_of_pos_right (c + ε / 2) (half_pos ε₀)) fun t T q f w o => by
      have j := rk_joint_pos f.sites
      obtain ⟨x, fresh, l⟩ := h t T q f w o.1
      obtain ⟨y, fresh, m⟩ := x.exists_near (r' := fun i => κ' i * rk (F.space T i)) (F.room f.sites) ((inside T t).2 · |>.2) ((inside T t).1.trans inf_le_right)
        (Set.countable_iUnion fun v => (T v).countable) (by simp [fresh]) le_rfl fun i => by
        obtain ⟨le, oN⟩ := (inside T t).2 i
        obtain ⟨C, -, a, b, -, r⟩ := rich_top.exists_compl_in (X := (N i).val T t) (N := F.space T i) auxiliaryOperator_top trivial
        have e := rk_sup_add_inf (x.sub i) C
        rw [bot_unique ((inf_le_inf_right C (x.le i)).trans_eq b), rk_bot, r, excess_of_ge₂ le, x.rk_sub, ← share_eq f.sites le oN] at e
        obtain ⟨Y, -, -, l, r⟩ := rich_top.exists_between (N' := ⊥) (N := x.sub i ⊔ C) (t := κ' i * rk (F.space T i)) trivial trivial bot_le
          (rk_bot.trans_le (mul_nonneg le_sup_right (rk_nonneg _))) ((max_mul_of_nonneg _ _ (rk_nonneg _)).trans_le (sup_le (by
            have := mul_le_mul_of_nonneg_right (o.2 i).le (rk_nonneg (F.space T i)); dsimp at this; linarith) (by simp)))
        exact ⟨Y, l.trans (sup_le ((x.le i).trans le) a), r, (excess_eq_zero₂.2 (by grw [l, sup_inf_assoc_of_le _ (x.le i), inf_comm C, b, sup_bot_eq])).le⟩
      refine eventually_comp (f := id) injective_id (q := fun x => share (F.block T) (J.val T t ⊓ cond x p) ≤ _) ((Choice.eventually_meet_le (k := ⊤)
        (F.room f.sites) trivial (fun i => (inside T t).1.trans (inf_le_of_left_le (by gcongr; exact F.joint_le_space T i))) y
          (fun i => On.compl (J.on_val ..) (by simpa using (fresh i).symm)) p (mul_pos (half_pos ε₀) j)).mono fun z k => ?_) (by simp [blockExpr])
      rw [sh, div_le_iff₀ j]; exact k.trans (by linarith)
  have := Choice.general_neBot (r := fun i => κ' i * rk (F.space T' i)) (F.room fam.sites) rich_top (fun _ => trivial)
    (fun _ => mul_nonneg le_sup_right (rk_nonneg _)) fun i => mul_le_of_le_one_left (rk_nonneg _) (sup_le (by linarith [(bounds i).2]) zero_le_one)
  replace k : ∀ᶠ x : Choice (F.sites T') (F.space T') (fun i => κ' i * rk (F.space T' i)) in Choice.general ⊤, _ :=
    eventually_comp (q := fun x => share (F.block T') (_ ⊓ cond x _) ≤ _) injective_id k (by simp [blockExpr])
  have cR := Set.countable_iUnion fun v => (T' v).countable
  obtain ⟨x, l, fresh⟩ := (k.and (Choice.eventually_fresh cR)).exists
  replace l : x.meet (J.val T' 1) p ≤ _ := (div_le_iff₀ j).1 ((sh ..).ge.trans l)
  obtain ⟨y, fresh, m⟩ := x.exists_near (r' := fun i => κ i * rk (F.space T' i)) { F.room fam.sites with on_space i := ((inside T' 1).2 i).2 }
    ((inside T' 1).2 · |>.2) ((inside T' 1).1.trans inf_le_right) cR fresh ε₀.le fun i => by
    obtain ⟨le, oN⟩ := (inside T' 1).2 i
    obtain big | less := le_total (κ i * rk (F.space T' i)) (rk (x.sub i ⊓ (N i).val T' 1))
    · obtain ⟨Y, -, -, l, r⟩ := rich_top.exists_between trivial trivial bot_le (rk_bot.trans_le (mul_nonneg (bounds i).1 (rk_nonneg _))) big
      exact ⟨Y, l.trans inf_le_right, r, (excess_eq_zero₂.2 (inf_le_of_left_le (l.trans inf_le_left))).trans_le ε₀.le⟩
    obtain ⟨Y, -, a, b, r⟩ := rich_top.exists_between trivial trivial inf_le_right less
      ((mul_le_mul_of_nonneg_right (bounds i).2 (rk_nonneg _)).trans_eq (share_eq fam.sites le oN))
    refine ⟨Y, b, r, (excess_mono₃ inf_le_left inf_le_left).trans ((excess_of_ge₂ a).trans_le ?_)⟩
    linarith [rk_sup_add_inf (x.sub i) ((N i).val T' 1), rk_mono (sup_le (x.le i) le), x.rk_sub i, share_eq fam.sites le oN,
      mul_le_mul_of_nonneg_right (le_sup_left : _ ≤ κ' i) (rk_nonneg (F.space T' i)), mul_le_of_le_one_right ε₀.le (rk_le_one (F.space T' i))]
  exact ⟨y, fun v i => Set.disjoint_iUnion_left.1 (fresh i) v, by linarith⟩

end Twigs

end SteinbergForms
