import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.Crossing.Sections

noncomputable section
namespace QuaternionForms.Global.Export.Model
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Integers Lin.Sub Places Filter Topology MeasureTheory Crossing
open GaussianFoundations.Sheaf (sheaf)
open Set (range Icc Iio)
variable {Λ : Lin} [World Λ] [Large Λ] {Θ : Theta Λ} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {L : Type} [CField L] {φ : OpsIn L Λ}
  {α : Translations L Z} (M : Model N) (p : φ.PresentsCover N α) {κ : Measure Z} {P : Profile Z} {w : ℕ}

private theorem mem_lat {v} : v ∈ (M.kernels p).lat P w ↔ v ∈ width _ w ∧ (fun i : Fin w => v i) ∈ evecs φ (perm M.swap (M.K w P)) := by
  have : ofEnt v ∈ width L w ↔ v ∈ width _ w := by simp [mem_width, ← CSubring.Ty.coe_inj]
  exact and_comm.trans ((and_congr_right (M.mem_K' p)).trans (and_congr_left' this))

private theorem exists_generators (m : M.Mild P) (w) :
    ∃ u : ℕ → Poly (Entire L), (∀ l n, (u l n : L) ∈ (M.kernels p).tame) ∧ .span _ (range u) = (M.kernels p).lat P w := by
  obtain ⟨e, t, c, fix⟩ := M.exists_basis p ((m.good w).copy M.swap).tame Set.countable_empty (by simp)
  let u l : Poly (Entire L) := .onFinset (.range w) (fun n => if h : n < w ∧ l < w then e ⟨n, h.1⟩ ⟨l, h.2⟩ else 0) (by simp +contextual)
  refine ⟨u, fun l n => ?_, le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun l => (mem_lat M p).2
    ⟨mem_width.2 fun _ h => by simp [u, h.not_gt], ?_⟩)) fun v m => ?_⟩
  · rw [Finsupp.onFinset_apply]; split; exacts [(t ..).1, zero_mem _]
  · by_cases h : l < w <;> simp [u, h]; exacts [c ⟨l, h⟩, zero_mem _]
  obtain ⟨a, b⟩ := (mem_lat M p).1 m
  rw [show v = ∑ l : Fin w, MulOpposite.op (v l) • u l from ?_]
  · exact sum_mem fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  ext1 n
  obtain h | h := le_or_gt w n
  · simp [u, h.not_gt, mem_width.1 a n h]
  refine CSubring.Ty.ext ((injective_iff_map_eq_zero φ).2 (fun a e => by rw [← norm_eq_zero, ← φ.rank_map, e, ← map_zero φ, φ.rank_map, norm_zero]) ?_)
  ext x; simpa [u, h, ← CSubring.incl_apply] using (fix _ (b x) ⟨n, h⟩).symm

theorem rules_crossing (k : M.curve.square.energy.Crosses κ)
    (crt : ∀ P (z : RankType (Entire L)), (∀ f ∈ (M.kernels p).ideal P, z.rank ((Var.id L).pair (.id L) f) = 0) → z ∈ α.periodic (tsupport P))
    {B₀ B₁ C₀ C₁ : Profile Z} (hB : B₀ ⋐ B₁) (hC : C₀ ⋐ C₁) (d : Disjoint (tsupport B₁) (tsupport C₁)) : letI T := M.kernels p
    ∃ B ∈ Icc B₀ B₁, ∃ C ∈ Icc C₀ C₁,
      (∀ w, ∀ P ∈ ({B, C} : Set _), ∃ u : ℕ → Poly (Entire L), (∀ l n, (u l n : L) ∈ T.tame) ∧ .span _ (range u) = T.lat P w) ∧
      (∀ᶠ w in atTop, T.colength w (T.lat B w ⊔ T.lat C w) ≤ ∫⁻ σ, .ofReal (B.adj.conv C σ) ∂κ) ∧
      ∀ b : Entire L, (b : L) ∈ T.tame → (∀ z ∈ α.periodic (tsupport (B.adj.conv C)), z.rank b < 1) →
        ∀ r < ∫⁻ σ, .ofReal (B.adj.conv C σ) ∂κ, ∃ n, ∀ c, IsPow b n c → c ⫫ T.frame → c ⫫ T.swap • T.frame →
          ∀ᶠ w in atTop, r < T.colength w (T.lat B w ⊔ T.lat C w ⊔ .span _ ((Finsupp.single · c) '' Iio w)) := by
  obtain ⟨B, mB, b₀, b₁⟩ := M.exists_mild hB; obtain ⟨C, mC, c₀, c₁⟩ := M.exists_mild hC
  replace d : Disjoint (tsupport B) (tsupport C) := d.mono (fun _ m => subset_tsupport _ (b₁.pos m).ne') fun _ m => subset_tsupport _ (c₁.pos m).ne'
  have wide : ∀ᶠ w in atTop, Crossing.Pair M w B C := (tendsto_natCast_atTop_atTop.eventually_gt_atTop _).mono fun _ => .mk mB mC d
  refine ⟨B, ⟨b₀.le, b₁.le⟩, C, ⟨c₀.le, c₁.le⟩, by rintro w _ (rfl | rfl) <;> exact exists_generators M p ‹_› w,
    wide.mono fun w h => h.height_eq k ▸ h.colength_le p, fun b t sing r lt => ?_⟩
  replace t := Tame.isBundle_of_tame ((M.mem_tame p).1 t)
  have near {U} (o : IsOpen U) (s : tsupport (B.adj.conv C) ⊆ U) : ∃ P, B.adj.FitsInside C P ∧ 1 ∉ tsupport P ∧ tsupport P ⊆ U := by
    obtain ⟨Q, f⟩ := B.adj.exists_fitsInside C
    obtain ⟨P, f, s, -⟩ := Profile.exists_fitsInside_le (o.sdiff (isClosed_singleton (x := 1))) Q.continuous.continuousOn fun σ m τ n =>
      have := (Profile.tsupport_conv B.adj C).ge (Set.mul_mem_mul m n); ⟨⟨s this, fun e => one_notMem d (e ▸ this)⟩, f σ m τ n⟩
    exact ⟨P, f, fun m => (s m).2 rfl, fun _ m => (s m).1⟩
  have periodic {w v a z} (h : Crossing.Pair M w B C) (pos : 0 < tail (cross M w B C) v a) (y : HasType φ v z) :
      z ∈ α.periodic (tsupport (B.adj.conv C)) := by
    by_contra n
    have c : IsClosed {θ | ∀ a, z.rank (α.ent θ a - a) = 0} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun a => isClosed_eq (continuous_iff_continuousAt.2 fun θ => tendsto_iff_norm_sub_tendsto_zero.2 <|
        squeeze_zero (by simp) (fun _ => z.abs_rank_sub_le ..) ?_) continuous_const
      simpa using tendsto_iff_norm_sub_tendsto_zero.1 ((α.continuous a).tendsto θ)
    obtain ⟨P, f, o, s⟩ := near c.isOpen_compl fun θ m e => n ⟨θ, m, e⟩
    obtain ⟨θ, m, e⟩ := crt P z (y.rank_ideal M p fun _ _ j g => h.val_le f o g j pos)
    exact s m e
  obtain ⟨P, f, o, -⟩ := near isOpen_univ (by simp)
  obtain ⟨β, Q, j, pair, g, rank⟩ := exists_killer M o
  obtain ⟨ε, pos, lt⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 lt
  obtain ⟨n, big⟩ := exists_power (G := sheaf (M.K j Q) ⊔ sheaf (M.K j β)) ((sheaf (φ b).graph).map .snd)
    (by simp [Sheaf.sat_sheaf, (pair.left.good j).bdl, (pair.right.good j).bdl, pair.sup_K]) (B.mass / (j - rk (M.K j β))) (ε := ε) (by simpa)
  refine ⟨n, fun c pow _ off => wide.mono fun w h => ?_⟩
  obtain ⟨J, m, l, e⟩ := exists_lifts_pow t pow off
  have apart (P) : Sheaf.Apart J (sheaf (perm M.swap (M.K w P))) :=
    (Sheaf.Lies.apart_compl (Sheaf.lies_sheaf (Laurent.Frame.image_range ▸ On.image (M.on_K w P) _)) l).symm
  have bB := ((mB.good w).copy M.swap).bdl; have bC := ((mC.good w).copy M.swap).bdl
  rw [← h.height_eq k, ← h.area_eq f o] at lt
  refine (lt_of_add_lt_add_right (lt.trans_le (big (cross M w B C) J ((apart B).sup_right (apart C)) (by simp [e]) ?_))).trans_le
    (h.le_colength p le_sup_left fun v mem => ?_)
  · filter_upwards [ae_tail_zero ((sheaf (φ b).graph).map .snd)] with v e a pos
    obtain ⟨z, y⟩ := exists_type v p
    refine ⟨by simpa [e, y.share_eq t] using sing z (periodic h pos y), ?_⟩
    grw [h.tail_eq f o g pair.right pair.left j pos, div_mul_cancel₀ _ (sub_pos.2 rank).ne', cross, tail_anti le_sup_left, tail_sheaf, sheafCorank_sheaf bB,
      Emb.rk_eq, M.rk_K, ← le_max_left]
    simp
  let Y := width _ w ⊓ (lifts φ (cross M w B C ⊔ J.pow (Fin w))).comap (LinearMap.pi fun i : Fin w => Finsupp.lapply i.1)
  refine (sup_le (c := Y) (sup_le (fun v m => ?_) fun v m => ?_) (Submodule.span_le.2 ?_)) mem
  · exact ((mem_lat M p).1 m).imp_right fun m => lifts_mono (le_sup_of_le_left le_sup_left) (entireVectors_le_lifts bB m)
  · exact ((mem_lat M p).1 m).imp_right fun m => lifts_mono (le_sup_of_le_left le_sup_right) (entireVectors_le_lifts bC m)
  rintro _ ⟨i, l, rfl⟩
  exact ⟨Finsupp.single_mem_supported _ _ l, lifts_mono le_sup_right <|
    (congrArg (· ∈ lifts φ _) (by ext1; simp [Pi.single_apply, Finsupp.single_apply, Fin.ext_iff, eq_comm])).mp (single_mem_lifts m (⟨i, l⟩ : Fin w))⟩

end QuaternionForms.Global.Export.Model
