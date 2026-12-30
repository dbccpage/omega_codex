import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Holder.LipschitzProfiles
import Gln.GaussianModel.SteinbergRankThree.Surface.FatPointVanishing
import Gln.GaussianModel.MaassForms.Variety.Hull.SourceKernel

noncomputable section
namespace SteinbergRankThree.Descent.Tower.Holder
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology Finset Surface Var

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)
  {L : Frame Ω G P} {α γ ζ : Profile G} {ε : ℝ}

theorem fresh_two_cells (s : tsupport ζ ⊆ S.nhd) : ∀ᶠ L in v.fresh, ∃ x y, L.space ≤ L.K x ζ ⊔ L.K y ζ := by
  obtain ⟨δ, d, w, h⟩ := S.exists_grid s
  filter_upwards [v.fresh_mem, v.fresh_wide w, v.fresh_wide √(2 / δ)] with L m a b
  obtain ⟨n, x, le, h⟩ := h L (v.subset m) a
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := Nat.exists_eq_add_of_le' (by exact_mod_cast ((div_le_iff₀' d).1 (Real.sqrt_le_iff.1 b).2).trans le)
  have rest := (excess_iInf_le_sum (fun j : Fin n => L.excess_space_le₂ (x j.succ.succ) ζ) (hasSum_fintype _))
  grw [← show L.K (x 0) ζ ⊓ L.K (x 1) ζ ⊓ ⨅ j : Fin n, L.K (x j.succ.succ) ζ ≤ univ.inf fun j => L.K (x j) ζ from Finset.le_inf fun j _ =>
    Fin.cases (inf_le_left.trans inf_le_left) (Fin.cases (inf_le_left.trans inf_le_right) fun j => inf_le_right.trans (iInf_le _ j)) j,
    excess_inf_le₂, rest, Hulls.excess_inf_eq_add₂, inf_eq_right.2 (L.K_le ..), L.excess_space_le₂] at h
  refine ⟨x 1, x 0, excess_eq_zero₂.1 (le_antisymm ?_ (exc_nonneg ..))⟩
  simp only [sum_const, card_fin, nsmul_eq_mul] at h; push_cast at h
  rw [Hulls.exc_sup_eq_sub_of_le (L.K_le ..)]; linarith [L.excess_space_le₂ (x 1) ζ]

theorem generic_two_cells (g : S.Fits L γ) (a : S.Fits L α) {x y} (h : L.space ≤ L.K x γ ⊔ L.K y α) (e : 0 < ε) :
    ∀ᶠ y in S.generic, ∀ᶠ x in S.generic, L.unit * α.area - ε ≤ exc (L.K x γ) (L.K y α) := by
  filter_upwards [(S.isMeet_pow a.toWide (L.K x γ)).eventually_le (half_pos e)] with y' p
  filter_upwards [(S.isMeet_pow g.toWide (L.K y' α)).eventually_le (half_pos e)] with x' q
  rw [← excess_eq_zero₂, sup_comm, Hulls.exc_sup_eq_sub_of_le (L.K_le ..), S.exc_K a] at h
  simp only [pow_unit, inf_comm (L.K y' α)] at p q
  rw [excess_eq_rank_sub_rank_inf₂, S.rk_K g] at h ⊢; linarith [p y, q x]

variable [IsRich Ω]

theorem exists_ample [h : HasBumps G] : ∃ s : Set (Ω.Sub Unit), s.Countable ∧ (∀ Y ∈ s, v.Member Y) ∧ v.Ample s ∧
    ∀ N : SubField Ω, v.const ≤ N → (∀ Y ∈ s, N Y) → v.field ≤ N := by
  obtain ⟨V, b⟩ := (𝓝 (1 : G)).exists_antitone_basis
  have : Nonempty (Frame Ω G P) := (v.exists_frame one_pos).nonempty
  choose ψ lip one peak small using fun n => h.out _ (inter_mem (b.mem n) S.nhd_mem)
  choose! T mem width using fun w (p : 0 < w) => v.exists_frame p
  choose! Q q compl using fun w p => v.rich.exists_isCompl (v.field_le_overfield_const (v.const_le (v.const_space (mem w p))))
  have pos {t w : ℚ} (p : 0 < t) (l : S.bound * t ≤ w) : (0 : ℝ) < w := (mul_pos S.bound_pos (by simpa)).trans_le l
  have val (n) {t : ℚ} (p : 0 < t) : ((t : ℝ) • ψ n).peak = t := by simp [peak, p.le]
  have ne (n) {t : ℚ} (p : 0 < t) : (t : ℝ) • ψ n ≠ 0 := peak_pos.1 (by rwa [val n p, Rat.cast_pos])
  refine ⟨(fun p : ℕ × ℚ × ℚ => (T p.2.2).K v.pt ((p.2.1 : ℝ) • ψ p.1) ⊔ Q p.2.2) '' {p | 0 < p.2.1 ∧ S.bound * p.2.1 ≤ p.2.2},
    (Set.to_countable _).image _, ?_, fun W k => ?_, fun N c all => ?_⟩
  · rintro _ ⟨⟨n, t, w⟩, ⟨p, l⟩, rfl⟩
    have k := pos p l
    exact ⟨_, mem _ k, _, ⟨v.subset (mem _ k), fun _ m => (small n (tsupport_smul_subset _ _ m)).2, by rwa [val n p, width _ k]⟩, ne n p,
      (lip n).smul _, _, q _ k, compl _ k, rfl⟩
  · obtain ⟨n, k⟩ := b.mem_iff.1 k
    exact ⟨ψ n, one n, peak n, fun _ m => k (small n m).1, fun t w p l => have k := pos p l
      ⟨_, mem _ k, width _ k, _, ⟨(n, t, w), ⟨p, l⟩, rfl⟩, _, q _ k, compl _ k, rfl⟩⟩
  obtain ⟨w, lt⟩ := exists_rat_gt S.bound
  have k := S.bound_pos.trans lt
  refine v.fieldAt_bot.ge.trans (v.fieldAt_le_of_thin (mem w k) (show S.nhd ∈ 𝓝ˢ {1} by simpa using S.nhd_mem) c fun h => ?_)
  obtain ⟨W, nhd, δ, d, h⟩ := eventually_thin.1 (Level.thin_bot (G := G) ▸ h)
  obtain ⟨n, sub⟩ := b.mem_iff.1 nhd
  obtain ⟨t, p, l⟩ := exists_pos_rat_lt (lt_min d one_pos)
  rw [lt_min_iff] at l
  refine h _ (ne n p) (fun _ m => sub (small n (tsupport_smul_subset _ _ (subset_tsupport _ m))).1) (peak_le.1 ((val n p).trans_le l.1.le)) ?_
  have := N.inf (all _ ⟨(n, t, w), ⟨p, (mul_le_of_le_one_right S.bound_pos.le l.2.le).trans lt.le⟩, rfl⟩) (c (v.const_space (mem w k)))
  rwa [sup_inf_assoc_of_le _ (Frame.K_le ..), (compl w k).symm.inf_eq_bot, sup_bot_eq] at this

structure Shrinks (L : Frame Ω G P) (γ : Profile G) (β : ℝ) (Y B D : Ω.Sub Unit) : Prop where
  kernel : ∃ T ∈ v.frames, ∃ ψ, S.Fits T ψ ∧ ψ ≠ 0 ∧ v.Completes T ψ B
  on_left : On L.sitesᶜ Y
  on_right : On L.sitesᶜ B
  le : Y ≤ B
  share : (1 - β) * exc ⊤ Y ≤ exc ⊤ B
  const : v.const D
  inside : Y ⊓ L.space ≤ L.K v.pt γ ⊔ D
  thin : ∀ᶠ α in thin G, D ≤ B ⊔ L.K v.pt α

omit [IsRich Ω] in
theorem fresh_shrinks {ι : Type} [Fintype ι] {Y : ι → Ω.Sub Unit} (h : ∀ i, v.Member (Y i)) (s : tsupport ζ ⊆ S.nhd) (z : 0 < ζ 1) :
    ∀ᶠ L in v.fresh, ∃ C : ℕ, ∀ᶠ β : ℝ in 𝓝[>] 0, ∃ γ ≤ ζ, β ^ C ≤ γ.area ∧ ∀ i, ∃ B D, Shrinks v L γ β (Y i) B D := by
  choose T m ψ f ne lip Q q compl eq using h
  obtain ⟨C, h⟩ := Divisor.exists_margin lip ne z
  filter_upwards [v.fresh_mem, v.fresh_fits s, eventually_all.2 fun i =>
    (v.fresh_fits (f i).small).and ((v.fresh_disjoint (T i).countable).and (v.fresh_off (Q i)))] with L l fit all
  refine ⟨C, ?_⟩
  filter_upwards [h, Ioo_mem_nhdsGT one_pos] with β ⟨γ, le, big, h⟩ b
  refine ⟨γ, le, big, fun i => ?_⟩
  obtain ⟨χ, sub, margin, lt⟩ := h i
  obtain ⟨k, d, o⟩ := all i
  obtain ⟨δ, p, near⟩ := χ.exists_lower_area (sub_pos.2 lt)
  rw [sub_sub_cancel] at near
  have low := (χ.lower_le_self δ).trans sub
  have off (φ) : On L.sitesᶜ ((T i).K v.pt φ) := On.mono (Frame.on_K ..) d.subset_compl_left
  have rank {φ} (f : S.Fits (T i) φ) : exc ⊤ ((T i).K v.pt φ ⊔ Q i) = (T i).unit * φ.area := by
    rw [← (compl i).sup_eq_top, Hulls.excess_sup_eq_add₅, excess_eq_zero₂.2 le_sup_right, sup_right_idem, ← Hulls.excess_inf_self₂, sup_inf_assoc_of_le _ (Frame.K_le ..),
      (compl i).symm.inf_eq_bot, sup_bot_eq, S.exc_K f, zero_add]
  rw [← eq]
  refine ⟨_, L.D (T i) χ ⊔ Q i, ⟨_, m i, _, (f i).mono low, area_pos.1 ((mul_pos (sub_pos.2 b.2) (area_pos.2 (ne i))).trans_le near), _, q i, compl i, rfl⟩,
    Class.sup _ (off _) o, Class.sup _ (off _) o, by gcongr, ?_, Class.sup _ (v.const_D l (m i) d (k.mono sub) ((f i).mono sub)) (q i), ?_,
    (thin_inGraphs χ p).mono fun α g => ?_⟩
  · rw [rank (f i), rank ((f i).mono low), mul_left_comm]; exact mul_le_mul_of_nonneg_left near (T i).unit_pos.le
  · have := S.le_D_sup (A := 0) (k.mono sub) ((f i).mono sub) d (fit.mono le) v.pt (margin_mono margin le_rfl tsub_le_self le_rfl)
    rw [L.K_zero, inf_comm] at this
    rw [Indep.sup_inf (On.indep_compl L.on_space (off _)).symm (On.indep_compl L.on_space o).symm]
    order
  · grw [L.D_le_box (T i) v.pt g, Frame.box]; order

end SteinbergRankThree.Descent.Tower.Holder
