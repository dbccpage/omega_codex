import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.Defs
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RootModule.Cells

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Lower

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) {R p : Frame Ω G P}
  {N A Z : Ω.Sub Unit} {Q : Set Site} {γ E : Profile G} {δ : ℝ}

theorem IsCell.fitsWideFrames_one (c : IsCell S E) : FitsWideFrames S 1 E := ⟨c.small.trans interior_subset, by nlinarith [c.wide, S.bound_pos, E.peak_nonneg]⟩

variable (S) in
theorem Lower.exists_isCell : ∃ E, IsCell S E ∧ 0 < E 1 := exists_pos <| by
  have s := thin_support (interior_mem_nhds.2 S.nhd_mem)
  filter_upwards [thin_ne_zero, s, tendsto_star.eventually s, (tendsto_peak_thin.const_mul (100 * S.bound)).eventually_le_const (u := 1) (by simp)]
    with E using .mk

variable (R p N A Q) in
structure Based : Prop where
  mem : R ∈ v.frames
  base : p ∈ v.frames
  wide : 1 ≤ p.width
  «over» : (sys N A).Over v.const v.field
  apart : Disjoint R.sites p.sites
  subset : R.sites ∪ p.sites ⊆ Q
  source : On (Q \ (R.sites ∪ p.sites)) N
  kernel : On (Q \ (R.sites ∪ p.sites)) A

variable [IsRich Ω]

variable (R p N A γ E δ Z) in
def NearlyInThickJets : Prop := exc Z (v.jets R E (v.jets p γ.star A)) ≤ δ * (R.unit * E.area * (p.unit * γ.area * exc N A))

variable {v}

namespace Based

variable (b : Based v R p N A Q)
include b

omit [IsRich Ω] in
theorem dom : v.dom p A := ⟨(Sys.over_sys.1 b.over).2.1, by sites [b.kernel]⟩

theorem dom_jets (f : S.Fits p γ) : v.dom R (v.jets p γ A) := ⟨v.field_jets b.base f b.dom, by sites [v.on_jets b.base f b.dom b.kernel, b.apart]⟩

omit [IsRich Ω] in
theorem move (σ) : Based v (R.move σ) (p.move σ) (perm σ N) (perm σ A) (σ '' Q) := by
  have e : σ '' (Q \ (R.sites ∪ p.sites)) = σ '' Q \ ((R.move σ).sites ∪ (p.move σ).sites) := by rw [Set.image_sdiff σ.injective, Set.image_union]; rfl
  exact ⟨v.move_mem b.mem σ, v.move_mem b.base σ, b.wide, (sys_perm σ N A).symm ▸ b.over, (Set.disjoint_image_iff σ.injective).2 b.apart,
    (Set.image_union ..).ge.trans (Set.image_mono b.subset), e ▸ On.image b.source σ, e ▸ On.image b.kernel σ⟩

end Based

theorem NearlyInThickJets.mono (h : NearlyInThickJets v R p N A Z γ E δ) {ε} (l : δ ≤ ε) : NearlyInThickJets v R p N A Z γ E ε :=
  h.trans <| mul_le_mul_of_nonneg_right l <| mul_nonneg (mul_nonneg R.unit_pos.le E.area_nonneg) (mul_nonneg (mul_nonneg p.unit_pos.le γ.area_nonneg) (exc_nonneg ..))

theorem NearlyInThickJets.move (h : NearlyInThickJets v R p N A Z γ E δ) (b : Based v R p N A Q) (f : S.Fits R E) (f' : S.Fits p γ.star) (σ) :
    NearlyInThickJets v (R.move σ) (p.move σ) (perm σ N) (perm σ A) (perm σ Z) γ E δ := by
  rwa [NearlyInThickJets, v.jets_move b.base f' b.dom, v.jets_move b.mem f (b.dom_jets f'), Emb.excess_hom_eq, Emb.excess_hom_eq]

variable (v)

theorem thin_nearlyInThickJets (c : IsCell S E) : ∃ C > (0 : ℝ), ∀ᶠ γ : Profile G in thin G, ∀ {R p N A Q}, Based v R p N A Q → ∀ u ≥ 1, u ≤ R.width → ∀ δ > (0 : ℝ),
    ∀ᶠ γ' : Profile G in thin G, ∀ Z, v.const Z → Z ≤ R.space ⊓ p.space →
      exc Z (R.K v.pt γ ⊔ (p.K v.pt γ' ⊔ A)) ≤ δ * (R.unit * γ.area * (p.unit * γ'.area * exc N A)) → NearlyInThickJets v R p N A Z γ (u • E) (C * δ) := by
  obtain ⟨E', i, s, -⟩ := E.exists_outside (subset_interior_iff_mem_nhdsSet.1 c.small) one_pos
  obtain ⟨F, ⟨sf, zf⟩, pos⟩ := exists_pos ((eventually_thin_fitsWideFrames S).and thin_ne_zero)
  have slim := ((eventually_thin_fitsWideFrames S).and (tendsto_star.eventually (eventually_thin_fitsWideFrames S))).and thin_ne_zero
  obtain ⟨α, ⟨⟨sa, sa'⟩, za⟩, m, l⟩ := (slim.and ((tendsto_star.eventually i.margin_left).and (thin_le_profile (lower_pos pos)))).exists
  have ze := Divisor.area_pos.2 c.ne_zero
  have ze' := ze.trans_le (Divisor.area_mono i.le)
  rw [← Divisor.area_pos] at za zf
  refine ⟨2 * E'.area * F.area / (α.area * E.area), by positivity, ?_⟩
  filter_upwards [slim, tendsto_star.eventually ((F.inside_lower (half_pos pos)).mono l le_rfl).margin_left] with γ ⟨⟨sg, sg'⟩, zg⟩ m' R p N A Q b u o w δ e
  have fp {φ} (s : FitsWideFrames S 1 φ) := s.fits ⟨b.base, b.wide⟩
  have fr {φ} (s : FitsWideFrames S 1 φ) := s.fits ⟨b.mem, le_trans o w⟩
  have dk := v.dom_K b.mem b.apart.symm γ
  have d := Class.sup _ dk b.dom
  have db := b.dom_jets (fp sg')
  rw [← Divisor.area_pos] at zg
  have := R.unit_pos; have := p.unit_pos; have := (Sys.over_sys.1 b.over).2.2
  have up := one_pos.trans_le o
  have h := v.excess_jets_le_excess_mark b.base (fp sf) v.tower.small Level.bot_fixes (v.fieldAt_bot.ge d.1) d.2
    (ε := F.area * δ * (R.unit * γ.area * (p.unit * exc N A))) (by positivity)
  rw [Level.thin_bot] at h
  filter_upwards [h, thin_ne_zero] with γ' h z Z cz l null
  rw [← Divisor.area_pos] at z
  obtain ⟨l, l'⟩ := le_inf_iff.1 l
  have h := h v (.refl _) rfl Z cz (by simpa)
  rw [Frame.excess_mark_right _ _ _ (by simpa), pow_unit, sup_assoc, sup_comm A] at h
  have le : v.jets p F (R.K v.pt γ ⊔ A) ⊓ R.space ≤ v.jets R α (v.jets p γ.star A) := by
    rw [v.jets_sup b.base (fp sf) dk b.dom, v.jets_K b.base (fp sf) b.mem b.apart.symm (fp sg) (fr sg), sup_assoc,
      sup_of_le_right (a := p.K ..) (by simpa using v.K_le_jets p F A), sup_inf_assoc_of_le _ (by simp)]
    refine sup_le (le_trans ?_ (v.jets_mono b.mem (fr sa) (v.dom_K b.base b.apart γ.star) db (by simpa using v.K_le_jets p _ A))) ?_
    · simp [v.jets_K b.mem (fr sa) b.base b.apart (fr sg') (fp sg')]
    · simpa using (v.vanishes_jets b.base (fp sf) (fp sg') m' b.dom).le_jets b.mem (fr sa) db.2
  have k := v.excess_jets_mul_le b.mem ((c.fitsWideFrames_one.smul up).fits ⟨b.mem, w⟩) db cz (by simpa) (fr sa) (fr sa')
    (margin_mono (margin_smul m up) (fun x => le_mul_of_one_le_left (Divisor.nonneg ..) (le_max_of_le_left o)) le_rfl le_rfl)
    ((Divisor.tsupport_smul_subset u E').trans s)
  rw [← le_div_iff₀ za] at k
  replace h := ((excess_mono₃ le_rfl le).trans_eq (Jets.excess_inf_of_le₈ l)).trans h
  simp only [NearlyInThickJets, Divisor.area_smul, max_eq_left up.le] at k ⊢
  grw [k, h, null]; apply le_of_eq; field_simp; ring

end SteinbergRankThree.Picard.Modules
