import Gln.GaussianModel.SteinbergRankThree.Surface.RigidPoints.FixedLocus
import Gln.GaussianModel.SteinbergRankThree.Surface.RigidPoints.Cokernel
import Gln.GaussianModel.MaassForms.RichFields.CancellationPoints
noncomputable section
namespace SteinbergRankThree.Rigidity
open GaussianFoundations GaussianFoundations.Galois Maass Divisor Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (F : S.Ground)
  {L T T' : Frame Ω G P} {α β θ φ ψ : Profile G} {γ : G} {x : P} {C : Ω.Sub Unit} {ε : ℝ}

def score (L : Frame Ω G P) (α : Profile G) (g : G) (C : Ω.Sub Unit) (T T' : Frame Ω G P) : Ω.Sub Unit → ℝ :=
  quotientTensorCorank (T.space ⊓ T'.space) L.space ((T.translate g⁻¹).D L α ⊓ T'.space ⊔ T.space ⊓ T'.space ⊓ C)

theorem lower_bound_functional (e : γ • x = x) (p : 0 < β 1) (f : S.Fits L α) (i : φ.Inside α) (g : G) (m : T ∈ S.frames) (m' : T' ∈ S.frames)
    (d : Disjoint T.sites T'.sites) (l : Disjoint (T.sites ∪ T'.sites) L.sites) (o : On (T.sites ∪ T'.sites)ᶜ C) :
    ∃ Y, On (T.sites ∪ T'.sites) Y ∧ locus T T' γ β ≤ Y ∧ Y ≤ T.space ⊓ T'.space ∧ 0 < exc (T.space ⊓ T'.space) Y ∧
      exc (T.space ⊓ T'.space) Y * (L.unit * φ.area - dist (L.K (g • x) α) C) ≤ score L α g C T T' Y := by
  obtain ⟨a, q, h⟩ := exists_thin i.inGraphs
  obtain ⟨t, z, lo, hi, u, v⟩ := (thin_ne_zero.and ((locus_le_box e p T T').and
    ((thin_le_profile (ψ := (g⁻¹ • a).about g) (by simpa)).and ((S.thin_fits m).and (S.thin_fits m'))))).exists
  refine ⟨_, T.on_box T' x t t, lo, T.box_le .., Frame.excess_box₃ d x t t ▸ mul_pos (excess_space_kernel_pos u z x) (excess_space_kernel_pos v z x), ?_⟩
  calc _ ≤ exc (T.space ⊓ T'.space) (T.box T' x t t) * exc L.space (C ⊔ L.K (g • x) φ) := by
        refine mul_le_mul_of_nonneg_left ?_ (exc_nonneg ..)
        linarith [S.exc_K (f.mono i.le) (g • x), excess_triangle₄ L.space (C ⊔ L.K (g • x) φ) (L.K (g • x) φ), excess_self₃ (L.K (g • x) φ),
          excess_sup_le₂ C (L.K (g • x) φ) (L.K (g • x) φ), (excess_mono₃ (le_refl C) (L.K_anti (g • x) i.le)).trans ((excess_le_dist₂ ..).trans_eq (dist_comm ..))]
    _ = _ := (excess_inf_sup_of_on_compl₂ (Class.inf _ (On.inl T.on_space) (On.inr T'.on_space)) (T.on_box T' x t t) (On.compl L.on_space l)
      (Class.sup _ o (On.compl (L.on_K ..) l))).symm
    _ ≤ _ := by
      have b := (T.translate g⁻¹).D_le_box L (g • x) h
      have c := T.K_anti x hi
      have k : T.K x t ⊓ T'.space ≤ T.box T' x t t := le_sup_left
      have j := Indep.sup_inf (On.indep (T.on_K x t) T'.on_space d) (On.indep (L.on_K (g • x) φ) T'.on_space (Set.disjoint_union_left.1 l).2.symm)
      rw [Frame.box, Frame.translate_K, T.K_smul] at b
      clear * - b c k j
      exact excess_mono₃ le_rfl (by order)

theorem eventually_fixed_locus_excess_le (r : S.Rigid γ x) (p : 0 < θ 1) (m : L ∈ S.frames) :
    ∀ᶠ α : Profile G in thin G, ∀ (g : G) C, ∀ᶠ T' in late F, ∀ᶠ β in thin G, ∀ᶠ T in late F, ∀ Y,
      On (T.sites ∪ T'.sites) Y → locus T T' γ β ≤ Y → Y ≤ T.space ⊓ T'.space →
        score L α g C T T' Y + exc (T.K x θ ⊓ T'.space) Y * (L.unit * α.area) ≤
          exc (T.space ⊓ T'.space) Y * (L.unit * α.area + dist (L.K (g • x) α) C) := by
  obtain ⟨V, v, apart⟩ := r.apart _ (θ.continuous.continuousAt.eventually_const_lt (half_lt_self p))
  obtain ⟨B, q, small, low⟩ := exists_thin ((thin_support v).and (thin_le (half_pos p)))
  obtain ⟨φ, q, i⟩ := exists_inside q
  filter_upwards [S.thin_fits m, tendsto_star_thin.eventually ((S.thin_fits m).and i.margin_left), thin_le_profile q] with α f ⟨f', margin⟩ l g C
  filter_upwards [eventually_mem_frames₂ F, eventually_disjoint_sites₂ F L.countable, eventually_on_compl_sites₂ F C] with T' m' d' o'
  let E : Profile G := (g⁻¹ • B).about g
  have s : tsupport (θ ⊔ E - θ : Profile G) ⊆ (g * · * g⁻¹) ⁻¹' tsupport B ∩ {u | θ u ≤ θ 1 / 2} := by
    refine closure_minimal (fun u z => ?_) (((isClosed_tsupport B).preimage (by fun_prop)).inter (isClosed_le θ.continuous continuous_const))
    have : θ u < B (g * u * g⁻¹) := by simpa [E, mul_assoc] using apply_pos.2 z
    exact ⟨subset_tsupport B ((θ.nonneg u).trans_lt this).ne', this.le.trans (low _)⟩
  refine (le_locus F (F.subset m') le_sup_left fun d k => apart g d (small (s k).1) ((not_lt (α := ℝ)).2 (s k).2)).mono fun β h => ?_
  filter_upwards [h, eventually_fits_of_tsupport_subset F f'.small, eventually_disjoint_sites₂ F L.countable, eventually_disjoint_sites₂ F T'.countable, eventually_on_compl_sites₂ F C] with T h w d j o Y y lo hi
  have a := T.on_space; have b := T'.on_space; have c := L.on_space
  have k := L.on_K (g • x) α; have e := T.on_K x E
  have key := S.le_D_sup f' (w.translate g⁻¹) d.symm f (g • x) (A := 0) (B := B) (margin_mono margin le_rfl (by simpa) le_rfl)
  rw [L.K_zero, Frame.translate_K, T.K_smul, Frame.D_star, Frame.translate_space] at key
  have key := (inf_le_inf_right T'.space key).trans_eq (Indep.sup_inf (On.indep ((T.translate g⁻¹).on_D L α) b (j.union_left d'.symm)) (by sites))
  have bound := cokernel_add_le₂ (R := T.sites ∪ T'.sites) (N := T.space ⊓ T'.space) (X := T.K x E ⊓ T'.space) (C := C)
    (Δ := (T.translate g⁻¹).D L α ⊓ T'.space) (by sites) (by sites) y (by sites) (by sites) (by sites) (inf_le_inf_right _ (T.K_le ..)) hi
    (L.K_le (g • x) α) (by unfold E; convert key using 1 <;> ac_rfl)
  rw [S.exc_K f] at bound
  have := L.unit_pos; have := α.area_nonneg
  have t : exc (T.K x θ ⊓ T'.space) Y ≤ exc (T.K x E ⊓ T'.space) Y :=
    (excess_mono₃ (h.trans (sup_le_sup lo (inf_le_inf_right _ (T.K_anti x le_sup_right)))) le_rfl).trans ((excess_sup_le₂ ..).trans (by simp))
  grw [t, ← excess_le_dist₂]
  exacts [bound, exc_nonneg ..]

theorem dist_down (f : S.Fits L ψ) (e : 0 < ε) (x : P) : ∀ᶠ θ in thin G, ∀ᶠ T' in late F, ∀ᶠ T in late F,
    ∀ {R Y N} (c : Cancel R Y N), R = T.sites ∪ T'.sites → N = T.space ⊓ T'.space → Disjoint c.new L.sites →
      exc (T.K x θ ⊓ T'.space) Y ≤ ε * exc N Y → dist (c.down (T.D L ψ ⊓ T'.space)) (L.K x ψ) ≤ 4 * ε := by
  obtain ⟨δ, p, lo⟩ := ψ.exists_lower_area (div_pos e L.unit_pos)
  obtain ⟨φ, i, -, -, hi⟩ := ψ.exists_outside univ_mem (div_pos e L.unit_pos)
  filter_upwards [thin_inGraphs ψ p, i.margin_right, thin_support S.nhd_mem] with θ a b s
  filter_upwards [eventually_disjoint_sites₂ F L.countable] with T' d'
  filter_upwards [eventually_disjoint_sites₂ F L.countable, eventually_disjoint_sites₂ F T'.countable, eventually_fits_of_tsupport_subset F s, eventually_fits_of_tsupport_subset F f.small] with T d j t w
  rintro _ Y _ c rfl rfl n h
  rw [excess_of_ge₂ c.le, ← div_le_iff₀ c.pos] at h
  have pos := c.pos
  have pow (Q : Ω.Sub Unit) : Q.pow Unit = Q := by ext; simp
  have o₁ := T.on_D L ψ; have o₂ := T'.on_space; have o₃ := c.disjoint; have o₄ := T.on_K x θ
  have o : On c.newᶜ (T.D L ψ ⊓ T'.space) := by sites
  have k (χ) : On (T.sites ∪ T'.sites ∪ c.new)ᶜ (L.K x χ) := by sites [L.on_K x χ]
  have u : exc (c.down (T.D L ψ ⊓ T'.space)) (L.K x (ψ.lower δ)) ≤ ε := by
    simp only [c.excess_down_left_eq_div o (k _), pow]
    refine le_trans (div_le_div_of_nonneg_right ?_ pos.le) h
    have a := T.D_le_box L x a
    have b := Indep.sup_inf (On.indep o₄ o₂ j) (On.indep (L.on_K x (ψ.lower δ)) o₂ d'.symm)
    unfold Frame.box at a
    clear * - a b
    exact (excess_mono₃ (by order) (by order)).trans (excess_sup_right_le _ _ (L.K x (ψ.lower δ)))
  have v : exc (L.K x φ) (c.down (T.D L ψ ⊓ T'.space)) ≤ ε := by
    simp only [c.excess_down_right_eq_div (k _) o, pow]
    refine le_trans (div_le_div_of_nonneg_right ?_ pos.le) h
    have a := S.le_D_sup w f d t x (A := 0) (B := φ) (by simpa)
    have b := Indep.sup_inf (On.indep o₄ o₂ j) (On.indep o₁ o₂ (j.union_left d'.symm))
    rw [T.K_zero] at a
    clear * - a b
    exact (excess_mono₃ (by order) (by order)).trans (excess_sup_right_le _ _ (T.D L ψ ⊓ T'.space))
  rw [sub_le_comm, le_div_iff₀' L.unit_pos] at lo
  rw [← sub_le_iff_le_add', le_div_iff₀' L.unit_pos] at hi
  generalize c.down (T.D L ψ ⊓ T'.space) = X at u v
  linarith [dist_eq_excess_add_excess X (L.K x ψ), excess_triangle₄ X (L.K x (ψ.lower δ)) (L.K x ψ), excess_triangle₄ (L.K x ψ) (L.K x φ) X, L.exc_le x i.le,
    L.exc_le x (ψ.lower_le_self δ)]

end SteinbergRankThree.Rigidity
