import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.Labels
import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.ProductJets
import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.MeasurableExtension
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Product

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Topology MeasureTheory Function Set
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

theorem Label.exists_density {P Γ H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsFoliation P Γ H]
    (L : Label K P Γ H) : ∃ c ≥ 0, Tendsto (fun i => (Fintype.card (L.Idx i) / σ.N i ^ Fintype.card (Var P) : ℝ)) σ.𝒰 (𝓝 c) := by
  lamination_instances P Γ H
  have p : 0 < volume.real L.window :=
    ENNReal.toReal_pos (L.isOpen_window.measure_ne_zero _ L.nonempty) (measure_ne_top_of_subset subset_closure L.bounded.measure_ne_top)
  have p := mul_pos L.unit_pos p
  exact ⟨_, div_nonneg (Bop.rank_nonneg _) p.le, ((L.rank_cut .univ).div_const _).congr fun i => by rw [univ_inter, mul_div_cancel_left₀ _ p.ne']⟩

variable {ι : Type} [Fintype ι] {P Γ H : ι → Type} [∀ a, Leaf (P a)] [∀ a, TopologicalSpace (H a)] [∀ a, MeasureSpace (H a)] [∀ a, Group (Γ a)]
  [∀ a, MulAction (Γ a) (P a)] [∀ a, MulAction (Γ a) (H a)] (L : ∀ a, Label K (P a) (Γ a) (H a))

def Apart : Prop := Pairwise fun a b => Disjoint (L a).allSites (L b).allSites

variable [∀ a, IsLamination (P a) (Γ a) (H a)]

namespace Apart

variable {L} (d : Apart L) {Z : ∀ a, Set (H a)} {Y : Set (∀ a, H a)}

include d in
theorem charts : Pairwise fun a b => Disjoint (L a).chart.sites (L b).chart.sites :=
  fun _ _ n => Finset.disjoint_coe.1 ((d n).mono subset_union_right subset_union_right)

variable (L) in
def law : Measure (∀ a, H a) := (∏ a, (L a).unit * (L a).exists_density.choose).toNNReal • volume.restrict (.pi univ fun a => (L a).window)

theorem real_law (m : MeasurableSet Y) : (law L).real Y = (∏ a, (L a).unit * (L a).exists_density.choose) * volume.real (Y ∩ .pi univ fun a => (L a).window) := by
  rw [law, measureReal_nnreal_smul_apply, measureReal_restrict_apply m,
    Real.coe_toNNReal _ (Finset.prod_nonneg fun a _ => mul_nonneg (L a).unit_pos.le (L a).exists_density.choose_spec.1)]

variable (L) in
theorem bounded : IsCompact (closure (.pi univ fun a => (L a).window)) := closure_pi_set univ (fun a => (L a).window) ▸ isCompact_univ_pi (L · |>.bounded)

instance : IsFiniteMeasure (law L) := by
  lamination_instances (∀ a, P a) (∀ a, Γ a) (∀ a, H a)
  have := isFiniteMeasure_restrict.2 (measure_ne_top_of_subset (μ := volume) subset_closure (bounded L).measure_ne_top)
  unfold law; infer_instance

include d in
theorem exists_cut : ∃ e, IsCutting (⋃ a, (L a).sites) (law L) e ∧
    ∀ Z : ∀ a, Set (H a), (∀ a, MeasurableSet (Z a)) → e (.pi univ Z) = .prod .univ fun a => (L a).cut (Z a) := by
  have _ (a) : SigmaFinite (volume : Measure (H a)) := by lamination_instances (P a) (Γ a) (H a); infer_instance
  let B := (fun Z => (Set.pi univ Z, Bop.prod .univ fun a => (L a).cut (Z a))) '' .pi univ fun a => {Z : Set (H a) | MeasurableSet Z}
  have b : Prod.fst '' B = Set.pi univ '' _ := image_image ..
  refine (exists_isCutting (B := B) (b ▸ generateFrom_pi.symm) (b ▸ isPiSystem_pi) (b ▸ ⟨fun _ => univ, by simp⟩) ?_).imp
    fun e h => ⟨h.1, fun Z m => h.2 _ ⟨Z, fun a _ => m a, rfl⟩⟩
  have k {Z Z' : ∀ a, Set (H a)} (m : ∀ a, MeasurableSet (Z a)) (m' : ∀ a, MeasurableSet (Z' a)) :=
    (Bop.prod_mul (F := .univ) d (fun a => (L a).cut_on_allSites (Z a)) fun a => (L a).cut_on_allSites (Z' a)).trans
      (Bop.prod_congr fun a _ => ((L a).cut_inter (m a) (m' a)).symm)
  rintro _ ⟨Z, m, rfl⟩ _ ⟨Z', m', rfl⟩
  simp only [mem_univ_pi, mem_ofPred_eq] at m m'
  refine ⟨.univ_pi m, by simpa using k m m, Bop.on_prod_iUnion fun a => (L a).on_cut _, Bop.norm_prod_le_one fun a => (L a).norm_cut _,
    (k m m').trans (by simpa only [inter_comm] using (k m' m).symm), ?_⟩
  rw [k m m', Bop.rank_prod d fun a => (L a).cut_on_allSites _, real_law (.inter (.univ_pi m) (.univ_pi m'))]
  simp only [← pi_inter_distrib, measureReal_def, volume_pi_pi, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ =>
    (tendsto_nhds_unique ((L a).rank_cut ((m a).inter (m' a))) ((L a).exists_density.choose_spec.2.const_mul _)).trans (mul_right_comm ..)

def cut : Set (∀ a, H a) → Bop K := d.exists_cut.choose

theorem isCutting : IsCutting (⋃ a, (L a).sites) (law L) d.cut := d.exists_cut.choose_spec.1

theorem cut_box (m : ∀ a, MeasurableSet (Z a)) : d.cut (.pi univ Z) = .prod .univ fun a => (L a).cut (Z a) := d.exists_cut.choose_spec.2 Z m

theorem cut_univ : d.cut univ = .prod .univ fun a => (L a).cut univ := by simpa using d.cut_box fun _ => .univ

theorem move_cut (γ : ∀ a, Γ a) (z : ∀ a, P a) (m : MeasurableSet Y) :
    (Bop.prod .univ fun a => (L a).move (γ a) (z a)) * d.cut Y = d.cut (γ • Y) * .prod .univ fun a => (L a).move (γ a) (z a) := by
  have n (a) {Z : Set (H a)} (m : MeasurableSet Z) : MeasurableSet (γ a • Z) := by lamination_instances (P a) (Γ a) (H a); exact m.const_smul _
  have c : Measurable fun g : ∀ a, H a => γ⁻¹ • g := by lamination_instances (∀ a, P a) (∀ a, Γ a) (∀ a, H a); exact measurable_const_smul _
  have k {Y : Set (∀ a, H a)} (m : MeasurableSet Y) : MeasurableSet (γ • Y) := preimage_smul_inv γ Y ▸ c m
  let x := Bop.prod .univ fun a => (L a).move (γ a) (z a)
  refine sub_eq_zero.1 <| eq_zero_of_generators (f := fun Y => x * d.cut Y - d.cut (γ • Y) * x) (μ := law L + (law L).map (γ⁻¹ • ·))
    generateFrom_pi.symm isPiSystem_pi ⟨fun _ => univ, by simp⟩ ?_ (fun Z Z' m m' e => ?_) (fun Z m => ?_) Y m
  · rintro _ ⟨Z, m, rfl⟩
    simp only [mem_univ_pi, mem_ofPred_eq] at m
    rw [show γ • Set.pi univ Z = .pi univ fun a => γ a • Z a by ext; simp [mem_smul_set_iff_inv_smul_mem], d.cut_box m, d.cut_box fun a => n a (m a),
      Bop.prod_mul d (fun a => (L a).on_move ..) fun a => (L a).cut_on_allSites _,
      Bop.prod_mul d (fun a => (L a).cut_on_allSites _) fun a => (L a).on_move .., sub_eq_zero]
    exact Bop.prod_congr fun a _ => (L a).move_cut _ _ (m a)
  · rw [smul_set_union, d.isCutting.union m m' e, d.isCutting.union (k m) (k m') (disjoint_smul_set.2 e)]; noncomm_ring
  · rw [measureReal_add_apply, map_measureReal_apply c m, preimage_smul_inv, ← d.isCutting.rank_eq m, ← d.isCutting.rank_eq (k m)]
    exact (Bop.rank_sub_le ..).trans (add_le_add (Bop.rank_mul_le_right ..) (Bop.rank_mul_le_left ..))

variable (L) in
theorem measurable_window (γ : ∀ a, Γ a) (a) : MeasurableSet (γ a • (L a).window) := by
  lamination_instances (P a) (Γ a) (H a); exact (L a).isOpen_window.measurableSet.const_smul _

end Apart

def Label.pi [DecidableEq ι] (d : Apart L) : Label K (∀ a, P a) (∀ a, Γ a) (∀ a, H a) where
  toJets := .pi (fun a => (L a).toJets) d.charts
  window := .pi univ fun a => (L a).window
  isOpen_window := isOpen_set_pi finite_univ fun a _ => (L a).isOpen_window
  bounded := Apart.bounded L
  nonempty := univ_pi_nonempty_iff.2 fun a => (L a).nonempty
  sites := ⋃ a, (L a).sites
  countable := countable_iUnion fun a => (L a).countable
  disjoint := by
    suffices ∀ b a, Disjoint (L a).sites (L b).chart.sites by simpa
    intro b a; obtain rfl | n := eq_or_ne a b
    exacts [(L a).disjoint, (d n).mono subset_union_left subset_union_right]
  cut := d.cut
  cut_window := by rw [d.cut_box (by simpa using Apart.measurable_window L 1), d.cut_univ]; simp only [Cuts.cut_window]
  cut_inter := d.isCutting.inter
  cut_union := d.isCutting.union
  on_cut := d.isCutting.sites
  norm_cut := d.isCutting.norm_le
  unit := ∏ a, (L a).unit
  unit_pos := Finset.prod_pos fun a _ => (L a).unit_pos
  rank_cut m := by
    rw [d.isCutting.rank_eq m, Apart.real_law m, Finset.prod_mul_distrib, mul_right_comm]
    refine ((tendsto_finsetProd _ fun a _ => (L a).exists_density.choose_spec.2).congr fun i => ?_).const_mul _
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, ← Nat.cast_prod, ← Fintype.card_pi, ← Fintype.card_sigma]
  move γ z := .prod .univ fun a => (L a).move (γ a) (z a)
  on_move γ z := by simpa [iUnion_union_distrib] using Bop.on_prod_iUnion fun a => (L a).on_move (γ a) (z a)
  move_one z := by simp [Label.move_one, d.cut_univ]
  move_cut γ z _ := d.move_cut γ z
  move_mul γ δ z := by
    rw [show δ⁻¹ • Set.pi univ (L · |>.window) = .pi univ fun a => δ⁻¹ a • (L a).window by ext; simp [mem_smul_set_iff_inv_smul_mem],
      d.cut_box (Apart.measurable_window L _), Bop.prod_mul d (fun a => (L a).on_move ..) fun a => (L a).cut_on_allSites _,
      Bop.prod_mul d (fun a => (L a).on_move ..) fun a => (L a).on_move ..]
    exact Bop.prod_congr fun a _ => (L a).move_mul ..
  cut_move γ z := by
    rw [d.cut_univ, Bop.prod_mul d (fun a => (L a).cut_on_allSites _) fun a => (L a).on_move ..]; simp only [Label.cut_move]
  tame γ R := by
    refine (Mixes.pi d.charts (fun a b n => (d n).mono subset_union_left subset_union_right) fun a => ((L a).tame (γ a) R).comp (eval a)).mono le_rfl ?_
    rintro i _ ⟨m, h, rfl⟩
    choose n h e using h
    choose f o h using h
    obtain rfl := funext e
    exact ⟨outer f, ⟨isFn_outer (o · |>.1), fun z m => (nnnorm_prod ..).trans_le (Finset.prod_le_one fun a _ => (o a).2 _ (mem_region_pi.1 m a))⟩,
      fun 𝕜 g k z => Jets.piMat_mulVec_jet (fun a => (L a).toJets) d.charts (y := γ • z) (o · |>.1)
        (fun a => (IsFoliation.leafAction (H := H a)).isFn (γ a)⁻¹) (fun a g k => h a ⊥ g k _) k⟩

end SteinbergRankThree.Lam
