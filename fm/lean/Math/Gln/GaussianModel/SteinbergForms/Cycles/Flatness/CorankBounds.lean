import Gln.GaussianModel.SteinbergForms.Cycles.Flatness.LeafCube
import Gln.GaussianModel.SteinbergForms.Cycles.Paths

noncomputable section
namespace SteinbergForms.Cycle.Flat
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Function MeasureTheory SteinbergForms.Minors.Modules
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι κ : Type} [MulAction G P] {S : Variety Ω G P} [Fintype ι] [Fintype κ]

theorem supp_sup_le (ψ φ : Cell G) : (ψ ⊔ φ).supp ⊆ ψ.supp ∪ φ.supp := by
  simp only [Cell.supp, ← closure_union]; exact closure_mono fun _ => exists_or.1

theorem exists_cover (ψ : Cell G) {V : Set G} (v : V ∈ 𝓝 1) {ε} (e : 0 < ε) : ∃ (n : ℕ) (φ : Fin n → Cell G),
    (∀ i, ∃ g : G, (g • φ i).supp ⊆ V) ∧ univ.sup φ = ψ ∧ ∑ i, (φ i).area ≤ ψ.area + ε := by
  classical
  let W (g : G) := (g⁻¹ * ·) ⁻¹' interior V
  have o (g) : IsOpen (W g) := isOpen_interior.preimage (continuous_const_mul _)
  obtain ⟨t, cover⟩ := ψ.isCompact_supp.elim_finite_subcover W o fun g _ => Set.mem_iUnion.2 ⟨g, by simpa [W, mem_interior_iff_mem_nhds]⟩
  let A (i : Fin #t) := W (t.equivFin.symm i); let ν := (G.jets.restrict ψ).map Prod.fst
  have : IsFiniteMeasure (G.jets.restrict ψ) := isFiniteMeasure_restrict.2 ψ.finite
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e #t
  choose O sub op lt using fun i => (disjointed A i).exists_isOpen_le_add ν (ENNReal.ofReal_pos.2 d).ne'
  obtain ⟨n, φ, g, h, sup⟩ := ψ.exists_sup_subset (W := fun g => {x | (g ∉ ψ.supp → x ∉ ψ.supp) ∧ ∀ i, g ∈ disjointed A i → x ∈ O i ∩ A i}) fun g =>
    (eventually_imp_distrib_left.2 fun m => ψ.isCompact_supp.isClosed.compl_mem_nhds m).and
      (eventually_all.2 fun i => eventually_imp_distrib_left.2 fun m => ((op i).inter (o _)).mem_nhds ⟨sub i m, disjointed_subset A i m⟩)
  let Φ (i) := ({k | g k ∈ disjointed A i} : Finset _).sup φ
  have le (i) : Φ i ≤ ψ := Finset.sup_le fun k _ => (h k).2
  have supp (i) : (Φ i).supp ⊆ O i ∩ A i := sup_induction (p := fun χ : Cell G => χ.supp ⊆ _) (by simp [show (⊥ : Cell G) = 0 from rfl])
    (fun _ a _ b => (supp_sup_le ..).trans (Set.union_subset a b)) fun k m _ x => ((h k).1 x).2 i (mem_filter.1 m).2
  refine ⟨#t, Φ, fun i => ⟨(t.equivFin.symm i : G)⁻¹, fun x m => ?_⟩, (Finset.sup_le fun i _ => le i).antisymm (sup.ge.trans (Finset.sup_le fun k _ x m => ?_)), ?_⟩
  · rw [Cell.supp_translate_eq] at m; exact interior_subset (by simpa [A, W] using (supp i m).2)
  · obtain ⟨a, b, c⟩ := Set.mem_iUnion₂.1 (cover (not_imp_not.1 ((h k).1 (Cell.mem_supp (a := x.2) m)).1 (Cell.mem_supp (a := x.2) ((h k).2 m))))
    obtain ⟨i, z⟩ := Set.mem_iUnion.1 ((iUnion_disjointed (f := A)).ge (Set.mem_iUnion.2 ⟨t.equivFin ⟨a, b⟩, by simpa [A] using c⟩ : g k ∈ _))
    exact le_sup (f := Φ) (mem_univ i) (le_sup (f := φ) (by simpa) m)
  have a (i) : (Φ i).area ≤ ν.real (disjointed A i) + δ := by
    refine (ENNReal.toReal_mono (by finiteness) ((lt i).trans' ?_)).trans_eq (by rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal d.le]; rfl)
    rw [Measure.map_apply measurable_fst (op i).measurableSet, Measure.restrict_apply (measurable_fst (op i).measurableSet)]
    exact measure_mono fun x m => ⟨(supp i (Cell.mem_supp (a := x.2) m)).1, le i m⟩
  have b := sum_measureReal_le_measureReal_univ (μ := ν) (s := univ) (t := disjointed A)
    (fun i _ => disjointedRec (fun _ _ m => m.diff (o _).measurableSet) (o _).measurableSet) ((disjoint_disjointed A).set_pairwise _)
  grw [a, sum_add_distrib, b, ← small]; simp [ν, map_measureReal_apply measurable_fst, Cell.area]

theorem le_of_small {μ : Cell G → ℝ} {ψ : Cell G} {V : Set G} (v : V ∈ 𝓝 1) {C} (c : 0 ≤ C) (add : ∀ a ≤ ψ, ∀ b ≤ ψ, μ (a ⊔ b) ≤ μ a + μ b)
    (h : ∀ a ≤ ψ, (∃ g : G, (g • a).supp ⊆ V) → μ a ≤ C * a.area) : μ ψ ≤ C * ψ.area := le_of_forall_pos_le_add fun ε e => by
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e C; obtain ⟨n, φ, a, b, k⟩ := exists_cover ψ v d
  have le (i) : φ i ≤ ψ := b ▸ le_sup (mem_univ i)
  have (s : Finset _) : μ (s.sup φ) ≤ C * ∑ i ∈ s, (φ i).area := by
    induction s using cons_induction with
    | empty => simpa using h 0 (Cell.zero_le _) ⟨1, by simp⟩
    | cons i s _ j => grw [sup_cons, add _ (le i) _ (Finset.sup_le fun i _ => le i), j, h _ (le i) (a i), sum_cons, mul_add]
  grw [← l, ← mul_add, ← k, ← this, b]

variable [IsRich Ω] [S.Smooth] {T : Tuple Ω G P ι} {M : Tuple Ω G P κ} (t : ∀ i, T.frame i ∈ S.frames) (m : ∀ k, M.frame k ∈ S.frames) (d : Disjoint T.sites M.sites)
  (π : ι → κ) {w : Width} (lo : ∀ k, ∑ i, (T.frame i).width ≤ (M.frame k).width) (hi : ∀ k, (M.frame k).width ≤ w)

variable (T M) in
def corank (χ : ι → Cell G) : ℝ := exc (T.space ⊓ M.space) (univ.sup fun i => (M.frame (π i)).D (T.frame i) (χ i))

include t m d lo

theorem corank_sup [DecidableEq ι] {χ : ι → Cell G} (small : ∀ i, S.Small (χ i)) (wide : ∀ i, S.bound • (χ i).peak ≤ (T.frame i).width) {i a b} (x : a ≤ χ i) (y : b ≤ χ i) :
    corank T M π (update χ i (a ⊔ b)) ≤ corank T M π (update χ i a) + corank T M π (update χ i b) := by
  let W : Forest G (ι ⊕ κ) ι := ⟨(.inr <| π ·), .inl, χ, Sum.inl_injective, Sum.elim 1 0, by simp⟩; let A := T.sum M d
  have w : W.Wide S.toFrames A.frame := ⟨⟨Sum.forall.2 ⟨t, m⟩, A.disjoint⟩, small, by
    rintro (i | k); simpa [Forest.load, W, A, sum_filter] using wide i
    rw [Forest.load, smul_sum]; exact ((sum_le_sum fun i _ => wide i).trans (sum_le_univ_sum_of_nonneg fun _ => (Frame.width_pos _).le)).trans (lo k)⟩
  have le {a} (x : a ≤ χ i) (j) : Pi.single j (update χ i a j) ≤ χ := update_le_iff.2 ⟨update_le_self_iff.2 x j, by simp⟩
  have up (c : ι → Cell G) : A.space ⊓ (univ.sup fun i => (M.frame (π i)).D (T.frame i) (c i)) ≤ univ.sup fun j => W.monomial A.frame (Pi.single j (c j)) := by
    refine excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' (((Cuts.finsetInf fun v _ => .frame (factors A) v).excess_inf_finsetSup_le
      (fun j => Plain.D (T := A) (.inl ⟨.inr (π j), rfl⟩) (.inl ⟨.inl j, rfl⟩) (c j)) _).trans (sum_nonpos fun j m => (excess_eq_zero₂.2 (le_sup_of_le m ?_)).le)))
    refine le_inf inf_le_left (Finset.le_inf fun k _ => ?_)
    obtain rfl | n := eq_or_ne k j
    · rw [Pi.single_eq_same]; exact inf_le_right
    · rw [Pi.single_eq_of_ne n]; exact inf_le_of_left_le ((le_inf (A.space_le _) (A.space_le _)).trans (Frame.D_zero ..).ge)
  have key := (inf_le_inf (up (update χ i a)) (up (update χ i b))).trans (S.scalars.distrib w (le x) (le y))
  simp only [corank, ← T.sum_space M d]; refine le_trans ?_ (excess_inf_le₂ ..)
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; gcongr _ - rk ?_; refine le_inf inf_le_left ((inf_inf_distrib_left ..).trans_le (key.trans (Finset.sup_le fun ⟨j, k⟩ _ => inf_le_of_right_le ?_)))
  obtain ⟨r, l⟩ : ∃ r, update χ i (a ⊔ b) r ≤ (Pi.single j (update χ i a j) ⊔ Pi.single k (update χ i b k) : ι → Cell G) r := by
    by_cases p : j = i; by_cases q : k = i; exacts [⟨i, by simp [p, q]⟩, ⟨k, by simp [q]⟩, ⟨j, by simp [p]⟩]
  exact inf_le_of_le (mem_univ r) (le_sup_of_le (mem_univ r) (Frame.D_anti _ _ l))

include hi

theorem corank_le {χ : ι → Cell G} (small : ∀ i, S.Small (χ i)) (wide : ∀ i, S.bound • (χ i).peak ≤ (T.frame i).width) :
    corank T M π χ ≤ G.vol (w + (w + w)) ^ Fintype.card κ * (T.unit * M.unit) * ∏ i, (χ i).area := by
  classical
  obtain ⟨s, h⟩ : ∃ s : Finset ι, ∀ i ∉ s, ∃ g : G, (g • χ i).supp ⊆ S.nhd := ⟨univ, by simp⟩
  induction s using Finset.induction generalizing χ with
  | insert i s _ j =>
    have z (a) : ∏ k, (update χ i a k).area = (∏ k ∈ univ \ {i}, (χ k).area) * a.area := by
      simp only [apply_update fun _ => Cell.area, prod_update_of_mem (mem_univ i), mul_comm]
    have v : 0 ≤ G.vol (w + (w + w)) ^ Fintype.card κ := by
      rw [← card_univ, ← prod_const]; exact prod_nonneg fun k _ => have p := (M.frame k).width_pos.le.trans (hi k); G.vol_nonneg (add_nonneg p (add_nonneg p p))
    rw [← update_eq_self i χ, z, ← mul_assoc]
    refine le_of_small (μ := fun a => corank T M π (update χ i a)) S.nhd_mem (mul_nonneg (mul_nonneg v (mul_pos T.unit_pos M.unit_pos).le)
      (prod_nonneg fun _ _ => Cell.area_nonneg _)) (fun _ x _ => corank_sup t m d π lo small wide x) fun a x y => ?_
    have le : update χ i a ≤ χ := update_le_self_iff.2 x
    rw [mul_assoc, ← z]
    exact j (fun k => (small k).imp fun _ => .imp fun _ => .imp (fun h u m => h u (Cell.supp_subset (le k) m)) fun h u m => h u (Cell.supp_subset (le k) m))
      (fun k => (smul_le_smul_of_nonneg_left (Cell.peak_mono (le k)) S.bound_pos.le).trans (wide k)) fun k n => by
        rw [update_apply]; split; exacts [y, h k (by simp [*])]
  | empty =>
  choose g h using fun i => h i (notMem_empty i)
  let A (k) := (M.frame k).space ⊓ univ.inf fun i : {i // π i = k} => (T.frame i).space
  let B (k) := univ.sup fun i : {i // π i = k} => (M.frame k).D (T.frame i) (χ i)
  let U (k) := ⋃ v, ⋃ _ : Sum.elim π id v = k, ((T.sum M d).frame v).sites
  have u {v k} (e : Sum.elim π id v = k) : ((T.sum M d).frame v).sites ⊆ U k := fun _ m => Set.mem_iUnion₂.2 ⟨v, e, m⟩
  have sum (k) : ∑ i : {i // π i = k}, (T.frame i).width ≤ (M.frame k).width := (lo k).trans' <| by
    rw [← Fintype.sum_subtype_add_sum_subtype (π · = k)]; exact le_add_of_nonneg_right (sum_nonneg fun _ _ => (Frame.width_pos _).le)
  have star (k) : exc (A k) (B k) ≤ (M.frame k).unit * G.vol (w + (w + w)) * ∏ i : {i // π i = k}, ((T.frame i).unit * (χ i).area) := by
    have := S.star_le (T := M.frame k) (L := fun i : {i // π i = k} => (T.frame i).translate (g i)⁻¹) (α := fun i => g i • χ i) ⟨m k,
      by simpa [smul_sum] using (sum_le_sum fun (i : {i // π i = k}) _ => wide i).trans (sum k), fun i => ⟨S.translate_mem (t i) _, h i, by simpa using wide i⟩,
      fun i => d.symm.mono (M.subset_sites k) (T.subset_sites i), fun _ _ n => T.disjoint (Subtype.coe_ne_coe.2 n)⟩
    simp only [Frame.D_translate_right, inv_smul_smul, Cell.peak_translate, Cell.area_translate] at this
    refine this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (G.vol_mono (add_nonneg (Frame.width_pos _).le (sum_nonneg fun _ _ =>
      add_nonneg (Frame.width_pos _).le (smul_nonneg S.bound_pos.le (Cell.peak_nonneg _)))) ?_) (Frame.unit_pos _).le)
      (prod_nonneg fun _ _ => mul_nonneg (Frame.unit_pos _).le (Cell.area_nonneg _)))
    grw [← hi k, sum_add_distrib]; exact add_le_add le_rfl (add_le_add (sum k) ((sum_le_sum fun (i : {i // π i = k}) _ => wide i).trans (sum k)))
  have e := SteinbergRankThree.Picard.Modules.excess_finsetInf (s := univ) (X := A) (Y := B) (R := U)
    (o := fun k _ => ⟨Class.inf _ (On.mono (M.frame k).on_space (u (v := .inr k) rfl)) (Class.finsetInf _ fun i _ => On.mono (T.frame i).on_space (u (v := .inl i) i.2)),
      Class.finsetSup _ fun i _ => on_D (u (v := .inr k) rfl) (u (v := .inl i) i.2)⟩)
    fun j k n => Set.disjoint_iUnion₂_left.2 fun _ a => Set.disjoint_iUnion₂_right.2 fun _ b => Tuple.disjoint _ fun e => n (a ▸ b ▸ congrArg _ e)
  refine le_of_eq_of_le ?_ ((e.trans_le (prod_le_prod₀ (fun _ _ => exc_nonneg ..) fun k _ => star k)).trans_eq ?_)
  · exact congrArg₂ exc (eq_of_forall_le_iff fun _ => by simp [A, Tuple.space, forall_and, and_comm, @forall_comm κ ι]) (eq_of_forall_ge_iff fun _ => by simp [B, @forall_comm κ ι])
  · rw [prod_mul_distrib, Fintype.prod_fiberwise π fun i => (T.frame i).unit * (χ i).area]; simp [prod_mul_distrib, Tuple.unit]; ring

end SteinbergForms.Cycle.Flat
