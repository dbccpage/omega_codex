import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Roots
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StarRelations
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RiemannRoch02
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RiemannRoch.HallGeneralSection

namespace SteinbergRankThree.Hodge.Sheaf

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} [V.HasWidths] {𝓕 : Family V} {κ ω : ℕ → ℝ} {X : Sheaf V} {Y Y' : ℕ → Sys Ω}

omit [V.HasWidths] in
theorem _root_.SteinbergRankThree.Hodge.Family.Null.of_const (h : ∀ᶠ n in 𝓕.𝒰, (Y n).Over V.const V.const) : 𝓕.Null Y := fun ε e => by
  filter_upwards [h, Family.covers_mul_const .one h ε e] with n h c
  exact ⟨h.mono le_rfl V.le, 1, V.width_mono V.width_one (mul_pos e (𝓕.unit_pos n)).le, by simpa using c⟩

variable (X 𝓕 κ Y) in
noncomputable def count : ℝ := 𝓕.dimOf κ (X.top ⊔ X.low) X.kernel Y - 𝓕.dimOf κ X.low X.kernel Y

theorem count_congr (t : 𝓕.Tempered κ X.source X.kernel) (e : 𝓕.Equivalent Y Y') : X.count 𝓕 κ Y = X.count 𝓕 κ Y' :=
  have c (n) := Class.inf _ (X.const n) (X.const_bot n)
  congrArg₂ (· - ·) ((t.mono (fun n => Class.sup _ (X.const_top n) (c n)) fun n => sup_le (X.le n) inf_le_left).dimOf_congr e)
    ((t.mono c fun _ => inf_le_left).dimOf_congr e)

theorem Gives.tendsto_count {g : Copy V} {N Z} (h : (X.mul g).Gives 𝓕 (κ * g.rank) ω N Z) (o : g.Off X.sites) :
    Tendsto (fun n => exc (N n) (Z n) / (ω n * (κ n * g.rank n))) 𝓕.𝒰 (𝓝 (X.count 𝓕 κ g.sys)) := by
  obtain ⟨t, M, r, e⟩ := h
  have low (n) := Class.inf _ (X.on_source n) (X.on_bot n)
  have m {N : ℕ → Ω.Sub Unit} (k) := 𝓕.dimOf_mul (N := N) (κ := κ) (Y := 1) o k X.on_kernel
  simp only [mul_one, pow_unit] at m
  have a : (X.mul g).low = fun n => X.low n ⊓ g.source n := funext fun _ => inf_right_comm ..
  have b : (X.mul g).top ⊔ (X.mul g).low = fun n => (X.top ⊔ X.low) n ⊓ g.source n := a ▸ funext fun n =>
    have k := On.compl (g.on_source n) (o.disjoint n)
    (Indep.sup_inf ⟨_, X.on_top n, k⟩ ⟨_, low n, k⟩).symm
  have := r.tendsto
  rw [b, a, show (X.mul g).kernel = fun n => X.kernel n ⊔ g.kernel n from rfl, m (N := X.low) low,
    m (N := X.top ⊔ X.low) fun n => Class.sup _ (X.on_top n) (low n)] at this
  refine this.congr fun n => ?_
  rw [← t, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_of_le_left ((X.mul g).le n), inf_assoc _ _ (Z n), inf_assoc _ _ (_ ⊔ _), e, Pi.mul_apply, a]

end SteinbergRankThree.Hodge.Sheaf

namespace SteinbergRankThree.Picard.Modules.Flat

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Stars Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  {𝓕 : Family v.variety} {𝓛 : LeafFamily v} {R T : ℕ → Frame Ω G P} {β γ φ : ℕ → Profile G} {J : ℕ} {Z : ℕ → Set Site} {Y : ℕ → Sys Ω} (s : IsStem 𝓕 R γ)

variable (𝓛) in
include 𝓛 in
theorem IsStem.exists_rooted (y : 𝓕.Mild Y) (o : ∀ n, (Y n).Over v.const v.field) (z : ∀ n, (Z n).Countable) (sub : ∀ n, (R n).sites ⊆ Z n) {F : _ → Prop}
    (h : ∀ᶠ p in 𝓕.bases, F p) : ∃ (p : _) (r : Rooted s Y p), F p ∧ r.copy.Off Z := by
  obtain ⟨C, -, -, h⟩ := exists_base 𝓛 z (h.and (s.eventually_rooted y))
  obtain ⟨δ, ⟨f, r⟩, t⟩ := (h.and (eventually_isThin₂ S)).exists
  obtain ⟨g, off, e⟩ := Count.exists_copy (V := v.variety) (fun n => (v.over_pad ((C.leaf n).mem 0) (C.fits 0 t n) (t.ne_zero n)).mul (o n)) z
  obtain ⟨r, rfl⟩ := r (fun n => one_div_pos.2 (t.area_pos n)) g (off.mono sub) (.of_forall (congrFun e))
  exact ⟨_, r, f, off⟩

theorem TestSheafData.equivalent (X : TestSheafData 𝓕 0 R β) (o : 𝓕.Over (X.sheaf s 0).sys) : 𝓕.Equivalent (X.sheaf s 0).sys s.copy.sys := by
  have e : (X.sheaf s 0).sys = s.copy.sys * fun n => sys (X.whole 0 n) (X.rel 0 n) := funext fun n =>
    (sys_mul_of_disjoint (X.apart n).symm (R n).on_space ((R n).on_K ..) (X.on_whole 0 n) (X.on_rel 0 n)).symm
  rw [e] at o ⊢
  exact (Family.Null.of_const (𝓕 := 𝓕) <| o.mono fun n o => Sys.over_sys.2 ⟨X.const_whole 0 n, Test.const_rel ..,
    pos_of_mul_pos_right (by simpa only [Pi.mul_apply, Sys.rank_mul, Sys.rank_sys] using o.pos) (s.rank_pos n).le⟩).equivalent_mul s.mild.over

variable (β T Y) in
def IsStem.Measures (r : ℕ → Root Ω G P) : Prop := ∀ X : TestSheafData 𝓕 0 R β, X.frame 0 = T → (∀ n, Disjoint (r n).sites (X.test n).sites) →
  Tendsto (fun n => (X.test n).count (β n) (r n) / X.κ n) 𝓕.𝒰 (𝓝 ((X.sheaf s 0).count 𝓕 (X.unit s) Y))

variable {s} in
theorem Rooted.measures {p} (r : Rooted s Y p) (f : r.Fills T β) {M : ℕ → Ω.Sub Unit} (l : ∀ n, r.null n ≤ M n)
    (z : ∀ n U, On (r.copy.sites n)ᶜ U → (r.root n).source ⊓ (U ⊔ M n) ≤ U ⊔ r.null n) : s.Measures T β Y fun n => { r.root n with null := M n } := by
  rintro X rfl d
  have o : r.copy.Off X.sites := ⟨r.off.pos, fun n => ((d n).symm.mono_right Set.subset_union_right).union_left (r.off.disjoint n)⟩
  rw [← Sheaf.count_congr (X.tempered s le_rfl) r.equivalent]
  refine ((X.gives s o le_rfl r.on_null (r.realised X o le_rfl f) (fun n => le_inf (r.le n) (l n))
    fun n => z n _ (On.compl ((X.sheaf s 0).on_bot n) (o.disjoint n).symm)).tendsto_count o).congr fun n => ?_
  rw [Test.count, div_div]
  exact congrArg _ (by simp only [Pi.mul_apply, Rooted.root_unit]; ring)

theorem IsStem.exists_measures_leafSequenceProduct (c : Cells S φ γ) (e : 𝓕.𝒰 = hyperfilter ℕ) (z : ∀ n, (Z n).Countable) (sub : ∀ n, (R n).sites ⊆ Z n) {B : Fin J → LeafSequence 𝓕 𝓛}
    (f : Fresh B Z) (k) (mem : ∀ n, T n ∈ v.frames) (apart : ∀ n, Disjoint (R n).sites (T n).sites) (le : ∀ n, (T n).sites ⊆ Z n)
    (fits : ∀ n, S.Fits (R n) (β n) ∧ S.Fits (T n) (β n)) : ∃ b : ThinBranchSequence 𝓛 𝓕.unit, (∀ n, (b.b n).sites ⊆ (R n).sites ∪ (Z n)ᶜ) ∧
      Tendsto (fun n => (∑ j, (((b.b n).leaf j).frame (b.k j)).width) / 𝓕.unit n) 𝓕.𝒰 (𝓝 (∑ j, ((B j).start + (k j : ℕ) * (B j).step))) ∧
        s.Measures T β (leafSequenceProduct φ B k).sys fun n => (b.b n).toRoot b.k := by
  obtain ⟨t, -, ⟨α, oa, ga⟩, ψ, op⟩ := c
  obtain ⟨C, zero, d, h⟩ := exists_base 𝓛 (fun n => (z n).union ((leafSequenceProduct φ B k).countable n)) <|
    (s.eventually_rooted (f.mild k t)).and (s.eventually_fills (f.mild k t).over mem apart fits)
  obtain ⟨δ, ⟨r, fills⟩, td, m⟩ := (h.and ((eventually_isThin₂ S).and (eventually_forall_of_thin fun n => (op.inside n).margin_left))).exists
  have q : (C.copy δ 0).Off (leafSequenceProduct φ B k).sites := C.off 0 td fun n => (d n).mono_right Set.subset_union_right
  simp only [leafProduct_sites, Set.disjoint_union_right, Set.disjoint_iUnion_right, forall_and] at d
  have F := f.cons d.1 d.2
  have off := (f.leafSequenceProduct_off k t).mul (C.off 0 td d.1) q
  have p (n) := one_div_pos.2 (td.area_pos n)
  obtain ⟨r, g⟩ := r p _ (off.mono sub) (.of_forall fun n => (congrFun q.sys_mul n).trans (mul_comm ..))
  let A : Fin (J + 1) → ℕ → Profile G := Fin.cons ψ fun _ => α
  let χ : Fin (J + 1) → ℕ → Profile G := Fin.cons (fun n => (γ n).star) fun _ => φ
  have outer : ∀ j, Outer S (A j) (χ j) := Fin.cases op fun _ => oa
  let b := F.branch s.mem sub (outer · |>.toIsThin)
  let L (j n) := ((b n).leaf j).frame ((Fin.cons 0 k : Fin (J + 1) → ℕ) j)
  have w (n) : (r.root n).unit = 𝓕.unit n ^ 2 * (R n).unit * jets (L · n) (χ · n) := by
    have := td.area_pos n
    rw [Rooted.root_unit, g, q.rank_mul, f.rank_leafProduct k t, C.rank_copy 0 td, s.rank_eq]
    simp only [jets, Fin.prod_univ_succ, L, b, χ, weight, Fresh.branch_leaf, Fin.cons_zero, Fin.cons_succ, Divisor.area_star, Pi.mul_apply, Leaf.unit_eq _ (k _)]
    generalize ∏ j : Fin J, (_ : ℝ) = x; field_simp
  have src (n) : (r.root n).source = (b n).space (Fin.cons 0 k) := by simp [g, leafProduct_source, Branch.space, spaces, Fin.univ_succ, b, inf_comm, Function.comp_def]
  have sites (n) : r.copy.sites n = ⋃ j, ((b n).leaf j).sites := by ext; simp [g, leafProduct_sites, b, Fin.exists_fin_succ, or_comm]
  have leaf (n j) : (L j n).sites ⊆ r.copy.sites n := sites n ▸ Set.subset_iUnion_of_subset j (Leaf.sites_le ..)
  have root (n j) := (r.off.disjoint n).mono_right (leaf n j)
  let r' : Rooted s _ _ := { r with
    null n := (r.root n).source ⊓ starRelations₂ (R n) (L · n) (A · n)
    le _ := inf_le_left
    on_null n := Class.inf _ (Copy.on_source _ n) (on_starRelations Set.subset_union_left (fun j => (leaf n j).trans Set.subset_union_right) _)
    relations := s.relations (L := L) (φ := Fin.cons δ fun _ => φ) (fun _ => LeafSequence.hasWidth ..) (fun j => LeafSequence.fits _ _ (outer j).toIsThin)
      (Fin.cases td fun _ => t) outer (Fin.cases (fun n => (s.thin.area_pos n).trans_eq (γ n).area_star.symm) fun _ => t.area_pos)
      (fun n => Fin.cases (inGraphs_iff_margin.2 (m n)) fun _ => ga n) root (F.frames _) r.tempered src
      (fun n => by simp [g, leafProduct_kernel, kernels, Fin.univ_succ, L, b, sup_comm, Function.comp_def]) (congrFun r.off.rank_mul) w }
  have ratio : Tendsto (fun n => (b n).unit / (r.root n).unit) atTop (𝓝 1) := by
    refine (prod_const_one (M := ℝ) ▸ tendsto_finsetProd univ fun j _ => (outer j).ratio).congr fun n => ?_
    have := 𝓕.unit_pos n; have := (R n).unit_pos; have := prod_pos fun j (_ : j ∈ univ) => (((b n).leaf j).frame 0).unit_pos
    rw [w, Branch.unit, Frame.rk_space]
    simp only [jets, prod_mul_distrib, prod_div_distrib, show (b n).root = R n from rfl, show (b n).α = (A · n) from rfl, s.width,
      show ∀ j, (L j n).unit = _ from fun _ => Leaf.unit_eq ..]
    field_simp
  refine ⟨⟨_, b, F.thin _ _ _ e s.width, Fin.cons 0 k⟩, fun n => Set.union_subset_union_right _ (sites n ▸ g ▸ (off.disjoint n).subset_compl_left), ?_, fun X x o => ?_⟩
  · simpa [Fin.sum_univ_succ, zero, b, add_div, sum_div] using (C.hasWidth 0).tendsto.add (tendsto_finsetSum univ fun j _ => ((B j).hasWidth (k j)).tendsto)
  have lim := r'.measures (fills r' fun n => (g ▸ off.disjoint n : Disjoint _ (r.copy.sites n)).mono_left (le n)) (fun _ => inf_le_right) (fun n U u => by
    change _ ≤ U ⊔ (r.root n).source ⊓ _
    grw [show (r'.root n).source = _ from src n, src, Branch.space, inf_assoc, inf_le_right, spaces_inf_sup_relations_le (root n) (F.frames _ n)
      fun j _ => On.mono u (Set.compl_subset_compl.2 (leaf n j))]
    exact sup_le_sup_left (le_inf (inf_le_inf_right _ (Finset.sup_le fun _ _ => (Frame.D_le ..).trans inf_le_left)) inf_le_left) _) X x
    fun n => (sites n ▸ o n : Disjoint (_ ∪ r.copy.sites n) _)
  refine (div_one (_ : ℝ) ▸ lim.div (ratio.mono_left 𝓕.le_atTop) one_ne_zero).congr fun n => ?_
  change exc (_ ⊓ (r.root n).source) _ / (r.root n).unit / _ / _ = _
  rw [div_right_comm, div_div_div_cancel_right₀ (r.unit_pos n).ne', src]; rfl

end SteinbergRankThree.Picard.Modules.Flat
