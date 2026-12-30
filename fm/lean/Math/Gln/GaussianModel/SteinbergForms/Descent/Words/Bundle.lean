import Gln.GaussianModel.SteinbergForms.Descent.Words.Faces
import Gln.GaussianModel.SteinbergForms.Descent.Words.TreeLattice
import Gln.GaussianModel.SteinbergForms.Descent.Words.BundleFormula

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset
open Minors.Modules (Plain factors)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P J ι : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {k F : S.Ground}
  [Fintype J] [DecidableEq J] [Fintype ι] {U : Set Site} {u w ε : ℝ} {α : Cell G}
set_option linter.unusedSectionVars false

theorem exists_le_all {T : Type} [Finite T] {f : T → ℝ} (h : ∀ t, 0 < f t) : ∃ δ > 0, ∀ t, δ ≤ f t := (eventually_all.2 fun t => eventually_le_nhds (h t)).exists_gt

theorem inf_marks {A : ι → Star J k} {Y : Sheaf Ω G P ι} (d : ∀ i, Disjoint Y.sites (A i).sites) {Z} (o : On Y.sitesᶜ Z) :
    Y.space ⊓ (marks A Y none ⊔ Z) = Y.space ⊓ marks A Y none ⊔ Y.space ⊓ Z :=
  (Minors.Modules.Cuts.finsetInf (s := univ) (fun v _ => .frame (factors Y.toTuple) v) (.sup (.of fun i => .inl (inf_le_left.trans (inf_le (mem_univ i))))
    (.finsetSup fun i _ => .D (.inr ((d i).symm.mono_left ((A i).frame_subset _))) (.inl ⟨i, rfl⟩) _))).2 (.off o fun i => disjoint_compl_left.mono_right (Y.subset_sites i))

theorem SplitsAt.thin_formulas {A : ι → Star J k} {Y : Sheaf Ω G P ι} (h : SplitsAt F Y w) (d : Pairwise fun i j => Disjoint (A i).sites (A j).sites) (le : k.GroundFieldLe F)
    (y : Y.LiesOn U) (u : U.Countable) (off : ∀ i, Disjoint U (A i).sites) (root : ∀ i a, w ≤ ((A i).frame none).width a)
    (leaf : ∀ i (j : J), ((A i).frame j).width = fun _ => 2 * w) (e : 0 < ε) : ∀ᶠ α in G.thin, ∀ R : Set Site, R.Countable → ∃ T, T.Countable ∧ Disjoint R T ∧
      ∃ q : J → Ω.Map Unit Unit, ∀ j, F.const (q j).graph ∧ On (U ∪ (⋃ i, (A i).zone j) ∪ T) (q j).graph ∧ (q j).image Y.space ≤ Y.space ∧
        ∀ s : ι → Finset J, (∀ i, j ∈ s i) → exc ((1 + q j).image Y.space) (Y.space ⊓ marks A Y none ⊔ rels A α s) ≤ ε * α.area ^ ∑ i, #(s i) ∧
          exc ((q j).image (Y.space ⊓ marks A Y none)) (rels A α s) ≤ ε * α.area ^ ∑ i, #(s i) :=
  (eventually_all.2 fun j => h.thin_lifts d le y u off j root (leaf · j) e).mono fun α h R c => by
    choose T c far q a b l using (h · R c)
    refine ⟨⋃ j, T j, Set.countable_iUnion c, Set.disjoint_iUnion_right.2 far, q, fun j => ⟨a j, On.mono (b j) (Set.union_subset_union_right _ (Set.subset_iUnion ..)),
      (l j).space, fun s m => ⟨(quotRank_le_of_inf_le ?_).trans ((l j).into s m), (l j).fixes s m⟩⟩⟩
    have d (i) := (off i).mono_left (Set.iUnion_subset y.frame)
    exact (inf_le_inf_right _ ((Lin.Map.image_add_le ..).trans (by simpa using (l j).space))).trans
      ((inf_marks d (Class.finsetSup _ fun i _ => On.compl ((A i).on_rel' ..) (d i))).trans_le (sup_le_sup_left inf_le_right _))

theorem SplitsAt.thin_kernels {A : Star J k} {Y : Sheaf Ω G P Unit} (h : SplitsAt F Y w) (le : k.GroundFieldLe F) (y : Y.LiesOn U) (cU : U.Countable) (off : Disjoint U A.sites)
    (root : ∀ a, 2 ⊔ w ≤ (A.frame none).width a) (leaf : ∀ j : J, (A.frame j).width = fun _ => 2 * w) (unit : ∀ j : J, (A.frame j).unit = u) (u0 : 0 < u) {N}
    (big : Fintype.card J < N) {j i : J} {p s c : Finset J} (many : 2 * G.m < #p) (l : c ⊆ s \ p) (m : p ⊆ s) (n : i ∉ s) (o : j ∉ insert i s) (e0 : 0 < ε) :
    ∀ᶠ α in G.thin, ∀ x : Sections A.leaves (fun _ => A.frame none) α u (α.area ^ N), (∀ j, Disjoint (U ∪ A.sites) (x.spare j)) →
      kernel (fun s c => exc Y.space (Y.space ⊓ marks (fun _ => A) Y none ⊔ A.rel α s ⊔ c.sup x.sub) / (u * α.area) ^ #s) s c i ≤ ε := by
  obtain ⟨B, flat⟩ := Cube.exists_flat Ω many l m n o
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt e0 B
  obtain ⟨η, η0, tiny⟩ := exists_le_all fun s : Finset J => mul_pos δ0 (pow_pos u0 #s)
  filter_upwards [A.thin_star (le_sup_left.trans <| root ·) unit u0 big δ0, Cell.thin_ne_zero,
    h.thin_formulas (A := fun _ => A) (fun _ _ n => (n rfl).elim) le y cU (fun _ => off) (fun _ a => le_sup_right.trans (root a)) (fun _ => leaf) η0] with α star ne lift x far
  have far' (j) := (far j).mono_left (Set.subset_union_of_subset_right (A.zone_subset none) _)
  obtain ⟨ker, van, -⟩ := star x far'; clear star
  obtain ⟨T, -, dT, q, lift⟩ := lift (A.sites ∪ ⋃ j, x.spare j) (A.countable_sites.union (Set.countable_iUnion x.countable))
  have μ := mul_pos u0 (Cell.area_pos.2 ne); let X := A.cube x far' μ
  have sU (j) : U ⊆ (X.sites j)ᶜ := ((off.mono_right (A.zone_subset _)).union_right ((far j).mono_left Set.subset_union_left)).subset_compl_right
  let Z : Cube Ω J := { X with space := Y.space, off_space := (On.mono y.space <| sU ·), relationsCompatible₂ := fun _ => .of_indep (On.indep y.space (A.on_rel' ..) off) }
  have e (s c) : Z.rank s c = X.rank s c * rk Y.space := by
    have := quotRank_inf_eq_mul_rk (E := ⊤) (by simp) ((On.indep (A.on_rel' α s) y.space off.symm).sup_left (isProduct_inf.indep_finsetSup (s := c) fun j _ => (Z.indep_x j).symm))
    rw [top_inf_eq] at this; exact (congrArg (· / _) this).trans (div_mul_eq_mul_div ..).symm
  have b {r} (h : r ≤ δ) : r * rk Y.space ≤ δ := (mul_le_mul h (rk_le_one _) (rk_nonneg _) δ0.le).trans_eq (mul_one _)
  refine (flat Z _ q δ (fun s c k l n => by simpa only [kernel, e, add_mul, sub_mul] using! b (ker l n)) (fun s c l n => e s c ▸ b (van l n)) inf_le_left fun k => ?_).trans
    (by rw [abs_of_pos δ0]; exact small.le)
  obtain ⟨-, oq, keep, lift⟩ := lift k; rw [Set.iUnion_const] at oq
  have z {v} (n : v ≠ some k) : A.zone v ⊆ (U ∪ A.zone k ∪ T)ᶜ := (((off.symm.mono_left (A.zone_subset v)).union_right (A.disjoint n)).union_right
    (dT.mono_left ((A.zone_subset v).trans Set.subset_union_left))).subset_compl_right
  refine ⟨Class.inf _ (Z.off_space k) (on_marks (y.mono (sU k)) fun _ => ((A.disjoint (Option.some_ne_none k).symm).union_right (far' k)).subset_compl_right), keep,
    fun j n => On.mono oq (show _ ⊆ (A.zone j ∪ x.spare j)ᶜ from ?_), fun s n => On.indep_compl oq (A.on_rel α (z (Option.some_ne_none k).symm)
      fun j m => z (by simpa using ne_of_mem_of_not_mem m n)), fun s m => ?_⟩
  · exact ((Set.subset_compl_iff_disjoint_left.1 (z (v := j) (by simpa))).union_right (((far j).mono_left (Set.union_subset_union_right _ (A.zone_subset _))).union_left
      (dT.symm.mono_right (Set.subset_union_of_subset_right (Set.subset_iUnion x.spare j) _)))).subset_compl_right
  have l : η * α.area ^ #s ≤ δ * (u * α.area) ^ #s := by rw [mul_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (tiny s) (pow_nonneg α.area_nonneg _)
  have := lift (fun _ => s) fun _ => m
  simp only [rels, univ_unique, sup_singleton, sum_singleton] at this; exact ⟨this.1.trans l, this.2.trans l⟩

end SteinbergForms.ModuleWords
