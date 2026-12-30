import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StarRelations

namespace SteinbergRankThree.Picard.Modules.Flat

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology Finset Stars

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  {𝓕 : Family v.variety} {𝓛 : LeafFamily v} {R : ℕ → Frame Ω G P} {β γ φ : ℕ → Profile G} {h J : ℕ}

namespace TestSheafData

variable (X : TestSheafData 𝓕 h R β) (s : IsStem 𝓕 R γ)

variable (φ) in
structure Star (B : Fin J → LeafSequence 𝓕 𝓛) where
  branch : ℕ → Branch 𝓛 (J + 1)
  base : Copy v.variety
  ω : ℕ → ℝ
  thin : Branch.Thin 𝓕.unit branch
  apart (n) : Disjoint (branch n).sites (X.test n).sites
  root_eq (n) : (branch n).root = R n
  leaf_eq (n) (j : Fin J) : (branch n).leaf j.succ = (B j).leaf n
  null : 𝓕.Null base.sys
  off (k) : base.Off fun n => X.sites n ∪ (leafSequenceProduct φ B k).sites n
  pos (n) : 0 < ω n
  ratio (k) : Tendsto (fun n => X.κ n * (branch n).unit / (ω n * (X.unit s * (leafSequenceProduct φ B k).rank * base.rank) n)) atTop (𝓝 1)
  gives {a : ℕ} (k) : a ≤ h → (((X.sheaf s a).mul (leafSequenceProduct φ B k)).mul base).Gives 𝓕 (X.unit s * (leafSequenceProduct φ B k).rank * base.rank) ω
    (fun n => (X.test n).space a ⊓ (branch n).space (Fin.cons 0 k)) fun n => X.rel a n ⊔ (branch n).branchRelations (Fin.cons 0 k) (X.frame a n) (β n)

theorem nonempty_star (c : Cells S φ γ) (e : 𝓕.𝒰 = hyperfilter ℕ) {B : Fin J → LeafSequence 𝓕 𝓛} (f : Fresh B X.sites) : Nonempty (X.Star φ s B) := by
  obtain ⟨t, -, ⟨α, oa, ga⟩, ψ, op⟩ := c
  obtain ⟨C, -, d, k⟩ := exists_base 𝓛 (fun n => ((X.sheaf s 0).countable n).union (Set.countable_iUnion fun j => ((B j).leaf n).countable)) <|
    𝓕.bases_isBase.and <| eventually_countable_forall.2 fun a : Set.Iic h => eventually_countable_forall.2 fun k =>
      ((X.sheaf s a).mul (leafSequenceProduct φ B k)).eventually_realised ((X.tempered s a.2).mul (f.leafSequenceProduct_off k t) (f.mild k t))
  obtain ⟨δ, ⟨base, real⟩, td, m⟩ := (k.and ((eventually_isThin₂ S).and (eventually_forall_of_thin fun n => (op.inside n).margin_left))).exists
  have o (k) : (C.copy δ 0).Off fun n => X.sites n ∪ (leafSequenceProduct φ B k).sites n := C.off 0 td fun n => leafProduct_sites (B := B) k n ▸ d n
  simp only [Set.disjoint_union_right, Set.disjoint_iUnion_right, forall_and] at d
  have F := f.cons d.1 d.2
  let A : Fin (J + 1) → ℕ → Profile G := Fin.cons ψ fun _ => α
  let χ : Fin (J + 1) → ℕ → Profile G := Fin.cons (fun n => (γ n).star) fun _ => φ
  have outer : ∀ j, Outer S (A j) (χ j) := Fin.cases op fun _ => oa
  let b := F.branch s.mem (fun _ => Set.subset_union_right) (outer · |>.toIsThin)
  have p (n) := mul_pos (one_div_pos.2 (td.area_pos n)) (pow_pos (𝓕.unit_pos n) 2)
  have w (k n) : 1 / (δ n).area * 𝓕.unit n ^ 2 * (s.copy.rank * ((leafSequenceProduct φ B k).rank * (C.copy δ 0).rank)) n =
      𝓕.unit n ^ 2 * (R n).unit * jets (fun j => ((b n).leaf j).frame 0) (χ · n) := by
    have := td.area_pos n
    rw [f.rank_leafProduct k t, C.rank_copy 0 td, Pi.mul_apply, s.rank_eq]
    simp only [jets, Fin.prod_univ_succ, b, χ, Fresh.branch_leaf, Fin.cons_zero, Fin.cons_succ, Divisor.area_star, Pi.mul_apply, prod_mul_distrib]
    field_simp
  refine ⟨b, C.copy δ 0, _, F.thin _ _ _ e s.width, fun n => (X.apart n).symm.union_left (Set.disjoint_iUnion_left.2 fun j =>
    (F.off n j).mono_right Set.subset_union_left), fun _ => rfl, fun _ _ => rfl, base.null, o, p, fun k => ?_, fun {a} k l => ?_⟩
  · convert tendsto_finsetProd univ fun j _ => (outer j).ratio using 2 with n
    · have := X.pos n; have := 𝓕.unit_pos n; have := (R n).unit_pos; have := prod_pos fun j (_ : j ∈ univ) => (((b n).leaf j).frame 0).unit_pos
      rw [mul_assoc (X.unit s), mul_right_comm _ X.κ, Pi.mul_apply, ← mul_assoc, w, Branch.unit, Frame.rk_space, show (b n).root.width = _ from s.width n]
      simp only [jets, prod_mul_distrib, prod_div_distrib, show (b n).root = R n from rfl, show (b n).α = (A · n) from rfl]; field_simp
    simp
  have r := ((real ⟨a, l⟩ k) _ (o k) (.of_forall fun _ => rfl)).2
  have q := (o k).mono fun _ => Set.subset_union_right
  have off := (f.leafSequenceProduct_off k t).mul ((o k).mono fun _ => Set.subset_union_left) q
  have y := q.sys_mul ▸ (f.mild k t).mul (C.mild 0 td)
  specialize w k
  rw [Sheaf.mul_mul, mul_assoc] at r ⊢
  rw [← q.rank_mul] at r w ⊢
  set g := (leafSequenceProduct φ B k).mul (C.copy δ 0)
  let L (j n) := ((b n).leaf j).frame ((Fin.cons 0 k : Fin (J + 1) → ℕ) j)
  have src (n) : (s.copy.mul g).source n = (b n).space (Fin.cons 0 k) := by
    simp [g, leafProduct_source, Branch.space, spaces, Fin.univ_succ, b, inf_comm, Function.comp_def]
  have root (n j) : Disjoint (X.sites n) (L j n).sites := (F.off n j).symm.mono_right (Leaf.sites_le ..)
  have rel := s.relations (L := L) (φ := Fin.cons δ fun _ => φ) (fun _ => LeafSequence.hasWidth ..) (fun j => LeafSequence.fits _ _ (outer j).toIsThin)
    (Fin.cases td fun _ => t) outer (Fin.cases (fun n => (s.thin.area_pos n).trans_eq (γ n).area_star.symm) fun _ => t.area_pos)
    (fun n => Fin.cases (inGraphs_iff_margin.2 (m n)) fun _ => ga n) (fun n j => (root n j).mono_left Set.subset_union_right) (F.frames _)
    (s.tempered.mul (off.mono fun _ => Set.subset_union_right) y) src
    (fun n => by simp [g, leafProduct_kernel, kernels, Fin.univ_succ, L, b, sup_comm, Function.comp_def])
    (congrFun (Copy.Off.rank_mul (f := s.copy) (off.mono fun _ => Set.subset_union_right))) fun n => (w n).trans <| by
      congr 1; exact prod_congr rfl fun _ _ => congr($((Leaf.unit_eq ..).symm) * _)
  have on (n) := Class.inf _ ((s.copy.mul g).on_source n) <| on_starRelations (L := (L · n)) Set.subset_union_left (fun j => (Leaf.sites_le ..).trans <|
    j.cases (fun _ m => .inr (.inr m)) fun j _ m => .inr (.inl (leafProduct_sites (B := B) k n ▸ Set.mem_iUnion_of_mem j m))) (A · n)
  simp only [← src]
  refine X.gives s off l on (r _ (X.relations s off l on y p rel)) (fun _ => le_rfl) fun n => ?_
  rw [src]
  refine ((inf_le_inf_right _ inf_le_right).trans (spaces_inf_sup_relations_le (fun j => (root n j).mono_left Set.subset_union_right) (F.frames _ n)
    (fun j _ => On.compl ((X.sheaf s a).on_bot n) (root n j).symm) _)).trans ?_
  exact sup_le_sup_left (le_inf (inf_le_inf_right _ (Finset.sup_le fun _ _ => (Frame.D_le ..).trans inf_le_left)) inf_le_left) _

theorem Star.acyclic {X : TestSheafData 𝓕 h R β} {s : IsStem 𝓕 R γ} {B : Fin J → LeafSequence 𝓕 𝓛} (b : X.Star φ s B) (k) {l} (Y : Graded v.variety l) {N Z : ℕ → ℕ → Ω.Sub Unit}
    (t : Y.Tempered 𝓕 (X.unit s * (leafSequenceProduct φ B k).rank)) (o : b.base.Off Y.sites)
    (g : ∀ a ≤ l, ((Y.term a).mul b.base).Gives 𝓕 (X.unit s * (leafSequenceProduct φ B k).rank * b.base.rank) b.ω (N · a) (Z · a))
    (x : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, Exact (Y.op n) (N n) (Z n) (ε * (X.κ n * (b.branch n).unit))) : Y.spot.Acyclic 𝓕 (X.unit s * (leafSequenceProduct φ B k).rank) := by
  rw [← t.acyclic_congr b.null.equivalent, ← mul_one b.base.sys, ← Y.acyclic_mul o, (Y.mul _ o).acyclic_iff g b.pos]
  intro ε e
  filter_upwards [x _ (half_pos e), 𝓕.le_atTop ((b.ratio k).eventually_le_const one_lt_two)] with n x l
  replace l := (div_le_iff₀ (mul_pos (b.pos n) (mul_pos ((t 0 bot_le).pos n) (o.pos n)))).1 l
  exact x.imp fun _ => And.imp_left fun k => by grw [k, l]; simp only [Pi.mul_apply]; linarith

variable (𝓛) in
def OperatorsFlatHypothesis : Prop := ∀ (I) (b : ℕ → Branch 𝓛 I), Branch.Thin 𝓕.unit b → (∀ n, Disjoint (b n).sites (X.test n).sites) → ∀ k, ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰,
  Exact (X.test n).op (fun a => (X.test n).space a ⊓ (b n).space k) (fun a => X.rel a n ⊔ (b n).branchRelations k (X.frame a n) (β n)) (ε * (X.κ n * (b n).unit))

variable (𝓛) in
def Nets (a : ℕ) : Prop := ∀ (I) (b : ℕ → Branch 𝓛 I), Branch.Thin 𝓕.unit b → (∀ n, Disjoint (b n).sites (X.test n).sites) → ∀ (k : Fin I → ℕ) j, ∀ ε > 0,
  ∀ᶠ n in 𝓕.𝒰, Exact (fun d => ((b n).leaf j).op (k j + d)) (fun d => (X.test n).space a ⊓ (b n).space (k + Pi.single j d))
    (fun d => X.rel a n ⊔ (b n).branchRelations (k + Pi.single j d) (X.frame a n) (β n)) (ε * (X.κ n * (b n).unit))

variable {X} (c : Cells S φ γ) (e : 𝓕.𝒰 = hyperfilter ℕ)
include c e

theorem OperatorsFlatHypothesis.stays (x : X.OperatorsFlatHypothesis 𝓛) : Stays 𝓕 𝓛 φ (X.unit s) (X.graded s) 1 := fun J B f k => by
  obtain ⟨b⟩ := X.nonempty_star s c e f
  have o := f.leafSequenceProduct_off k c.leaf
  exact ((X.graded s).acyclic_mul o).1 (b.acyclic k _ (fun _ l => (X.tempered s l).mul o (f.mild k c.leaf)) (b.off k) (fun _ => b.gives k) (x _ _ b.thin b.apart _))

theorem Nets.leafy {a} (x : X.Nets 𝓛 a) (l : a ≤ h) : HasExactLeafNets 𝓕 𝓛 φ (X.unit s) (X.sheaf s a) 1 := fun C d i J B f k => by
  have F : Fresh (Fin.cons C B) X.sites :=
    .cons ⟨fun n j => (f.off n j).mono_right Set.subset_union_left, f.pairwise⟩ d fun n j => (f.off n j).symm.mono_left Set.subset_union_right
  obtain ⟨b⟩ := X.nonempty_star s c e F
  have o := f.leafSequenceProduct_off k c.leaf
  have r (i) : (leafSequenceProduct φ (Fin.cons C B) (Fin.cons i k)).rank = (C.copy φ 0).rank * (leafSequenceProduct φ B k).rank := by
    rw [leafProduct_cons, Copy.Off.rank_mul (f := C.copy φ i) (o.mono fun _ => Set.subset_union_right), C.rank_copy _ c.leaf, C.rank_copy _ c.leaf]
  have t (j) : ((C.graded φ _ d i).mul _ o).term j = (X.sheaf s a).mul (leafSequenceProduct φ (Fin.cons C B) (Fin.cons (i + j) k)) := by
    rw [leafProduct_cons, ← Sheaf.mul_mul]; rfl
  have g (j) : (Fin.cons 0 (Fin.cons i k) + Pi.single (Fin.succ 0) j : Fin (J + 2) → ℕ) = Fin.cons 0 (Fin.cons (i + j) k) := by
    simp [funext_iff, Fin.forall_fin_succ, Fin.succ_succ_ne_one]
  specialize x _ _ b.thin b.apart (Fin.cons 0 (Fin.cons i k)) (Fin.succ 0)
  simp only [g, b.leaf_eq] at x
  rw [← Graded.acyclic_mul _ o, mul_assoc (X.unit s), ← r 0]
  refine b.acyclic _ _ (fun j _ => ?_) ((b.off _).mono fun n => congr(($(t 0)).sites n).le) (fun j _ => ?_) x <;> rw [t, r, ← r (i + j)]
  exacts [(X.tempered s l).mul (F.leafSequenceProduct_off _ c.leaf) (F.mild _ c.leaf), b.gives _ l]

end TestSheafData

end SteinbergRankThree.Picard.Modules.Flat
