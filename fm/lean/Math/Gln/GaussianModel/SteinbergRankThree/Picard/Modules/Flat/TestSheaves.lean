import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.LeafwiseExact

namespace SteinbergRankThree.Picard.Modules.Flat

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology Finset

noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  (𝓕 : Family v.variety) {h a : ℕ} {R : ℕ → Frame Ω G P} {β γ : ℕ → Profile G}

omit [Complete Ω] [IsRich Ω] in
theorem le_sup_inf_of_indep {W A B X Y : Ω.Sub Unit} (l : W ≤ A ⊔ X ⊔ Y) (w : W ≤ B) (a : A ≤ B) (x : Indep X B) (y : Indep Y B) : W ≤ A ⊔ X ⊔ Y ⊓ B := by
  grw [le_inf l w, sup_assoc, sup_inf_assoc_of_le _ a, x.sup_inf y, inf_le_left (a := X), sup_assoc]

variable (R γ) in
structure IsStem : Prop where
  mem (n) : R n ∈ v.frames
  width (n) : (R n).width = 𝓕.unit n
  one_le (n) : 1 ≤ 𝓕.unit n
  thin : IsThin S γ

variable (h R β) in
structure TestSheafData where
  test : ℕ → Test v h
  κ : ℕ → ℝ
  apart (n) : Disjoint (test n).sites (R n).sites
  fits (n) : S.Fits (R n) (β n)
  fits_test {a : ℕ} (n) : a ≤ h → S.Fits ((test n).frame a) (β n)
  pos (n) : 0 < κ n
  size {a : ℕ} : a ≤ h → ∃ C, ∀ᶠ n in 𝓕.𝒰, rk ((test n).frame a).space * exc ((test n).coef a) ((test n).rel a) ≤ C * κ n

variable {𝓕} (s : IsStem 𝓕 R γ) {g : Copy v.variety} {κ ω : ℕ → ℝ} {M Z : ℕ → Ω.Sub Unit} {Q : ℕ → Set Site}

namespace IsStem

abbrev copy : Copy v.variety := padCopy s.mem γ

include s in
theorem hasWidth : HasWidth 𝓕 R 1 := .of_eq s.mem one_pos (by simp [s.width])

include s in
theorem fits {α} (t : IsThin S α) (n) : S.Fits (R n) (α n) := ⟨v.subset (s.mem n), t.small n, s.width n ▸ (t.wide n).trans (s.one_le n)⟩

theorem rank_eq (n) : s.copy.rank n = (R n).unit * (γ n).area := by simpa [Surface.Var.pad, Copy.rank] using v.rank_pad (s.fits s.thin n)

theorem rank_pos (n) : 0 < s.copy.rank n := s.rank_eq n ▸ mul_pos (R n).unit_pos (s.thin.area_pos n)

theorem mild : 𝓕.Mild s.copy.sys := .of_width (s.hasWidth.width s.thin one_lt_two)

theorem tempered : 𝓕.Tempered s.copy.rank s.copy.source s.copy.kernel :=
  Family.Sized.tempered ⟨s.rank_pos, s.copy.const, s.copy.field, 1, .of_forall fun _ => (one_mul _).ge⟩ fun _ => s.mild.modest

end IsStem

namespace TestSheafData

variable (X : TestSheafData 𝓕 h R β)

abbrev frame (a n : ℕ) : Frame Ω G P := (X.test n).frame a

abbrev rel (a n : ℕ) : Ω.Sub Unit := (X.test n).rel a

abbrev coef (a n : ℕ) : Ω.Sub Unit := (X.test n).coef a ⊔ X.rel a n

abbrev whole (a n : ℕ) : Ω.Sub Unit := (X.frame a n).space ⊓ X.coef a n

abbrev sites (n : ℕ) : Set Site := (X.test n).sites ∪ (R n).sites

def edge (a n : ℕ) : Ω.Sub Unit := if a ≤ h then (R n).D (X.frame a n) (β n) else ⊥

theorem edge_eq (l : a ≤ h) (n) : X.edge a n = (R n).D (X.frame a n) (β n) := by simp [edge, l]

theorem on_coef (a n) : On ((X.test n).sites \ (X.frame a n).sites) (X.coef a n) := Class.sup _ ((X.test n).on_coef a) ((X.test n).on_rel a)

theorem on_rel (a n) : On (X.test n).sites (X.rel a n) := On.mono ((X.test n).on_rel a) Set.sdiff_subset

theorem on_frame (a n) : On (X.test n).sites (X.frame a n).space := On.mono (Frame.on_space _) ((X.test n).sites_le a)

theorem on_whole (a n) : On (X.test n).sites (X.whole a n) := Class.inf _ (X.on_frame a n) (On.mono (X.on_coef a n) Set.sdiff_subset)

theorem const_coef (a n) : v.const (X.coef a n) := Class.sup _ ((X.test n).const_coef a) ((X.test n).const_rel a)

theorem const_whole (a n) : v.const (X.whole a n) := Class.inf _ (v.const_space ((X.test n).mem a)) (X.const_coef a n)

theorem excess_coef_eq_excess_test_coef (a n) : exc (X.coef a n) (X.rel a n) = exc ((X.test n).coef a) (X.rel a n) := by simp [exc, coef]

theorem indep_coef (a n) : Indep ((R n).D (X.frame a n) (β n)) (X.coef a n) :=
  On.indep (Frame.on_D ..) (X.on_coef a n) (((X.apart n).symm.mono_right Set.sdiff_subset).union_left Set.disjoint_sdiff_right)

theorem constants (l : a ≤ h) (d : ∀ n, Disjoint (X.test n).sites (Q n)) : 𝓕.Constants X.κ Q (X.whole a) (X.rel a) := by
  refine ⟨⟨X.pos, X.const_whole a, fun n => v.const_le ((X.test n).const_rel a), ?_⟩, fun n => (X.test n).const_rel a,
    fun n => On.compl (X.on_whole a n) (d n).symm, fun n => On.compl (X.on_rel a n) (d n).symm⟩
  refine (X.size l).imp fun C k => k.mono fun n => le_of_eq_of_le ?_
  simpa [X.excess_coef_eq_excess_test_coef] using excess_inf_sup_of_on_compl₂ (X.frame a n).on_space (Class.bot _) (On.mono (X.on_coef a n) fun _ => And.right) (On.mono ((X.test n).on_rel a) fun _ => And.right)

def sheaf (a : ℕ) : Sheaf v.variety where
  source n := (R n).space ⊓ X.whole a n
  kernel n := (R n).K v.pt (γ n) ⊔ X.rel a n
  top n := (X.test n).space a ⊓ (R n).space
  bot n := X.rel a n ⊔ X.edge a n
  sites := X.sites
  countable n := (X.test n).countable.union (R n).countable
  const n := Class.inf _ (s.copy.const n) (X.const_whole a n)
  field n := Class.sup _ (s.copy.field n) (v.const_le ((X.test n).const_rel a))
  on_source n := Class.inf _ (On.mono (R n).on_space Set.subset_union_right) (On.mono (X.on_whole a n) Set.subset_union_left)
  on_kernel n := Class.sup _ (On.mono ((R n).on_K ..) Set.subset_union_right) (On.mono (X.on_rel a n) Set.subset_union_left)
  le n := le_inf inf_le_right (inf_le_of_left_le (((X.test n).le a).trans (inf_le_inf_left _ le_sup_left)))
  const_top n := Class.inf _ ((X.test n).const_space a) (s.copy.const n)
  const_bot n := Class.sup _ ((X.test n).const_rel a) <| by
    unfold edge; split
    exacts [v.const_D (s.mem n) ((X.test n).mem a) ((X.apart n).symm.mono_right (Test.sites_le ..)) (X.fits n) (X.fits_test n ‹_›), Class.bot _]
  on_top n := Class.inf _ (On.mono ((X.test n).on_space a) Set.subset_union_left) (On.mono (R n).on_space Set.subset_union_right)
  on_bot n := Class.sup _ (On.mono (X.on_rel a n) Set.subset_union_left) <| by
    unfold edge; split
    exacts [On.mono (Frame.on_D ..) (Set.union_subset Set.subset_union_right (((X.test n).sites_le a).trans Set.subset_union_left)), Class.bot _]

def graded : Graded v.variety h :=
  have o {n a c Y} (y : On (R n).sites Y) := image_le_of_off ((X.test n).on_op a c) y (X.apart n)
  have m {n a x} (c) (m : x ∈ (X.sheaf s a).top n) : (X.test n).op a c x ∈ (X.sheaf s (a + 1)).top n :=
    ⟨(X.test n).acts.mem c m.1, o (R n).on_space (Lin.Map.mem_image.2 ⟨_, m.2, rfl⟩)⟩
  have k (n a c) : On (X.sites n) ((X.test n).op a c).graph := On.mono ((X.test n).on_op a c) Set.subset_union_left
  { term := X.sheaf s
    op n := (X.test n).op
    sites := X.sites
    sites_eq _ := rfl
    const n a c := ((X.test n).isLocal a c).const
    on_op := k
    acts n := ⟨m, fun c d m => (X.test n).acts.comm c d m.1⟩
    maps {a} c l := by
      have i (n) := (X.test n).isLocal a c
      have d (n a) := (X.apart n).symm.mono_right ((X.test n).sites_le a)
      have u {f : Ω.Map Unit Unit} {A B C D} (x : f.image A ≤ C) (y : f.image B ≤ D) := (f.image_sup ..).trans_le (sup_le_sup x y)
      refine ⟨fun n => (i n).const, (k · a c), fun n => image_inf_le (o (R n).on_space) (image_inf_le (i n).space (u (Test.op_coef ..) (Test.op_rel ..))),
        fun n => u (o (Frame.on_K ..)) (Test.op_rel ..), fun n _ x => ?_, fun n => u (Test.op_rel ..) ?_⟩
      · obtain ⟨_, y, rfl⟩ := Lin.Map.mem_image.1 x; exact m c y
      rw [X.edge_eq l.le, X.edge_eq l]
      exact (i n).image_D (.of_off (i n).const (Test.on_op ..) (X.apart n)) (s.mem n) (Test.mem ..) (Test.mem ..) (d ..) (d ..) (X.fits n)
        (X.fits_test n l.le) (X.fits_test n l) }

abbrev unit : ℕ → ℝ := s.copy.rank * X.κ

theorem tempered (l : a ≤ h) : 𝓕.Tempered (X.unit s) (X.sheaf s a).source (X.sheaf s a).kernel :=
  s.tempered.const (X.constants l X.apart) fun n => ⟨s.copy.on_source n, s.copy.on_kernel n⟩

theorem mul_source : ((X.sheaf s a).mul g).source = (s.copy.mul g).source ⊓ X.whole a := funext fun _ => inf_right_comm ..

theorem mul_kernel : ((X.sheaf s a).mul g).kernel = (s.copy.mul g).kernel ⊔ X.rel a := funext fun _ => sup_right_comm ..

variable (o : g.Off X.sites)
include o

theorem apart_mul (n) : Disjoint (X.test n).sites ((s.copy.mul g).sites n) := (X.apart n).union_right ((o.disjoint n).mono_left Set.subset_union_left)

variable (l : a ≤ h) (m : ∀ n, On ((s.copy.mul g).sites n) (M n))
include l m

theorem relations (y : 𝓕.Mild g.sys) (p : ∀ n, 0 < ω n) (r : 𝓕.Relations (s.copy.rank * g.rank) ω (s.copy.mul g).source (s.copy.mul g).kernel M) :
    𝓕.Relations (X.unit s * g.rank) ω ((X.sheaf s a).mul g).source ((X.sheaf s a).mul g).kernel (M ⊔ X.rel a) := by
  rw [mul_source, mul_kernel, mul_right_comm]
  exact r.mul_const p (s.tempered.mul (o.mono fun _ => Set.subset_union_right) y).toSized (X.constants l (X.apart_mul s o))
    fun n => ⟨Copy.on_source _ n, Copy.on_kernel _ n, m n⟩

theorem gives (r : ((X.sheaf s a).mul g).Realised 𝓕 κ ω (M ⊔ X.rel a)) (i : ∀ n, M n ≤ (s.copy.mul g).source n ⊓ Z n)
    (z : ∀ n, (s.copy.mul g).source n ⊓ ((X.sheaf s a).bot n ⊔ Z n) ≤ (X.sheaf s a).bot n ⊔ M n) : ((X.sheaf s a).mul g).Gives 𝓕 κ ω
      (fun n => (X.test n).space a ⊓ (s.copy.mul g).source n) fun n => X.rel a n ⊔ ((R n).D (X.frame a n) (β n) ⊔ Z n) := by
  refine ⟨fun _ => inf_assoc .., _, r, fun n => ?_⟩
  have e : (X.sheaf s a).bot n = _ := congrArg (X.rel a n ⊔ ·) (X.edge_eq l n)
  have k {Y : Ω.Sub Unit} (y : On (X.test n).sites Y) := On.indep (m n) y (X.apart_mul s o n).symm
  specialize z n; specialize i n
  rw [Sheaf.low, mul_source, Sheaf.mul_bot, ← sup_assoc (X.rel a n), Pi.inf_apply, Pi.sup_apply, e]
  rw [e] at z
  generalize (s.copy.mul g).source n = N at *
  refine le_antisymm (le_inf inf_le_left ?_) (inf_le_inf_left _ (by order))
  have x := le_sup_inf_of_indep (W := N ⊓ X.whole a n ⊓ (X.rel a n ⊔ (R n).D (X.frame a n) (β n) ⊔ Z n)) (by order) (by unfold whole; order)
    (((R n).D_le (X.frame a n) (β n)).trans inf_le_right) (On.indep ((X.test n).on_rel a) (Frame.on_space _) Set.disjoint_sdiff_left) (k (X.on_frame a n))
  rw [sup_comm (Frame.D ..)] at x
  have y := le_sup_inf_of_indep x (by unfold whole; order) le_sup_right (X.indep_coef a n)
    (On.indep (Class.inf _ (On.mono (m n) Set.subset_union_left) (On.mono (X.frame a n).on_space Set.subset_union_right)) (X.on_coef a n)
      (((X.apart_mul s o n).symm.mono_right Set.sdiff_subset).union_left Set.disjoint_sdiff_right))
  refine (le_inf inf_le_left y).trans ?_
  rw [← inf_sup_assoc_of_le _ (by unfold whole coef; order)]; order

end TestSheafData

end

end SteinbergRankThree.Picard.Modules.Flat
