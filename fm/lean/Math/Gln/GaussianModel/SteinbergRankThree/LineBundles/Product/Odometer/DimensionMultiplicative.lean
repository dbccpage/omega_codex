import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.Lemmas
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Main

noncomputable section
namespace SteinbergRankThree.Lam
open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory Function

theorem exists_disjoint_supersets {ι α : Type} [Fintype ι] {A : ι → Set α} {p : ι → Set α → Prop} (c : ∀ a, (A a).Countable)
    (d : Pairwise fun a b => Disjoint (A a) (A b)) (h : ∀ a (S : Set α), S.Countable → ∃ U : Set α, U.Countable ∧ A a ⊆ U ∧ U ∩ S ⊆ A a ∧ p a U)
    (F : Finset ι) : ∃ B : ι → Set α, (Pairwise fun a b => Disjoint (B a) (B b)) ∧ ∀ a, (B a).Countable ∧ A a ⊆ B a ∧ (a ∈ F → p a (B a)) := by
  classical
  induction F using Finset.induction with
  | empty => exact ⟨A, d, by simpa⟩
  | insert a F _ k =>
    obtain ⟨B, d, k⟩ := k
    obtain ⟨U, c, l, m, h⟩ := h a _ (Set.countable_iUnion (k · |>.1))
    have e {b} (n : a ≠ b) : Disjoint U (B b) := Set.disjoint_left.2 fun x u v => (d n).notMem_of_mem_left ((k a).2.1 (m ⟨u, Set.mem_iUnion_of_mem b v⟩)) v
    refine ⟨fun b => if b = a then U else B b, fun b b' n => ?_, fun b => ?_⟩
    · dsimp only; split_ifs with u v v; exacts [(n (u.trans v.symm)).elim, e (Ne.symm v), (e (Ne.symm u)).symm, d n]
    · by_cases n : b = a; exacts [by simp [n, c, l, h], by simpa [n] using k b]

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {S : Set Site}

section
variable {P Q Γ H : Type} [Leaf P] [Leaf Q] [TopologicalSpace H] [MeasureSpace H] {n : ℕ}

structure Cuts.Block (L : Cuts K P H) (n : ℕ) extends L.Part where
  entry : Fin (n + 1) → Fin (n + 1) → Bop K
  corner : entry 0 0 = op
  on_entry (a b) : (entry a b).On sites
  mul (a b c d) : entry a b * entry c d = if b = c then entry a d else 0
  sum : ∑ a, entry a a = 1

theorem Cuts.exists_block (L : Cuts K P H) (n) (c : S.Countable) : ∃ e : L.Block n, Disjoint S e.sites := by
  obtain ⟨R, d, o⟩ := exists_chart_one (K := K) (ι := fun _ => Fin (n + 1)) (.const _) (.of_forall fun _ => ⟨0⟩) (c.union L.countable_allSites)
  rw [Set.disjoint_union_left] at d
  let E (a b) := ordOp K R fun _ => Matrix.single a b 1
  have m (a b c d) : E a b * E c d = if b = c then E a d else 0 := by
    rw [← ordOp_mul R (.const _) (.const _)]; by_cases h : b = c <;> simp [E, h]
  have s : ∑ a, E a a = 1 := by rw [← ordOp_sum R fun _ _ => .const _, Matrix.sum_single_one, ordOp_eq_one, o]
  refine ⟨⟨⟨E 0 0, _, R.sites.countable_toSet, d.2, on_ordOp .., by simp [m], norm_ordOp_le_one R (C := 1) (.of_forall fun _ u v => ?_),
    (Bop.rank_nonneg _).lt_of_ne' fun z => ?_⟩, E, rfl, fun _ _ => on_ordOp .., m, s⟩, d.1⟩
  · rw [Matrix.single_apply]; split <;> simp
  · have this (a) : E a a = E a 0 * E 0 0 * E 0 a := by simp [m]
    rw [Bop.rank_eq_zero.1 z] at this
    simp [this] at s

theorem Cuts.Block.realModuleDim_eq_succ_mul {L : Cuts K P H} (e : L.Block n) {J : Jets K Q} {M M' : J.Sub} (d : Disjoint e.sites J.chart.sites)
    (h : ∀ x : Bop K, x.On e.sites → ∀ s ∈ M, J.left x s ∈ M) (k : ∀ s, s ∈ M' ↔ s ∈ M ∧ ∀ z, e.op * s z = s z) : realModuleDim₂ M = (n + 1) * realModuleDim₂ M' := by
  have v (a b) := (Jets.Off.of_on (e.on_entry a b) d).left_apply
  let f := LinearMap.pi fun a => J.left (e.entry 0 a)
  have : M.map f = .pi .univ fun _ => M' := le_antisymm
    (Submodule.map_le_iff_le_comap.2 fun s m a _ => (k _).2 ⟨h _ (e.on_entry ..) s m, by simp [f, v, ← e.corner, ← mul_assoc, e.mul]⟩)
    fun s m => ⟨∑ a, J.left (e.entry a 0) (s a), sum_mem fun a _ => h _ (e.on_entry ..) _ ((k _).1 (m a trivial)).1, funext fun a => Jets.Fun.ext fun z => by
      simpa [f, v, ← mul_assoc, e.mul, e.corner] using ((k _).1 (m a trivial)).2 z⟩
  rw [realModuleDim₂, ← dim_map_eq (f := f), this, dim_pi, Finset.sum_const, ENNReal.toReal_nsmul]
  · simp [realModuleDim₂]
  refine fun s _ n => Jets.Fun.ext fun z => ?_
  rw [← one_mul (s z), ← e.sum, Finset.sum_mul]
  exact Finset.sum_eq_zero fun a _ => by simpa [f, v, ← mul_assoc, e.mul] using congr(e.entry a 0 * $n a z)

variable [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsLamination P Γ H] (L : Label K P Γ H) (j : Cocycle σ P Γ)

theorem Label.left_mem_sections_of_on {x : Bop K} (o : x.On S) (d : Disjoint L.allSites S) {s} (m : s ∈ L.sections j) : L.left x s ∈ L.sections j := by
  have f : L.Off x := .of_on o (d.mono_left Set.subset_union_right).symm
  have a (Z s) : L.only Z (L.left x s) = L.left x (L.only Z s) := by
    ext1; simp only [Cuts.only_apply, f.left_apply, ((L.cut_on_allSites Z).commute o d).left_comm]
  have b (γ s) : L.push γ (L.left x s) = L.left x (L.push γ s) := by
    ext1 z; obtain ⟨z, rfl⟩ := MulAction.surjective γ z
    simp only [push_apply, f.left_apply, ((L.on_move ..).commute o d).left_comm]
  rw [mem_sections] at m ⊢
  refine ⟨by rw [a, m.1], fun γ => ?_⟩
  rw [a, ← m.2, act_eq, b]
  exact LinearMap.congr_fun (f.commute_app (by ordinary)).symm _

theorem Label.mem_sections_part (e : L.Part) (s : L.Fun) : s ∈ (L.shrink e).sections j ↔ s ∈ L.sections j ∧ ∀ z, e.op * s z = s z := by
  simpa only [Jets.Fun.ext_iff, (L.off_part e).left_apply] using L.mem_sections_shrink j e (s := s)

theorem Label.realDim_sections_block (e : L.Block n) : realModuleDim₂ (L.sections j) = (n + 1) * realModuleDim₂ ((L.shrink e.1).sections j) :=
  e.realModuleDim_eq_succ_mul (e.disjoint.mono_left Set.subset_union_right).symm (fun _ o _ => L.left_mem_sections_of_on j o e.disjoint) (L.mem_sections_part j _)

theorem Label.exists_block_source (c : S.Countable) : ∃ (n : ℕ) (e : L.Block n) (T : (L.shrink e.1).Source j), T.sites ∩ S ⊆ L.allSites := by
  obtain ⟨n, l⟩ := exists_nat_ge (realModuleDim₂ (L.sections j))
  obtain ⟨e, d⟩ := L.exists_block n c
  refine ⟨n, e, (exists_source _ j ?_ c).imp fun T h x m => ?_⟩
  · rw [← ofReal_realModuleDim (dim_sections_ne_top _ _), ENNReal.ofReal_le_one]
    rw [L.realDim_sections_block j e] at l
    nlinarith [n.cast_nonneg (α := ℝ)]
  · exact (h m).imp_left (·.resolve_right (d.notMem_of_mem_left m.2))

end

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Γ H : ι → Type} [∀ a, Leaf (P a)] [∀ a, TopologicalSpace (H a)] [∀ a, MeasureSpace (H a)]
  [∀ a, Group (Γ a)] [∀ a, MulAction (Γ a) (P a)] [∀ a, MulAction (Γ a) (H a)] [∀ a, IsLamination (P a) (Γ a) (H a)]
  {L : ∀ a, Label K (P a) (Γ a) (H a)}

theorem Apart.realModuleDim_sections_pi (d : Apart L) (j : ∀ a, Cocycle σ (P a) (Γ a)) :
    realModuleDim₂ ((Label.pi L d).sections (.pi j)) = ∏ a, realModuleDim₂ ((L a).sections (j a)) := by
  have sub {a} {e : (L a).Part} (T : ((L a).shrink e).Source (j a)) : (L a).allSites ⊆ T.sites ∧ e.sites ⊆ T.sites :=
    (Set.union_subset_iff.1 T.label_subset).imp_left (Set.union_subset · T.chart_subset)
  obtain ⟨B, D, h⟩ := exists_disjoint_supersets (p := fun a U => ∃ (n : ℕ) (e : (L a).Block n) (T : ((L a).shrink e.1).Source (j a)), T.sites = U)
    (fun a => (L a).countable_allSites) d
    (fun a S c => let ⟨n, e, T, l⟩ := (L a).exists_block_source (j a) c; ⟨_, T.countable, (sub T).1, l, n, e, T, rfl⟩) .univ
  choose n e T k using fun a => (h a).2.2 (Finset.mem_univ a)
  obtain rfl := funext k
  have off (a) : Disjoint (Label.pi L d).allSites (e a).sites := by
    rw [d.allSites_pi, Set.disjoint_iUnion_left]
    intro b; obtain rfl | n := eq_or_ne b a
    exacts [(e b).disjoint, (D n).mono (sub _).1 (sub _).2]
  have chart (a) := ((off a).mono_left Set.subset_union_right).symm
  let M (F : Finset ι) := (Label.pi L d).sections (.pi j) ⊓ ⨅ a ∈ F, LinearMap.eqLocus ((Label.pi L d).left (e a).op) 1
  have mem (F s) : s ∈ M F ↔ s ∈ (Label.pi L d).sections (.pi j) ∧ ∀ a ∈ F, ∀ z, (e a).op * s z = s z := by
    simp [M, Jets.Fun.ext_iff, (Jets.Off.of_on (e _).on_op (chart _)).left_apply]
  have key (F) : realModuleDim₂ ((Label.pi L d).sections (.pi j)) = (∏ a ∈ F, (n a + 1 : ℝ)) * realModuleDim₂ (M F) := by
    induction F using Finset.induction with
    | empty => simp [M]
    | insert a F u k =>
      rw [k, (e a).realModuleDim_eq_succ_mul (M' := M (insert a F)) (chart a) (fun x o s m => ?_) (by simp only [mem]; grind), Finset.prod_insert u]
      · ring
      rw [mem] at m ⊢
      refine ⟨Label.left_mem_sections_of_on _ _ o (off a) m.1, fun b v z => ?_⟩
      rw [(Jets.Off.of_on o (chart a)).left_apply, ((e b).on_op.commute o ((D (ne_of_mem_of_not_mem v u)).mono (sub _).2 (sub _).2)).left_comm, m.2 b v]
  have top : realModuleDim₂ (M .univ) = realModuleDim₂ ((Label.pi _ (Label.Source.apart T D)).sections (.pi j)) := congrArg realModuleDim₂ <| Submodule.ext fun s => by
    refine .trans ?_ ((Label.Source.apart T D).mem_sections.trans (forall₂_congr fun a z => (L a).mem_sections_part (j a) _ (d.slice a z s))).symm
    simp only [mem, d.mem_sections, forall_and, Apart.slice_apply]
    exact and_congr_right' ⟨fun h a _ _ => h a (by simp) _, fun h a _ z => by simpa using h a z (z a)⟩
  rw [key .univ, top, ← (Label.Source.pi T D).rk_space, Label.Source.space, Label.Source.proj_pi]
  refine (congrArg _ (Bop.rank_prod D fun a => (T a).on_proj)).trans ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ => by rw [(L a).realDim_sections_block _ (e a), ← (T a).rk_space]; rfl

end SteinbergRankThree.Lam
