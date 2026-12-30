import Gln.GaussianModel.SteinbergForms.Minors.Nets.RootOperators
import Gln.GaussianModel.SteinbergForms.Minors.Nets.LabelProduct

noncomputable section

namespace SteinbergForms.Minors.Roots

open GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Picard Filter Topology MeasureTheory Function
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
  {f : σ → (ι → LeafGroup) → (ι → Hs₂) → Cl} {ρ : σ → (ι → LeafGroup) → (ι → Hs₂) → ℝ≥0} (R : Roots K V)

omit [Datum] in
private theorem range_sum_le {α : Type} {F : Finset α} {x : α → Bop K} {X} (h : ∀ a, (Bop.val (x a)).range ≤ X) : (Bop.val (∑ a ∈ F, x a)).range ≤ X := by
  have e (a : Bop K) : (Bop.val a).range ≤ X ↔ ∀ v, Bop.val a v ∈ X := by simp [SetLike.le_def]
  simp only [e] at h ⊢
  exact fun v => Finset.sum_induction x (Bop.val · v ∈ X) (fun _ _ => add_mem) (zero_mem X) fun a _ => h a v

abbrev comap (e : ι ↪ V) : Roots K ι :=
  ⟨fun a => R.label (e a), fun a => R.sites (e a), fun _ => R.countable _, R.disjoint.comp_of_injective e.2, R.apart.comp_of_injective e.2⟩

namespace At

variable {R} (A : R.At) {B : R.At} (e : ι ↪ V)

abbrev comap : (R.comap e).At := ⟨fun a => A.w (e a), fun _ => A.pos _, fun a => A.src (e a), fun _ => A.subset _⟩

theorem sec_apply (z) : A.source.sec z = .prod .univ fun a => (A.src a).sec (z a) := R.apart.tensor_apply (Label.Source.separate A.src A.framings.disjoint) z

theorem proj_eq : A.source.proj = .prod .univ fun a => (A.src a).proj := Label.Source.proj_pi A.src A.framings.disjoint

theorem isMetric : IsMetric A.framings.metric := .pi fun _ => isMetric_metric _

section

variable {κ : Type} [Fintype κ] [DecidableEq κ] (S : TwoBlocks ι κ V)

theorem sec_split (z) : A.source.sec z = (A.comap S.l).source.sec (z ∘ S.l) * (A.comap S.r).source.sec (z ∘ S.r) := by
  simp only [sec_apply]; exact S.bop_prod_eq_mul A.framings.disjoint fun a => (A.src a).on_sec _

theorem proj_split : A.source.proj = (A.comap S.l).source.proj * (A.comap S.r).source.proj := by
  simp only [proj_eq]; exact S.bop_prod_eq_mul A.framings.disjoint fun a => (A.src a).on_proj

theorem metric_split (i g z) : A.framings.metric i g z = (A.comap S.r).framings.metric i 1 (z ∘ S.r) * (A.comap S.l).framings.metric i (g ∘ S.l) (z ∘ S.l) :=
  S.swap.prod_eq _

theorem code_split {t : R.pi.Fun} {s : _ → (R.comap S.l).pi.Fun} (e : ∀ x y, t (S.glue y x) = s x y) :
    A.source.code t = ∑ x ∈ (A.comap S.r).source.points, (A.comap S.r).source.inv x * (A.comap S.l).source.code (s x) := by
  simp only [Label.Source.code_apply, Finset.mul_sum, ← Finset.sum_product', ← mul_assoc, ← e]
  refine Finset.sum_equiv (S.swap.equiv fun _ => Hs₂) (fun z => ?_) fun z _ =>
    congrArg₂ _ (S.swap.bop_prod_eq_mul A.framings.disjoint fun a => (A.src a).on_inv _) (congrArg t (S.glue_self z).symm)
  rw [Finset.mem_product]
  change z ∈ Fintype.piFinset _ ↔ _ ∈ Fintype.piFinset _ ∧ _ ∈ Fintype.piFinset _
  simp only [Fintype.mem_piFinset]; exact S.swap.forall_iff

end

theorem sub_ideal_comap (w : IsWeight ρ) : A.source.sub (A.framings.sectionsIn fun i g z => ρ i (g ∘ e) (z ∘ e)) =
    A.source.space ⊓ (A.comap e).source.sub ((A.comap e).framings.sectionsIn ρ) := by
  let S := TwoBlocks.of e; let T := (A.comap S.l).source; let U := (A.comap S.r).source
  have l := (A.comap e).isMetric.1.mul w
  have r := (A.comap S.r).isMetric
  have v := A.isMetric.1.mul (w.comp (continuous_pi fun a => continuous_apply (e a)) S.measurable_restrict S.isFn_restrict)
  refine le_antisymm (le_inf (A.source.sub_le _) (opSpan_le_iff.2 ?_)) ((Bop.image_of_le A.source.proj_mul_proj inf_le_left).ge.trans
    (Lin.Map.image_le_iff.2 (inf_le_right.trans (opSpan_le_iff.2 ?_))))
  · rintro _ ⟨t, ⟨-, m⟩, rfl⟩
    obtain ⟨m, c, b⟩ := (Label.mem_T v).1 m
    let s x := MulOpposite.op (U.sec x * A.source.code t) • T.sec
    have k (x y) : t (S.glue y x) = s x y := (DFunLike.congr_fun (A.source.code_smul_sec m) _).symm.trans <| by
      rw [Jets.smul_apply, A.sec_split S, mul_assoc]; simp only [comp_def, S.glue_l, S.glue_r]; rfl
    rw [A.code_split S k]
    refine range_sum_le fun x => ?_
    rw [Bop.range_mul]
    refine (Lin.Map.image_mono _ (le_opSpan (Submodule.mem_map_of_mem ?_))).trans
      (((U.on_inv x).image_eq (T.on_sub_T _) (S.swap.disjoint A.framings.disjoint)).trans_le inf_le_right)
    have m := Submodule.smul_mem _ (MulOpposite.op (U.sec x * A.source.code t)) T.sec_mem
    exact ⟨m, (Label.mem_T l).2 ⟨m, S.le_slice R.apart (τ := fun i z => size c i * (A.comap S.r).framings.metric i 1 z) (k x) l ((IsMetric.size c).mul r).1
      (b.trans fun i g z => le_of_eq (by simp only [A.metric_split S, mul_assoc]; rfl))⟩⟩
  · rintro _ ⟨s, ⟨-, m⟩, rfl⟩
    obtain ⟨m, c, b⟩ := (Label.mem_T l).1 m
    obtain ⟨c', a⟩ := Label.exists_le_of_mem U.sec_mem r (.pi fun _ => keeps_metric _)
    have n := Submodule.smul_mem _ (MulOpposite.op (T.code s)) A.source.sec_mem
    rw [← Lin.Map.image_le_iff, ← Bop.range_mul]
    refine le_opSpan ⟨_, ⟨n, (Label.mem_T v).2 ⟨n, c' + c, ?_⟩⟩, map_smul ..⟩
    refine (S.le_tensor R.apart (τ := fun i z => size c' i * (A.comap S.r).framings.metric i 1 z) (fun z => ?_) (fun x => (U.on_sec x).mono
      ((S.swap.disjoint A.framings.disjoint).mono_right (Set.union_subset T.label_subset T.chart_subset)).subset_compl_right)
      ((IsMetric.size c).1.mul l) a b).trans fun i g z => le_of_eq ?_
    · exact (congrArg (· * T.code s) (A.sec_split S.swap z)).trans ((mul_assoc ..).trans (congrArg _ (DFunLike.congr_fun (T.code_smul_sec m) _)))
    · simp only [A.metric_split S, size_add]; exact (mul_mul_mul_comm ..).trans (congrArg _ (mul_assoc ..).symm)

variable {A e}

theorem Maps.op_comap (h : (A.comap e).Maps (B.comap e) f) (k : ∀ v ∉ Set.range e, A.framings v = B.framings v) :
    A.op B (fun i g z => f i (g ∘ e) (z ∘ e)) = (A.comap e).op (B.comap e) f * A.source.proj := by
  let S := TwoBlocks.of e; let T := (A.comap S.l).source; let U := (A.comap S.r).source; let U' := (B.comap S.r).source
  have c : U'.code U.sec = U.proj := by
    refine (Label.Source.code_tensor (B.comap S.r).src _ (R.comap S.r).disjoint (B.comap S.r).subset fun a z => ((A.src a).on_sec z).mono (A.subset a)).trans
      (.trans (Bop.prod_congr fun a _ => ?_) (proj_eq _).symm)
    refine ((B.src a).code_apply _).trans (.trans ?_ ((A.src a).code_apply _).symm)
    exact congrArg (fun F : Framing K => ∑ z ∈ F.source.points, F.source.inv z * (A.src a).sec z) (k a a.2).symm
  rw [A.proj_split S, ← mul_assoc, op_mul_proj, ← c, Label.Source.code_apply, Finset.mul_sum]
  refine (B.code_split S fun x => S.times_apply R.apart (s := MulOpposite.op (U.sec x) • T.sec) (Label.mem_sections.1 A.source.sec_mem).1
    (fun y => (A.sec_split S _).trans (by simp only [comp_def, S.glue_l, S.glue_r]; rfl)) h.1).trans (Finset.sum_congr rfl fun x _ => ?_)
  refine .trans (congrArg _ ?_) (((U'.on_inv x).mono (sites_subset _)).commute (on_op h.1) (S.swap.disjoint R.disjoint) |>.left_comm _)
  exact ((B.comap e).source.code ∘ₗ (R.comap e).pi.times f).map_smul ..

end At

end SteinbergForms.Minors.Roots
