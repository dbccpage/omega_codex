import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Defs
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Koszul.Action
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Frame

noncomputable section

namespace SteinbergRankThree

open GaussianFoundations Maass RankTwoForms Half Lam Filter Topology MeasureTheory Function
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type} [Fintype ι] [DecidableEq ι]
  {f f' : σ → (ι → G) → (ι → Hs) → Cl} {ρ τ : σ → (ι → G) → (ι → Hs) → ℝ≥0}

namespace Bop

variable {x : Bop K} {X : K.Sub Unit} {S U : Set Site}
omit [Datum] [AdicField σ K]

theorem image_mul (x y : Bop K) (X) : (val (x * y)).image X = (val x).image ((val y).image X) := Lin.Map.image_comp ..

theorem image_of_le (e : x * x = x) (l : X ≤ (val x).range) : (val x).image X = X := by
  have k (v) (m : v ∈ X) : val x v = v := by
    obtain ⟨u, rfl⟩ : ∃ u, val x u = v := by simpa using l m
    exact congrArg (val · u) e
  ext; simp; grind

include σ in
theorem On.image_eq [Datum] [AdicField σ K] (o : x.On S) (p : GaussianFoundations.On U X) (d : Disjoint S U) : (val x).image X = (val x).range ⊓ X := by
  obtain ⟨S, l, c, o⟩ := o.exists_countable
  obtain ⟨e, q, -, -, rfl⟩ := exists_proj_off c (GaussianFoundations.On.mono p (d.mono_left l).subset_compl_left)
  exact (Bop.range_mul ..).symm.trans (o.range_mul q disjoint_compl_right)

end Bop

theorem Lam.Label.Source.on_sub_T {P Γ H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]
    [IsLamination P Γ H] {L : Label K P Γ H} {j} (T : L.Source j) (ρ) : On T.sites (T.sub (L.T j ρ)) := by
  suffices h : ∀ g : Equiv.Perm Site, (∀ x ∈ T.sites, g x = x) → T.sub (L.T j ρ) ≤ perm g⁻¹ (T.sub (L.T j ρ)) from
    ⟨_, le_rfl, T.countable, fun g f => le_antisymm (by simpa using (perm g).mono (h g f)) (h g⁻¹ fun x m => g.symm_apply_eq.2 (f x m).symm)⟩
  refine fun g f => opSpan_le_iff.2 ?_
  rintro _ ⟨s, ⟨m, -, l⟩, rfl⟩
  have c x m := f x (T.chart_subset m)
  have cut Z := (L.on_cut Z).fixed fun x m => f x (T.label_subset m)
  obtain ⟨t, m, e⟩ := Label.exists_shuffle m fun x m => f x (Set.union_subset T.label_subset T.chart_subset m)
  obtain rfl : t = s.shuffle c := Jets.Fun.ext e
  have k : s.shuffle c ∈ Submodule.span (Bop K)ᵐᵒᵖ {s | L.Le s ρ} := by
    clear * - l cut
    induction l using Submodule.span_induction with
    | mem s l =>
      refine Submodule.subset_span ⟨Jets.Fun.ext fun z => ?_, (Cuts.Le.out l).imp fun _ h R Z τ m b => ?_⟩
      · simpa [Cuts.only_apply, cut] using congrArg (g • · z) l.only_univ
      · simpa [cut] using! Spanned.perm_of_fixed (h R Z τ m b) c
    | zero => convert Submodule.zero_mem _; ext1; simp
    | add _ _ _ _ a b => convert Submodule.add_mem _ a b; ext1; simp
    | smul x _ _ a => convert Submodule.smul_mem _ (.op (g • x.unop)) a; ext1; simp
  have e : g⁻¹ • T.code (s.shuffle c) = T.code s := by rw [inv_smul_eq_iff]; simp [code_apply, Finset.smul_sum, (T.on_inv _).fixed f]
  rw [← e]
  exact le_of_eq_of_le (by rw [← Bop.span_lattice, Bop.lattice_perm]; simp) ((perm g⁻¹).mono (le_opSpan (Submodule.mem_map_of_mem (f := T.code) (r := s.shuffle c) ⟨m, m, k⟩)))

namespace Picard

theorem IsTimes.pointJets_times (h : IsTimes f) {L : Cuts K (ι → Hs) (ι → G)} {a Z y t s} (m : MeasurableSet Z) (e : L.pointJets a Z y t s = 0) :
    L.pointJets a Z y t (L.times f s) = 0 := by
  have o := isOper_point (σ := σ) a y t
  replace m := measurable_pi_apply (X := fun _ : ι => G) a m
  refine (isClosed_eq ((L.continuous_only _).comp (Jets.continuous_app o)) continuous_const).mem_of_tendsto (h.tendsto_approx s)
    (.of_forall fun π => Cuts.mix_mem (A := (LinearMap.ker (L.pointJets a Z y t)).toAddSubgroup) fun g _ => ?_)
  have k := h.isMult (π g)
  have n := π.measurableSet_preimage {π g}
  have i := L.app_congr (o.comp (k.isOper.comp o)) (o.comp k.isOper) (.of_forall fun i u p =>
    taylorAlong_mul (fun _ _ => rfl) (h.isFn i _) p _)
  rw [Jets.app_comp o (k.isOper.comp o), Jets.app_comp k.isOper o, Jets.app_comp o k.isOper] at i
  replace i : L.app _ (L.mul _ (L.app _ s)) = L.app _ (L.mul _ s) := LinearMap.congr_fun i s
  change L.only _ (L.app _ _) = 0 at e ⊢
  rw [← Cuts.only_app _ o, Cuts.only_only m n, Set.inter_comm, ← Cuts.only_only n m, ← i, Cuts.only_app _ o, Cuts.only_mul _ k, e]
  simp only [map_zero]

namespace Roots.At

variable {R : Roots K ι} {A B C : R.At}

variable (A) in
theorem sites_subset : A.source.sites ⊆ ⋃ a, R.sites a := Set.iUnion_mono A.subset

variable (A) in
theorem on_sub (ρ) : On (⋃ a, R.sites a) (A.sub ρ) := On.mono (A.source.on_sub_T ρ) A.sites_subset

variable (A) in
theorem sub_le (ρ) : A.sub ρ ≤ A.source.space := A.source.sub_le _

variable (A) in
theorem space_le (a) : A.source.space ≤ (A.frame a).space := A.framings.space_eq.le.trans (iInf_le _ a)

@[simp] theorem op_one : A.op A 1 = A.source.proj := by rw [op, Cuts.times_one, (Label.mem_sections.1 A.source.sec_mem).1]; rfl

@[simp] theorem op_zero : A.op B 0 = 0 := by simp [op]

theorem op_add (h : IsTimes f) (k : IsTimes f') : A.op B (f + f') = A.op B f + A.op B f' := by simp only [op, h.times_add k, LinearMap.add_apply, map_add]

theorem op_sub (h : IsTimes f) (k : IsTimes f') : A.op B (f - f') = A.op B f - A.op B f' := by simp only [op, h.times_sub k, LinearMap.sub_apply, map_sub]

theorem op_sum {α : Type*} {F : Finset α} {f : α → σ → _} (h : ∀ a ∈ F, IsTimes (f a)) : A.op B (∑ a ∈ F, f a) = ∑ a ∈ F, A.op B (f a) := by
  simp only [op, Cuts.times_sum h, LinearMap.sum_apply, map_sum]

theorem op_congr (h : IsTimes f) (k : IsTimes f') (n : ∀ g, IsNull fun i z => f i g z - f' i g z) : A.op B f = A.op B f' := by
  rw [op, h.times_eq_of_null k n, op]

theorem code_times {s} (m : s ∈ R.pi.sections A.cocycle) : B.source.code (R.pi.times f s) = A.op B f * A.source.code s := A.source.code_map _ _ m

@[simp] theorem op_mul_proj : A.op B f * A.source.proj = A.op B f := (code_times A.source.sec_mem).symm

namespace Maps

theorem of_isSect {ν μ : Line (ι → Hs) (ι → Γ) (ι → G)} {w} (h : IsSect ν μ w f) (e : (B.cocycle * ν.cocycle w).Same (A.cocycle * μ.cocycle w)) :
    A.Maps B f := by
  refine ⟨h.1, fun γ g => ((h.smul γ g).mul_left ((A.cocycle * (ν.cocycle w)⁻¹).isMult γ)).congr ((e γ).mono fun i e => funext fun z => ?_)⟩
  have : B.cocycle γ i z * ν.factor γ z ^ expo w i = A.cocycle γ i z * μ.factor γ z ^ expo w i := congrFun e z
  change A.cocycle γ i z * (ν.factor γ z ^ expo w i)⁻¹ * _ = _
  have n := ν.factor_ne_zero γ z
  field_simp; linear_combination f i (γ⁻¹ • g) (γ⁻¹ • z) * this

variable (h : A.Maps B f)
include h

theorem mem {s} (m : s ∈ R.pi.sections A.cocycle) : R.pi.times f s ∈ R.pi.sections B.cocycle := by
  lamination_instances (ι → Hs) (ι → Γ) (ι → G)
  refine Label.mem_sections.2 ⟨h.only_univ_times s, fun γ => ?_⟩
  rw [h.act_times (h.smul γ), (Label.mem_sections.1 m).2]
  exact LinearMap.congr_fun (h.commute_times_only (R.pi.isOpen_window.smul γ).measurableSet) s

theorem op_mul (k : IsTimes f') : B.op C f' * A.op B f = A.op C (f' * f) := by
  rw [op.eq_1 A C, k.times_mul h.1]; exact (code_times (h.mem A.source.sec_mem)).symm

theorem proj_mul_op : B.source.proj * A.op B f = A.op B f := B.source.proj_mul_code (h.mem A.source.sec_mem)

theorem range_le : (Bop.val (A.op B f)).range ≤ B.source.space := by rw [← h.proj_mul_op, Bop.range_mul]; exact Lin.Map.image_mono _ le_top

theorem image_sub {N} (l : N ≤ R.pi.sections A.cocycle) : (Bop.val (A.op B f)).image (A.source.sub N) = B.source.sub (N.map (R.pi.times f)) :=
  (A.source.sub_map _ (h.mem A.source.sec_mem) l).symm

theorem image_sub_le (w : IsWeight ρ) (l : ∀ R g, ∀ᶠ i in σ.𝒰, ∀ z ∈ region _ R, ‖f i g z‖₊ * ρ i g z ≤ τ i g z) :
    (Bop.val (A.op B f)).image (A.sub ρ) ≤ B.sub τ := by
  refine (h.image_sub inf_le_left).le.trans (B.source.sub_mono (Submodule.map_le_iff_le_comap.2 fun s m => ⟨h.mem m.1, ?_⟩))
  exact (Submodule.span_le (p := .comap (R.pi.times f) (.span _ {s | R.pi.Le s τ}))).2
    (fun s (b : R.pi.Le s ρ) => Submodule.mem_span_of_mem (s := {s | R.pi.Le s τ}) (h.le_times b w l)) m.2

theorem image_le (X a) : (Bop.val (A.op B f)).image X ≤ (B.frame a).space := (Lin.Map.image_mono _ le_top).trans (h.range_le.trans (B.space_le a))

theorem image_K_le (a x ψ) : (Bop.val (A.op B f)).image ((A.frame a).K x ψ) ≤ (B.frame a).K x ψ := by
  have k : (Bop.val A.source.proj).image ((A.frame a).K x ψ) ≤ A.source.space ⊓ (A.frame a).K x ψ := by
    refine le_inf (Lin.Map.image_mono _ le_top) ?_
    have p : A.source.proj = _ := (Label.Source.proj_pi A.src A.framings.disjoint).trans (Bop.prod_split A.framings.disjoint (A.src · |>.on_proj) a)
    have o := Bop.on_prod_iUnion (F := .univ) fun b : {b // b ≠ a} => (A.src b).on_proj
    have d : Disjoint (⋃ b : {b // b ≠ a}, (A.src b).sites) (A.src a).sites := Set.disjoint_iUnion_left.2 fun b => A.framings.disjoint b.2
    rw [p, ← o.commute (A.src a).on_proj d, Bop.image_mul, Bop.image_of_le (A.src a).proj_mul_proj (X := (A.frame a).K x ψ) ((A.src a).sub_le _),
      o.image_eq ((A.frame a).on_K x ψ) d]
    exact inf_le_right
  rw [← op_mul_proj]
  refine (Bop.image_mul ..).le.trans ((Lin.Map.image_mono _ k).trans (le_trans ?_ (inf_le_right (a := B.source.space))))
  have e (A : R.At) : A.source.sub (R.pi.boxKer [a] (fun _ => x) fun _ => ψ) = A.source.space ⊓ (A.frame a).K x ψ := A.framings.sub_boxKer_single ..
  rw [← e, ← e, ← A.source.sub_sections_inf, h.image_sub inf_le_left]
  refine B.source.sub_mono (Submodule.map_le_iff_le_comap.2 fun s m => Cuts.mem_boxKer.2 fun Z y t c => ?_)
  have := Cuts.mem_boxKer.1 m.2 Z y t c
  rw [List.map_singleton, List.prod_singleton] at this ⊢
  exact h.pointJets_times (c a (by simp)).1 this

end Maps

theorem on_op (h : IsTimes f) : (A.op B f).On (⋃ a, R.sites a) := B.source.on_code B.sites_subset
  (h.on_times (A.source.label_subset.trans A.sites_subset) (A.source.chart_subset.trans A.sites_subset) fun z => (A.source.on_sec z).mono A.sites_subset)

end Roots.At

end Picard

end SteinbergRankThree
