import Gln.GaussianModel.SteinbergForms.Minors.Nets.LaminationLines
import Gln.GaussianModel.SteinbergForms.Lamination.Diagonals.EdgeKernels
import Gln.GaussianModel.SteinbergForms.Lamination.Forests.Defs
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Factors.Basic

noncomputable section
namespace SteinbergForms.Minors
open GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Picard SteinbergForms.Lam Filter Topology MeasureTheory Function
open scoped NNReal
export SteinbergForms.Lam (rate rate_pos frames isWide_metric)
variable [Datum] {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K] (ι : Type) [Fintype ι]

structure Roots where
  label : ι → Label K Hs₂ Γ LeafGroup
  sites : ι → Set Site
  countable (a) : (sites a).Countable
  disjoint : Pairwise fun a b => Disjoint (sites a) (sites b)
  apart : Apart label

variable {K ι} [DecidableEq ι] (R : Roots K ι)

namespace Roots

abbrev pi : Label K (ι → Hs₂) (ι → Γ) (ι → LeafGroup) := .pi _ R.apart

structure At where
  w : ι → Width
  pos (a) : (w a).Pos
  src (a) : (R.label a).Source (canonical (w a))
  subset (a) : (src a).sites ⊆ R.sites a

namespace At

variable {R} (A B : R.At)

abbrev framings : DisjointFramings K ι := ⟨fun a => ⟨R.label a, A.w a, A.pos a, A.src a⟩, fun a b n => (R.disjoint n).mono (A.subset a) (A.subset b)⟩

abbrev frame (a : ι) : Frame K 𝔾 Lam.Point := (A.framings a).frame

abbrev cocycle : Cocycle σ (ι → Hs₂) (ι → Γ) := .pi fun a => canonical (A.w a)

abbrev source : R.pi.Source A.cocycle := A.framings.source

def sub (ρ : σ → (ι → LeafGroup) → (ι → Hs₂) → NNReal) : K.Sub Unit := A.source.sub (R.pi.T A.cocycle ρ)

structure Maps (f : σ → (ι → LeafGroup) → (ι → Hs₂) → Cl) : Prop extends IsTimes f where
  smul (γ g) : IsNull fun i z => A.cocycle γ i z * f i g z - B.cocycle γ i z * f i (γ⁻¹ • g) (γ⁻¹ • z)

def op (f : σ → (ι → LeafGroup) → (ι → Hs₂) → Cl) : Bop K := B.source.code (R.pi.times f A.source.sec)

end At
end Roots

abbrev spare (W : ι → Width) : σ → (ι → LeafGroup) → (ι → Hs₂) → ℝ≥0 := piWeight fun a => metric (W a)

namespace Roots.At

variable {R : Roots K ι} (A : R.At) (W : ι → Width) (w : ℝ) (μ : PiLine ι)

structure Holds : Prop where
  le : W ≤ A.w
  same : A.cocycle.Same ((Cocycle.pi fun a => canonical (W a)) * μ.cocycle w)

abbrev line : K.Sub Unit := A.sub (spare W * μ.weight w)

end Roots.At

section
omit [DecidableEq ι]

theorem isMetric_spare (W : ι → Width) : IsMetric (spare (σ := σ) W) := .pi fun _ => isMetric_metric _
theorem nef_spare (W : ι → Width) : IsNef (spare (σ := σ) W) := .pi fun _ => isNef_metric _
@[simp] theorem spare_ne_zero (W : ι → Width) (i : σ) (g z) : spare W i g z ≠ 0 := (Finset.prod_pos fun _ _ => metric_pos ..).ne'

theorem keeps_spare (W : ι → Width) (μ : PiLine ι) (w) : ((Cocycle.pi fun a => canonical (W a)) * μ.cocycle w).Keeps (spare (σ := σ) W * μ.weight w) :=
  (Cocycle.Keeps.pi fun _ => keeps_metric _).mul (μ.keeps_weight w)

theorem spare_eq {W W' : ι → Width} (p : 0 ≤ W) (l : W ≤ W') : ∀ᶠ i : σ in σ.𝒰, ∀ g z, spare W' i g z = spare W i g z * spare (W' - W) i g z :=
  (eventually_all.2 fun a => metric_add (p a) (sub_nonneg.2 (l a))).mono fun i e g z => by
    simp only [piWeight, Pi.sub_apply, ← Finset.prod_mul_distrib, ← e, add_sub_cancel]

end

variable {f f' : σ → (ι → LeafGroup) → (ι → Hs₂) → Cl} {ρ τ : σ → (ι → LeafGroup) → (ι → Hs₂) → ℝ≥0}

theorem times_mem_ker (h : IsTimes f) {e : SteinbergForms.Lam.Edge ι} (o : e.start ≠ .inl e.tip) {L : Cuts K (ι → Hs₂) (ι → LeafGroup)} {ψ s} (k : s ∈ e.ker L ψ) :
    L.times f s ∈ e.ker L ψ := SteinbergForms.Lam.Edge.mem_ker.2 fun δ t Z z l => by
  rw [← Module.End.mul_apply, ← h.commute_times_only z]
  refine (iSup_le fun j s a => Cuts.vanishTo_le_boxIdeal _ _ j ?_ : L.boxIdeal (e.dist δ) t ≤ .comap (L.times f) (L.boxIdeal (e.dist δ) t))
    (SteinbergForms.Lam.Edge.mem_ker.1 k δ t Z z l)
  have x := e.isAxis o δ j
  refine (x.mem_iff (h.only_univ_times s)).2 <| (isClosed_eq (Jets.continuous_app (x.isOper _)) continuous_const).mem_of_tendsto (h.tendsto_approx s) <|
    .of_forall fun π => x.along_eq_zero ?_ le_rfl
  exact Cuts.mix_mem (A := (L.vanishTo (e.dist δ j) (t j)).toAddSubgroup) fun g _ => Cuts.only_mem_vanish (π.measurableSet_preimage _)
    (Cuts.mul_mem_vanish (h.isMult _) a (isWeight_of_le_one fun _ _ => pow_le_one' (x.le_one _) _))

namespace Roots.At

variable {R : Roots K ι} {A B C : R.At}

variable (A) in
theorem sites_subset : A.source.sites ⊆ ⋃ a, R.sites a := Set.iUnion_mono A.subset

variable (A) in
theorem on_sub (ρ) : On (⋃ a, R.sites a) (A.sub ρ) := On.mono (A.source.on_sub_T ρ) A.sites_subset

variable (A) in
theorem sub_le (ρ) : A.sub ρ ≤ A.source.space := A.source.sub_le _

variable (A) in
theorem space_le (a) : A.source.space ≤ (A.frame a).space := (Label.Source.space_pi ..).le.trans (iInf_le _ a)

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

theorem of_isSect {ν μ : Line (ι → Hs₂) (ι → Γ) (ι → LeafGroup)} {w} (h : IsSect ν μ w f) (e : (B.cocycle * ν.cocycle w).Same (A.cocycle * μ.cocycle w)) :
    A.Maps B f := by
  refine ⟨h.1, fun γ g => ((h.smul γ g).mul_left ((A.cocycle * (ν.cocycle w)⁻¹).isMult γ)).congr ((e γ).mono fun i e => funext fun z => ?_)⟩
  have : B.cocycle γ i z * ν.factor γ z ^ expo w i = A.cocycle γ i z * μ.factor γ z ^ expo w i := congrFun e z
  change A.cocycle γ i z * (ν.factor γ z ^ expo w i)⁻¹ * _ = _
  have n := ν.factor_ne_zero γ z
  field_simp; linear_combination f i (γ⁻¹ • g) (γ⁻¹ • z) * this

variable (h : A.Maps B f)
include h

theorem mem {s} (m : s ∈ R.pi.sections A.cocycle) : R.pi.times f s ∈ R.pi.sections B.cocycle := by
  lamination_instances (ι → Hs₂) (ι → Γ) (ι → LeafGroup)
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
  obtain ⟨g, z, rfl⟩ := SteinbergForms.Lam.exists_place x
  have e (A : R.At) : A.source.sub (SteinbergForms.Lam.Edge.ker ⟨.inr (g, z), a⟩ R.pi.toCuts (ψ : Set (𝔾 × Width))) =
    A.source.space ⊓ (A.frame a).K (SteinbergForms.Lam.place g z) ψ := A.framings.sub_ker_cell ..
  rw [← e, ← e, ← A.source.sub_sections_inf, h.image_sub inf_le_left]
  exact B.source.sub_mono (Submodule.map_le_iff_le_comap.2 fun s k => times_mem_ker h.1 (by simp) k.2)

end Maps

theorem on_op (h : IsTimes f) : (A.op B f).On (⋃ a, R.sites a) := B.source.on_code B.sites_subset
  (h.on_times (A.source.label_subset.trans A.sites_subset) (A.source.chart_subset.trans A.sites_subset) fun z => (A.source.on_sec z).mono A.sites_subset)

end Roots.At

end SteinbergForms.Minors
