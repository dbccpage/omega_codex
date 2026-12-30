import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Ultrapower.ConstantExtension
import Gln.GaussianModel.RankTwo.BaseChange.Values.Presentation

namespace SteinbergRankThree.Descent.Ultra
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Variety Base

variable {G : HaarGroup} {A : Base G} {B C : A.Over} {X : Sys B.Ω} {ε : ℝ}

theorem covers_of_hulls {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {P X : Sys Ω} {v θ : ℝ} (r : k.Rich) (g : P.Over k ⊤) (x : X.Over k ⊤)
    (v0 : 0 < v) (t0 : 0 < θ) (t1 : θ ≤ 1) (f : v * (1 - θ ^ 2) ≤ P.hull k v) (b : (P * X).hull k (v / θ ^ 2) ≤ v * (1 + 5 * θ ^ 2)) :
    Sys.Covers k (26 * θ) P X := fun M m Λ l => by
  have t2 : θ ^ 2 ≤ θ := by nlinarith
  obtain ⟨s, c, -, h, le⟩ := Fixed.exists_share (t := 1 + θ) (L := v / θ ^ 2) (.refl ⊤) le_top (fun _ => id) r r g x (by positivity) (by positivity)
  obtain ⟨h₁, h₂⟩ := h v v0.le
  replace le := le M 0 Λ m le_rfl l
  have d : (P * X).hull k (v / θ ^ 2) / (v / θ ^ 2) ≤ 6 * θ ^ 2 := by grw [b]; field_simp; linarith
  grw [d] at le h₂
  have c1 : c ≤ 12 * θ * v := le_of_mul_le_mul_left (by linarith) t0
  have s1 : 1 - 13 * θ ≤ s := le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left t2 v0.le]) v0
  have same (X : Sys Ω) : X.map (PartialFieldEmb.refl ⊤).toPPoint = X := X.sys_source
  simp only [mul_zero, Sys.hull_zero, sub_zero, same] at le
  grw [← mul_le_mul_of_nonneg_right s1 (Sys.hull_nonneg (by positivity))] at le
  have x1 := (x.mul m).hull_le l
  obtain s0 | s0 := le_total (1 - 13 * θ) 0
  · linarith [mul_le_mul_of_nonneg_left s0 l, Sys.hull_nonneg (X := P * M) (k := k) l]
  grw [← Sys.hull_mono l (le_mul_of_one_le_left l (le_add_of_nonneg_right t0.le)), t2] at le
  linarith [mul_le_mul_of_nonneg_left x1 t0.le, mul_le_mul_of_nonneg_left ((g.mul m).hull_le l) t0.le, mul_le_mul_of_nonneg_left t2 l]

theorem narrow_of_sys (f : B.Hom C) (e : 0 < ε) : ∃ δ > 0, ∃ R, ∀ X : Sys B.Ω, X.Over B.v.const B.v.field → ∀ w > 0, C.V.Narrow (f.sys X) w δ →
    B.V.Narrow X (R * w) ε := by
  obtain ⟨θ, t0, t1, te⟩ : ∃ θ > 0, θ ≤ 1 ∧ θ ≤ ε / 26 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨R, width⟩ := B.V.pad_width
  refine ⟨θ ^ 4, by positivity, R / θ ^ 6, fun X x w w0 ⟨_, Z, z, cov⟩ => ?_⟩
  obtain ⟨η, n, rfl⟩ : ∃ η > 0, η * θ ^ 6 = w := ⟨w / θ ^ 6, by positivity, by field_simp⟩
  have := B.V.pads_neBot n
  have := C.V.pads_neBot n
  obtain ⟨_, b⟩ := (C.V.bound (σ := θ ^ 4) (Λ := η ^ 2 / θ ^ 2) 0 z n n (by positivity) (pow_le_one₀ t0.le t1) (by positivity)).exists
  rw [← map_pads f, eventually_map] at b
  obtain ⟨⟨P, κ⟩, b, full, g, k⟩ := (b.and ((B.V.full (δ := η ^ 2 * θ ^ 2) n (by positivity)).and (width η n))).exists
  have o := B.V.width_over g
  simp only [pow_zero, mul_one] at b full k
  refine ⟨x, P, B.V.width_mono g (le_of_eq (by field_simp)),
    (covers_of_hulls (v := κ * η ^ 2) B.V.polarised_const_rich o.top x.top (by positivity) t0 t1 (by linarith) ?_).mono (by linarith)⟩
  refine (hull_sys f (o.mul x) (by positivity)).ge.trans ?_
  rw [Over.Hom.sys, Sys.map_mul _ B.v.const_le o x]
  refine ((cov.mul_left (f.finite (.of_width g)).over).hull_le (by positivity)).trans ?_
  grw [mul_div_assoc, b]
  simp only [Nat.cast_zero, zero_mul, add_zero]; field_simp
  linarith [pow_le_pow_of_le_one t0.le t1 (show 2 ≤ 4 by simp)]

theorem finite_of_sys (f : B.Hom C) (o : X.Over B.v.const B.v.field) (x : C.V.Finite (f.sys X)) : B.V.Finite X := by
  refine ⟨o, fun ε e => ?_⟩
  obtain ⟨δ, d, R, h⟩ := narrow_of_sys f e
  obtain ⟨w, c⟩ := Power.exists_narrow_pow x d
  refine ⟨R * max w 1, (eventually_gt_atTop 0).mono fun n p => mul_assoc R .. ▸ (h _ (o.pow n) _ (by positivity) ?_).2⟩
  rw [Over.Hom.sys, Sys.map_pow _ B.v.const_le o]
  exact (c n).mono (by gcongr; simp) le_rfl

theorem countable_fn {K : B.Ω.Sub Unit} (k : B.v.field K) :
    ∃ s : Set (B.k.Sub Unit), s.Countable ∧ ∀ (C : A.Over) (f : C.Hom B), (∀ X ∈ s, f.emb.range X) → f.fn.emb.range K := by
  have l := (var B.incl).field.le_adjoin fun X : B.k.Sub Unit => B.const X
  obtain ⟨s, c, m⟩ := SubField.adjoin_countable <| B.v.field_le.2
    ⟨RankTwoForms.Values.le_of_unit (ground B.incl).rich.packings (ground_le _).const ((var _).const_le.trans l) fun _ c =>
      (exists_const c).elim fun X e => e ▸ SubField.adjoin_self _ (fun X : B.k.Sub Unit => B.const X) X,
    fun T m ψ => l ((var _).field_K (B.frames_eq.le m) ψ)⟩ k
  refine ⟨s, c, fun C f h => ?_⟩
  have const {ι : Type} [Finite ι] (X : C.k.Sub ι) : f.fn.emb.range (B.const (f.emb X)) := f.fn_const X ▸ f.fn.emb.range_self (C.v.const_le (const_mem X))
  refine SubField.adjoin_le.2 ⟨(var _).field_le.2 ⟨(SitedFieldEmbedding.range_le _).2 fun _ _ X => ?_, ?_⟩, fun X => ?_⟩ m
  · rw [Over.incl_emb, ← f.comm]; exact const _
  · rintro _ ⟨T, m, rfl⟩ ψ; exact ⟨_, C.v.field_K (C.ground.mem m) ψ, f.fn_K m ψ⟩
  · exact ((SitedFieldEmbedding.range_apply _).1 (h _ X.2)).elim fun Y e => e ▸ const Y

theorem countable_cls (X : Sys B.Ω) :
    ∃ s : Set (B.k.Sub Unit), s.Countable ∧ ∀ (C : A.Over) (f : C.Hom B), (∀ X ∈ s, f.emb.range X) → f.cl (f.proj (B.V.cls X)) = B.V.cls X := by
  by_cases x : B.V.Finite X
  swap
  · exact ⟨∅, by simp [cls_of_not x]⟩
  obtain ⟨s, c, n⟩ := countable_fn (B.v.const_le x.over.source)
  obtain ⟨t, d, k⟩ := countable_fn (B := B) x.over.kernel
  refine ⟨_, c.union d, fun C f h => ?_⟩
  obtain ⟨N, n, e⟩ := n C f fun _ m => h _ (.inl m)
  obtain ⟨K, k, e'⟩ := k C f fun _ m => h _ (.inr m)
  have eq : f.sys (sys N K) = X := (Sys.map_sys _ n k).trans (congr(sys $e $e').trans X.sys_source)
  obtain ⟨M, m⟩ := (SitedFieldEmbedding.range_apply _).1 ((var f).const_of_field (ground_le f) B.v.generic (field_var f n) (e.symm ▸ x.over.source))
  obtain rfl : C.const M = N := dist_eq_zero.1 ((f.fn.emb.dist_eq (C.v.const_le (const_mem M)) n).symm.trans (dist_eq_zero.2 ((f.fn_const M).trans m)))
  rw [← eq, ← f.cl_cls (finite_of_sys f (Sys.over_sys.2 ⟨const_mem M, k, x.over.pos.trans_eq (congr(exc $e $e').symm.trans (f.fn.emb.exc_apply_apply n k))⟩)
    (eq ▸ x)), f.proj_cl]

theorem countable_cl (y : B.SurfaceClass) :
    ∃ s : Set (B.k.Sub Unit), s.Countable ∧ ∀ (C : A.Over) (f : C.Hom B), (∀ X ∈ s, f.emb.range X) → f.cl (f.proj y) = y := by
  refine dense_cls.induction (fun y m => ?_) (IsSeqClosed.isClosed fun z y h t => ?_) y
  · induction m using Submodule.span_induction with
    | mem _ m => exact m.elim fun X e => e ▸ countable_cls X
    | zero => exact ⟨∅, by simp⟩
    | smul t y _ h => exact h.imp fun s h => ⟨h.1, fun C f m => by simp [h.2 C f m]⟩
    | add _ _ _ _ a b =>
      obtain ⟨s, c, a⟩ := a
      obtain ⟨t, d, b⟩ := b
      exact ⟨_, c.union d, fun C f h => by simp [a C f fun _ m => h _ (.inl m), b C f fun _ m => h _ (.inr m)]⟩
  choose s c h using h
  exact ⟨_, Set.countable_iUnion c, fun C f m => (isClosed_eq (f.cl.comp f.proj).continuous continuous_id).mem_of_tendsto t
    (.of_forall fun n => h n C f fun X x => m X (Set.mem_iUnion_of_mem n x))⟩

end SteinbergRankThree.Descent.Ultra
