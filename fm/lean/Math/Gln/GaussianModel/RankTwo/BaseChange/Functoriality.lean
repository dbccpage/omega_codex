import Gln.GaussianModel.RankTwo.BaseChange.Existence
import Gln.GaussianModel.RankTwo.BaseChange.Values.FunctionField
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.DegreeMonotonicity
import Mathlib.Analysis.Normed.Operator.Extend

noncomputable section
namespace RankTwoForms.Surf
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {E k k' : Lin} [Tensor E] [Tensor k] [Tensor k'] [Complete E] [Complete k] [Complete k']
  {S : Surf E} {T : Surf k} {T' : Surf k'} {f : SitedFieldEmbedding E k} {f' : SitedFieldEmbedding E k'} {σ : SitedFieldEmbedding k k'}

namespace IsChange
variable (h : S.IsChange T f)

theorem exists_prim (h : S.IsChange T f) : ∃ g : S.Prim →ₗᵢ[ℝ] T.Prim,
    ∀ X, S.Fixed X → T.Fixed (Fun.sys f.toPoint X) ∧ T.cls (Fun.sys f.toPoint X) = ((S.cls X).1, g (S.cls X).2) := by
  let e := h.toChange.family
  have d {X} (x : S.Fixed X) : (T.cls (h.toChange.sys X)).1 = (S.cls X).1 :=
    funext fun i => (Fixed.cls_fst (S := T) (X := h.toChange.sys X) (e.rational x) i).trans ((congrFun (e.deg x.over) i).trans (x.cls_fst i).symm)
  have i (X Y : {X // S.Fixed X}) : inner ℝ (T.cls (h.toChange.sys X)).2 (T.cls (h.toChange.sys Y)).2 = inner ℝ (S.cls X).2 (S.cls Y).2 := by
    simpa [dot, d X.2, d Y.2] using ((dot_cls (h.toChange.sys X) (h.toChange.sys Y)).trans (e.inter_cls X.2 Y.2)).trans (dot_cls X.1 Y).symm
  let p := Finsupp.linearCombination ℝ fun X : {X // S.Fixed X} => (S.cls X).2
  let q := Finsupp.linearCombination ℝ fun X : {X // S.Fixed X} => (T.cls (h.toChange.sys X)).2
  have dense : DenseRange p := Prim.induction (P := (· ∈ (LinearMap.range p).topologicalClosure)) isClosed_closure (fun X => subset_closure <| by
    obtain ⟨Y, y, e⟩ := range_cls.subset (Set.mem_range_self (f := S.cls) X)
    exact ⟨.single ⟨Y, y⟩ 1, by simp [p, e]⟩) (fun _ _ => add_mem) fun t _ => Submodule.smul_mem _ t
  have norm v : ‖q v‖ = ‖p v‖ := by
    simp only [norm_eq_sqrt_real_inner, p, q, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right, i]
  refine ⟨q.extendOfIsometry dense norm, fun X x => h.toChange_sys X ▸ ⟨e.rational x, Prod.ext (d x) ?_⟩⟩
  simpa only [p, q, Finsupp.linearCombination_single, one_smul] using (q.extendOfIsometry_eq dense norm (.single ⟨X, x⟩ 1)).symm

@[irreducible] def prim : S.Prim →ₗᵢ[ℝ] T.Prim := h.exists_prim.choose

def cl : S.SystemClass₂ →L[ℝ] T.SystemClass₂ := .prodMap (.id ℝ _) h.prim.toContinuousLinearMap

@[simp] theorem cl_fst (α : S.SystemClass₂) : (h.cl α).1 = α.1 := rfl
@[simp] theorem cl_snd (α : S.SystemClass₂) : (h.cl α).2 = h.prim α.2 := rfl
@[simp] theorem dot_cl (α β : S.SystemClass₂) : dot (h.cl α) (h.cl β) = dot α β := by simp [dot]

theorem fixed (h : S.IsChange T f) {X} (x : S.Fixed X) : T.Fixed (Fun.sys f.toPoint X) := (h.exists_prim.choose_spec X x).1

theorem cl_cls {X} (x : S.Fixed X) : h.cl (S.cls X) = T.cls (Fun.sys f.toPoint X) := by
  rw [(h.exists_prim.choose_spec X x).2]; unfold cl prim; rfl

theorem nef {α : S.SystemClass₂} (n : Nef α) : Nef (h.cl α) := n.induction (isClosed_nef.preimage h.cl.continuous) fun _ x => h.cl_cls x ▸ nef_cls _

theorem ext_prim {g : S.Prim →ₗᵢ[ℝ] T.Prim} (e : ∀ X, S.Fixed X → (T.cls (Fun.sys f.toPoint X)).2 = g (S.cls X).2) (D) : h.prim D = g D := by
  refine Prim.induction (isClosed_eq (by fun_prop) (by fun_prop)) (fun X => ?_) (by simp +contextual) (by simp +contextual) D
  obtain ⟨Y, y, c⟩ := range_cls.subset (Set.mem_range_self (f := S.cls) X)
  rw [← c, ← e Y y, ← h.cl_cls y, cl_snd]

@[simp] theorem prim_id (h : S.IsChange S (.id E)) (D) : h.prim D = D :=
  h.ext_prim (g := .id) (fun X x => by simp [Sys.map, show Fun.map (.id E) = .id _ from SitedFieldEmbedding.ext fun _ _ Y => by obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y; simp]) D

theorem prim_prim (h' : T.IsChange T' σ) (h'' : S.IsChange T' f') (e : σ.comp f = f') (D) : h'.prim (h.prim D) = h''.prim D :=
  .symm <| h''.ext_prim (g := h'.prim.comp h.prim) (D := D) fun X x => congrArg Prod.snd <| show _ = h'.cl (h.cl (S.cls X)) by
    rw [h.cl_cls x, h'.cl_cls (h.fixed x)]; exact congrArg _ (.symm ((Sys.map_sys _ trivial trivial).trans (by simp [Sys.map, Fun.map_map e])))

end IsChange

def IsPoint (T : Surf k) (T' : Surf k') (x : Point k k') : Prop :=
  ∃ (E : Lin) (_ : Tensor E) (_ : Complete E) (S : Surf E) (f : _) (f' : _), S.IsChange T f ∧ S.IsChange T' f' ∧ x.comp f.toPoint = f'.toPoint

namespace IsPoint
variable {x : Point k k'} {X Y : Sys (Fun k)}

theorem field (h : T.IsPoint T' x) {ι : Type} [Finite ι] {Y : (Fun k).Sub ι} (y : T.V.field Y) : T'.V.field (Fun.point x Y) := by
  obtain ⟨_, _, _, S, _, _, c, c', e⟩ := h
  exact c'.field_eq ▸ S.fieldOver_point e (c.field_eq ▸ y)

variable (T x) in
def pairs : Submonoid (Sys (Fun k') × (Unit → Sys (Fun k))) where
  carrier := {p | ∃ X, T.Fixed X ∧ (Fun.sys x X).rank = X.rank ∧ p = (Fun.sys x X, fun _ => X)}
  one_mem' := ⟨1, by simp [Prod.ext_iff, Pi.one_def]⟩
  mul_mem' := fun ⟨X, a, r, e⟩ ⟨Y, b, s, f⟩ => ⟨_, a.mul b, by simp [Fun.sys, Sys.map_mul _ le_top a.isOver.top b.isOver.top, ← r, ← s, e, f, Pi.mul_def]⟩

theorem below (h : T.IsPoint T' x) : ∀ p ∈ pairs T x, T'.Below p.1 (pure ()) (fun _ => T) p.2 := by
  rintro _ ⟨X, p, r, rfl⟩
  have o := p.isOver
  have y : (Fun.sys x X).Over T'.V.const T'.V.field := ⟨Sys.source_mem_sys.2 (const_point x o.source), Sys.kernel_mem_sys.2 (h.field o.kernel), r ▸ o.pos⟩
  obtain ⟨E, _, _, S, f, f', h, h', e⟩ := h
  refine ⟨y, p, fun a l => (h.toChange.hull_le_hull h'.toChange o y (fun P m Λ l => ?_) a l).trans⟩
  have c : Fun.sys x (h.toChange.sys P) = h'.toChange.sys P := (Sys.map_sys _ trivial trivial).trans (by simp [Sys.map, IsChange.toChange_apply, Fun.point_map e])
  have w := h.toChange.over_sys m
  have := Sys.unnormalizedHull_map_le (k' := T'.V.const) ((Fun.point x).toPPoint ⊤) le_top (fun _ => const_point x) (w.mul o).top l
  rw [Sys.map_mul _ le_top w.top o.top, ← Fun.sys, c] at this
  simp only [Sys.hull_eq_div, Sys.rank_mul, r, Sys.rank_map _ S.V.le m]
  exact div_le_div_of_nonneg_right this (mul_pos m.pos o.pos).le

theorem fixed (h : T.IsPoint T' x) (p : T.Fixed X) (r : (Fun.sys x X).rank = X.rank) : T'.Fixed (Fun.sys x X) :=
  ((h.below _ ⟨X, p, r, rfl⟩).degrees_le (eventually_pure.2 le_rfl)).1

theorem degrees_le (h : T.IsPoint T' x) (p : T.Fixed X) (r : (Fun.sys x X).rank = X.rank) : (T'.cls (Fun.sys x X)).1 ≤ (T.cls X).1 :=
  ((h.below _ ⟨X, p, r, rfl⟩).degrees_le (eventually_pure.2 le_rfl)).2

theorem sq_le (h : T.IsPoint T' x) {α : Type} [Fintype α] {X : α → Sys (Fun k)} {c : α → ℝ} {a : Fin 2 → ℝ} (p : ∀ j, T.Fixed (X j))
    (r : ∀ j, (Fun.sys x (X j)).rank = (X j).rank) (c0 : 0 ≤ c) (a0 : 0 ≤ a) :
    letI ξ : T.SystemClass₂ := (a, 0) + ∑ j, c j • T.cls (X j)
    letI ξ' : T'.SystemClass₂ := (a, 0) + ∑ j, c j • T'.cls (Fun.sys x (X j))
    dot ξ' ξ' ≤ dot ξ ξ :=
  Below.sum_sq_le (Y := fun j _ => X j) _ h.below (fun j => ⟨_, p j, r j, rfl⟩) c0 a0
    (fun j => Finset.single_le_sum (f := fun j => (T.cls (X j)).1) (fun _ _ => (nef_cls _).fst_nonneg) (Finset.mem_univ j)) (eventually_pure.2 le_rfl)

end IsPoint

variable {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, Complete (K i)]

structure Terms (S : Surf E) (f : ∀ i, SitedFieldEmbedding E (K i)) (T : ∀ i, Surf (K i)) (U : Surf (FieldUltraproduct 𝒰 K)) extends
    PartialFieldEmb U.V.field (FieldUltraproduct 𝒰 fun i => Fun (K i)) where
  term (i) : S.IsChange (T i) (f i)
  limit : S.IsChange U (.ulim 𝒰 f)
  field {ι : Type} [Finite ι] {Y : (Fun (FieldUltraproduct 𝒰 K)).Sub ι} : U.V.field Y → SubField.uprod 𝒰 (fun i => (T i).V.field) (toPartialFieldEmb Y)
  const {ι : Type} [Finite ι] (X : ∀ i, (K i).Sub ι) [HasLim X] : toPartialFieldEmb (Fun.const _ (ulim 𝒰 X)) = ulim 𝒰 fun i => Fun.const _ (X i)
  map {k : Lin} [Tensor k] [Complete k] {S' : Surf k} {g : SitedFieldEmbedding E k} {σ : ∀ i, SitedFieldEmbedding k (K i)} {ι : Type} [Finite ι] {Y : (Fun k).Sub ι} :
    S.IsChange S' g → (∀ i, (σ i).comp g = f i) → S'.V.field Y → toPartialFieldEmb (Fun.map (.ulim 𝒰 σ) Y) = ulim 𝒰 fun i => Fun.map (σ i) Y

variable {f : ∀ i, SitedFieldEmbedding E (K i)} {T : ∀ i, Surf (K i)} {U : Surf (FieldUltraproduct 𝒰 K)}

theorem nonempty_terms (h : ∀ i, S.IsChange (T i) (f i)) (l : S.IsChange U (.ulim 𝒰 f)) : Nonempty (Terms S f T U) := by
  obtain ⟨τ, r, c, m⟩ := S.exists_exchange 𝒰 f
  simp only [← (h _).field_eq] at r
  exact ⟨τ.restrict l.field_eq.le, h, l, fun y => r (τ.range_self (l.field_eq.le y)), c, fun s e y => m e (s.field_eq.le y)⟩

def Terms.AreTermsOf (τ : Terms S f T U) (X : Sys (Fun (FieldUltraproduct 𝒰 K))) (Y : ∀ i, Sys (Fun (K i))) : Prop :=
  X.Over U.V.const U.V.field ∧ (∀ᶠ i in 𝒰, (T i).Fixed (Y i)) ∧ ∃ N A : ∀ i, (Fun (K i)).Sub Unit, HasLim N ∧ HasLim A ∧
    (∀ᶠ i in 𝒰, sys (N i) (A i) = Y i) ∧ X.map τ.toPPoint = sys (ulim 𝒰 N) (ulim 𝒰 A)

def Terms.IsLim (τ : Terms S f T U) (X : Sys (Fun (FieldUltraproduct 𝒰 K))) (Y : ∀ i, Sys (Fun (K i))) : Prop :=
  X.Over U.V.const U.V.field ∧ (∀ᶠ i in 𝒰, (Y i).Over (T i).V.const (T i).V.field) ∧ ∃ N A : ∀ i, (Fun (K i)).Sub Unit, HasLim N ∧ HasLim A ∧
    (∀ᶠ i in 𝒰, sys (N i) (A i) = Y i) ∧ X.map τ.toPPoint = sys (ulim 𝒰 N) (ulim 𝒰 A)

namespace Terms
variable {τ : Terms S f T U} {X X' : Sys (Fun (FieldUltraproduct 𝒰 K))} {Y Y' : ∀ i, Sys (Fun (K i))} {Λ : ℝ}

theorem AreTermsOf.isLim (h : τ.AreTermsOf X Y) : τ.IsLim X Y := ⟨h.1, h.2.1.mono fun _ => Fixed.isOver, h.2.2⟩

theorem IsLim.mul (h : τ.IsLim X Y) (h' : τ.IsLim X' Y') : τ.IsLim (X * X') (Y * Y') := by
  obtain ⟨x, y, N, A, _, _, e, l⟩ := h
  obtain ⟨x', y', N', A', _, _, e', l'⟩ := h'
  obtain ⟨_, c₁, n⟩ := HasLim.exists_on N
  obtain ⟨_, c₂, a⟩ := HasLim.exists_on A
  obtain ⟨_, c₃, n'⟩ := HasLim.exists_on N'
  obtain ⟨_, c₄, a'⟩ := HasLim.exists_on A'
  obtain ⟨g, -, d⟩ := exists_perm_disjoint Set.countable_empty (c₃.union c₄) (c₁.union c₂) (Set.disjoint_empty _)
  refine ⟨x.mul x', (y.and y').mono fun _ h => h.1.mul h.2, fun i => N i ⊓ perm g (N' i), fun i => A i ⊔ perm g (A' i), inferInstance, inferInstance, ?_, ?_⟩
  · filter_upwards [e, e'] with i e e'
    rw [← sys_mul_of_disjoint d (On.inl (n i)) (On.inr (a i)) (by sites [n' i]) (by sites [a' i]), sys_perm, e, e', Pi.mul_apply]
  rw [ultralimit_inf, ultralimit_sup, ← sys_mul_of_disjoint d, ultralimit_perm, ultralimit_perm, sys_perm, ← l, ← l', Sys.map_mul _ U.V.le x x']
  all_goals exact on_ultralimit (.of_forall fun i => by sites [n i, a i, n' i, a' i])

theorem old (τ : Terms S f T U) {ι : Type} [Finite ι] {Y : (Fun E).Sub ι} (y : S.V.field Y) : τ.toPartialFieldEmb (Fun.map (.ulim 𝒰 f) Y) = ulim 𝒰 fun i => Fun.map (f i) Y :=
  τ.map (.refl S) (fun _ => rfl) y

theorem isLim_toChange_sys_of_over (τ : Terms S f T U) {P : Sys (Fun E)} (o : P.Over S.V.const S.V.field) : τ.IsLim (τ.limit.toChange.sys P) fun i => (τ.term i).toChange.sys P :=
  ⟨Change.over_sys _ o, .of_forall fun _ => Change.over_sys _ o, fun i => Fun.map (f i) P.source, fun i => Fun.map (f i) P.kernel, inferInstance, inferInstance,
    by simp [Sys.map, IsChange.toChange_apply], (Sys.map_sys _ (τ.limit.toChange.field (S.V.le o.source)) (τ.limit.toChange.field o.kernel)).trans
      (by simp [IsChange.toChange_apply, τ.old (S.V.le o.source), τ.old o.kernel])⟩

theorem tendsto_rawHull (τ : Terms S f T U) {ι : Type} [Finite ι] {n a} {N A : ∀ i, (Fun (K i)).Sub ι} [HasLim N] [HasLim A] (x : U.V.field n) (y : U.V.field a)
    (e : τ.toPartialFieldEmb n = ulim 𝒰 N) (e' : τ.toPartialFieldEmb a = ulim 𝒰 A) (c : ∀ᶠ i in 𝒰, (T i).V.const (N i)) (l : 0 ≤ Λ) :
    Tendsto (fun i => rawHull (T i).V.const Λ (N i) (A i)) 𝒰 (𝓝 (rawHull U.V.const Λ n a)) := by
  have m (C : (FieldUltraproduct 𝒰 K).Sub ι) : U.V.const (Fun.const _ C) := U.const_eq ▸ SitedFieldEmbedding.range_self ..
  have t (C : ∀ i, (K i).Sub ι) [HasLim C] : Tendsto (fun i => exc (N i) (Fun.const _ (C i)) + Λ * exc (Fun.const _ (C i)) (A i)) 𝒰
      (𝓝 (exc n (Fun.const _ (ulim 𝒰 C)) + Λ * exc (Fun.const _ (ulim 𝒰 C)) a)) := by
    rw [← τ.exc_apply_apply x (U.V.le (m _)), ← τ.exc_apply_apply (U.V.le (m _)) y, τ.const, e, e']
    exact (tendsto_exc_ultralimit ..).add ((tendsto_exc_ultralimit ..).const_mul Λ)
  refine tendsto_order.2 ⟨fun b h => ?_, fun b h => ?_⟩
  · have min (i) : ∃ C : (K i).Sub ι, (∀ R, On R (N i) → On R (A i) → On R C) ∧ ((T i).V.const (N i) → IsMinimiser (T i).V.const Λ (N i) (A i) (Fun.const _ C)) := by
      by_cases c : (T i).V.const (N i)
      · obtain ⟨C, e⟩ := (SitedFieldEmbedding.range_apply _).1 ((T i).const_eq.le (isMinimiser c l (A i)).mem)
        exact ⟨C, fun _ n a => (Fun.const _).on_iff.1 (e ▸ on_minimiser l n a), fun _ => e ▸ isMinimiser c l _⟩
      · exact ⟨⊤, by simp [c]⟩
    choose C o k using min
    obtain ⟨_, c₁, n⟩ := HasLim.exists_on N
    obtain ⟨_, c₂, a⟩ := HasLim.exists_on A
    have : HasLim C := .of_on (c₁.union c₂) fun i => o i _ (On.inl (n i)) (On.inr (a i))
    filter_upwards [(t C).eventually_const_lt (h.trans_le (rawHull_le l (m _))), c] with i h c using (k i c).eq ▸ h
  have : Nonempty {C : (Fun (FieldUltraproduct 𝒰 K)).Sub ι // U.V.const C} := ⟨_, m ⊤⟩
  obtain ⟨⟨C, k⟩, h⟩ := exists_lt_of_ciInf_lt h
  obtain ⟨C, rfl⟩ := (SitedFieldEmbedding.range_apply _).1 (U.const_eq.le k)
  obtain ⟨C, _, rfl⟩ := exists_ultralimit_eq C
  exact ((t C).eventually_lt_const h).mono fun i => (rawHull_le l ((T i).const_eq ▸ SitedFieldEmbedding.range_self ..)).trans_lt

theorem IsLim.tendsto (h : τ.IsLim X Y) (l : 0 ≤ Λ) : Tendsto (fun i => (Y i).size / (Y i).rank) 𝒰 (𝓝 (X.size / X.rank)) ∧
    Tendsto (fun i => (Y i).hull (T i).V.const Λ) 𝒰 (𝓝 (X.hull U.V.const Λ)) := by
  obtain ⟨x, y, N, A, _, _, e, m⟩ := h
  have r : Tendsto (fun i => (Y i).rank) 𝒰 (𝓝 X.rank) := by
    rw [← Sys.rank_map τ.toPartialFieldEmb U.V.le x, m, Sys.rank_sys]; exact (tendsto_exc_ultralimit ..).congr' (e.mono fun _ e => by simp [← e])
  refine ⟨.div ?_ r x.pos.ne', .div ?_ r x.pos.ne'⟩
  · rw [← Sys.size_map τ.toPPoint U.V.le x, m, Sys.size_sys]; exact (tendsto_rk_ultralimit ..).congr' (e.mono fun _ e => by simp [← e])
  obtain ⟨g, n, a⟩ := sys_eq_iff.1 m
  rw [← unnormalisedHull_perm g]
  exact (τ.tendsto_rawHull (U.V.field.perm_mem g (U.V.le x.source)) (U.V.field.perm_mem g x.kernel) ((τ.map_perm g (U.V.le x.source)).trans n)
    ((τ.map_perm g x.kernel).trans a) ((e.and y).mono fun _ h => (Sys.over_sys.1 (h.1 ▸ h.2)).1) l).congr' (e.mono fun _ e => (Sys.raw_sys_eq_unnormalisedHull ..).symm.trans (by rw [e]; rfl))

theorem IsLim.tendsto_hull {a} (h : τ.IsLim X Y) (p : ∀ i, 0 < a i) (l : 0 ≤ Λ) : Tendsto (fun i => (T i).V.hull (Y i) a Λ) 𝒰 (𝓝 (U.V.hull X a Λ)) :=
  τ.limit.toChange.tendsto_hull (fun i => (τ.term i).toChange) h.1
    ((h.2.1.and ((h.tendsto l).1.eventually_le_const (lt_add_one _))).mono fun _ h => ⟨h.1, (div_le_iff₀ h.1.pos).1 h.2⟩)
    (fun _ o _ l => (((τ.isLim_toChange_sys_of_over o).mul h).tendsto l).2) p l

theorem AreTermsOf.below (h : τ.AreTermsOf X Y) : U.Below X 𝒰 T Y := ⟨h.1, h.2.1, fun p l => le_of_tendsto (h.isLim.tendsto_hull p l)⟩

theorem AreTermsOf.mul (h : τ.AreTermsOf X Y) (h' : τ.AreTermsOf X' Y') : τ.AreTermsOf (X * X') (Y * Y') := ⟨h.1.mul h'.1, (h.2.1.and h'.2.1).mono fun _ h => h.1.mul h.2, (h.isLim.mul h'.isLim).2.2⟩

theorem areTermsOf_of_fixed (τ : Terms S f T U) {P} (p : S.Fixed P) : τ.AreTermsOf (Fun.sys (SitedFieldEmbedding.ulim 𝒰 f).toPoint P) fun i => Fun.sys (f i).toPoint P := by
  have h := τ.isLim_toChange_sys_of_over p.isOver
  simp only [IsChange.toChange_sys] at h
  exact ⟨h.1, .of_forall fun i => (τ.term i).fixed p, h.2.2⟩

def pairs (τ : Terms S f T U) : Submonoid (Sys (Fun (FieldUltraproduct 𝒰 K)) × ∀ i, Sys (Fun (K i))) :=
  ⟨⟨{p | τ.AreTermsOf p.1 p.2}, AreTermsOf.mul⟩, by simpa using! τ.areTermsOf_of_fixed .one⟩

end Terms

theorem Terms.AreTermsOf.degrees_le {τ : Terms S f T U} {X Y a} (h : τ.AreTermsOf X Y) (l : Tendsto (fun i => ((T i).cls (Y i)).1) 𝒰 (𝓝 a)) :
    U.Fixed X ∧ (U.cls X).1 ≤ a := h.below.degrees_le_lim l

theorem Terms.sq_le (τ : Terms S f T U) {α : Type} [Fintype α] {X : α → _} {Y : α → _} {c : α → ℝ} {a b : Fin 2 → ℝ} {v : ℝ} (h : ∀ j, τ.AreTermsOf (X j) (Y j))
    (c0 : 0 ≤ c) (a0 : 0 ≤ a) (bdd : ∀ j, ∀ᶠ i in 𝒰, ((T i).cls (Y j i)).1 ≤ b)
    (l : ∀ᶠ i in 𝒰, letI ξ : (T i).SystemClass₂ := (a, 0) + ∑ j, c j • (T i).cls (Y j i); dot ξ ξ ≤ v) :
    letI ξ : U.SystemClass₂ := (a, 0) + ∑ j, c j • U.cls (X j); dot ξ ξ ≤ v := Below.sum_sq_le τ.pairs (fun _ => AreTermsOf.below) h c0 a0 bdd l

end RankTwoForms.Surf
