import Gln.GaussianModel.RankTwo.BaseChange.Main
import Gln.GaussianModel.RankTwo.GenericSurface.Basic
import Gln.GaussianModel.RankTwo.TameSystems.Limit.UniformlyTameTerms
import Mathlib.Analysis.Normed.Module.WeakDual

noncomputable section
namespace RankTwoForms.Hybrid.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass Surf Filter Topology
open scoped RealInnerProductSpace
variable {k k' : Lin} [Tensor k] [Tensor k'] [Complete k] [Complete k'] {S : Surf k} {T : Surf k'} {f : SitedFieldEmbedding k k'} {I : Type}

theorem mem_of_fixed (M : Submodule ℝ S.SystemClass₂) (c : IsClosed (M : Set S.SystemClass₂)) (h : ∀ X, S.Fixed X → S.cls X ∈ M) (α) : α ∈ M := by
  have nef {α} (n : Nef α) : α ∈ M := n.induction c h
  have fst (a : Fin 2 → ℝ) : (a, 0) ∈ M := by simpa using sub_mem (nef (S.nef_rulings (posPart_nonneg a))) (nef (S.nef_rulings (negPart_nonneg a)))
  have snd (D) : (0, D) ∈ M := by
    induction D using Prim.induction with
    | closed => exact c.preimage (.prodMk_right 0)
    | of X => convert sub_mem (nef (nef_cls X)) (fst (S.cls X).1) using 1; ext <;> simp
    | add D E a b => simpa using add_mem a b
    | smul t D a => simpa using M.smul_mem t a
  simpa using add_mem (fst α.1) (snd α.2)

theorem eq_of_fixed (φ ψ : S.SystemClass₂ →L[ℝ] ℝ) (h : ∀ X, S.Fixed X → φ (S.cls X) = ψ (S.cls X)) (α) : φ α = ψ α :=
  mem_of_fixed (φ.toLinearMap.eqLocus ψ) (isClosed_eq φ.continuous ψ.continuous) h α

theorem dot_of_fixed (h : S.IsChange T f) {β q} (e : ∀ X, S.Fixed X → dot (h.cl (S.cls X)) β = dot (S.cls X) q) (α) : dot (h.cl α) β = dot α q := by
  simpa [dot_comm β, dot_comm q] using eq_of_fixed (dotL β ∘L h.cl) (dotL q) (by simpa [dot_comm β, dot_comm q]) α

@[simp] theorem cl_refl (h : S.IsChange S (.id k)) (α) : h.cl α = α := Prod.ext rfl (h.prim_id _)

theorem ext_fixed {α β : S.SystemClass₂} (h : ∀ X, S.Fixed X → dot (S.cls X) α = dot (S.cls X) β) : α = β := by
  have e (γ) : dot γ α = dot γ β := by simpa using dot_of_fixed (.refl S) (β := α) (q := β) (by simpa) γ
  exact ext_dot (funext (Fin.forall_fin_two.2 ⟨by simpa using e (![0, 1], 0), by simpa using e (![1, 0], 0)⟩)) fun _ => e _

theorem exists_adjoint (h : S.IsChange T f) (γ) : ∃ δ, ∀ β, dot γ (h.cl β) = dot δ β :=
  ⟨(γ.1, h.prim.toContinuousLinearMap.adjoint γ.2), by simp [dot, ContinuousLinearMap.adjoint_inner_left]⟩

theorem exists_weak {𝒰 : Ultrafilter I} {β : I → S.SystemClass₂} {d} (n : ∀ i, Nef (β i)) (t : Tendsto (fun i => (β i).1) 𝒰 (𝓝 d)) :
    ∃ q, Nef q ∧ q.1 = d ∧ ∀ γ, Tendsto (fun i => dot γ (β i)) 𝒰 (𝓝 (dot γ q)) := by
  obtain ⟨L, -, l⟩ := (WeakDual.isCompact_closedBall (𝕜 := ℝ) (0 : StrongDual ℝ S.Prim) (d 0 + d 1 + 1)).ultrafilter_le_nhds'
    (𝒰.map fun i => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ _ (β i).2)) <| Ultrafilter.mem_map.2 <|
      (((t.apply_nhds 0).add (t.apply_nhds 1)).eventually_le_const (lt_add_one _)).mono fun i h => by
        exact mem_closedBall_zero_iff.2 (((InnerProductSpace.toDual ℝ _).norm_map (β i).2).trans_le ((norm_snd_le _).trans ((n i).norm_le.trans h)))
  obtain ⟨D, e⟩ := (InnerProductSpace.toDual ℝ S.Prim).surjective (WeakDual.toStrongDual L)
  have all (φ : S.SystemClass₂ →L[ℝ] ℝ) : Tendsto (fun i => φ (β i)) 𝒰 (𝓝 (φ (d, D))) := by
    obtain ⟨E, h⟩ := (InnerProductSpace.toDual ℝ S.Prim).surjective (φ ∘L .inr ..)
    have s (α : S.SystemClass₂) : φ (α.1, 0) + ⟪α.2, E⟫ = φ α := by
      rw [real_inner_comm, show ⟪E, α.2⟫ = φ (0, α.2) from congr($h α.2), ← map_add, Prod.fst_add_snd]
    rw [← s, show ⟪D, E⟫ = L E from congr($e E)]
    exact (((φ.continuous.tendsto _).comp (t.prodMk_nhds tendsto_const_nhds)).add (((WeakDual.eval_continuous E).tendsto L).comp l)).congr fun i => s (β i)
  refine ⟨(d, D), by_contra fun h => ?_, rfl, fun γ => all (dotL γ)⟩
  obtain ⟨φ, c, a, b⟩ := geometric_hahn_banach_closed_point convex_nef isClosed_nef h
  exact b.not_ge (le_of_tendsto' (all φ) fun i => (a _ (n i)).le)

omit [Complete k] [Complete k'] in
theorem sys_toPoint (f : SitedFieldEmbedding k k') (X) : Fun.sys f.toPoint X = (Fun.map f).sysMap X := congrArg₂ sys (Fun.point_toPoint ..) (Fun.point_toPoint ..)

omit [Complete k] in
theorem sysMap_id {𝒰 : Ultrafilter I} (X) : ((SitedFieldEmbedding.id k).upow 𝒰).sysMap X = X := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨N, _, rfl⟩ := exists_ultralimit_eq N
  obtain ⟨A, _, rfl⟩ := exists_ultralimit_eq A
  simp

theorem fixed_map (h : S.IsChange T f) {X} (x : S.Fixed X) : T.Fixed ((Fun.map f).sysMap X) := sys_toPoint f X ▸ h.fixed x

theorem cls_map (h : S.IsChange T f) {X} (x : S.Fixed X) : T.cls ((Fun.map f).sysMap X) = h.cl (S.cls X) := by rw [h.cl_cls x, sys_toPoint]

variable (I) in
structure Units where
  𝒰 : Ultrafilter I
  [unbounded : Unbounded (𝒰 : Filter I)]
  w : I → ℝ
  pos (i) : 0 < w i

attribute [instance] Units.unbounded

namespace Units
variable (U : Units I)

abbrev fam (S : Surf k) : Varieties (fun _ : I => Fun k) (Fin 2) := ⟨U.𝒰, fun _ => S.V, U.w, U.pos⟩

structure Tends (Y : I → Sys (Fun k)) (α : S.SystemClass₂) : Prop where
  converges : (U.fam S).Converges Y
  tendsto : Tendsto (fun i => (U.w i)⁻¹ • S.cls (Y i)) U.𝒰 (𝓝 α)

variable {U} {X Y : I → Sys (Fun k)} {α : S.SystemClass₂}

theorem tendsto_fst (x : (U.fam S).Converges X) : Tendsto (fun i => ((U.w i)⁻¹ • S.cls (X i)).1) U.𝒰 (𝓝 ((U.fam S).deg X)) :=
  tendsto_pi_nhds.2 fun i => (x.tendsto i).congr' (x.term.mono fun n h => by simp [Fixed.cls_fst h, div_eq_inv_mul])

theorem Tends.deg (y : U.Tends Y α) : (U.fam S).deg Y = α.1 := tendsto_nhds_unique (tendsto_fst y.converges) y.tendsto.fst_nhds

theorem tends_of_deg (y : (U.fam S).Rational Y) (d : (U.fam S).deg Y = α.1) (x : ∀ i, S.Fixed (Y i)) (t : Tendsto (fun i => (U.w i)⁻¹ • S.cls (Y i)) U.𝒰 (𝓝 α)) : U.Tends Y α :=
  ⟨⟨y, .of_forall x, fun i => d ▸ (t.fst_nhds.apply_nhds i).congr fun n => by simp [(x n).cls_fst, div_eq_inv_mul]⟩, t⟩

theorem Tends.tendsto_dot (y : U.Tends Y α) (x : (U.fam S).Converges X) :
    Tendsto (fun i => dot α ((U.w i)⁻¹ • S.cls (X i))) U.𝒰 (𝓝 ((U.fam S).inter ((U.fam S).cls Y * (U.fam S).cls X))) := by
  have t := tendsto_fst x
  have z : Tendsto (fun i => dot ((U.w i)⁻¹ • S.cls (Y i) - α) ((U.w i)⁻¹ • S.cls (X i))) U.𝒰 (𝓝 0) := by
    have := ((tendsto_iff_norm_sub_tendsto_zero.1 y.tendsto).mul ((t.apply_nhds 0).add (t.apply_nhds 1))).const_mul 4
    rw [zero_mul, mul_zero] at this
    refine squeeze_zero_norm (fun i => (abs_dot_le ..).trans ?_) this
    gcongr; exact ((nef_cls _).smul (inv_pos.2 (U.pos i)).le).norm_le
  convert (y.converges.tendsto_dot x).sub z using 2
  · simp only [Varieties.dot_apply, ← dot_cls, dot_sub_left, dot_smul_left, dot_smul_right]; ring
  · rw [sub_zero, Varieties.dot_apply]

theorem rational_map (h : S.IsChange T f) (x : (U.fam S).Rational X) :
    (U.fam T).Rational (fun i => (Fun.map f).sysMap (X i)) ∧ (U.fam T).deg (fun i => (Fun.map f).sysMap (X i)) = (U.fam S).deg X := by
  let e : Changes (U.fam S) (U.fam T) := { term _ := h.toChange }
  rw [← show e.sys X = fun i => (Fun.map f).sysMap (X i) from funext fun i => (h.toChange_sys _).trans (sys_toPoint ..)]
  exact ⟨e.rational x, e.deg x.over⟩

theorem exists_limit (x : (U.fam S).Rational X) : ∃ q, Nef q ∧ q.1 = (U.fam S).deg X ∧ ∀ {k' : Lin} [Tensor k'] [Complete k'] {T : Surf k'} {f Y} {α : T.SystemClass₂} (h : S.IsChange T f),
    U.Tends Y α → (U.fam T).inter ((U.fam T).cls Y * (U.fam T).cls fun i => (Fun.map f).sysMap (X i)) = dot α (h.cl q) := by
  choose N A e using fun i => (X i).exists_rep
  obtain rfl := funext e
  obtain ⟨B, l, t, c⟩ := x.exists_converges
  obtain ⟨q, n, d, w⟩ := exists_weak (fun i => (nef_cls _).smul (inv_pos.2 (U.pos i)).le) (tendsto_fst c)
  have ⟨_, lo, hi⟩ := Varieties.Limit.tendsto_share x.over (.of_forall l) t
  refine ⟨q, n, d.trans (funext fun i => (hi.deg_le c.rational.over x i).antisymm (lo.deg_le x.over c.rational i)), fun {k' _ _ T f Y α} h y => ?_⟩
  have ⟨r, s⟩ := rational_map h c.rational
  have r' := (rational_map h x).1
  obtain ⟨δ, a⟩ := exists_adjoint h α
  have m := y.tendsto_dot ⟨r, c.term.mono fun _ => fixed_map h, fun i => s ▸ (c.tendsto i).congr' (c.term.mono fun n z => by
    simp only [← Fixed.cls_fst z, ← (fixed_map h z).cls_fst, cls_map h z, IsChange.cl_fst])⟩
  rw [a, tendsto_nhds_unique_of_eventuallyEq (w δ) m (c.term.mono fun n z => by simp only [cls_map h z, dot_smul_right, a])]
  simp only [SitedFieldEmbedding.sysMap_sys] at r r' ⊢
  have ⟨_, lo, hi⟩ := Varieties.Limit.tendsto_share (B := fun i => Fun.map f (B i)) r'.over (.of_forall fun i => by simpa using l i)
    (by simpa only [← Hom.map_inf, Emb.dist_eq, Emb.excess_hom_eq] using t)
  rw [(lo.cls_le r'.over r).antisymm (hi.cls_le r.over r')]

end Units

theorem exists_linear {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι} (c : Sys (Fun k) → 𝓕.Chow)
    (h : ∀ X, 𝓕.Rational X → ∃ q, ∀ Y, S.Fixed Y → 𝓕.inter (c Y * 𝓕.cls X) = dot (S.cls Y) q) :
    ∃ π : 𝓕.Cl →ₗ[ℝ] S.SystemClass₂, ∀ (ξ : 𝓕.Cl) Y, S.Fixed Y → 𝓕.inter (c Y * ξ) = dot (S.cls Y) (π ξ) := by
  have (ξ : 𝓕.Cl) : ∃ q, ∀ Y, S.Fixed Y → 𝓕.inter (c Y * ξ) = dot (S.cls Y) q := by
    induction ξ using Varieties.Cl.induction with
    | zero => exact ⟨0, by simp⟩
    | of X x t => obtain ⟨q, h⟩ := h X x; exact ⟨t • q, fun Y y => by simp [h Y y]⟩
    | add _ _ a b => obtain ⟨⟨q, a⟩, r, b⟩ := And.intro a b; exact ⟨q + r, fun Y y => by simp [mul_add, a Y y, b Y y]⟩
  choose π h using this
  exact ⟨⟨⟨π, fun _ _ => ext_fixed fun Y y => by simp [← h _ Y y, mul_add]⟩, fun _ _ => ext_fixed fun Y y => by simp [← h _ Y y]⟩, h⟩

end RankTwoForms.Hybrid.Fibre
