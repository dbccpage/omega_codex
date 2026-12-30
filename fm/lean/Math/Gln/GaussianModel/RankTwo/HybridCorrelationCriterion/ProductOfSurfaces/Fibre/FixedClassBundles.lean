import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Fibre.WeakLimit
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.LineBundles

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Surf Filter Topology Fibre
variable {k k' : Lin} [Tensor k] [Tensor k'] [Complete k] [Complete k'] {u : ℕ → ℕ} {S : Surf k}

namespace Fibre

abbrev Units.of (u : ℕ → ℕ) : Units ℕ := ⟨hyperfilter ℕ, fun n => 1 * max (u n : ℝ) 1, fun _ => by positivity⟩

theorem cls_term (p : ∀ i, 0 < u i) {X} (x : S.Fixed X) (i) : ((Units.of u).w i)⁻¹ • S.cls (X ^ u i) = S.cls X := by
  simp [cls_pow x, max_eq_left (Nat.one_le_cast (α := ℝ) |>.2 (p i)), (p i).ne']

theorem tends_line (p : ∀ i, 0 < u i) {X} (x : S.Fixed X) : (Units.of u).Tends (fun i => X ^ u i) (S.cls X) :=
  Units.tends_of_deg (rational_line x u) ((deg_line x p).trans (funext x.cls_fst).symm) (fun _ => x.pow _) (tendsto_const_nhds.congr fun i => (cls_term p x i).symm)

theorem exists_limit (p : ∀ i, 0 < u i) {X} (x : (S.V.family.scale u).Rational X) : letI 𝓕 := S.V.family.scale u
    ∃ q, (∀ Y, S.Fixed Y → 𝓕.inter (𝓕.cls (fun i => Y ^ u i) * 𝓕.cls X) = dot (S.cls Y) q) ∧ Nef q ∧ q.1 = 𝓕.deg X ∧
      ∀ {k' : Lin} [Tensor k'] [Complete k'] {T : Surf k'} {f Y} {α : T.SystemClass₂} (h : S.IsChange T f), (Units.of u).Tends Y α → letI 𝓖 := T.V.family.scale u
        𝓖.inter (𝓖.cls Y * 𝓖.cls fun i => (Fun.map f).sysMap (X i)) = dot α (h.cl q) :=
  ((Units.of u).exists_limit x).imp fun q h => ⟨fun Y y => by simpa only [sysMap_id, cl_refl] using! h.2.2 (.refl S) (tends_line p y), h⟩

variable (u S) in
theorem exists_project : letI 𝓕 := S.V.family.scale u; ∃ π : 𝓕.Cl →ₗ[ℝ] S.SystemClass₂, (∀ ξ i, (π ξ).1 i = 𝓕.degree i ξ) ∧
    ((∀ i, 0 < u i) → ∀ (ξ : 𝓕.Cl) Y, S.Fixed Y → 𝓕.inter (𝓕.cls (fun i => Y ^ u i) * ξ) = dot (S.cls Y) (π ξ)) := by
  by_cases p : ∀ i, 0 < u i
  swap; exact ⟨.prod (.pi (S.V.family.scale u).degree) 0, fun _ _ => rfl, (absurd · p)⟩
  obtain ⟨π, h⟩ := exists_linear _ fun X x => (exists_limit (S := S) p x).imp fun _ => And.left
  refine ⟨π, fun ξ i => ?_, fun _ => h⟩
  induction ξ using Varieties.Cl.induction with
  | zero => simp
  | add _ _ a b => simp [a, b]
  | of X x t =>
    obtain ⟨q, e, -, d, -⟩ := exists_limit p x
    simp [ext_fixed fun Y y => (h _ Y y).symm.trans (e Y y), d, Varieties.degree_cls x]

theorem le_tilt_of_even {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X a i Λ} (x : 𝓕.Even X a) (l : a i < Λ) : a i ≤ 𝓕.tilt X i Λ := by
  have t : Tendsto (fun δ => a i - (δ + (2 * a i + δ) * δ)) (𝓝[>] 0) (𝓝 (a i)) := (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto t (mem_of_superset (Ioo_mem_nhdsGT (sub_pos.2 l)) fun δ ⟨p, q⟩ => ?_)
  have l := add_nonneg (x.nonneg i) p.le
  refine le_trans (x.over.le_tilt l ?_) (x.over.tilt_mono i l (by linarith))
  filter_upwards [x.block i p] with n b
  have u := 𝓕.mul_unit_nonneg_for_price (x.nonneg i) n
  exact le_trans (by linarith) (b.le_tilt u (by linarith [b.nonneg]) (by linarith))

end Fibre

variable (u S) in
@[irreducible] def project : (S.V.family.scale u).Cl →ₗ[ℝ] S.SystemClass₂ := (exists_project u S).choose

variable {α β : S.SystemClass₂} {ξ η : (S.V.family.scale u).Cl}

structure IsLine (α : S.SystemClass₂) (ξ : (S.V.family.scale u).Cl) : Prop where
  eq : project u S ξ = α
  inter (η : (S.V.family.scale u).Cl) : (S.V.family.scale u).inter (ξ * η) = dot α (project u S η)

@[simp] theorem project_fst (ξ i) : (project u S ξ).1 i = (S.V.family.scale u).degree i ξ := by unfold project; exact (exists_project u S).choose_spec.1 ξ i

variable (u S) in
def lineBundles : Submodule ℝ (S.SystemClass₂ × (S.V.family.scale u).Cl) where
  carrier := {x | IsLine x.1 x.2}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' a b := ⟨by simp [a.eq, b.eq], by simp [add_mul, a.inter, b.inter]⟩
  smul_mem' t _ a := ⟨by simp [a.eq], by simp [a.inter]⟩

variable (p : ∀ i, 0 < u i)
include p

theorem dot_project {Y} (y : S.Fixed Y) (ξ) : letI 𝓕 := S.V.family.scale u; dot (S.cls Y) (project u S ξ) = 𝓕.inter (𝓕.cls (fun i => Y ^ u i) * ξ) := by
  unfold project; exact ((exists_project u S).choose_spec.2 p ξ Y y).symm

theorem nef_project (n : Varieties.Nef ξ) : Nef (project u S ξ) := by
  obtain ⟨X, x, rfl⟩ := n.exists_cls
  obtain ⟨q, e, n, -⟩ := Fibre.exists_limit p x
  rwa [ext_fixed fun Y y => (dot_project p y _).trans (e Y y)]

theorem project_map {T : Surf k'} {f X} (h : S.IsChange T f) (x : (S.V.family.scale u).Rational X) :
    project u T ((T.V.family.scale u).cls fun i => (Fun.map f).sysMap (X i)) = h.cl (project u S ((S.V.family.scale u).cls X)) := by
  obtain ⟨q, e, -, -, m⟩ := Fibre.exists_limit p x
  rw [ext_fixed fun Y y => (dot_project p y _).trans (e Y y)]
  exact ext_fixed fun Y y => (dot_project p y _).trans (m h (tends_line p y))

theorem isLine_of_tends {Y} (y : (Units.of u).Tends Y α) : IsLine α ((S.V.family.scale u).cls Y) := by
  refine ⟨ext_fixed fun Z z => (dot_project p z _).trans (tendsto_nhds_unique ((tends_line p z).tendsto_dot y.converges) (tendsto_const_nhds.dot y.tendsto)), fun η => ?_⟩
  induction η using Varieties.Cl.induction with
  | zero => simp
  | add _ _ a b => simp [mul_add, a, b]
  | of X x t =>
    obtain ⟨q, e, -, -, m⟩ := Fibre.exists_limit p x
    have := m (.refl S) y
    simp only [sysMap_id, cl_refl] at this
    simp [ext_fixed fun Y y => (dot_project p y _).trans (e Y y), this]

theorem isLine_cls {X} (x : S.Fixed X) : IsLine (S.cls X) ((S.V.family.scale u).cls fun i => X ^ u i) := isLine_of_tends p (tends_line p x)

theorem isLine_ruling (i) : IsLine (Pi.single i 1, 0) ((S.V.family.scale u).ruling i) := by
  have e (η : (S.V.family.scale u).Cl) : (S.V.family.scale u).inter ((S.V.family.scale u).ruling i * η) = dot (Pi.single i 1, 0) (project u S η) := by
    rw [← Varieties.dot_apply, Varieties.dot_ruling]; fin_cases i <;> simp
  exact ⟨ext_fixed fun Y y => by rw [dot_project p y, mul_comm, e, (isLine_cls p y).eq, dot_comm], e⟩

theorem exists_isLine (top : Tendsto u (hyperfilter ℕ) atTop) (n : Nef α) : ∃ X, (S.V.family.scale u).Rational X ∧ IsLine α ((S.V.family.scale u).cls X) := by
  obtain ⟨X, x, t⟩ := n.exists_tendsto
  let 𝓕 := S.V.family.scale u
  have z (i) : 0 ≤ α.1 i + 1 := by linarith [n.fst_nonneg i]
  have this (i : Fin 2) : ∀ᶠ m : ℕ in atTop, ∀ᶠ n in hyperfilter ℕ, ((S.cls (X m)).1 i - 1 / (m + 1)) * 𝓕.unit n ≤ (S.V.height i).tilt (X m ^ u n) ((α.1 i + 1) * 𝓕.unit n) := by
    filter_upwards [(t.fst_nhds.apply_nhds i).eventually_lt_const (lt_add_one _)] with m h
    have e := (Varieties.Rational.converges_pow (k := u) (t := 1) (x m) top (by simp [(p _).ne'])).1
    rw [one_smul, ← funext (x m).cls_fst] at e
    exact e.over.eventually_le_tilt (z i) ((sub_lt_self _ (by positivity)).trans_le (le_tilt_of_even e h))
  obtain ⟨m, big, lo⟩ := (slow_tendsto.and (eventually_all.2 fun i => slow_of_eventually (this i))).exists
  replace t := t.comp big
  have o : 𝓕.Over fun n => X (m n) ^ u n := .of_forall fun _ => ((x _).pow _).isOver
  obtain ⟨r, d, -⟩ := o.rational_of_terms (a := α.1) (.of_forall fun _ => (x _).pow _) fun i c l => ((t.fst_nhds.apply_nhds i).eventually_le_const l).mono fun n h => by
    rw [Function.comp, ← cls_term p (x _) n, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀' ((Units.of u).pos n), ((x _).pow _).cls_fst] at h
    exact h
  refine ⟨_, r, isLine_of_tends p (Units.tends_of_deg r (funext fun i => (d i).antisymm ?_) (fun _ => (x _).pow _) (t.congr fun n => (cls_term p (x _) n).symm))⟩
  refine le_trans ?_ (o.tilt_le_of_nat (r.tilt_le i) (z i))
  rw [← sub_zero (α.1 i)]
  exact le_of_tendsto_of_tendsto ((t.fst_nhds.apply_nhds i).sub (tendsto_one_div_add_atTop_nhds_zero_nat.comp big)) (o.tendsto_tilt i (by simpa using z i))
    ((lo i).mono fun n h => (le_div_iff₀ (𝓕.unit_pos n)).2 (by rw [sub_zero]; exact h))

theorem isLine_of_sq (e : project u S ξ = α) (s : (S.V.family.scale u).inter (ξ * ξ) = dot α α) : IsLine α ξ := by
  refine ⟨e, fun ρ => ?_⟩
  let 𝓕 := S.V.family.scale u
  have m := mem_of_fixed ((lineBundles u S).map (.fst ..)).topologicalClosure isClosed_closure (fun X x => subset_closure ⟨(_, _), isLine_cls p x, rfl⟩) α
  have := closure_minimal (t := {β | (𝓕.inter (ξ * ρ) - dot β (project u S ρ)) ^ 2 ≤ (dot (1, 0) (α - β) ^ 2 - dot (α - β) (α - β)) * ‖ρ‖ ^ 2}) ?_
    (isClosed_le (by fun_prop) (by fun_prop)) m
  · simpa [sub_eq_zero] using this
  rintro _ ⟨⟨β, η⟩, l : IsLine β η, rfl⟩
  have h := pow_le_pow_left₀ (abs_nonneg _) (Varieties.abs_dot_le (ξ - η) ρ) 2
  rw [sq_abs, mul_pow, Varieties.length_sq (ξ - η), Varieties.dot_rulings, Varieties.dot_apply, Varieties.dot_apply] at h
  simp only [← project_fst, Varieties.Cl.coe_sub, sub_mul ξ.toChow, mul_sub, map_sub, mul_comm ξ.toChow η, l.inter, s, e, l.eq] at h
  refine h.trans_eq ?_
  simp [dot_comm α β]; left; ring

end RankTwoForms.Hybrid
