import Gln.GaussianModel.SteinbergForms.Definite.Traces.ParahoricLevels
import Gln.GaussianModel.SteinbergForms.Definite.Traces.Garland

noncomputable section
namespace SteinbergForms.Definite.Traces
open Unitary.Building (periods mean mean_apply step step_mem step_mem_periods periods_mean le_periods sum_option_zmod_const single_mem next IsModule)
open Minors (faceStabiliser faceStabiliser_anti)
open MeasureTheory Finset Module
set_option maxSynthPendingDepth 3

variable [Datum] {U : Wide} {e : LeafGroup → ℝ} (t : IsTest U e)

theorem euler_of_hecke {N : Type} [AddCommGroup N] [Module ℝ N] (P : Fin 2 × Fin n → End ℝ N) (hecke : ∀ i, Unitary.IsHecke ℓ fun k => P (i, k))
    (comm : ∀ r s, r.1 ≠ s.1 → Commute (P r) (P s)) {B} (inner : Unitary.Building.IsInner P B) (definite : ∀ x, B x x = 0 → x = 0) :
    ∑ J : Finset _, (-1 : ℝ) ^ #J * finrank ℝ ↥(J.inf fun s => (P s).range) = finrank ℝ ↥(⨅ s, (P s).ker) := by
  have := (hecke 0).finite
  let c (r s : Fin 2 × Fin n) : ℝ := (if s = next r then 12 / 25 else 0) + if s = (r.1, r.2 - 1) then 12 / 25 else 0
  have nonneg (r s) : 0 ≤ c r s := by positivity
  refine euler_of_form (c := c) P (fun s x => congr($((hecke s.1).idem s.2) x)) B inner.symm inner.nonneg definite inner.adjoint nonneg
    (fun _ => by simp only [c, sum_add_distrib, sum_ite_eq', mem_univ]; norm_num) fun r s => ?_
  have two : (2 : ℝ) ≤ ℓ := mod_cast (Fact.out : Nat.Prime ℓ).two_le
  have le (r) : (ℓ : ℝ) / (ℓ + 1) ^ 2 ≤ c r (next r) * c (next r) r := by
    refine le_trans (b := 12 / 25 * (12 / 25)) ((div_le_iff₀ (by positivity)).2 (by nlinarith)) (mul_le_mul ?_ ?_ (by norm_num) (nonneg ..))
    exacts [le_add_of_le_of_nonneg (by simp) (by positivity), le_add_of_nonneg_of_le (by positivity) (by simp)]
  have braid (r x) : P r (P (next r) (P r x)) - ((ℓ : ℝ) / (ℓ + 1) ^ 2) • P r x = P (next r) (P r (P (next r) x)) - ((ℓ : ℝ) / (ℓ + 1) ^ 2) • P (next r) x := by
    rw [sub_eq_sub_iff_sub_eq_sub, ← smul_sub, div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ (by positivity)]
    exact congr($((hecke r.1).braid r.2) x)
  have mem (s x y) (k : ℝ) : P s x - k • P s y ∈ (P s).range := ⟨x - k • y, by simp⟩
  obtain rfl | a := eq_or_ne s (next r)
  · exact ⟨_, le r, fun x => by rw [braid]; apply mem⟩
  obtain rfl | b := eq_or_ne r (next s)
  · exact ⟨_, (le s).trans (mul_comm ..).le, fun x => by rw [← braid]; apply mem⟩
  have k : Commute (P s) (P r) := by
    obtain ⟨i, r⟩ := r; obtain ⟨j, s⟩ := s
    obtain rfl | z := eq_or_ne j i
    exacts [(hecke j).comm (by simpa using a) (by simpa using b), comm _ _ z]
  exact ⟨0, mul_nonneg (nonneg ..) (nonneg ..), fun x => by rw [zero_smul, sub_zero]; exact ⟨_, congr($k.eq (P r x))⟩⟩

def average (s : Fin 2 × Fin n) (φ : forms Γ.diag) : forms Γ.diag := (ℓ + 1 : ℝ)⁻¹ • ∑ k, move (1, step s k) φ

theorem rooms_average (s φ) : rooms (average s φ) = mean s (rooms φ) := by ext x g; simp [rooms, average, mean_apply, -Fintype.sum_option]

theorem smooth_average {φ} (p : rooms φ ∈ fixed (faceStabiliser .univ)) (s) :
    rooms (average s φ) ∈ fixed (faceStabiliser .univ) ∧ rooms (smooth t (average s φ)) = mean s (rooms (smooth t φ)) := by
  have q : rooms (average s φ) ∈ fixed (faceStabiliser .univ) := rooms_average s φ ▸ (faceStabiliser_anti (Set.subset_univ _)).trans (periods_mean p s)
  refine ⟨q, .trans (congrArg rooms ?_) (rooms_average ..)⟩
  ext x
  rw [smooth_eq t q]
  simp only [average, Submodule.coe_smul, Submodule.coe_sum, Pi.smul_apply, Finset.sum_apply, mul_smul_comm, integral_smul, mul_sum]
  rw [integral_finsetSum]
  · simp only [move_apply, smooth_eq t p, mul_assoc, Prod.mk_mul_mk, one_mul, mul_one]
  exact fun k _ => (bounded φ).elim fun _ c => (G.measurePreserving_toGc.integrable_comp_of_integrable t.isFinite.integrable).mul_bdd
    ((move _ φ).2.1.comp ((Continuous.prodMk_left 1).const_mul x)).aestronglyMeasurable (.of_forall fun _ => c _)

theorem isModule : IsModule (space t) := ⟨fun _ h => space_le t h, by rintro s _ ⟨φ, p, rfl⟩; exact ⟨_, smooth_average t p s⟩⟩

theorem dot_mean (s φ ψ) : dot _ (form t ((isModule t).op s φ)) (form t ψ) = dot _ (form t φ) (form t ((isModule t).op s ψ)) := by
  have k (φ ψ) : dot _ (form t ((isModule t).op s φ)) (form t ((isModule t).op s ψ)) = dot _ (form t φ) (form t ((isModule t).op s ψ)) := by
    have a : form t ((isModule t).op s φ) = average s (form t φ) := Subtype.ext (funext fun x => (congrFun₂ (rooms_average s (form t φ)) x.2 x.1).symm)
    have b (k) : move (1, step s k)⁻¹ (form t ((isModule t).op s ψ)) = form t ((isModule t).op s ψ) := Subtype.ext <| funext fun x =>
      show mean s ψ.1 (x.2 * (step s k)⁻¹) (x.1 * 1⁻¹) = mean s ψ.1 x.2 x.1 by rw [inv_mem (step_mem_periods (space_le t ψ.2) s k) x.2, inv_one, mul_one]
    simp only [a, average, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, dot_move, b, sum_option_zmod_const]
    exact inv_smul_smul₀ (by positivity) _
  rw [dot_comm, ← k, dot_comm, k]

variable (zero : ∫ u, e u = 0)
include zero

theorem free (i) (φ) (h : ∀ k, (isModule t).op (i, k) φ = φ) : φ = 0 := by
  have le := le_periods (S := {s | s.1 ≠ i}) (space_le t φ.2) fun (_, k) e => by cases not_not.1 e; exact congrArg Subtype.val (h k)
  have eq (x : LocalSL) : φ.1 (fun _ => x (i + 1)) = φ.1 x := by
    refine .trans (congrArg _ (funext fun j => ?_)) (le (single_mem (j := i) (x := (x i)⁻¹ * x (i + 1)) (by simp)) x)
    obtain rfl | rfl : j = i ∨ j = i + 1 := by omega
    all_goals simp
  have k := (Γ.denseRange_toG_toSL (i + 1)).equalizer (g := fun x => (form t φ).1 (x.1, fun _ => x.2)) ((form t φ).2.1.comp (by fun_prop))
    (continuous_const (y := (form t φ).1 1)) (funext fun γ => (congrFun (eq (Γ.toSL γ)) _).trans (by rw [← (form t φ).2.2 γ 1, mul_one]; rfl))
  obtain ⟨c, k⟩ : ∃ c, ∀ x, (form t φ).1 x = c := ⟨_, fun x => (congrFun (eq x.2) x.1).symm.trans (congrFun k (x.1, _))⟩
  refine smooth_eq_zero t (Subtype.ext (funext fun x => ?_))
  simp only [smooth_eq t (φ := form t φ) (space_le t φ.2), k, integral_mul_const]
  exact mul_eq_zero_of_left ((integral_map G.continuous_toGc.aemeasurable t.continuous.aestronglyMeasurable).symm.trans zero) _

theorem euler : ∑ J : Finset (Fin 2 × Fin n), (-1 : ℝ) ^ #J * finrank ℝ ↥(J.inf fun s => ((isModule t).op (s.1, s.2 - 1)).range) =
    finrank ℝ ↥(⨅ s : Fin 2 × Fin n, ((isModule t).op (s.1, s.2 - 1)).ker) := by
  let B := (dot Γ.diag).compl₁₂ (form t) (form t)
  have pos (x) : 0 ≤ B x x := integral_nonneg fun _ => mul_self_nonneg _
  have definite (x) (h : B x x = 0) : x = 0 := form_eq_zero t (eq_zero_of_dot h)
  have hecke (i) := (isModule t).isHecke (j := i) (fun x z => ⟨B, ⟨fun _ _ => dot_comm .., pos, fun _ => dot_mean t _⟩, mt (definite x) z⟩) (free t zero i)
  exact euler_of_hecke (fun s => (isModule t).op (s.1, s.2 - 1)) hecke (fun _ _ z => (isModule t).op_comm fun _ _ => Pi.mulSingle_commute z ..) (B := B)
    ⟨fun _ _ => dot_comm .., pos, fun _ => dot_mean t _⟩ definite

theorem steinberg_le : (finrank ℝ (steinberg e) : ℝ) ≤ ∑ S ∈ faces 0, (finrank ℝ (invariants t S) : ℝ) - ∑ S ∈ faces 1, (finrank ℝ (invariants t S) : ℝ) := by
  refine le_trans (Nat.cast_le.2 ?_) ((euler t zero).symm.trans ?_).le
  · refine (Submodule.finrank_mono (Submodule.span_le.2 ?_)).trans (Submodule.finrank_map_le ((forms Γ.diag).subtype ∘ₗ form t) _)
    rintro _ ⟨φ, h, rfl⟩
    lift φ to forms Γ.diag using ⟨h.continuous, h.periodic⟩
    have p : rooms φ ∈ fixed (faceStabiliser .univ) := fun k z x => funext fun g => h.level g z x
    refine ⟨⟨_, φ, p, rfl⟩, (Submodule.mem_iInf _).2 fun s => Subtype.ext ?_, funext (smooth_eq t p)⟩
    have z (s) : average s φ = 0 := Subtype.ext <| funext fun x => (congrFun₂ (rooms_average s φ) x.2 x.1).trans <|
      (Unitary.Building.map_mean (.proj x.1) s (rooms φ) x.2).symm.trans (congrFun (h.mean_eq x.1 s) x.2)
    exact (smooth_average t p _).2.symm.trans (by simp [z])
  let J (S : Fin 2 → Finset (Fin n)) : Finset (Fin 2 × Fin n) := {s | s.2 ∉ S s.1}
  have fix {S φ} (h : φ ∈ invariants t S) (s) (z : s.2 + 1 ∉ S s.1) : (isModule t).op s φ = φ := Subtype.ext <| funext fun x => by
    rw [IsModule.op_val, mean_apply, sum_congr rfl (f := fun k => φ.1 (x * step s k)) (g := fun _ => φ.1 x) fun k _ => h (step_mem z k) x, sum_option_zmod_const, inv_smul_smul₀ (by positivity)]
  have eq (S) : ((J S).inf fun s => ((isModule t).op (s.1, s.2 - 1)).range) = invariants t S := Submodule.ext fun φ => Submodule.mem_finsetInf.trans
    ⟨fun h => le_periods (space_le t φ.2) fun s z => by
      obtain ⟨ψ, rfl⟩ := h (next s) (mem_filter.2 ⟨mem_univ _, z⟩)
      simpa using congrArg Subtype.val ((isModule t).op_op s ψ), fun h s z => ⟨φ, fix h _ (by simpa [J] using z)⟩⟩
  simp only [faces, sum_filter, ← sum_sub_distrib]
  refine (Fintype.sum_bijective J (Function.bijective_iff_has_inverse.2 ⟨fun J i => {k | (i, k) ∉ J}, fun _ => by simp [J], fun _ => by simp [J]⟩) _ _ fun S => ?_).symm
  rw [eq]
  by_cases! ne : ∀ i, (S i).Nonempty
  · have c : #(J S) + ∑ i, #(S i) = 2 * n := by
      rw [card_filter, Fintype.sum_prod_type, ← sum_add_distrib, sum_congr rfl (g := fun _ => n), sum_const]; · rfl
      exact fun i _ => by rw [← card_filter]; simpa [filter_not, compl_eq_univ_sdiff] using card_compl_add_card (S i)
    rw [neg_one_pow_eq_pow_mod_two, show #(J S) % 2 = (∑ i, #(S i)) % 2 by omega]
    obtain h | h := Nat.mod_two_eq_zero_or_one (∑ i, #(S i)) <;> simp only [h, ne] <;> simp
  obtain ⟨i, z⟩ := ne
  rw [(invariants t S).eq_bot_iff.2 fun φ h => free t zero i φ fun k => fix h _ (by simp [z])]; simp

end SteinbergForms.Definite.Traces
