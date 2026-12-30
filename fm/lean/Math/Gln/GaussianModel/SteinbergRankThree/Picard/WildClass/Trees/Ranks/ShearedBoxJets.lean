import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Ranks.SpanningFunctions
import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.NeumannSeries

noncomputable section

namespace SteinbergRankThree.Lam

open Maass Half Function Finset Filter Topology
open scoped NNReal

variable [Datum] {σ : Scale} {ι : Type} [Fintype ι] [DecidableEq ι] {𝕜 : Coef} {φ : ι → (ι → Hs) → Hs} {a : ι → ℕ} {b : ι} {l : List ι}
  {f : (ι → Hs) → Cl} {p : Hs} {t : ι → ℝ}

namespace Shear

variable (s : Sorted φ l) (h : ∀ b, IsFn 𝕜 (φ b))
include s h

open Classical in
theorem Sorted.coef_term (d e : Idx a l) : coef φ d (term φ e) = if d = e then 1 else 0 := by
  induction s with
  | nil => exact (ite_eq_left rfl).symm
  | @cons b l f k _ i =>
    have : slope φ b d.1 (power φ b e.1) = if d.1 = e.1 then 1 else 0 := funext fun z => by
      have := congrFun (jetOf_polyAt (φ b z) (Pi.single e.1 1)) d.1
      unfold polyAt at this
      simpa [slope, power, f z, Pi.single_apply, ite_apply] using this
    rw [coef, term, slope_mul (free_term k _) (isFn_power (h b) _), this]
    by_cases n : d.1 = e.1 <;> simp [n, i, Prod.ext_iff, (isLinear_coef h d.2).zero]

theorem Sorted.linearIndependent : LinearIndependent Cl (term φ : Idx a l → _) := Fintype.linearIndependent_iff.2 fun c e d => by
  obtain ⟨𝕜', m, k⟩ := ((eventually_all.2 fun d => Coef.eventually_mem (c d)).and (eventually_ge_atTop 𝕜)).exists
  have t := isLinear_coef (fun b => (h b).mono k) d
  classical
  simpa [t.sum_smul m (isFn_term fun b => (h b).mono k), s.coef_term h, t.zero] using congrArg (coef φ d) e

end Shear

namespace Rooted

open Shear

variable (F : Rooted ι)

def pin (p : Hs) : ι → (ι → Hs) → Hs := fun b z => if b = F.root then p else z (F.up b)

theorem isFn_pin (k : 𝕜.Has p) (b) : IsFn 𝕜 (F.pin p b) := by unfold pin; split_ifs; exacts [isFn_point k, isFn_apply _]

theorem sorted_pin (p) : Sorted (F.pin p) (F.order ++ [F.root]) := by
  have r (b) := (F.mem_order (b := b)).1
  have s := F.pairwise_order
  generalize F.order = l at *
  induction s with
  | nil => exact .cons (by simp [Free, pin]) (by simp) .nil
  | @cons b _ k _ i =>
    have := F.up_ne (r b (.head _))
    refine .cons ?_ ?_ (i (by grind)) <;> simp only [Free, pin, List.append_eq] <;> grind

def cell (p : Hs) (t : ι → ℝ) (i : σ) : ((ι → Hs) → Cl) → (ι → Hs) → Cl := expand (F.pin p) (fun b => expo (t b) i) (F.order ++ [F.root])

theorem isProjection_cell (m : p ∈ region Hs 0) (o : ∀ b, 0 < t b) : IsProjection (F.cell (σ := σ) p t) (∏ b, t b ^ 2 / 2) := by
  obtain ⟨𝕜, k⟩ := (Coef.eventually_has p).exists
  have h := F.isFn_pin k
  have s := F.sorted_pin p
  have r (R b) (z : ι → Hs) (y : ∀ c, z c ∈ region Hs R) : F.pin p b z ∈ region Hs R := by
    unfold pin; split_ifs; exacts [region_mono R.zero_le m, y _]
  refine ⟨isOper_expand h r (fun _ => .expo _) _, ⟨0, fun R => ?_⟩, 𝕜, fun i => Idx (fun b => expo (t b) i) (F.order ++ [F.root]), inferInstance,
    fun _ => term (F.pin p), ?_, .of_forall fun i => ⟨s.linearIndependent h, fun d => ⟨isFn_term h d, by classical simp [cell, expand, s.coef_term h]⟩,
      fun _ f _ => sum_mem fun d _ => ?_⟩⟩
  · obtain ⟨n, c⟩ : IsCount fun i : σ => ((F.order ++ [F.root]).map fun b => expo (t b) i).sum :=
      (F.order ++ [F.root]).rec (.const 0) fun _ _ => (IsCount.expo _).add
    refine ⟨(R * n : ℕ), c.mono fun i c 𝕜' f k z y => ?_⟩
    rw [cell, expand, Finset.sum_apply]
    refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun d _ => ?_
    grw [Pi.mul_apply, nnnorm_mul, s.coef_congr d f (z := fun _ => p) (by simp), Shear.term_le y (r R · z (mem_region_pi.1 y)),
      Shear.coef_le (B := 1) (fun b => (h b).mono le_sup_left) le_rfl (fun y r z e => mem_region_iff_height.2 (height_congr e ▸ mem_region_iff_height.1 r))
        (r 0) (k.1.mono le_sup_right) (fun z r => k.2 z (mem_region_pi.2 r)) d fun _ => m, mul_one, ← pow_add, size, ← Nat.cast_mul, NNReal.rpow_natCast]
    exact pow_le_pow_right₀ one_lt_ell.le (by linarith [Nat.mul_le_mul_left R c])
  · have (b : ι) : Tendsto (fun i : σ => (Fintype.card (Jet Hs (expo (t b) i)) / σ.N i ^ 2 : ℝ)) σ.𝒰 (𝓝 (t b ^ 2 / 2)) := by
      simpa using tendsto_card_jet (σ := σ) (P := Hs) (tendsto_exponent_div (o b).le) (o b)
    refine (tendsto_finsetProd _ fun b _ => this b).congr fun i => ?_
    rw [show Fintype.card (Var (ι → Hs)) = ∑ _ : ι, 2 from Fintype.card_sigma, ← prod_pow_eq_pow_sum, prod_div_distrib, card_idx]
    simp [prod_order, edges, prod_erase_mul]
  · convert Submodule.smul_mem _ (coef (F.pin p) d f fun _ => p) (Submodule.subset_span (R := Cl) (Set.mem_range_self (f := term (F.pin p)) d))
    exact funext fun z => congrArg (· * _) (s.coef_congr d f (by simp))

theorem flat_of_point (k : 𝕜.Has p) {A : ι → ℕ} (o : a F.root ≤ A F.root) (l : ∀ b ≠ F.root, A (F.up b) + a b ≤ A b) (h : IsFn 𝕜 f) :
    Shear.Flat 𝕜 (F.pin p) a (F.order ++ [F.root]) (f - taylorAlong (A b) b (fun _ => p) f) := by
  let J : Ideal (Fn 𝕜 (ι → Hs)) :=
    ⟨⟨⟨{f | Shear.Flat 𝕜 (F.pin p) a (F.order ++ [F.root]) f.1}, .add⟩, .zero⟩, fun g f h => by simpa [mul_comm] using Shear.Flat.mul h (mem_Fn.1 g.2)⟩
  have m (b) : b ∈ F.order ++ [F.root] := by simp [em']
  have x (b) : IsGraph 𝕜 b fun _ : ι → Hs => p := ⟨isFn_point k, fun _ _ => rfl⟩
  have y (b) : IsGraph 𝕜 b (F.pin p b) := ⟨F.isFn_pin k b, (F.sorted_pin p).free (m b)⟩
  have e (b) : (y b).ideal ^ a b ≤ J := fun f h =>
    .of (m b) (mem_Fn.1 f.2) ((taylorAlong_eq_zero (y b).2).1 (congrArg Subtype.val ((y b).tay_eq_zero.2 h)))
  suffices (x b).ideal ^ A b ≤ J from this ((x b).sub_tay_mem _ ⟨f, mem_Fn.2 h⟩)
  induction b using F.induction with
  | root => exact (Ideal.pow_le_pow_right o).trans (by convert e F.root; simp [pin])
  | step b n i =>
    refine ((Ideal.pow_le_pow_right (l b n)).trans (Ideal.pow_right_mono (Ideal.span_le.2 ?_) _)).trans
      (Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le i (e b)))
    rintro _ ⟨v, rfl⟩
    exact Submodule.mem_sup.2 ⟨_, (x _).eqn_mem v, _, (y b).eqn_mem v, by ext; simp [IsGraph.eqn, pin, n]⟩

end Rooted

end SteinbergRankThree.Lam
