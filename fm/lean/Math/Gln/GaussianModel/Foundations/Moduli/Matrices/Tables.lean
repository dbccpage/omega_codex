import Gln.GaussianModel.Foundations.Moduli.Matrices.Defs
import Gln.GaussianModel.Foundations.Moduli.Matrices.Inequality
import Gln.GaussianModel.Foundations.Moduli.Matrices.Complex
import Gln.GaussianModel.Foundations.Sites.PermutationStableClasses

noncomputable section
namespace GaussianFoundations.Moduli.Matrices
open Module Filter Topology
variable {I : Type} {t : I → I → ℝ}

variable (I) in
def realTables : Set (I → I → ℝ) :=
  closure {t | ∃ (m : ℕ) (B : I → Submodule ℝ (EuclideanSpace ℝ (Fin m))) (u r : ℝ), 0 < u ∧ ∀ i j, t i j = u * dims (B i) (B j) - r}

theorem affine_mem (h : t ∈ realTables I) {u : ℝ} (p : 0 < u) (r : ℝ) : (fun i j => u * t i j - r) ∈ realTables I :=
  map_mem_closure (f := fun (t : I → I → ℝ) i j => u * t i j - r) (by fun_prop) h fun _ ⟨m, B, u', r', p', e⟩ =>
    ⟨m, B, u * u', u * r' + r, by positivity, fun i j => by simp only [e]; ring⟩

theorem mem_of_near [Finite I] (h : ∀ ε > 0, ∃ t' ∈ realTables I, ∀ i j, |t' i j - t i j| ≤ ε) : t ∈ realTables I := by
  have := Fintype.ofFinite I
  refine (Metric.mem_of_closed' isClosed_closure).2 fun ε p => ?_
  obtain ⟨t', m, e⟩ := h _ (half_pos p)
  refine ⟨t', m, ?_⟩
  rw [dist_comm]; simp only [dist_pi_lt_iff p]; exact fun i j => (e i j).trans_lt (half_lt_self p)

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

local instance ranks : RankLattice (Submodule ℝ V) where
  rk U := finrank ℝ U
  rk_bot := by simp
  rk_sup_add_inf A B := mod_cast Submodule.finrank_sup_add_finrank_inf_eq A B
  rk_strictMono _ _ h := Nat.cast_lt.2 (Submodule.finrank_lt_finrank_of_lt h)

theorem abs_dims_sub_le {N} (y z : Fin N → Submodule ℝ V) (k l) : |dims ((Finset.Iic k).inf y) ((Finset.Iic l).inf z) - dims (y k) (z l)| ≤
    ∑ i ∈ .Iic k, (dims (y k) (y k) - dims (y k) (y i)) + ∑ i ∈ .Iic l, (dims (z l) (z l) - dims (z l) (z i)) := by
  have (A) (y : Fin N → Submodule ℝ V) (s : Finset _) : exc A (s.inf y) ≤ ∑ i ∈ s, (dims A A - dims A (y i)) := by
    induction s using Finset.cons_induction with
    | empty => simp [excess_eq_rank_sub_rank_inf₂]
    | cons i s _ h => grw [Finset.inf_cons, Finset.sum_cons, excess_inf_le₂, h, excess_eq_rank_sub_rank_inf₂, dims, inf_idem]; rfl
  grw [← this, ← this, ← excess_inf_inf, abs_sub_comm]
  have le := inf_le_inf (Finset.inf_le (f := y) (Finset.mem_Iic.2 (le_refl k))) (Finset.inf_le (f := z) (Finset.mem_Iic.2 (le_refl l)))
  rw [excess_of_ge₂ le]; exact (abs_of_nonneg (sub_nonneg.2 (rk_mono le))).le

end

theorem slack_nonneg_of_mem [Finite I] {F : Type} [Field F] [Fintype F] [DecidableEq F] {N} {w : Fin N → ℝ} {y : F × F → Fin N → I} {z : Fˣ × F → Fin N → I}
    (m : t ∈ realTables I) (h : ∀ k, 0 ≤ w k) (nested : ∀ v ∈ Set.range y ∪ Set.range z, ∀ k, ∀ i ≤ k, t (v k) (v k) = t (v k) (v i)) (d : F) :
    0 ≤ slack t w y z d := by
  obtain ⟨s, m, lim⟩ := mem_closure_iff_seq_limit.1 m
  choose m B u r p e using m
  simp only [tendsto_pi_nhds] at lim
  let flag (n) (v : Fin N → I) (k) := (Finset.Iic k).inf (B n ∘ v)
  have anti (n v) : Antitone (flag n v) := fun _ _ l => Finset.inf_mono (Finset.Iic_subset_Iic.2 l)
  have err (v) (m : v ∈ Set.range y ∪ Set.range z) (k) : Tendsto (fun n => ∑ i ∈ .Iic k, (s n (v k) (v k) - s n (v k) (v i))) atTop (𝓝 0) := by
    rw [← Finset.sum_eq_zero fun i l => sub_eq_zero.2 (nested v m k i (Finset.mem_Iic.1 l))]
    exact tendsto_finsetSum _ fun i _ => (lim ..).sub (lim ..)
  have pair (v v') (m : v ∈ Set.range y ∪ Set.range z) (m' : v' ∈ Set.range y ∪ Set.range z) :
      Tendsto (fun n => u n * dot dims w (flag n v) (flag n v') - ∑ k, ∑ l, w k * (w l * r n)) atTop (𝓝 (dot t w v v')) := by
    simp only [dot, Finset.mul_sum, ← Finset.sum_sub_distrib, mul_left_comm (u _), ← mul_sub]
    refine tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ => .const_mul _ (.const_mul _ ((lim ..).congr_dist ?_))
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (add_zero (0 : ℝ) ▸ (err v m k).add (err v' m' l))
    rw [dist_comm]; simp only [e, Real.dist_eq, sub_sub_sub_cancel_right, ← mul_sub, ← Finset.mul_sum, ← mul_add, abs_mul, abs_of_pos (p n)]
    exact mul_le_mul_of_nonneg_left (abs_dims_sub_le (B n ∘ v) (B n ∘ v') k l) (p n).le
  have sq (d) : Tendsto (fun n => u n * ∑ j, sqDist dims w (flag n (y (point d j))) (flag n (z j.1))) atTop
      (𝓝 (∑ j, sqDist t w (y (point d j)) (z j.1))) := by
    simp only [Finset.mul_sum]
    exact tendsto_finsetSum _ fun j _ => (((pair (y _) (y _) (by simp) (by simp)).sub ((pair (y _) (z _) (by simp) (by simp)).const_mul 2)).add
      (pair (z _) (z _) (by simp) (by simp))).congr fun n => by unfold sqDist; ring
  refine ge_of_tendsto' ((sq 0).sub ((sq d).const_mul _)) fun n => ?_
  exact (mul_nonneg (p n).le (slack_nonneg h (fun x => anti n (y x)) (fun l => anti n (z l)) d)).trans_eq (by unfold slack; ring)

variable {L Ω : Lin}

def Ordinary [Ranked L] (P : Class L) : Prop :=
  ∀ ⦃I ι : Type⦄ [Finite I] [Finite ι] (X : I → L.Sub ι), (∀ i, P (X i)) → (fun i j => rk (X i ⊓ X j)) ∈ realTables I

theorem Ordinary.of_imitates [Ranked L] [Ranked Ω] {P : Class L} {Q : Class Ω} (o : Ordinary P) (h : Imitates P Q) : Ordinary Q :=
  fun _ _ _ _ X m => mem_of_near fun ε p => let ⟨_, _, Y, _, r, p, m, e⟩ := h X m ε p; ⟨_, affine_mem (o Y m) p r, e⟩

theorem ordinary_of_near [Tensor L] {P : Class L} (a : P.Ample) (h : ∀ (m : ℕ) (B : Fin m → L.Sub Unit) (ε : ℝ), (∀ i, P (B i)) → 0 < ε →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (n : ℕ) (B' : Fin m → Submodule K (Fin n → K)), 0 < n ∧
      ∀ i j, |(finrank K ↥(B' i ⊓ B' j) : ℝ) / n - rk (B i ⊓ B j)| ≤ ε) : Ordinary P := by
  intro I ι _ _ X mem
  cases isEmpty_or_nonempty ι
  · exact subset_closure ⟨0, fun _ => ⊥, 1, 0, one_pos, fun i j => by
      dsimp only; rw [dims, inf_idem, ((rk_le_card _).trans_eq (by simp)).antisymm (rk_nonneg (X i ⊓ X j))]; simp⟩
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  choose S c o using fun i => Sited.exists_fixed (X i)
  obtain ⟨Φ, p, mΦ, oΦ⟩ := a.exists_packing ι (Set.countable_iUnion c)
  have ind (i) : Indep (X i) Φ := ⟨_, ⟨S i, Set.subset_iUnion .., c i, o i⟩, oΦ⟩
  have pos : (0 : ℝ) < Nat.card ι := mod_cast Nat.card_pos
  suffices (fun i j => rk (X i ⊓ X j) / Nat.card ι) ∈ realTables I by simpa only [mul_div_cancel₀ _ pos.ne', sub_zero] using affine_mem this pos 0
  refine mem_of_near fun ε hε => ?_
  obtain ⟨K, _, _, n, B, hn, near⟩ := h m (fun i => pack Φ (X (e.symm i))) ε (fun _ => P.pack mΦ (mem _)) hε
  obtain ⟨d, B', eq⟩ := exists_real B
  refine ⟨fun i j => (finrank K ↥(B (e i) ⊓ B (e j)) : ℝ) / n, subset_closure ⟨d, fun i => B' (e i), (2 * n)⁻¹, 0, by positivity, fun i j => ?_⟩, fun i j => ?_⟩
  · rw [dims, eq]; push_cast; ring
  · simpa only [e.symm_apply_apply, ← p.packs.pack_inf, p.rk_pack ((ind i).inf_left (ind j))] using near (e i) (e j)

end GaussianFoundations.Moduli.Matrices
