import Gln.GaussianModel.SteinbergRankThree.Picard.IntersectionNumbers
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Limit.SmallLinePerturbation

namespace SteinbergRankThree.Picard
open GaussianFoundations Maass Finset Filter Topology

theorem exists_ultrafilter_add (Λ : Type) [AddCommMonoid Λ] :
    ∃ 𝒰 : Ultrafilter (Λ × ℕ+), ∀ (p : Λ → ℕ+ → Prop) l, (∀ ξ, ∀ᶠ N in atTop, p (ξ + l) N) → ∀ᶠ i : Λ × ℕ+ in 𝒰, p i.1 i.2 := by
  classical
  refine ⟨(Ultrafilter.of atTop).bind fun s : Finset Λ => (Ultrafilter.of atTop).map (∑ l ∈ s, l, ·), fun p l k => Ultrafilter.of_le atTop ?_⟩
  filter_upwards [eventually_ge_atTop {l}] with s m
  exact Ultrafilter.of_le atTop (sum_erase_add s id (singleton_subset_iff.1 m) ▸ k _ : ∀ᶠ N in atTop, p (∑ l ∈ s, id l) N)

theorem exists_tendsto_Icc {α : Type*} {𝒰 : Ultrafilter α} (f : α → ℝ) (b) (h : ∀ᶠ i in 𝒰, f i ∈ Set.Icc 0 b) : ∃ x ∈ Set.Icc 0 b, Tendsto f 𝒰 (𝓝 x) :=
  isCompact_Icc.ultrafilter_le_nhds' (𝒰.map f) h

variable [Datum] {σ : Scale} {ι : Type} [Fintype ι]

variable (σ) in
structure IsModule (R : Frac ι → ℝ) : Prop where
  nonneg (x) : 0 ≤ R x
  mono {x y : Frac ι} : ((y.2 : ℕ) • x.1).1.Below ((x.2 : ℕ) • y.1).1 → R x ≤ R y
  growth : ∃ C, ∀ x, R x ≤ C * ∏ a, (1 ⊔ (2⁻¹ + degree x.1 a / x.2 : ℝ)) ^ 2
  graded {κ : Type} [Fintype κ] [DecidableEq κ] {l n : κ → _} {x : ∀ j, Fin (n j) → _} {μ : admissible ι} {r : ℕ+} (D) {η : ℝ} :
    (∀ j, (cox σ ι).IsNet (l j) (x j)) → Frac.Broad (μ, r) → (∀ j, ∃ ν : admissible ι, ν.1.Wide (piPolar ι) ∧ μ = ν + l j) → 0 < η →
      ∃ (E : Graded (fun a => (cox σ ι).sec (∑ j, a j • l j)) D) (A B : E.Sub) (h : B.obj ≤ A.obj), E.Regular x ∧ (∃ M, E.Kills 0 ((cox σ ι).ϖ ^ M)) ∧
        ∃ u > 0, A.graded.Regular x (u * η) ∧ (A.quot B h).Regular x (u * η) ∧
          ∀ a ≤ D, |(rk (A.obj a) - rk (B.obj a)) / u - R (μ + ∑ j, a j • l j, r)| ≤ η

theorem eventually_fill (ξ : admissible ι) : ∀ᶠ N : ℕ+ in atTop, ∃ ν : admissible ι, ν.1.Wide (piPolar ι) ∧ fill ξ N = ν + ξ := by
  filter_upwards [eventually_all.2 fun a => tendsto_PNat_val_atTop_atTop.eventually_ge_atTop (degree ξ a + 2)] with N l
  refine ⟨_, ?_, add_comm ..⟩
  choose k e using fun a => Nat.exists_eq_add_of_le (Nat.le_sub_of_add_le' (l a))
  convert (Line.wide_polar (p := piPolar ι)).add_right (∑ a, k a • Line.canon a) using 1
  simp [e, polar_eq, add_smul, sum_add_distrib, smul_sum]

namespace IsModule
variable {R : Frac ι → ℝ} (h : IsModule σ R) {α : Type} {L : Filter α} [L.NeBot] {ξ : α → admissible ι} {N : α → ℕ+}
include h

theorem congr {x y : Frac ι} (e : (y.2 : ℕ) • x.1 = (x.2 : ℕ) • y.1) : R x = R y := (h.mono (by rw [e])).antisymm (h.mono (by rw [e]))

theorem like {a b : admissible ι} (l : Line.Like a.1 b.1) (r) : R (a, r) = R (b, r) :=
  (h.mono (Line.Like.nsmul r l).1).antisymm (h.mono (Line.Like.nsmul r l).2)

theorem near_scale (ξ N a) {v : ℕ} (p : 0 < v) : R (.near ξ N a 1) = R (.near ξ N (v • a) v.toPNat') := h.congr <| by
  simp only [PNat.mul_coe, PNat.val_ofNat, PNat.one_coe, Nat.toPNat'_coe, p, ite_true]; module

variable (deg : ∀ᶠ i in L, ∀ a, degree (fill (ξ i) (N i)) a = N i)

include deg in
theorem isHilbert {P : admissible ι → ℝ} {w} (t : ∀ a, Tendsto (fun i => R (.near (ξ i) (N i) a w)) L (𝓝 (P a)))
    (summand : ∀ l, ∀ᶠ i in L, ∃ ν : admissible ι, ν.1.Wide (piPolar ι) ∧ fill (ξ i) (N i) = ν + l) : (cox σ ι).IsHilbert P := fun κ _ _ l n x nets M ε p => by
  obtain ⟨i, deg, base, near⟩ := (deg.and <| (eventually_all.2 (summand <| l ·)).and <| (Set.finite_Iic M).eventually_all.2 fun a _ =>
    (t (∑ j, a j • l j)).eventually_mem (Metric.closedBall_mem_nhds _ (half_pos p))).exists
  refine frequently_atTop.2 fun k => ⟨2 * N i * (k + 1), by nlinarith [(N i).pos], fun η q => ?_⟩
  obtain ⟨E, A, B, le, r, z, u, pos, a, b, rank⟩ := h.graded (μ := (k.succPNat * w : ℕ+).val • fill (ξ i) (N i)) (r := 2 * N i * (k.succPNat * w))
    ((2 * N i * (k + 1)) • M) nets (fun a => le_of_eq (by simp [deg]; ring)) (fun j => by
      obtain ⟨ν, wide, e⟩ := base j
      exact ⟨(k.succPNat * w).natPred • fill (ξ i) (N i) + ν, wide.add_left _, by rw [add_assoc, ← e, ← succ_nsmul, PNat.natPred_add_one]⟩)
    (lt_min q (half_pos p))
  have small := mul_le_mul_of_nonneg_left (min_le_left η (ε / 2)) pos.le
  refine ⟨E, A, B, le, r, z, u, pos, fun j c m => (a j c m).trans small, fun j c m => (b j c m).trans small, fun c m =>
    (abs_sub_le ..).trans ((add_le_add ?_ (near c m)).trans_eq (add_halves ε))⟩
  refine (congrArg (|_ - ·|) (h.congr ?_)).trans_le ((rank _ (nsmul_le_nsmul_right m _)).trans inf_le_right)
  simp only [Pi.smul_apply, smul_assoc, ← smul_sum, PNat.mul_coe, PNat.val_ofNat, Nat.succPNat_coe, Nat.succ_eq_add_one]; module

include deg in
theorem exists_le {P : admissible ι → ℝ} (t : ∀ a, Tendsto (fun i => R (.near (ξ i) (N i) a 1)) L (𝓝 (P a))) (a b) :
    ∃ C, ∀ᶠ n : ℕ in atTop, |P (a + n • b)| ≤ C * n ^ (2 * Fintype.card ι) := by
  obtain ⟨C, l⟩ := h.growth
  refine ⟨|C| * ∏ j, (1 + degree a j + degree b j : ℝ) ^ 2, (tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ)).mono fun n one =>
    le_of_tendsto (t _).abs (deg.mono fun i deg => (abs_of_nonneg (h.nonneg _)).trans_le ((l _).trans ?_))⟩
  rw [mul_assoc |C|, pow_mul, ← card_univ, ← prod_const, ← prod_mul_distrib]
  simp only [← mul_pow]
  gcongr with j
  · exact le_abs_self C
  have p := (degree a j).cast_nonneg (α := ℝ); have q := (degree b j).cast_nonneg (α := ℝ)
  rw [show (degree (Frac.near (ξ i) (N i) (a + n • b) 1).1 j / (2 * N i * 1 : ℕ+) : ℝ) = degree a j + n * degree b j + 2⁻¹ by simp [deg]; field_simp]
  exact sup_le (by nlinarith) (by nlinarith)

theorem exists_size [DecidableEq ι] : ∃ P, IsSize σ (2 * Fintype.card ι + 1) P ∧ ∀ v a, letI r := Nat.toPNat' v
    P v a ∈ Set.Icc 0 (R (.pure a r)) ∧ ((∀ ξ, ∀ ε > 0, ∀ᶠ N in atTop, R (.pure a r) ≤ R (.near ξ N a r) + ε) → P v a = R (.pure a r)) := by
  obtain ⟨𝒰, late⟩ := exists_ultrafilter_add (admissible ι)
  have deg := late (fun ξ N => ∀ a, degree ξ a ≤ N) 0 fun _ => eventually_degree_le _
  choose P mem t using fun r a => exists_tendsto_Icc (fun i : Frac ι => R (.near i.1 i.2 a r)) (R (.pure a r))
    (deg.mono fun i l => ⟨h.nonneg _, h.mono (x := .near i.1 i.2 a r) (y := .pure a r) (Frac.near_below l a r)⟩)
  replace deg := deg.mono fun _ l => degree_fill l
  have hilbert (r) := h.isHilbert deg (t r) fun l => late (fun ξ N => ∃ ν : admissible ι, ν.1.Wide (piPolar ι) ∧ fill ξ N = ν + l) l fun ξ =>
    (eventually_fill (ξ + l)).mono fun _ ⟨ν, w, e⟩ => ⟨ν + ξ, w.add_right ξ.1, e.trans (add_assoc ν ξ l).symm⟩
  have one : Nat.toPNat' 1 = 1 := rfl
  refine ⟨(P ·.toPNat'), ⟨fun _ => hilbert _, ?_, fun {v} a p => ?_, fun {a b} l => ?_⟩, fun v a => ⟨mem _ a, fun k => (mem _ a).2.antisymm <|
    le_of_forall_pos_le_add fun ε p => ge_of_tendsto ((t _ a).add_const ε)
      (late (fun ξ N => _ ≤ R (.near ξ N a v.toPNat') + ε) 0 fun _ => k _ ε p)⟩⟩ <;> simp only [one]
  · exact (hilbert 1).degLt (h.exists_le deg (t 1))
  · exact tendsto_nhds_unique (t ..) ((t 1 a).congr fun i => h.near_scale _ _ a p)
  refine tendsto_nhds_unique ((t 1 a).congr fun i => h.like ?_ _) (t 1 b)
  simpa only [AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul] using Line.Like.add (Line.Like.nsmul _ l) (Line.Like.refl _)

end IsModule

end SteinbergRankThree.Picard
