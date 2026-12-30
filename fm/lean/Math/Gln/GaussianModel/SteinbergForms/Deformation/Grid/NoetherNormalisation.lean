import Gln.GaussianModel.SteinbergForms.HalfSpace.VertexSections

namespace SteinbergForms.Deform
open Filter SteinbergRankThree.Half.Vertex Submodule Module
open Fintype (card)

variable {K A Y ι : Type} [Field K] [CommRing A] [Algebra K A] {d : ℕ} {E : ℝ}

theorem exists_reduces_of_growth [Infinite K] {W : Submodule K A} (f : W.FG) (o : 1 ≤ W) (g : ∀ᶠ n : ℕ in atTop, finrank K ↥(W ^ n) ≤ E * n ^ d) :
    ∃ s : Fin d → A, Reduces (lin K s) W := by
  obtain ⟨k, u, r⟩ : ∃ (k : ℕ) (u : Fin (d + k) → A), Reduces (lin K u) W := by
    obtain ⟨k, u, rfl⟩ := fg_iff_exists_fin_generating_family.1 f
    refine ⟨k, Fin.append 0 u, lin_le o (Fin.addCases (by simp) fun _ => subset_span (by simp)), 0, ?_⟩
    simp only [zero_add, pow_one, pow_zero, mul_one]
    exact le_sup_of_le_right (span_mono (Set.range_subset_iff.2 fun i => ⟨.natAdd _ i, by simp⟩))
  induction k with
  | zero => exact ⟨u, r⟩
  | succ k h =>
    refine (exists_reduces_succ (K := K) (u := u) fun i => ?_).elim fun s a => h s (a.trans r)
    obtain ⟨n, p, l, b⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.eventually_gt_atTop (E * (d + k + 1 : ℕ) ^ d)).and
      ((tendsto_id.const_mul_atTop' (d + k).succ_pos).eventually g))).exists
    have := Module.Finite.of_fg (f.pow ((d + k + 1) * n))
    let e (a : Fin (d + k + 1) → Fin n) : Fin (d + k + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => a i
    have x := ((MvPolynomial.basisMonomials _ K).linearIndependent.map' (MvPolynomial.aeval u).toLinearMap (LinearMap.ker_eq_bot.2 i)).comp e
      fun a b h => funext fun i => Fin.ext congr($h i)
    have y := (finrank_span_eq_card x).ge.trans <| finrank_mono (t := W ^ ((d + k + 1) * n)) <| span_le.2 <| Set.range_subset_iff.2 fun a => by
      simpa [e, MvPolynomial.aeval_monomial, add_assoc] using SetLike.prod_mem_graded (fun n : ℕ => W ^ n) (fun _ => n) (fun i => u i ^ (a i).1) (F := .univ)
        fun i _ => pow_le_pow_right' o (a i).2.le (pow_mem_pow _ (r.1 (mem_lin u i)) _)
    have : (n : ℝ) ^ (d + 1) ≤ finrank K ↥(W ^ ((d + k + 1) * n)) := mod_cast y.trans' (by simpa using Nat.pow_le_pow_right p (by omega))
    refine (this.trans b).not_gt ?_
    rw [id, Nat.cast_mul, mul_pow, ← mul_assoc, pow_succ']; gcongr

theorem linearIndependent_of_triangular [Fintype ι] {φ : ι → Y → K} (x : ι → Y) (r : ι → ℕ) (h : ∀ i, φ i (x i) ≠ 0)
    (k : ∀ i j, φ i (x j) ≠ 0 → r j ≤ r i → i = j) : LinearIndependent K φ := Fintype.linearIndependent_iff.2 fun c e j => by
  induction j using (measure r).wf.induction with | _ j ih
  have := congrFun e (x j)
  rw [Finset.sum_apply, Fintype.sum_eq_single j fun i n => ?_] at this
  · simpa [h j] using this
  · by_contra z; simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero, not_or] at z; exact n (k i j z.2 (not_lt.1 (mt (ih i) z.1)))

theorem exists_small_fibre [Infinite K] {W : Submodule K (Y → K)} (f : W.FG) (g : ∀ᶠ n : ℕ in atTop, finrank K ↥(W ^ n) ≤ E * n ^ d)
    {t : Fin d → Y → K} (r : Reduces (lin K t) W) : ∃ b : Fin d → K, ∀ Z : Finset Y, (∀ z ∈ Z, ∀ i, t i z = b i) →
      (Z : Set Y).Pairwise (fun y z => ∃ φ ∈ W, φ y ≠ φ z) → Z.card ≤ d.factorial * E := by
  classical
  have o := (one_le_lin t).trans r.1
  have con (c : K) : (fun _ => c) ∈ W := o (algebraMap_mem c)
  by_contra! h
  choose Z v s l using h
  obtain ⟨c, k⟩ := r.pow
  have (b) (z : Z b) : ∃ φ ∈ W ^ c, ∀ y : Z b, φ y ≠ 0 ↔ z = y := by
    have u (n : ℕ) : ∀ φ ∈ lin K t ^ n, ∀ y : Z b, φ y = φ z := fun φ m y => by
      let S := AlgHom.equalizer (Pi.evalAlgHom K (fun _ => K) y.1) (Pi.evalAlgHom K _ z.1)
      refine (n.rec (one_le.2 S.one_mem) fun n i => mul_le.2 fun _ p _ q => S.mul_mem (i p) ?_ : lin K t ^ n ≤ S.toSubmodule) m
      exact lin_le (W := S.toSubmodule) (one_le.2 S.one_mem) (fun i => (v b y y.2 i).trans (v b z z.2 i).symm) q
    choose! φ w n using fun (y : Z b) (n : y ∈ Finset.univ.erase z) => s b z.2 y.2 (Subtype.val_injective.ne (Finset.ne_of_mem_erase n).symm)
    have m := SetLike.prod_mem_graded (fun n : ℕ => W ^ n) (fun _ => 1) (fun y => φ y - fun _ => φ y y) (F := Finset.univ.erase z)
      fun y n => by simpa using sub_mem (w y n) (con _)
    obtain ⟨ψ, m, e⟩ : ∃ ψ ∈ W ^ c, ∀ y : Z b, ψ y = (∏ y ∈ Finset.univ.erase z, (φ y - fun _ => φ y y) : Y → K) y := by
      refine Submodule.mul_induction_on (k _ (pow_le_pow_right' o (Nat.le_add_left ..) m)) (fun a p ψ q => ?_) fun _ _ ⟨_, p, a⟩ ⟨_, q, b⟩ => ?_
      exacts [⟨_, smul_mem _ (a z) q, fun y => by simp [u _ a p y]⟩, ⟨_, add_mem p q, fun y => by simp [a y, b y]⟩]
    refine ⟨ψ, m, fun y => ?_⟩
    simp only [e, Finset.prod_apply, Finset.prod_ne_zero_iff, Pi.sub_apply, sub_ne_zero]
    exact ⟨fun h => by_contra fun x => h y (by simpa using Ne.symm x) rfl, fun e => e ▸ n⟩
  choose δ w e using this
  obtain ⟨b₀, m⟩ : ∃ b, ∀ c, (Z b).card ≤ (Z c).card := ⟨_, fun c => Function.argmin_le (fun b => (Z b).card) c⟩
  have key (n : ℕ) : (Z b₀).card * n ^ d ≤ d.factorial * finrank K ↥(W ^ (n + c)) := by
    let x := Infinite.natEmbedding K
    let S := (Finset.univ : Finset (Option (Fin d))).finsuppAntidiag n
    let b (a : S) (i) := x (a.1 (some i))
    have sum (a : S) : a.1 none + ∑ i, a.1 (some i) = n := (Fintype.sum_option _).symm.trans (Finset.mem_finsuppAntidiag.1 a.2).1
    let φ (p : Σ a, Z (b a)) := (∏ i, ∏ j ∈ Finset.range (p.1.1 (some i)), (t i - fun _ => x j)) * δ _ p.2
    have y (p q : Σ a, Z (b a)) : φ p q.2 ≠ 0 ↔ (∀ i, p.1.1 (some i) ≤ q.1.1 (some i)) ∧ δ _ p.2 q.2 ≠ 0 := by
      simp [φ, Finset.prod_eq_zero_iff, v _ _ q.2.2, b, sub_eq_zero]
    have i := linearIndependent_of_triangular (φ := φ) (·.2) (fun p => ∑ i, p.1.1 (some i)) (fun p => (y p p).2 ⟨fun _ => le_rfl, (e ..).2 rfl⟩) <| by
      rintro ⟨a, z⟩ ⟨a', z'⟩ h k
      rw [y] at h
      have q := (Finset.sum_le_sum fun i _ => h.1 i).antisymm k
      obtain rfl : a = a' := Subtype.ext (Finsupp.ext (Option.rec (by linarith [sum a, sum a']) fun i =>
        (Finset.sum_eq_sum_iff_of_le fun i _ => h.1 i).1 q i (by simp)))
      exact congrArg _ ((e ..).1 h.2)
    have := Module.Finite.of_fg (f.pow (n + c))
    grw [← (finrank_span_eq_card i).ge.trans <| finrank_mono (t := W ^ (n + c)) <| span_le.2 <| Set.range_subset_iff.2 fun p => ?_]
    · simp only [Fintype.card_sigma, Fintype.card_coe]
      grw [← Finset.sum_le_sum fun a _ => m (b a), Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose,
        (Nat.pow_le_pow_left n.le_succ d).trans (Nat.pow_succ_le_ascFactorial ..), Nat.ascFactorial_eq_factorial_mul_choose, ← Nat.choose_symm_add]
      simp [show d + 1 + n - 1 = n + d by omega, mul_comm (Z b₀).card, mul_assoc]
    · rw [pow_add]; refine mul_mem_mul (pow_le_pow_right' o ((Nat.le_add_left ..).trans (sum p.1).le) ?_) (w ..)
      exact SetLike.prod_mem_graded (fun n : ℕ => W ^ n) _ _ fun i _ => by
        simpa using SetLike.prod_mem_graded (fun n : ℕ => W ^ n) (fun _ => 1) (fun j => t i - fun _ => x j) (F := .range (p.1.1 (some i)))
          fun j _ => by simpa using sub_mem (r.1 (mem_lin t i)) (con _)
  refine (l b₀).not_ge (le_of_tendsto (by simpa using ((tendsto_natCast_div_add_atTop (c : ℝ)).pow d).const_mul ((Z b₀).card : ℝ)) ?_)
  filter_upwards [(tendsto_add_atTop_nat c).eventually g, eventually_gt_atTop 0] with n g p
  push_cast at g
  grw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_assoc, ← g]; exact_mod_cast key n

end SteinbergForms.Deform
