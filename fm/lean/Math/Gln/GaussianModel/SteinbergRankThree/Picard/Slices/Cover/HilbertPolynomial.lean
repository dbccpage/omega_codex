import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Defs
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.Defs
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.ShiftsAndQuotients
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Koszul.PolynomialRanks

namespace SteinbergRankThree.Picard
open GaussianFoundations Filter Finset MvPolynomial Picard.Graded Topology

variable {κ S : Type} [Fintype κ] [DecidableEq κ] [CommRing S] {n : κ → ℕ} {x : ∀ j, Fin (n j) → S}

namespace Slices

variable {sec : (κ → ℕ) → AddSubgroup S} {ϖ : S} {D W : κ → ℕ} {η δ : ℝ} {r P : (κ → ℕ) → ℝ}

theorem eventually_mul_le (C : ℝ) (p : 0 < δ) : ∀ᶠ η in 𝓝[>] 0, 0 < η ∧ C * η ≤ δ :=
  eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (((continuous_const_mul C).tendsto' 0 0 (mul_zero C)).eventually_le_const p))

omit [Fintype κ] in
theorem HasPair.mono (h : HasPair sec x ϖ D η r) (l : W ≤ D) : HasPair sec x ϖ W η r :=
  have t : 0 + W ≤ D := by rwa [zero_add]
  let ⟨E, A, B, o, e, ⟨M, k⟩, _, u, p, a, b, h⟩ := h
  ⟨E.part 0 t, A.part 0 t, B.part 0 t, fun _ => o _, e.part 0 t, ⟨M, k.part 0 t⟩, nofun, u, p, a.part 0 t, b.part 0 t, fun a k => by
    simpa only [zero_add] using h a (k.trans l)⟩

theorem eventually_near_poly (D : κ → ℕ) (h : ∀ j i, x j i ∈ sec (Pi.single j 1)) (p : 0 < δ) : ∀ᶠ η in 𝓝[>] 0, ∀ r, HasPair sec x ϖ D η r →
    ∃ p : MvPolynomial κ ℝ, (∀ m ∈ p.support, ∀ j, m j < n j) ∧ ∀ a ≤ D, |r a - eval (fun j => (a j : ℝ)) p| ≤ δ := by
  obtain ⟨C, k⟩ := exists_poly_near D h
  filter_upwards [eventually_mul_le (2 * C) p] with η ⟨p, l⟩ r ⟨E, A, B, o, _, _, _, u, v, a, b, e⟩
  obtain ⟨q, d, k⟩ := k (A.quot B o) (2 * (u * η)) (by positivity) (a.quot b h)
  refine ⟨u⁻¹ • q, fun m o => d m (support_smul o), fun a o => le_of_mul_le_mul_left ?_ v⟩
  calc _ = |(A.quot B ‹_›).rank a - eval (fun j => (a j : ℝ)) q| := by
        rw [rank, e a o, smul_eval, ← abs_of_pos v, ← abs_mul, abs_of_pos v]; congr 1; field_simp
    _ ≤ _ := (k a o).trans (by nlinarith)

def Nets.IsHilbert (N : Nets κ S) (P : (κ → ℕ) → ℝ) : Prop :=
  ∀ D, ∀ δ > 0, ∃ᶠ s : ℕ in atTop, ∀ η > 0, ∃ r, HasPair N.sec N.x N.ϖ (s • D) η r ∧ ∀ a ≤ D, |r (s • a) - P a| ≤ δ

variable {N : Nets κ S}

theorem Nets.IsHilbert.alternate_eq (h : N.IsHilbert P) (j a) : alternate (N.n j) j P a = 0 := by
  refine abs_nonpos_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_)
  obtain ⟨δ, p, l⟩ := (eventually_mul_le (∑ i ∈ range (N.n j + 1), ((N.n j).choose i : ℝ)) (half_pos p)).exists
  obtain ⟨s, h⟩ := (h (a + N.n j • Pi.single j 1) δ p).exists
  obtain ⟨η, o, k⟩ := (eventually_mem_nhdsWithin.and (eventually_near_poly (ϖ := N.ϖ) (s • (a + N.n j • Pi.single j 1)) N.x_mem p)).exists
  obtain ⟨r, h, e⟩ := h η o
  obtain ⟨q, d, k⟩ := k r h
  obtain ⟨q', d, v⟩ : ∃ p : MvPolynomial κ ℝ, (∀ m ∈ p.support, m j < N.n j) ∧
      ∀ a : κ → ℕ, eval (fun j => (a j : ℝ)) p = eval (fun j => ((s • a) j : ℝ)) q := by
    refine ⟨∑ m ∈ q.support, monomial m (q.coeff m * ∏ j, (s : ℝ) ^ m j), fun m o => ?_, fun a => ?_⟩
    · obtain ⟨c, t, o⟩ := mem_biUnion.1 (MvPolynomial.support_sum o)
      exact mem_singleton.1 (support_monomial_subset o) ▸ d c t j
    · simp [eval_eq' _ q, eval_monomial, mul_pow, prod_mul_distrib, mul_assoc]
  rw [← sub_zero (alternate ..), ← alternate_eval d a, alternate, alternate, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun i => (N.n j).choose i * (δ + δ)) fun i m => ?_).trans (by rw [← sum_mul]; linarith))
  have t : a + i • Pi.single j 1 ≤ a + N.n j • Pi.single j 1 := fun _ => Nat.add_le_add_left (Nat.mul_le_mul_right _ (mem_range_succ_iff.1 m)) _
  simp only [← mul_sub, abs_mul, abs_neg_one_pow, one_mul, Nat.abs_cast, v]
  gcongr
  exact (abs_sub_le _ (r _) _).trans (add_le_add ((abs_sub_comm ..).trans_le (e _ t)) (k _ fun j => Nat.mul_le_mul_left s (t j)))

theorem Nets.IsHilbert.exists_poly (h : N.IsHilbert P) :
    ∃ p : MvPolynomial κ ℝ, (∀ m ∈ p.support, ∀ j, m j < N.n j) ∧ ∀ a, P a = eval (fun j => (a j : ℝ)) p := by
  refine (exists_poly_box N.n P).imp fun p e => ⟨e.1, fun a => ?_⟩
  obtain ⟨C, k⟩ := exists_alternate_bound N.n a
  rw [← sub_eq_zero, ← abs_nonpos_iff, ← mul_zero C]
  refine k (fun a => P a - eval (fun j => (a j : ℝ)) p) 0 (fun b l => sub_eq_zero.2 (e.2 b l)) fun j b _ => ?_
  simpa only [alternate, mul_sub, sum_sub_distrib, abs_nonpos_iff, sub_eq_zero] using
    (h.alternate_eq j b).trans (alternate_eval (fun m k => e.1 m k j) b).symm

end Slices

namespace Cox

variable {Λ : Type} [AddCommMonoid Λ] {C : Cox Λ S} {P : Λ → ℝ} {l : κ → Λ} (nets : ∀ j, C.IsNet (l j) (x j))

def toNets : Slices.Nets κ S where
  sec a := C.sec (∑ j, a j • l j)
  one_mem := by simpa using C.one_mem
  mul_mem h k := by simpa [add_smul, sum_add_distrib] using C.mul_mem h k
  ϖ := C.ϖ
  ϖ_mem := by simpa using C.ϖ_mem
  n := n
  x := x
  x_mem j c := by simpa [Pi.single_apply] using C.net_mem (nets j) c
  generates := (C.generates nets).mono fun a h => by simpa [add_smul, sum_add_distrib, Pi.single_apply] using h

theorem IsHilbert.toNets (h : C.IsHilbert P) : (toNets nets).IsHilbert fun a => P (∑ j, a j • l j) := fun D δ p =>
  (h nets D δ p).mono fun _ h η p =>
    let ⟨E, A, B, o, e, k, u, v, a, q, h⟩ := h _ (half_pos p)
    ⟨fun a => (rk (A.obj a) - rk (B.obj a)) / u,
      ⟨E, A, B, o, e, k, nofun, u, v, a.mono (by nlinarith), a.sub q (Cox.toNets nets).x_mem, fun _ _ => (mul_div_cancel₀ _ v.ne').symm⟩, h⟩

theorem IsHilbert.fwdDiff_eq_zero {n μ b} {x : Fin n → S} (h : C.IsHilbert P) (net : C.IsNet μ x)
    (m : b ∈ AddSubmonoid.closure {μ | ∃ (n : ℕ) (x : Fin n → S), C.IsNet μ x}) : (fwdDiff μ)^[n] P b = 0 := by
  classical
  obtain ⟨a, T, o, -, rfl⟩ := AddSubmonoid.mem_closure_iff_exists_finset_subset.1 m
  choose k y m using fun t : T => o t.2
  have e := (h.toNets (κ := Option T) (l := (·.elim μ (↑))) (n := (·.elim n k)) (x := Option.rec x y) (Option.rec net m)).alternate_eq none
    (·.elim 0 (a ·))
  refine Eq.trans ?_ (mul_eq_zero_of_right ((-1) ^ n) e)
  rw [fwdDiff_iter_eq_sum_shift, alternate, mul_sum]
  refine sum_congr rfl fun i l => ?_
  have s : (-1 : ℝ) ^ (n - i) = (-1) ^ n * (-1) ^ i := by
    have : i ≤ n := mem_range_succ_iff.1 l
    rw [← pow_add]; exact neg_one_pow_congr (by grind)
  simp [s, Cox.toNets, sum_attach T fun t => a t • t, mul_assoc, add_comm]

end Cox

end SteinbergRankThree.Picard
