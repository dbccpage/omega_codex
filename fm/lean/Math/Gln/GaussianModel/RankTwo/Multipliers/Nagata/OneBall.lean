import Gln.GaussianModel.RankTwo.Multipliers.Nagata.BallIdealRoof

namespace RankTwoForms
open Maass Filter Topology Nagata

variable {K L : Ground} {O : Origin K} {B : Ball} {u : ℕ → ℕ} {η : ℝ}

namespace Nagata
open Varieties

theorem length_sq_le {x v i N s y : (fam L u).Cl} (nx : Nef x) (nv : Nef v) (ni : Nef i) (ny : Nef y) (p : 0 ≤ η) (l : η ≤ 1) : letI 𝓕 := fam L u
    𝓕.dot 𝓕.rulings (v - i) = 0 → 𝓕.dot x (v - i) = 0 → N ≼ x + η • 𝓕.rulings → x ≼ s + η • 𝓕.rulings → y ≤ N → s + i ≤ y + v →
    (1 - η) * 𝓕.dot i (v - i) ≤ 𝓕.dot i (N - y) → ‖y - (x - (v - i))‖ ^ 2 ≤ η * (6 + 𝓕.dot i (v - i) + 2 * 𝓕.dot 𝓕.rulings (x + v)) := by
  intro oe xe a b c d e
  have o := (fam L u).nef_rulings
  have lo {α} (n : Nef α) : -(η * (fam L u).dot (fam L u).rulings α) ≤ (fam L u).dot α (y - (x - (v - i))) := by
    have := n.dot_mono d
    simp only [map_add, map_sub] at this ⊢
    linarith [numLe_add_rulings.1 b α n]
  have hi {α} (n : Nef α) := (n.dot_mono c).trans (numLe_add_rulings.1 a α n)
  have deg : (fam L u).dot (fam L u).rulings (y - (x - (v - i))) ^ 2 ≤ (η * 2) ^ 2 :=
    sq_le_sq' (by simpa only [dot_rulings_self] using lo o) (by rw [map_sub, map_sub, oe]; linarith [dot_rulings_self (𝓕 := fam L u) ▸ hi o])
  have := mul_le_mul_of_nonneg_left (hi o) p
  have sum := add_le_add (lo ny) (lo nv)
  grw [length_sq, deg]
  simp only [map_sub, map_add, LinearMap.sub_apply, dot_rulings_self, sub_eq_zero] at oe xe e sum this ⊢
  linarith [hi nx, oe ▸ numLe_add_rulings.1 a i ni, mul_le_of_le_one_left p l]

theorem nef_sub (h : O.Small B) (z : Centre K L) {X} (x : K.S.Fixed X) (big : 2 * Surf.dot (K.S.cls X) (K.S.cls (O.prod B.members)) < Surf.dot (K.S.cls X) (K.S.cls X)) :
    Surf.Nef (z.cl (K.S.cls X) - O.divisor z B) := Surf.isClosed_nef.closure_subset <| Metric.mem_closure_iff.2 fun ε e => by
  let α := z.cl (K.S.cls X)
  have v0 : 0 < Surf.dot α α / 2 := by
    rw [Surf.IsChange.dot_cl]; linarith [(Surf.nef_cls (S := K.S) X).dot_nonneg (Surf.nef_cls (O.prod B.members))]
  have small {c : ℝ} (p : 0 < c) := eventually_lt (f := fun x => x) p
  obtain ⟨η, (η0 : 0 < η), η1, near⟩ := (eventually_mem_nhdsWithin.and <| (small one_pos).and <|
    eventually_lt (f := (· * (6 + 2 * O.weight B + 2 * Surf.dot (1, 0) (α + z.cl (K.S.cls (O.prod B.members)))))) (δ := ε ^ 2) (by simpa using pow_pos e 2)).exists
  obtain ⟨θ, (θ0 : 0 < θ), close⟩ := (eventually_mem_nhdsWithin.and <|
    eventually_lt (f := fun θ => 4 * θ * (Surf.dot (1, 0) α + 2) ^ 2) (δ := η ^ 2) (by simpa using pow_pos η0 2)).exists
  obtain ⟨δ, (δ0 : 0 < δ), δ1, vol⟩ := (eventually_mem_nhdsWithin.and <| (small η0).and <| eventually_lt (δ := Surf.dot α α / 2)
    (f := fun δ => (1 - θ) * (Surf.dot (α + δ • (1, 0)) (α + δ • (1, 0)) / 2) + 2 * ((5 + 4 * O.weight B) * δ))
    (by simp only [zero_smul, add_zero]; linarith [mul_pos θ0 v0])).exists
  obtain ⟨u, top, N, S, Z, s, r, sn, zn, sum, div, many, len⟩ := exists_tendsto_of_two_mul_dot_lt h z x δ0 big
  have tx : HasTerms _ fun _ => α := cls_map z.toHom x ▸ hasTerms_pow top (fixed_map z.toHom x)
  have nx := Nef.cls (𝓕 := fam L u) fun n => (Fun.map z.emb).sysMap X ^ u n
  generalize (fam L u).cls (fun n => (Fun.map z.emb).sysMap X ^ u n) = ξ at *
  have te := hasTerms_divisor h z top
  have ie := ((h.proper.hasTerms_sub z top).dot_eq top te).trans (h.dot_rest z)
  have hi := (numLe_add_length N ξ).weaken len
  have nd := (fam L u).nef_rulings.smul δ0.le
  rw [← (tx.add (HasTerms.rulings.smul δ)).vol_eq top] at vol
  rw [← tx.vol_eq top] at vol v0
  rw [← HasTerms.rulings.dot_eq top tx] at close
  have bog : (fam L u).hull S ((fam L u).vol ξ) ^ 2 ≤ (fam L u).vol ((fam L u).cls S) * (fam L u).vol ξ := by simpa [volume_eq_vol (Nef.cls _)] using hull_pow_le s v0.le
  have lo : ‖ξ + δ • (fam L u).rulings - (fam L u).cls S‖ ≤ η := by
    refine (abs_le_of_sq_le_sq' (((Nef.cls S).length_sq_le_of_vol (δ := θ) (nx.add nd) ((NumLe.of_le sn).trans hi)
      (v0.trans_le (vol_mono nx (nx.add nd) (le_add_of_nonneg_right nd.nonneg))) ?_).trans (close.le.trans' ?_)) η0.le).2
    · have : 2 * (fam L u).hull S ((fam L u).vol ξ) - (fam L u).vol ξ ≤ (fam L u).vol ((fam L u).cls S) :=
        le_of_mul_le_mul_right (by linarith [sq_nonneg ((fam L u).hull S ((fam L u).vol ξ) - (fam L u).vol ξ)]) v0
      linarith
    · have := (nx.add nd).total_nonneg
      gcongr
      simp only [map_add, map_smul, dot_rulings_self, smul_eq_mul]; linarith
  have len := length_sq_le nx (.cls _) (.cls _) (.cls Z) η0.le η1.le ((HasTerms.rulings.dot_eq top te).trans (by simp [h.divisor_fst]))
    ((tx.dot_eq top te).trans ((h.isGeneric z).orthogonal _)) (hi.weaken δ1.le) ((NumLe.of_le (le_add_of_nonneg_right nd.nonneg)).trans ((numLe_add_length ..).weaken lo))
    zn sum (by rw [ie]; linarith [mul_lt_mul_of_pos_right δ1 h.weight_pos])
  rw [ie, HasTerms.rulings.dot_eq top (tx.add (hasTerms_whole z top)), length_sq] at len
  obtain ⟨Y, t⟩ := exists_terms r
  replace t := t.sub (tx.sub te)
  obtain ⟨n, l⟩ := ((((t.degree top).pow 2).sub (t.dot top t)).eventually_lt_const (len.trans_lt near)).exists
  refine ⟨old u Y n, nef_term_class n, ?_⟩
  rw [dist_eq_norm']
  generalize old u Y n - _ = w at l ⊢
  simp only [Surf.dot_rulings_left, Surf.dot_self, Pi.one_apply] at l
  refine max_lt ((pi_norm_lt_iff e).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) ((le_abs_self _).trans_lt ?_) <;>
    exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1), sq_nonneg ‖w.2‖]) e.le

end Nagata

open Surf in
theorem Origin.Small.nef_sub {ξ : K.S.SystemClass₂} (h : O.Small B) (z : Centre K L) (n : Nef ξ)
    (big : 2 * dot ξ (K.S.cls (O.prod B.members)) < dot ξ ξ) : Nef (z.cl ξ - O.divisor z B) :=
  let ⟨_, x, t⟩ := n.exists_tendsto
  .of_tendsto (((z.cl.continuous.tendsto _).comp t).sub_const _) ((((t.dot tendsto_const_nhds).const_mul 2).eventually_lt (t.dot t) big).mono fun j => Nagata.nef_sub h z (x j))

end RankTwoForms
