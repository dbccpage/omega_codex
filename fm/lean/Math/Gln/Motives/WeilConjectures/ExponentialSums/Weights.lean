import Gln.Motives.WeilConjectures.ExponentialSums.StationaryPhase
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Motives.WeilConjectures.Classical.CharacterSums
import Gln.Motives.WeilConjectures.Basic

open Finset Module MvPolynomial Sum
open scoped Classical

universe u
namespace Weil
variable {F : Type u} [Field F] [Finite F] {𝓗 𝓗' : Rules F 𝕋 (lefschetz ℂ F)} {σ : Type}
  [Fintype σ] (f : MvPolynomial σ F)

theorem norm_sum_chain_le {E : Type u} [Field E] [Fintype E] {e : AddChar E ℂ} (he : e ≠ 1) {t : E}
    (ht : t ≠ 0) (g : (σ → E) → E) (n : ℕ) (w : (σ → E) → ℂ) :
    ‖∑ x : Fin (n + 1) → σ → E,
      w (x 0) * e (∑ k, g (x k) + t * ∑ j : Fin n, x j.succ ⬝ᵥ x j.castSucc)‖ ^ 2 ≤
      (Nat.card E ^ Fintype.card σ) ^ (n + 1) * ∑ y, ‖w y‖ ^ 2 := by
  induction n generalizing w with
  | zero =>
    grw [norm_sum_le, sq_sum_le_card_mul_sum_sq]
    simp [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
  | succ n ih =>
    convert ih fun y ↦ ∑ x, e (g x) * w x * e.mulShift t (y ⬝ᵥ x) using 1
    ·
      rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type_right]
      simp [Fin.sum_univ_succ, e.map_add_eq_mul, sum_mul, mul_add]
      ac_rfl
    ·
      rw [sum_norm_sq_fourier (AddChar.IsPrimitive.of_ne_one he ht), pow_succ, mul_assoc]
      simp

local notation:max "A" f:max => 𝓗.Hc f Set.univ

theorem Rules.exists_stationary_phase (P : MvPolynomial σ F) (t : σ) : ∃ n,
    let G := P - X t ^ ringChar F * ∑ v, X v ^ n
    let S := (tube ![X t])ᶜ
    𝓗.Hc G (S ∩ disc) = 𝓗.Hc G S := by
  have hp := (CharP.prime_ringChar F).two_le
  set p := ringChar F
  obtain ⟨n, deg⟩ := Finite.exists_le fun v ↦ (pderiv v P).totalDegree + P.totalDegree + 2
  refine ⟨n * p + 1, 𝓗.stationary_phase (n * p) fun x mem large ↦ ?_⟩
  replace mem : 1 ≤ x.O.valuation (x.val t) := by simpa using mem
  set N := x.size x.val
  have taylor g := x.taylor g (N ^ g.totalDegree) <| Finset.sup_le fun m hm ↦ by
    grw [x.le_size, max_eq_right large.le, prod_pow_eq_pow_sum, ← le_totalDegree hm,
      m.sum_fintype] <;> simp [large.le]
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  ·
    have short : x.size ε < 1 :=
      hε.trans_lt (inv_lt_one_of_one_lt₀ (one_lt_pow₀ large (by nlinarith [deg t])))
    constructor
    ·
      simpa [x.O.valuation.map_add_eq_of_lt_left ((x.le_size ε t).trans_lt (short.trans_le mem))]
    grw [(taylor _ ε short.le).2.2, hε, inv_pow, ← pow_mul,
      inv_mul_lt_one₀ (pow_pos large.pos _), pow_lt_pow_iff_right₀ large]
    grw [totalDegree_sub, totalDegree_mul, totalDegree_X_pow,
      totalDegree_finsetSum_le fun v _ ↦ (totalDegree_X_pow ..).le, max_lt_iff]
    constructor <;> nlinarith [deg t]
  obtain ⟨v, -, top⟩ := (Finset.le_sup_iff large.pos).1 le_rfl
  have le : N ^ (n * p) ≤ x.O.valuation (x.val t ^ p * x.val v ^ (n * p)) := by
    grw [top]
    simpa using le_mul_of_one_le_left' (one_le_pow₀ mem)
  have lt := calc
    x.O.valuation (aeval x.val (pderiv v P)) ≤ N ^ (pderiv v P).totalDegree := by
      simpa using (taylor _ 0 (by simp)).1
    _ < N ^ (n * p) := pow_lt_pow_right₀ large (by nlinarith [deg v])
  grw [← x.le_size _ v]
  simpa [Pi.single_apply, x.O.valuation.map_sub_eq_of_lt_right (lt.trans_le le)] using le

namespace Rules.Frobenius

variable (h𝓗 : 𝓗.Frobenius 𝓗')
include h𝓗

theorem vanish_affine : ∃ n, ∀ x, deg(x) ∉ Set.Icc (Nat.card σ : ℤ) n → A f x = 0 := by
  have known : A f ≠ ⊤ := fun top ↦ by simpa [top] using h𝓗.finite_lowest f
  simpa [Set.compl_def, known] using h𝓗.vanish f 1 𝓗

theorem triangle_dual (h : MvPolynomial σ F) :
    Triangle 𝕋 (𝓗'.Hc (-f) ((tube ![h])ᶜ ∩ disc) ∘ (lefschetz ℂ F ^ Nat.card σ / ·)) (A f)
      (𝓗.Hc f (zeros ![h])) := by
  have whole : A f = 𝓗'.Hc (-f) disc ∘ (lefschetz ℂ F ^ Nat.card σ / ·) := by
    simpa [Line.null] using h𝓗.duality f ![]
  rw [whole, h𝓗.duality, Set.inter_comm]
  exact (𝓗'.localisation 𝔻 (-f) disc h).comp _ fun _ ↦ by
    simp [div_eq_inv_mul]
    ac_rfl

theorem exists_triangle (Γ : MvPolynomial σ F) : ∃ n Λ, Triangle 𝕋 Λ
    (A (lagrange f ![Γ] + 𝓉 ^ ringChar F * ∑ v, X v ^ n)) (A f) ∧
      ∀ x, deg(x) ≠ Fintype.card σ + 1 → Λ x = 0 := by
  obtain ⟨n, integral⟩ := 𝓗'.exists_stationary_phase (-lagrange f ![Γ]) (inr 0)
  rw [← neg_add'] at integral
  set G := lagrange f ![Γ] + _
  have origin : 𝓗.Hc G (zeros ![𝓉]) = A f := by
    rw [𝓗.isomorphism 𝔸.space (Sum.elim X 0) (X ∘ inl)] <;>
      simp [G, NeZero.ne, lagrange, bind₁_rename]
  have triangle := h𝓗.triangle_dual G 𝓉
  rw [origin, integral] at triangle
  set Λ : Mult _ := _ ∘ _
  have low x (le : deg(x) ≤ Fintype.card σ) : Λ x = 0 := by
    simpa (disch := simp; omega) [(h𝓗.vanish_affine _).choose_spec] using
      triangle.rotate.le x
  have high x (gt : Fintype.card σ + 1 < deg(x)) : Λ x = 0 := by
    refine (h𝓗.vanish _ _ 𝓗' (by simp) fun top ↦ ?_).choose_spec _ (by simp; omega)
    simpa [Λ, top] using low 1 (by simp)
  exact ⟨n, Λ, triangle, by grind⟩

theorem exists_le_lowest {j : ℤ} (hj : Nat.card σ ≤ j) :
    ∃ (τ : Type) (_ : Fintype τ) (g : MvPolynomial τ F),
      Nat.card τ = j ∧ ∀ x, j ≤ deg(x) → A f x ≤ A g x := by
  induction j, hj using Int.leInduction with
  | base => exact ⟨σ, inferInstance, f, by simp⟩
  | succ j _ ih =>
    obtain ⟨τ, _, g, rfl, le⟩ := ih
    obtain ⟨_, Λ, triangle, degree⟩ := h𝓗.exists_triangle g 0
    exact ⟨τ ⊕ Fin 1, inferInstance, _, by simp, fun x hx ↦ (le x (by omega)).trans <| by
      simpa (disch := simp_all; omega) [degree] using triangle.symm.rotate.le x⟩

theorem finite_affine : ∃ M, A f = .of M := by
  obtain ⟨n, zero⟩ := h𝓗.vanish_affine f
  choose τ _ g card le using fun j : Set.Icc _ n ↦ h𝓗.exists_le_lowest f j.2.1
  choose M hM using fun j ↦ h𝓗.finite_lowest (g j)
  obtain ⟨N, hN⟩ := Finite.exists_le M
  refine Mult.exists_eq_of_le (M := N) fun x ↦ ?_
  by_cases hx : A f x = 0
  · simp [hx]
  grw [le ⟨_, not_imp_comm.1 (zero x) hx⟩ x le_rfl, hM _ x (by rw [card]), Mult.of_apply, hN,
    Mult.of_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem norm_pow_le {z} (hz : A f z ≠ 0) (low : deg(z) = Nat.card σ) (ι : ℂ →+* ℂ) (n : ℕ) :
    ‖ι z.2‖ ^ (n + 1) ≤ Nat.card F * √(Nat.card F ^ Fintype.card σ) ^ (n + 2) := by
  let G₀ := ∑ j : Fin (n + 1), f.rename (j, ·)
  obtain ⟨m, Λ, triangle, degree⟩ :=
    h𝓗.exists_triangle G₀ (∑ j : Fin n, ∑ v, X (j.succ, v) * X (j.castSucc, v))
  set G := lagrange G₀ ![_] + _
  obtain ⟨M₀, hM₀⟩ := h𝓗.finite_affine G₀
  obtain ⟨M, hM⟩ := h𝓗.finite_affine G
  obtain ⟨L, -, rfl, tr_eq⟩ := exists_tr_eq (M := M₀.map (𝕋 * ·) + M) <| by
    simpa [hM₀, hM] using triangle.rotate.exists_add_eq
  have occurs : 𝕋 * z ^ (n + 1) ∈ L := by
    simpa [(h𝓗.vanish_affine G).choose_spec, low] using
      ne_bot_of_le_ne_bot (h𝓗.kunneth hz low _) (triangle.symm.rotate.le _)
  set R : ℝ := Nat.card F * _
  suffices bound : ∀ r ≠ 0, ‖(L.map (ι ·.2 ^ r)).sum‖ ≤ R ^ r by
    simpa using norm_le_of_powerSum (C := 1) (by positivity) (by simpa)
      _ (Multiset.mem_map_of_mem (ι ·.2) occurs)
  rw [Nat.forall_ne_zero_iff]
  intro r
  obtain ⟨E, _, hE⟩ := exists_finrank_eq F r
  rw [← hE]
  obtain ⟨χ, hχ, trace⟩ := h𝓗.trace E
  replace trace {σ} [Fintype σ] [DecidableEq σ] {f M} :
      A f = .of M → tr M (finrank F E) = ∑ x : σ → E, χ (aeval x f) := by
    simpa [Line.null] using trace (h := ![])
  let e := ι.toMonoidHom.compAddChar χ
  have he : e ≠ 1 := by simpa [e, AddChar.ext_iff, map_eq_one_iff, ι.injective] using hχ
  calc _ = ‖ι (tr L (finrank F E))‖ := by
        simp +contextual [tr, not_imp_comm.1 (degree _), Multiset.sum_map_mul_left,
          map_multiset_sum]
    _ = ‖∑ x, e (aeval x G) - ∑ x, e (aeval x G₀)‖ := by
        simp [tr_eq, tr_map_mul, trace hM₀, trace hM, e, neg_add_eq_sub]
    _ = ‖∑ t ∈ univ.erase 0, ∑ x, e (aeval (Sum.elim x t) G)‖ := by
        rw [← (Equiv.sumArrowEquivProdArrow ..).symm.sum_comp, Fintype.sum_prod_type_right]
        simp [G, NeZero.ne, Function.comp_def]
    _ ≤ ∑ _t : Fin 1 → E, √((Nat.card E ^ Fintype.card σ) ^ (n + 2)) := by
        refine (norm_sum_le_of_le _ fun t ht ↦ Real.le_sqrt_of_sq_le ?_).trans
          (sum_le_univ_sum_of_nonneg fun _ ↦ by positivity)
        let g (x : σ → E) := aeval x f + t 0 ^ ringChar F * ∑ v, x v ^ m
        convert norm_sum_chain_le he (by simpa [_root_.funext_iff] using ht) g n 1 using 1
        · simp [G, G₀, g, e.map_add_eq_mul, ← (Equiv.curry _ σ E).symm.sum_comp, ← mul_assoc,
            mul_add, ← sum_mul, ← mul_sum, aeval_rename, Fintype.sum_prod_type, sum_add_distrib,
            dotProduct, Function.comp_def]
          grind
        ·
          simp [pow_succ]
    _ = _ := by
        simp [← Nat.card_eq_fintype_card, Nat.card_fun, natCard_eq_pow_finrank (K := F) (V := E),
          R, Real.sqrt_eq_rpow, ← Real.rpow_pow_comm, ← pow_mul]
        ring

theorem relativeSize_le (z) (hz : A f z ≠ 0) : relativeSize F z ≤ 1 := by
  obtain ⟨τ, _, g, low, le⟩ := h𝓗.exists_le_lowest f
    (not_imp_comm.1 ((h𝓗.vanish_affine f).choose_spec z) hz).1
  refine fun ι ↦ div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
  let R := √(Nat.card F ^ deg(z))
  have bound : ∀ n ≠ 0, ‖ι z.2‖ ^ n ≤ Nat.card F * R * R ^ n := by
    simpa [R, Nat.forall_ne_zero_iff, ← low, pow_succ' _ (_ + 1), ← mul_assoc] using
      h𝓗.norm_pow_le g (ne_bot_of_le_ne_bot hz (le z le_rfl)) low.symm ι
  exact norm_le_of_powerSum (Real.sqrt_nonneg _) (by simpa using bound) _
    (Multiset.mem_singleton_self _)

theorem weights {ρ : Type} [Fintype ρ] (h : ρ → MvPolynomial σ F) :
    ∃ M, 𝓗.Hc f (zeros h) = .of M ∧ ∀ z ∈ M, relativeSize F z ≤ 1 := by
  obtain ⟨M, hM⟩ := h𝓗.finite_affine (lagrange f h)
  refine ⟨M.map ((lefschetz ℂ F ^ Fintype.card ρ)⁻¹ * ·), ?_,
    Multiset.forall_mem_map_iff.2 <| by
      simpa [hM] using h𝓗.relativeSize_le (lagrange f h)⟩
  simpa [times, eq_inv_smul_iff, hM, eq_comm] using 𝓗.Hc_lagrange 𝔸 f 𝔸.space h

end Rules.Frobenius
end Weil
