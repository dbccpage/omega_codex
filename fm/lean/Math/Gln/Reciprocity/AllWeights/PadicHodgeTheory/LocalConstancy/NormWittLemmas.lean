import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.ExtendedRobbaRings
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.FunctionBanachAlgebra
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.TateSenConditions

noncomputable section

open DeRhamLocal

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

namespace RingAux

theorem norm_add_le {Λ : Type} [NormedCommRing Λ] [IsUltrametricDist Λ] {x y : Λ} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x + y‖ ≤ r := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem norm_mul_le_left {Λ : Type} [NormedCommRing Λ] {x y : Λ} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ r :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans hx)

theorem cont {Λ Λ' : Type} [NormedCommRing Λ] [NormedCommRing Λ'] {F : Λ →+* Λ'} (h : ∀ m, ‖F m‖ ≤ ‖m‖) : Continuous F :=
  AddMonoidHomClass.continuous_of_bound F 1 fun m => by rw [one_mul]; exact h m

theorem norm_p {Λ : Type} [NormedCommRing Λ] [NormOneClass Λ] [NormedAlgebra ℚ_[p] Λ] : ‖(p : Λ)‖ = 𝐪 := by
  rw [← map_natCast (algebraMap ℚ_[p] Λ), norm_algebraMap', Padic.norm_p]

theorem norm_pow_sub {W Λ : Type} [CommRing W] [NormedCommRing Λ] [IsUltrametricDist Λ] {w : W →+* Λ} (le : ∀ a, ‖w a‖ ≤ 1) {r : ℝ}
    (hp : ‖(p : Λ)‖ ≤ r) (one : r ≤ 1) {a b : W} (h : ‖w a - w b‖ ≤ r) (n : ℕ) :
    ‖w (a ^ p ^ n) - w (b ^ p ^ n)‖ ≤ r ^ (n + 1) := by
  have r0 : 0 ≤ r := (norm_nonneg _).trans hp
  induction n with
  | zero => simpa using h
  | succ n ih =>
    obtain ⟨ρ, hρ⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) (b ^ p ^ n) (a ^ p ^ n - b ^ p ^ n)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fact.out : p.Prime).two_le
    rw [← map_sub] at ih ⊢
    generalize hd : a ^ p ^ n - b ^ p ^ n = d at ih hρ
    have e1 : d ^ p = d * (d * d ^ k) := by rw [hk]; ring
    have e : a ^ p ^ (n + 1) - b ^ p ^ (n + 1) = d * (d * d ^ k + p * (b ^ p ^ n * ρ)) := by
      have e2 : b ^ p ^ n + d = a ^ p ^ n := by rw [← hd]; ring
      rw [pow_succ, pow_mul, pow_mul, ← e2, hρ, e1]; ring
    rw [e, map_mul, map_add, map_mul, map_mul w (p : W), map_natCast, pow_succ r (n + 1)]
    refine (norm_mul_le _ _).trans (mul_le_mul ih (norm_add_le (norm_mul_le_left (ih.trans ?_) (le _))
      (norm_mul_le_left hp (le _))) (norm_nonneg _) (pow_nonneg r0 _))
    exact pow_le_of_le_one r0 one n.succ_ne_zero

theorem map_eq_of_mem_gen {B Λ : Type} [NormedCommRing B] [NormedCommRing Λ] [Algebra B Λ] {s : Set Λ} {F : Λ →+* Λ}
    (hF : Continuous F) (c : ∀ b, F (algebraMap B Λ b) = algebraMap B Λ b) (h : ∀ y ∈ s, F y = y) {m : Λ} (mem : m ∈ gen B s) :
    F m = m := by
  have sub : (Algebra.adjoin B s : Set Λ) ⊆ {m | F m = m} := fun m hm => by
    induction hm using Algebra.adjoin_induction with
    | mem y hy => exact h y hy
    | algebraMap b => exact c b
    | add x y _ _ hx hy => exact (map_add F x y).trans (congrArg₂ _ hx hy)
    | mul x y _ _ hx hy => exact (map_mul F x y).trans (congrArg₂ _ hx hy)
  exact closure_minimal sub (isClosed_eq hF continuous_id) mem

theorem map_mem_gen_single {B Λ B' Λ' : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B]
    [NormedCommRing Λ] [NormOneClass Λ] [IsUltrametricDist Λ] [CompleteSpace Λ] [Algebra B Λ] [NormedCommRing B'] [NormedCommRing Λ']
    [Algebra B' Λ'] {y : Λ} {y' : Λ'} {F : Λ →+* Λ'} (hF : Continuous F) {φ : B → B'}
    (c : ∀ b, F (algebraMap B Λ b) = algebraMap B' Λ' (φ b)) {e : B'} {k : ℕ} (h : F y = e • y' ^ k) {m : Λ} (mem : m ∈ gen B {y}) :
    F m ∈ gen B' {y'} := by
  refine map_mem_gen (B' := B') (s' := {y'}) hF (fun b => ?_) ?_ mem
  · rw [c]
    exact Subalgebra.algebraMap_mem _ _
  · rintro _ rfl
    rw [h]
    exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton B' y') _) _

theorem epsPow_zero : epsPow (0 : ℤ_[p]) = 1 := by
  rw [← sub_eq_zero]
  refine TiltAux.flat_ext fun n => ?_
  rw [map_zero, ← nrm_le_iff_coeff]
  exact nrm_epsPow_sub_one (by rw [norm_zero]; exact (pow_pos TiltAux.q_pos n).le)

theorem frobenius_iterate (k : ℕ) (a : Ainf p) :
    WittVector.frobenius^[k] a = WittVector.map (iterateFrobenius (Flat p) p k) a := by
  induction k with
  | zero => ext n : 1; simp [WittVector.map_coeff]
  | succ k ih =>
    ext n : 1
    rw [Function.iterate_succ_apply', ih, WittVector.coeff_frobenius_charP, WittVector.map_coeff, WittVector.map_coeff,
      iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, pow_succ]

theorem map_map {R S S' T : Type} [CommRing R] [CommRing S] [CommRing S'] [CommRing T] {f : S →+* T} {g : R →+* S} {f' : S' →+* T}
    {g' : R →+* S'} (h : ∀ x, f (g x) = f' (g' x)) (a : WittVector p R) :
    WittVector.map f (WittVector.map g a) = WittVector.map f' (WittVector.map g' a) := WittVector.ext fun n => h (a.coeff n)

theorem map_map' {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {f : S →+* T} {g : R →+* S} {f' : R →+* T}
    (h : ∀ x, f' x = f (g x)) (a : WittVector p R) :
    WittVector.map f' a = WittVector.map f (WittVector.map g a) := WittVector.ext fun n => h (a.coeff n)

theorem map_map_self {R S : Type} [CommRing R] [CommRing S] {f : S →+* R} {g : R →+* S}
    (h : ∀ x, f (g x) = x) (a : WittVector p R) : WittVector.map f (WittVector.map g a) = a := WittVector.ext fun n => h (a.coeff n)

theorem map_self {R : Type} [CommRing R] {f : R →+* R} (h : ∀ x, f x = x) (a : WittVector p R) : WittVector.map f a = a :=
  WittVector.ext fun n => h (a.coeff n)

end RingAux

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
