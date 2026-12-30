import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.CompanionMatrix
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.Lengths
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.Defs

noncomputable section
namespace SteinbergForms.Sheets.Zeros
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree SteinbergRankThree.Bop Finset Matrix
open SteinbergRankThree.Half (Cl Coef)
open SteinbergRankThree.Datum (ℓ)
open scoped Kronecker

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {α β : Type} [Fintype α] [Fintype β] {θ Θ d δ : ℝ}
  {S T : Set Site}

variable (σ) in
structure Stack where
  n : ℕ
  η : ℝ
  chart : Chart fun i : σ => Fin n × Fin ⌊η * σ.N i⌋₊

namespace Stack
variable (P : Stack σ)
abbrev HarnackMatrixIndex (i : σ) := Fin P.n × Fin ⌊P.η * σ.N i⌋₊
abbrev Mat := ∀ i, Matrix (P.HarnackMatrixIndex i) (P.HarnackMatrixIndex i) Cl
variable (K) in
structure Fits (S : Set Site) : Prop where
  off : Disjoint S P.chart.sites
  one : ordMap K P.chart (fun _ => 1) = 1
def thin (w : Fin P.n → Cl) : P.Mat := fun _ => diagonal (w ·.1) + 1 ⊗ₖ jordan Cl _
variable {P}
def IsInt (W : P.Mat) : Prop := ∃ 𝕜 : Coef, ∀ i, W i ∈ 𝕜.int.matrix
theorem Fits.mono (h : P.Fits K T) (l : S ⊆ T) : P.Fits K S := ⟨h.off.mono_left l, h.one⟩
theorem IsInt.ordinary {W : P.Mat} : IsInt W → Ordinary W | ⟨𝕜, h⟩ => .of_int 𝕜 h
theorem IsInt.norm_le {W : P.Mat} : IsInt W → ‖ordOp K P.chart W‖ ≤ 1 | ⟨_, h⟩ => norm_ordOp_le_one _ (C := 1) (.of_forall fun i u v => (h i u v).2)
end Stack
open Stack

theorem ite_mem (𝕜 : Coef) (p : Prop) [Decidable p] : (if p then 1 else 0) ∈ 𝕜.int := by split <;> simp
theorem diagonal_mem [DecidableEq α] {𝕜 : Coef} {w : α → Cl} (h : ∀ s, w s ∈ 𝕜.int) : diagonal w ∈ 𝕜.int.matrix := fun u v => by
  rw [diagonal_apply]; split <;> simp [h]
theorem Stack.isInt_thin {P : Stack σ} {w} (h : ∀ s, ‖w s‖ ≤ 1) : IsInt (P.thin w) :=
  (Coef.exists_subset (Set.finite_range w)).imp fun 𝕜 m _ =>
    add_mem (diagonal_mem fun _ => ⟨m ⟨_, rfl⟩, h _⟩) fun _ _ => 𝕜.int.mul_mem (ite_mem ..) (ite_mem ..)

structure IsNatural (S : Set Site) (A : ∀ P : Stack σ, P.Mat → Bop K) : Prop where
  «on» (P W) : (A P W).On (S ∪ P.chart.sites)
  norm_le {P W} : P.Fits K S → IsInt W → ‖A P W‖ ≤ 1
  natural {P : Stack σ} {W W' U : P.Mat} {r} (C : ℝ) : P.Fits K S → IsInt W → IsInt W' → Ordinary U → 0 ≤ r →
    (∀ i u v, ‖(W i * U i - U i * W' i) u v‖ ≤ C * r ^ σ.N i) → ‖A P W * ordOp K P.chart U - ordOp K P.chart U * A P W'‖ ≤ r

namespace IsNatural
variable {A B : ∀ P : Stack σ, P.Mat → Bop K} {P : Stack σ}

theorem const {c : Bop K} (o : c.On S) (n : ‖c‖ ≤ 1) : IsNatural S fun (_ : Stack σ) _ => c :=
  ⟨fun _ _ => o.mono Set.subset_union_left, fun _ _ => n, fun _ f _ _ _ p _ => by simpa [(o.commute_ordOp _ f.off _).eq]⟩
theorem mono (h : IsNatural S A) (l : S ⊆ T) : IsNatural T A :=
  ⟨fun _ _ => (h.on ..).mono (by gcongr), fun f => h.norm_le (f.mono l), fun C f => h.natural C (f.mono l)⟩
theorem add (h : IsNatural S A) (k : IsNatural S B) : IsNatural S fun P W => A P W + B P W :=
  ⟨fun _ _ => (h.on ..).add (k.on ..), fun f w => add_le (h.norm_le f w) (k.norm_le f w), fun C f a b c p l => by
    rw [add_mul, mul_add, add_sub_add_comm]; exact add_le (h.natural C f a b c p l) (k.natural C f a b c p l)⟩
theorem mul (h : IsNatural S A) (k : IsNatural S B) : IsNatural S fun P W => A P W * B P W :=
  ⟨fun _ _ => (h.on ..).mul (k.on ..), fun f w => mul_le (h.norm_le f w) (k.norm_le f w), fun C f a b c p l =>
    le_of_eq_of_le (congrArg _ (by noncomm_ring)) (add_le (mul_le (h.norm_le f a) (k.natural C f a b c p l)) (mul_le' (h.natural C f a b c p l) (k.norm_le f b)))⟩
omit [Fintype α] in
theorem sum (s : Finset α) {A : α → ∀ P : Stack σ, P.Mat → Bop K} (h : ∀ x, IsNatural S (A x)) : IsNatural S fun P W => ∑ x ∈ s, A x P W := by
  induction s using Finset.cons_induction with
  | empty => exact const (c := 0) .zero (by simp)
  | cons u s _ ih => simpa using (h u).add ih

variable (h : IsNatural S A) (f : P.Fits K S)
include h f

theorem exact {W W' U : P.Mat} (a : IsInt W) (b : IsInt W') (c : IsInt U) (e : ∀ i, W i * U i = U i * W' i) :
    A P W * ordOp K P.chart U = ordOp K P.chart U * A P W' := by
  simpa [sub_eq_zero] using h.natural 0 f a b c.ordinary le_rfl (by simp [e])

omit h f in
theorem isInt_blocks (P : Stack σ) (p) [DecidablePred p] : IsInt (P := P) fun _ => blocks Cl _ _ p := ⟨⊥, fun _ => diagonal_mem fun _ => ite_mem ..⟩

theorem len_block {w} (l : ∀ s, ‖w s‖ ≤ 1) (s : Fin P.n) (θ) :
    P.n * (ordOp K P.chart (fun _ => blocks Cl _ _ (· = s)) * A P (P.thin w)).len θ = (A P (P.thin fun _ => w s)).len θ := by
  let E (x y : Fin P.n) : P.Mat := fun _ => single x y 1 ⊗ₖ 1
  have I (x y) : IsInt (E x y) := ⟨⊥, fun _ _ _ => Subring.mul_mem _ (ite_mem ..) (ite_mem ..)⟩
  have c {w w' : _ → Cl} (l : ∀ s, ‖w s‖ ≤ 1) (l' : ∀ s, ‖w' s‖ ≤ 1) (x y) (e : w x = w' y) := h.exact f (isInt_thin l) (isInt_thin l') (I x y) fun i => by
    simp only [Stack.thin, E, add_mul, mul_add, ← mul_kronecker_mul, one_mul, mul_one, add_left_inj]
    ext u v; simp only [diagonal_mul, mul_diagonal, kroneckerMap_apply, single_apply]; split
    · rename_i k; rw [← k.1, ← k.2, e, mul_comm]
    · simp
  have e : (fun _ => blocks Cl _ _ (· = s)) = E s s := by
    ext i u v; simp only [blocks, E, diagonal_apply, kroneckerMap_apply, single_apply, one_apply, Prod.ext_iff, Fin.ext_iff]
    split_ifs <;> first | omega | simp
  have k (x y) := c (w := fun _ => w s) (w' := fun _ => w s) (fun _ => l s) (fun _ => l s) x y rfl
  rw [e, ← c (w := fun _ => w s) (fun _ => l s) l s s rfl, k]
  simpa using len_unit_mul (fun x y => (I x y).norm_le) (fun x y u v => by
    rw [← ordOp_mul _ (I ..).ordinary (I ..).ordinary]; split <;> simp [E, ← mul_kronecker_mul, *]) (by
    rw [← ordOp_sum _ fun _ _ => (I ..).ordinary, ordOp_eq_one, ← f.one]
    congr 1; ext i u v; simp [E, Matrix.sum_apply, single_apply, one_apply, Prod.ext_iff, ite_and]; split_ifs <;> rfl) k s θ

theorem le_len {𝕜 : Coef} {x : Cl} (m : x ∈ 𝕜.int) {Z : P.Mat} (z : ∀ i, Z i ∈ 𝕜.int.matrix) {n : ℕ} (l : n ≤ P.n) {C : ℝ} (p : 0 ≤ C)
    (c : ∀ i u v, u.1 < n → ‖Z i u v - shift Cl _ _ u v‖ ≤ C * ((ℓ : ℝ) ^ (-θ)) ^ σ.N i) :
    n * (A P (P.thin fun _ => x)).len θ ≤ P.n * (A P fun i => x • 1 + Z i).len θ := by
  set B := A P fun i => x • 1 + Z i
  let e (p) [DecidablePred p] := ordOp K P.chart fun _ => blocks Cl _ _ p
  have N (p) [DecidablePred p] : ‖e p‖ ≤ 1 := (isInt_blocks P p).norm_le
  have M (p q r) [DecidablePred p] [DecidablePred q] [DecidablePred r] (k : ∀ s, p s ∧ q s ↔ r s) : e p * e q = e r := by
    rw [← ordOp_mul _ (isInt_blocks ..).ordinary (isInt_blocks ..).ordinary]; simp only [e, blocks, diagonal_mul_diagonal, ite_zero_mul_ite_zero, k, mul_one]
  have I {Z : P.Mat} (z : ∀ i, Z i ∈ 𝕜.int.matrix) : IsInt fun i => x • 1 + Z i :=
    ⟨𝕜, fun i => add_mem (by rw [smul_one_eq_diagonal]; exact diagonal_mem fun _ => m) (z i)⟩
  have J (s : ℕ) := I (Z := fun _ => blocks Cl _ _ (· < s) * shift Cl _ _) fun _ => mul_mem (diagonal_mem fun _ => ite_mem ..) fun _ _ => ite_mem ..
  have near (s) (k : s ≤ n) := h.natural C f (J s) (I z) (isInt_blocks P (· < s)).ordinary (r := (ℓ : ℝ) ^ (-θ)) (by positivity) fun i u v => by
    simp only [add_mul, mul_add, blocks_shift, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, add_sub_add_left_eq_sub, ← mul_sub]
    rw [blocks, diagonal_mul]; split
    · simpa [norm_sub_rev] using c i u v (by omega)
    · rw [zero_mul, norm_zero]; positivity
  suffices ∀ s ≤ n, s * (A P (P.thin fun _ => x)).len θ ≤ P.n * (e (· < s) * B).len θ by grw [this n le_rfl, len_mul_le_right (N _)]
  intro s k
  induction s with
  | zero => simp [e, blocks]
  | succ s ih =>
    have F := len_frobenius (N (· < s)) (N (· = s)) (e (· < s + 1) * B) θ
    rw [← mul_assoc, M _ _ (· < s) (by omega)] at F
    have G (t) (k : t ≤ n) := len_congr ((congrArg norm (sub_mul (α := Bop K) ..)).ge.trans (mul_le' (near t k) (N (· = s))))
    rw [← G _ k, ← G s (by omega), mul_assoc, mul_assoc, M _ _ (· = s) (by omega), M (· < s) (· = s) (fun _ => False) (by simp; omega),
      show e (fun _ => False) = 0 by simp [e, blocks], mul_zero, len_zero, add_zero,
      h.exact f (J _) (isInt_thin (w := fun _ => x) fun _ => m.2) (isInt_blocks ..) fun i => by
        simp [Stack.thin, add_mul, mul_add, ← smul_one_eq_diagonal, -Order.lt_add_one_iff, blocks_shift_last]] at F
    grw [← F, mul_add, ← ih (by omega), h.len_block f (w := fun _ => x) (fun _ => m.2) ⟨s, by omega⟩]
    push_cast; linarith

theorem core {x : Cl} {w : Fin P.n → Cl} {n : ℕ} {ρ} (hx : ‖x‖ ≤ 1) (pδ : 0 ≤ δ) (hw : ∀ s, ‖w s - x‖ ≤ (ℓ : ℝ) ^ (-δ)) (pd : 0 ≤ d) (pη : 0 ≤ P.η)
    (far : ∀ s, (ℓ : ℝ) ^ (-d) ≤ ∏ t ∈ {s}ᶜ, ‖w s - w t‖) (pθ : 0 < θ) (l : n ≤ P.n) (mass : θ ≤ δ * (P.n - n) * P.η)
    (deep : θ ≤ Θ - 2 * d * P.η) (le : ∀ s, (A P (P.thin fun _ => w s)).len Θ ≤ ρ) :
    n * ((A P (P.thin fun _ => x)).len θ / θ) ≤ P.n * ρ / (Θ - 2 * d * P.η) := by
  have one := Bop.one_lt.le
  have pos := one_pos.trans Bop.one_lt
  have r : (ℓ : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one (by simpa)
  have iw (s) : ‖w s‖ ≤ 1 := by simpa using add_le ((hw s).trans r) hx
  obtain ⟨𝕜, mx, mw⟩ := ((Coef.eventually_mem x).and (eventually_all.2 fun s => Coef.eventually_mem (w s))).exists
  choose Z z U u V v conj inv cong using fun i : σ => exists_companion ⌊P.η * σ.N i⌋₊ (by positivity) r hw fun s => sub_mem (mw s) mx
  simp only [sub_sub_sub_cancel_right] at inv
  have low := h.le_len (θ := θ) f ⟨mx, hx⟩ z l (C := (ℓ : ℝ) ^ (δ * (P.n - n))) (by positivity) fun i a b k => by
    rw [← idx_lt] at k
    grw [cong, pow_le_pow_of_le_one (by positivity) r (Nat.sub_le_sub_left k.le _), ← Nat.sub_mul]
    rw [← Real.rpow_mul_natCast pos.le, ← Real.rpow_mul_natCast pos.le, ← Real.rpow_add pos]
    refine Real.rpow_le_rpow_of_exponent_le one ?_
    have q : 0 ≤ δ * (P.n - n) := mul_nonneg pδ (by simpa)
    push_cast [l]
    nlinarith [mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (P.η * σ.N i)).le q, mul_le_mul_of_nonneg_right mass (Nat.cast_nonneg (σ.N i))]
  have I : IsInt (P := P) fun i => x • 1 + Z i := ⟨𝕜, fun i => add_mem (by rw [smul_one_eq_diagonal]; exact diagonal_mem fun _ => ⟨mx, hx⟩) (z i)⟩
  have N := h.norm_le f I
  have E := h.exact f (isInt_thin iw) I ⟨𝕜, u⟩ fun i => by
    rw [mul_add, conj, ← diagonal_sub, ← smul_one_eq_diagonal]; simp [Stack.thin, add_mul, sub_mul]; abel
  generalize (A P fun i => x • 1 + Z i) = B at *
  let V' : P.Mat := fun i => V i * diagonal fun a => ((∏ t ∈ {a.1}ᶜ, (w a.1 - w t)) ^ (2 * ⌊P.η * σ.N i⌋₊))⁻¹
  have bound (i a b) : V' i a b ∈ 𝕜 ∧ ‖V' i a b‖ ≤ ((ℓ : ℝ) ^ (2 * d * P.η)) ^ σ.N i := by
    simp only [V', mul_diagonal]
    refine ⟨mul_mem (v i a b).1 (inv_mem (pow_mem (prod_mem fun _ _ => sub_mem (mw _) (mw _)) _)), ?_⟩
    grw [norm_mul, show ‖V i a b‖ ≤ 1 from (v i a b).2, one_mul, ← inv_pow, norm_pow, norm_inv, norm_prod, ← far]
    rw [Real.rpow_neg pos.le, inv_inv, ← Real.rpow_mul_natCast pos.le, ← Real.rpow_mul_natCast pos.le]
    refine Real.rpow_le_rpow_of_exponent_le one ?_
    push_cast; grw [Nat.floor_le (by positivity)]; exact le_of_eq (by ring)
  have e : ordOp K P.chart V' * ordOp K P.chart U = 1 := by
    rw [← ordOp_mul _ (.of_le 𝕜 (.of_forall bound)) (.of_int 𝕜 u), ordOp_eq_one, ← f.one]
    refine congrArg _ (funext fun i => mul_eq_one_comm.1 ?_)
    rw [← mul_assoc, inv, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg _ (funext fun a => mul_inv_cancel₀ (pow_ne_zero _ (norm_pos_iff.1 (by grw [norm_prod, ← far]; positivity))))
  have up : B.len (Θ - 2 * d * P.η) ≤ (A P (P.thin w)).len Θ := by
    rw [← one_mul B, ← e, mul_assoc, ← E]
    exact (len_mul_le (norm_ordOp_le _ (by positivity) (.of_forall fun i a b => (bound i a b).2)) ..).trans (len_mul_le_left (IsInt.norm_le ⟨𝕜, u⟩) ..)
  have s : ∑ s : Fin P.n, ordOp K P.chart (fun _ => blocks Cl _ _ (· = s)) = 1 := by
    rw [← ordOp_sum _ fun _ _ => (isInt_blocks ..).ordinary, ordOp_eq_one, ← f.one]
    congr 1; ext i a b; simp [Matrix.sum_apply, blocks, diagonal_apply, one_apply, Fin.val_inj]
  have sum : P.n * (A P (P.thin w)).len Θ ≤ P.n * ρ := by
    rw [← one_mul (A P _), ← s, Finset.sum_mul]
    grw [le_sum_of_subadditive (Bop.len · Θ) (by simp) (len_add_le · · Θ), Finset.mul_sum]
    simpa [h.len_block f iw] using sum_le_card_nsmul univ _ _ fun s _ => le s
  have mono := matLen_div_mono (M := .of fun _ _ : Unit => B) (fun _ _ => N) pθ deep
  simp only [← len_eq_matLen] at mono
  have := pθ.trans_le deep
  grw [← mul_div_assoc, low, mul_div_assoc, mono, up, ← mul_div_assoc, sum]

end IsNatural

def IsTame (σ : Scale) (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K] (Θ : ℝ) (L : ℝ → Cl → ℝ) : Prop :=
  ∀ x : Cl, ‖x‖ ≤ 1 → ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β) (S : Set Site) (A : ∀ P : Stack σ, P.Mat → Matrix α β (Bop K)),
    S.Countable ∧ (∀ u v, IsNatural S (A · · u v)) ∧ ∀ θ ∈ Set.Ioc 0 Θ, ∀ ε > 0, ∀ᶠ η in 𝓝[>] 0, ∀ P : Stack σ, P.η = η → P.Fits K S →
      L θ x ≤ matLen (A P (P.thin fun _ => x)) θ + ε ∧ ∀ w, ‖w‖ ≤ 1 → matLen (A P (P.thin fun _ => w)) θ ≤ L θ w + ε

end SteinbergForms.Sheets.Zeros
