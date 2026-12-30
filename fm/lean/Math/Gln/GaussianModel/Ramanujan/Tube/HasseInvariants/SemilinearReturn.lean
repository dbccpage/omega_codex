import Mathlib

noncomputable section
namespace RamanujanBound.Tube.Hasse
open Matrix
variable {S S' : Type} [CommRing S] [CommRing S'] {m : ℕ}

abbrev Mat (m : ℕ) (S : Type) := Matrix (Fin (m + 1)) (Fin (m + 1)) S

def off : Mat m S := diagonal fun i => if i = 0 then 0 else 1

@[simp] theorem off_map (f : S →+* S') : (off : Mat m S).map f = off := by simp [off]
@[simp] theorem off_transpose : (off : Mat m S)ᵀ = off := diagonal_transpose _
theorem off_mulVec (w : Fin (m + 1) → S) (i) : (off *ᵥ w) i = if i = 0 then 0 else w i := by simp [off, mulVec_diagonal]
theorem off_eq_self {w : Fin (m + 1) → S} (h : w 0 = 0) : off *ᵥ w = w := by ext i; simp +contextual [off_mulVec, h]
@[simp] theorem off_single : off *ᵥ (Pi.single 0 1 : Fin (m + 1) → S) = 0 := by ext i; simp +contextual [off_mulVec, -mulVec_single]
theorem off_dot (v w : Fin (m + 1) → S) : off *ᵥ v ⬝ᵥ w = v ⬝ᵥ off *ᵥ w := by simp [dotProduct, off_mulVec]

theorem eq_of_off {w : Fin (m + 1) → S} (h : off *ᵥ w = 0) : w = w 0 • Pi.single 0 1 := by
  ext i; by_cases z : i = 0
  · simp [z]
  · simpa [off_mulVec, z] using congr($h i)

variable (σ ρ ρ' : S →+* S) (N U V : Mat m S)

def semi : (Fin (m + 1) → S) →ₛₗ[σ] Fin (m + 1) → S where
  toFun w := N *ᵥ (σ ∘ w)
  map_add' v w := by rw [← mulVec_add]; congr 1; ext; simp
  map_smul' c w := by rw [← mulVec_smul]; congr 1; ext; simp

theorem semi_apply (w) : semi σ N w = N *ᵥ (σ ∘ w) := rfl

theorem comp_mulVec (f : S →+* S') (w) : f ∘ (N *ᵥ w) = N.map f *ᵥ (f ∘ w) := funext (f.map_mulVec N w)
theorem comp_single (f : S →+* S') : f ∘ (Pi.single 0 1 : Fin (m + 1) → S) = Pi.single 0 1 := by ext; simp [Pi.single_apply]

def after (l : ℕ) (w : Fin (m + 1) → S) : S := (semi σ N)^[l] w 0

@[simp] theorem after_zero (w) : after σ N 0 w = w 0 := rfl
theorem after_succ (l : ℕ) (w) : after σ N (l + 1) w = after σ N l (semi σ N w) := rfl
@[simp] theorem after_null (l : ℕ) : after σ N l 0 = 0 := by simp [after, iterate_map_zero]
theorem after_add (l : ℕ) (v w) : after σ N l (v + w) = after σ N l v + after σ N l w := by simp [after]

theorem after_smul (l : ℕ) (c : S) (w) : after σ N l (c • w) = σ^[l] c * after σ N l w := by
  induction l generalizing c w <;> simp [after_succ, *]

def amp (a : ℕ) : S := after σ N a (N *ᵥ Pi.single 0 1)

theorem returnCoeff_eq_after (a : ℕ) : amp σ N a = after σ N (a + 1) (Pi.single 0 1) := by rw [after_succ, semi_apply, comp_single, amp]

theorem map_returnCoeff {σ' : S' →+* S'} (f : S →+* S') (h : ∀ x, f (σ x) = σ' (f x)) (a : ℕ) : f (amp σ N a) = amp σ' (N.map f) a := by
  have (w : Fin (m + 1) → S) : f (after σ N a w) = after σ' (N.map f) a (f ∘ w) := by
    induction a generalizing w with
    | zero => rfl
    | succ a ih => simp only [after_succ, ih, semi_apply, comp_mulVec]; simp only [Function.comp_def, h]
  simp only [amp, this, comp_mulVec, comp_single]

theorem returnCoeff_conj {P Q : Mat m S} {α β : S} {a : ℕ} (p : ∀ w, (P *ᵥ w) 0 = α * w 0) (q : Q *ᵥ Pi.single 0 1 = β • Pi.single 0 1)
    (qp : ∀ w, w 0 = 0 → off *ᵥ Q *ᵥ P.map σ *ᵥ w = w) (z : ∀ i < a, amp σ N i = 0) :
    amp σ (P * N * Q) a = α * σ^[a] β * amp σ N a := by
  have (j) (h : j ≤ a) : ∃ w, (semi σ (P * N * Q))^[j] ((P * N * Q) *ᵥ Pi.single 0 1) = P *ᵥ w ∧
      ∀ l, l + j ≤ a → after σ N l w = σ^[l + j] β * amp σ N (l + j) := by
    induction j with
    | zero => exact ⟨β • N *ᵥ Pi.single 0 1, by simp only [← mulVec_mulVec, q, mulVec_smul]; rfl, fun l _ => after_smul ..⟩
    | succ j ih =>
      obtain ⟨w, e, k⟩ := ih (by omega)
      have o : (σ ∘ w) 0 = 0 := by simpa [z j h] using congr(σ $(k 0 (by omega)))
      have d := eq_of_off (w := Q *ᵥ P.map σ *ᵥ (σ ∘ w) - σ ∘ w) (by rw [mulVec_sub, qp _ o, off_eq_self o, sub_self])
      refine ⟨N *ᵥ Q *ᵥ P.map σ *ᵥ (σ ∘ w), ?_, fun l h => ?_⟩
      · rw [Function.iterate_succ_apply', e]; simp only [semi_apply, comp_mulVec, ← mulVec_mulVec]
      rw [eq_add_of_sub_eq d, mulVec_add, mulVec_smul, after_add, after_smul, ← amp, z l (by omega), mul_zero, zero_add, ← semi_apply,
        ← after_succ, k _ (by omega), add_right_comm, add_assoc]
  obtain ⟨w, e, k⟩ := this a le_rfl
  rw [amp, after, e, p, mul_assoc]; simpa using congr(α * $(k 0 (by simp)))

def hasse (a : ℕ) : S := amp (ρ.comp ρ') (U * off * V.map ρ) a

theorem semi_comp (w) : semi (ρ.comp ρ') (U * off * V.map ρ) w = semi ρ U (off *ᵥ semi ρ' V w) := by
  simp only [semi_apply, comp_mulVec, off_map, ← mulVec_mulVec]; rfl

theorem map_hasse {τ τ' : S' →+* S'} (f : S →+* S') (h : ∀ x, f (ρ x) = τ (f x)) (h' : ∀ x, f (ρ' x) = τ' (f x)) (a : ℕ) :
    f (hasse ρ ρ' U V a) = hasse τ τ' (U.map f) (V.map f) a := by
  rw [hasse, map_returnCoeff (σ' := τ.comp τ') _ _ _ (by simp [h, h'])]; simp [hasse, Function.comp_def, h]

theorem hasse_conj {P P' Q R T : Mat m S} {a : ℕ} (inv : P' * P = 1) (p : ∀ j : Fin m, P 0 j.succ = 0) (q : off * Q = P'.map ρ' * off)
    (q₀ : Q 0 0 = ρ' (P' 0 0)) (r : R * off * T.map ρ = off) (z : ∀ i < a, hasse ρ ρ' U V i = 0) :
    hasse ρ ρ' (P * U * R) (T * V * Q) a = P 0 0 * (ρ.comp ρ')^[a + 1] (P' 0 0) * hasse ρ ρ' U V a := by
  have e : P * U * R * off * (T * V * Q).map ρ = P * (U * (R * off * T.map ρ) * V.map ρ) * Q.map ρ := by simp only [Matrix.map_mul, mul_assoc]
  have q : off * Q.map ρ = P'.map (ρ.comp ρ') * off := by simpa using congr(($q).map ρ)
  rw [hasse, e, r]
  refine returnCoeff_conj _ _ (by simp [mulVec, dotProduct, Fin.sum_univ_succ, p]) ((eq_of_off ?_).trans (by simp [q₀])) (fun w o => ?_) z
  · rw [mulVec_mulVec, q, ← mulVec_mulVec, off_single, mulVec_zero]
  rw [mulVec_mulVec, q, ← mulVec_mulVec, off_eq_self (by simp [mulVec, dotProduct, Fin.sum_univ_succ, p, o]), mulVec_mulVec,
    ← Matrix.map_mul, inv]; simp

theorem semi_dot {N N' : Mat m S} (h : N'ᵀ * N = 1) (v w) : semi σ N' v ⬝ᵥ semi σ N w = σ (v ⬝ᵥ w) := by
  rw [semi_apply, semi_apply, dotProduct_mulVec, vecMul_mulVec, h, vecMul_one, σ.map_dotProduct]

variable {k : Type} [Field k] {σ ρ ρ' : k →+* k} {N U V U' V' : Mat m k} {a b : ℕ}

theorem semi_injective {N' : Mat m k} (h : N'ᵀ * N = 1) : Function.Injective (semi σ N') :=
  (mulVec_injective_iff_isUnit.2 ((isUnit_transpose _).1 (.of_mul_eq_one _ h))).comp σ.injective.comp_left

theorem independent (z : ∀ i < a, amp σ N i = 0) (n : amp σ N a ≠ 0) (l : b ≤ a + 1) :
    LinearIndependent k fun i : Fin b => (semi σ N)^[i + 1] (Pi.single 0 1) := by
  induction b with
  | zero => exact linearIndependent_empty_type
  | succ b ih =>
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_succ_le_succ l)
    have e (i) : after σ N c ((semi σ N)^[i + 1] (Pi.single 0 1)) = amp σ N (c + i) := by
      rw [returnCoeff_eq_after, after, after, ← Function.iterate_add_apply, add_assoc]
    refine linearIndependent_finSucc'.2 ⟨ih (by omega), fun h => n ((e b).symm.trans ?_)⟩
    refine Submodule.span_induction (p := fun w _ => after σ N c w = 0) ?_ (by simp) (by simp +contextual [after_add]) (by simp +contextual [after_smul]) h
    rintro _ ⟨i, rfl⟩; exact (e i).trans (z _ (by simp))

theorem add_lt (sur : Function.Surjective ρ) (sur' : Function.Surjective ρ') (u : U'ᵀ * U = 1) (v : V'ᵀ * V = 1)
    (z : ∀ i < a, hasse ρ ρ' U V i = 0) (z' : ∀ j < b, hasse ρ' ρ V' U' j = 0) (n : hasse ρ ρ' U V a ≠ 0) : a + b < m := by
  have ind := independent z n le_rfl
  simp only [hasse, returnCoeff_eq_after, after] at z z' n
  obtain ⟨x, ex⟩ : ∃ x : ℕ → _, ∀ i, (semi (ρ.comp ρ') (U * off * V.map ρ))^[i] (Pi.single 0 1) = x i := ⟨_, fun _ => rfl⟩
  obtain ⟨y, ey⟩ : ∃ y : ℕ → _, ∀ i, (semi (ρ'.comp ρ) (V' * off * U'.map ρ'))^[i] (Pi.single 0 1) = y i := ⟨_, fun _ => rfl⟩
  simp only [ex, ey] at z z' n ind
  have sx (i) : x (i + 1) = semi ρ U (off *ᵥ semi ρ' V (x i)) := by simp only [← ex, Function.iterate_succ_apply', semi_comp]
  have sy (j) : y (j + 1) = semi ρ' V' (off *ᵥ semi ρ U' (y j)) := by simp only [← ey, Function.iterate_succ_apply', semi_comp]
  have step (i) (h : ∀ j ≤ b, semi ρ U' (y j) ⬝ᵥ off *ᵥ x i = 0) (j) (l : j ≤ b) : semi ρ U' (y j) ⬝ᵥ x (i + 1) = 0 := by
    rw [sx, semi_dot _ u, ← off_dot, map_eq_zero]
    obtain _ | j := j
    · rw [← ey, Function.iterate_zero_apply, off_single, zero_dotProduct]
    · rw [off_eq_self (z' j l), sy, semi_dot _ v, off_dot, h j (by omega), map_zero]
  have orth (i) (l : i ≤ a) : ∀ j ≤ b, semi ρ U' (y j) ⬝ᵥ x (i + 1) = 0 := by
    induction i with
    | zero => exact step _ fun j _ => by rw [← ex, Function.iterate_zero_apply, off_single, dotProduct_zero]
    | succ i ih => exact step _ (by rw [off_eq_self (z i l)]; exact ih (by omega))
  have ind' (c) (l : c ≤ b + 1) : LinearIndependent k fun j : Fin c => semi ρ U' (y j) := by
    induction c with
    | zero => exact linearIndependent_empty_type
    | succ c ih =>
      refine Fintype.linearIndependent_iff.2 ((sur.comp sur').comp_left.forall.2 fun g e => ?_)
      replace e : ∑ j, ρ' (g j) • y j = 0 := semi_injective (σ := ρ) u (by simpa using e)
      rw [Fin.sum_univ_succ] at e
      have g₀ : g 0 = 0 := by simpa [fun j : Fin c => z' j (by omega), ← ey 0] using congr($e 0)
      let w := ∑ j : Fin c, g j.succ • semi ρ U' (y j)
      have o := eq_of_off (w := w) (semi_injective (σ := ρ') v (by simpa [w, g₀, sy, mulVec_sum, mulVec_smul] using e))
      have : w ⬝ᵥ x (a + 1) = 0 := by simp [w, sum_dotProduct, fun j : Fin c => orth a le_rfl j (by omega)]
      rw [o] at this
      rw [show w 0 = 0 by simpa [n] using this, zero_smul] at o
      simpa [Fin.forall_fin_succ, g₀] using Fintype.linearIndependent_iff.1 (ih (by omega)) _ o
  have := rank_add_rank_le_card_of_mul_eq_zero (A := .of fun j : Fin (b + 1) => semi ρ U' (y j)) (B := (Matrix.of fun i : Fin (a + 1) => x (i + 1))ᵀ)
    (Matrix.ext fun j i => orth i i.is_le j j.is_le)
  rw [rank_transpose, LinearIndependent.rank_matrix (M := .of fun j : Fin (b + 1) => semi ρ U' (y j)) (ind' _ le_rfl),
    LinearIndependent.rank_matrix (M := .of fun i : Fin (a + 1) => x (i + 1)) ind] at this
  simp only [Fintype.card_fin] at this; omega

theorem hasse_eq_zero (sur : Function.Surjective ρ) (sur' : Function.Surjective ρ') (u : U'ᵀ * U = 1) (v : V'ᵀ * V = 1)
    (z : ∀ a b, a + b < m → hasse ρ ρ' U V a * hasse ρ' ρ V' U' b = 0) (a : ℕ) : hasse ρ ρ' U V a = 0 := by
  induction a using Nat.strong_induction_on with | _ a ih => ?_
  by_contra n
  have := add_lt (b := m - a) sur sur' u v ih (fun j l => by simpa [n] using z a j (by omega)) n
  omega

end RamanujanBound.Tube.Hasse
