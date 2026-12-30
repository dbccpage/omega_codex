import Gln.GaussianModel.Varieties.Transfer.LatticeTermDimension
import Gln.GaussianModel.Varieties.Transfer.ApproximateIsomorphism
noncomputable section
namespace GaussianVarieties.Transfer
open Matrix GaussianCohomology Filter Topology Module
open Fintype (card)
open scoped Kronecker
variable {I B K Λ J α β γ β' γ' V : Type} [CommRing B] [Field K] [Ring Λ] [Fintype J] [Fintype α] [Fintype β] [Fintype γ] [Fintype β'] [Fintype γ'] [Fintype V] [DecidableEq V]

def stack (A : V → Matrix β γ Λ) : Matrix (V × β) (V × γ) Λ := of fun p q => if p.1 = q.1 then A p.1 p.2 q.2 else 0

theorem stack_const (A : Matrix β γ Λ) : (1 : Matrix V V Λ) ⊗ₖ A = stack fun _ => A := by ext; simp [stack, one_apply]

theorem range_stack (A : V → Matrix β γ Λ) : Nonempty ((stack A).vecMulLinear.range ≃ₗ[Λ] ∀ v, (A v).vecMulLinear.range) := by
  let i : (∀ v, (A v).vecMulLinear.range) →ₗ[Λ] V × γ → Λ := ⟨⟨fun x p => (x p.1).1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have e (x) : x ᵥ* stack A = i fun v => (A v).vecMulLinear.rangeRestrict (x ⟨v, ·⟩) := by ext; simp [i, stack, vecMul, dotProduct, Fintype.sum_prod_type]
  refine ⟨LinearEquiv.ofEq _ i.range (le_antisymm ?_ ?_) ≪≫ₗ (LinearEquiv.ofInjective i fun _ _ e => by ext v c; exact congr($e (v, c))).symm⟩ <;> rintro _ ⟨x, rfl⟩
  · exact ⟨_, (e x).symm⟩
  · choose y h using fun v => (x v).2
    exact ⟨y.uncurry, (e _).trans (congrArg i (funext fun v => Subtype.ext (h v)))⟩

theorem rank_stack (A : V → Matrix β γ K) : (stack A).rank = ∑ v, (A v).rank := by simp [rank_rows, (range_stack A).some.finrank_eq, finrank_pi_fintype]

theorem Small.factor {ι κ : Type} {A : Matrix ι κ B} {r} : Small r A → r ≤ Fintype.card V → ∃ (P : Matrix ι V B) (Q : Matrix V κ B), P * Q = A := fun ⟨μ, _, P, Q, c, e⟩ l => by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (Nat.cast_le.1 (c.trans l))
  have : (1 : Matrix V V B).submatrix f id * (1 : Matrix V V B).submatrix id f = 1 := by ext; simp [mul_apply, one_apply]
  exact ⟨P * (1 : Matrix V V B).submatrix f id, (1 : Matrix V V B).submatrix id f * Q, by rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Q, this, Matrix.one_mul, e]⟩

variable (B Λ) in
structure Action (l : Ultrafilter I) (Ω : I → Type) [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] where
  act : (∀ i, Matrix (Ω i) (Ω i) B) →+* Λ
  congr {a b} : (∀ᶠ i in l, a i = b i) → act a = act b

variable [Norm Λ] [Neumann Λ]

theorem mrank_stack (A : V → Matrix β γ Λ) : mrank (stack A) = ∑ v, mrank (A v) := (realModuleDim_congr (range_stack A).some).trans (realModuleDim_pi _)

theorem mrank_sum_le {A : J → Matrix β γ Λ} {ε} (h : ∀ j, mrank (A j) ≤ ε) : mrank (∑ j, A j) ≤ card J * ε := by
  rw [← Finset.card_univ]
  induction (Finset.univ : Finset J) using Finset.cons_induction with
  | empty => simp
  | cons j s _ ih => grw [Finset.sum_cons, mrank_add_le, h, ih]; simp [add_mul, add_comm]

theorem exists_normal (A : Matrix β γ K) : ∃ (P : Matrix β (Fin A.rank) K) (Q : Matrix (Fin A.rank) γ K) (P' : Matrix (Fin A.rank) β K) (Q' : Matrix γ (Fin A.rank) K),
    A = P * Q ∧ 1 = P' * A * Q' := by
  classical
  let e := (finBasis K A.mulVecLin.range).equivFun
  let p := e.toLinearMap ∘ₗ A.mulVecLin.rangeRestrict
  let i := A.mulVecLin.range.subtype ∘ₗ e.symm.toLinearMap
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (by simp [p, LinearMap.range_comp])
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (by simp [i, LinearMap.ker_comp])
  have a : A = i.toMatrix' * p.toMatrix' := by rw [← LinearMap.toMatrix'_comp]; ext; simp [i, p]
  have b : 1 = r.toMatrix' * (i.toMatrix' * p.toMatrix') * s.toMatrix' := by simp [← LinearMap.toMatrix'_comp, LinearMap.comp_assoc, hs, hr]
  rw [← a] at b
  exact ⟨_, _, _, _, a, b⟩

theorem rank_map {K' : Type} [Field K'] (φ : K →+* K') (A : Matrix β γ K) : (A.map φ).rank = A.rank := by
  obtain ⟨P, Q, P', Q', a, b⟩ := exists_normal A
  refine (congr(rank (map $a φ)).trans_le ?_).antisymm (le_trans (by simp) (congr(rank (map $b φ)).trans_le ?_)) <;> simp only [Matrix.map_mul]
  · grw [rank_mul_le_left, rank_le_card_width]; simp
  · grw [rank_mul_le_left, rank_mul_le_right]

theorem mrank_scalar (φ : K →+* Λ) (A : Matrix β γ K) : mrank (A.map φ) = A.rank := by
  obtain ⟨P, Q, P', Q', a, b⟩ := exists_normal A
  refine (congr(mrank (map $a φ)).trans_le ?_).antisymm (le_trans (by simp) (congr(mrank (map $b φ)).trans_le ?_)) <;> simp only [Matrix.map_mul]
  · grw [mrank_mul_le_left, mrank_le_width]; simp
  · grw [mrank_mul_le_left, mrank_mul_le_right]

namespace Action
variable {l : Ultrafilter I} {Ω : I → Type} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] (𝒜 : Action B Λ l Ω) {ε ε' κ : ℝ} {A A' : ∀ i, Matrix (β × Ω i) (γ × Ω i) B}

def blocks (A : ∀ i, Matrix (β × Ω i) (γ × Ω i) B) : Matrix β γ Λ := of fun b c => 𝒜.act fun i => (A i).submatrix (b, ·) (c, ·)

theorem blocks_congr (h : ∀ᶠ i in l, A i = A' i) : 𝒜.blocks A = 𝒜.blocks A' := ext fun _ _ => 𝒜.congr (h.mono fun _ e => by rw [e])

theorem blocks_sub : (𝒜.blocks fun i => A i - A' i) = 𝒜.blocks A - 𝒜.blocks A' := ext fun _ _ => Eq.trans rfl (map_sub 𝒜.act _ _)

theorem blocks_mul {A' : ∀ i, Matrix (γ × Ω i) (α × Ω i) B} : (𝒜.blocks fun i => A i * A' i) = 𝒜.blocks A * 𝒜.blocks A' := by
  ext; simp only [blocks, mul_apply, of_apply, ← map_mul, ← map_sum]; congr 1; ext; simp [Matrix.sum_apply, mul_apply, Fintype.sum_prod_type]

theorem blocks_one [DecidableEq β] : 𝒜.blocks (fun _ => 1) = (1 : Matrix β β Λ) := by
  ext b c; rw [one_apply, ← map_one 𝒜.act, ← map_zero 𝒜.act, ← apply_ite]; refine congrArg 𝒜.act ?_; ext; split_ifs <;> simp [one_apply, *]

variable (V) in
def many (A : ∀ i, Matrix (β × Ω i) (γ × Ω i) B) (i) : Matrix ((V × β) × Ω i) ((V × γ) × Ω i) B := (1 ⊗ₖ A i).submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)

theorem blocks_many : 𝒜.blocks (many V A) = stack fun _ => 𝒜.blocks A := by
  ext b c; simp only [stack, blocks, of_apply]; rw [← map_zero 𝒜.act, ← apply_ite]; congr 1; ext; split_ifs <;> simp [many, *]

theorem le_of_fractions {x y z : ℝ} (pos : 0 ≤ κ) (hy : 0 ≤ y) (h : ∀ m n : ℕ, n * κ < m → n * x ≤ n * z + m * y) : x ≤ z + κ * y := by
  by_contra! lt
  obtain ⟨n, hn⟩ := exists_lt_nsmul (sub_pos.2 lt) y
  have := h _ n (Nat.lt_succ_floor _)
  grw [Nat.cast_succ, Nat.floor_le (by positivity)] at this
  rw [nsmul_eq_mul] at hn; linarith

theorem mrank_le (pos : 0 ≤ ε) (h : ∀ᶠ i in l, Small (ε * card (Ω i)) (A i)) : mrank (𝒜.blocks A) ≤ ε := by
  refine (le_of_fractions (z := 0) pos zero_le_one fun m n lt => ?_).trans (by simp)
  obtain ⟨P, k⟩ := skolem.1 <| h.mono fun i s => (((Small.card (A := (1 : Matrix (Fin n) (Fin n) B))).kronecker s).submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)).factor
    (V := Fin m × Ω i) (by simp [← mul_assoc]; gcongr)
  obtain ⟨Q, k⟩ := skolem.1 k
  have := (mrank_mul_le_left (𝒜.blocks P) (𝒜.blocks Q)).trans (mrank_le_width _)
  rw [← blocks_mul, 𝒜.blocks_congr (A' := many _ A) k, blocks_many, mrank_stack] at this
  simpa using this

def rank (f : J → α → Λ) (Q : ∀ i, J → Matrix (β × Ω i) (γ × Ω i) B) : ℝ := mrank (of fun (p : α × β) (q : J × γ) => 𝒜.blocks (Q · q.1) p.2 q.2 * f q.1 p.1)

variable {𝒜} {f : J → α → Λ} {Q : ∀ i, J → Matrix (β × Ω i) (γ × Ω i) B} {Q' : ∀ i, J → Matrix (β' × Ω i) (γ' × Ω i) B}

theorem rank_many : (𝒜.rank f fun i j => many V (Q · j) i) = card V * 𝒜.rank f Q := by
  let e (α β : Type) : α × V × β ≃ V × α × β := ⟨fun (a, v, b) => (v, a, b), fun (v, a, b) => (a, v, b), fun _ => rfl, fun _ => rfl⟩
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, rank, rank, ← mrank_stack, ← mrank_submatrix (stack _) (e ..) (e ..)]
  congr 1; ext; simp [blocks_many, stack, e]

variable (comm : ∀ a j p, Commute (𝒜.act a) (f j p))
include comm

theorem rank_le (pos : 0 ≤ ε) (h : ∀ᶠ i in l, Below (ε * card (Ω i)) (Q i) (Q' i)) : 𝒜.rank f Q ≤ 𝒜.rank f Q' + card J * ε := by
  classical
  obtain ⟨G, h⟩ := skolem.1 h
  choose H h using fun j => skolem.1 (h.mono fun _ h => h j)
  let F (j) : Matrix (α × β) β Λ := of fun p b => if b = p.2 then f j p.1 else 0
  let D (j) : Matrix γ (J × γ) Λ := of fun c q => if (j, c) = q then 1 else 0
  have key (A : J → Matrix β γ Λ) (A' : J → Matrix β' γ' Λ) (G : Matrix β β' Λ) (H : J → Matrix γ' γ Λ) (E : J → Matrix β γ Λ) (e : ∀ j, A j = G * A' j * H j + E j)
      (hH : ∀ j a b c, f j a * H j b c = H j b c * f j a) (hE : ∀ j a b c, f j a * E j b c = E j b c * f j a) :
      (of fun (p : α × β) (q : J × γ) => A q.1 p.2 q.2 * f q.1 p.1) =
        stack (fun _ : α => G) * (of fun (p : α × β') (q : J × γ') => A' q.1 p.2 q.2 * f q.1 p.1) * stack H + ∑ j, F j * E j * D j := by
    ext ⟨a, b⟩ ⟨j, c⟩
    simp [F, D, e, Matrix.sum_apply, mul_apply, stack, Fintype.sum_prod_type, ite_and, add_mul, Finset.sum_mul, mul_assoc, hH, hE]
  rw [rank, key (fun j => 𝒜.blocks (Q · j)) (fun j => 𝒜.blocks (Q' · j)) (𝒜.blocks G) (fun j => 𝒜.blocks (H j)) (fun j => 𝒜.blocks fun i => Q i j - G i * Q' i j * H j i)
    (by simp [blocks_sub, blocks_mul]) (fun _ _ _ _ => (comm ..).symm) fun _ _ _ _ => (comm ..).symm]
  grw [mrank_add_le, mrank_mul_le_left, mrank_mul_le_right]
  refine add_le_add le_rfl (mrank_sum_le fun j => ?_)
  grw [mrank_mul_le_left, mrank_mul_le_right, 𝒜.mrank_le pos (h j)]

theorem compare {ι ι' : I → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] {q : ∀ i, J → Matrix (ι i) (ι' i) B} {V W : I → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)]
    [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (W i)] (p : 0 ≤ ε) (p' : 0 ≤ ε') (pos : 0 < κ) (t : Tendsto (fun i => (card (V i) / card (W i) : ℝ)) l (𝓝 κ))
    (h : ∀ᶠ i in l, Below (ε * card (Ω i)) (Q i) (copies (V i) (q i)) ∧ Below (ε' * card (Ω i)) (copies (W i) (q i)) (Q' i)) :
    𝒜.rank f Q ≤ card J * ε + κ * (𝒜.rank f Q' + card J * ε') := by
  refine le_of_fractions pos.le (add_nonneg (mrank_nonneg _) (by positivity)) fun m n lt => ?_
  have := rank_le comm (ε := n * ε + m * ε') (Q := fun i j => many (Fin n) (Q · j) i) (Q' := fun i j => many (Fin m) (Q' · j) i) (by positivity) ?_
  · simp only [rank_many, Fintype.card_fin] at this; linarith
  filter_upwards [h, t.eventually_const_lt pos, (t.const_mul (n : ℝ)).eventually_le_const lt] with i ⟨a, b⟩ pos le
  rw [← mul_div_assoc, div_le_iff₀ (lt_of_le_of_ne (by simp) fun z => by simp [← z] at pos)] at le
  refine (((((a.copies (Fin n)).right (.of_mul (W := W i) (m := m) (mod_cast le))).trans (b.copies (Fin m))).left (.of_eq (Equiv.prodAssoc ..) (Equiv.prodAssoc ..) fun _ _ _ => rfl)).right
    (.of_eq (Equiv.prodAssoc ..).symm (Equiv.prodAssoc ..).symm fun _ _ _ => rfl)).mono (by simp; linarith)

end Action
end GaussianVarieties.Transfer
