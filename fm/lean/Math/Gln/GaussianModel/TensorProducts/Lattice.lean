import Gln.GaussianModel.TensorProducts.FibreProductData

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.𝔸 Grand.Limit Matrix
open scoped ContDiff
export FormsAsCovers.Graph (timesAt)

variable {n : ℕ} {ι : Type}

def IsSmall (Q : ℝ) (g : GL (Fin n) ℝ) : Prop := ∀ i j, |g.1 i j| ≤ Q ∧ |g⁻¹.1 i j| ≤ Q

def HasDen (d : ℕ) (h : GL (Fin n) 𝔸) : Prop := ∀ i j, d * (h.1 i j).2 ∈ Zhat ∧ d * (h⁻¹.1 i j).2 ∈ Zhat

structure Framed (S : Set ℕ) (Q : ℝ) (h : GL (Fin n) 𝔸) : Prop where
  real (i j) : |(h.1 i j).1| ≤ Q ∧ |(h⁻¹.1 i j).1| ≤ Q
  den : ∃ d ∈ S, d ≤ Q ∧ HasDen d h

def away (c : Chain n) : Set ℕ := {d | d ≠ 0 ∧ c.zp d = 0}

structure At (c : Chain n) (h : GL (Fin n) 𝔸) : Prop where
  den : ∃ d ∈ away c, HasDen d h
  stays : Stays (h⁻¹ • c)
  accurate {N} : N ∈ away c → FormsAsCovers.Tube.Accurate (h⁻¹ • c) N

def Reaches (Q : ℝ) (c : Chain n) (σ : ℝ) : Prop := ∃ g : GL (Fin n) ℝ, IsSmall Q g ∧ Stays ((Chain.join g 1)⁻¹ • c) ∧ position (Chain.join g 1) = σ

def finish (c : Chain n) (σ : ℝ) : ℝ := sSup (timesAt c σ)

open Classical in
def valueAt (F : GL (Fin n) 𝔸 → ℂ) (c : Chain n) (σ : ℝ) : ℂ := if h : ∃ h, At c h ∧ position h = σ then F h.choose else 0

def weight (F : GL (Fin n) 𝔸 → ℂ) (c : Chain n) : ℂ := ∑ᶠ σ, valueAt F c σ

def HasLevel (M : ℕ) (F : GL (Fin n) 𝔸 → ℂ) : Prop := ∀ k : GL (Fin n) Zhat, (∀ i j, (M : Zhat) ∣ (k.1 - 1) i j) → ∀ h, F (Chain.join 1 k * h) = F h

structure IsWeight (M : ℕ) (Q : ℝ) (F : GL (Fin n) 𝔸 → ℂ) : Prop where
  right (h) (γ : GL (Fin n) ℚ) : F (h * ratGL γ) = F h
  level : HasLevel M F
  bound (h) : ‖F h‖ ≤ Q
  lipschitz (g : GL (Fin n) ℝ) (h) (ε : ℝ) : 0 ≤ ε → ε ≤ Q⁻¹ → (∀ i j, |(g.1 - 1) i j| ≤ ε) → ‖F (Chain.join g 1 * h) - F h‖ ≤ Q * ε
  support {h} : F h ≠ 0 → ∃ g k γ, IsSmall Q g ∧ h = Chain.join g k * ratGL γ

structure Weights (R : ι → ℝ) (S : ι → Set ℕ) (α : ι → ℝ) (F : ι → GL (Fin n) 𝔸 → ℂ) : Prop where
  out : ∃ Q : ι → ℝ, Bounded R Q ∧ ∀ i, ∃ M ∈ S i, M ≤ Q i ∧ IsWeight M (Q i) (F i)
  short {i h} : F i h ≠ 0 → |position h - α i| ≤ 1 / 4

def IsUnipotent {K : Type*} [CommRing K] (u : Matrix (Fin n) (Fin n) K) : Prop := u.BlockTriangular id ∧ ∀ i, u i i = 1

theorem diag_mul_of_triangular {K : Type*} [CommRing K] {u v : Matrix (Fin n) (Fin n) K} (a : u.BlockTriangular id) (b : v.BlockTriangular id) (i) :
    (u * v) i i = u i i * v i i :=
  Fintype.sum_eq_single i fun _ h => h.lt_or_gt.elim (fun l => mul_eq_zero_of_left (a l) _) fun l => mul_eq_zero_of_right _ (b l)

variable (n) in
def unipotents (K : Type*) [CommRing K] : Subgroup (GL (Fin n) K) where
  carrier := {u | IsUnipotent u.1}
  one_mem' := ⟨blockTriangular_one, by simp⟩
  mul_mem' a b := ⟨a.1.mul b.1, fun i => (diag_mul_of_triangular a.1 b.1 i).trans (by rw [a.2, b.2, one_mul])⟩
  inv_mem' {u} a := by
    have := u.invertible
    have b : u⁻¹.1.BlockTriangular id := by simpa using blockTriangular_inv_of_blockTriangular a.1
    exact ⟨b, fun i => by simpa only [u.mul_inv, one_apply_eq, a.2, one_mul] using (diag_mul_of_triangular a.1 b i).symm⟩

def superTrace {K : Type*} [CommRing K] (u : Matrix (Fin n) (Fin n) K) : K := ∑ i : Fin n, ∑ j : Fin n, if j.1 = i.1 + 1 then u i j else 0

def poincare (W : GL (Fin n) 𝔸 → ℂ) (h : GL (Fin n) 𝔸) : ℂ := ∑' γ : GL (Fin n) ℚ ⧸ unipotents n ℚ, W (h * ratGL γ.out)

def germ (W : GL (Fin n) 𝔸 → ℂ) (h : GL (Fin n) 𝔸) (x : Fin n → Fin n → ℝ) : ℂ :=
  if z : (1 + of x).det = 0 then 0 else W (Chain.join (.mkOfDetNeZero _ z) 1 * h)

structure MildSmooth (R : ι → ℝ) (W : ι → GL (Fin n) 𝔸 → ℂ) : Prop where
  contDiff (i h) : ContDiffAt ℝ ∞ (germ (W i) h) 0
  bound : ∃ Q : ι → ℝ, Bounded R Q ∧ ∀ k : ℕ, ∃ C, ∀ i h, ‖iteratedFDeriv ℝ k (germ (W i) h) 0‖ ≤ C * big (Q i) ^ (k + 1)

structure WhittakerWeightExpansion (R : ι → ℝ) (S : ι → Set ℕ) (α : ι → ℝ) (W : ι → GL (Fin n) 𝔸 → ℂ) : Prop where
  twist (i h) {u} : u ∈ unipotents n 𝔸 → W i (h * u) = psi (superTrace u.1) * W i h
  level : ∃ Q : ι → ℝ, Bounded R Q ∧ ∀ i, ∃ M ∈ S i, M ≤ Q i ∧ HasLevel M (W i)
  smooth : MildSmooth R W
  short {i h} : W i h ≠ 0 → |position h - α i| ≤ 1 / 4
  tail : ∃ Q δ : ι → ℝ, Bounded R Q ∧ Negligible R δ ∧ ∀ i h (s : Finset (GL (Fin n) ℚ ⧸ unipotents n ℚ)),
    (∀ γ ∈ s, ∀ u ∈ unipotents n 𝔸, ¬Framed (S i) (Q i) (h * ratGL γ.out * u)) → ∑ γ ∈ s, ‖W i (h * ratGL γ.out)‖ ≤ δ i

def Expands (R : ι → ℝ) (S : ι → Set ℕ) (α : ι → ℝ) (K : ι → Set (Fin n → 𝔸)) (F : ι → GL (Fin n) 𝔸 → ℂ) : Prop :=
  ∃ W, WhittakerWeightExpansion R S α W ∧ (∀ i h (j : Fin n), W i h ≠ 0 → j.1 + 1 = n → h⁻¹.1 j ∈ K i) ∧
    ∃ δ : ι → ℝ, Negligible R δ ∧ ∀ i h, ‖F i h - poincare (W i) h‖ ≤ δ i

def covectors (u : Euc (Fin n)) (r : ℝ) : Set (Fin n → 𝔸) := {l | ‖real l - u‖ ≤ r ∧ finite l ∈ lattice (Fin n) 1}

structure Series (R : ι → ℝ) (N : ι → ℕ) (S : ι → Set ℕ) (H α : ι → ℝ) (W : ι → GL (Fin n) 𝔸 → ℂ) : Prop where
  twist (i h) {u} : u ∈ unipotents n 𝔸 → W i (h * u) = psi (superTrace u.1) * W i h
  level (i) : HasLevel (N i) (W i)
  smooth : MildSmooth R W
  short {i h} : W i h ≠ 0 → |position h - α i| ≤ 1 / 4
  tail : ∃ δ : ι → ℝ, Negligible R δ ∧ ∀ i h (s : Finset (GL (Fin n) ℚ ⧸ unipotents n ℚ)),
    (∀ γ ∈ s, ∀ u ∈ unipotents n 𝔸, ¬Framed (S i) (H i) (h * ratGL γ.out * u)) → ∑ γ ∈ s, ‖W i (h * ratGL γ.out)‖ ≤ δ i

def Cuspidal (R : ι → ℝ) (N : ℕ) (α : ι → ℝ) (F : ι → GL (Fin n) 𝔸 → ℂ) : Prop := ∀ K : ι → ℝ, Bounded R K → ∃ H : ι → ℝ, Bounded R H ∧
  ∀ (κ : Type) (e : κ → ι) (u : κ → Euc (Fin n)) (r : κ → ℝ), (∀ k, 0 < r k ∧ 4 * r k ≤ (K (e k))⁻¹ ∧ (K (e k))⁻¹ ≤ ‖u k‖ ∧ ‖u k‖ ≤ K (e k)) →
    Bounded (fun k => R (e k)) (fun k => (r k)⁻¹) →
    ∃ W, Series (fun k => R (e k)) (fun _ => N) (fun _ => {0}ᶜ) (fun k => H (e k)) (fun k => α (e k)) W ∧
      (∀ k h (j : Fin n), W k h ≠ 0 → j.1 + 1 = n → h⁻¹.1 j ∈ covectors (u k) (2 * r k)) ∧
      ∃ δ : κ → ℝ, Negligible (fun k => R (e k)) δ ∧ ∀ k h, (F (e k) h ≠ 0 → ∃ l : Fin n → ℚ, rat l ᵥ* h⁻¹.1 ∈ covectors (u k) (r k) ∧
        ∀ l', rat l' ᵥ* h⁻¹.1 ∈ covectors (u k) (2 * r k) → l' = l) → ‖F (e k) h - poincare (W k) h‖ ≤ δ k

end GaussianTensorProducts
