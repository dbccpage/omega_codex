import Gln.GaussianModel.SteinbergRankThree.Generation.Transfer.FactorCell
import Gln.GaussianModel.SteinbergRankThree.Generation.LeafTests
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.Defs

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration
open Maass Half Lam Filter Function
open scoped NNReal

variable [Datum] {σ : Scale}

theorem splits_comp {P H κ κ' : Type} [Leaf P] [Fintype κ] {v : κ' → ℤ} {M : κ → κ' → ℤ} {ρ : σ → H → P → ℝ≥0} {τ} (h : Lam.Splits .univ v M ρ τ)
    (u : H → H) (φ : P ≃ P) (a : IsFn ⊥ φ) (b : IsFn ⊥ φ.symm) {f : σ → P → Cl} (m : IsMult f) (c : ∀ i, IsFn ⊥ (f i))
    (d : ∀ i, IsFn ⊥ fun z => (f i z)⁻¹) (n : ∀ i z, f i z ≠ 0) :
    Lam.Splits .univ v M (fun i g z => ‖f i z‖₊ * ρ i (u g) (φ z)) fun k i g z => ‖f i z‖₊ * τ k i (u g) (φ z) := by
  refine h.imp fun C h => h.mono fun 𝕜 h R T => ?_
  obtain ⟨R₁, r₁⟩ := a.exists_mapsTo R
  obtain ⟨t, l⟩ := m.le R
  obtain ⟨R', h⟩ := h R₁ (T - t)
  obtain ⟨R₂, r₂⟩ := b.exists_mapsTo R'
  refine ⟨R₂, fun g _ => ?_⟩
  filter_upwards [h (u g) trivial, l] with i h l F s
  obtain ⟨x, p, q⟩ := h (fun z => (f i (φ.symm z))⁻¹ * F (φ.symm z)) ⟨(((d i).mono bot_le).mul s.1).comp (b.mono bot_le), fun z r => by
    grw [nnnorm_mul, s.2 _ (r₂ r)]; simp [n]⟩
  refine ⟨fun k z => f i z * x k (φ z), fun k => ⟨((c i).mono bot_le).mul ((p k).1.comp (a.mono bot_le)), fun z r => ?_⟩, fun j z r => ?_⟩
  · grw [nnnorm_mul, (p k).2 _ (r₁ r)]; exact (mul_left_comm ..).le
  · have := mul_le_mul' (l z r) (q j _ (r₁ r))
    rw [← size_add, ← nnnorm_mul, mul_sub, Finset.mul_sum] at this
    simpa [mul_left_comm (f i z), n] using this

theorem exists_translation (g : Gt) : ∃ (δ : Dˣ) (u : G → G), ∀ h, G.toGt (u h) = toGt δ * G.toGt h * g := by
  obtain ⟨δ, g, rfl⟩ := exists_toGt_mul g
  exact ⟨δ⁻¹, fun h => G.conj (toGt δ)⁻¹.1 h * g, fun h => by rw [map_mul, ← mul_assoc, map_inv toGt]; rfl⟩

section
variable {g : Gt} {δ : Dˣ} {h h' : G}

theorem cellWeight_translate (e : G.toGt h' = toGt δ * G.toGt h * g) (x ψ) (i : σ) (z) :
    cellWeight x ψ i h' (unitMat δ • z) = cellWeight x (fun v => ψ (g⁻¹ * v)) i h z :=
  (finprod_comp_equiv (MulAction.toPerm (unitMat δ))).symm.trans <| finprod_congr fun y => by
    have : place h' (unitMat δ • y) = g⁻¹ • place h y := by simp [place, e, point_smul, mul_smul]
    rw [MulAction.toPerm_apply, gap_smul, this, thickness, thickness, ← Set.image_image ψ (g⁻¹ * ·), Set.image_mul_left]
    simp [mul_smul, eq_inv_smul_iff]

theorem graphWeight_translate {ι : Type} {g : ι → Gt} {δ : ι → Dˣ} {h h' : ι → G} (e : ∀ a, G.toGt (h' a) = toGt (δ a) * G.toGt (h a) * g a)
    (a b ψ) (i : σ) (z : ι → Hs) :
    graphWeight a b ψ i h' (fun a => unitMat (δ a) • z a) = graphWeight a b (fun v => ψ ((g b)⁻¹ * (v * g a))) i h z :=
  (finprod_comp_equiv ((Equiv.mulRight (δ a)⁻¹).trans (.mulLeft (δ b)))).symm.trans <| finprod_congr fun y => by
    simp [shift, e, mul_smul, gap_smul, mul_assoc]

end

variable {m : ℕ} {U : Fin m → Type} [∀ k, Inhabited (U k)] [∀ k, Fintype (U k)] (x : Point) (w : Factor m → ℝ) (A B : Gt → ℝ)
  (φ ψ : ∀ k, U k → Gt → ℝ)

def entry (c : Fin 3) (k : Fin m) (u : ∀ k, U k) : ∀ k, U k := if c = 0 then update u k default else u

def unknown (b : Fin 3 × Fin m × ∀ k, U k) : σ → (Factor m → G) → (Factor m → Hs) → ℝ≥0 :=
  ![cellOn none x A, cellOn (some (.inl b.2.1)) x (φ _ (b.2.2 b.2.1)), graphWeight none (some (.inr b.2.1)) (ψ _ (b.2.2 b.2.1))] b.1

open Classical in
variable (σ) in
def LeafKills : Prop := ∀ u : ∀ k, U k, Lam.Splits (σ := σ) .univ (fun v => if v = u then 1 else 0)
  (fun (b : Fin 3 × Fin m × ∀ k, U k) v => if entry b.1 b.2.1 v = b.2.2 then 1 else 0)
  (fun i g z => piWeight (fun a => metric (w a)) i g z * cellOn none x B i g z)
  fun b i g z => piWeight (fun a => metric (w a)) i g z * unknown x A φ ψ b i g z

variable {x w A B φ ψ} in
theorem LeafKills.translate (h : LeafKills σ x w A B φ ψ) (g : Factor m → Gt) :
    LeafKills σ x w (fun v => A ((g none)⁻¹ * v)) (fun v => B ((g none)⁻¹ * v)) (fun k u v => φ k u ((g (some (.inl k)))⁻¹ * v))
      fun k u v => ψ k u ((g (some (.inr k)))⁻¹ * (v * g none)) := fun u₀ => by
  choose δ u e using fun a => exists_translation (g a)
  let f (i : σ) (z : Factor m → Hs) : Cl :=
    ∏ a, (algebraMap _ Cl (unitMat (δ a)).1.det * ((z a).factor (unitMat (δ a)))⁻¹ ^ 3) ^ expo (w a) i
  have n (a) := (unitMat (δ a)).det_ne_zero
  have k (i h h' z) : ‖f i z‖₊ * piWeight (fun a => metric (w a)) i h' (fun a => unitMat (δ a) • z a) = piWeight (fun a => metric (w a)) i h z := by
    simp only [f, piWeight, metric, nnnorm_prod, ← Finset.prod_mul_distrib, nnnorm_pow, ← mul_pow, canon_smul]
    congr! 2 with a
    have := nnnorm_ne_zero_iff.2 (n a)
    have := nnnorm_ne_zero_iff.2 ((z a).factor_ne_zero (unitMat (δ a)))
    simp only [nnnorm_mul, nnnorm_pow, nnnorm_inv, nnnorm_algebraMap']; field_simp
  convert splits_comp (h u₀) (fun h a => u a (h a)) (.piCongrRight fun a => MulAction.toPerm (unitMat (δ a)))
    (show IsFn ⊥ fun (z : Factor m → Hs) a => unitMat (δ a) • z a by is_fn) (show IsFn ⊥ fun (z : Factor m → Hs) a => (unitMat (δ a))⁻¹ • z a by is_fn)
    (f := f) (.prod fun a _ => IsFn.isMult_pow (𝕜 := ⊥) (by is_fn) (.expo _)) (fun _ => by simp only [f]; is_fn)
    (fun _ => by simp only [f, ← Finset.prod_inv_distrib, ← inv_pow, mul_inv, inv_inv, ← map_inv₀]; is_fn)
    (fun _ _ => by simp [f, Finset.prod_eq_zero_iff, n]) using 1
  · funext i h z; rw [← mul_assoc]; exact congrArg₂ _ (k ..).symm (cellWeight_translate (e ..) ..).symm
  · funext ⟨c, b⟩ i h z; rw [← mul_assoc]; refine congrArg₂ _ (k ..).symm (.symm ?_)
    match c with
    | 0 | 1 => exact cellWeight_translate (e ..) ..
    | 2 =>
      have := graphWeight_translate (fun a => e a (h a)) none (some (.inr b.1)) (ψ _ (b.2 b.1)) i z
      simp only [unknown, Matrix.cons_val]; rw [← this]; rfl

end SteinbergRankThree.CoordinateGeneration
