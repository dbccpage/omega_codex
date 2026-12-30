import Gln.GaussianModel.TensorProducts.Polarisation.Scales
import Gln.GaussianModel.TensorProducts.Polarisation.FormulaErrors

noncomputable section
namespace GaussianTensorProducts.Polar
open Grand.Limit Filter Set

variable {I P ι J : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R : ι → ℝ}

theorem Certified.mono {G : Set P} {B K K' ϑ Q Q' δ δ' F F' m f} (h : Certified G B K ϑ Q δ F m f) (k : IsConvex fun p => K' p - K p) (q : Q ≤ Q') (d : δ ≤ δ')
    (s : F ⊆ F') : Certified G B K' ϑ Q' δ' F' m f :=
  Certified.le ⟨h.1, fun host v n w => (h.2 ⟨fun d => host.1 (d.mono k), fun d => host.2 (d.mono k)⟩ v n w).mono fun _ _ _ e =>
    e.mono (errors_mono (fun _ => le_rfl) (fun _ => .inl) d s)⟩ q

theorem Certified.wider {G : Set P} {B K ϑ Q δ δ' F m f} (h : Certified G B K ϑ Q δ F m f) (d : δ ≤ δ') : Certified G B K ϑ Q δ' F m f :=
  h.mono (by simpa using IsConvex.zero) le_rfl d le_rfl

structure Machine (G T : Set P) (B K : P → ℝ) (Q δ : ℝ) (F : Set ((P → ℝ) × (P → ℝ))) (X : (P → ℝ) → Cls P) : Prop where
  zero : X (fun _ => 0) = 0
  lives : Certified (G \ T) B K B Q δ F 0 fun W _ => X W
  lives' : Certified (G \ T) B K B Q δ F 1 fun W _ => X W
  symm : Certified G B K B Q δ F 0 fun W W' => cl W' * X W - cl W * X W'
  band : Certified G B K B Q δ F 0 fun W _ => X W * cl B

theorem Machine.mono {G T : Set P} {B K K' Q Q' δ δ' F X} (h : Machine G T B K Q δ F X) (k : IsConvex fun p => K' p - K p) (q : Q ≤ Q') (d : δ ≤ δ') :
    Machine G T B K' Q' δ' F X := ⟨h.1, h.2.mono k q d le_rfl, h.3.mono k q d le_rfl, h.4.mono k q d le_rfl, h.5.mono k q d le_rfl⟩

variable (R) in
structure Operator (G T : ι → Set P) (B : ι → P → ℝ) (X : ι → (P → ℝ) → Cls P) : Prop where
  normed : Normed R B
  nonneg (i p) : 0 ≤ B i p
  linear : ∃ L, IsLinear R L ∧ ∀ i p, B i p ≤ L i p
  grade (i) {W} : IsDivisor W → X i W ∈ grade P (half n)
  supp {κ : Type} (e : κ → ι) {V W} : Normed (fun k => R (e k)) V → Normed (fun k => R (e k)) W →
    Supp (fun k => R (e k)) (fun k p => |V k p - W k p|) fun k => X (e k) (V k) - X (e k) (W k)
  lives {κ : Type} (e : κ → ι) {V} : Normed (fun k => R (e k)) V → (∀ k p, V k p ∈ Icc 0 (B (e k) p)) →
    Err (fun k => R (e k)) (fun k => G (e k) \ T (e k)) V fun k => X (e k) (V k)

structure Slope (𝒮 : Theory R P) (Ω g : ι → P → ℝ) (Q : ι → ℝ) (B : J → ι → P → ℝ) (T : J → ι → Set P) (X : J → ι → (P → ℝ) → Cls P) where
  (L ψ U : ι → P → ℝ)
  (Q' Λ : ι → ℝ)
  (F F' : ι → Set ((P → ℝ) × (P → ℝ)))
  (keep deep : J → ι → Set P)
  b : J → ι → P → ℝ
  bounded : Bounded R Q'
  le (i) : 1 ≤ Q i ∧ Q i ≤ Q' i
  ratio (i) : Λ i ∈ Icc 1 (Q' i)
  unit : (∀ i, U i ∈ units P) ∧ BoundedSize R U
  convex (i) : IsConvex (L i) ∧ IsConvex (fun p => L i p + ψ i p) ∧ IsConvex fun p => Q' i * L i p - 𝒮.hodge i p
  size (i p) : 0 ≤ ψ i p ∧ |L i p| + ψ i p ≤ Q i * g i p
  upright : 𝒮.Vertical ψ ∧ 𝒮.Vertical fun i p => max (L i p + U i p - 𝒮.hodge i p) 0
  flat : (𝒮.full.comp (Sigma.fst (β := fun i => F' i))).IsFlat (·.2.1.1) (·.2.1.2)
  flats (i) : F i ⊆ F' i ∧ (∀ f ∈ F i, ∀ p, |f.2 p| ≤ Q i * g i p) ∧ ∀ f ∈ F' i, ∀ p, |f.2 p| ≤ Q' i * g i p
  band (j i) : Dominates (fun p => Q i * L i p) (fun p => 2 * B j i p) ∧ ∀ p, 2 * B j i p ≤ Q i * ψ i p
  operator (j) : Operator R 𝒮.good (T j) (B j) (X j)
  machine (j) : ∀ᶠ δ in faint R, ∀ i, Machine (𝒮.good i) (T j i) (B j i) (fun p => Q i * L i p) (Q i) (δ i) (F i) (X j i) ∧
    Certified (𝒮.good i ∩ keep j i) (B j i) (fun p => Q' i * L i p) (b j i) (Q' i) (δ i) (F' i) 0 fun W _ => X j i W
  horocycles (j i) : Dominates (fun p => Q' i * L i p) (b j i) ∧ ∀ p, b j i p ∈ Icc 0 (B j i p)
  kills (j) {u} : IsLinear R u → Kills R (𝒮.only (keep j)).good (B j) u
  vanishes (j) {V W} : Normed R V → Normed R W → (∀ i p, 0 ≤ W i p ∧ W i p ≤ V i p ∧ V i p ≤ B j i p) →
    AtMost R (fun i p => V i p - W i p) (b j) (𝒮.only (T j)).good → Err R (𝒮.only (keep j)).good V fun i => X j i (V i) - X j i (W i)
  shallow (j) : AtMost R (B j) Ω fun i => (𝒮.good i ∩ T j i) \ deep j i
  roof (j) : (𝒮.only (deep j)).Below 𝒮.roof (B j)
  room (j) : AtMost R ψ (fun i p => Q i * B j i p) (𝒮.only (deep j)).good
  gap (j) : ∀ᶠ η in tiny R, AtMost R (fun i p => min (B j i p) (η i * (𝒮.hodge i p - L i p - U i p) - B j i p / 2)) (b j) (𝒮.only (deep j)).good
  reduces (j) (ε : ι → ℝ) : (∀ i, 0 ≤ ε i ∧ ε i * Q' i ≤ 1) → ∃ y w w' u u' v : ι → P → ℝ,
    (∀ i, cl (L i) + (ε i : ℂ) • cl (𝒮.hodge i) = cl (y i) + cl (w i) - cl (w' i) + cl (v i) + (Λ i : ℂ) • (cl (u i) - cl (u' i))) ∧
    (∀ i p, Λ i ^ 2 * (u i p + u' i p) ≤ g i p) ∧
    (∀ᶠ δ in faint R, ∀ i, Certified (𝒮.good i) (B j i) (fun p => Q i * L i p) (B j i) (Q i) (δ i) (F i) 0 fun W _ => X j i W * cl (y i)) ∧
    (∀ i, IsConvex (fun p => Q i * L i p - v i p) ∧ ∀ p, |v i p| ≤ 2 * ψ i p) ∧
    ∀ x ∈ [w, w', u, u'], (∀ i, Dominates (fun p => Q i * L i p) (x i) ∧ ∀ p, 0 ≤ x i p) ∧ AtMost R x (fun i p => Q i * B j i p) (𝒮.only (deep j)).good

end GaussianTensorProducts.Polar
