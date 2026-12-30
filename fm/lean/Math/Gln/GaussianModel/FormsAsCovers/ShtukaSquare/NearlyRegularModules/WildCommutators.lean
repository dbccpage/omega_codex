import Gln.GaussianModel.FormsAsCovers.HallTheorem.ThickModules.FinitePointEvaluation
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Defs
import Gln.GaussianModel.Ramanujan.Field.Spaces.Functor

universe u v

noncomputable section
namespace FormsAsCovers.Blur.Letters
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Hall Hall.Pad Filter Topology
open RamanujanBound (SemiLength len rank_action rank_add_le rank_sub_le rank_comp_le_left rank_comp_le_right)

section
open Matrix
variable {K ι κ : Type} [Ring K] [Fintype ι] [DecidableEq ι] (reg : ∀ x : K, ∃ y, x * y * x = x)
include reg

theorem row_regular (e : ι → K) (s : Finset ι) : ∃ g, ∀ j ∈ s, (e ⬝ᵥ g) * e j = e j := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s _ ih =>
    obtain ⟨g, h⟩ := ih
    obtain ⟨y, w⟩ := reg ((1 - e ⬝ᵥ g) * e a)
    obtain ⟨g', k⟩ : ∃ g', e ⬝ᵥ g' = e ⬝ᵥ g + (e a - (e ⬝ᵥ g) * e a) * (y * (1 - e ⬝ᵥ g)) := by
      generalize y * (1 - e ⬝ᵥ g) = z
      exact ⟨fun i => g i + (Pi.single (M := fun _ => K) a z i - g i * e a * z), by
        simp [dotProduct, mul_add, mul_sub, sub_mul, Finset.sum_add_distrib, Pi.single_apply, Finset.sum_mul, mul_assoc]⟩
    refine ⟨g', Finset.forall_mem_insert .. |>.2 ⟨?_, fun j m => by simp [k, add_mul, mul_assoc, sub_mul (1 : K), h j m]⟩⟩
    rw [k]; linear_combination (norm := noncomm_ring) w

theorem exists_projection [Fintype κ] (E : Matrix κ ι K) : ∃ G : Matrix ι κ K, E * (1 - G * E) = 0 := by
  classical
  suffices ∀ s : Finset κ, ∃ G : Matrix ι κ K, ∀ k ∈ s, (E * (1 - G * E : Matrix ι ι K) : Matrix κ ι K) k = 0 from (this .univ).imp fun _ h => funext fun k => h k (by simp)
  intro s
  induction s using Finset.induction
  · simp
  rename_i a s _ ih
  obtain ⟨G, h⟩ := ih
  obtain ⟨g, w⟩ := row_regular reg ((E * (1 - G * E : Matrix ι ι K) : Matrix κ ι K) a) .univ
  let H : Matrix ι κ K := .of fun i k => if k = a then g i else 0
  refine ⟨G + (1 - G * E) * H * (1 - E * G), ?_⟩
  rw [show E * (1 - (G + (1 - G * E) * H * (1 - E * G)) * E) = E * (1 - G * E) - E * (1 - G * E) * H * (E * (1 - G * E)) by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one]; abel]
  generalize E * (1 - G * E) = F at h w
  have e k j : (F * H * F) k j = (F k ⬝ᵥ g) * F a j := by simp [Matrix.mul_apply, H, dotProduct]
  exact Finset.forall_mem_insert .. |>.2 ⟨by ext; simp [e, w], fun k m => by ext; simp [e, h k m]⟩

end

variable {K L J : Type} [OpField K] [OpField L] [Fintype J] {c : K →+* L} {q : Set K} {δ ε : ℝ} {s σ : L}

section
variable {C : Type u} [Category.{v} C] [Abelian C] [SemiLength C] {Y Y' : C} (ρ : L →+* End Y) (ρ' : L →+* End Y') (φ : Y ⟶ Y')

def acting : L →+ (Y ⟶ Y) := ρ.toAddMonoidHom

omit [SemiLength C] in
theorem acting_mul (x y : L) : acting ρ (x * y) = acting ρ y ≫ acting ρ x := ρ.map_mul x y

theorem rank_acting (x : L) : RamanujanBound.rank (acting ρ x) = len Y * ‖x‖ := rank_action ρ x

def bracket : L →+ (Y ⟶ Y') := .mk' (fun x => φ ≫ acting ρ' x - acting ρ x ≫ φ) fun _ _ => by simp; abel

omit [SemiLength C] in
theorem bracket_apply (x : L) : bracket ρ ρ' φ x = φ ≫ acting ρ' x - acting ρ x ≫ φ := rfl

omit [SemiLength C] in
theorem bracket_mul (x y : L) : bracket ρ ρ' φ (x * y) = acting ρ y ≫ bracket ρ ρ' φ x + bracket ρ ρ' φ y ≫ acting ρ' x := by
  simp [bracket_apply, acting_mul]

def defect (x : L) : ℝ := RamanujanBound.rank (φ ≫ acting ρ' x - acting ρ x ≫ φ)

theorem defect_eq (x : L) : defect ρ ρ' φ x = RamanujanBound.rank (bracket ρ ρ' φ x) := rfl

theorem defect_le (x y : L) : defect ρ ρ' φ x ≤ defect ρ ρ' φ y + ‖x - y‖ * (len Y + len Y') := by
  refine le_of_eq_of_le (congrArg RamanujanBound.rank (by simp; abel)) ((rank_add_le _ (φ ≫ acting ρ' (x - y) - acting ρ (x - y) ≫ φ)).trans (add_le_add le_rfl ?_))
  grw [rank_sub_le, rank_comp_le_right φ, rank_comp_le_left _ φ, rank_acting, rank_acting]; linarith

theorem defect_cancel (x y : L) : defect ρ ρ' φ y ≤ defect ρ ρ' φ (x * y) + defect ρ ρ' φ x + (1 - ‖x‖) * len Y' := by
  have := RamanujanBound.rank_sylvester (bracket ρ ρ' φ y) (acting ρ' x)
  rw [rank_acting, ← sub_eq_of_eq_add' (bracket_mul ρ ρ' φ x y)] at this
  simp only [defect_eq]
  linarith [rank_sub_le (bracket ρ ρ' φ (x * y)) (acting ρ y ≫ bracket ρ ρ' φ x), rank_comp_le_right (acting ρ y) (bracket ρ ρ' φ x)]

variable (c δ s) in
structure Knot where
  {ι κ : Type}
  [fintype : Fintype ι]
  [points : Fintype κ]
  (α β : ι → L)
  s₀ : κ → K
  (a b : κ → ι → K)
  small : ∃ y : L, ‖y‖ ≤ δ ∧ ∀ x : ι → K, (∀ k, ∑ i, (s₀ k * a k i - b k i) * x i = 0) → y ∣ ∑ i, (s * α i - β i) * c (x i)
  large : ∃ x : ι → K, (∀ k, ∑ i, (s₀ k * a k i - b k i) * x i = 0) ∧ 1 - δ ≤ ‖∑ i, α i * c (x i)‖

attribute [instance] Knot.fintype Knot.points

theorem Knot.defect_le (d : Knot c δ s) (hα : ∀ i, φ ≫ acting ρ' (d.α i) = acting ρ (d.α i) ≫ φ)
    (hβ : ∀ i, φ ≫ acting ρ' (d.β i) = acting ρ (d.β i) ≫ φ) (ha : ∀ k i, φ ≫ acting ρ' (c (d.a k i)) = acting ρ (c (d.a k i)) ≫ φ)
    (hb : ∀ k i, φ ≫ acting ρ' (c (d.b k i)) = acting ρ (c (d.b k i)) ≫ φ) :
    defect ρ ρ' φ s ≤ ∑ k, defect ρ ρ' φ (c (d.s₀ k)) + 2 * δ * (len Y + len Y') := by
  classical
  obtain ⟨y, ly, small⟩ := d.small
  obtain ⟨x, sol, large⟩ := d.large
  let ξ (z : d.ι → L) : Y ⟶ Y' := ∑ i, acting ρ (c (x i)) ≫ φ ≫ acting ρ' (z i)
  have key (s : L) (a b : d.ι → L) (ha : ∀ i, φ ≫ acting ρ' (a i) = acting ρ (a i) ≫ φ) (hb : ∀ i, φ ≫ acting ρ' (b i) = acting ρ (b i) ≫ φ) :
      ξ (fun i => s * a i - b i) - acting ρ (∑ i, (s * a i - b i) * c (x i)) ≫ φ = acting ρ (∑ i, a i * c (x i)) ≫ (φ ≫ acting ρ' s - acting ρ s ≫ φ) := by
    simp only [ξ, map_sum, Preadditive.sum_comp, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [acting_mul, hb, reassoc_of% (ha i)]
  let E : Matrix d.κ d.ι K := .of fun k i => d.s₀ k * d.a k i - d.b k i
  have point k : RamanujanBound.rank (ξ fun i => c (E k i)) ≤ defect ρ ρ' φ (c (d.s₀ k)) := by
    have e := congrArg c (sol k)
    simp only [map_sum, map_mul, map_sub, map_zero] at e
    refine le_of_eq_of_le (congrArg RamanujanBound.rank (.trans ?_ (key _ _ _ (ha k) (hb k)))) (rank_comp_le_right ..)
    rw [e]; simp [E]
  obtain ⟨G, proj⟩ := exists_projection OpField.regular E
  choose z e using fun j => small (fun i => (1 - G * E : Matrix _ _ K) i j) fun k => congr($proj k j)
  have split : ξ (fun i => s * d.α i - d.β i) = ξ z ≫ acting ρ' y + ∑ k, ξ (fun i => c (E k i)) ≫ acting ρ' (∑ i, (s * d.α i - d.β i) * c (G i k)) := by
    simp only [ξ, Preadditive.sum_comp, Category.assoc, ← acting_mul]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [← Preadditive.comp_sum, ← Preadditive.comp_add, ← map_sum, ← map_add, ← e]
    congr 3
    simp only [Finset.sum_mul]; rw [Finset.sum_comm]
    simp [Matrix.mul_apply, Matrix.one_apply, mul_sub, Finset.mul_sum, mul_assoc]
  have a : RamanujanBound.rank (ξ fun i => s * d.α i - d.β i) ≤ len Y' * δ + ∑ k, defect ρ ρ' φ (c (d.s₀ k)) := by
    have := RamanujanBound.len_nonneg Y'
    grw [split, rank_add_le, rank_comp_le_right (ξ z), rank_acting, ly, RamanujanBound.rank_sum_le]
    gcongr with k; exact (rank_comp_le_left ..).trans (point k)
  obtain ⟨w, dvd⟩ := small x sol
  have b := congrArg RamanujanBound.rank (key s _ _ hα hβ) ▸ rank_sub_le (ξ fun i => s * d.α i - d.β i) (acting ρ (∑ i, (s * d.α i - d.β i) * c (x i)) ≫ φ)
  have l := rank_comp_le_left (acting ρ (y * w)) φ
  have syl := RamanujanBound.rank_sylvester (acting ρ (∑ i, d.α i * c (x i))) (φ ≫ acting ρ' s - acting ρ s ≫ φ)
  rw [dvd] at b; rw [rank_acting] at l syl
  rw [defect]
  nlinarith [RamanujanBound.len_nonneg Y, RamanujanBound.len_nonneg Y', (rank_mul_le_left y w).trans ly, (norm_nonneg y).trans ly]

end

variable [Consts K L]

def Decides (q : Set K) (δ ε : ℝ) (g : J → L) : Prop := ∀ ⦃C : Type u⦄ [Category.{v} C] [Abelian C] [SemiLength C] ⦃Z Y Y' : C⦄ (ρ : L →+* End Y)
  (ρ' : L →+* End Y') ⦃T : Set GaussianFoundations.Site⦄ ⦃μ : ℝ⦄ (φ : Y ⟶ Y'), T.Countable → ActsOn ρ ρ' T φ → len Y + len Y' ≤ μ →
    (∀ a ∈ q, defect ρ ρ' φ (emb K L a) ≤ δ * μ) → ∀ u : J → (Z ⟶ Y), RamanujanBound.rank (∑ l, u l ≫ bracket ρ ρ' φ (g l)) ≤ ε * μ

theorem Decides.smul {g : J → L} (h : Decides.{u, v} q δ ε g) (π : Sym) : Decides.{u, v} ((π • ·) '' q) δ ε (π • g) :=
  fun _ _ _ _ _ _ _ ρ ρ' _ _ φ cT wild size near =>
  h (ρ.comp (MulSemiringAction.toRingHom Sym L π)) (ρ'.comp (MulSemiringAction.toRingHom Sym L π)) φ (cT.preimage π.injective)
    (fun _ o => wild _ ((o.image π).mono (Set.image_subset_iff.2 fun _ => id))) size
    fun a m => (congrArg (defect ρ ρ' φ) (map_smul (emb K L) π a)).ge.trans (near _ ⟨a, m, rfl⟩)

end FormsAsCovers.Blur.Letters
