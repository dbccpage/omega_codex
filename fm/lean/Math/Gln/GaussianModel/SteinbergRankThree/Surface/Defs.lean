import Gln.GaussianModel.MaassForms.Curve.Divisor
import Gln.GaussianModel.MaassForms.RichFields.Basic
import Gln.GaussianModel.MaassForms.RichFields.CompleteLattice
import Gln.GaussianModel.Foundations.Sites.Supports
noncomputable section

namespace Maass.Divisor
variable {G : HaarGroup}

def area (ψ : Profile G) : ℝ := ∫ g, ψ g ^ 2

def peak (ψ : Profile G) : ℝ := ⨆ g, ψ g

end Maass.Divisor

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory Finset
open scoped Pointwise

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {G : HaarGroup} {P : Type} [MulAction G P]

variable (Ω G P) in
@[ext] structure Frame where
  space : Ω.Sub Unit
  K : P → Profile G → Ω.Sub Unit
  width : ℝ
  unit : ℝ
  sites : Set Site
  width_pos : 0 < width
  unit_pos : 0 < unit
  countable : sites.Countable
  on_space : On sites space
  on_K (x ψ) : On sites (K x ψ)
  rk_space : rk space = unit * width ^ 2
  K_zero (x) : K x 0 = space
  K_sup (x ψ φ) : K x (ψ ⊔ φ) = K x ψ ⊓ K x φ
  K_smul (g : G) (x ψ) : K (g • x) ψ = K x (ψ.about g)
  exc_le (x) {ψ φ} : ψ ≤ φ → exc (K x ψ) (K x φ) ≤ unit * (φ.area - ψ.area)

def InGraphs (ψ A B : Profile G) : Prop := ∀ u v, 0 < A u → 0 < B v → A u + B v ≤ ψ (v * u⁻¹)

namespace Frame
variable (T T' : Frame Ω G P)

@[simps] def translate (g : G) : Frame Ω G P :=
  { T with
    K x ψ := T.K x (g • ψ)
    on_K _ _ := T.on_K ..
    K_zero := T.K_zero
    K_sup x ψ φ := T.K_sup x (g • ψ) (g • φ)
    K_smul h x ψ := by rw [T.K_smul]; congr 1; ext; simp [mul_assoc]
    exc_le x ψ φ l := by
      have e (ψ : Profile G) : (g • ψ).area = ψ.area := integral_mul_left_eq_self (fun u => ψ u ^ 2) g⁻¹
      rw [← e ψ, ← e φ]; exact T.exc_le x fun _ => l _ }

@[simps] def move (g : Equiv.Perm Site) : Frame Ω G P :=
  { T with
    space := perm g T.space
    K x ψ := perm g (T.K x ψ)
    sites := g '' T.sites
    countable := T.countable.image g
    on_space := On.image T.on_space g
    on_K _ _ := On.image (T.on_K ..) g
    rk_space := by simpa using T.rk_space
    K_zero x := by rw [T.K_zero]
    K_sup x ψ φ := by simp [T.K_sup]
    K_smul h x ψ := by rw [T.K_smul]
    exc_le x ψ φ l := by simpa using T.exc_le x l }

@[simps] def map (j : SitedFieldEmbedding Ω Ω') : Frame Ω' G P :=
  { T with
    space := j T.space
    K x ψ := j (T.K x ψ)
    on_space := j.on T.on_space
    on_K _ _ := j.on (T.on_K ..)
    rk_space := by simpa using T.rk_space
    K_zero x := by rw [T.K_zero]
    K_sup x ψ φ := by simp [T.K_sup]
    K_smul h x ψ := by rw [T.K_smul]
    exc_le x ψ φ l := by simpa using T.exc_le x l }

def box (x : P) (A B : Profile G) : Ω.Sub Unit := T.K x A ⊓ T'.space ⊔ T.space ⊓ T'.K x B

def D [Complete Ω] (ψ : Profile G) : Ω.Sub Unit := T.space ⊓ T'.space ⊓ ⨅ (x) (A) (B) (_ : InGraphs ψ A B), T.box T' x A B

end Frame

variable (Ω G P) in
structure Frames where
  frames : Set (Frame Ω G P)
  bound : ℝ
  nhd : Set G

namespace Frames
variable (S : Frames Ω G P) {ι : Type} [Fintype ι]

structure Fits (T : Frame Ω G P) (ψ : Profile G) : Prop where
  mem : T ∈ S.frames
  small : tsupport ψ ⊆ S.nhd
  wide : S.bound * ψ.peak ≤ T.width

structure IsStar (T : Frame Ω G P) (L : ι → Frame Ω G P) (α : ι → Profile G) : Prop where
  mem : T ∈ S.frames
  wide : S.bound * ∑ i, (α i).peak ≤ T.width
  fits (i) : S.Fits (L i) (α i)
  root (i) : Disjoint T.sites (L i).sites
  leaves : Pairwise fun i j => Disjoint (L i).sites (L j).sites

end Frames

variable (Ω G P) in
structure Surface [Complete Ω] extends Frames Ω G P where
  one_le_bound : 1 ≤ bound
  nhd_mem : nhd ∈ 𝓝 1
  compact_nhd : IsCompact nhd
  exists_frame {w : ℝ} : 0 < w → ∃ T ∈ frames, T.width = w
  translate_mem {T} : T ∈ frames → ∀ g, T.translate g ∈ frames
  move_mem {T} : T ∈ frames → ∀ g, T.move g ∈ frames
  exc_K {T ψ} : toFrames.Fits T ψ → ∀ x, exc T.space (T.K x ψ) = T.unit * ψ.area
  le_layer {T T' ψ} : toFrames.Fits T ψ → toFrames.Fits T' ψ → Disjoint T.sites T'.sites → ∀ (x) {A B C E : Profile G}, A ≤ C →
    (∀ u v, A u < C u → 0 < B v → C u - A u + B v ≤ ψ (v * u⁻¹) ∧ C u + B v ≤ E v) →
      (T.D T' ψ ⊔ T.space ⊓ T'.K x E) ⊓ T.K x A ≤ T.K x C ⊓ T'.space ⊔ T.K x A ⊓ T'.K x B
  mul_le_of_cover {T T' ψ} {C : Profile G} (s : Finset G) : toFrames.Fits T ψ → toFrames.Fits T' ψ → Disjoint T.sites T'.sites →
    tsupport C ⊆ (s : Set G) * nhd → bound * (#s * C.peak) ≤ T.width → ∀ (x) {A B : Profile G},
    (∀ u v, A u < C u → 0 < ψ v → C u - A u + ψ v ≤ B (v * u)) → T.K x A ⊓ T'.K x B ≤ T.D T' ψ ⊔ T.K x C ⊓ T'.space
  grids {ψ : Profile G} : tsupport ψ ⊆ nhd → ∃ δ > 0, ∃ w, ∀ t > 0, ∀ T ∈ frames, t * w ≤ T.width → ∃ (n : ℕ) (x : Fin n → P),
    δ * (T.width / t) ^ 2 ≤ n ∧ T.unit * (n * (t • ψ).area) ≤ exc T.space (univ.inf fun j => T.K (x j) (t • ψ))
  connected {ψ : Profile G} : ψ ≠ 0 → ∃ s : ℝ, ∀ w > 0, ∃ T ∈ frames, T.width = w ∧ ∀ x, T.K x ((s * w) • ψ) = ⊥
  star_le {ι : Type} [Fintype ι] {T L} {α : ι → Profile G} : toFrames.IsStar T L α →
    exc (T.space ⊓ univ.inf fun i => (L i).space) (univ.sup fun i => T.D (L i) (α i)) ≤
      T.unit * (T.width + ∑ i, ((L i).width + bound * (α i).peak)) ^ 2 * ∏ i, ((L i).unit * (α i).area)
  lists {ι : Type} [Fintype ι] (w₀ : ℝ) (w : ι → ℝ) (α : ι → Profile G) : ∀ ε > 0, ∃ (n : ℕ) (β : Fin n → Profile G),
    (∀ j, tsupport (β j) ⊆ nhd ∧ ∀ u, β j u ≤ ε) ∧
    ∑ j, (β j).area ≤ (w₀ + ∑ i, (w i + bound * (α i).peak)) ^ 2 + ε ∧
      ∀ t > 0, ∀ T L, toFrames.IsStar T L (t • α ·) → T.width = t * w₀ → (∀ i, (L i).width = t * w i) → ∃ x : Fin n → P,
        T.unit * t ^ 2 * ((w₀ + ∑ i, (w i - bound * (α i).peak)) ^ 2 - ε) * ∏ i, ((L i).unit * (t • α i).area) ≤
          exc (T.space ⊓ univ.inf fun i => (L i).space) (univ.inf fun j => (univ.sup fun i => T.D (L i) (t • α i)) ⊔ T.K (x j) (t • β j))

@[simp] theorem _root_.Maass.Divisor.real_one_smul (ψ : Profile G) : (1 : ℝ) • ψ = ψ := by ext; simp

namespace Surface
variable [Complete Ω] (S : Surface Ω G P)

theorem exists_grid {ψ : Profile G} (s : tsupport ψ ⊆ S.nhd) : ∃ δ > 0, ∃ w, ∀ T ∈ S.frames, w ≤ T.width → ∃ (n : ℕ) (x : Fin n → P),
    δ * T.width ^ 2 ≤ n ∧ T.unit * (n * ψ.area) ≤ exc T.space (univ.inf fun j => T.K (x j) ψ) :=
  let ⟨δ, p, w, h⟩ := S.grids s; ⟨δ, p, w, by simpa using h 1 one_pos⟩

theorem mul_le {T T' ψ C} (f : S.Fits T ψ) (f' : S.Fits T' ψ) (d : Disjoint T.sites T'.sites) (c : S.Fits T C) (x) {A B : Profile G} :
    (∀ u v, A u < C u → 0 < ψ v → C u - A u + ψ v ≤ B (v * u)) → T.K x A ⊓ T'.K x B ≤ T.D T' ψ ⊔ T.K x C ⊓ T'.space :=
  S.mul_le_of_cover {1} f f' d (by simpa using c.small) (by simpa using c.wide) x

theorem exists_list {ι : Type} [Fintype ι] {T L} {α : ι → Profile G} (s : S.IsStar T L α) {ε : ℝ} (p : 0 < ε) :
    ∃ (n : ℕ) (x : Fin n → P) (β : Fin n → Profile G), (∀ j, tsupport (β j) ⊆ S.nhd ∧ ∀ u, β j u ≤ ε) ∧
      ∑ j, (β j).area ≤ (T.width + ∑ i, ((L i).width + S.bound * (α i).peak)) ^ 2 + ε ∧
      T.unit * ((T.width + ∑ i, ((L i).width - S.bound * (α i).peak)) ^ 2 - ε) * ∏ i, ((L i).unit * (α i).area) ≤
        exc (T.space ⊓ univ.inf fun i => (L i).space) (univ.inf fun j => (univ.sup fun i => T.D (L i) (α i)) ⊔ T.K (x j) (β j)) := by
  obtain ⟨n, β, a, b, c⟩ := S.lists T.width (fun i => (L i).width) α ε p
  obtain ⟨x, h⟩ := c 1 one_pos T L (by simpa) (by simp) (by simp)
  exact ⟨n, x, β, a, b, by simpa using h⟩

end Surface
end SteinbergRankThree
