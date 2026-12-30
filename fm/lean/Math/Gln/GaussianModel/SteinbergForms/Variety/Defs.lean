import Gln.GaussianModel.SteinbergForms.Variety.Cell.Defs

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory Finset
open scoped Pointwise

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {G : DimGroup} {P : Type} [MulAction G P]

variable (Ω G P) in
@[ext] structure Frame where
  space : Ω.Sub Unit
  K : P → Cell G → Ω.Sub Unit
  width : Width
  unit : ℝ
  sites : Set Site
  width_pos : width.Pos
  unit_pos : 0 < unit
  countable : sites.Countable
  on_space : On sites space
  on_K (x ψ) : On sites (K x ψ)
  rk_space : rk space = unit * G.vol width
  K_zero (x) : K x 0 = space
  K_sup (x ψ φ) : K x (ψ ⊔ φ) = K x ψ ⊓ K x φ
  K_smul (g : G) (x ψ) : K (g • x) ψ = K x (ψ.about g)
  exc_le (x) {ψ φ} : ψ ≤ φ → exc (K x ψ) (K x φ) ≤ unit * (φ.area - ψ.area)

namespace Frame
variable (T T' : Frame Ω G P)

@[simps space K unit sites, simps -fullyApplied width] def translate (g : G) : Frame Ω G P :=
  { T with
    K x ψ := T.K x (g • ψ)
    on_K _ _ := T.on_K ..
    K_zero := T.K_zero
    K_sup x ψ φ := T.K_sup x (g • ψ) (g • φ)
    K_smul h x ψ := by rw [T.K_smul]; congr 1; ext; simp [mul_assoc]
    exc_le x ψ φ l := by
      have : SFinite G.orders := by unfold DimGroup.orders; infer_instance
      have e (ψ : Cell G) : (g • ψ).area = ψ.area := by
        refine .trans (congrArg G.jets.real (Set.ext fun _ => Cell.mem_translate)) (((measurePreserving_mul_left volume g⁻¹).prod
          (.id G.orders)).measureReal_preimage ψ.isOpen.nullMeasurableSet)
      rw [← e ψ, ← e φ]; exact T.exc_le x fun _ h => l h }

@[simps space K unit sites, simps -fullyApplied width] def move (g : Equiv.Perm Site) : Frame Ω G P :=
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

@[simps space K unit sites, simps -fullyApplied width] def map (j : SitedFieldEmbedding Ω Ω') : Frame Ω' G P :=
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

def box (x : P) (A B : Cell G) : Ω.Sub Unit := T.K x A ⊓ T'.space ⊔ T.space ⊓ T'.K x B

def D [Complete Ω] (ψ : Cell G) : Ω.Sub Unit := T.space ⊓ T'.space ⊓ ⨅ (x) (A) (B) (_ : InGraphs ψ A B), T.box T' x A B

end Frame

variable (Ω G P) in
structure Frames where
  frames : Set (Frame Ω G P)
  bound : ℝ
  nhd : Set G

namespace Frames
variable (S : Frames Ω G P) {ι : Type} [Fintype ι]

structure Fits (T : Frame Ω G P) (ψ : Cell G) : Prop where
  mem : T ∈ S.frames
  small : ψ.supp ⊆ S.nhd
  wide : S.bound • ψ.peak ≤ T.width

structure IsStar (T : Frame Ω G P) (L : ι → Frame Ω G P) (α : ι → Cell G) : Prop where
  mem : T ∈ S.frames
  wide : S.bound • ∑ i, (α i).peak ≤ T.width
  fits (i) : S.Fits (L i) (α i)
  root (i) : Disjoint T.sites (L i).sites
  leaves : Pairwise fun i j => Disjoint (L i).sites (L j).sites

end Frames

variable (Ω G P) in
structure Variety [Complete Ω] extends Frames Ω G P where
  one_le_bound : 1 ≤ bound
  nhd_mem : nhd ∈ 𝓝 1
  compact_nhd : IsCompact nhd
  exists_frame {w : Width} : w.Pos → ∃ T ∈ frames, T.width = w
  translate_mem {T} : T ∈ frames → ∀ g, T.translate g ∈ frames
  move_mem {T} : T ∈ frames → ∀ g, T.move g ∈ frames
  exc_K {T ψ} : toFrames.Fits T ψ → ∀ x, exc T.space (T.K x ψ) = T.unit * ψ.area
  le_layer {T T' ψ} : toFrames.Fits T ψ → toFrames.Fits T' ψ → Disjoint T.sites T'.sites → ∀ (x) {A B C E : Cell G}, A ≤ C →
    InGraphs ψ (C - A) B → (∀ u v c b, (u, c) ∈ C → (u, c) ∉ A → (v, b) ∈ B → (v, c + b) ∈ E) →
      (T.D T' ψ ⊔ T.space ⊓ T'.K x E) ⊓ T.K x A ≤ T.K x C ⊓ T'.space ⊔ T.K x A ⊓ T'.K x B
  le_D_sup_of_cover {T T' ψ} {A B C : Cell G} : toFrames.Fits T ψ → toFrames.Fits T' ψ → Disjoint T.sites T'.sites → ∀ s : Finset G,
    C.supp ⊆ (s : Set G) * nhd → (bound * #s) • C.peak ≤ T.width → ∀ x, ψ.Margin (C - A) B →
      T.K x A ⊓ T'.K x B ≤ T.D T' ψ ⊔ T.K x C ⊓ T'.space
  grids {ψ : Cell G} : ψ.supp ⊆ nhd → ∃ δ > 0, ∃ w : ℝ, ∀ t : Width, t.Pos → ∀ T ∈ frames, w • t ≤ T.width → ∃ n : ℕ,
    δ * G.vol (T.width / t) ≤ n ∧ ∀ ε > 0, ∃ x : Fin n → P, T.unit * (n * (t • ψ).area) ≤ exc T.space (univ.inf fun j => T.K (x j) (t • ψ)) + ε
  connected {T} {ψ : Cell G} : T ∈ frames → ψ ≠ 0 → ∀ x, ⨅ s : ℝ, T.K x (s • ψ) = ⊥
  star_le {ι : Type} [Fintype ι] {T L} {α : ι → Cell G} : toFrames.IsStar T L α →
    exc (T.space ⊓ univ.inf fun i => (L i).space) (univ.sup fun i => T.D (L i) (α i)) ≤
      T.unit * G.vol (T.width + ∑ i, ((L i).width + bound • (α i).peak)) * ∏ i, ((L i).unit * (α i).area)
  lists {ι : Type} [Fintype ι] (w₀ : Width) (w : ι → Width) (α : ι → Cell G) : w₀.Pos → (∀ i, (w i).Pos) → ∀ ε > 0,
    ∃ (n : ℕ) (β : Fin n → Cell G), (∀ j, (β j).supp ⊆ nhd ∧ ∀ i, (β j).peak i ≤ ε) ∧
      ∑ j, (β j).area ≤ G.vol (w₀ + ∑ i, (w i + bound • (α i).peak)) + ε ∧
      ∀ t : Width, t.Pos → ∀ T L, toFrames.IsStar T L (t • α ·) → T.width = t * w₀ → (∀ i, (L i).width = t * w i) → ∃ x : Fin n → P,
        T.unit * G.vol t * (G.vol (w₀ + ∑ i, (w i - bound • (α i).peak)) - ε) * ∏ i, ((L i).unit * (t • α i).area) ≤
          exc (T.space ⊓ univ.inf fun i => (L i).space) (univ.inf fun j => (univ.sup fun i => T.D (L i) (t • α i)) ⊔ T.K (x j) (t • β j))
  boxed (w w' : Width) (ψ : Cell G) : ∀ ε > 0, ∃ (n : ℕ) (A B : Fin n → Cell G), (∀ j, InGraphs ψ (A j) (B j)) ∧ ∀ t : Width, t.Pos →
    ∀ T T', toFrames.Fits T (t • ψ) → toFrames.Fits T' (t • ψ) → Disjoint T.sites T'.sites → T.width = t * w → T'.width = t * w' →
      ∃ x : Fin n → P,
        exc (T.space ⊓ T'.space ⊓ univ.inf fun j => T.box T' (x j) (t • A j) (t • B j)) (T.D T' (t • ψ)) ≤ ε * (rk T.space * rk T'.space)

end SteinbergForms
