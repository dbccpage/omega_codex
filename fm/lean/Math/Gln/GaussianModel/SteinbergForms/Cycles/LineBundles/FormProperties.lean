import Gln.GaussianModel.SteinbergForms.Cycles.LineBundleForms
import Gln.GaussianModel.SteinbergForms.Variety.FunctionField
import Gln.GaussianModel.SteinbergForms.Variety.Stars.ThinCellJets

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Stars
open GaussianFoundations.Laurent (Op)

variable {K Ω : Lin} [Tensor K] [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι J : Type} [MulAction G P] [Fintype ι] [Fintype J] {S : Variety Ω G P}

namespace FormsOn
variable {F : S.Ground} (𝒜 : FormsOn K ι F) (Y : Sheaf Ω G P ι)

def relations : K.Sub Unit := 𝒜.emb Y.space ⊓ 𝒜.emb Y.rel ⊔ Finset.univ.sup fun i => 𝒜.emb Y.space ⊓ 𝒜.kernel i (Y.frame i) (Y.cell i)

def Splits (w : ℝ) : Prop := ∀ {U L y}, Y.LiesOn U → (∀ s, w < 𝒜.width L s) → Disjoint U (𝒜.sites L) → y ∈ 𝒜.Hom 1 L → On Uᶜ y.graph →
  ∃ p : Option ι → Op K, (∀ i, p i ∈ 𝒜.Hom 1 L ∧ (p i).range ≤ 𝒜.emb Y.space ⊓ i.elim (𝒜.emb Y.rel) fun i => 𝒜.kernel i (Y.frame i) (Y.cell i)) ∧
    ∀ z ∈ 𝒜.relations Y, (∑ i, p i : Op K) ∘ z = y ∘ z

end FormsOn

structure Variety.Ground.Merge (F : S.Ground) (T : Frame Ω G P) (L : J → Frame Ω G P) (α : J → Cell G) (M : Frame Ω G P) (cells : Finset (Cell G))
    (ε : ℝ) where
  (C C' : Ω.Sub Unit)
  θ : Ω.Map Unit Unit
  const : F.const C ∧ F.const C' ∧ F.const θ.graph
  off : On (T.sites ∪ ⋃ j, (L j).sites)ᶜ C ∧ On M.sitesᶜ C'
  pos : 0 < rk C'
  rk_eq : rk C * (T.unit * jets L α) = rk C' * M.unit
  onto : θ.image (C ⊓ T.space ⊓ spaces L) = C' ⊓ M.space
  ties : rk (θ.image (C ⊓ T.space ⊓ spaces L ⊓ starRelations T L α)) ≤ ε * (rk C' * M.unit)
  ker : exc (C ⊓ T.space ⊓ spaces L ⊓ θ.ker) (Stars.starRelations T L α) ≤ ε * (rk C' * M.unit)
  kernels (j x) : ∀ ψ ∈ cells, S.Fits (Option.elim' T L j) ψ →
    dist (θ.image (C ⊓ T.space ⊓ spaces L ⊓ (Option.elim' T L j).K x ψ)) (C' ⊓ M.K x ψ) ≤ ε * (rk C' * M.unit)

def Variety.Var.Formulas (v : S.Var) (𝒰 : Ultrafilter ℕ) (w : ℝ) (s : J → Op (FieldUltrapower 𝒰 Ω)) : Prop := ∃ X : ℕ → J → Ω.Sub (Unit ⊕ Unit),
  (∀ l, (s l).graph = ulim 𝒰 (X · l)) ∧ ∀ ε > 0, ∀ᶠ i in 𝒰, ∃ T ∈ v.frames, ∃ T' ∈ v.frames, ∃ (α β : Cell G) (κ : Type) (_ : Fintype κ),
    Disjoint T.sites T'.sites ∧ S.Fits T α ∧ S.Fits T' β ∧ α ≠ 0 ∧ β ≠ 0 ∧ (∀ k, T.width k ≤ w ∧ T'.width k ≤ w) ∧
    Fintype.card κ * (T.unit * α.area * (T'.unit * β.area)) ≤ 1 + ε ∧ ∃ (q : Ω.Map κ Unit) (c : J → Ω.Map Unit κ), v.field q.graph ∧
      (T.box T' v.pt α β).pow κ ≤ q.ker ∧ ∀ l, v.const (c l).graph ∧ (c l).range ≤ (T.space ⊓ T'.space).pow κ ∧ dist (q.comp (c l)).graph (X i l) ≤ ε

structure Variety.Var.IsForms (v : S.Var) (𝒰 : Ultrafilter ℕ) (𝒜 : Forms (FieldUltrapower 𝒰 Ω) (Unit × Fin 2) G.m) : Prop where
  const : 𝒜.const = v.const.upow 𝒰
  field {L L' f} : f ∈ 𝒜.Hom L L' → v.field.upow 𝒰 f.graph
  translate : ∃ t : (ℕ → G) → 𝒜.Line →* 𝒜.Line, (∀ L, t 1 L = L) ∧ (∀ g h L, t (g * h) L = t h (t g L)) ∧ ∀ g,
    (∀ L, (𝒜.IsLine L → 𝒜.IsLine (t g L)) ∧ 𝒜.width (t g L) = 𝒜.width L ∧ 𝒜.sites (t g L) = 𝒜.sites L ∧ ∀ s : Equiv.Perm Site, t g (s • L) = s • t g L) ∧
    ∀ L L', ∀ f ∈ 𝒜.Hom L L', ∀ f' : Op (FieldUltrapower 𝒰 Ω), (∃ X : ℕ → Ω.Sub (Unit ⊕ Unit),
      (∀ i, v.field (X i)) ∧ f.graph = ulim 𝒰 X ∧ f'.graph = ulim 𝒰 fun i => v.act (g i) (X i)) → f' ∈ 𝒜.Hom (t g L) (t g L')
  charts {w} {T : ℕ → Frame Ω G P} : (∀ i, T i ∈ v.frames ∧ (T i).width = w) → ∃ t : ℕ → Set (Cell G), (∀ i, t i ∈ G.thin) ∧ ∀ α : ℕ → Cell G, (∀ i, α i ∈ t i) →
    ∃ (L : 𝒜.Line) (n : ℕ → ℕ) (q : ∀ i, Ω.Map (Fin (n i)) Unit), 𝒜.IsLine L ∧ 𝒜.width L = (w ·.2) ∧ Tendsto (fun i => n i * ((T i).unit * (α i).area)) 𝒰 (𝓝 1) ∧
      (∀ i, v.field (q i).graph ∧ (T i).space.pow _ ⊓ (q i).ker = ((T i).K v.pt (α i)).pow _) ∧
      letI sec := {f : Op (FieldUltrapower 𝒰 Ω) | ∃ c : ∀ i, Ω.Map Unit (Fin (n i)), (∀ i, v.const (c i).graph ∧ (c i).range ≤ (T i).space.pow _) ∧
        f.graph = ulim 𝒰 fun i => ((q i).comp (c i)).graph}
      sec ⊆ 𝒜.Hom 1 L ∧ ∀ δ : Unit × Fin 2 → ℝ, (∀ s, 0 < δ s) → ∃ (r : ℕ) (y : Fin r → Op (FieldUltrapower 𝒰 Ω)), (∀ i, y i ∈ sec ∧ On (𝒜.sites L) (y i).graph) ∧
        ∀ E, 𝒜.IsLine (E * L) → δ ≤ 𝒜.width E → 𝒜.len (fun _ => E) (.of fun _ : Unit => y) = Forms.vol G.m (𝒜.width E + 𝒜.width L)
  twigs {w : ℝ} : 0 < w → ∃ L, 𝒜.IsLine L ∧ 𝒜.width L = (fun _ => w) ∧ ∀ {J : Type} [Fintype J] (s : J → Op (FieldUltrapower 𝒰 Ω)), (∀ l, s l ∈ 𝒜.Hom 1 L) →
    ∀ w' ∈ Set.Ioc 0 w, ∃ u, v.field.upow 𝒰 (Op.graph u) ∧ IsUnit u ∧ v.Formulas 𝒰 w (s · * u) ∧ v.Formulas 𝒰 w' ![1, u]

end SteinbergForms
