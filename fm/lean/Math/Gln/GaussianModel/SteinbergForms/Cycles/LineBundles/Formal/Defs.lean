import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.Formal.Polymatroid
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundleForms

namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Maass
open GaussianFoundations.Laurent (Op)
open scoped Pointwise

variable {K : Lin} [Tensor K] {G : DimGroup} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem vol_eq {w : ι → Width} (p : 0 ≤ w) : SteinbergForms.Forms.vol G.m (fun s : ι × Fin 2 => w s.1 s.2) = widthVolume G w := by
  simp only [SteinbergForms.Forms.vol, widthVolume, DimGroup.vol, Fintype.prod_prod_type, fun j k => max_eq_left (show 0 ≤ w j k from p j k)]

structure Base.IsSymmetry (B : Base K G ι) (τ : SitedFieldEmbedding K K) : Prop where
  onto (x : Op K) : ∃ y : Op K, y.map τ.toHom = x
  len {a b : Type} [Fintype a] [Fintype b] (n : ℕ) (f : Matrix a b (Op K)) : B.len n (f.map (Op.map τ.toHom)) = B.len n f
  twigs (j : ι) : ∀ w ≥ 0, ∃ s ∈ B.twigs, ∃ t ∈ B.twigs, (s.factor = j ∧ s.width = w) ∧ (t.factor = j ∧ t.width = w) ∧ s.gen.ops.MapsTo (Op.map τ.toHom) t.gen.ops

structure Base.Forms (B : Base K G ι) extends SteinbergForms.Forms K (ι × Fin 2) G.m where
  line : Gen K → (ι → Width) → Line
  const_eq : const = B.const
  line_one : line 1 0 = 1
  line_mul {X Y : Gen K} {v w : ι → Width} : IsStar B.twigs X v → IsStar B.twigs Y w → Disjoint X.sites Y.sites → line (X * Y) (v + w) = line X v * line Y w
  sites_line (X : Gen K) (w : ι → Width) : sites (line X w) = X.sites
  width_line (X : Gen K) (w : ι → Width) : width (line X w) = fun s => w s.1 s.2
  isLine {X : Gen K} {w : ι → Width} : IsStar B.twigs X w → IsLine (line X w)
  mem_hom {X Y : Gen K} {v w : ι → Width} {f : Op K} : IsStar B.twigs X v → IsStar B.twigs Y w →
    (f ∈ Hom (line X v) (line Y w) ↔ ∀ n, (B.len n).IsBoundedAbove (f • X.ops ∪ Y.ops) (widthVolume G (root n + w)))
  len_line {a b : Type} [Fintype a] [Fintype b] {κ : b → Type} [∀ j, Fintype (κ j)] {X : b → Gen K} {Y : Gen K} {w : b → ι → Width} {n : ℕ}
    {f : Matrix a b (Op K)} {y : ∀ j, κ j → Op K} : IsStar B.twigs Y (root n) → (∀ p j, On Y.sitesᶜ (f p j).graph) →
      (∀ j, IsStar B.twigs (X j) (w j) ∧ Disjoint (X j).sites Y.sites ∧ (∀ q, y j q ∈ (X j).ops) ∧ widthVolume G (root n + w j) ≤ B.len n (row (y j))) →
        len (fun j => line (X j * Y) (w j + root n)) f = B.len n (.of fun p (q : Σ j, κ j) => f p q.1 * y q.1 q.2)
  spans {a b : Type} [Fintype a] [Fintype b] {L : b → Line} (f : Matrix a b (Op K)) : (∀ j, IsLine (L j)) → ∀ ε > 0,
    ∃ (n : ℕ) (E : Line) (h : Matrix b (Fin n) (Op K)), IsLine E ∧ toLines.IsMap (fun _ => E) L h ∧ f * h = 0 ∧
      ∑ j, SteinbergForms.Forms.vol G.m (width (L j)) ≤ len L f + len (fun _ => E) h + ε
  exists_sum {X : Gen K} {w : ι → Width} {δ : ι × Fin 2 → ℝ} : IsStar B.twigs X w → (∀ s, 0 < δ s) → ∃ (r : ℕ) (x : Fin r → Op K), (∀ k, x k ∈ X.ops) ∧
    ∀ E, IsLine (line X w * E) → δ ≤ width E → len (fun _ => E) (row x) = SteinbergForms.Forms.vol G.m (width (line X w * E)) ∧
      ∀ f ∈ Hom 1 (line X w * E), ∃ z : Fin r → Op K, (∀ k, z k ∈ Hom 1 E) ∧ ∑ k, x k * z k = f
  act {τ : SitedFieldEmbedding K K} : B.IsSymmetry τ → Line →* Line
  act_id {τ : SitedFieldEmbedding K K} (h : B.IsSymmetry τ) (L : Line) : τ = .id K → act h L = L
  act_comp {ρ σ τ : SitedFieldEmbedding K K} (a : B.IsSymmetry ρ) (b : B.IsSymmetry σ) (c : B.IsSymmetry τ) (L : Line) : ρ = σ.comp τ → act a L = act b (act c L)
  act_spec {τ : SitedFieldEmbedding K K} (h : B.IsSymmetry τ) (L : Line) :
    (IsLine L → IsLine (act h L)) ∧ width (act h L) = width L ∧ sites (act h L) = sites L ∧ ∀ s : Equiv.Perm Site, act h (s • L) = s • act h L
  act_hom {τ : SitedFieldEmbedding K K} (h : B.IsSymmetry τ) {L L' : Line} {f : Op K} : f ∈ Hom L L' → f.map τ.toHom ∈ Hom (act h L) (act h L')

end SteinbergForms.Twigs
