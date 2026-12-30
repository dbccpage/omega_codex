import Gln.GaussianModel.SteinbergForms.Cycles.SheafLimits
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarProperties
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Operators

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Equiv
open GaussianFoundations.Laurent (Op)
variable {K Ω : Lin} [Tensor K] [Tensor Ω] [Complete Ω] {G : DimGroup} {P σ ι a b : Type} [MulAction G P] [Fintype σ] [Fintype ι] [Fintype a] [Fintype b]
  {m : ℕ}

def Forms.image {L : Lin} (f : Matrix a b (Op L)) : L.Sub a := Finset.univ.sup fun j =>
  (inter fun i => (f i j).graph.comap (.pull (Sum.map id fun _ => i)) : L.Sub (Unit ⊕ a)).map .snd

def Forms.vol (m : ℕ) (w : σ → ℝ) : ℝ := ∏ s, max (w s) 0 ^ m

variable (K σ) in
structure Lines where
  const : SubField K
  Line : Type
  [monoid : CommMonoid Line]
  [action : MulDistribMulAction (Perm Site) Line]
  IsLine : Line → Prop
  sites : Line → Set Site
  width : Line → σ → ℝ
  Hom : Line → Line → AddSubgroup (Op K)
  rich : const.Rich
  isLine_one : IsLine 1
  isLine_mul {L E} : IsLine (L * E) ↔ IsLine L ∧ IsLine E ∧ Disjoint (sites L) (sites E)
  isLine_smul {L} (g : Perm Site) : IsLine L → IsLine (g • L)
  countable (L) : (sites L).Countable
  sites_one : sites 1 = ∅
  sites_mul (L E) : sites (L * E) = sites L ∪ sites E
  sites_smul (g : Perm Site) (L) : sites (g • L) = g '' sites L
  smul_eq {g : Perm Site} {L} : (∀ s ∈ sites L, g s = s) → g • L = L
  width_mul (L E) : width (L * E) = width L + width E
  width_smul (g : Perm Site) (L) : width (g • L) = width L
  const_mem {L} {c : Op K} : IsLine L → const c.graph → On (sites L)ᶜ c.graph → c ∈ Hom L L
  comp_mem {L L' L'' f g} : g ∈ Hom L' L'' → f ∈ Hom L L' → g * f ∈ Hom L L''
  smul_mem {L L' f} (g : Perm Site) : f ∈ Hom L L' → g • f ∈ Hom (g • L) (g • L')
  twist_mem {L L' E} {f : Op K} : IsLine (L * E) → IsLine (L' * E) → On (sites E)ᶜ f.graph → (f ∈ Hom (L * E) (L' * E) ↔ f ∈ Hom L L')
  exists_line (w) : ∃ L, IsLine L ∧ width L = w
  exists_unit {L L'} : IsLine L → IsLine L' → width L ≤ width L' → ∃ f ∈ Hom L L', IsUnit f
  regular {L L' f} : f ∈ Hom L L' → width L = width L' → ∃ g ∈ Hom L' L, f * g * f = f
  width_le {L L' f} : f ∈ Hom L L' → f ≠ 0 → IsLine L ∧ IsLine L' ∧ width L ≤ width L'

attribute [instance] Lines.monoid Lines.action

def Lines.IsMap (𝒜 : Lines K σ) (L : b → 𝒜.Line) (L' : a → 𝒜.Line) (f : Matrix a b (Op K)) : Prop := ∀ i j, f i j ∈ 𝒜.Hom (L j) (L' i)

variable (K σ m) in
structure Forms extends Lines K σ where
  len {a b : Type} [Fintype a] [Fintype b] : (b → Line) → Matrix a b (Op K) → ℝ
  len_left {a b c : Type} [Fintype a] [Fintype b] [Fintype c] {L L' L''} {f : Matrix b c (Op K)} {g : Matrix a b (Op K)} :
    toLines.IsMap L L' f → toLines.IsMap L L'' (g * f) → len L (g * f) ≤ len L f
  len_right {a b c : Type} [Fintype a] [Fintype b] [Fintype c] {L L' L''} {f : Matrix b c (Op K)} {g : Matrix a b (Op K)} :
    toLines.IsMap L L' f → toLines.IsMap L' L'' g → len L (g * f) ≤ len L' g
  len_blocks {a b c d : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype d] {L L' E E'} {f : Matrix a b (Op K)} {g : Matrix c d (Op K)} {h} :
    toLines.IsMap L L' f → toLines.IsMap E E' g → toLines.IsMap E L' h →
      len (Sum.elim L E) (.fromBlocks f 0 0 g) = len L f + len E g ∧ len L f + len E g ≤ len (Sum.elim L E) (.fromBlocks f h 0 g)
  len_smul {a b : Type} [Fintype a] [Fintype b] {L L'} {f : Matrix a b (Op K)} (g : Perm Site) :
    toLines.IsMap L L' f → len (g • L) (f.map (g • ·)) = len L f
  len_const {a b : Type} [Fintype a] [Fintype b] {L L'} {f : Matrix a b (Op K)} {c : Op K} {U} : toLines.IsMap L L' f → const c.graph → On Uᶜ c.graph →
    (∀ j, sites (L j) ⊆ U) → (∀ i, sites (L' i) ⊆ U) → (∀ i j, On U (f i j).graph) → len L (f.map (c * ·)) = ‖c‖ * len L f
  len_le {a b : Type} [Fintype a] [Fintype b] {L L' w} {f : Matrix a b (Op K)} :
    toLines.IsMap L L' f → (∀ i, width (L' i) ≤ w) → len L f ≤ Forms.vol m w * rk (Forms.image f)
  le_len {a b : Type} [Fintype a] [Fintype b] {L L' w} {f : Matrix a b (Op K)} :
    toLines.IsMap L L' f → (∀ j, w ≤ width (L j)) → Forms.vol m w * rk (Forms.image f) ≤ len L f
  exists_regular {n : ℕ} (L : Fin n → Line) : IsLine (∏ i, L i) → (∀ i, 0 ≤ width (L i)) → ∃ (U : Fin n → Set Site) (x : Fin n → Op K),
    (∀ i, (U i).Countable ∧ sites (L i) ⊆ U i ∧ On (U i) (x i).graph ∧ x i ∈ Hom 1 (L i) ∧ IsUnit (x i)) ∧ Pairwise (fun i j => Disjoint (U i) (U j)) ∧
      ∀ (s : Finset (Fin n)) E, IsLine E → 0 ≤ width E → (∀ i ∈ s, Disjoint (U i) (sites E)) →
        Forms.vol m (width E + ∑ i ∈ s, width (L i)) - len (fun i : s => E * ∏ j ∈ s.erase i, L j) (.of fun (_ : Unit) i => x i) =
          ∑ t ∈ s.powerset, (-1) ^ (s \ t).card * Forms.vol m (width E + ∑ i ∈ t, width (L i))
  exists_kernel {a b : Type} [Fintype a] [Fintype b] {L L'} {f : Matrix a b (Op K)} : (∀ j, IsLine (L j)) → toLines.IsMap L L' f → ∀ ε > 0,
    ∃ (n : ℕ) (E : Line) (h : Matrix b (Fin n) (Op K)), IsLine E ∧ toLines.IsMap (fun _ => E) L h ∧ f * h = 0 ∧
      ∑ j, Forms.vol m (width (L j)) ≤ len L f + len (fun _ => E) h + ε
  exists_limit {L L'} {z : ℕ → Op K} (w : ℕ → Op K) (V : ℕ → Set Site) : (∀ n, z n ∈ Hom L L') →
    ∃ x ∈ Hom L L', ∀ k, (∀ᶠ n in atTop, On (V k) (z n - w k).graph) → On (V k) (x - w k).graph
  exists_lift {a b c : Type} [Fintype a] [Fintype b] [Fintype c] {L L'} {g : Matrix a b (Op K)} {f : Matrix a c (Op K)} {U : Set Site} :
    toLines.IsMap L L' g → toLines.IsMap 1 L' f → U.Countable → (∀ E, IsLine E → (∀ s, 0 < width E s) → Disjoint U (sites E) →
      len (Sum.elim (fun j => L j * E) fun _ => E) (.fromCols g f) ≤ len (fun j => L j * E) g) → ∃ h, toLines.IsMap 1 L h ∧ g * h = f
  exists_onto {L} {w : σ → ℝ} : IsLine L → 0 ≤ width L → (∀ s, 0 < w s) → ∃ (n : ℕ) (y : Fin n → Op K), (∀ i, y i ∈ Hom 1 L) ∧
    ∀ E, IsLine (E * L) → w ≤ width E → (∀ i, On (sites E)ᶜ (y i).graph) → len (fun _ => E) (.of fun _ : Unit => y) = Forms.vol m (width E + width L)
  exists_factor {E L f} : IsLine (E * L) → (∀ s, 0 < width E s) → 0 ≤ width L → f ∈ Hom 1 (E * L) →
    ∃ (n : ℕ) (y z : Fin n → Op K), (∀ i, y i ∈ Hom 1 L ∧ On (sites E)ᶜ (y i).graph ∧ z i ∈ Hom 1 E) ∧ f = ∑ i, y i * z i

variable {S : Variety Ω G P}

variable (K ι) in
structure FormsOn (F : S.Ground) extends Forms K (ι × Fin 2) G.m where
  emb : PartialFieldEmb F.const K
  const_eq : const = emb.range
  kernel : ι → Frame Ω G P → Cell G → K.Sub Unit

namespace FormsOn
variable {F : S.Ground} (𝒜 : FormsOn K ι F) (U : Set Site) (L : a → 𝒜.Line) (M : a → Tuple Ω G P ι)

def between (p q : a) : Set (Op K) := {f | f ∈ 𝒜.Hom (L p) (L q) ∧ On U f.graph}

structure Sections (tests : Set (Frame Ω G P × Cell G)) where
  scale : ℝ
  coeff : a → Ω.Sub Unit
  map : a → a → Op K → Op Ω
  scale_pos : 0 < scale
  const_coeff (p) : F.const (coeff p) ∧ On (U ∪ (M p).sites)ᶜ (coeff p)
  rk_coeff (p) : rk (coeff p) * (M p).unit = scale
  range_one (p) : (map p p 1).range = coeff p ⊓ (M p).space
  const {p q} : ∀ f ∈ 𝒜.between U L p q, F.const (map p q f).graph
  off {p q V} : V ⊆ U → Disjoint V (𝒜.sites (L p) ∪ 𝒜.sites (L q)) → ∀ f ∈ 𝒜.between U L p q, On Vᶜ f.graph → On Vᶜ (map p q f).graph
  map_add {p q} : ∀ f ∈ 𝒜.between U L p q, ∀ g ∈ 𝒜.between U L p q, map p q (f + g) = map p q f + map p q g
  map_mul {p q r} : ∀ f ∈ 𝒜.between U L p q, ∀ g ∈ 𝒜.between U L q r, map p r (g * f) = map q r g * map p q f
  map_const {p} {c : Op Ω} {f : Op K} : F.const c.graph → On (U \ 𝒜.sites (L p)) c.graph → f.graph = 𝒜.emb c.graph → map p p f = c * map p p 1
  rk_eq {b c : Type} [Fintype b] [Fintype c] (p : c → a) (q : b → a) (f : Matrix b c (Op K)) : (∀ i j, f i j ∈ 𝒜.between U L (p j) (q i)) →
    rk (Forms.image (.of fun i j => map (p j) (q i) (f i j))) = scale * 𝒜.len (L ∘ p) f
  isLocal {p q} : ∀ f ∈ 𝒜.between U L p q, ∀ i x ψ, S.Fits ((M p).frame i) ψ →
    ∀ y ∈ coeff p ⊓ (M p).space ⊓ ((M p).frame i).K x ψ, map p q f ∘ y ∈ ((M q).frame i).K x ψ
  le_D {p q} : ∀ f ∈ 𝒜.between U L p q, ∀ i ψ, ∀ T ∈ F.frames, (T, ψ) ∈ tests → T.sites ⊆ U \ 𝒜.sites (L q) → S.Fits T ψ → S.Fits ((M q).frame i) ψ →
    (f.range ≤ 𝒜.kernel i T ψ ↔ (map p q f).range ≤ ((M q).frame i).D T ψ)

structure Tied : Prop where
  sections {a : Type} [Fintype a] {U} (L : a → 𝒜.Line) (M : a → Tuple Ω G P ι) : U.Countable → (∀ p, 𝒜.IsLine (L p) ∧ 𝒜.sites (L p) ⊆ U) →
    (∀ p i, (M p).frame i ∈ F.frames ∧ Disjoint U ((M p).frame i).sites ∧ ∀ s, ((M p).frame i).width s = 𝒜.width (L p) (i, s)) →
      ∀ tests : Set _, tests.Countable → Nonempty (𝒜.Sections U L M tests)
  spans {L T ψ} {M : Tuple Ω G P ι} (i) : 𝒜.IsLine L → T ∈ F.frames → Disjoint T.sites (𝒜.sites L ∪ M.sites) →
    (∀ j, M.frame j ∈ F.frames ∧ ∀ s, (M.frame j).width s = 𝒜.width L (j, s)) → S.Fits T ψ → S.Fits (M.frame i) ψ → ∀ ε > 0,
      ∃ (n : ℕ) (E : 𝒜.Line) (h : Fin n → Op K), 𝒜.IsLine E ∧ (∀ k, h k ∈ 𝒜.Hom E L ∧ (h k).range ≤ 𝒜.kernel i T ψ) ∧
        rk (M.space ⊓ (M.frame i).D T ψ) / M.unit - ε ≤ 𝒜.len (fun _ => E) (.of fun _ : Unit => h)
  on_kernel (i) {T} (ψ) : T ∈ F.frames → On T.sites (𝒜.kernel i T ψ)
  kernel_le (i) {T} (ψ) : T ∈ F.frames → 𝒜.kernel i T ψ ≤ 𝒜.emb T.space
  excess_kernel (i) {T ψ} : T ∈ F.frames → S.Fits T ψ → exc (𝒜.emb T.space) (𝒜.kernel i T ψ) = T.unit * ψ.area

end FormsOn
end SteinbergForms
