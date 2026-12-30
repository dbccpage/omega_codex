import Gln.GaussianModel.SteinbergForms.Variety.Similarity
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.SimplexLimit
import Gln.GaussianModel.MaassForms.RichFields.HallStatement

noncomputable section

namespace SteinbergForms

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergForms.Frame

variable {Ω : Lin} [Tensor Ω] {G : DimGroup} {P V E I ι : Type} [MulAction G P]

def Cube.sum [Finite ι] (A : ι → Ω.Sub Unit) : Ω.Sub ι := inter fun x => (A x).comap (.pull fun _ => x)

omit [Tensor Ω] in
@[simp] theorem Cube.mem_sum [Finite ι] {A : ι → Ω.Sub Unit} {v} : v ∈ Cube.sum A ↔ ∀ x, (fun _ => v x) ∈ A x := by simp [Cube.sum]

namespace Cube

variable [Fintype I] [LinearOrder I] (A B : Finset I → Ω.Sub Unit) (k : ℕ)

variable (I) in
def d : Mat (Finset I) (Finset I) := .of (fun f s => ∑ c ∈ s, (-1 : ℤ) ^ #(s.filter (· < c)) • f (s.erase c)) (by simp)

def part : Ω.Sub (Finset I) := sum fun s => if #s = k then A s else ⊥

def coh : ℝ := exc (part A k ⊓ (sum B).comap (d I)) (sum B ⊔ (sum A).map (d I))

end Cube

open Classical in
def Cube.mask {ι : Type} [Finite ι] (q : ι → Prop) : Mat ι ι := .of fun v a => if q a then v a else 0

def Scalar.Crowds {ι : Type} [Finite ι] (S Q : Set Site) (N G : Ω.Sub Unit) (ε : ℝ) (J : Ω.Sub ι) : Prop := ∀ ⦃X⦄, On (S ∪ Q)ᶜ X → ∀ q, J ⊓ X ≤ (N.pow ι).comap (Cube.mask q) → ∃ Z : Ω.Sub ι, (∀ U, On U (J ⊓ X) → On (U \ S) Z) ∧
  rk (J ⊓ X ⊓ (G.pow ι).comap (Cube.mask q)) + (rk N - rk G) * rk Z ≤ rk (J ⊓ X ⊓ Z.comap (Cube.mask q)) + ε

structure Scalar.Tests (k : SubField Ω) where
  ι : Type
  [finite : Finite ι]
  sub : Ω.Sub ι
  const : k sub

attribute [instance] Scalar.Tests.finite

structure Choice (U : I → Set Site) (N : I → Ω.Sub Unit) (r : I → ℝ) where
  sub : I → Ω.Sub Unit
  spare : I → Set Site
  countable (i) : (spare i).Countable
  fresh (i j) : Disjoint (U i) (spare j)
  disjoint : Pairwise fun i j => Disjoint (spare i) (spare j)
  on_sub (i) : On (U i ∪ spare i) (sub i)
  le (i) : sub i ≤ N i
  rk_sub (i) : rk (sub i) = r i

namespace Choice

variable {U : I → Set Site} {N : I → Ω.Sub Unit} {r : I → ℝ} [Finite ι]

def meet (x : Choice U N r) (J : Ω.Sub ι) (p : ι → Finset I) : ℝ := rk (J ⊓ Cube.sum fun a => (p a).inf x.sub)

def general (k : SubField Ω) : Filter (Choice U N r) :=
  𝓟 {x | ∀ i, k (x.sub i)} ⊓ (⨅ R : {R : Set Site // R.Countable}, 𝓟 {x | ∀ i, Disjoint R.1 (x.spare i)}) ⊓
    ⨅ (J : Scalar.Tests k) (ε : Set.Ioi (0 : ℝ)), 𝓟 {x | ∀ i, Scalar.Crowds (U i) (x.spare i) (N i) (x.sub i) ε J.sub}

end Choice

def Frames.Small (S : Frames Ω G P) (ψ : Cell G) : Prop := ∃ g h : G, (∀ u ∈ ψ.supp, g * u * h ∈ S.nhd) ∨ ∀ u ∈ ψ.supp, g * u⁻¹ * h ∈ S.nhd

variable (G V E) in
structure Forest where
  (src tip : E → V)
  cell : E → Cell G
  injective : Function.Injective tip
  depth : ∃ d : V → ℕ, ∀ e, d (src e) < d (tip e)

variable [Complete Ω] [Fintype V] [Fintype E] (S : Frames Ω G P)

namespace Forest

variable (F : Forest G V E) (T : V → Frame Ω G P)

abbrev diag (e : E) (ψ : Cell G) : Ω.Sub Unit := (T (F.src e)).D (T (F.tip e)) ψ

open Classical in
def load (v : V) : Width := ∑ e with F.src e = v ∨ F.tip e = v, (F.cell e).peak

structure Wide : Prop extends S.IsFamily T where
  small (e) : S.Small (F.cell e)
  wide (v) : S.bound • F.load v ≤ (T v).width

def monomial (c : E → Cell G) : Ω.Sub Unit := joint T ⊓ univ.inf fun e => F.diag T e (c e)

end Forest

structure Frames.Slides : Prop where
  distrib {V E κ κ' : Type} [Fintype V] [Fintype E] [Fintype κ] [Fintype κ'] {F : Forest G V E} {T} {c : κ → E → Cell G} {c' : κ' → E → Cell G} :
    F.Wide S T → (∀ x, c x ≤ F.cell) → (∀ x, c' x ≤ F.cell) → (univ.sup fun x => F.monomial T (c x)) ⊓ (univ.sup fun x => F.monomial T (c' x)) ≤
      univ.sup fun x : κ × κ' => F.monomial T (c x.1 ⊔ c' x.2)
  slide {T : Fin 3 → Frame Ω G P} {α φ ψ : Cell G} : S.IsFamily T → S.Small α → S.Small φ →
    (∀ v, S.bound • ![α.peak, α.peak + φ.peak, φ.peak] v ≤ (T v).width) → (∀ v ≠ 1, S.bound • ψ.peak ≤ (T v).width) → φ.Margin α ψ →
      (T 0).D (T 2) ψ ⊓ (T 1).space ≤ (T 0).D (T 1) α ⊔ (T 1).D (T 2) φ
  mul_le {T : Fin 4 → Frame Ω G P} {α β ψ A C : Cell G} : S.IsFamily T → S.Small α → S.Small β → S.Small C →
    (∀ v, S.bound • ![α.peak + C.peak, α.peak ⊔ ψ.peak, β.peak + C.peak, β.peak ⊔ ψ.peak] v ≤ (T v).width) → A ≤ C →
      (∀ u c v a w b, (u, c) ∈ C - A → (v, a) ∈ α → (w, b) ∈ β → (w * u * v⁻¹, c + a + b) ∈ ψ) →
        (T 0).D (T 2) A ⊓ (T 1).D (T 3) ψ ≤ (T 0).D (T 1) α ⊔ (T 2).D (T 3) β ⊔ (T 0).D (T 2) C

variable (G V E I) in
structure Twigs extends Forest G V E where
  thin : Finset E
  edges : I → Finset E
  subset (i) : edges i ⊆ thin
  disjoint : Pairwise fun i j => Disjoint (edges i) (edges j)
  leaf {e} : e ∈ thin → ∀ e', src e' ≠ tip e

namespace Twigs

variable [Fintype I] (F : Twigs G V E I) (T : V → Frame Ω G P) (ρ : I → ℕ) (i : I)

def sites : Set Site := ⋃ e ∈ F.edges i, (T (F.tip e)).sites

def space : Ω.Sub Unit := (F.edges i).inf fun e => (T (F.tip e)).space

def jets : ℝ := ∏ e ∈ F.edges i, (T (F.tip e)).unit * (F.cell e).area

abbrev Sections := Choice (F.sites T) (F.space T) fun i => ρ i * F.jets T i

open Classical in
def rel (s : Finset I) : Ω.Sub Unit := ({e | ∀ i, e ∈ F.edges i → i ∈ s} : Finset E).sup fun e => F.diag T e (F.cell e)

def unit (t : Width) : ℝ := (∏ v, (T v).unit * G.vol t) * ∏ e ∈ F.thin, (F.cell e).area / G.vol t

structure Fits (η : ℝ) (t : Width) : Prop extends F.Wide S T where
  width_le (v) : (T v).width ≤ t
  supp {e} : e ∈ F.thin → (F.cell e).supp ⊆ S.nhd
  peak_le {e} : e ∈ F.thin → (F.cell e).peak ≤ η • (T (F.src e)).width ∧ (F.cell e).peak ≤ η • (T (F.tip e)).width

variable [LinearOrder I]

def coh (x : I → Ω.Sub Unit) (k : ℕ) : ℝ := Cube.coh (fun s => joint T ⊓ sᶜ.inf x) (F.rel T) k

def CohLe (p : Finset ℕ) (c : ℝ) : Prop :=
  ∀ ε > 0, ∃ x : F.Sections T ρ, (∀ v i, Disjoint (T v).sites (x.spare i)) ∧ ∑ k ∈ p, F.coh T x.sub k ≤ c + ε

def width : Width := ∑ e ∈ F.edges i, (T (F.tip e)).width

end Twigs

def DimGroup.gens (G : DimGroup) (v : ℕ) : ℕ := (2 * G.m + 1) ^ (4 * v * (2 * G.m + 1))

def DimGroup.loss (G : DimGroup) (v : ℕ) : ℝ := G.gens v * (100 * (G.m + 1)) ^ (2 * G.m + 2)

def DimGroup.far (G : DimGroup) (bound : ℝ) (n : ℕ) : ℝ := (10 * (G.m + 1) * bound) ^ (2 * G.m + n + 2)

def Frames.Regular : Prop := ∀ n : ℕ,
  ∀ ε > 0, ∀ᶠ η in 𝓝[>] 0, ∀ (V E I : Type) [Fintype V] [Fintype E] [Fintype I] [LinearOrder I] (F : Twigs G V E I) T t,
  Fintype.card V ≤ n → Fintype.card I ≤ n → F.Fits S T η t → F.CohLe T 1 (range (Fintype.card I)) (ε * F.unit T t)

def Frames.Positive : Prop := ∀ n v : ℕ,
  0 < v → ∀ ε > 0, ∀ᶠ η in 𝓝[>] 0, ∀ (V E I : Type) [Fintype V] [Fintype E] [DecidableEq E] [Fintype I] [LinearOrder I]
  (F : Twigs G V E I) T t o (b : Finset I) (δ : ℝ), Fintype.card V ≤ n → F.Fits S T η t → (∀ e, F.src e = o ∧ (F.cell e).supp ⊆ S.nhd) →
    (∀ u ≠ o, ∃ e, F.tip e = u) → (∀ i, #(F.edges i) = 1) → #b ≤ 1 → δ ∈ Set.Icc 0 (8 * v : ℝ)⁻¹ → (∀ i ∉ b, F.width T i ≤ δ • t) →
      S.bound • ∑ e ∈ F.thinᶜ, (F.cell e).peak ≤ δ • t → ∑ u, (T u).width ∈ Set.Icc ((v : ℝ)⁻¹ • t + ∑ i, F.width T i + ∑ i ∈ bᶜ, F.width T i) t →
        F.CohLe T (fun i => if i ∈ b then G.gens v else 2) (Icc 1 (Fintype.card I))
          ((G.loss v * δ * ∏ e ∈ F.thinᶜ, (F.cell e).area / G.vol t + ε) * F.unit T t)

def Frames.Negative : Prop := ∀ n : ℕ,
  ∀ c ≥ G.far S.bound n, ∃ C, ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ᶠ η in 𝓝[>] 0, ∀ (V E : Type) [Fintype V] [Fintype E]
  (F : Twigs G V E (Fin m)) T t o, Fintype.card V ≤ n + m → F.Fits S T η t → (∀ e, F.tip e ≠ o) → (∀ e ∈ F.thin, F.src e = o) →
    (∀ i, ∃ e, F.edges i = {e} ∧ F.src e = o ∧ (T (F.tip e)).width = (c / m) • t) →
      ∀ k, F.CohLe T 2 {k} ((if k < 2 * G.m then ε else C) * F.unit T t)

variable (V E I) in
structure Scalar.Marks where
  (M N : V)
  order : I → ℕ
  (fst snd : I → E)

namespace Scalar.Marks

variable [Fintype I] [LinearOrder I] (D : Marks V E I) (F : Twigs G V E I) (T : V → Frame Ω G P) (γ α : Cell G)

def range (i : I) : Ω.Sub Unit := if D.order i = 0 then F.space T i else (T (F.tip (D.fst i))).D (T (F.tip (D.snd i))) ((D.order i : ℝ) • α)

def power (a : Option ℕ) (s : Finset I) : Ω.Sub Unit := a.elim ⊥ fun a => (T D.M).D (T D.N) (((a + ∑ i ∈ s, D.order i : ℕ) : ℝ) • γ)

def coh (a : ℕ) (b : Option ℕ) (x : I → Ω.Sub Unit) : ℕ → ℝ :=
  Cube.coh (fun s => joint T ⊓ sᶜ.inf x ⊓ (D.power T γ a s ⊔ F.rel T s)) fun s => D.power T γ b s ⊔ F.rel T s

def CohLe (a : ℕ) (b : Option ℕ) (k : ℕ) (c : ℝ) : Prop := ∀ ε > 0, ∃ x : Choice (F.sites T) (D.range F T α) (F.jets T),
  (∀ v i, Disjoint (T v).sites (x.spare i)) ∧ D.coh F T γ a b x.sub k ≤ c + ε

structure Fits (W : Set G) (τ : Width) (j : ℕ) : Prop where
  pos : τ.Pos
  ne : D.M ≠ D.N
  root {v} : v = D.M ∨ v = D.N → (∀ e, F.tip e ≠ v) ∧ S.bound • (F.load v + (j + ∑ i, D.order i) • τ) ≤ (T v).width
  supp {e} : e ∈ F.thin → (F.cell e).supp ⊆ W
  pair {i} : D.order i ≠ 0 → (∀ e, e ∈ F.edges i ↔ e = D.fst i ∨ e = D.snd i) ∧ F.src (D.fst i) = D.M ∧ F.src (D.snd i) = D.N
  wide {i e} : e ∈ F.edges i → S.bound • D.order i • τ ≤ (T (F.tip e)).width

end Scalar.Marks

def Frames.Skoda : Prop := ∀ O ∈ 𝓝 (1 : G), ∃ X : Scalar.Shape G, X.hi.supp ⊆ O ∧ ∀ (I : Type) [Fintype I] [LinearOrder I] (n : ℕ), ∀ ε > 0, ∀ᶠ m in atTop,
  ∀ᶠ W in (𝓝 1).smallSets, ∀ᶠ η in 𝓝[>] 0, ∀ (V E : Type) [Fintype V] [Fintype E] (F : Twigs G V E I) (D : Scalar.Marks V E I) T τ a (b : Option ℕ),
    Fintype.card V ≤ n → F.Fits S T η ((n : ℝ) • τ) → D.Fits S F T W τ (b.getD a) → a ≤ b.getD a → b.getD a + ∑ i, D.order i ≤ n →
      ∀ k < Fintype.card I, D.CohLe F T (τ • X.γ m) (τ • X.α m) a b k (ε * F.unit T τ)

structure Frames.Scalars : Prop extends S.Slides where
  torsionFree : IsAddTorsionFree Ω.M
  regular : S.Regular
  positive : S.Positive
  negative : S.Negative
  skoda : S.Skoda

end SteinbergForms
