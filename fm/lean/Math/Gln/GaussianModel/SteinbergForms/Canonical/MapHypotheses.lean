import Gln.GaussianModel.SteinbergForms.Canonical.NearlyRational
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.FamilyValue
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling
open SteinbergRankThree (Bop)
open Cover.Lengths (Reads value)

variable {n : ℕ} [NeZero n] {ι κ : Type} [Finite κ]

section
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] (Y : Fibre n K)

def probe [Fintype κ] (E : Filling.Divisor n) (θ : ℝ) (A : Y.Pt → K.Sub κ) (S : K.Mod κ) {D} (X : K.Mod (Fin (Y.dim D))) : ℝ :=
  len (S ⊡ (Y.gauss.jet D E).act X) (ball θ ⊔ sub ((value Y A).left _))

def HasFewSections₂ [Fintype κ] (T : K.Sub κ) (A : Y.Pt → K.Sub κ) (D : Filling.Divisor n) (v e : ℝ) : Prop := ∃ B X Γ, Reads Y B X ∧
  (Y.gauss.mean fun y => exc (B y) (A y)) ≤ e ∧ exc (T.tens (Y.frame D)) Γ ≤ v ∧ ∀ E, ((Y.gauss.jet D E).right κ).image Γ ≤ X.left _

end

structure Chart.IsLine (C : Chart n) {N : ℕ} (θ η : ℝ) (w : Fin 2 → ℝ) (q c : C.Fun) (t a : Fin N → C.Fun) (B : C.Pt → C.K.Sub (Fin N)) : Prop where
  integral (y) : (q y).lattice ≤ ball 0 ∧ ∀ i, (t i y).lattice ≤ ball 0
  unit : θ - η ≤ C.size θ q
  narrow : C.Narrow θ η c
  form (i) : C.IsForm w (a i)
  near : C.length θ (.of fun (_ : Unit) i => a i - q * t i * c) ≤ η
  onto : θ - η ≤ C.length θ (.of fun _ : Unit => t)
  kernel : (C.mean fun y => dist (Bop.toMap (.of fun (_ : Unit) i => t i y)).ker (B y)) ≤ η

def related {K : Lin} [Tensor K] [ValuedField K] (θ s : ℝ) {a : Type} [Finite a] (G : K.Sub (a ⊕ κ)) : K.Mod a := ((ball θ).prod (ball s) ⊔ sub G).comap .inl

def Chart.vol (C : Chart n) (w : Fin 2 → ℝ) : ℝ := letI := C.datum; rk (C.Y.frame (C.div w))

def Chart.Generates (C : Chart n) {N : ℕ} (θ γ δ : ℝ) (w : Fin 2 → ℝ) (a : Fin N → C.Fun) : Prop :=
  θ * (C.vol (w + fun _ => δ) / C.vol 1 - γ) ≤ C.image θ (fun _ => δ) (w + fun _ => δ) (.of fun _ : Unit => a)

variable {C : ι → Chart n} (Q : Common C)

structure FrameWithKernels where
  sites : Set Site
  countable : sites.Countable
  off (p) : Disjoint (C p).sites sites
  space : Q.F.Sub Unit
  rational : Q.k space
  Cell : Type
  thin : Filter Cell
  [neBot : thin.NeBot]
  μ : Cell → ℝ
  small : Tendsto μ thin (𝓝 0)
  K : Cell → Family C Unit
  on_space : On sites space
  on (β p y) : On sites (K β p y)
  le (β p y) : K β p y ≤ Q.emb p space
  mem (β) : Q.Mem (K β)
  old (β p) : (C p).mean.IsMeanExchangeable (K β p)
  reads (β p) : letI := (C p).datum; Reads (C p).Y (K β p) (value (C p).Y (K β p))
  exc_eq : ∀ᶠ β in thin, 0 < μ β ∧ ∀ p y, exc (Q.emb p space) (K β p y) = μ β
  list : ∀ e > 0, ∀ᶠ β in thin, ∀ p, ∃ c, ∀ d ≥ 0, ∀ Λ ≤ twist (-d) (lat (Q.emb p space)),
    μ β * (len Λ (ball 0) / rk space - e * d - c) ≤ (C p).mean fun y => len Λ (ball 0 ⊔ sub (K β p y))

attribute [instance] FrameWithKernels.neBot

variable {Q}

structure FrameWithKernels.Solves (T : FrameWithKernels Q) (p : ι) {N : ℕ} (B : (C p).Pt → (C p).K.Sub (Fin N)) (I : (C p).Pt → (C p).K.Mod (Fin N)) (U : Set Site)
    (D E : Fin 2 → ℝ) (θ e k l : ℝ) where
  ν : ℝ
  sites : Set Site
  Z : (C p).Pt → (C p).K.Sub Unit
  Γ : (C p).K.Sub Unit
  S : (C p).K.Mod (Fin N)
  pos : 0 < ν
  small : 2 * ν ≤ 1 ∧ k * ν ≤ 1
  countable : sites.Countable
  off : Disjoint ((C p).sites ∪ T.sites ∪ U) sites
  on (y) : On sites (Z y)
  on_Γ : On (sites ∪ T.sites) Γ
  lies : Lies ((C p).sites ∪ T.sites)ᶜ S
  reads : letI := (C p).datum; Reads (C p).Y Z (value (C p).Y Z)
  exc_eq (y) : exc ⊤ (Z y) = ν
  corank : exc (Q.emb p T.space) Γ ≤ (1 + e) * ν * rk T.space
  box : ∀ᶠ β in T.thin, ∀ᶠ y in (C p).mean.ae, Γ ≤ T.K β p y ⊔ Z y
  le : S ≤ ball 0
  rk_le : rk (span S) ≤ k * ν
  inside : ((C p).mean fun y => len S (I y ⊔ sub ((Z y).pow _))) ≤ e * θ * ν
  spans : letI := (C p).datum; ν * l ≤ probe (C p).Y ((C p).div E) θ (fun y => B y ⊔ (Z y).pow _) S (lat ((C p).Y.frame ((C p).div D)))

variable (Q) in
structure Twigs where
  Fun {a : Type} [Finite a] : Family C a → Prop
  mem {a : Type} [Finite a] {B : Family C a} : Fun B → Q.Mem B
  Line {N} (w : Fin 2 → ℝ) (η : ℝ) : Family C (Fin N) → Prop
  line_mono {N w η η'} {B : Family C (Fin N)} : Line w η B → η ≤ η' → Line w η' B
  line {N w η} {B : Family C (Fin N)} : Line w η B → Fun B
  reads {N U} {B : Family C (Fin N)} (p) : Fun B → U.Countable → Disjoint (C p).sites U → (∀ y, On U (B p y)) →
    letI := (C p).datum; Reads (C p).Y (B p) (value (C p).Y (B p))
  frames : ℝ → Set (FrameWithKernels Q)
  exists_frame {U : Set Site} : U.Countable → ∀ δ > 0, ∃ T ∈ frames δ, Disjoint U T.sites
  few {δ T} : T ∈ frames δ → ∀ ε > 0, ∀ e > 0, ∀ᶠ β in T.thin, ∀ p, letI := (C p).datum
    HasFewSections₂ (C p).Y (Q.emb p T.space) (T.K β p) ((C p).div fun _ => ε) (T.μ β * ((C p).vol (fun _ => ε + δ) + e)) (T.μ β * e)
  product_line_bound {w : Fin 2 → ℝ} : (∀ k, 0 < w k) → ∀ δ > 0, ∀ ε > 0, ∀ e > 0, ∀ᶠ η in 𝓝[>] 0, ∀ T ∈ frames δ, ∀ {N} (B : Family C (Fin N)), Line w η B →
    ∀ p (U : Set Site), U.Countable → Disjoint (C p).sites U → Disjoint U T.sites → (∀ y, On U (B p y)) → ∀ᶠ β in T.thin, letI := (C p).datum
      HasFewSections₂ (C p).Y ((Q.emb p T.space).pow _) (fun y => B p y ⊔ (T.K β p y).pow _) ((C p).div fun _ => ε) (T.μ β * ((C p).vol (w + fun _ => ε + δ) + e)) (T.μ β * e) ∧
      ∃ G, exc ((Q.emb p T.space).pow _) G ≤ ((C p).vol (w + fun _ => δ) / (C p).vol (fun _ => δ) + 1) * rk T.space ∧
        ((C p).mean fun y => exc G (B p y ⊔ (T.K β p y).pow _)) ≤ T.μ β * e

namespace Twigs
variable (X : Twigs Q)

def IsLine {N : ℕ} (U : Set Site) (θ η : ℝ) (w : Fin 2 → ℝ) (q : Tuple C) (t a : Fin N → Tuple C) (B : Family C (Fin N)) : Prop :=
  X.Line w η B ∧ (∀ p y, On U (B p y) ∧ (q p y).On U ∧ ∀ i, (t i p y).On U) ∧ (∀ i, Q.NearMap η fun p y => Bop.val (t i p y)) ∧
    ∀ p, Disjoint (C p).sites U ∧ ∃ c, (C p).IsLine θ η w (q p) c (t · p) (a · p) (B p)

def Pure : Prop := ∀ w : Fin 2 → ℝ, (∀ k, 0 < w k) → ∃ N : ℝ → ℝ → ℕ, ∀ θ ≥ 1, ∀ η > 0, ∀ (s : Finset (ℝ × ℝ)) (S : Set Site), S.Countable →
  ∃ U q, U.Countable ∧ Disjoint S U ∧ ∀ γ > 0, ∀ δ > 0, (γ, δ) ∈ s →
    ∃ (t a : Fin (N γ δ + 1) → Tuple C) (B : _), X.IsLine U θ η w q t a B ∧ ∀ p, ∀ δ' ∈ Set.Icc δ δ⁻¹, (C p).Generates θ γ δ' w (a · p)

def _root_.SteinbergForms.Canonical.Chart.Holds (C : Chart n) (θ a l : ℝ) (w : Fin 2 → ℝ) (q : C.Fun) (I : C.Pt → C.K.Mod Unit) : Prop := letI := C.datum
  (∃ (A : C.Pt → C.K.Sub Unit) (U : Set Site), U.Countable ∧ Disjoint C.sites U ∧ (∀ y, On U (A y)) ∧ Reads C.Y A (value C.Y A) ∧
    (C.mean fun y => len (lat (A y)) (ball θ ⊔ (Bop.val (q y)).act (ball 0 ⊓ I y))) ≤ a * θ ∧
    ∀ E, len (lat (C.Y.frame (C.div w))) (ball θ ⊔ (C.Y.gauss.jet _ E).submodulePreimage ((ball θ ⊔ sub (value C.Y A)).pow _)) ≤ θ * C.vol w - l) ∨
  ∃ (m : ℕ) (s : Fin m → C.Fun) (r : C.Fun) (u v v' : Fin 2 → ℝ), (∀ k, 0 < u k) ∧ w ≤ u + v ∧ (∀ j, C.IsForm v (s j)) ∧ C.IsForm v' r ∧
    (C.mean fun y => len ((Finset.univ.sup fun j => (Bop.val (s j y)).act (ball 0 ⊓ (Bop.val (r y)).submodulePreimage (ball θ))) ⊓ ball 0)
      ((Bop.val (q y)).act (ball 0 ⊓ I y) ⊔ ball θ)) ≤ a * θ ∧
    l + θ * (C.vol (u + v) - C.vol w) ≤ len (Finset.univ.sup fun j => (C.Y.act (C.div u) (C.div (u + v)) (s j)).act
      (ball 0 ⊓ (C.Y.act (C.div u) (C.div (u + v')) r).submodulePreimage (ball θ))) (ball θ)

def Slow : Prop := ∀ w : Fin 2 → ℝ, (∀ k, 0 < w k) → ∀ b > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ k, ∀ δ₀ > 0, ∀ e > 0, ∃ a' > 0, ∃ γ > 0, ∃ δ > 0, ∀ N, ∀ θ ≥ 1, ∀ᶠ η in 𝓝[>] 0,
  ∀ (U : Set Site) (q : Tuple C) (t a : Fin N → Tuple C) (B), U.Countable → X.IsLine U θ η w q t a B → (∀ p, (C p).Generates θ γ δ w (a · p)) →
    ∀ (κ : Type) [Fintype κ] (G : Family C (Unit ⊕ κ)), Q.Near η G → (∀ p y, On U (G p y)) → ∀ s ∈ Set.Icc 0 θ, ∀ T ∈ X.frames δ₀, Disjoint U T.sites →
      ∀ p l, (C p).Holds θ a' l w (q p) (fun y => related θ s (G p y)) →
        Nonempty (T.Solves p (B p) (fun y => (Bop.toMap (.of fun (_ : Unit) i => t i p y)).submodulePreimage (related θ s (G p y))) U (fun _ => ε) (w + fun _ => ε) θ e k (l - b * θ))

end Twigs
end SteinbergForms.Canonical
