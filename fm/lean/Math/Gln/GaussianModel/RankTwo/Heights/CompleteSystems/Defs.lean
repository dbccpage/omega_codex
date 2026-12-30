import Gln.GaussianModel.RankTwo.MainComponent.Defs
import Gln.GaussianModel.RankTwo.Heights.Frames.Space
import Gln.GaussianModel.Foundations.Ultralimits.Diagonal
import Gln.GaussianModel.RankTwo.Foundations.Weights.Constructions

noncomputable section
namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Lattices ValuedField Component Filter Topology MeasureTheory

variable {K : Lin} {P : Type}

variable (K P) in
@[ext] structure Frame extends Space K P where
  κ : ℝ

instance : SMul (Space K P) (Frame K P) := ⟨fun V X => ⟨V * X.toSpace, X.κ⟩⟩

variable [Tensor K] [ValuedField K] (𝓢 : Surface K P)

namespace Frame
variable (X : Frame K P) (m : Level) (k Λ : ℝ) (Y Z : K.Mod Unit)

protected structure Valid : Prop extends X.toSpace.Valid where
  κ_pos : 0 < X.κ

def pair : Samp K P × ℝ := (X.toSample₂, X.κ)

def len : ℝ := ValuedField.len Y Z / (X.κ * X.rank)

def defect : ℝ := X.share 𝓢.w (fun z => m (𝓢.plane z)) Y + X.share 𝓢.g (fun _ => k) Y

def hull : ℝ := 𝓢.g.lenHull (Λ * X.κ) Y (X.vanish fun _ => k) / (X.κ * X.rank)

structure Holds (c ε : ℝ) (Y : K.Mod Unit) : Prop where
  le : Y ≤ X.lat
  within : X.lat ≲ Y
  defect : X.defect 𝓢 m k Y ≤ ε
  len : X.len X.lat Y ≤ c + ε

structure IsUnit (S : Set Site) (H ε : ℝ) (g : K.Sub Unit) : Prop where
  countable : S.Countable
  sites : X.sites ⊆ S
  on_sites : On S g
  le : g ≤ X.source
  rk_eq : rk g = X.rank
  generates : 2 * H - ε ≤ X.defect 𝓢 H H (ValuedField.lat g)

end Frame

def copies (l : Filter (Samp K P × ℝ)) : Filter (Frame K P) := l.comap Frame.pair ⊓ 𝓟 {X | X.Valid}

def Frame.Keeps (T X : Frame K P) (v : Weight P) (e : P → ℝ) (t ε : ℝ) : Prop := Disjoint X.sites T.sites →
  ∀ Y ≤ X.lat, Lies T.sitesᶜ Y → ∀ J' ≤ X.lat * T.lat, X.lat * T.lat ≲ J' → ∃ J ≤ Y, Y ≲ J ∧ Lies T.sitesᶜ J ∧
    let N := X.toSpace • T
    (1 - t) * X.share v e J ≤ N.share v e J' + ε ∧ t * X.len Y J + N.len (J * T.lat) J' ≤ N.len (Y * T.lat) J'

structure Frames where
  late (a b : ℝ) : Filter (Samp K P × ℝ)
  isFrame {a b} : 0 < a → 0 < b → ∃ (I : Type) (𝒰 : Ultrafilter I) (_ : Unbounded (𝒰 : Filter I)) (X κ : _),
    Tendsto (fun i => (X i, κ i)) 𝒰 (late a b) ∧ 𝓢.IsFrame 𝒰 X κ a b
  closed {a b} : 0 < a → 0 < b → (𝓝[>] 0).bind (fun ζ => late (a + ζ) (b + ζ)) ≤ late a b
  mul {a b a' b'} : 0 < a → 0 < b → 0 < a' → 0 < b' →
    Tendsto (fun p => (p.1.1 * p.2.1, p.2.2)) ((late a b).curry (late a' b')) (late (a + a') (b + b'))
  hull_le {a b Λ ε} : 0 < a → 0 < b → 0 < Λ → 0 < ε → ∀ᶠ X in late a b, X.1.hull (𝓢.w + 𝓢.g) (Λ * X.2) ≤ (a * b + ε) * (X.2 * 𝓢.w X.1.rank)
  le_hull {a b θ ε} : 0 < a → 0 < b → 0 < θ → 0 < ε → ∀ᶠ X in late a b, (a * b - ε) * (X.2 * 𝓢.w X.1.rank) ≤ X.1.hullAt 𝓢.w θ (a * b * X.2)
  rigid {a b} : 0 < a → 0 < b → ∀ᶠ X in copies (late a b), ∀ k ≥ 0, ∀ Y ≤ X.lat, ∃ c, Tendsto (fun z => len Y (X.vanish (fun _ => k) z)) 𝓢.g.ae (𝓝 c)
  Pad : Samp K P → Prop
  pad_one : Pad 1
  hull_pad {V ε} : Pad V → 0 < ε → ∃ d, ∀ a ≥ d, ∀ b ≥ d, ∀ᶠ X in late a b,
    (V * X.1).hull 𝓢.g (a * b / ε * X.2) ≤ (1 + ε) * (a * b) * (X.2 * 𝓢.w (V * X.1).rank)
  points {a b t ε} (m : Level) : 0 < a → 0 < b → t ∈ Set.Ioo 0 1 → 0 < ε → ∀ᶠ ζ in 𝓝[>] 0,
    ∀ᶠ X in copies (late a b), ∀ᶠ T in copies (late ζ ζ), T.Keeps X 𝓢.w (fun z => m (𝓢.plane z)) t ε
  gauss {a b t ε} {V : Space K P} (k : ℝ) : 0 < a → 0 < b → t ∈ Set.Ioo 0 1 → 0 < ε → V.Valid → Pad V.toSample₂ → ∀ᶠ ζ in 𝓝[>] 0,
    ∀ᶠ X in copies (late a b), ∀ᶠ T in copies (late ζ ζ), Disjoint V.sites X.sites → T.Keeps (V • X) 𝓢.g (fun _ => k) t ε
  units {a b H ε} : 0 < a → 0 < b → 0 < H → 0 < ε → ∀ᶠ ζ in 𝓝[>] 0, ∃ 𝒳 ∈ copies (late a b), ∀ X ∈ 𝒳, ∀ X' ∈ 𝒳, Disjoint X.sites X'.sites →
    ∀ U : Set Site, U.Countable → ∃ (B : Space K P) (g g' : _), B.Valid ∧ Disjoint B.sites (U ∪ (X.sites ∪ X'.sites)) ∧
      (B • X).IsUnit 𝓢 (B.sites ∪ X.sites) H ε g ∧ (B • X').IsUnit 𝓢 (B.sites ∪ X'.sites) H ε g' ∧
      ∀ᶠ T in copies (late ζ ζ), Disjoint (B.sites ∪ (X.sites ∪ X'.sites)) T.sites →
        let N := (B * X.toSpace * X'.toSpace) • T
        ∃ R ≤ N.lat, N.lat ≲ R ∧ N.defect 𝓢 H H R ≤ ε ∧ N.len (lat g * (X'.lat * T.lat)) (lat g' * (X.lat * T.lat) ⊔ R) ≤ ε ∧
          N.len (lat g' * (X.lat * T.lat)) (lat g * (X'.lat * T.lat) ⊔ R) ≤ ε

@[ext] structure Kind where
  (a b : ℝ)
  m : Level
  k : ℝ

namespace Kind

@[simps] instance instAdd : Add Kind := ⟨fun τ σ => ⟨τ.a + σ.a, τ.b + σ.b, τ.m + σ.m, τ.k + σ.k⟩⟩

variable (τ : Kind)

structure Valid : Prop where
  a : 0 < τ.a
  b : 0 < τ.b
  m : 0 ≤ τ.m
  k : 0 ≤ τ.k

@[simps] def raise (θ : ℝ) : Kind := { τ with k := τ.k + θ }

@[simps] def far (r C n : ℝ) (φ : Level) : Kind := ⟨n * r ^ 2, C * r, φ.map (C * r - n - r * ·), C * r⟩

end Kind

namespace Frames
variable {𝓢} (𝓕 : Frames 𝓢) (τ : Kind)

abbrev frames (a b : ℝ) : Filter (Frame K P) := copies (𝓕.late a b)

def colength : ℝ := sInf {c | ∀ ε > 0, ∀ᶠ X in 𝓕.frames τ.a τ.b, ∃ Y, X.Holds 𝓢 τ.m τ.k c ε Y}

def complete : Filter (Frame K P × K.Mod Unit) :=
  (𝓕.frames τ.a τ.b).comap Prod.fst ⊓ ⨅ ε > 0, 𝓟 {y | y.1.Holds 𝓢 τ.m τ.k (𝓕.colength τ) ε y.2}

def dim (θ : ℝ) : ℝ := (𝓕.colength (τ.raise θ) - 𝓕.colength τ) / θ

end Frames
end RankTwoForms.Heights.Complete
