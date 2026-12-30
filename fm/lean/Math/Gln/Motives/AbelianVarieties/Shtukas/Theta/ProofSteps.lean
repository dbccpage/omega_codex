import Gln.Motives.AbelianVarieties.Shtukas.Theta.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Theta.CountingSections
import Gln.Motives.AbelianVarieties.Shtukas.Average.MarkingDefs
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Theta
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory ProbabilityTheory Filter Topology

def tail (σ θ : ℝ) : ℝ := (gaussianReal 0 σ.toNNReal).real (Set.Ici θ)

def r₀ (σ θ : ℝ) : ℝ := ∫ g, max (g - θ) 0 ∂gaussianReal 0 σ.toNNReal

variable (W : HeightedPlaceSystem) {I : Index} {Ω : I → Type}

def step (y : ∀ i, W.Flag (Ω i)) (θ : ℝ) (i : I) : W.L (Ω i) := (y i) (θ * √(I.U i))

structure HasLaw (y : ∀ i, W.Flag (Ω i)) (σ : ℝ) : Prop where
  pos : 0 < σ
  tame : I.Tame y
  tendsto (θ) : Tendsto (fun i => GaussianFoundations.rk (step W y θ i)) I.𝒰 (𝓝 (tail σ θ))

def OppAt (ω : I → W.Place) (Δ : I → ℝ) (y z : ∀ i, W.Flag (Ω i)) : Prop := ∀ ε > 0, ∀ᶠ i in I.𝒰,
  ‖y i‖ ^ 2 + 2 * GaussianFoundations.Flag.pair ((W.red (ω i) (Δ i)).flag (y i)) ((W.red (ω i) (Δ i)).flag (z i)) + ‖z i‖ ^ 2 ≤ ε * I.U i

variable (I) in
structure Coeff (ℓ : ℕ) [Fact ℓ.Prime] where
  V : I → Type
  [group : ∀ i, AddCommGroup (V i)]
  [module : ∀ i, Module ℤ_[ℓ] (V i)]
  [finite : ∀ i, Finite (V i)]
  n : I → ℕ
  modulus : I.Modulus n
  y : ∀ i, W.Flag (V i)
  D : ∀ i, AddSubgroup (V i)
  coords : ∃ r : ℕ, ∀ i, ∃ (e : V i ≃+ (Fin r → ZMod (ℓ ^ n i))) (t : Fin r → ℕ), (∀ k, t k ≤ n i) ∧
    ∀ x, x ∈ D i ↔ ∀ k, (ℓ : ZMod (ℓ ^ n i)) ^ t k ∣ e x k
  box : (W.generic I).Box y D
  low : W.Low y fun _ => 1
  smul (m : I → ℤ) : I.Negligible (fun i => m i) → (W.generic I).Mor y y fun i => m i • .id _
  var : ℝ
  var_pos : 0 < var
  size : I.HasSize (fun i => (D i).index) var

attribute [instance] Coeff.group Coeff.module Coeff.finite

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

variable (ℓ ι) in
structure Cosets where
  a : Option ι → ι → ZMod ℓ
  ne (j) : a j ≠ 0
  indep : AffineIndependent (ZMod ℓ) a

section
variable {n : ℕ} {V : Type} [AddCommGroup V]

def cls (a : Tors ℓ ι n) : ι → ZMod ℓ := fun k => ((a k).val : ZMod ℓ)

variable (V) in
def γ (a : Tors ℓ ι n) : V × (ι → V) ≃ V × (ι → V) :=
  shear (.mk' (fun x k => (a k).val • x) fun _ _ => funext fun _ => nsmul_add ..)

def cond (m : Cosets ℓ ι) (q : ℕ) (θ η : ℝ) (S : ℕ → W.L V) (P : W.L (V × (ι → V))) (a : Tors ℓ ι n) (j : ℕ) :
    W.L (V × (ι → V)) :=
  W.map (γ V a) <|
    if cls a = 0 then
      if (j / q : ℝ) < (Fintype.card ι + 1) * q + θ then ⊥ else
      if (j / q : ℝ) < (Fintype.card ι + 1) * q + θ + η then P else ⊤
    else if (∃ k, cls a = m.a k) ∧ j < 2 * q ^ 2 then W.inl _ (S j) else ⊤

variable (ℓ ι n) in
def unit (s : ℝ) : ℝ := s * Fintype.card (Tors ℓ ι n) / ℓ ^ Fintype.card ι

def grid (G : Germs (Tors ℓ ι n)) (q : ℕ) (s : ℝ) : Grid :=
  ⟨2 * (Fintype.card ι + 1) * q * unit ℓ ι n s / G.D, s / q, 2 * (Fintype.card ι + 1) * q ^ 2⟩

end

namespace Coeff
variable {W} (Y : Coeff W I ℓ)

def Λ (i : I) : W.Flag (Y.V i) := W.quot (Y.D i)

def steps (q : ℕ) (i : I) (j : ℕ) : W.L (Y.V i) := step W Y.y (q - j / q) i

def plus (Z : ∀ i, W.Flag (ι → Y.V i)) (i : I) := W.oplus (Y.y i) (Z i)

variable (ι)

abbrev Big (i : I) : Type := Y.V i × (ι → Y.V i)

def bigΛ (i : I) : W.Flag (Y.Big ι i) := W.quot ((Y.D i).prod (.pi .univ fun _ => Y.D i))

def σ : ℝ := (Fintype.card ι + 1) * Y.var

structure Setup where
  K : ∀ i, Counts W (Tors ℓ ι (Y.n i)) (Y.Big ι i)
  G : ∀ i, Germs (Tors ℓ ι (Y.n i))
  m : I → Cosets ℓ ι
  s : I → ℝ
  s_pos (i) : 0 < s i
  card_le (i) : Fintype.card (Tors ℓ ι (Y.n i)) ≤ (G i).D

variable {Y ι} in
def Setup.sol (T : Y.Setup ι) (q : ℕ) (θ η : ℝ) (i : I) (ω : W.Place) (Δ : ℝ) (P : W.L (Y.Big ι i)) : ℝ :=
  (T.K i).loc ω Δ (T.G i) (grid (T.G i) q (T.s i)) (fun a j => .var (cond W (T.m i) q θ η (Y.steps q i) P a j)) /
    unit ℓ ι (Y.n i) (T.s i)

end Coeff

class Upper : Prop where
  le {I : Index} {ℓ : ℕ} [Fact ℓ.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Coeff W I ℓ) (θ : ℝ) {η ε : ℝ} :
    0 < η → 0 < ε → ∀ᶠ q in atTop, ∀ (T : Y.Setup ι) (ω : I → W.Place) (Δ : I → ℝ),
      (∀ᶠ i in I.𝒰, 0 < Δ i ∧ (T.G i).Regular (W.pri (ω i))) → OppAt W ω Δ Y.y Y.Λ → ∀ᶠ i in I.𝒰,
        T.sol q θ η i (ω i) (Δ i) ⊤ ≤ r₀ (Y.σ ι) θ + ε ∧
        T.sol q θ η i (ω i) (Δ i) (step W (Y.bigΛ ι) (-θ) i) ≤ r₀ (Y.σ ι) (θ + η) + ε

class Lower : Prop where
  le {I : Index} {ℓ : ℕ} [Fact ℓ.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Coeff W I ℓ) (θ : ℝ) {η ε C : ℝ} :
    0 < η → 0 < ε → 1 ≤ C → ∀ᶠ q in atTop, ∀ (T : Y.Setup ι) (ω : I → W.Place) (Δ c : I → ℝ) (B : I → GL ι ℤ_[ℓ]),
      I.HasSize T.s 0 → I.Negligible Δ → (∀ᶠ i in I.𝒰, W.char (ω i) = 0 ∧ 1 ≤ c i ∧ I.U i * c i * T.s i ≤ Δ i ∧
        (T.G i).D ≤ C * Fintype.card (Tors ℓ ι (Y.n i)) ∧ (T.G i).Peaks (W.pri (ω i)) (torsDist (B i)) C (c i)) →
      ∀ᶠ i in I.𝒰, r₀ (Y.σ ι) θ - ε ≤
        T.sol q θ η i (ω i) (Δ i) (step W (Y.plus fun i => bettiFlag W.toSpaces (B i) (Y.y i)) θ i)

structure Near {X : Family ℓ ι} (𝒞 : X.Curves) (x : X.Pt) (B : ℝ) where
  w : Weight
  pt : AlgebraicPrime → X.Pt
  marks : w.Marks pt
  marks_carry (n) : w.Marks fun v => padicMatrixToZModPow n (X.carry v (pt v) x).val
  small {v} : w.d v ≠ 0 → X.h (pt v) ≤ 𝒞.C
  cong {v} : w.d v ≠ 0 → X.Cong v 𝒞.C⁻¹ (pt v) x
  density (v) : w.d v * B ≤ 1
  patch : ∃ π, ∀ v, w.d v ≠ 0 → 𝒞.Int π x v

section
variable {X : Family ℓ ι} {𝒞 : X.Curves} {x : X.Pt} {B : ℝ} {V : Type} [AddCommGroup V] [Module ℤ_[ℓ] V]

def Near.mark (N : Near 𝒞 x B) (y : W.Flag V) (v : AlgebraicPrime) : W.Flag (ι → V) :=
  W.move (actEquiv V (X.carry v (N.pt v) x)).toEquiv (X.bettiFlagAverage W (N.pt v) y)

def Near.nearbyTensorFlag (N : Near 𝒞 x B) (y : W.Flag V) : W.Flag (ι → V) := W.avg N.w (X.h x) (N.mark W y)

end

abbrev Nears {X : Family ℓ ι} (𝒞 : X.Curves) (x : I → X.Pt) := ∀ i, Near 𝒞 (x i) (Real.exp (I.U i) * X.h (x i))

def Made {X : Family ℓ ι} (𝒞 : X.Curves) (Y : Coeff W I ℓ) (x : I → X.Pt) (Z : ∀ i, W.Flag (ι → Y.V i)) : Prop :=
  (X.Small x ∧ Z = fun i => X.bettiFlagAverage W (x i) (Y.y i)) ∨ ∃ N : Nears 𝒞 x, Z = fun i => (N i).nearbyTensorFlag W (Y.y i)

structure Fits (w : I → Weight) (C : ∀ i, AlgebraicPrime → W.Flag (Ω i)) (Δ H : I → ℝ) (σ θ ε : ℝ) (Q : ∀ i, W.L (Ω i)) : Prop where
  le : ∀ᶠ i in I.𝒰, GaussianFoundations.rk (Q i) ≤ tail σ θ + ε ∧ W.ht (Q i) ≤ .ofReal (H i)
  meet : ∀ᶠ ω in I.nearly fun i => W.weighted (w i), ∀ᶠ i in I.𝒰,
    tail σ θ - ε ≤ W.meet (ω i) (Δ i) (Q i) (step W (fun i => C i (W.pri (ω i))) θ i)

class Steps : Prop where
  sameAt {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {y z : ∀ i, W.Flag (Ω i)} {σ ω Δ} :
    HasLaw W y σ → HasLaw W z σ →
    (W.SameAt ω Δ y z ↔ ∀ θ, ∀ ε > 0, ∀ᶠ i in I.𝒰, tail σ θ - ε ≤ W.meet (ω i) (Δ i) (step W y θ i) (step W z θ i))
  same {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {y z : ∀ i, W.Flag (Ω i)} {σ} :
    HasLaw W y σ → (W.generic I).Same y z →
    HasLaw W z σ ∧ ∀ θ, Tendsto (fun i => dist (step W y θ i) (step W z θ i)) I.𝒰 (𝓝 0)
  oppAt {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {y z : ∀ i, W.Flag (Ω i)} {σ ω Δ} :
    HasLaw W y σ → HasLaw W z σ →
    (∀ θ, ∀ ε > 0, ∀ᶠ i in I.𝒰, W.meet (ω i) (Δ i) (step W y θ i) (step W z (-θ) i) ≤ ε) → OppAt W ω Δ y z
  light {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {y : ∀ i, W.Flag (Ω i)} {σ H} (θ) :
    HasLaw W y σ → W.Light y H → ∀ ε > 0, ∀ᶠ i in I.𝒰, ∃ Q, dist Q (step W y θ i) ≤ ε ∧ W.ht Q ≤ .ofReal (H i)
  average {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {w : I → Weight} {C : ∀ i, AlgebraicPrime → W.Flag (Ω i)}
      {s Δ H : I → ℝ} {σ} : (∀ i, (w i).Marks (C i)) → (∀ v : I → AlgebraicPrime, (∀ i, (w i).d (v i) ≠ 0) → HasLaw W (fun i => C i (v i)) σ) →
    (∀ᶠ i in I.𝒰, 0 < H i ∧ H i * I.U i ≤ s i ∧ ∀ v, s i * (w i).d v * I.U i ≤ Δ i) →
    (∀ θ, ∀ ε > 0, ∃ Q, Fits W w C Δ H σ θ ε Q) →
    let Z i := W.avg (w i) (s i) (C i)
    HasLaw W Z σ ∧ W.Light Z (fun i => H i * I.U i) ∧
      (∀ᶠ ω in I.nearly fun i => W.weighted (w i), W.SameAt ω Δ Z fun i => C i (W.pri (ω i))) ∧
      ∀ θ, ∀ ε > 0, ∀ Q, Fits W w C Δ H σ θ ε Q → ∀ᶠ i in I.𝒰, GaussianFoundations.exc (Q i) (step W Z θ i) ≤ 3 * ε
  law {I : Index} {ℓ : ℕ} [Fact ℓ.Prime] (Y : Coeff W I ℓ) : HasLaw W Y.y Y.var
  law_betti {I : Index} {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (Y : Coeff W I ℓ) (B : I → GL ι ℤ_[ℓ]) :
    HasLaw W (Y.plus fun i => bettiFlag W.toSpaces (B i) (Y.y i)) (Y.σ ι)
  law_bigΛ {I : Index} {ℓ : ℕ} [Fact ℓ.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Coeff W I ℓ) :
    HasLaw W (Y.bigΛ ι) (Y.σ ι)
  nearly_oppAt {I : Index} {ℓ : ℕ} [Fact ℓ.Prime] (Y : Coeff W I ℓ) {μ Δ H} : W.Load μ Δ H → I.HasSize H 0 →
    ∀ᶠ ω in I.nearly μ, OppAt W ω Δ Y.y Y.Λ
  large {I : Index} {ℓ : ℕ} [Fact ℓ.Prime] (Y : Coeff W I ℓ) {c : I → ℝ} : I.Negligible c → ∀ᶠ i in I.𝒰, c i ≤ ℓ ^ Y.n i
  actEquiv_congr {I : Index} {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (Y : Coeff W I ℓ) {i} {B B' : GL ι ℤ_[ℓ]} :
    padicMatrixToZModPow (Y.n i) B.val = padicMatrixToZModPow (Y.n i) B'.val → actEquiv (Y.V i) B = actEquiv (Y.V i) B'
  slope {σ} (θ) : 0 < σ → Tendsto (fun η => (r₀ σ θ - r₀ σ (θ + η)) / η) (𝓝[>] 0) (𝓝 (tail σ θ))

structure CoreProps {X : Family ℓ ι} (𝒞 : X.Curves) (Y : Coeff W I ℓ) : Prop where
  small {x : I → X.Pt} : X.Small x → let Z := Y.plus fun i => X.bettiFlagAverage W (x i) (Y.y i)
    W.Low Z (fun _ => 1) ∧ ∀ Δ, I.Negligible Δ → ∀ᶠ ω in I.nearly fun _ => W.weighted atInfinity,
      W.SameAt ω Δ Z (Y.plus fun i => bettiFlag W.toSpaces (X.betti (x i) (W.pri (ω i))) (Y.y i))
  near {x : I → X.Pt} (N : Nears 𝒞 x) : let Z := Y.plus fun i => (N i).nearbyTensorFlag W (Y.y i)
    W.Low Z (fun i => X.h (x i)) ∧ ∀ᶠ ω in I.nearly fun i => W.weighted (N i).w,
      W.SameAt ω (fun _ => 1) Z (Y.plus fun i => (N i).mark W (Y.y i) (W.pri (ω i)))
  cong {x x' Z Z' ω Δ} : Made W 𝒞 Y x Z → Made W 𝒞 Y x' Z' → (∀ i, 0 < Δ i) → OppAt W ω Δ Y.y Y.Λ →
    X.CongAt W ω Δ x x' → W.SameAt ω Δ
      (Y.plus fun i => W.move (actEquiv _ (X.carry (W.pri (ω i)) (x i) (x' i))).toEquiv (Z i)) (Y.plus Z')
  map {x Z ω Δ} (g : ∀ i, Y.V i ≃+ Y.V i) : Made W 𝒞 Y x Z → (∀ i, 0 < Δ i) → OppAt W ω Δ Y.y Y.Λ →
    (∀ᶠ i in I.𝒰, X.Good (x i) (W.pri (ω i))) → W.SameAt ω Δ (fun i => W.move (g i).toEquiv (Y.y i)) Y.y →
    W.SameAt ω Δ (fun i => W.move ((g i).toEquiv.prodCongr (.piCongrRight fun _ => (g i).toEquiv)) (Y.plus Z i)) (Y.plus Z)
  box {x Z ω Δ} : Made W 𝒞 Y x Z → (∀ i, 0 < Δ i) → OppAt W ω Δ Y.y Y.Λ →
    (∀ᶠ i in I.𝒰, X.Good (x i) (W.pri (ω i))) → OppAt W ω Δ (Y.plus Z) (Y.bigΛ ι)

class Core : Prop where
  out {I : Index} {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {X : Family ℓ ι} (𝒞 : X.Curves)
    (Y : Coeff W I ℓ) : CoreProps W 𝒞 Y

end ShtukaTheory.Theta
