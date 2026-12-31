import Gln.Motives.AbelianVarieties.Shtukas.Scaling.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Scaling.LatticeTensorConditions
import Gln.Motives.AbelianVarieties.ArithmeticSquare.SquareLattice
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Scaling
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Real
open scoped ENNReal
export Motives (Strip)
export AbelianMotives (logPrime)

variable {G : Type} [Group G] [Fintype G]

def localDegree (r : GalQ →* G) (v : AlgebraicPrime) : ℝ := volume.real {v' | ∃ g, r g = 1 ∧ g • v = v'}

structure Stage (W : HeightedPlaceSystem) (Ω : Type) (r : GalQ →* G) (A : Finset ℕ) (cost : ℝ) where
  V : Type
  [rankLat : CompleteLattice V]
  [rankLatRk : GaussianFoundations.RankLattice V]
  [rankLatCs : CompleteSpace V]
  total_eq : GaussianFoundations.rk (⊤ : V) = 1
  right : BoundedLatticeHom (W.L Ω) V
  Left : V → Prop
  left_top : Left ⊤
  left_inf {T T'} : Left T → Left T' → Left (T ⊓ T')
  indep {T} : Left T → Indep right T
  ht : V → ℝ≥0∞
  ht_top : ht ⊤ = 0
  ht_sup {X Y} : ht X = 0 → ht Y = 0 → ht (X ⊔ Y) = 0
  ht_cond {T X} : Left T → W.ht X ≠ ∞ → ht (T ⊔ right X) ≤ ht T + .ofReal (1 - GaussianFoundations.rk T) * W.ht X
  R : W.Place → ℝ → Type
  [rankLatR : ∀ ω Δ, CompleteLattice (R ω Δ)]
  [rankLatRRk : ∀ ω Δ, GaussianFoundations.RankLattice (R ω Δ)]
  [rankLatRCs : ∀ ω Δ, CompleteSpace (R ω Δ)]
  sp (ω Δ) : GaussianFoundations.Flag.Map V (R ω Δ)
  rightAt (ω Δ) : BoundedLatticeHom ((W.R ω Δ).L Ω) (R ω Δ)
  grade (ω) {Δ} : 0 < Δ → GaussianFoundations.Flag.Map.IsSpec (sp ω Δ)
  right_stability (ω) {Δ} : 0 < Δ → ∀ X, sp ω Δ (right X) = rightAt ω Δ ((W.red ω Δ).sub X)
  indepAt (ω) {Δ T} : 0 < Δ → Left T → Indep (rightAt ω Δ) (sp ω Δ T)
  measurable {Δ} (X Y) : 0 < Δ → Measurable fun ω => GaussianFoundations.rk (sp ω Δ X ⊓ sp ω Δ Y)
  det (p : Nat.Primes) {Δ} (X Y) : 0 < Δ →
    ht (X ⊓ Y) + ∫⁻ ω, .ofReal (Δ * (GaussianFoundations.rk (sp ω Δ X ⊓ sp ω Δ Y) - GaussianFoundations.rk (X ⊓ Y))) ∂W.above p ≤ ht X + ht Y
  neutral (ω) {Δ X Y} : 0 < Δ → ht X = 0 → ht Y = 0 → GaussianFoundations.rk (sp ω Δ X ⊓ sp ω Δ Y) = GaussianFoundations.rk (X ⊓ Y)
  sym (γ : Ω ≃ Ω) : ∃ g : GaussianFoundations.Flag.Map V V, GaussianFoundations.Flag.Map.IsEmb g ∧ (∀ T, Left T → g T = T) ∧ (∀ X, g (right X) = right (W.map γ X)) ∧
    ∀ ω, ∀ Δ > 0, ∀ X Y, GaussianFoundations.rk (sp ω Δ (g X) ⊓ sp ω Δ (g Y)) = GaussianFoundations.rk (sp ω Δ X ⊓ sp ω Δ Y)
  fil (p : Nat.Primes) (w : ℝ) : V
  left_fil {p : Nat.Primes} {w} : p.val ∈ A → 0 ≤ w → w ≤ 1 → Left (fil p w)
  ht_fil {p : Nat.Primes} {w} : p.val ∈ A → 0 ≤ w → w ≤ 1 → ht (fil p w) = 0
  len_fil {p : Nat.Primes} {w} : p.val ∈ A → 0 ≤ w → w ≤ 1 → GaussianFoundations.rk (fil p w) = w
  fil_mono {p : Nat.Primes} {w w'} : p.val ∈ A → 0 ≤ w → w ≤ w' → w' ≤ 1 → fil p w ≤ fil p w'
  ker : Strip G → V
  left_ker {B} : B.Ok → Left (ker B)
  ker_anti {B B' : Strip G} : B.Ok → B'.Ok → B.σ = B'.σ → B.lo ≤ B'.lo → B'.hi ≤ B.hi → B'.h ≤ B.h → ker B ≤ ker B'
  len_ker {p : Nat.Primes} {B w} : p.val ∈ A → B.Ok → B.mass ≤ w → w ≤ 1 → GaussianFoundations.rk (ker B ⊓ fil p w) = w - B.mass
  ht_ker {B} : B.Ok → B.h * (B.hi - B.lo) ≤ 1 →
    ht (ker B) ≤ .ofReal (B.comass * (1 + cost * B.h * log (2 / (B.hi - B.lo))))
  cross {q : Nat.Primes} {ω φ B B' Δ} : q.val ∈ A → W.char ω = q → (W.pri ω).IsFrob φ → 0 < Δ →
    Motives.Strip.Covers B B' q (r φ) Δ → B'.h * logPrime q ≤ 1 → sp ω Δ (ker B) ≤ sp ω Δ (ker B')
  cross_fil {p : Nat.Primes} {ω φ B B' Δ w} : p.val ∈ A → W.char ω = p → (W.pri ω).IsFrob φ → 0 < Δ →
    Motives.Strip.Covers B B' p (r φ) Δ → B.h * logPrime p ≤ w → w ≤ 1 → sp ω Δ (ker B ⊓ fil p w) ≤ sp ω Δ (ker B' ⊓ fil p w)
  vanish {p : Nat.Primes} {ω B Δ w w'} : p.val ∈ A → W.char ω = p → B.Ok → 0 < Δ → 0 ≤ w' → w ≤ 1 →
    Δ ≤ (w - w' - B.h * logPrime p) * exp B.lo → sp ω Δ (fil p w') ≤ sp ω Δ (ker B ⊓ fil p w)
  unit {p q : Nat.Primes} {ω B Δ w} : p.val ∈ A → q.val ∈ A → p ≠ q → W.char ω = q → B.Ok → 0 < Δ →
    B.h * logPrime q ≤ w → w ≤ 1 → sp ω Δ (fil p w) ⊔ sp ω Δ (ker B) = ⊤
  onto {p : Nat.Primes} {ω} {ι : Type} {s : Finset ι} {B : ι → Strip G} {Δ w} : p.val ∈ A → W.char ω = p → 0 < Δ →
    Motives.Strip.Family s B → Motives.Strip.InPeriod s B p w → 0 ≤ w → w ≤ 1 →
    GaussianFoundations.exc (sp ω Δ (fil p w)) (s.inf fun i => sp ω Δ (ker (B i) ⊓ fil p w)) = ∑ i ∈ s, (B i).mass
  curve (v : AlgebraicPrime) : ℝ → V
  left_curve {v : AlgebraicPrime} (a) : v.p ∈ A → Left (curve v a)
  ht_curve {v : AlgebraicPrime} (a) : v.p ∈ A → ht (curve v a) = 0
  curve_anti {v : AlgebraicPrime} : v.p ∈ A → Antitone (curve v)
  len_curve {v : AlgebraicPrime} {a} : v.p ∈ A → 0 ≤ a → 1 - localDegree r v * a ≤ GaussianFoundations.rk (curve v a)
  curve_vanish {v : AlgebraicPrime} {ω g B a Δ} : v.p ∈ A → B.Ok → r g = B.σ → g • v = W.pri ω → B.h * log v.p ≤ 1 → 0 < Δ →
    Δ ≤ (a - B.h * log v.p) * exp B.lo → sp ω Δ (curve v a) ≤ sp ω Δ (ker B)
  upper {p : Nat.Primes} {B : Strip G} {w ε : ℝ} {N : V} {C : AlgebraicPrime → W.Flag Ω} : p.val ∈ A → B.Ok → B.lo < B.hi →
    B.h * logPrime p ≤ w → w ≤ 1 → 0 < ε → N ≤ fil p w → AlgebraicPrime.Simple C → (∀ v, Capped (C v)) →
    (∀ v a b, a < b → ∃ t ∈ Set.Ioo a b, W.ht (Ω := Ω) ((C v) t) ≠ ∞) →
    (∀ ω, ∀ Δ > 0, sp ω Δ N ≤ sp ω Δ (cond right (fil p w) (ker B ⊓ fil p w) ((C (W.pri ω)) (-Δ)))) →
    ∃ N' ≤ N, N' ≤ cond right (fil p w) (ker B ⊓ fil p w) ((W.hn C) (-((w + 2 * ε) * exp B.lo))) ∧
      ht N' + .ofReal (ε * exp B.lo * GaussianFoundations.exc N N') ≤ ht N + .ofReal (B.mass * exp B.lo *
        (2 * (B.hi - B.lo + B.h * (cost * log (2 / (B.hi - B.lo)) + logPrime p))))

attribute [instance] Stage.rankLat Stage.rankLatRk Stage.rankLatCs Stage.rankLatR Stage.rankLatRRk Stage.rankLatRCs

def HasStages (W : HeightedPlaceSystem) : Prop := ∃ c : ℝ, ∀ (K : Level) (A : Finset ℕ), (∀ q ∈ A, K.Good q) →
  ∀ (Ω : Type) [Finite Ω] [Nonempty Ω], ∃ (G : Type) (_ : Group G) (_ : Fintype G) (r : GalQ →* G) (cost : ℝ),
    Function.Surjective r ∧ (∀ g, r g = 1 ↔ g ∈ K.H) ∧ 0 ≤ cost ∧ cost ≤ c * (1 + K.cost) ∧ Nonempty (Stage W Ω r A cost)

end ShtukaTheory.Scaling
