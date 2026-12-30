import Gln.Motives.AbelianVarieties.Model.Tables.Basic
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.ModelOverPrimes
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Real Scaling Set
open AbelianMotives.Cloth (IsRed Drawn InPeriod above fil kf lift)
open GaussianFoundations (Lin Sheaves Places Flow Bdl)
open GaussianFoundations.Rules (IsOpenProfile)
open GaussianFoundations.Flag (extendedHeight)
open GaussianFoundations.Motives (Onto RegularPlace redAt)
open GaussianFoundations.Crossings (IsFrob Arith)
open GaussianFoundations.Integers (PrimePlace placesOver)
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {Zn : Zones L} {𝒵 : Flow} {c : GaussianFoundations.Curve L 𝒵} {γ : 𝒵 →ₜ* GalQ}
  {G : Type} [Group G] [Fintype G] {r : GalQ →* G} {A : Finset ℕ}

variable (Zn c γ r A) in
structure Deck where
  tied : Tied Zn c γ
  good {q} : q ∈ A → q.Prime ∧ 5 ≤ q
  onto : Function.Surjective r
  G' : Type
  [group : Group G']
  [finite : Finite G']
  s : GalQ →* G'
  isOpen_ker : IsOpen (s.ker : Set GalQ)
  down : G' →* G
  down_s (g) : down (s g) = r g
  unram {u : AlgebraicPrime} {σ} : u.p ∈ A → u.IsInertia σ → s σ = 1
  det {u v : AlgebraicPrime} {φ ψ} : u.p ∈ A → v.p = u.p → u.IsFrob φ → v.IsFrob ψ → s φ = s ψ → ∃ g, r g = 1 ∧ g • u = v
  Z' : Flow
  pr : Onto 𝒵 Z'
  κ : Z' →* G'
  locConst : IsLocallyConstant κ
  kappa_projection (z) : κ (pr z) = s (γ z)
  θ : Nat.Primes → L.Place → Z'
  pos_θ (q v) : Z'.pos (θ q v) = log q.val
  isFrob {q : Nat.Primes} : q.val ∈ A → IsFrob c pr q (θ q)

attribute [instance] Deck.group Deck.finite

namespace Deck
variable (D : Deck Zn c γ r A)

def cell (B : Strip G) : Set D.Z' := {z | D.Z'.pos z ∈ Ioo B.lo B.hi ∧ D.down (D.κ z) = B.σ⁻¹}

def stripProfile (B : Strip G) : 𝒵 → ℝ := lift D.pr B.h (D.cell B)

def hue (u : AlgebraicPrime) : Set D.Z' := {z | ∃ g, r g = 1 ∧ D.κ z = D.s (g * u.frob * g⁻¹)}

def part (u : AlgebraicPrime) (a : ℝ) : L.Place → ℝ :=
  if h : u.p.Prime then max a 0 • (D.θ ⟨u.p, h⟩ ⁻¹' D.hue u).indicator (c.ord ⟨u.p, h⟩) else 0

open Classical in
def table : Table L G where
  fil := fil c
  ker B := c.kernel 1 (D.stripProfile B)
  curve u a := if h : c.Regular (D.part u a) then (c.factor 1).van (⟨D.part u a, h⟩ : c.regulars) else ⊤

omit [Fintype G] in
include D in
theorem ae_good {P : Nat.Primes → L.Place → Prop} (h : ∀ q, q.val ∈ A → ∀ᵐ v ∂above c q, P q v) :
    ∀ᵐ ω ∂allPlaces Zn.D, ∀ q : Nat.Primes, q.val ∈ A → (Zn.pri ω).p = q → P q ω.2 :=
  (D.tied.ae_of_above (P := fun q v => q.val ∈ A → P q v) fun q _ => Filter.eventually_imp_distrib_left.2 (h q)).mono
    fun _ k q m e => k q (D.good m).2 e m

theorem ker_inf_fil (B p w) : D.table.ker B ⊓ D.table.fil p w = kf c p (D.stripProfile B) w := rfl

def StripEnergyBound (cost : ℝ) : Prop := ∀ B : Strip G, B.Ok →
  c.square.Fin (D.stripProfile B) ∧ c.square.E (D.stripProfile B) ≤ B.comass * (cost * B.h * log (2 / (B.hi - B.lo)))

end Deck

end ShtukaTheory.ModelOverPrimes
