import Gln.GaussianModel.RankTwo.Planes.Polynomials.Defs
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Defs
import Gln.GaussianModel.RankTwo.Lattices.IdentityComponent
import Gln.GaussianModel.RankTwo.Lattices.DegreeOnePrimes
import Gln.GaussianModel.RankTwo.Leaf.CyclicNets
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Defs

noncomputable section
namespace RankTwoForms.Leaf
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Finset
open GaussianFoundations.Motives (Qbar)
open scoped BigOperators Kronecker

variable {τ : Scale} {F : Lin} [Tensor F] {ι : Type} [Finite ι]

abbrev Pt := Angle × Qbar
def generic : Filter Pt := cofinite.comap Prod.snd
instance : generic.NeBot := NeBot.comap_of_surj inferInstance Prod.snd_surjective

@[simps] def dilate (k : FldInt) : Pt →+ Pt := ⟨⟨fun z => (k • z.1, intEmb k * z.2), by simp⟩, by simp [mul_add]⟩

def rank (A : Pt → F.Sub ι) : ℝ := limUnder generic fun z => rk (A z)
def corank (A : Pt → F.Sub Unit) : ℝ := 1 - rank A

def kron {Q : Width τ} (a b : ∀ i, Matrix (Fin (Q i)) (Fin (Q i)) Qbar) (i) : Matrix (Fin (Q.mul Q i)) (Fin (Q.mul Q i)) Qbar :=
  (a i ⊗ₖ b i).reindex finProdFinEquiv finProdFinEquiv

variable (τ F) in
structure Polys extends Acts (Width.N τ) Adm F where
  [faithful : toActs.Faithful]
  sites : Set Site
  countable : sites.Countable
  on {a} : Entries Adm a → On sites (act a).graph
  twice : ∃ (g : Equiv.Perm Site) (ℬ : Acts ((Width.N τ).mul (Width.N τ)) Adm F), Disjoint sites (g '' sites) ∧
    (∀ a, Entries Adm a → On (sites ∪ g '' sites) (ℬ.act a).graph) ∧
    ∀ a, Entries Adm a → ℬ.act (kron a fun _ => 1) = act a ∧ ℬ.act (kron (fun _ => 1) a) = (perm g).toHom.onMap (act a)
attribute [instance] Polys.faithful

variable (F) in
structure Steps where
  sites : Set Site
  zeros (v : ℕ) (α : Qbar) (ε : ℝ) : F.Sub (Fin v)
  polys (v : ℕ) (c : ℝ) : F.Sub (Fin v)
  mulBy (v v' : ℕ) (α : Qbar) (ε : ℚ) : F.Map (Fin v) (Fin v')

structure Steps.Models {Ω : Lin} [Tensor Ω] (𝒜 : Steps F) (e : SitedFieldEmbedding F Ω) (P : Polys τ Ω) : Prop where
  sites : P.sites = 𝒜.sites
  zeros (v α ε) : e (𝒜.zeros v α ε) = P.kernel (Fin v) v α ε
  polys (v c) : e (𝒜.polys v c) = P.polys (Fin v) c
  mulBy (v v' α) (ε : ℚ) : e (𝒜.mulBy v v' α ε).graph = (P.oper (Fin v) (Fin v') fun i p => (Width.N τ).root α ε i * p).graph

variable (τ F) in
structure Line extends Steps F where
  model : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (_ : IsRich Ω) (e : SitedFieldEmbedding F Ω) (P : Polys τ Ω), toSteps.Models e P

namespace Line
variable (𝒜 : Line τ F)

theorem countable : 𝒜.sites.Countable := have ⟨_, _, _, _, _, P, h⟩ := 𝒜.model; h.sites ▸ P.countable

def Factors {P Q : Type} (A : P → F.Sub Unit) (B : Q → F.Sub Unit) : Prop :=
  ∃ S T : Set Site, Disjoint S T ∧ Disjoint 𝒜.sites (S ∪ T) ∧ (∀ z, On S (A z)) ∧ ∀ z, On T (B z)

def Bounded (A : Pt → F.Sub Unit) (v : ℕ) (M c : ℝ) : Prop := ∀ η > 0, ∀ᶠ d : ℕ in atTop, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Z : Finset Qbar,
  ∀ (k : ℕ) (α : ℕ → Qbar) (Γ : ℕ → F.Sub (Fin v)), k * ε ≤ M → α.Injective → (∀ j, α j ∉ Z) → Antitone Γ →
    ∑ j ∈ range k, 𝔼 i ∈ range d, exc (Γ j) (Γ (j + 1) ⊔ 𝒜.zeros v (α j) ε ⊔ (A (Angle.spot d i, α j)).pow (Fin v)) ≤ c + η

def jetRank {m : ℕ} (J : F.Sub (Fin m × ι)) (a : ℝ) : ℝ := exc ⊤ (J ⊔ (𝒜.zeros m 0 a).left ι)

end Line

variable (F ι) in
abbrev Jet := (m : ℕ) → Angle → F.Sub (Fin m × ι)

structure Functions (𝒜 : Line τ F) where
  Size {ι : Type} [Finite ι] : ℝ → (Pt → F.Sub ι) → Prop
  nonneg {ι : Type} [Finite ι] {b} {A : Pt → F.Sub ι} : Size b A → 0 ≤ b
  mono {ι : Type} [Finite ι] {b b'} {A : Pt → F.Sub ι} : Size b A → b ≤ b' → Size b' A
  const {ι : Type} [Finite ι] (X : F.Sub ι) : Size 0 fun _ => X
  inf {ι : Type} [Finite ι] {b b'} {A B : Pt → F.Sub ι} : Size b A → Size b' B → Size (b + b') fun z => A z ⊓ B z
  map {ι κ : Type} [Finite ι] [Finite κ] {b} {A : Pt → F.Sub ι} (f : Mat ι κ) : Size b A → Size b fun z => (A z).map f
  comap {ι κ : Type} [Finite ι] [Finite κ] {b} {A : Pt → F.Sub ι} (f : Mat κ ι) : Size b A → Size b fun z => (A z).comap f
  perm {ι : Type} [Finite ι] {b} {A : Pt → F.Sub ι} (g) : Size b A → Size b fun z => GaussianFoundations.perm g (A z)
  affine {ι : Type} [Finite ι] {b} {A : Pt → F.Sub ι} {k : FldInt} (w : Pt) : k ≠ 0 → Size b A → Size b fun z => A (dilate k z + w)
  poly (v : ℕ) {ε} : 0 < ε → ∃ b, Size b fun z => 𝒜.zeros v z.2 ε
  hasLim {ι : Type} [Finite ι] {b} {A : Pt → F.Sub ι} : Size b A → HasLim A
  tendsto_rank {ι : Type} [Finite ι] {b} {A : Pt → F.Sub ι} : Size b A → Tendsto (fun z => rk (A z)) generic (𝓝 (rank A))
  continuous {ι : Type} [Finite ι] {b} {A : Pt → F.Sub ι} : Size b A → ∀ η > 0, ∃ δ > 0, ∀ᶠ z in generic, ∀ θ, ‖θ‖ ≤ δ → dist (A (z + (θ, 0))) (A z) ≤ η
  bounded {b b'} {A B : Pt → F.Sub Unit} : Size b A → Size b' B → 𝒜.Factors A B → ∀ v M,
    𝒜.Bounded (fun z => A z ⊔ B z) v M (corank B * (v * corank A + b) + b')
  tiny {θ : Angle} : θ ≠ 0 → ∃ S : ℕ → Pt → F.Sub Unit, (∀ k : ℕ, Size (k + 1 : ℝ)⁻¹ (S k)) ∧
    (∀ η > 0, ∃ δ > 0, ∀ k, ∀ᶠ z in generic, ∀ θ, ‖θ‖ ≤ δ → dist (S k (z + (θ, 0))) (S k z) ≤ η) ∧
    ∃ δ > 0, ∀ k, ∀ᶠ z in generic, δ ≤ dist (S k (z + (θ, 0))) (S k z)

structure _root_.RankTwoForms.Leaf (𝒜 : Line τ F) extends Functions 𝒜 where
  Jets {ι : Type} [Finite ι] : ℝ → (Pt → F.Sub ι) → Jet F ι → Prop
  jets_size {ι : Type} [Finite ι] {b A} {J : Jet F ι} : Jets b A J → Size b A
  jets_mono {ι : Type} [Finite ι] {b b' A} {J : Jet F ι} : Jets b A J → b ≤ b' → Jets b' A J
  jets_off {ι : Type} [Finite ι] {b A} {J : Jet F ι} : Jets b A J → ∀ z, On 𝒜.sitesᶜ (A z)
  jets_const {ι : Type} [Finite ι] {X : F.Sub ι} : On 𝒜.sitesᶜ X → Jets 0 (fun _ => X) fun m _ => X.right (Fin m)
  jets_inf {ι : Type} [Finite ι] {b b' A B} {J J' : Jet F ι} : Jets b A J → Jets b' B J' → Jets (b + b') (fun z => A z ⊓ B z) fun m θ => J m θ ⊓ J' m θ
  jets_map {ι κ : Type} [Finite ι] [Finite κ] {b A} {J : Jet F ι} (f : Mat ι κ) : Jets b A J →
    Jets b (fun z => (A z).map f) fun m θ => (J m θ).map (f.right (Fin m))
  jets_comap {ι κ : Type} [Finite ι] [Finite κ] {b A} {J : Jet F ι} (f : Mat κ ι) : Jets b A J →
    Jets b (fun z => (A z).comap f) fun m θ => (J m θ).comap (f.right (Fin m))
  jets_perm {ι : Type} [Finite ι] {b A} {J : Jet F ι} {g : Equiv.Perm Site} : (∀ s ∈ 𝒜.sites, g s = s) → Jets b A J →
    Jets b (fun z => GaussianFoundations.perm g (A z)) fun m θ => GaussianFoundations.perm g (J m θ)
  jets_rotate {ι : Type} [Finite ι] {b A} {J : Jet F ι} (φ) : Jets b A J → Jets b (fun z => A (z + (φ, 0))) fun m θ => J m (θ + φ)
  jets_continuous {ι : Type} [Finite ι] {b A} {J : Jet F ι} : Jets b A J → ∀ m, Continuous (J m)
  jets_stable {ι : Type} [Finite ι] {b A m m'} {J : Jet F ι} : Jets b A J → m ≤ m' → ∀ α ε θ, ∀ x ∈ J m' θ,
    (fun p : Fin m × ι => 𝒜.mulBy m' m α ε (fun j => x (j, p.2)) p.1) ∈ J m θ
  jets_rank {ι : Type} [Finite ι] {b A} {J : Jet F ι} : Jets b A J → ∀ m : ℕ, ∀ a ∈ Set.Icc (0 : ℝ) m,
    ∫ θ, |𝒜.jetRank (J m θ) a - a * (Nat.card ι - rank A)| ≤ b
  jets_share {η} : 0 < η → ∃ σ > 0, ∃ C, ∀ {b A} {J : Jet F Unit}, Jets b A J → ∀ m : ℕ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Γ,
    (∀ᶠ z in generic, exc Γ ((𝒜.zeros m z.2 ε).left Unit ⊔ (A z).right (Fin m)) ≤ σ * ε) → ∫ θ, exc Γ (J m θ) ≤ m * η + C * b
  jets_mul {b b' r r' c A B} {J J' : Jet F Unit} : Jets b A J → Jets b' B J' → (∀ (m : ℕ) θ, ∀ a ∈ Set.Icc (0 : ℝ) m, 𝒜.jetRank (J m θ) a = a * r) →
    (∀ (m : ℕ) θ, ∀ a ∈ Set.Icc (0 : ℝ) m, 𝒜.jetRank (J' m θ) a = a * r') → corank (fun z => A z ⊔ B z) = c →
    (∀ (m : ℕ) θ, ∀ a ∈ Set.Icc (0 : ℝ) m, 𝒜.jetRank (J m θ ⊔ J' m θ) a ≤ a * c) → ∀ (m : ℕ) θ, ∀ a ∈ Set.Icc (0 : ℝ) m, 𝒜.jetRank (J m θ ⊔ J' m θ) a = a * c
  jets_tiny {θ : Angle} : θ ≠ 0 → ∃ S : ℕ → Pt → F.Sub Unit, (∀ k : ℕ, ∃ J, Jets (k + 1 : ℝ)⁻¹ (S k) J) ∧
    (∀ η > 0, ∃ δ > 0, ∀ k, ∀ᶠ z in generic, ∀ θ, ‖θ‖ ≤ δ → dist (S k (z + (θ, 0))) (S k z) ≤ η) ∧
    ∃ δ > 0, ∀ k, ∀ᶠ z in generic, δ ≤ dist (S k (z + (θ, 0))) (S k z)
  apart {ρ} : 0 < ρ → ∃ δ > 0, ∃ n : ℕ, ∀ η > 0, ∃ a > (0 : ℚ), ∃ (A : Fin n → Pt → F.Sub Unit) (Y : Fin n → Angle → F.Sub Unit),
    (∀ k, Continuous (Y k) ∧ (∀ s, On 𝒜.sitesᶜ (Y k s)) ∧ ∃ b J, Jets b (A k) J ∧
      ∀ᶠ m : ℕ in atTop, ∫ s, exc ((Y k s).right (Fin m)) (J m s ⊔ (𝒜.zeros m 0 a).left Unit) ≤ η * a) ∧
    ∀ φ, ρ ≤ ‖φ‖ → δ ≤ ∑ k, ((∫ s, rk (Y k s ⊔ Y k (s + φ))) - rank (A k))

namespace Functions
variable {𝒜 : Line τ F} (𝓕 : Functions 𝒜)

def Fn (A : Pt → F.Sub ι) : Prop := ∃ b, 𝓕.Size b A

def Nearly (A : Pt → F.Sub Unit) (n : ℝ) (v : ℕ) (M : ℝ) : Prop := ∀ b B, 𝓕.Size b B → 𝒜.Factors A B →
  𝒜.Bounded (fun z => A z ⊔ B z) v M (corank B * corank A * (v + n) + b)

end Functions

def disc (abs : AbsoluteValue Qbar ℝ) (p : ℕ) (w : Qbar) (t : ℚ) : Filter Qbar :=
  ⨅ β, 𝓟 {α | abs (α - β) = max ((p : ℝ) ^ (-t : ℝ)) (abs (w - β))}

structure Place {𝒜 : Line τ F} (𝓕 : Functions 𝒜) (K : Lin) [Tensor K] [ValuedField K] where
  p : RayPrime
  emb : SitedFieldEmbedding F K
  polys : Polys τ K
  models : 𝒜.Models emb polys
  abs : AbsoluteValue Qbar ℝ
  ultra : IsNonarchimedean abs
  abs_p : abs p = (p : ℝ)⁻¹
  abs_ideal : ∀ a ∈ p.asIdeal, abs (intEmb a) < 1
  integral {a} {t : ℝ} : Entries Adm a → (∀ᶠ i in τ.𝒰, ∀ u v, abs (a i u v) ≤ (p : ℝ) ^ (-(t * τ.N i))) →
    (ValuedField.sub (polys.act a).graph).relImage (ValuedField.ball 0) ≤ ValuedField.ball t
  tight {ι κ : Type} [Finite ι] [Finite κ] {A : Pt → F.Sub ι} (f : Mat ι κ) (t : ℚ) : 𝓕.Fn A → ∀ η > 0, ∃ s > 0,
    ∀ᶠ z : Pt in (disc abs p 0 t).comap Prod.snd, rk ((A z).map f) ≤ ValuedField.test s f (emb (A z)) + η

namespace Place
variable {𝒜 : Line τ F} {𝓕 : Functions 𝒜} {K : Lin} [Tensor K] [ValuedField K] (V : Place 𝓕 K)

theorem prime : V.p.1.Prime := V.p.2

theorem abs_gen : V.abs (intEmb V.p.gen) < 1 := V.abs_ideal _ V.p.gen_mem

theorem abs_emb (x : Fld) : V.abs (datum.emb x) = V.p.abv x := by
  obtain ⟨c, -, e⟩ := V.p.eq_abv_rpow_of_mem (w := V.abs.comp datum.emb.injective) (fun x y => (congrArg V.abs (datum.emb.map_add x y)).trans_le (V.ultra ..)) V.abs_ideal
  have h : V.abs (datum.emb V.p.1) = _ := e V.p.1
  rw [map_natCast, V.abs_p, V.p.abv_apply, map_natCast, Padic.norm_p] at h
  have o : (1 : ℝ) < V.p.1 := mod_cast V.prime.one_lt
  obtain rfl := (Real.rpow_right_inj (by positivity) (inv_ne_one.2 o.ne')).1 ((Real.rpow_one _).trans h)
  exact (e x).trans (Real.rpow_one _)

theorem abs_intEmb (a : FldInt) : V.abs (intEmb a) = ‖V.p.toPadic a‖ := V.abs_emb a

end Place

def Liouville {𝒜 : Line τ F} {𝓕 : Functions 𝒜} {I : Type} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] (V : ∀ i, Place 𝓕 (K i))
    (l : Filter I) : Prop := ∀ {ι κ : Type} [Finite ι] [Finite κ] {A : Pt → F.Sub ι} (f : Mat ι κ), 𝓕.Fn A → ∀ η > 0, ∀ s > 0, ∀ᶠ i in l,
  ∀ᶠ z : Pt in (disc (V i).abs (V i).p 0 0).comap Prod.snd, rk ((A z).map f) ≤ ValuedField.test s f ((V i).emb (A z)) + η

open Lattices in
structure Marked {𝒜 : Line τ F} (𝓛 : Leaf 𝒜) where
  fn : G → Pt → F.Sub Unit
  jets : G → Jet F Unit
  r : G → ℝ
  size : ℝ
  sites : Set Site
  countable : sites.Countable
  disjoint : Disjoint 𝒜.sites sites
  on_fn (g z) : On sites (fn g z)
  on_jets (g m θ) : On (𝒜.sites ∪ sites) (jets g m θ)
  isJets (g) : 𝓛.Jets size (fn g) (jets g)
  fn_lower (g) (φ : Adele) (z) : fn (g * slide φ) z = fn g (z + ((φ : Angle), 0))
  jets_lower (g) (φ : Adele) (m θ) : jets (g * slide φ) m θ = jets g m (θ + φ)
  corank_fn (g) : corank (fn g) = r g
  free (g) (m : ℕ) (θ) : ∀ a ∈ Set.Icc (0 : ℝ) m, 𝒜.jetRank (jets g m θ) a = a * r g
  exc_sup (g m θ) {X} : On sitesᶜ X → exc ⊤ (jets g m θ ⊔ X) ≤ r g * exc ⊤ X
  continuous_fn (g) : ∀ η > 0, ∀ᶠ g' in 𝓝 g, ∀ᶠ z in generic, dist (fn g' z) (fn g z) ≤ η
  continuous_jets (m) : Continuous fun g => jets g m 0

namespace Marked
open Lattices
variable {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} (X : Marked 𝓛)

def _root_.RankTwoForms.Leaf.long : Filter G := atTop.comap fun g => markLen (mark g)

def jet (g : G) (m : ℕ) : F.Sub (Fin m) := (X.jets g m 0).reindex (Equiv.prodPUnit _)

def HasDegrees (n : G → ℝ) : Prop := ∀ η > 0, ∀ v M, ∀ᶠ g in long, 𝓛.Nearly (X.fn g) (n g + η) v M

abbrev HasDegree (n : ℝ) : Prop := X.HasDegrees fun _ => n

def shortOf (Y : F.Sub Unit) (o : ℝ) (g : G) : ℝ := exc (Y.pow (Fin ⌈o⌉₊)) (X.jet g ⌈o⌉₊ ⊔ 𝒜.zeros ⌈o⌉₊ 0 o)

end Marked
end RankTwoForms.Leaf
