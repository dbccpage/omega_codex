import Gln.GaussianModel.MaassForms.RichFields.Stack
import Gln.GaussianModel.MaassForms.RichFields.SubspaceComparison
import Gln.GaussianModel.MaassForms.AdicConstants.Calculus

noncomputable section
namespace SteinbergForms.Theta
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {k K K' : Lin} [Tensor k] [Tensor K] [Tensor K'] {J α β ι A A' : Type}

variable (K J) in
@[ext] structure Config where
  sites : Set Site
  countable : sites.Countable
  ker : J → K.Sub Unit
  on (j) : On sites (ker j)

namespace Config

@[simps] def comap (c : Config K J) (p : α → J) : Config K α := ⟨c.sites, c.countable, fun a => c.ker (p a), fun _ => c.on _⟩

@[simps] def move (c : Config K J) (g : Equiv.Perm Site) : Config K J :=
  ⟨g '' c.sites, c.countable.image _, fun a => perm g (c.ker a), fun a => On.image (c.on a) g⟩

@[simps] def map (c : Config K J) (j : SitedFieldEmbedding K K') : Config K' J := ⟨c.sites, c.countable, fun a => j (c.ker a), fun a => j.on (c.on a)⟩

@[simps] def ofAdic {σ : Scale} {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [Complete K] {ι : σ → Type} [∀ i, Fintype (ι i)] (𝒜 : Adic σ F K)
    (R : Chart ι) (P : J → Adic.Cond F ι) : Config K J := ⟨R.sites, R.sites.countable_toSet, fun a => 𝒜.ker R (P a), fun _ => 𝒜.on_ker R _⟩

@[simps] def join [Countable β] (c : β → Config K J) : Config K (β × J) :=
  ⟨⋃ b, (c b).sites, Set.countable_iUnion fun b => (c b).countable, fun a => (c a.1).ker a.2,
    fun a => On.mono ((c a.1).on a.2) (Set.subset_iUnion (fun b => (c b).sites) a.1)⟩

def Apart (c : β → Config K J) : Prop := Pairwise fun a b => Disjoint (c a).sites (c b).sites

def tensor [Countable β] (c : β → Config K J) : Config K (β × J) :=
  join fun b => (c b).move (Classical.epsilon (fun g : β → Equiv.Perm Site => Apart fun b => (c b).move (g b)) b)

def Off (c : Config K J) (Y : α → K.Sub Unit) : Prop := ∀ a, On c.sitesᶜ (Y a)

variable [Finite α]

def sol (c : Config K α) (Y : α → K.Sub Unit) : K.Sub Unit := inter fun a => c.ker a ⊔ Y a

@[irreducible] def count (c : Config K α) (Y : α → K.Sub Unit) : ℝ := sSup {r | ∃ g, (c.move g).Off Y ∧ rk ((c.move g).sol Y) = r}

def Below (c c' : Config K α) (ε : ℝ) : Prop := ∀ Y, c.count Y ≤ c'.count Y + ε

def Equiv (c c' : Config K J) : Prop := ∀ ⦃α : Type⦄ [Finite α] (p : α → J) (Y), (c.comap p).count Y = (c'.comap p).count Y

variable (c : Config K (Option α)) (Y : α → K.Sub Unit)

def countIn (Z : K.Sub Unit) : ℝ := c.count fun a => a.elim Z Y

def mass : ℝ := 1 - rk (c.ker none)

def reading (Z : K.Sub Unit) : ℝ := (c.countIn Y ⊤ - c.countIn Y Z) / c.mass

def span [Complete K] : K.Sub Unit := sInf {Z | c.countIn Y Z = c.countIn Y ⊤}

def Fills (Z : K.Sub Unit) : Prop := c.countIn Y Z = c.countIn Y ⊥ + c.mass * rk Z

end Config

variable (K A) in
abbrev Family := ℝ → Config K (A × ℝ)

def Family.comap (x : Family K A) (e : A' → A) : Family K A' := fun w => (x w).comap fun a => (e a.1, a.2)

def Family.map (x : Family K A) (j : SitedFieldEmbedding K K') : Family K' A := fun w => (x w).map j

variable (k ι A) in
structure Test where
  n : ℕ
  label : Fin n → ι
  degree : Fin n → ℝ
  degree_pos (b) : 0 < degree b
  m : ℕ
  factor : Fin m → Fin n
  site : Fin m → A
  order : Fin m → ℝ
  mark : Fin m → k.Sub Unit

def Test.config (T : Test k ι A) (x : ι → Family K A) : Config K (Fin T.m) :=
  (Config.tensor fun b => x (T.label b) (T.degree b)).comap fun a => (T.factor a, T.site a, T.order a)

def Test.count (T : Test k ι A) (j : SitedFieldEmbedding k K) (x : ι → Family K A) : ℝ := (T.config x).count fun a => j (T.mark a)

def HaveSameType (j : SitedFieldEmbedding k K) (j' : SitedFieldEmbedding k K') (x : ι → Family K A) (x' : ι → Family K' A) : Prop := ∀ T : Test k ι A, T.count j x = T.count j' x'

variable (K A) in
structure Pattern where
  degree : ℝ
  degree_pos : 0 < degree
  n : ℕ
  site : Fin n → A
  order : Fin n → ℝ
  mark : Fin n → K.Sub Unit
  probe : A
  slack : ℝ
  slack_pos : 0 < slack
  label : Label K ℝ
  uniform : label.IsUniform
  apart : ∃ S T : Set Site, S.Countable ∧ T.Countable ∧ Disjoint S T ∧ (∀ a, On S (mark a)) ∧ label.In (On T)

namespace Pattern
variable (p : Pattern K A) (x : Family K A)

structure In (P : Class K) : Prop where
  mark (a) : P (p.mark a)
  label : p.label.In P

@[simps] def push (e : A → A') : Pattern K A' := { p with site a := e (p.site a), probe := e p.probe }

@[simps] def map (j : SitedFieldEmbedding K K') : Pattern K' A :=
  { p with
    mark a := j (p.mark a), label := p.label.image j.toEmb, uniform := p.uniform.image _
    apart := let ⟨S, T, s, t, d, a, b⟩ := p.apart; ⟨S, T, s, t, d, fun i => j.on (a i), fun V => j.on (b V)⟩ }

def config (t ν : ℝ) : Config K (Option (Fin p.n)) := (x (p.degree + t)).comap fun a => a.elim (p.probe, ν) fun a => (p.site a, p.order a - t)

variable [Complete K]

def step (t : ℝ) : K.Sub Unit := ⨆ s ∈ Set.Ico 0 t, ⨆ η > 0, ⨅ ν ∈ Set.Ioc 0 η, (p.config x s ν).span p.mark

def value : K.Sub Unit := p.label.integral fun τ => p.step x (p.slack * τ)

structure Regular (d : ℕ) (c : ℝ) : Prop where
  pos : 0 < c
  mass {t ν : ℝ} : 0 ≤ t → 0 < ν → ν ≤ c * (p.degree + t) → (c * ν / (p.degree + t)) ^ d ≤ (p.config x t ν).mass
  fills {s t ν ν' : ℝ} : 0 ≤ s → 0 < ν → 0 < ν' → ν ≤ c * (t - s) → ν' ≤ c * (t - s) → (p.config x t ν').Fills p.mark ((p.config x s ν).span p.mark)

end Pattern
end SteinbergForms.Theta
