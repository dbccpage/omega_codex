import Gln.GaussianModel.RankTwo.Lift.Defs

noncomputable section

namespace RankTwoForms.Lift

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type}

structure IsSample (𝒥 : K.Mod Unit → K.Mod Unit → ℝ → Prop) (S T : Set Site) (X Γ : K.Mod Unit) (ρ : ℝ) : Prop extends IsGeneral 𝒥 S T X Γ where
  rank : rk (span Γ) = min ρ (rk (span X))

structure Numbers where
  (Θ ε d n A : ℝ)

namespace Numbers

variable (ν : Numbers)

def θ : ℝ := 4 * ν.Θ ^ 2

def m : ℝ := 4 * ν.θ

structure Ordered : Prop where
  two_le : 2 ≤ ν.Θ
  ε_mem : ν.ε ∈ Set.Icc ν.d⁻¹ 1
  m_le : 2 * ν.m ≤ ν.d
  d_le : ν.d ≤ ν.n
  n_le : 2 * ν.n ≤ ν.A

end Numbers

namespace Kit.Data

variable (𝒦 : Kit.Data K P)

structure Solves (N V Q : Amb K P) (θ : ℝ) (X Z B : K.Mod Unit) : Prop where
  le : B ≤ X * Q.source
  sound : ∃ R ≤ (N * V).source, (N * V).share 𝒦.w θ R ≤ 𝒦.η ∧ B ≤ Z ⊔ R
  complete : 𝒦.length (N * Q) (X * Q.source ⊓ (Z ⊔ 𝒦.zero (N * V) θ)) (B ⊔ 𝒦.zero (N * Q) 𝒦.H) ≤ 𝒦.η

structure Vanishing (N : Amb K P) (θ : ℝ) (i : Bool) (I : K.Mod Unit) : Prop where
  le : I ≤ N.source
  sound : N.share (𝒦.page i) θ I ≤ 𝒦.η
  complete {X} : X ≤ N.source → 𝒦.length N X (I ⊔ 𝒦.zero N θ) ≤ 9 * 𝒦.H ^ 2 * N.share (𝒦.page i) θ X + 𝒦.η

def admissibleTestSubmodules (V : Amb K P) (S : Set Site) (Y J : K.Mod Unit) (e : ℝ) : Prop :=
  ∃ N θ, 𝒦.Late N ∧ Disjoint N.sites S ∧ 𝒦.Frame (N * V) ∧ Y ≤ N.source ∧ e = 𝒦.η * (𝒦.unit (N * V).gen * (N * V).rank) ∧
    (θ ∈ Set.Icc 0 𝒦.H ∧ J = 𝒦.zero (N * V) θ ∨ 1 ≤ θ ∧ (∀ i, 2 * θ ≤ (N * V).deg i) ∧ J = 𝒦.jet (N * V) θ)

structure Cut (i : Bool) (A w : ℝ) where
  V : Amb K P
  plain : 𝒦.Plain V
  gen : V.gen = 0
  count : V.count ≤ 9
  deg : V.deg i = A
  deg' : V.deg (!i) = 0
  T : Set Site
  Γ : K.Mod Unit
  sample : IsSample (𝒦.admissibleTestSubmodules V (V.sites ∪ T)) V.sites T V.source Γ (A / w * V.rank)

abbrev Cut.Q {𝒦 : Kit.Data K P} {i A w} (G : 𝒦.Cut i A w) : Amb K P := .const (G.V.sites ∪ G.T) G.Γ

structure Equation (ν : Numbers) (G : 𝒦.Cut true ν.A (ν.n + ν.m)) (i : Bool) where
  (N F : Amb K P)
  late : 𝒦.Late N
  plain : 𝒦.Plain F
  gen : N.gen = 1
  gen' : F.gen = 0
  count : (N * F).count ≤ 9
  disjoint : Disjoint N.sites F.sites
  rod : F.deg true = ν.d - ν.m
  deg_false_eq_zero : F.deg false = 0
  deg : (N * F).deg i = ν.n
  deg' : (N * F).deg (!i) = ν.d
  I : Bool → K.Mod Unit
  vanishing (j) : 𝒦.Vanishing (N * F * G.V) ν.θ j (I j)
  B : K.Mod Unit
  solves : 𝒦.Solves (N * F) G.V G.Q ν.θ (N * F).source (I true ⊔ I false) B
  (S T : Set Site)
  countable : S.Countable
  subset : (N * F).sites ⊆ S
  apart : Disjoint S G.Q.sites
  lies : Lies (S ∪ G.Q.sites) B
  g : K.Mod Unit
  countable' : T.Countable
  apart' : Disjoint (S ∪ G.Q.sites) T
  le : g ≤ B
  lies' : Lies (S ∪ G.Q.sites ∪ T) g
  rank : rk (span g) = min (N * F * G.Q).rank (rk (span B))
  share {θ} : θ ∈ Set.Icc 0 𝒦.H → (N * F * G.Q).share 𝒦.w θ B ≤ (N * F * G.Q).share 𝒦.w θ g + 𝒦.η
  share' {θ} : θ ∈ Set.Icc 0 𝒦.H → (N * F * G.Q).share 𝒦.γ θ B ≤ (N * F * G.Q).share 𝒦.γ θ g + 𝒦.η

variable {𝒦} in
abbrev Equation.amb {ν G i} (u : 𝒦.Equation ν G i) : Amb K P := u.N * u.F

structure Pair (ν : Numbers) where
  G : 𝒦.Cut true ν.A (ν.n + ν.m)
  u (i) : 𝒦.Equation ν G i
  disjoint : Disjoint ((u true).S ∪ (u true).T) ((u false).S ∪ (u false).T)

namespace Pair

variable {𝒦} {ν : Numbers} (p : 𝒦.Pair ν) (N : Amb K P)

abbrev sites : Set Site := p.G.Q.sites ∪ ((p.u true).S ∪ (p.u true).T) ∪ ((p.u false).S ∪ (p.u false).T)

abbrev amb : Amb K P := N * (p.u true).amb * (p.u false).amb * p.G.Q

abbrev multiples (i : Bool) : K.Mod Unit := (N * (p.u !i).amb).source * (p.u i).g

end Pair

structure Thinning (ν : Numbers) (i : Bool) (M : Amb K P) (S₀ : Set Site) (W₀ : K.Mod Unit) where
  G : 𝒦.Cut i ν.A ν.d
  disjoint : Disjoint S₀ G.Q.sites
  W : K.Mod Unit
  solves : 𝒦.Solves M G.V G.Q ν.Θ W₀ ⊥ W
  S : Set Site
  countable : S.Countable
  subset : S₀ ∪ G.Q.sites ⊆ S
  lies : Lies S W

structure TwistedBlockData (ν : Numbers) where
  p : 𝒦.Pair ν
  N : Amb K P
  late : 𝒦.Late N
  gen : N.gen = 2
  count : N.count ≤ 9
  deg (i) : N.deg i = ν.ε
  disjoint : Disjoint p.sites N.sites
  I : Bool → K.Mod Unit
  vanishing (i) : 𝒦.Vanishing (p.amb N) ν.Θ i (I i)
  W : K.Mod Unit
  solves : 𝒦.Solves (p.amb N) 1 1 ν.Θ (p.multiples N true ⊔ I false) (p.multiples N false ⊔ I true) W
  S : Set Site
  countable : S.Countable
  subset : p.sites ∪ N.sites ⊆ S
  lies : Lies S W
  first : 𝒦.Thinning ν true (p.amb N) S W
  second : 𝒦.Thinning ν false (p.amb N * first.G.Q) first.S first.W
  T : Set Site
  Γ : K.Mod Unit
  sample : IsSample (𝒦.admissibleTestSubmodules (p.amb N * first.G.Q * second.G.Q) (second.S ∪ T)) second.S T second.W Γ
    (ν.n * (p.amb N * first.G.Q * second.G.Q).rank)

variable {𝒦} in
abbrev TwistedBlockData.amb {ν} (r : 𝒦.TwistedBlockData ν) : Amb K P := r.p.amb r.N * r.first.G.Q * r.second.G.Q

structure Twisted (ν : Numbers) (C : ℕ) (B : Amb K P) (S : Set Site) (Γ : K.Mod Unit) : Prop where
  rank : rk (span Γ) = ν.n * B.rank
  equations {T θ X} : 𝒦.Late T → T.gen ∈ Set.Icc 3 4 → Disjoint T.sites S → (∀ i, T.deg i ∈ Set.Icc 1 ν.Θ) → T.count ≤ ν.Θ → θ ∈ Set.Icc 0 ν.Θ →
    X ≤ T.source * Γ → 𝒦.dim (T * B) θ X ≤ ν.n * (∑ i, T.deg (!i) * (T * B).share (𝒦.page i) θ X + ν.Θ⁻¹)
  solutions {T θ X} : 𝒦.Late T → T.gen ∈ Set.Icc 3 4 → Disjoint T.sites S → (∀ i, T.deg i ∈ Set.Icc 1 ν.Θ) → T.count ≤ ν.Θ → θ ∈ Set.Icc 0 ν.Θ →
    (∀ i, ∃ N F, 𝒦.Late N ∧ 𝒦.Plain F ∧ F.gen = 0 ∧ N.deg i = 1 ∧ F.deg (!i) = 0 ∧ Disjoint N.sites F.sites ∧ N * F = T) →
    X ≤ T.source * Γ → 𝒦.dim (T * .const S Γ) θ X ≤
      ∑ i, (T.deg i - 1) * T.deg (!i) * (T * Amb.const S Γ).share (𝒦.page i) θ X + ν.Θ⁻¹ + 𝒦.H ^ C * (T * B).share 𝒦.w θ X

end Kit.Data

def TwistedBlocks : Prop := ∃ C : ℕ, ∀ Θ ≥ 2, ∃ ν : Numbers, ν.Θ = Θ ∧ ν.Ordered ∧ ν.A ≤ Θ ^ C ∧
  ∀ (K : Lin) [Tensor K] [ValuedField K] (P : Type) (𝒦 : Kit K P), Θ ^ C ≤ 𝒦.H → 𝒦.η * 𝒦.H ^ C ≤ 1 → (∀ i, Θ⁻¹ ≤ (𝒦.page i).mass) →
    ∀ r : 𝒦.TwistedBlockData ν, 𝒦.Twisted ν C r.amb (r.second.S ∪ r.T) r.Γ

end RankTwoForms.Lift
