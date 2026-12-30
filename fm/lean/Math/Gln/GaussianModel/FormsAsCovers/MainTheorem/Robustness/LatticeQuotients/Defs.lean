import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.InteriorCopies

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Middle
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit FormsAsCovers.Blur.ModuleRanks Topology Submodule Bridge Set
open GaussianFoundations.TestsBoundedBy (even odd)
open Grand.Variety (emb Consts Serves late ev od)
open QuaternionForms (Rk)
open scoped ENNReal NNReal Grand.Volume
variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] (c : Blur.ModuleRanks.Setup Ω n) {P : Type} [Divisors P] {d : ℕ} (X : Summit.Model P d)

def zone : Set Site := range odd ∪ even '' (even '' (even '' range even))

def taken : Set Site := odd '' (even '' range even)

abbrev Legs := Op (Blur.True.ground c.𝓖).k.lin

variable [Consts (Legs c) X.self.Fn]
local notation "𝔽" => X.self.Fn

variable {c X} in
def HasRows (e : ℕ) {I β k : Type} [OpField k] {S : I → Diagonal.Pairing X} [∀ i, Consts k (S i).Φ] (F : ∀ i, Lifted (Legs c) k (S i)) (𝒰 : Ultrafilter (I × ℕ))
    (𝒯 : β → β → ∀ q : I × ℕ, Set (S q.1).Φ) (deg : ℚ → β → β → I × ℕ → P → ℝ) : Prop :=
  ∀ ⦃R N A : I × ℕ → Type⦄ [∀ q, Ring (R q)] [∀ q, AddCommGroup (N q)] [∀ q, Module (R q) (N q)] [∀ q, Module (S q.1).Φ (N q)] [∀ q, SMulCommClass (S q.1).Φ (R q) (N q)]
    [∀ q, AddCommGroup (A q)] [∀ q, Module (R q) (A q)] (T : Bridge.Limit R) (τ : ∀ q, Times (F q.1).whole (R q) (N q) (A q)), T.𝒰 = 𝒰 →
    (∀ q (φ : (S q.1).Φ) ξ, (τ q).y φ ξ = φ • ξ) → ∀ ⦃V⦄ ⦃U : β → ∀ q, Submodule (R q) (N q)⦄, RowsNearlyInterchanged T 𝒯 (placed V) U → ∀ (t : ℚ) (b), T.len (U b) (fun _ => ⊥) ≠ ∞ →
      T.len (fun q => ⨆ a, lattice (S := (F · |>.whole)) (F · |>.gens) τ V (U a) (deg t a b q) q) (fun _ => ⊥) ≤ .ofReal 1 * T.len (U b) (fun _ => ⊥) * .ofReal (max (t : ℝ) 0 ^ e)

structure Scene (N : ℕ) (far := false) where
  {I β : Type}
  [finite : Fintype β]
  {r : ℕ}
  L : I × ℕ → Ranks.Stage r
  [gauged : ∀ q, Gauged (L q).c.R]
  T : Bridge.Limit (L · |>.c.R)
  nested : T.IsNested
  gauge (q) : T.ℓ q = Gauged.gauge
  S : I → Diagonal.Pairing X
  k : Type
  [field : OpField k]
  [consts : ∀ i, Consts k (S i).Φ]
  [serves : ∀ i, Serves k (S i).Φ]
  F (i) : Lifted (Legs c) k (S i)
  {𝓔 : Set (P → ℝ)}
  slopes : HasSlopes k S 𝓔 (F · |>.reach)
  {Z : Widths X far}
  {Q : ℕ → P → ℝ}
  {f : c.M.X.F →ₒ 𝔽}
  {clock : LevelIndexing I}
  const (a) : f (emb (Legs c) c.M.X.F a) = emb (Legs c) 𝔽 a
  free : Z.IsFree (S := (F · |>.whole)) Q f clock (T.𝒰.map Prod.fst) (F · |>.gens) (fractions S 𝓔) 1
  ρ (q) : Sectional X (L q).𝒜
  ω (q) : (L q).G
  base (b : β) (q) : (L q).G
  le (q) : Q (clock.idx q.1) ≤ (ρ q).deg (ω q)
  smul (q) (t : ℝ) : (ρ q).deg (t • ω q) = t • (ρ q).deg (ω q)
  bounded (q g) : ∃ D, IsConvex D ∧ (ρ q).deg g ≤ D
  𝒮 (a b : β) (q : I × ℕ) : Set (S q.1).Φ
  rows (t : ℚ) : cond far True <| ∃ D : I → P → ℝ, (∀ i, IsConvex (D i)) ∧
    ulim (T.𝒰.map Prod.fst) (fun i => Rk ((F i).whole.times (F i).gens (X.self.secs (D i))) ⊥) ≤ .ofReal (max (t : ℝ) 0 ^ (2 * frank n - 2)) ∧ ∀ a b, ∀ᶠ q in T.𝒰,
      X.self.secs ((ρ q).deg (degree ω base t b q - base a q)) ≤
        ⨆ s ∈ {s | (∀ g : Laurent.Sym, g • s = s) ∧ (S q.1).x s = (S q.1).y s ∧ (S q.1).ι s ∈ 𝒮 a b q}, (X.self.secs (D q.1)).map (Variety.lmul _ s)
  ψ (q) : (L q).G → (L q).G
  regrades (q) ⦃a b x⦄ : x ∈ (L q).𝒜 (b - a) → ∃ y ∈ (L q).𝒜 (ψ q b - ψ q a), (ρ q).val y = (ρ q).val x
  window : Finset β
  card : window.card ≤ N
  index : ℕ → window
  eq : ∀ t ∈ Finset.Icc 1 N, ∀ q, ψ q (t • (L q).h) = degree ω base t (index t) q
  unit (q) : (L q).κ.unit = ∅
  reach : ¬far → ∀ i A, (F i).reach A := by intros; trivial
  𝒯 (a b : β) (q : I × ℕ) : Set (S q.1).Φ := ∅
  wide : far → HasRows (2 * frank n - 2) F T.𝒰 𝒯 (fun t a b q => (ρ q).deg (degree ω base t b q - base a q)) := by intro h; cases h

attribute [instance] Scene.finite Scene.gauged Scene.field Scene.consts Scene.serves

variable {c X} {N : ℕ} {far : Bool} (E : Scene c X N far)

abbrev Scene.R (q : E.I × ℕ) := (E.L q).c.R

abbrev Scene.terms : Robustness.Terms (Bridge.Terms E.f) c.M.X := E.free.holds.good

abbrev Scene.letter (s : Bridge.Terms E.f) (q : E.I × ℕ) : 𝔽 := ev (ev (Bridge.Terms.seq E.f s (E.clock.term q.1)))

structure Input (T : ℚ) (m : ℝ≥0) where
  V : E.I × ℕ → Type
  [group : ∀ q, AddCommGroup (V q)]
  [module : ∀ q, Module (E.R q) (V q)]
  [values : ∀ q, Module (E.S q.1).Φ (V q)]
  [comm : ∀ q, SMulCommClass (E.S q.1).Φ (E.R q) (V q)]
  Γ : E.β → (P → ℝ) → ∀ q, Submodule (E.R q) (V q)
  Z : Bool → ℚ → E.β → ∀ q, Submodule (E.R q) (V q)
  Rel : ℚ → E.β → ∀ q, Submodule (E.R q) (V q)
  lattices (b) : E.Z.Lattices E.Q E.clock.fst E.T.𝒰 E.T.ℓ (onValues E.S E.R V) (Γ b)
  le (t b q) : (∀ j, Z j t b q ≤ E.clock.fst.row E.Q (Γ b) t q) ∧ Rel t b q ≤ E.clock.fst.row E.Q (Γ b) t q
  based (t b) : IsBased E.k E.S E.T E.𝓔 ∅ (E.clock.fst.row E.Q (Γ b) t) ∧ (∀ j, IsBased E.k E.S E.T E.𝓔 ∅ (Z j t b)) ∧ IsBased E.k E.S E.T E.𝓔 (placed taken) (Rel t b)
  carried (t) : Carried E.𝒮 (fun b => E.clock.fst.row E.Q (Γ b) t) ∧ (∀ j, Carried E.𝒮 (Z j t)) ∧ Carried E.𝒮 (Rel t)
  each (t b i) : ulim late (fun n => E.T.ℓ (i, n) (E.clock.fst.row E.Q (Γ b) t (i, n)) ⊥) ≠ ∞
  finite (t b q) : ∀ D ∈ E.𝓔, E.T.ℓ q (spreadOff E.S ∅ D q (E.clock.fst.row E.Q (Γ b) t q)) ⊥ ≠ ∞
  rank : E.β → ℝ≥0
  pos (b) : 0 < rank b
  small (b) : rank b ≤ m
  free (b) : ((lattices b).ambient E.free.holds).IsFree E.T.G c.Y (rank b)
  thick (j b) : ((lattices b).ambient E.free.holds).IsThick E.T.G c.Y {0, T} m fun t => (lattices b).action.sub (Z j t b)
  reached : far → ∀ t V, RowsNearlyInterchanged E.T E.𝒯 V (fun b => E.clock.fst.row E.Q (Γ b) t) ∧ (∀ j, RowsNearlyInterchanged E.T E.𝒯 V (Z j t)) ∧
    RowsNearlyInterchanged E.T E.𝒯 (placed sharedSites) (Rel t) := by intro h; cases h
  bounded : far → ∀ t b q g, E.T.ℓ q (((E.F q.1).times (E.R q) (V q)).prod (E.F q.1).gens ∅ (E.clock.fst.row E.Q (Γ b) t q) ((E.ρ q).deg g)) ⊥ ≠ ∞ := by intro h; cases h

attribute [instance] Input.group Input.module Input.values Input.comm

variable (c) in
structure Ratio where
  (src tgt e : ℚ)
  (den num : c.R)
  mem : den ∈ (sections c.R).sec e ∧ num ∈ (sections c.R).sec (tgt - src + e)

def Ratio.IsShared (p : Ratio c) : Prop := ∃ σ ∈ (sections c.R).sec p.e, ∃ s ∈ (sections c.R).sec (p.tgt - p.src + p.e), p.den = shared σ ∧ p.num = shared s

namespace Input
variable {E} {T : ℚ} {m : ℝ≥0} (D : Input E T m)

abbrev row (t : ℚ) (b : E.β) := E.clock.fst.row E.Q (D.Γ b) t

abbrev ambient (b : E.β) : Ambient c.R (∀ q, E.R q) := (D.lattices b).ambient E.free.holds
abbrev lim (U : E.β → ∀ q, Submodule (E.R q) (D.V q)) (b : E.β) : Submodule (∀ q, E.R q) (D.ambient b).V := (D.lattices b).action.sub (U b)

def IsInner (j : Bool) (K : ℝ) (w τ s a : ℚ) : Prop := ∀ t ∈ Icc w τ,
  letI top (a t : ℚ) b := (D.ambient b).im (c.Θ a) ((D.ambient b).Γ t)
  letI ℓ t := (∑ b : E.window, E.T.G (top a t b) (D.lim (D.Z j (t + a)) b)).toReal
  ℓ t ≤ 1 / 2 ∧ (∀ t' ∈ Icc w τ, ℓ t ≤ ℓ t' + K * |(t - t' : ℝ)| + w / 2) ∧
    ∑ b : E.window, E.T.G (top a t b) (D.lim (D.Z j (t + a)) b ⊔ top (s + a) (t - s) b) ≤ .ofReal (w / 2)

abbrev edge (j : Bool) (a t : ℚ) (b : E.β) := D.lim (D.row t) b ⊓ (D.lim (D.Z j (t + a)) b).comap ((D.ambient b).act (c.Θ a))

structure IsLinked (a : ℚ) (F : Set (Ratio c)) (𝓣 : Finset ℚ) (δ : ℝ) : Prop where
  total (j) : ∀ t ∈ 𝓣, ∑ b : E.window, E.T.G (D.lim (D.row t) b) (D.lim (D.Rel t) b ⊔ D.edge j a t b) ≤ .ofReal δ
  single (j) : ∀ t ∈ 𝓣, ∑ b : E.window, E.T.G (D.lim (D.Rel t) b ⊓ D.edge j a t b) (D.edge (!j) a t b) ≤ .ofReal δ
  defect : ∀ p ∈ F, ∑ b : E.window, E.T.G ((D.ambient b).im p.num (D.lim (D.row (p.src - p.e)) b ⊓ (D.lim (D.Rel p.src) b).comap ((D.ambient b).act p.den)))
    (D.lim (D.Rel p.tgt) b) ≤ .ofReal δ

structure Sheet where
  ω : ℚ
  k : ℕ
  U : E.β → Option (Fin k) → ∀ q, Submodule (E.R q) (Fin k → D.V q)
  le (b r q) : U b r q ≤ .pi univ fun _ => D.row ω b q
  nil : E.β → ∀ q, Submodule (E.R q) (D.V q)
  nil_eq (b q) : nil b q = D.Z true ω b q ⊓ D.Z false ω b q

abbrev times (q : E.I × ℕ) := (E.F q.1).times (E.R q) (D.V q)

namespace Sheet
variable {D} (S : D.Sheet)

abbrev carrier (q : E.I × ℕ) : Carrier (E.L q).𝒜 (E.R q) (Bridge.Terms E.f) S.k :=
  (D.times q).carrier (E.F q.1).gens sharedSites (E.ρ q) rfl (E.base · q) E.f (E.clock.term q.1) (S.U · · q) (S.nil · q)

def reading : HodgeRowReading N S.carrier E.ω fun b : E.window => E.base b :=
  ⟨E.ψ, fun q _ _ _ m => (E.regrades q m).imp fun _ => .imp_right (congrArg ((D.times q).act odd)), E.index, E.eq, E.unit⟩

variable (M : Formal (Bridge.Terms E.f) S.k) (t : ℚ) (b : E.β) (q : E.I × ℕ)

abbrev top := ((S.carrier q).top (E.ω q) M).row (degree E.ω E.base t b q)
abbrev bot := ((S.carrier q).bot (E.ω q) M).row (degree E.ω E.base t b q)

abbrev both (ν : ℕ) (s s' : 𝔽) : Module.End (E.R q) ((Fin ν → M.Ω → (S.carrier q).V) × D.V q) :=
  .prodMap ((((D.times q).x s).compLeft _).compLeft _) ((D.times q).y (QuaternionForms.move (even.trans even) ((E.S q.1).ι s')))

structure Alike (ν : ℕ) (j : Bool) (g : c.𝔾) (a w τ : ℚ) (δ : ℝ) (K : ℝ≥0) (η : ℝ) (𝓐 : Finset (Op (Sht (matrices Ω) n))) : Prop where
  finite : ∀ q, ((S.carrier q).top (E.ω q) M).IsFinite
  short : ∃ x : Row _ S.k M.Ω, (E.terms.Good {x} ∧ Formed E.S (range D.row) _ (S.U · x.src)) ∧
    ∃ κ ≤ K, x.deg = a ∧ M.e = 0 ∧ ∀ b, ∀ t ∈ Icc w τ, letI U := S.top ⟨0, {x}, ∅⟩ (t + a) b
    ν * gap E.T.𝒰 (fun q => ((S.carrier q).lat x.src).row (degree E.ω E.base t b q)) ⊥ = κ * D.rank b * .ofReal (t ^ (2 * frank n - 2)) ∧
    gap E.T.𝒰 U (S.top M (t + a) b) = 0 ∧ ν * gap E.T.𝒰 (S.top M (t + a) b) (U ⊔ S.bot M (t + a) b) ≤ .ofReal δ
  relation {𝓢 : Set (ℚ × c.R)} : 𝓢.Countable → ∀ 𝓣 : Finset ℚ, ↑𝓣 ⊆ Icc (w + a) τ → ∃ R : ℚ → E.β → ∀ q, Submodule (E.R q) ((Fin ν → M.Ω → (S.carrier q).V) × D.V q),
    (∀ b, ∀ t ∈ 𝓣, E.T.len (fun q => R t b q ⊓ comap (.fst ..) ⊥) (fun _ => ⊥) = 0) ∧
    (∀ t b b' q s, Lies zone s → (E.S q.1).x s = (E.S q.1).y s → (∀ t, ∀ ξ ∈ D.row t b q, (S.both M q ν s s (0, ξ)).2 ∈ D.row t b' q) →
      R t b q ≤ (R t b' q).comap (S.both M q ν s s)) ∧
    (∀ b, ∀ t ∈ 𝓣, ∀ θ ∈ E.terms.good.sec a, E.terms.limit θ = c.Θ a → ∀ᶠ q in E.T.𝒰, Relates (E.T.ℓ q) (R t b q) (.pi univ fun _ => S.top M t b q)
      (.pi univ fun _ => S.bot M t b q) ((D.row (t - a) b q).map (onValues E.S E.R D.V q (E.letter θ q))) (D.Z j t b q) (.ofReal δ)) ∧
    ∀ b, ∀ t ∈ 𝓣, ∀ t' ∈ 𝓣, ∀ e ∈ Icc 0 1, ∀ x₀ ∈ 𝓐, ∀ x : c.R, ‖x - show c.R from c.Q.pair.fam x₀‖ ≤ η → ∀ s ∈ E.terms.good.sec e, ∀ s' ∈ E.terms.good.sec e,
      ∀ r ∈ E.terms.good.sec (t' - t + e), ∀ r' ∈ E.terms.good.sec (t' - t + e), letI l := E.terms.limit
      IsRatio c η (t' - t) e x (l s) (l r) → IsUnit (l s) → Commute (l s) x → (e, l s) ∈ 𝓢 → (t' - t + e, l r) ∈ 𝓢 → l s' = c.act g (l s) → l r' = c.act g (l r) →
      letI φ u v q := S.both M q ν (ev (ev (E.letter u q))) (ev (ev (E.letter v q)))
      E.T.len (fun q => ((Submodule.pi univ fun _ => S.top M (t - e) b q).prod (D.row (t - e) b q) ⊓ (R t b q).comap (φ s' s q)).map (φ r' r q)) (R t' b) ≤
        .ofReal δ + E.T.G ((D.ambient b).im (ev (ev (l (s * r - r * s)))) ((D.ambient b).Γ (t - e))) ⊥
  gen : E.terms.Good M.gen ∧ ∀ x ∈ M.gen, x.src = none

abbrev _root_.FormsAsCovers.Summit.Robustness.Middle.Input.prod (D : Input E T m) (U : ∀ q, Submodule (E.R q) (D.V q)) :=
  E.clock.fst.row E.Q (Bridge.lattice (S := (E.F · |>.whole)) (E.F · |>.gens) D.times ∅ U)

structure IsSound : Prop where
  len : ∀ t b, gap E.T.𝒰 (fun q => ((S.carrier q).lat none).row (degree E.ω E.base t b q)) ⊥ =
    S.k * (D.rank b * c.Y.G (c.Y.Γ S.ω) ⊥) * .ofReal (max (t : ℝ) 0 ^ (2 * frank n - 2))
  kills : ∀ ⦃M t b b'⦄ ⦃s : E.I × ℕ → 𝔽⦄, E.terms.Good (Formal.gen M) → (∀ q, (E.S q.1).x (s q) = (E.S q.1).y (s q)) →
    (∀ q j, ∀ ξ ∈ D.row S.ω b q, (E.S q.1).onSeed (od (s q)) • ξ ∈ D.Z j S.ω b' q) →
      gap E.T.𝒰 (fun q => (S.top M t b q).map (((D.times q).x (od (s q))).compLeft _)) (S.bot M t b') = 0

def on {Ω : Type} (A : Set (Row (Bridge.Terms E.f) S.k Ω)) (U : Option (Fin S.k) → ∀ q, Submodule (E.R q) (Fin S.k → D.V q)) (q : E.I × ℕ) : Submodule (E.R q) (Ω → D.V q) :=
  ⨆ x ∈ A, (U x.src q).map (Bridge.mat fun o i => onValues E.S E.R D.V q (QuaternionForms.move (odd.trans even) (Bridge.Terms.seq E.f (x.q o i) (E.clock.term q.1)))) ⊓ .pi univ fun _ => D.row S.ω b q

abbrev upper := S.on b M.gen (S.U b)
abbrev lower := S.on b M.rel (S.U b) q ⊔ .pi univ fun _ => S.nil b q

structure IsProduct : Prop where
  based : ∀ b, IsBased E.k E.S E.T E.𝓔 (placed univ) (S.upper M b) ∧ IsBased E.k E.S E.T E.𝓔 (placed univ) (S.lower M b)
  same : ∀ t b, letI prod U := E.T.lim (E.clock.fst.row E.Q (Bridge.lattice (S := (E.F · |>.whole)) (E.F · |>.gens) (D.times · |>.pi M.Ω) univ U) t)
    Same E.T.G (E.T.lim (S.top M t b)) (prod (S.upper M b)) ∧ Same E.T.G (E.T.lim (S.bot M t b)) (prod (S.lower M b))

def LengthBoundedModThick (j : Bool) (a t₀ : ℚ) (κ δ : ℝ) : Prop := ∀ U : ℚ → E.β → ∀ q, Submodule (E.R q) (D.V q),
  (∀ b q, U S.ω b q ≤ D.row S.ω b q) → (∀ b, (D.ambient b).IsThick E.T.G c.Y {0} m fun t => D.lim (U t) b) →
    ∑ b : E.window, E.T.len (S.upper M b) (fun q => S.lower M b q ⊔ S.on b M.gen (fun _ q => .pi univ fun _ => U S.ω b q) q) ≤
      .ofReal κ * (∑ b : E.window, E.T.G (D.lim (D.row t₀) b) (D.lim (D.row t₀) b ⊓ (D.lim (D.Z j (t₀ + a)) b).comap ((D.ambient b).act (c.Θ a)) ⊔ D.lim (U t₀) b) + .ofReal δ)
end Sheet
end Input

variable (c X)

def HasSheets : Prop := ∀ (m : ℝ≥0) ⦃T a w τ : ℚ⦄ ⦃δ : ℝ⦄, 0 ≤ T → 0 ≤ a → 0 < w → 0 < δ → ∃ K, ∃ η > 0, ∀ 𝓐, ∃ ν > 0, ∀ ⦃N far⦄ (E : Scene c X N far) (D : Input E T m) (j),
  ∃ (S : D.Sheet) (M : _), S.Alike M ν j 1 a w τ δ K η 𝓐

end FormsAsCovers.Summit.Robustness.Middle
