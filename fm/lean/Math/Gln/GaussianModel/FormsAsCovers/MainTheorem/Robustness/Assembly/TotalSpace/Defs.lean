import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Statement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.BaseScalarTwist
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.InteriorAlongRays.PolytopeHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HilbertFunctional.TranslationDirectImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RelativeRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.TestProducts.ModelOutlines
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.TestProducts.CountableRowChoice
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.TotalSpace.InnerDivisors
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ThetaUnits.ThetaTranslations

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Whole
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Far.Halves Polytopes
open Grand.Variety (emb late)
open FormsAsCovers.Cover.Model (Special)
open FormsAsCovers.Blur.True (thetas)
open scoped Pointwise Grand.Volume

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d}

variable (X) in
structure Charts where
  E : ℕ → Type
  [group : ∀ n, AddCommGroup (E n)]
  [module : ∀ n, Module ℚ (E n)]
  chart (n : ℕ) : Summit.Chart X.k X.F (E n) d
  val (n : ℕ) : P → Val (E n)
  unit (n : ℕ) (φ : E n) : (val n · φ) ∈ units P
  mono {m n : ℕ} : m ≤ n → ∃ f, (chart m).Maps (chart n) id f ∧ ∀ p, (val n p).comp f = val m p
  dense {D : P → ℝ} : IsConvex D → ∀ ε > 0, ∃ n Q, IsPolytope Q ∧ ∀ p, |Q (val n p) - D p| ≤ ε * X.weak p
  vol_eq {n : ℕ} {Q} : IsPolytope Q → (chart n).variety.vol Q = X.vol (Q ∘ val n)

attribute [instance] Charts.group Charts.module

abbrev Charts.model (C : Charts X) : Summit.Model P d :=
  { X with E := C.E, group := C.group, module := C.module, chart := C.chart, val := C.val, unit := C.unit, mono := C.mono, dense := C.dense, vol_eq := C.vol_eq }

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]

variable (n X) in
structure Moving where
  {P₀ : Type}
  {d₀ : ℕ}
  [meets : Graph.Meets d₀ P₀]
  [action : MulAction (Special n) P₀]
  pr : P → P₀
  χ : P₀ → Chain n
  total : Summit.Model P₀ (d₀ + 1)
  shtukas : IsShtukas total χ
  slower : Charts X
  toSlow : total.Hom slower.model (LinearMap.funLeft ℝ ℝ pr)
  toModel : total.Hom X (LinearMap.funLeft ℝ ℝ pr)
  inscribes : slower.model.NearlyContainsPolytopes
  turn : Special n → P → P
  pr_action (g p) : pr (turn g p) = g⁻¹ • pr p
  turn_one : turn 1 = id
  turn_mul (g h) : turn (g * h) = turn h ∘ turn g
  χ_smul (g : Special n) (p) : χ (g • p) = resGL n g.toGL • χ p
  convex_smul (g : Special n) {A : P₀ → ℝ} : IsConvex A → IsConvex (A ∘ (g • ·))
  low {A : P₀ → ℝ} : Graph.IsDivisor A → ∃ M > 0, ∀ᶠ m in 𝓝 1, ∀ g : Special n, resGL n g.toGL = m → ∀ c ≥ (0 : ℝ), Low χ (c * M) (c • A ∘ (g⁻¹ • ·))
  labels : Subgroup (Special n)
  countable : Countable labels
  label : Special n → X.F →ₒ X.F
  label_one : label 1 = .id _
  label_mul (g h) : label (g * h) = (label g).comp (label h)
  same : Summit.Model.Shift slower.model.self X.self id
  same_ring (s) : same.ring s = s
  shift {g} : g ∈ labels → Summit.Model.Shift slower.model.self X.self (turn g)
  shift_ring {g} (m : g ∈ labels) : ∀ᶠ k in atTop, ∀ s, (shift m).ring s k = UltraPower.map late (label g) (s k)
  shift_const {g} (m : g ∈ labels) (a) : (shift m).ring (slower.model.self.const a) = X.self.const a
  shift_smul {g} (m : g ∈ labels) (γ : Laurent.Sym) (s) : (shift m).ring (γ • s) = γ • (shift m).ring s
  scales {g} : g ∈ labels → slower.model.Scales X (label g) (turn g) 1
  toFast : slower.model.Hom X id

attribute [instance] Moving.meets Moving.action

abbrev Moving.slow (D : Moving X n) := D.slower.model
abbrev Moving.π (D : Moving X n) := LinearMap.funLeft ℝ ℝ D.pr

def Moving.order (D : Moving X n) : Exponent n →+ P → ℝ := -AddMonoidHom.pi fun p => (D.χ (D.pr p)).val

variable (c : Polytopes.Ready L n)

variable (X) in
structure SmoothingWithCovers extends Moving X n where
  {own : Summit.Model P₀ (d₀ + 1)}
  half : Half own X toMoving.π
  hosts : half.AveragingModelData c.M.X (c.Θ.Q χ) true
  owns (j) : ∃ D, IsConvex D ∧ hosts.Z.W j = toMoving.π D
  wide (j) : majorant ∘ pr ≤ hosts.Z.W j
  fibration : Diagonal.Fibration X
  dim : 2 * frank n - 2 + fibration.e = d ∧ fibration.e ≠ 0
  effective : ∀ E ∈ half.cone, ∃ x ≥ (0 : ℝ), X.Effective (x • fibration.Z - E)
  covered : Subring X.F
  covered_le : (covered : Set X.F) ⊆ range (emb half.B.L (moved own X half.change).F)
  near {D : P → ℝ} {ε : ℝ} : IsConvex D → 0 ≤ D → 0 < ε → ∀ᶠ f in Covers.nearIn (X := X) (range (emb half.B.L (moved own X half.change).F)) D, ∃ a ∈ covered, ‖f - a‖ ≤ ε
  uncovers : Covers.HomogeneouslyGeneratedBase X covered
  weight (a) : uncovers.Has (hosts.hom a) 0
  label_base (g) : ∀ a ∈ covered, label g a = a
  lift : c.𝔾 →* labels
  res_lift (g) : resGL n (lift g).1.toGL = g
  label_emb (g) (a : Op (Sht (matrices L) n)) : label (lift g) (hosts.hom (emb _ _ a)) = hosts.hom (c.M.acts.hom g (emb _ _ a))
  label_x (g) {v : c.V} {ψ : Exponent n} : v.1 = ψ.val → label (lift g) (hosts.hom (c.M.x v)) = hosts.hom (c.M.acts.hom g (c.M.x v))
  scalar {g} {v : c.V} : g ∈ labels → v.1 ∈ thetas n → ∃ m φ, (∀ a : ℚ, (X.chart m).x (a • φ) = label g (hosts.hom (c.M.x (a • v)))) ∧
    ∀ p, X.val m p φ = (χ (g⁻¹ • pr p)).G (c.Θ.γ 0) - (χ (g⁻¹ • pr p)).G v.1

variable (X) in
structure Data extends SmoothingWithCovers X c where
  footed : Diagonal.True.Footed c.𝓖 slower.model fun g : Unit → Special n => turn (g ())
  footed_le : footed.Γ ⊆ labels
  footed_label (g) : footed.label g = label (g ())
  mem_cone {u} : footed.Comes u → u ∈ half.cone
  comes_legs : footed.Comes (legs χ ∘ pr)
  comes_box : footed.Comes fibration.Z
  comes_polytope {D} : IsPolytope D → footed.Comes (half.polytope D)
  majorant_le : majorant ≤ majorant ∘ pr + footed.size
  outline : Kept.Outline footed.ready.B
  absorbs : Absorbs c.toSetup outline.𝓡
  sub : ∀ ψ ∈ outline.E, ψ.val ∈ c.V
  hom_emb (a : Op (Sht (matrices L) n)) : hosts.hom (emb _ _ a) = footed.ready.B.T.f () a
  hom_x (ψ : outline.E) : hosts.hom (c.M.x ⟨_, sub _ ψ.2⟩) = outline.x () ψ
  chart_x (ψ : outline.E) : ∀ᶠ m in atTop, ∃ φ, (∀ a : ℚ, (slower.model.chart m).x (a • φ) = outline.x () (a • ψ)) ∧ (slower.model.val m · φ) = toMoving.order ψ
  terms (g : c.𝔾) (i) : ∃ ψ ∈ outline.E, (c.γ 0).1 + ψ.val = g.1 • (c.γ i).1
  hodge : ∀ a > (1 : ℝ), ∃ s : Finset outline.E, (∀ ψ ∈ s, (c.γ 0).1 + ψ.1.val ∈ thetas n) ∧
    ∀ m, slower.model.AtMost (legs χ ∘ pr) (c.Θ.Q χ m ∘ pr) (a • Bridge.span₀ (fun ψ : outline.E => toMoving.order ψ) s)
  lower_le : Diagonal.True.field (outline.low ∪ range (emb footed.ready.B.Ω slower.model.F)) ≤ covered
  pads (m) : ∀ᶠ i in late, ∀ D, footed.map.change.hom '' (footed.model.chart m).variety.pad D i ⊆ Diagonal.True.field (outline.low ∪ range (emb footed.ready.B.Ω slower.model.F))
  sways : ∃ θ : c.V, Join.AbsorbsTranslations θ.1 (c.γ 0).1
  low_mem : ∀ b ∈ outline.low, ∃ u, footed.Comes u ∧ slower.model.self.embed b ∈ slower.model.self.secs u
  chart_le {Q} : IsPolytope Q → ∃ u, footed.Comes u ∧ (fun p => Q ((slower.model.val footed.ready.B.stage p).comp footed.ready.B.exp)) ≤ u
  box : slower.model.Negligible footed.ready.B.Z footed.size

namespace Data
variable {c} (D : Data X c)

def bases : Set (P → ℝ) := {Z | D.footed.Comes Z ∧ ∃ a > (0 : ℝ), D.footed.size ≤ a • Z}

def small : Filter (Special n) := comap (resGL n ·.toGL) (𝓝 1) ⊓ 𝓟 D.labels

def zeros (x : D.labels × D.labels × ℕ × ℕ) : P → ℝ :=
  D.π (hull D.χ (resGL n x.1.1.toGL • c.Θ.γ x.2.2.1) (resGL n x.2.1.1.toGL • c.Θ.Φ x.2.2.2)) ⊔ 0

def factor (slack : ℝ) : Factor X :=
  ⟨(D.π <| c.Θ.Q D.χ ·), range D.zeros, {Z ∈ D.bases | D.footed.IsInner Z}, D.small.map D.turn, range D.uncovers.ι, range D.hosts.hom, slack⟩

def slowFactor (slack : ℝ) : Factor D.slow := { D.factor slack with }

end Data
end FormsAsCovers.Summit.Robustness.Whole
