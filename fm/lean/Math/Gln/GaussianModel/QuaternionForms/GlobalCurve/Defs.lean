import Gln.GaussianModel.QuaternionForms.GlobalCurve.TranslationsAndPeriods
import Gln.GaussianModel.QuaternionForms.GlobalCurve.SmallRank
import Gln.GaussianModel.QuaternionForms.Specialisation.Place.Main
import Gln.GaussianModel.QuaternionForms.Disc.Defs
import Gln.GaussianModel.QuaternionForms.Spectral.Unvalued.Main

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function MeasureTheory
open GaussianFoundations (Flow)
open scoped ENNReal PowerSeries
variable {L E B B' : Type} [CField L] [OpField E] [NRing B] [NRing B'] {Z : Flow} {c : Const L →ᵣ B}

namespace Translations
variable (α : Translations L Z) (σ τ : Z)

def ent : Entire L →ᵣ Entire L := Entire.map (α σ) fun _ h => (α.const σ h).symm ▸ h

@[simp] theorem coe_ent (a : Entire L) : (α.ent σ a : L) = α σ a := rfl
@[simp] theorem ent_one : α.ent 1 = .id _ := by ext; simp
theorem ent_mul (a) : α.ent (σ * τ) a = α.ent τ (α.ent σ a) := by ext; simp [mul_apply]
@[simp] theorem ent_const (q) : α.ent σ ((entire L).ofConst q) = (entire L).ofConst q := by ext; simp

abbrev tp (z : RankType (Entire L)) : RankType (Entire L) := z.comap (α.ent σ)

def periodic (C : Set Z) : Set (RankType (Entire L)) := {z | ∃ θ ∈ C, ∀ a, z.rank (α.ent θ a - a) = 0}

end Translations

namespace Global

structure Var (c : Const L →ᵣ B) where
  hom : Entire L →ᵣ B
  const (q : Const L) : hom ((entire L).ofConst q) = c q

attribute [simp] Var.const

variable (L) in
def Two : Type := RTensor₂ (entire L).ofConst (entire L).ofConst

namespace Two

instance : NRing (Two L) := inferInstanceAs (NRing (RTensor₂ ..))

variable (L)

def base : Const L →ᵣ Two L := (RTensor₂.inl ..).comp (entire L).ofConst
def x : Var (base L) := ⟨RTensor₂.inl .., fun _ => rfl⟩
def y : Var (base L) := ⟨RTensor₂.inr .., RTensor₂.inr_base _ _⟩

end Two

namespace Var
variable (x y : Var c)

instance : CoeFun (Var c) fun _ => Entire L → B := ⟨fun x => x.hom⟩

@[ext] theorem ext {x y : Var c} (h : ∀ a, x a = y a) : x = y := by cases x; cases y; congr; exact NHom.ext h

variable (L) in
@[simps] protected def id : Var (entire L).ofConst := ⟨.id _, fun _ => rfl⟩

@[simps] def map (φ : B →ᵣ B') (c' : Const L →ᵣ B') (e : ∀ q, φ (c q) = c' q := by simp) : Var c' := ⟨φ.comp x.hom, by simpa⟩

def pair : Two L →ᵣ B := RTensor₂.lift x.hom y.hom (by simp)

@[simp] theorem pair_x (a) : x.pair y (Two.x L a) = x a := RTensor₂.lift_inl ..
@[simp] theorem pair_y (a) : x.pair y (Two.y L a) = y a := RTensor₂.lift_inr ..
@[simp] theorem pair_base (q) : x.pair y (Two.base L q) = c q := (pair_x ..).trans (x.const q)

end Var

@[simps] def _root_.QuaternionForms.Translations.move (α : Translations L Z) (σ : Z) (x : Var c) : Var c := ⟨x.hom.comp (α.ent σ), by simp⟩

@[ext high] theorem Two.hom_ext {D : Type} [Ring D] [MulSemiringAction 𝔖 D] {φ ψ : Two L →ᵣ D} (l : ∀ a, φ (x L a) = ψ (x L a))
    (r : ∀ a, φ (y L a) = ψ (y L a)) : φ = ψ := RTensor₂.hom_ext l r

structure Ideals (α : Translations L Z) where
  I : Profile Z → RIdeal (Two L)
  mul_mem {P f} (r : Two L) : f ∈ I P → r * f ∈ I P
  smul_mem {P f} (g : 𝔖) : f ∈ I P → g • f ∈ I P
  anti : Antitone I
  zero : I 0 = ⊤
  closed (P) : hull (Two.base L) (I P) ≤ I P
  countable (P) : ∃ s : ℕ → Two L, (∀ n, s n ∈ I P) ∧ I P ≤ hull (Two.base L) (⨆ n, img (s n))
  shift_mem {P f} (τ : Z) : f ∈ I P → (Two.x L).pair (α.move τ (Two.y L)) f ∈ I (P.shift τ)
  adj_mem {P f} : f ∈ I P → (Two.y L).pair (Two.x L) f ∈ I P.adj
  binomial {A B C P f g} : B.FitsInside C P → f ∈ I P → g ∈ I A → f ⫫ g → ∀ {R : Type} [NRing R] {c : Const L →ᵣ R} (x₁ x₂ y : Var c),
    x₁.pair y f * x₂.pair y g ∈ hull c (RIdeal.push (x₁.pair x₂) (I B) ⊔ RIdeal.push (x₂.pair y) (I (A + C)))
  diagonal {P f} : 0 < P 1 → f ∈ I P → (Var.id L).pair (.id L) f = 0
  values (a : Entire L) {ε} : 0 < ε → ∃ P, 0 < P 1 ∧ ∃ f ∈ I P, Small (Two.base L) ε (Two.x L a - Two.y L a - f)

def Joint (ρ : Entire L → B⟦X⟧) (y : Entire L → B) (χ : Act (Two L) B⟦X⟧) : Prop :=
  ∃ z : Frame, ∀ a, a ⫫ z → χ (Two.x L a) = ρ a ∧ χ (Two.y L a) = .C (y a)

def Over (c : Const L → B) (ρ : Act (Entire L) B) : Prop := ∀ q, q ⫫ ρ → ρ ((entire L).ofConst q) = c q

variable (L) in
structure Line where
  act : Act (Entire L) (Const L)⟦X⟧
  [unital : act.Unital]
  const : Over PowerSeries.C act
  unit : ℝ
  unit_pos : 0 < unit
  finite {a : Entire L} {ε} : IsUnit (a : L) → a ⫫ act → 0 < ε → ∃ b : Entire L, b ⫫ act ∧ ‖(a : L) - b‖ < ε ∧ SRk ⊤ (img (act b)) ≠ ∞

attribute [instance] Line.unital

structure Chart {α : Translations L Z} (Γ : Ideals α) (κ : Measure Z) (Ω : Set (RankType (Entire L))) extends Line L where
  jets {E : Type} [OpField E] (c : Const L →ₒ E) {y : Act (Entire L) E} {χ} : Over c y → y ⫫ act → y.spectrum.support ⊆ Ω →
    Joint (fun a => c.toNHom.series (act a)) y χ → ∀ P, .ofReal unit * SRk ⊤ (RIdeal.push χ (Γ.I P)) = .ofReal P.mass
  equation (P : Profile Z) {ε} : 0 < ε → ∃ f ∈ Γ.I P, ∀ {E : Type} [OpField E] (c : Const L →ₒ E) {y : Act (Entire L) E} {χ}, Over c y → y ⫫ act →
    y.spectrum.support ⊆ Ω → Joint (fun a => c.toNHom.series (act a)) y χ →
      ∀ g : 𝔖, g • f ⫫ χ → .ofReal unit * SRk ⊤ (img (χ (g • f))) ≤ .ofReal (P.mass + ε)
  crossing {P : Profile Z} : 1 ∉ tsupport P → α.periodic (tsupport P) ⊆ Ω →
    .ofReal unit * SRk ⊤ (RIdeal.push act (RIdeal.push ((Var.id L).pair (.id L)) (Γ.I P))) = ∫⁻ σ, .ofReal (P σ) ∂κ

structure IsClasses (C : Set Z) : Prop where
  compact : IsCompact C
  one : 1 ∉ C
  conj (σ : Z) {θ} : θ ∈ C → σ * θ * σ⁻¹ ∈ C

end Global

structure GlobalCurve (α : Translations L Z) (κ : Measure Z) extends Global.Ideals α where
  null : κ {1} = 0
  radon {C} : IsCompact C → 1 ∉ C → κ C < ⊤
  chart {C} : Global.IsClasses C → Nonempty (Global.Chart toIdeals κ (α.periodic C))

end QuaternionForms
