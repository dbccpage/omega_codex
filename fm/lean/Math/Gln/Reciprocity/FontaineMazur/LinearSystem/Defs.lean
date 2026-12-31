import Gln.Reciprocity.FontaineMazur.LinearSystem.LocalPermutations
import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Dimension

noncomputable section

open MetricLattice ValuedModule

namespace FontaineMazurTheory

variable {Λ : DepthSpace} {ι κ : Type} [Fintype ι] [Fintype κ]

section

variable {M : ValuedModule ℚ}

def onFst (κ : Type) [Fintype κ] (T : M.Sub ι) : M.Sub (ι × κ) :=
  Sub.pi ((Equiv.sigmaEquivProd κ ι).trans (Equiv.prodComm κ ι)) fun _ => T

def onSnd (ι : Type) [Fintype ι] (Z : M.Sub κ) : M.Sub (ι × κ) := Sub.pi (Equiv.sigmaEquivProd ι κ) fun _ => Z

@[simp] theorem mem_onFst {T : M.Sub ι} {x} : x ∈ onFst κ T ↔ ∀ k, (fun i => x (i, k)) ∈ T := Sub.mem_pi

@[simp] theorem mem_onSnd {Z : M.Sub κ} {x} : x ∈ onSnd ι Z ↔ ∀ i, (fun k => x (i, k)) ∈ Z := Sub.mem_pi

end

def prodTwist (δ : ι → Λ) (γ : κ → Λ) (p : ι × κ) : Λ := δ p.1 + γ p.2

def RespectsTwists (t : Matrix κ ι ℚ) (δ : ι → Λ) (γ : κ → Λ) : Prop := ∀ k i, t k i ≠ 0 → δ i ≤ γ k

structure System (Λ : DepthSpace) extends RankModule ℚ where
  FinDeg : ∀ {ι : Type} [Fintype ι], toValuedModule.Sub ι → Prop
  deg : ∀ {ι : Type} [Fintype ι], (ι → Λ) → toValuedModule.Sub ι → ℝ
  act : Move → toValuedModule.Hom toValuedModule
  laws : ∀ (ι : Type) [Fintype ι], Move.Laws fun m (S : toValuedModule.Sub ι) => (act m).app S
  finDeg_closed : SubspaceFamily.IsClosedUnderMatrices (M := toRankModule) fun _ _ => {S | FinDeg S}
  finDeg_top : FinDeg (⊤ : toRankModule.Sub Unit)
  finDeg_act : ∀ {ι : Type} [Fintype ι] (m) {S : toValuedModule.Sub ι}, FinDeg S → FinDeg ((act m).app S)
  deg_act : ∀ {ι : Type} [Fintype ι] (m) (δ : ι → Λ) {S}, FinDeg S → deg δ ((act m).app S) = deg δ S
  deg_bot : ∀ {ι : Type} [Fintype ι] (δ : ι → Λ), deg δ (⊥ : toRankModule.Sub ι) = 0
  deg_add_const : ∀ {ι : Type} [Fintype ι] (δ : ι → Λ) (c : Λ) {S}, FinDeg S →
    deg (fun i => δ i + c) S = deg δ S + size c * ValuedLattice.val S
  deg_add_le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {t : Matrix κ ι ℚ} {δ γ}, RespectsTwists t δ γ →
    ∀ {A B}, FinDeg A → FinDeg B → deg δ A + deg γ B ≤ deg δ (A.infComap t B) + deg γ (A.mapSup t B)
  deg_unit_nonpos : ∀ {S : toValuedModule.Sub Unit}, FinDeg S → deg 0 S ≤ 0

namespace System

variable (M N : System Λ)

abbrev even (T : M.Sub ι) : M.Sub ι := (M.act (.rename IndexRelabelling.even)).app T

abbrev odd (T : M.Sub ι) : M.Sub ι := (M.act (.rename IndexRelabelling.odd)).app T

def left (κ : Type) [Fintype κ] (T : M.Sub ι) : M.Sub (ι × κ) := onFst κ (M.even T)

def right (ι : Type) [Fintype ι] (Z : M.Sub κ) : M.Sub (ι × κ) := onSnd ι (M.odd Z)

def between (T' T : M.Sub ι) (Z : M.Sub κ) : M.Sub (ι × κ) := M.left κ T' ⊔ M.left κ T ⊓ M.right ι Z

def degOn (δ : ι → Λ) (γ : κ → Λ) (T' T : M.Sub ι) (Z : M.Sub κ) : ℝ :=
  M.deg (prodTwist δ γ) (M.between T' T Z) - M.deg (prodTwist δ γ) (M.left κ T') -
    val Z * (M.deg δ T - M.deg δ T')

def Independent (Z : M.Sub κ) : Prop :=
  ∀ ⦃ι : Type⦄ [Fintype ι] ⦃T : M.Sub ι⦄, M.FinDeg T → val (M.left κ T ⊓ M.right ι Z) = val T * val Z

def DegMultiplies (γ : κ → Λ) (Z : M.Sub κ) : Prop :=
  ∀ ⦃ι : Type⦄ [Fintype ι] (δ : ι → Λ) ⦃T' T : M.Sub ι⦄, M.FinDeg T' → M.FinDeg T → T' ≤ T →
    M.degOn δ γ T' T Z = (val T - val T') * M.deg γ Z

def IsNeutral : Prop := M.deg 0 (⊤ : M.Sub Unit) = 0

def IsComplete : Prop := ∀ (ι : Type) [Fintype ι] (c : ℝ), IsClosed {S : M.Sub ι | M.FinDeg S ∧ c ≤ M.deg 0 S}

def IsSmall : Prop := ∀ (ι : Type) [Fintype ι], Small.{0} {S : M.Sub ι // M.FinDeg S}

def DimsMultiply : Prop := ∀ ⦃κ : Type⦄ [Fintype κ] (Z : M.Sub κ), M.Independent Z

def VolumesMultiplicative : Prop :=
  ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ] (δ : ι → Λ) (γ : κ → Λ) ⦃T' T : M.Sub ι⦄ ⦃Z : M.Sub κ⦄,
    M.FinDeg T' → M.FinDeg T → T' ≤ T → M.FinDeg Z →
    M.degOn δ γ T' T Z - M.degOn 0 0 T' T Z = (val T - val T') * (M.deg γ Z - M.deg 0 Z)

structure IsMultiplicative : Prop where
  isNeutral : M.IsNeutral
  independent : ∀ {κ : Type} [Fintype κ] {Z : M.Sub κ}, M.FinDeg Z → M.Independent Z
  degMultiplies : ∀ {κ : Type} [Fintype κ] (γ : κ → Λ) {Z : M.Sub κ}, M.FinDeg Z → M.DegMultiplies γ Z

def spread (T : ι → M.Sub Unit) (S : M.Sub Unit) : M.Sub ι := S.mapSup (.of fun _ _ => 1) (Sub.box T)

def TwistsMeet : Prop := ∀ δ : Bool → Λ,
  M.deg δ (M.spread (fun _ => ⊥) ⊤) - M.deg 0 (M.spread (fun _ : Bool => ⊥) ⊤) ≤ size (δ true ⊓ δ false)

def HasConstants : Prop := ∀ n : ℕ, 0 < n →
  ∃ c : BoundedLatticeHom (Submodule ℚ (Fin n → ℚ)) (M.Sub Unit),
    ∀ V, val (c V) = (Module.finrank ℚ V : ℝ) / n ∧ M.FinDeg (c V) ∧ 0 ≤ M.deg 0 (c V)

structure ExcessLE (δ : ι → Λ) (T' T : M.Sub ι) (a h : ℝ) : Prop where
  finDeg_left : M.FinDeg T'
  finDeg_right : M.FinDeg T
  le : T' ≤ T
  bound : ∀ ⦃U⦄, M.FinDeg U → T' ≤ U → U ≤ T → M.deg δ U - M.deg δ T' - a * (val U - val T') ≤ h

structure IsPerfect : Prop extends M.IsMultiplicative where
  isComplete : M.IsComplete
  excessLE : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {δ : ι → Λ} {γ : κ → Λ} {T' T S' S a b h k},
    M.ExcessLE δ T' T a h → M.ExcessLE γ S' S b k →
    M.ExcessLE (prodTwist δ γ) (M.left κ T' ⊓ M.right ι S ⊔ M.left κ T ⊓ M.right ι S')
      (M.left κ T ⊓ M.right ι S) (a + b) ((val S - val S') * h + (val T - val T') * k)

structure Map extends M.toValuedModule.Hom N.toValuedModule where
  app_act : ∀ {ι : Type} [Fintype ι] (m) (S : M.Sub ι), app ((M.act m).app S) = (N.act m).app (app S)
  finDeg : ∀ {ι : Type} [Fintype ι] {S : M.Sub ι}, M.FinDeg S → N.FinDeg (app S)
  le_deg : ∀ {ι : Type} [Fintype ι] {S : M.Sub ι}, M.FinDeg S → M.deg 0 S ≤ N.deg 0 (app S)
  deg_sub : ∀ {ι : Type} [Fintype ι] (δ : ι → Λ) {S : M.Sub ι}, M.FinDeg S →
    N.deg δ (app S) - N.deg 0 (app S) = M.deg δ S - M.deg 0 S

structure Subsystem where
  Mem : ∀ {ι : Type} [Fintype ι], M.Sub ι → Prop
  finDeg : ∀ {ι : Type} [Fintype ι] {S : M.Sub ι}, Mem S → M.FinDeg S
  closed : SubspaceFamily.IsClosedUnderMatrices (M := M.toRankModule) fun _ _ => {S | Mem S}
  top : Mem (⊤ : M.Sub Unit)
  act : ∀ {ι : Type} [Fintype ι] (m) {S : M.Sub ι}, Mem S → Mem ((M.act m).app S)

@[reducible] def restrict (𝒲 : M.Subsystem) : System Λ where
  toRankModule := M.toRankModule
  FinDeg := 𝒲.Mem
  deg := M.deg
  act := M.act
  laws := M.laws
  finDeg_closed := 𝒲.closed
  finDeg_top := 𝒲.top
  finDeg_act := 𝒲.act
  deg_act m δ _ h := M.deg_act m δ (𝒲.finDeg h)
  deg_bot := M.deg_bot
  deg_add_const δ c _ h := M.deg_add_const δ c (𝒲.finDeg h)
  deg_add_le h _ _ hA hB := M.deg_add_le h (𝒲.finDeg hA) (𝒲.finDeg hB)
  deg_unit_nonpos h := M.deg_unit_nonpos (𝒲.finDeg h)

structure FiniteDegreeReading (G : Ground Λ) [G.Perms] where
  sub : M.Sub Unit → G.Sub
  val_sub : ∀ {S}, M.FinDeg S → val (sub S) = val S
  sub_sup : ∀ {S T}, M.FinDeg S → M.FinDeg T → sub (S ⊔ T) = sub S ⊔ sub T
  sub_inf : ∀ {S T}, M.FinDeg S → M.FinDeg T → sub (S ⊓ T) = sub S ⊓ sub T
  sub_rename : ∀ f {S}, M.FinDeg S → sub ((M.act (.rename f)).app S) = (G.rename f).sub (sub S)
  sub_perm : ∀ g {S}, M.FinDeg S → sub ((M.act (.perm g)).app S) = (Ground.Perms.perm (G := G) g).sub (sub S)
  degGE : ∀ {S}, M.FinDeg S → (sub S).DegGE (M.deg 0 S)
  vol_eq : ∀ {ι : Type} [Fintype ι] {T : ι → M.Sub Unit} {δ : ι → Λ} (i₀ : ι) {S}, (∀ i, M.FinDeg (T i)) →
    T i₀ = ⊥ → (∀ i, δ i ≤ δ i₀) → M.FinDeg S →
    (Finset.univ.inf' ⟨i₀, Finset.mem_univ _⟩ fun i => (sub (T i)).cut (δ i₀ +ᵥ G.o) (δ i +ᵥ G.o)).vol (sub S) =
      (M.deg δ (M.spread T S) - M.deg 0 (M.spread T S)) - (M.deg δ (M.spread T ⊥) - M.deg 0 (M.spread T ⊥))

end System

end FontaineMazurTheory
