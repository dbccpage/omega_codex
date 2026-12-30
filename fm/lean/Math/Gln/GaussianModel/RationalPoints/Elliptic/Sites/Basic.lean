import Gln.GaussianModel.RationalPoints.Elliptic.CoordinateFormula
import Gln.GaussianModel.RationalPoints.Scalars.Maps

noncomputable section
namespace GaussianFoundations.Points
open Lin.Sub Variety
variable {k : Type} [Field k] {ι κ α σ X Y Z : Type} [Finite ι] [Finite κ] [Finite α] [Variety k X] [Variety k Y] [Variety k Z]
  {L L' : Lin} [Module k L.M] [Linear k L] [Module k L'.M] [Linear k L'] {E E' G : X → Submodule k (ι → k)} {F : X → Submodule k (κ → k)}

variable (X L) in
structure LPoint where
  base : L.Sub Unit
  pull {ι : Type} [Finite ι] (E : X → Submodule k (ι → k)) : L.Sub ι
  junk {ι : Type} [Finite ι] {E : X → Submodule k (ι → k)} : ¬Subbundle E → pull E = ⊥
  top {ι : Type} [Finite ι] : pull (fun _ => ⊤) = base.pow ι
  inter {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) {E G : X → Submodule k (ι → k)} {F} : Subbundle E → Subbundle F → Subbundle G →
    (∀ p v, v ∈ G p ↔ v ∈ E p ∧ act f v ∈ F p) → pull G = pull E ⊓ (pull F).scalarComap f
  image {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) {E : X → Submodule k (ι → k)} {F} : Subbundle E → Subbundle F →
    (∀ p, (E p).map (actₗ k f) = F p) → pull F = (pull E).scalarMap₂ f

variable (k σ ι) in
structure Formula where
  (α β : Type)
  [finite₁ : Finite α]
  [finite₂ : Finite β]
  j : β → σ
  g : Matrix (β × Fin 4) α k
  f : Matrix ι α k

attribute [instance] Formula.finite₁ Formula.finite₂

namespace Formula
variable (Φ : Formula k ι σ) (W : L.Sub Unit) (A : σ → L.Sub (Fin 4))

def eval : L.Sub ι := (W.pow Φ.α ⊓ (pi fun b => A (Φ.j b)).scalarComap Φ.g).scalarMap₂ Φ.f

@[simp] theorem hom_eval (φ : Hom L L') [φ.KeepsScalars k] : φ (Φ.eval W A) = Φ.eval (φ W) fun j => φ (A j) := by simp [eval]

variable {W A} {K : Class L}

theorem mem [K.HasScalars k] (b : K W) (h : ∀ j, K (A j)) : K (Φ.eval W A) := by unfold eval; in_class

theorem pHom_eval (φ : PHom K L') [s : φ.KeepsScalars k] (b : K W) (h : ∀ j, K (A j)) : φ (Φ.eval W A) = Φ.eval (φ W) fun j => φ (A j) := by
  have := s.hasScalars
  simp (disch := (intros; in_class)) [eval]

end Formula

namespace LPoint

instance : CoeFun (LPoint X L) fun _ => ∀ {ι : Type} [Finite ι], (X → Submodule k (ι → k)) → L.Sub ι := ⟨fun P => @pull _ _ _ _ _ _ _ P⟩
attribute [simp] top
variable (P : LPoint X L)

class Full : Prop where
  base : P.base = ⊤

@[simp] theorem base_eq_top [P.Full] : P.base = ⊤ := Full.base

abbrev lines (j : Idx X) : L.Sub (Fin 4) := P fun p => line (proj p j)

structure In (K : Class L) : Prop where
  base : K P.base
  lines (j) : K (P.lines j)

theorem In.mono {P : LPoint X L} {K K' : Class L} (h : P.In K) (l : K ≤ K') : P.In K' := ⟨l h.base, fun j => l (h.lines j)⟩

theorem base_eq : P.base = P fun _ => ⊤ := by ext; simp [Unique.forall_iff]

@[ext] theorem ext {P Q : LPoint X L} (h : ∀ (ι : Type) [Finite ι] (E : X → Submodule k (ι → k)), Subbundle E → P E = Q E) : P = Q := by
  have e : @P.pull = @Q.pull := by
    funext ι _ E
    by_cases b : Subbundle E
    exacts [h ι E b, by rw [P.junk b, Q.junk b]]
  have b : P.base = Q.base := by rw [base_eq, base_eq, e]
  cases P; cases Q; congr

theorem le_scalarComap (f : Matrix κ ι k) (h : Subbundle E) (h' : Subbundle F) (l : ∀ p, ∀ v ∈ E p, act f v ∈ F p) : P E ≤ (P F).scalarComap f :=
  (P.inter f h h' h (by simpa)).trans_le inf_le_right

variable [Ground k]

@[simp] theorem bot : P (fun _ => (⊥ : Submodule k (ι → k))) = ⊥ := by
  simpa using P.image (0 : Matrix ι ι k) (.const ⊥) (.const ⊥) (by simp)

def toV : VPoint X L.M where
  base := (P.base.toSubmodule k).comap (.pi fun _ => .id)
  pull E := (P E).toSubmodule k
  junk h := by ext; simp [P.junk h]
  mem_top := by simp; tauto
  bot := by intros; ext; simp
  maps f _ _ h h' l _ m := P.le_scalarComap f h h' l m
  inter f _ _ _ h h' b e _ m m' := (P.inter f h h' b e).ge ⟨m, m'⟩
  onto f _ _ h h' e _ m := (P.image f h h' e).le m

@[simp] theorem mem_toV {x} : x ∈ P.toV E ↔ x ∈ P E := .rfl
@[simp] theorem mem_toV_base {v} : v ∈ P.toV.base ↔ (fun _ => v) ∈ P.base := .rfl

theorem toV_injective : Function.Injective fun P : LPoint X L => P.toV := fun P Q h => ext fun _ _ E _ => by ext; simp only [← mem_toV, h]

theorem mono (h : Subbundle E) (h' : Subbundle E') (l : ∀ p, E p ≤ E' p) : P E ≤ P E' := P.toV.mono h h' l
theorem le_base : P E ≤ P.base.pow ι := fun _ m => mem_pow.2 (P.toV.mem_base m)

theorem comap_eq (f : Matrix κ ι k) (h : Subbundle F) (b : Subbundle G) (e : ∀ p v, v ∈ G p ↔ act f v ∈ F p) :
    P G = P.base.pow ι ⊓ (P F).scalarComap f := by simpa using P.inter f (.const ⊤) h b (by simpa)

theorem ker_eq (f : Matrix κ ι k) (h : Subbundle E) (b : Subbundle G) (e : ∀ p v, v ∈ G p ↔ v ∈ E p ∧ act f v = 0) : P G = P E ⊓ scalarKer f := by
  simpa using P.inter f h (.const ⊥) b (by simpa)

theorem inf_eq (h : Subbundle E) (h' : Subbundle E') (b : Subbundle fun p => E p ⊓ E' p) : P (fun p => E p ⊓ E' p) = P E ⊓ P E' :=
  Lin.Sub.ext (SetLike.ext_iff.1 (P.toV.inf_eq h h' b) :)

theorem sup_eq (h : Subbundle E) (h' : Subbundle E') (b : Subbundle fun p => E p ⊔ E' p) : P (fun p => E p ⊔ E' p) = P E ⊔ P E' := by
  ext x; rw [← mem_toV, P.toV.sup_eq h h' b, Submodule.mem_sup, mem_sup]; rfl

theorem apply_submoduleDirectSum_eq_prod (h : Subbundle E) (h' : Subbundle F) : P (fun p => submoduleDirectSum (E p) (F p)) = (P E).prod (P F) := by
  ext x; rw [← mem_toV, P.toV.apply_submoduleDirectSum h h']; simp

theorem apply_dpi_eq_pi {E : α → X → Submodule k (ι → k)} (h : ∀ a, Subbundle (E a)) : P (fun p => familySum₂ (E · p)) = pi fun a => P (E a) := by
  ext x; rw [← mem_toV, P.toV.apply_dpi h]; simp

theorem tensor_eq (h : Subbundle E) (h' : Subbundle F) : P (fun p => tensor (E p) (F p)) = (P E).tens (P F) := by
  rw [P.inter ((Mat.pull Prod.swap).toK k) (.subbundle_familySum fun _ : ι => h') (.subbundle_familySum fun _ : κ => h) (h.tensor h') (by simp [and_comm]),
    P.apply_dpi_eq_pi fun _ => h', P.apply_dpi_eq_pi fun _ => h]
  ext; simp [and_comm]

open Classical in
def mk' (W : L.Sub Unit) (R : ∀ {ι : Type} [Finite ι], (X → Submodule k (ι → k)) → L.Sub ι) (top : ∀ (ι : Type) [Finite ι], R (fun _ => ⊤) = W.pow ι)
    (inter : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) {E G : X → Submodule k (ι → k)} {F}, Subbundle E → Subbundle F → Subbundle G →
      (∀ p v, v ∈ G p ↔ v ∈ E p ∧ act f v ∈ F p) → R G = R E ⊓ (R F).scalarComap f)
    (image : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) {E : X → Submodule k (ι → k)} {F}, Subbundle E → Subbundle F →
      (∀ p, (E p).map (actₗ k f) = F p) → R F = (R E).scalarMap₂ f) : LPoint X L where
  base := W
  pull E := if Subbundle E then R E else ⊥
  junk h := by simp [h]
  top := by simp [top]
  inter f E G F h h' b e := by simpa only [h, h', b, ite_true] using inter f h h' b e
  image f E F h h' e := by simpa only [h, h', ite_true] using image f h h' e

@[simp] theorem mk'_apply {W : L.Sub Unit} {R : ∀ {ι : Type} [Finite ι], (X → Submodule k (ι → k)) → L.Sub ι} {a b c} (h : Subbundle E) :
    mk' W @R a @b @c E = R E := ite_eq_left h

def map (φ : X → Y) (m : Morphism φ := by fun_prop) : LPoint Y L :=
  mk' P.base (fun E => P fun p => E (φ p)) (by simp) (fun f _ _ _ h h' b e => P.inter f (m.pull h) (m.pull h') (m.pull b) fun _ => e _)
    fun f _ _ h h' e => P.image f (m.pull h) (m.pull h') fun _ => e _

@[simp] theorem map_apply {φ : X → Y} (m : Morphism φ) {E : Y → Submodule k (ι → k)} (h : Subbundle E) : P.map φ m E = P fun p => E (φ p) := ite_eq_left h
@[simp] theorem map_base {φ : X → Y} (m : Morphism φ) : (P.map φ).base = P.base := rfl
instance [P.Full] {φ : X → Y} (m : Morphism φ) : (P.map φ).Full := ⟨P.base_eq_top⟩
@[simp] theorem map_id : P.map (fun p => p) = P := ext fun _ _ _ h => P.map_apply _ h
@[simp] theorem map_map {φ : X → Y} {ψ : Y → Z} (m : Morphism φ) (m' : Morphism ψ) : (P.map φ).map ψ = P.map fun p => ψ (φ p) :=
  ext fun _ _ _ h => by rw [map_apply _ _ h, map_apply _ _ h, map_apply _ _ (m'.pull h)]
@[simp] theorem toV_map {φ : X → Y} (m : Morphism φ) : (P.map φ).toV = P.toV.map φ := VPoint.ext fun _ _ _ h => by ext; simp [h]

theorem _root_.GaussianFoundations.Points.Subbundle.lineOf (j : Idx X) : Subbundle fun p : X => line (proj p j) := (Morphism.proj j).pull .line
theorem map_lines {φ : X → Y} (m : Morphism φ) (j) : (P.map φ).lines j = P fun p => line (proj (φ p) j) := P.map_apply m (.lineOf j)

end LPoint

variable [Ground k]

theorem exists_formula (E : X → Submodule k (ι → k)) : ∃ Φ : Formula k ι (Idx X), ∀ (L : Lin) [Module k L.M] [Linear k L] (P : VPoint X L.M) W A,
    (∀ v, v ∈ P.base ↔ (fun _ => v) ∈ W) → (∀ j x, x ∈ P (fun p => line (proj p j)) ↔ x ∈ A j) → ∀ x, x ∈ P E ↔ x ∈ Φ.eval (L := L) W A := by
  by_cases h : Subbundle E
  · obtain ⟨α, β, _, _, j, g, f, e⟩ := h.exists_formula
    exact ⟨⟨α, β, j, g, f⟩, fun L _ _ P W A b l x => by rw [e]; simp [Formula.eval, b, l]⟩
  · exact ⟨⟨Empty, Empty, Empty.elim, 0, 0⟩, fun L _ _ P W A _ _ x => by simp only [P.junk h, Formula.eval, scalarMap_zero]; simp⟩

def formula (E : X → Submodule k (ι → k)) : Formula k ι (Idx X) := (exists_formula E).choose

namespace LPoint
variable (P : LPoint X L) {K : Class L}

theorem eq_eval (E : X → Submodule k (ι → k)) : P E = (formula E).eval P.base P.lines :=
  Lin.Sub.ext ((exists_formula E).choose_spec L P.toV _ _ (fun _ => .rfl) fun _ _ => .rfl)

theorem ext_line {P Q : LPoint X L} (b : P.base = Q.base) (h : ∀ j, P.lines j = Q.lines j) : P = Q :=
  ext fun _ _ E _ => by rw [P.eq_eval, Q.eq_eval, b, funext h]

theorem exists_toV (P : VPoint X L.M) (W : L.Sub Unit) (b : ∀ v, v ∈ P.base ↔ (fun _ => v) ∈ W)
    (l : ∀ j, ∃ A : L.Sub (Fin 4), ∀ x, x ∈ P (fun p => line (proj p j)) ↔ x ∈ A) : ∃ Q : LPoint X L, Q.base = W ∧ Q.toV = P := by
  choose A l using l
  have e {ι : Type} [Finite ι] (E : X → Submodule k (ι → k)) x : x ∈ (formula E).eval W A ↔ x ∈ P E := ((exists_formula E).choose_spec L P W A b l x).symm
  refine ⟨⟨W, fun E => (formula E).eval W A, fun h => ?_, ?_, fun f _ _ _ h h' b r => ?_, fun f _ _ h h' r => ?_⟩, rfl,
    VPoint.ext fun _ _ E _ => SetLike.ext (e E)⟩
  · ext; simp [e, P.junk h]
  · intros; ext; simp [e, b]
  · ext; simp [e, P.mem_inter f h h' b r]
  · ext; simp [e, P.image_eq f h h' r]

variable {P}

theorem In.mem [K.HasScalars k] (h : P.In K) (E : X → Submodule k (ι → k)) : K (P E) := P.eq_eval E ▸ Formula.mem _ h.base h.lines
theorem In.map [K.HasScalars k] (h : P.In K) {φ : X → Y} (m : Morphism φ) : (P.map φ).In K := ⟨h.base, fun j => P.map_lines m j ▸ h.mem _⟩

variable (P)

def push (φ : PHom K L') [s : φ.KeepsScalars k] (h : P.In K) : LPoint X L' :=
  have := s.hasScalars
  { base := φ P.base
    pull E := φ (P E)
    junk b := by simp [P.junk b]
    top := by simp [h.base]
    inter f _ _ _ a b c e := by rw [P.inter f a b c e, φ.map_inf (h.mem _) (K.kcomap (h.mem _)), φ.map_kcomap _ (h.mem _)]
    image f _ _ a b e := by rw [P.image f a b e, φ.map_scalarMap_of_class _ (h.mem _)] }

@[simp] theorem push_apply (φ : PHom K L') [φ.KeepsScalars k] (h : P.In K) : P.push φ h E = φ (P E) := rfl
@[simp] theorem push_base (φ : PHom K L') [φ.KeepsScalars k] (h : P.In K) : (P.push φ h).base = φ P.base := rfl
instance [P.Full] (φ : PHom K L') [φ.KeepsScalars k] (h : P.In K) : (P.push φ h).Full := ⟨by simp⟩

def hom (φ : Hom L L') [φ.KeepsScalars k] : LPoint X L' := P.push (φ.toPHom ⊤) ⟨trivial, fun _ => trivial⟩

@[simp] theorem hom_apply (φ : Hom L L') [φ.KeepsScalars k] : P.hom φ E = φ (P E) := rfl
@[simp] theorem hom_base (φ : Hom L L') [φ.KeepsScalars k] : (P.hom φ).base = φ P.base := rfl
instance [P.Full] (φ : Hom L L') [φ.KeepsScalars k] : (P.hom φ).Full := ⟨by simp⟩
theorem hom_map (φ : Hom L L') [φ.KeepsScalars k] {ψ : X → Y} (m : Morphism ψ) : (P.map ψ).hom φ = (P.hom φ).map ψ := ext fun _ _ _ h => by simp [h]

end LPoint
end GaussianFoundations.Points
