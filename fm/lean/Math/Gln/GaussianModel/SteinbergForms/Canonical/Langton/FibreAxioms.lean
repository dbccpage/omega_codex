import Gln.GaussianModel.SteinbergForms.Canonical.Langton.Defs
import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.MarkovInequality
import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.Defs

noncomputable section
namespace SteinbergForms.Canonical.Langton
open CategoryTheory Round Cx Finset Matrix
open Lifting (Nets)
open Lifting.Koszul (Face wedge)

variable {σ α β : Type} [Fintype α] [Fintype β] {𝔅 𝔉 : Bundles σ} {n : ℕ}

variable (𝔅 𝔉) in
structure Embedding where
  φ : 𝔅.R →+* 𝔉.R
  line : 𝔅.Line →* 𝔉.Line
  map_smul (g : Move) (x) : φ (g • x) = g • φ x
  line_smul (g : Move) (L) : line (g • L) = g • line L
  width (L) : 𝔉.width (line L) = 𝔅.width L
  mem {L L' x} : x ∈ 𝔅.Hom L L' → φ x ∈ 𝔉.Hom (line L) (line L')

namespace Embedding
variable (e : Embedding 𝔅 𝔉) {F G : Cx 𝔅}

theorem when {p L L' x} (h : x ∈ 𝔅.When p L L') : e.φ x ∈ 𝔉.When p (e.line L) (e.line L') := ⟨e.mem h.1, fun n => h.2 fun z => by simp [z] at n⟩

abbrev obj (F : Cx 𝔅) : Cx 𝔉 := ⟨F.ι, (e.line <| F.line ·), F.deg, F.d.map e.φ, fun i => by simpa using e.mem (F.one_mem i), fun i j => e.when (F.d_mem i j),
  by simp [← Matrix.map_mul]⟩

def map (f : F ⟶ G) : e.obj F ⟶ e.obj G := hom ((mat f).map e.φ) (fun i j => e.when (mat_maps f i j)) (by simp only [← Matrix.map_mul, d_mat])
@[simp] theorem mat_map (f : F ⟶ G) : mat (e.map f) = (mat f).map e.φ := rfl

end Embedding

variable (𝔉) in
open Classical in
abbrev cells (w : α → σ → ℝ) : Cx 𝔉 := ⟨α, (𝔉.O <| w ·), fun _ => 0, 0, fun _ => (𝔉.O _).2, fun _ _ => zero_mem _, by simp⟩

open Classical in
def arrow (v : α → σ → ℝ) (w : β → σ → ℝ) (x : α → β → 𝔉.R) : cells 𝔉 v ⟶ cells 𝔉 w :=
  if h : ∀ i j, x i j ∈ 𝔉.Hom (𝔉.O (v i)) (𝔉.O (w j)) then hom (.of fun j i => x i j) (fun j i => ⟨h i j, fun _ => rfl⟩) (by simp) else 0

theorem mat_arrow {v : α → σ → ℝ} {w : β → σ → ℝ} {x : α → β → 𝔉.R} (h : ∀ i j, x i j ∈ 𝔉.Hom (𝔉.O (v i)) (𝔉.O (w j))) (i j) : mat (arrow v w x) j i = x i j := by
  rw [arrow, dite_eq_left h]; rfl

abbrev arrow₁ (v w : σ → ℝ) (x : 𝔉.R) := arrow (fun _ : Unit => v) (fun _ : Unit => w) fun _ _ => x

def IsForm (u : σ → ℝ) (x : 𝔉.R) : Prop := ∀ v w, v + u = w → x ∈ 𝔉.Hom (𝔉.O v) (𝔉.O w)

variable (𝔉 n) in
abbrev faces (w u : σ → ℝ) (j : ℕ) := cells 𝔉 fun _ : Face n j => w + j • u

def koszul (y : Fin n → 𝔉.R) (w u j) : faces 𝔉 n w u j ⟶ faces 𝔉 n w u (j + 1) := arrow _ _ fun I K => ∑ i, wedge i j I K • y i

structure IsNet (L : Theory 𝔉) (u : σ → ℝ) (y : Fin n → 𝔉.R) : Prop where
  form (i) : IsForm u (y i)
  comm (i k) : Commute (y i) (y k)
  exact (w) : 1 ≤ w → ∑ j ∈ range (n + 1), L.h (faces 𝔉 n w u j) ≤ 2 * ∑ j ∈ range (n + 1), L.ρ (koszul y w u j)

structure Scale where
  swap : Equiv.Perm (Fin 2)
  step : Fin 2 → ℝ
  pos (s) : 0 < step s

@[simps] def Scale.d (c : Scale) : (Fin 2 → ℕ) →+ Fin 2 → ℝ := ⟨⟨fun a s => a (c.swap s) * c.step s, by ext; simp⟩, fun _ _ => by ext; simp [add_mul]⟩

structure Graded {B J : Type} [Ring B] [Algebra ℚ B] (D : Lifting.Degrees B J) (R : Type) [Ring R] where
  toFun : B → R
  one : toFun 1 = 1
  add {a b s t} : s ∈ D.hom a b → t ∈ D.hom a b → toFun (s + t) = toFun s + toFun t
  mul {a b c s t} : s ∈ D.hom b c → t ∈ D.hom a b → toFun (s * t) = toFun s * toFun t

instance {B J R : Type} [Ring B] [Algebra ℚ B] [Ring R] {D : Lifting.Degrees B J} : CoeFun (Graded D R) fun _ => B → R := ⟨Graded.toFun⟩

section
variable {B J R : Type} [Ring B] [Algebra ℚ B] [Ring R] {D : Lifting.Degrees B J} (χ : Graded D R)

theorem Graded.sum {a b} {x : α → B} (h : ∀ i, x i ∈ D.hom a b) (k : α → ℤ) : χ (∑ i, k i • x i) = ∑ i, k i • χ (x i) := by
  have := map_sum (AddMonoidHom.mk' (fun s : D.hom a b => χ s) fun s t => χ.add s.2 t.2) (fun i => k i • ⟨_, h i⟩) univ
  simp only [map_zsmul] at this; simpa [-zsmul_eq_mul, -map_sum] using this

@[simp] theorem Graded.zero [o : Nonempty J] : χ 0 = 0 := by simpa using χ.add (zero_mem (D.hom o.some o.some)) (zero_mem _)

end

abbrev lines {B J : Type} [Ring B] [Algebra ℚ B] {D : Lifting.Degrees B J} (χ : Graded D 𝔉.R) (d : J → σ → ℝ) (h : ∀ {a b s}, s ∈ D.hom a b → χ s ∈ 𝔉.Hom (𝔉.O (d a)) (𝔉.O (d b))) :
    D.Mod (Cx 𝔉) :=
  haveI e {a b s} (m : s ∈ D.hom a b) (i j) : mat (arrow₁ (d a) (d b) (χ s)) j i = χ s := mat_arrow (fun _ _ => h m) i j
  { obj a := cells _ fun _ : Unit => d a
    act a b s := arrow₁ _ _ (χ s)
    act_one a := by ext; rw [e (D.one_mem a)]; simp [χ.one]
    act_add p q := by ext; rw [e (add_mem p q)]; simp [e p, e q, χ.add p q]
    act_mul p q := by ext; rw [e (D.mul_mem p q)]; simp [Matrix.mul_apply, e p, e q, χ.mul p q] }

structure Fibre {𝔅 : Bundles (Fin 2)} (K : Theory 𝔅) {r} (S : Sides 𝔅 r) (n V : ℕ) (c : Scale) (ν : Nets.Sides Unit (Fin 2)) where
  𝔉 : Bundles (Fin 2)
  [algebra : Algebra ℚ 𝔉.R]
  smul_mem {L L' x} (q : ℚ) : x ∈ 𝔉.Hom L L' → q • x ∈ 𝔉.Hom L L'
  scalar : 𝔉.width.Injective
  L : Theory 𝔉
  dim : ∃ N, L.Dim N
  emb : Embedding 𝔅 𝔉
  ρ_eq {F G : Cx 𝔅} (f : F ⟶ G) : L.ρ (emb.map f) = K.ρ f
  nef {j w} : j ≠ 0 → (∀ s, 0 ≤ w s) → (L.twist j w).h 𝔉.unit ≤ 0
  exists_net (s) : ∀ t > 0, ∃ y : Fin n → 𝔉.R, IsNet L (Pi.single s t) y
  A : Nets (Fin 2) n
  parts : A.Parts
  α : Nets.Functional (fun _ => parts) ν V
  ψ : Graded A.degrees 𝔉.R
  form {a s} : s ∈ A.sec a → IsForm (c.d a) (ψ s)
  nil : ∃ k : ℕ, ψ (parts.ϖ ^ k) = ψ 0
  net (k) : IsNet L (c.d (Pi.single k 1)) fun i => ψ (A.x k i)
  ideal : Bool → (Fin 2 → ℕ) → AddSubgroup 𝔉.R
  ideal_mem {p d s} : s ∈ ideal p d → IsForm (c.d d) s
  side (p) {C : RamanujanBound.LenCat ℚ} (Φ : Cx 𝔉 ⥤ C) [Φ.Additive] (h) {e} : letI M : A.Mod C := (lines ψ c.d h).map Φ; M.Torsion parts.ϖ →
    (∀ a d, a + d ∈ Nets.window _ V → ∀ s ∈ ideal p d, RamanujanBound.rank (Φ.map (arrow₁ (c.d a) (c.d (a + d)) s)) ≤ e) →
      |α M.ranks - ν (fun _ => p) fun a => RamanujanBound.len (M.obj a)| ≤ V * (A.defect V M + e)
  fill (p d) {f y} : y ∈ A.sec f → letI e := c.d (f + d); (∀ s, c.d d s < r / 2 ∧ e s ∈ Set.Ioc (r / 2) r) → ∀ R : ℝ, ∀ ε > 0, ∃ δ ∈ Set.Icc 0 ε, ∃ b : S.Row p,
    ∀ s ∈ ideal p d, ∃ (z : (cells 𝔉 fun (_ : Unit) s => -e s - δ) ⟶ _) (u : _ ⟶ emb.obj b.A) (v : _ ⟶ _), z ≫ arrow₁ (-e) 0 (ψ y * s) = u ≫ emb.map b.x ≫ v ∧
      ∀ j ∈ Icc (-1) 0, ∀ w : Fin 2 → ℝ, (∀ s, w s ∈ Set.Icc (e s + 1 / 2) R) → (L.twist j w).h (cone z) ≤ ε

attribute [instance] Fibre.algebra

namespace Fibre
variable {𝔅 : Bundles (Fin 2)} {K : Theory 𝔅} {r : ℝ} {S : Sides 𝔅 r} {V : ℕ} {c : Scale} {ν : Nets.Sides Unit (Fin 2)} (Y : Fibre K S n V c ν)

theorem acyclic {j w} (n : j ≠ 0) (p : ∀ s, 0 < w s) : (Y.L.twist j w).h Y.𝔉.unit ≤ 0 := Y.nef n (p · |>.le)

def block (m : Y.A.degrees.Block) := letI := m.left; letI := m.right; arrow (c.d <| m.src ·) (c.d <| m.tgt ·) fun i j => Y.ψ (m.entry i j)

def ranks (L : Theory Y.𝔉) {F G : Cx Y.𝔉} (f : F ⟶ G) (m : Y.A.degrees.Block) : ℝ := L.ρ (f ⊡ Y.block m)

end SteinbergForms.Canonical.Langton.Fibre
