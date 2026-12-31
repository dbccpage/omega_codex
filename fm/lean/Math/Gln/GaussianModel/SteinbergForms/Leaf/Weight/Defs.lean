import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.Defs

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter
open scoped NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {n m : ℕ} [NeZero n]

structure Annulus where
  centre : Roots ℂ_[ℓ]
  depth : ℚ
  holes : Finset (Roots ℂ_[ℓ] × ℚ)
  pos : 0 < depth
  off : ∃ c > 0, ∀ y, ‖y - centre‖₊ ≤ pw depth → (∀ h ∈ holes, pw h.2 ≤ ‖y - h.1‖₊) → c ≤ ‖Roots.log y‖

def Annulus.set (A : Annulus) (μ : ℝ) : Set (Roots ℂ_[ℓ]) := {y | ‖y - A.centre‖₊ ≤ pw (A.depth + μ) ∧ ∀ h ∈ A.holes, pw (h.2 - μ) ≤ ‖y - h.1‖₊}

namespace Shtuka
variable (z : Pt n)
def wall (k : Fin 2) (l : Fin n → ℚ_[ℓ]) : ℝ≥0 := if k = 0 then z.first l else z.second l
def kernel : Fin n → Curve := Classical.epsilon z.IsDual
def side (k : Fin 2) : Roots ℂ_[ℓ] := if k = 0 then Roots.unity else z.base
def vector (k : Fin 2) : Fin n → Curve := if k = 0 then fun j => teich (Function.surjInv untilt_surjective (toC (z.period j))) else z.kernel
def form (k : Fin 2) (a : Fin n → Curve) : ℂ_[ℓ] := (z.side k).sharp (a ⬝ᵥ z.vector k)
end Shtuka

def Annulus.zone (A : Annulus) (μ : ℝ) (W : Finset (Fin 2 × (Fin n → ℚ_[ℓ]))) (c : ℝ≥0) : Set (Pt n) :=
  {z | z.base ∈ A.set μ ∧ ∀ l ∈ W, c ≤ z.wall l.1 l.2}

inductive IsTerm (U : Set (Pt n)) : (Pt n → ℂ_[ℓ]) → Prop
  | const (c) : IsTerm U fun _ => c
  | ratio {k l} (a) : (∃ c > 0, ∀ z ∈ U, c ≤ z.wall k l) → IsTerm U fun z => z.form k a / z.form k (algebraMap ℚ_[ℓ] _ ∘ l)
  | mul {f g} : IsTerm U f → IsTerm U g → IsTerm U (f * g)

inductive IsPeriod (U : Set (Pt n)) : (Pt n → ℝ≥0) → Prop
  | const (c) : IsPeriod U fun _ => c
  | first (a : Fin n → Cl) {l} : (∃ c > 0, ∀ z ∈ U, c ≤ z.first l) → IsPeriod U fun z => ‖a ⬝ᵥ z.period‖₊ / z.first l
  | second (a : Fin n → Curve) {l} : (∃ c > 0, ∀ z ∈ U, c ≤ z.second l) → IsPeriod U fun z => z.base.leg (a ⬝ᵥ z.kernel) / z.second l
  | dist (y) : IsPeriod U (‖·.base - y‖₊)
  | inv {y} : (∃ c > 0, ∀ z ∈ U, c ≤ ‖z.base - y‖₊) → IsPeriod U (‖·.base - y‖₊⁻¹)
  | mul {v w} : IsPeriod U v → IsPeriod U w → IsPeriod U (v * w)
  | sup {v w} : IsPeriod U v → IsPeriod U w → IsPeriod U (v ⊔ w)
  | rpow {w} {e : ℝ} : IsPeriod U w → 0 < e → IsPeriod U (w · ^ e)
  | congr {v w} : IsPeriod U v → U.EqOn v w → IsPeriod U w
  | sum {ι : Type} {s : Finset ι} {f : ι → Pt n → ℂ_[ℓ]} {b r : ℝ≥0} : (∀ i ∈ s, IsTerm U (f i)) → (∀ z ∈ U, z.base.blur ≤ b) → b < r →
      IsPeriod U fun z => max ‖∑ i ∈ s, f i z‖₊ (r * s.sup (‖f · z‖₊))

theorem exists_scalar (q : ℚ) : ∃ c : Cl, ‖c‖₊ = pw q := by
  obtain ⟨c, h⟩ := IsAlgClosed.exists_pow_nat_eq ((ℓ : Cl) ^ q.num) q.pos
  refine ⟨c, (pow_left_inj₀ zero_le zero_le q.den_nz).1 ?_⟩
  rw [← nnnorm_pow, h, negPower_pow, show (q * q.den : ℝ) = q.num from mod_cast q.mul_den_eq_num]; simp [pw]

def scalar (q : ℚ) : Cl := (exists_scalar q).choose
@[simp] theorem nnnorm_scalar (q) : ‖scalar q‖₊ = pw q := (exists_scalar q).choose_spec

variable (m) in
structure Vertex where
  basis : Fin 2 → GL (Fin (m + 1)) ℚ_[ℓ]
  height : Fin 2 → Fin (m + 1) → ℚ
  centre : Roots ℂ_[ℓ]
  depth : ℚ
  pos : 0 < depth

namespace Vertex
variable (v : Vertex m)

def metric (k : Fin 2) (z : Pt (m + 1)) : ℝ≥0 := Finset.univ.sup fun i => z.wall k (v.basis k i) / pw (v.height k i)

def form (k : Fin 2) (i : Fin (m + 1)) (z : Pt (m + 1)) : ℂ_[ℓ] :=
  (if k = 0 then toC (∑ j, v.basis k i j • z.period j) else z.base.sharp (∑ j, v.basis k i j • z.kernel j)) / toC (scalar (v.height k i))

def coord : Option (Fin 2 × Fin m) → Pt (m + 1) → ℂ_[ℓ]
  | none, z => untilt (z.base - v.centre).coord / toC (scalar v.depth)
  | some (k, i), z => v.form k i.succ z / v.form k 0 z

def piece (F : MvPolynomial (Option (Fin 2 × Fin m)) ℤ) (μ : ℝ) : Set (Pt (m + 1)) :=
  {z | Roots.log z.base ≠ 0 ∧ (∀ j, ‖v.coord j z‖₊ ∈ Set.Icc (pw μ) (pw (-μ))) ∧ pw μ ≤ ‖MvPolynomial.aeval (v.coord · z) F‖₊}

def generic : Filter (Pt (m + 1)) := ⨅ (F : MvPolynomial _ ℤ) (_ : F.map (Int.castRingHom (ZMod ℓ)) ≠ 0), 𝓟 (v.piece F 0)

end Vertex
end SteinbergForms.Leaf
