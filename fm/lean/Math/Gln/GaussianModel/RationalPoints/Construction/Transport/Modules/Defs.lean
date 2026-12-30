import Gln.GaussianModel.RationalPoints.Construction.Fourier.Degree
import Gln.GaussianModel.RationalPoints.Scalars.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub
variable (k : Type) [Field k] [Ground k] (L : Lin) [Ranked L] [Module k L.M]

abbrev Tors : Type := AddCommGroup.torsion (M k)

structure Values where
  toFun (ξ : LineBundle (M k)) {F : Type} [Finite F] (z : F → Tors k) : L.Sub F
  comp (ξ) {F G : Type} [Finite F] [Finite G] (z : F → Tors k) (e : G → F) : toFun ξ (fun i => z (e i)) = (toFun ξ z).map (.pull e)
  mul {ξ η : LineBundle (M k)} {F : Type} [Finite F] {z : F → Tors k} {f x} :
    f ∈ η.sec → x ∈ toFun ξ z → (fun i => f (z i) • x i) ∈ toFun (ξ * η) z
  rk_eq {ξ : LineBundle (M k)} {a : ℕ} {F : Type} [Finite F] {z : F → Tors k} :
    ξ.deg = a → 0 < a → z.Injective → a ≤ Nat.card F → rk (toFun ξ z) = a

instance : CoeFun (Values k L) fun _ => LineBundle (M k) → ∀ {F : Type} [Finite F], (F → Tors k) → L.Sub F := ⟨Values.toFun⟩

structure Tower where
  scale : ℕ+ → Values k L
  pull (H n : ℕ+) (ξ) {F : Type} [Finite F] (z : F → Tors k) :
    scale (H * n) ξ (fun i => (n : ℕ) • z i) ≤ scale H (.pull (fun p : M k => (n : ℕ) • p) (by fun_prop) ξ) z

variable {k L}

def Values.Square (A B C : Values k L) : Prop :=
  ∀ {ξ η : LineBundle (M k)} {a b : ℕ} {F : Type} [Finite F] {z : F → Tors k}, ξ.deg = a → η.deg = b → 0 < a → 0 < b →
    z.Injective → a + b ≤ Nat.card F → a * b ≤ rk ((A ξ z).tens (B η z) ⊓ (C (ξ * η) z).comap (.pull fun i => (i, i)))

def Values.ValuesInClass (S : Values k L) (K : Class L) : Prop :=
  ∀ {ξ : LineBundle (M k)} {a : ℕ} {F : Type} [Finite F] {z : F → Tors k}, ξ.deg = a → 0 < a → z.Injective → a ≤ Nat.card F → K (S ξ z)

variable (k L) in
structure Lines where
  axis : Fin 2 → Tower k L
  diff : Tower k L
  square (H) : (diff.scale H).Square ((axis 1).scale H) ((axis 0).scale H)

end GaussianFoundations.Points.Construction
