import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Defs
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Lin.Sub ValuedField Finset

structure Axis where
  n : ℕ
  ε : ℝ
  pos : 0 < ε

instance : CoeSort Axis Type := ⟨fun a => Fin a.n⟩

def Axis.mass (a : Axis) (s : Finset a) : ℝ := #s * a.ε

variable {K : Lin} [Tensor K] [ValuedField K]

def opImage (f : Op K) (Y : K.Mod Unit) : K.Mod Unit := (sub f.graph).relImage Y

variable {ρ γ : Axis} (S : Set Site) (ker : ρ → γ → K.Sub Unit)

structure IsFunction (f : Op K) : Prop where
  on : On S f.graph
  integral : opImage f (ball 0) ≤ ball 0
  keeps (r c) : f.graph.relImage (ker r c) ≤ ker r c

def Isolates (e : Op K) (w : ℝ) : Prop := ∀ θ, ρ.ε ≤ θ → γ.ε ≤ θ → ∀ s, ρ.mass s ≤ 2 * w - 20 * θ → ∀ r ∈ s,
  ∃ f, IsFunction S ker f ∧ ∀ r' ∈ s, opImage (f - if r' = r then e else 0) (ball 0) ≤ ball θ ⊔ sub (univ.inf (ker r'))

variable (K ρ γ) in
structure Cone (μ : ℝ) where
  ker : ρ → γ → K.Sub Unit
  on_ker (r c) : On S (ker r c)
  exc_ker (r c) : exc ⊤ (ker r c) = μ
  eqn : Finset ρ → Finset γ → ℝ → Op K
  isFunction {s t w} : ρ.mass s ≤ w → γ.mass t ≤ w → IsFunction S ker (eqn s t w)
  value {s t w} : ρ.mass s ≤ w → γ.mass t ≤ w → ∀ r c,
    opImage (eqn s t w) (ball 0) ⊔ sub (ker r c) = (if r ∈ s ∨ c ∈ t then ⊥ else ball w) ⊔ sub (ker r c)
  rows {t w} : γ.mass t ≤ w → Isolates S ker (eqn ∅ t w) w
  columns {s w} : ρ.mass s ≤ w → Isolates S (fun c r => ker r c) (eqn s ∅ w) w

variable {S ker} {μ : ℝ}

theorem IsFunction.swap {f : Op K} (h : IsFunction S ker f) : IsFunction S (fun c r => ker r c) f := ⟨h.on, h.integral, fun c r => h.keeps r c⟩

namespace Cone
variable (C : Cone K ρ γ S μ)

@[simps] def swap : Cone K γ ρ S μ where
  ker c r := C.ker r c
  on_ker c r := C.on_ker r c
  exc_ker c r := C.exc_ker r c
  eqn t s := C.eqn s t
  isFunction h k := (C.isFunction k h).swap
  value h k c r := by simpa only [or_comm] using C.value k h r c
  rows := C.columns
  columns := C.rows

def van (A : ρ → γ → K.Sub Unit) (s : Finset ρ) (t : Finset γ) (Θ : ℝ) : K.Mod Unit :=
  s.inf fun r => t.inf fun c => ball Θ ⊔ sub (C.ker r c ⊔ A r c)

theorem van_swap (A : ρ → γ → K.Sub Unit) (s t Θ) : C.swap.van (fun c r => A r c) t s Θ = C.van A s t Θ := Finset.inf_comm ..

end Cone
end RankTwoForms.Component
