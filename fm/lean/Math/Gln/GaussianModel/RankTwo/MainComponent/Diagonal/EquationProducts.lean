import Gln.GaussianModel.RankTwo.MainComponent.Local.NewtonInterpolation

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset
open GaussianFoundations.Laurent (Op)

variable {K : Lin} [Tensor K] [ValuedField K] {P Ω : Type} {X Y Z : K.Mod Unit} {E : K.Sub Unit} {f e : Op K} {Θ u v : ℝ}

theorem opImage_comp : opImage (f * e) Y = opImage f (opImage e Y) := by ext; simp [mem_opImage]

theorem sup_inf_sub_of_apart (y : Apart Y (sub E)) (z : Apart Z (sub E)) : (Y ⊔ Z) ⊓ sub E = Y ⊓ sub E ⊔ Z ⊓ sub E := by
  rw [← mul_lat, sup_mul_eq, mul_lat, mul_lat]

theorem len_inf_sub_of_apart (y : Apart Y (sub E)) (z : Apart Z (sub E)) (w : Y ≲ Z) : len (Y ⊓ sub E) (Z ⊓ sub E) = rk E * len Y Z := by
  rw [← mul_lat, ← mul_lat, len_mul_left Y Z (lat E), fibreRank_lat, mul_comm]

namespace Grid
variable (C : Grid K P Ω) {A B : P → K.Sub Unit} {ω : Ω} {r : C.ρ} {s : Finset C.ρ} {t t' : Finset C.γ}

theorem lies_van {S : Set Site} (a : ∀ z, On S (A z)) : Lies (C.sites ∪ S) (C.van A ω s t Θ) := by
  have := (C.cone ω).on_ker; unfold van Cone.van; sites

theorem van_inf_sub (o : On C.sitesᶜ E) (a : ∀ z, Indep (A z) E) (l : ∀ z, A z ⊓ E ≤ B z) : C.van A ω s t Θ ⊓ sub E ≤ C.van B ω s t Θ :=
  C.le_van_iff.2 fun r i c j => by
    have := (C.cone ω).on_ker r c; have := a (C.pt ω r c)
    grw [C.van_le i j, Hom.map_sup, Hom.map_sup, sup_inf_sub_of_apart (by sites) (by sites), sup_inf_sub_of_apart (by sites) (by sites), ← l, Hom.map_inf]
    exact sup_le_sup inf_le_left (sup_le_sup_right inf_le_left _)

theorem van_le_van (l : A ≤ B) : C.van A ω s t Θ ≤ C.van B ω s t Θ := C.le_van_iff.2 fun r i c j => by grw [C.van_le i j, l _]

structure IsEqn (ω : Ω) (r : C.ρ) (f : Op K) (t : Finset C.γ) (u : ℝ) : Prop where
  on : On C.sites f.graph
  le {Y : K.Mod Unit} : Lies C.sitesᶜ Y → opImage f Y ≤ Y
  vanishes {A : P → K.Sub Unit} {Θ : ℝ} : (∀ z, On C.sitesᶜ (A z)) → opImage f (ball 0) ≤ C.van A ω {r} t Θ
  raises {A : P → K.Sub Unit} {T Θ : _} : (∀ z, On C.sitesᶜ (A z)) → opImage f (C.van A ω {r} T Θ) ≤ C.van A ω {r} T (u + Θ)
  divide {A : P → K.Sub Unit} {T Θ Y : _} : (∀ z, On C.sitesᶜ (A z)) → Disjoint t T → Shorter Y (C.van A ω {r} T Θ) (opImage f Y) (C.van A ω {r} T (u + Θ))

variable {C}

theorem isEqn (m : C.ρ.mass s ≤ u) (m' : C.γ.mass t ≤ u) (n : r ∉ s) : C.IsEqn ω r ((C.cone ω).eqn s t u) t u :=
  ⟨((C.cone ω).isFunction m m').on, C.eqn_le m m', fun _ => C.eqn_vanishes m m' le_rfl (.inr subset_rfl), C.eqn_van m m',
    fun a => C.eqn_shorter m m' a (disjoint_singleton_right.2 n)⟩

theorem IsEqn.mul (h : C.IsEqn ω r f t u) (k : C.IsEqn ω r e t' v) : C.IsEqn ω r (f * e) (t ∪ t') (u + v) where
  on := by rw [Op.graph_mul]; exact Class.relComp _ h.on k.on
  le y := by grw [opImage_comp, k.le y, h.le y]
  vanishes {_ Θ} a := by
    rw [opImage_comp, van_union']
    exact le_inf (by grw [k.le (lies_ball ..), h.vanishes a]) (by grw [k.vanishes (Θ := Θ - u) a, h.raises a, add_sub_cancel])
  raises a := by grw [opImage_comp, k.raises a, h.raises a, add_assoc]
  divide a d := by rw [opImage_comp, add_assoc]; exact (k.divide a (disjoint_union_left.1 d).2).trans (h.divide a (disjoint_union_left.1 d).1)

end Grid
end RankTwoForms.Component
