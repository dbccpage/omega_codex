import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.AlmostIsomorphisms

noncomputable section
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open QuaternionForms Submodule
open LinearMap (piMap proj)
open scoped ENNReal

variable {Φ A A' : Type} [Fintype Φ] [DecidableEq Φ] [Ring A] [Ring A']

structure AreUnits (E : Φ → Φ → A) : Prop where
  mul (i j k l) : E i j * E k l = if j = k then E i l else 0
  sum : ∑ i, E i i = 1

theorem AreUnits.map {E : Φ → Φ → A} (h : AreUnits E) (f : A →+* A') : AreUnits (f <| E · ·) := ⟨by simp [← map_mul, h.mul, apply_ite f], by simp [← map_sum, h.sum]⟩

theorem areUnits_single : AreUnits (Matrix.single (m := Φ) (n := Φ) · · (1 : ℚ)) := ⟨fun _ _ _ _ => by split <;> simp [*], Matrix.sum_single_one⟩

def cycle [AddCommGroup Φ] (E : Φ → Φ → A) (φ : Φ) : A := ∑ j, E (j + φ) j

theorem AreUnits.mul_cycle [AddCommGroup Φ] {E : Φ → Φ → A} (h : AreUnits E) (i j φ) : E i j * cycle E φ = E i (j - φ) := by
  simp [cycle, Finset.mul_sum, h.mul, ← sub_eq_iff_eq_add]

theorem AreUnits.cycle_add [AddCommGroup Φ] {E : Φ → Φ → A} (h : AreUnits E) (φ ψ) : cycle E φ * cycle E ψ = cycle E (φ + ψ) :=
  (Finset.sum_mul ..).trans (Fintype.sum_equiv (.subRight ψ) _ _ fun j => by simp [h.mul_cycle])

variable {Λ V W : Type} [Ring Λ] (G : Gauge Λ) [AddCommGroup V] [Module Λ V] [AddCommGroup W] [Module Λ W] {E : Φ → Φ → Module.End Λ V} {F : Φ → Φ → Module.End Λ W}
  {X Y : Φ → Submodule Λ V} {Z : Φ → Submodule Λ W} {f : V →ₗ[Λ] W}

variable (E X) in
def mix : Submodule Λ V := ⨅ j, (X j).comap (E j j)

theorem mem_mix {v} : v ∈ mix E X ↔ ∀ j, E j j v ∈ X j := mem_iInf _

variable (E X) in
def AreStable : Prop := ∀ i j k, ∀ v ∈ X k, E i j v ∈ X k

theorem AreStable.map (s : AreStable E X) (c : ∀ i j v, f (E i j v) = F i j (f v)) : AreStable F fun k => (X k).map f :=
  fun i j k _ ⟨v, m, e⟩ => ⟨_, s i j k v m, e ▸ c i j v⟩

namespace AreUnits
variable (h : AreUnits E)
include h

theorem apply (i j k l v) : E i j (E k l v) = if j = k then E i l v else 0 := congr($(h.mul i j k l) v).trans (by split <;> rfl)
theorem total (v) : ∑ i, E i i v = v := by simpa using congr($h.sum v)

theorem gauge_le (s : AreStable E X) (t : AreStable E Y) : Fintype.card Φ * G (mix E X) (mix E Y) ≤ ∑ j, G (X j) (Y j) := by
  grw [mix.eq_1 E Y, G.iInf_le_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => (G.map_le (.pi (E j)) ..).trans' ?_
  have e := G.pi (fun _ : Φ => (mix E X).map (E j j)) fun _ => Y j
  rw [Finset.sum_const, nsmul_eq_mul, G.map_left] at e
  refine e.ge.trans (G.mono (fun v m => ?_) (map_le_iff_le_comap.2 fun v m k _ => t j k j v m))
  choose u m e using fun k => m k trivial
  refine ⟨∑ k, E k j (E j j (u k)), sum_mem fun k _ => s _ _ _ _ (mem_mix.1 (m k) j), funext fun k => ?_⟩
  rw [LinearMap.pi_apply]; simp [h.apply, ← e]

theorem card_mul_map_cycle_le_sum [AddCommGroup Φ] (k : AreUnits F) (s : AreStable E X) (t : AreStable F Z) (c : ∀ i j v, f (E i j v) = F i j (f v)) (φ : Φ) :
    Fintype.card Φ * G ((mix E X).map (f ∘ₗ cycle E φ)) (mix F Z) ≤ ∑ j, G ((X j).map f) (Z (j + φ)) := by
  refine ((k.gauge_le G (X := fun j => (X (j - φ)).map f) (fun i j _ => s.map c i j _) t).trans' ?_).trans_eq (Fintype.sum_equiv (.subRight φ) _ _ (by simp))
  gcongr
  refine map_le_iff_le_comap.2 fun v m => mem_mix.2 fun j => ⟨_, s j (j - φ) _ _ (mem_mix.1 m _), .trans (congrArg f ?_) (c ..)⟩
  simpa [h.apply] using congr($(h.mul_cycle j j φ) v).symm

theorem card_mul_mix_le_sum (k : AreUnits F) (s : AreStable E X) (c : ∀ i j v, f (E i j v) = F i j (f v)) :
    Fintype.card Φ * (G ⊤ ((mix E X).map f) + G (mix E X ⊓ f.ker) ⊥) ≤ ∑ j, (G ⊤ ((X j).map f) + G (X j ⊓ f.ker) ⊥) := by
  rw [mul_add, Finset.sum_add_distrib]
  refine add_le_add ((k.gauge_le G (X := fun _ => ⊤) (fun _ _ _ _ => id) (s.map c)).trans' ?_)
    ((h.gauge_le G (X := fun j => X j ⊓ f.ker) (Y := fun _ => ⊥) (fun i j l v m => ⟨s _ _ _ _ m.1, by simp [c, show f v = 0 from m.2]⟩) (by simp [AreStable])).trans' ?_) <;> gcongr
  · exact fun _ _ => mem_mix.2 fun _ => trivial
  · intro w m
    choose v m e using mem_mix.1 m
    exact ⟨∑ j, E j j (v j), mem_mix.2 fun j => by simpa [h.apply] using s j j _ _ (m j), by simp [c, e, k.apply, k.total]⟩
  · exact fun v m => mem_mix.2 fun j => ⟨mem_mix.1 m.1 j, by simp [c, show f v = 0 from m.2]⟩
  · exact fun v m => h.total v ▸ sum_mem fun j _ => mem_mix.1 m j
end AreUnits

end FormsAsCovers.Summit.Robustness.Exact
