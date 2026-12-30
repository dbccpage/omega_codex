import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Traces.TraceComparison
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Traces.BuildingEulerCharacteristic

noncomputable section
namespace SteinbergForms.Definite.Wang
open Definite.Traces MeasureTheory Finset Module
set_option maxSynthPendingDepth 3
variable [Datum] {U : Wide} {e : LeafGroup → ℝ}

namespace Twisted

variable (U e) in
def turns : Submonoid (Full D)ˣ where
  carrier := {h | h ∈ U.group ∧ Commutes U e h ∧ Nonempty (Lift h)}
  one_mem' := ⟨one_mem _, by simp [Commutes], 1, by simp, 1, by simp⟩
  mul_mem' {h k} := fun ⟨p, a, ⟨L⟩⟩ ⟨q, b, ⟨K⟩⟩ => ⟨mul_mem p q, fun x m g eq u => by
    obtain rfl : g = bracket h (k * x * k⁻¹) * bracket k x := Subtype.ext (by simp only [eq, Subgroup.coe_mul, bracket]; group)
    rw [map_mul, ← mul_assoc, b x m _ rfl, a _ (mul_mem (mul_mem q m) (inv_mem q)) _ rfl], L.a * K.a, by simp [L.eq, K.eq], L.R.b * K.R.b, fun i => by
      rw [Pi.mul_apply, mul_pow, Units.val_mul, map_mul, mul_mul_mul_comm, L.R.pow, K.R.pow, one_mul]⟩

def liftOf (h : turns U e) : Lift h := h.2.2.2.some

theorem eq_of_recurrent {s} {r : _ → ℕ → ℝ} (p : s ∈ recurrent) (q : ∀ S : Fin 2 → Finset (Fin n), (∀ i, (S i).Nonempty) → r S ∈ recurrent)
    (e : ∀ k, s (k + 1) = ∑ S ∈ faces 0, r S (k + 1) - ∑ S ∈ faces 1, r S (k + 1)) : s 0 = ∑ S ∈ faces 0, r S 0 - ∑ S ∈ faces 1, r S 0 := by
  have mem (k) : ∑ S ∈ faces k, r S ∈ recurrent := sum_mem fun S p => q S (nonempty_of_face p)
  simpa [sub_eq_zero] using eq_zero_of_recurrent (sub_mem p (sub_mem (mem 0) (mem 1))) (by simp [e])

theorem finrank_real {X : Type} {W : Submodule ℝ (X → ℝ)} {V : Submodule ℂ (X → ℂ)} [FiniteDimensional ℂ V] (mem : ∀ φ ∈ W, algebraMap ℝ ℂ ∘ φ ∈ V) :
    finrank ℝ W ≤ finrank ℂ V := finrank_le_of_rank_le <| rank_le fun s h => by
  rw [← Fintype.card_coe]
  refine LinearIndependent.fintype_card_le_finrank (b := fun φ : s => (⟨_, mem _ φ.1.2⟩ : V)) (.of_comp V.subtype ?_)
  replace h := Fintype.linearIndependent_iff.1 (h.map' _ (Submodule.ker_subtype _))
  refine Fintype.linearIndependent_iff.2 fun c z i => Complex.ext (h (fun i => (c i).re) (funext fun x => ?_) i) (h (fun i => (c i).im) (funext fun x => ?_) i)
  exacts [by simpa using congr(($z x).re), by simpa using congr(($z x).im)]

variable (t : IsTest U e)

theorem acts : Acts (fun h : turns U e => (liftOf h).twist) ((frame U).op _ (tame t)).range where
  one φ _ := Subtype.ext (funext fun x => ((liftOf 1).turned x).eq (.refl x) φ.2.2)
  mul h k φ _ := Subtype.ext (funext fun x => ((liftOf (h * k)).turned x).eq (((liftOf h).turned x).trans ((liftOf k).turned _)) φ.2.2)
  mem h := by
    rintro _ ⟨φ, rfl⟩
    refine ⟨(liftOf h).twist.op φ, Subtype.ext (funext (Twist.Keeps.integral_eq (fun x y => ?_) ((frame U).tame (tame t)).continuous φ))⟩
    refine (congrArg _ (shift_div ((liftOf h).norm_eq _) x y)).trans ?_
    rw [Frame.lift, Frame.lift, ite_eq_left (by trivial), ite_eq_left (by trivial)]
    generalize x⁻¹ * y = g
    refine congrArg _ (.trans (congrArg (e ∘ G.toGc) (a₂ := G.conj (Full.toAddr h.1⁻¹) (Full.toG g)) (Subtype.ext ?_)) (t.keeps (Full.toGc g) (inv_mem h.2.1)))
    change Full.toAddr (h.1⁻¹ * g * h.1⁻¹⁻¹) = _
    rw [map_mul, map_mul, map_inv _ h.1⁻¹]; rfl

variable {t} in
theorem Turned'.eq_of_mem {S ne φ h x y z} (p : Turned' h x y) (q : Turned' h x z) (m : φ ∈ imageAt t (S := S) ne) : φ.1 y = φ.1 z :=
  p.eq q φ.2.2 fun g _ k x => congrFun (fixed_le S (op_fixed ne _ m) k x) g

theorem acts' {S} (ne) : Acts (fun h : turns U e => (liftOf h).twist') (imageAt t (S := S) ne) where
  one _ m := Subtype.ext (funext fun x => ((liftOf 1).turned' x).eq_of_mem (.refl x) m)
  mul h k _ m := Subtype.ext (funext fun x => ((liftOf (h * k)).turned' x).eq_of_mem (((liftOf h).turned' x).trans ((liftOf k).turned' _)) m)
  mem h := by
    rintro _ ⟨φ, rfl⟩
    refine ⟨(liftOf h).twist'.op φ, Subtype.ext (funext (Twist.Keeps.integral_eq (fun x y => ?_) ((frameAt U ne).tame (tame t)).continuous φ))⟩
    rw [show ((liftOf h).twist'.τ x)⁻¹ * (liftOf h).twist'.τ y = (G.conj (Full.toAddr h.1⁻¹) (x⁻¹ * y).1, (x⁻¹ * y).2) from
      Prod.ext (by rw [map_inv]; exact shift_div ((liftOf h).norm_eq' _) x.1 y.1) (by simp [Lift.twist', mul_assoc])]
    classical exact if_congr .rfl (congrArg _ (t.keeps (G.toGc (x⁻¹ * y).1) (inv_mem h.2.1))) rfl

theorem char_eq {χ : _ → turns U e → ℝ} (eq : ∀ S ne, χ S = (acts' t (S := S) ne).char) : (acts t).char = ∑ S ∈ faces 0, χ S - ∑ S ∈ faces 1, χ S := funext fun h => by
  have := (finrank_frame t).1
  obtain ⟨s, p, start, next⟩ := (acts t).exists_traces t h
  choose! r q first later using fun S ne => have := (finrank_range ne t).1; (acts' t (S := S) ne).exists_traces t h
  have e (j) : ∑ S ∈ faces j, r S 0 = ∑ S ∈ faces j, χ S h := sum_congr rfl fun S p => by rw [first S (nonempty_of_face p), eq]
  rw [← start, eq_of_recurrent p q fun k => (next k).trans ((suits_power t h.2.1 h.2.2.1 k).diagonal_eq _ fun S ne => later S ne k)]
  simp [e]

end Twisted
open Twisted

theorem Turns.finrank_le (Q : Turns U) (t : IsTest U e) (zero : ∫ u, e u = 0) (comm : Q.Commutes e) : Module.finrank ℝ (Q.steinberg e) ≤ Module.finrank ℂ (Q.image e) := by
  have := (finrank_frame t).1; have := t.finite
  let q (i) : turns U e := ⟨Q.h i, Q.mem i, comm i, (Q.isTurn i).lift⟩
  have inv (i) : q (Q.inv i) * q i = 1 := Subtype.ext (by simp [q, Q.h_inv])
  obtain ⟨s, p, start, next⟩ := (acts t).exists_rank inv
  choose! r mem first later using fun S ne => (acts' t (S := S) ne).exists_rank inv
  choose! χ eq using fun S ne => exists_eq (a' := (acts' t (S := S) ne).char)
  have key := eq_of_recurrent p mem fun k => by
    have e (j) : ∑ S ∈ faces j, r S (k + 1) = ∑ S ∈ faces j, (walk q ^ (k + 1)) (χ S) 1 := sum_congr rfl fun S p => by rw [later S (nonempty_of_face p), eq]
    simp only [next, char_eq t eq, e, map_sub, map_sum, Pi.sub_apply, Finset.sum_apply]
  refine (Nat.cast_le.1 ((map_steinberg_le t zero (T := ∑ i, (liftOf (q i)).twist'.op) (r := (r · 0)) (fun k φ => ?_) (fun ne φ p => ?_) (fun ne _ => (acts' t ne).eq_zero inv)
    (fun ne φ p => funext fun x => ?_) (first _)).trans (key.symm.trans start).le)).trans ?_
  · simp only [LinearMap.sum_apply, map_sum]
    exact sum_congr rfl fun i _ => Subtype.ext (funext fun x => congrArg φ.1 (by simp [Lift.twist', mul_assoc]))
  · rw [LinearMap.sum_apply]; exact sum_mem fun i _ => (acts' t ne).mem _ _ p
  · simp only [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
    exact sum_congr rfl fun i _ => have k := (liftOf (q i)).turned' x; k.eq_of_mem (Classical.epsilon_spec ⟨_, k⟩) p
  rw [← Submodule.finrank_map_subtype_eq, Turns.image]
  refine finrank_real ?_
  rintro _ ⟨_, ⟨ψ, ⟨φ, k⟩, rfl⟩, rfl⟩
  refine ⟨algebraMap ℝ ℂ ∘ ψ.1, ?_, funext fun x => ?_⟩
  · subst k
    refine Submodule.subset_span ⟨fun x => (((frame U).c : ℝ)⁻¹ * φ.1 x : ℝ), Complex.continuous_ofReal.comp (φ.2.1.const_mul _), fun γ x => by simp only [φ.2.2 γ x],
      funext fun x => .trans (congrArg _ (funext fun g => ?_)) (integral_complex_ofReal (f := fun g => (frame U).lift e g * φ.1 (x * g)))⟩
    rw [Frame.lift, ite_eq_left (by trivial), ← Complex.ofReal_mul, mul_left_comm, mul_assoc]; rfl
  simp only [LinearMap.sum_apply, Submodule.subtype_apply, Function.comp_apply, Finset.sum_apply, map_sum]
  exact sum_congr rfl fun i _ => have k := (liftOf (q i)).turned x; congrArg (algebraMap ℝ ℂ) (k.eq (Classical.epsilon_spec ⟨_, k⟩) ψ.2.2).symm

end SteinbergForms.Definite.Wang
