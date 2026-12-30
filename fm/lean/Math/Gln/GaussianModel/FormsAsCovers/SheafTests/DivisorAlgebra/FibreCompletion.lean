import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.ReesAlgebra
import Mathlib.RingTheory.PowerSeries.Trunc

noncomputable section
namespace FormsAsCovers.Tests.Filtration
open RamanujanBound Finset
open PowerSeries (coeff C)

theorem exists_chain {α β : Type} {I : ℕ → α → Prop} {Q : ℕ → α → β → α → Prop} {o} (h : I 0 o) (step : ∀ j a, I j a → ∃ b a', I (j + 1) a' ∧ Q j a b a') :
    ∃ (a : ℕ → α) (b : ℕ → β), a 0 = o ∧ ∀ j, I j (a j) ∧ Q j (a j) (b j) (a (j + 1)) := by
  choose b f i q using step
  let a (j : ℕ) : Subtype (I j) := j.rec ⟨o, h⟩ fun j a => ⟨_, i j a a.2⟩
  exact ⟨fun j => (a j).1, fun j => b j _ (a j).2, rfl, fun j => ⟨(a j).2, q j _ (a j).2⟩⟩

variable {P A : Type} [Ring A] {Y : Space P} {d : ℕ} (F : Filtration Y d A)

def const (x : Subring.center A) : Subring.center (PowerSeries A) := ⟨C x.1, Subring.mem_center_iff.2 fun s => by ext; simp [Subring.mem_center_iff.1 x.2]⟩

def gap : Subring.center (PowerSeries A) := const F.X - ⟨.X, Subring.mem_center_iff.2 PowerSeries.commute_X⟩

theorem coeff_gap (j s) : coeff j (F.gap • s : PowerSeries A) = F.X • coeff j s - coeff j (.X * s) := by simp [gap, const, Subring.smul_def, sub_mul]

theorem coeff_tail {a : ℕ → A} (h : a 0 = 0) (j) : coeff j (.X * PowerSeries.mk fun j => a (j + 1)) = a j := by cases j <;> simp [h]

def series (N : AddSubgroup A) : AddSubgroup (PowerSeries A) where
  carrier := {s | ∀ j, coeff j s ∈ N}
  zero_mem' := by simp
  add_mem' h k j := by simpa using add_mem (h j) (k j)
  neg_mem' := by simp

def complete (reg : IsLeftRegular F.X.1) : Filtration Y d (PowerSeries A) where
  sec D := series (F.sec D)
  one h j := show coeff j (1 : PowerSeries A) ∈ F.sec _ by rw [PowerSeries.coeff_one]; split; exacts [F.one h, zero_mem _]
  mul {_ _ s t} h k j := show coeff j (s * t) ∈ F.sec _ by rw [PowerSeries.coeff_mul]; exact sum_mem fun _ _ => F.mul (h _) (k _)
  X := F.gap
  mem j := show coeff j (C F.X.1 - .X) ∈ F.sec 0 by
    rw [map_sub, PowerSeries.coeff_C, PowerSeries.coeff_X]; exact sub_mem (by split; exacts [F.mem, zero_mem _]) (by split; exacts [F.one le_rfl, zero_mem _])
  IsChart L y := ∃ x, F.IsChart L x ∧ (∀ i, (x i).1 ∈ F.sec L) ∧ y = const ∘ x
  params {L} h := by
    obtain ⟨x, ch, mx, ex⟩ := F.params h
    have ev j (c : _ → PowerSeries A) T : coeff j (Koszul.d (const ∘ x) c T) = Koszul.d x (coeff j <| c ·) T :=
      map_koszul (coeff (R := A) j).toAddMonoidHom (fun i s => PowerSeries.coeff_C_mul j s (x i).1) c T
    refine ⟨const ∘ x, ⟨x, ch, mx, rfl⟩, fun i j => show coeff j (C (x i).1) ∈ F.sec L by rw [PowerSeries.coeff_C]; split; exacts [mx i, zero_mem _],
      fun Q q c e mc me z => ?_⟩
    obtain ⟨f, b, o, k⟩ := exists_chain (I := fun j (f : _ → A) => (∀ T, f T ∈ F.sec (Q + #T • L)) ∧ ∀ T, Koszul.d x f T = coeff j (.X * e T))
      (Q := fun j f (b : _ → A) f' => (∀ T, b T ∈ F.sec (Q + #T • L)) ∧ Koszul.d x b + F.X • f' = (coeff j <| c ·) + f) (o := 0) (by simp) fun j f ⟨mf, df⟩ => by
      have w : Koszul.d x ((coeff j <| c ·) + f) = F.X • (coeff j <| e ·) := funext fun T => by
        rw [map_add, Pi.add_apply, ← ev, z, Pi.smul_apply, coeff_gap, df, sub_add_cancel]; rfl
      obtain ⟨b, f', mb, mf, k⟩ := ex Q q _ _ (fun T => add_mem (mc T j) (mf T)) (me · j) w
      refine ⟨b, f', ⟨mf, fun T => reg ?_⟩, mb, k⟩
      replace w := (congrArg (Koszul.d x) k).trans w
      rw [map_add, Koszul.d_d, zero_add, map_smul] at w
      rw [PowerSeries.coeff_succ_X_mul]; exact congrFun w T
    refine ⟨fun T => PowerSeries.mk (b · T), fun T => PowerSeries.mk fun j => f (j + 1) T, fun T j => by simpa using (k j).2.1 T, fun T j => by simpa using (k (j + 1)).1.1 T, ?_⟩
    ext T j
    simpa [ev, coeff_gap, coeff_tail (a := (f · T)) (congrFun o T), sub_eq_iff_eq_add, ← add_sub_assoc] using congrFun (k j).2.2 T
  skoda {U V s} u v m := by
    obtain ⟨f, b, o, k⟩ := exists_chain (I := fun _ f => f ∈ F.sec ((d + 1) • (U ⊔ V))) (Q := fun j f (b : A × A) f' => b.1 ∈ F.sec (U + d • (U ⊔ V)) ∧
      b.2 ∈ F.sec (V + d • (U ⊔ V)) ∧ b.1 + b.2 + F.X • f' = coeff j s + f) (zero_mem _) fun j f h =>
      let ⟨a, p, b, q, f, k, e⟩ := F.skoda u v (add_mem (m j) h); ⟨(a, b), f, k, p, q, e⟩
    refine ⟨PowerSeries.mk fun j => (b j).1, fun j => by simpa using (k j).2.1, PowerSeries.mk fun j => (b j).2, fun j => by simpa using (k j).2.2.1,
      PowerSeries.mk fun j => f (j + 1), fun j => by simpa using (k (j + 1)).1, ?_⟩
    ext j
    simpa [coeff_gap, coeff_tail o, sub_eq_iff_eq_add, ← add_sub_assoc] using (k j).2.2.2

theorem mem_complete {reg D} {s : PowerSeries A} : s ∈ (F.complete reg).sec D ↔ ∀ j, coeff j s ∈ F.sec D := .rfl

end FormsAsCovers.Tests.Filtration
