import Gln.GaussianModel.SteinbergForms.Minors.Cocycle.DividedDifference

noncomputable section
namespace SteinbergForms.Minors
open Finset

variable {C I N A E F X : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] [Ring A] [Algebra ℝ A] (S : C → Finset I)

def average : List C → (List (C × I) → E) →ₗ[ℝ] E
  | [] => .proj []
  | v :: l => (#(S v) : ℝ)⁻¹ • ∑ i ∈ S v, (average l).comp (.funLeft ℝ E ((v, i) :: ·))

@[simp] theorem average_nil (z : List (C × I) → E) : average S [] z = z [] := rfl

theorem average_cons (z : List (C × I) → E) (v l) :
    average S (v :: l) z = (#(S v) : ℝ)⁻¹ • ∑ i ∈ S v, average S l fun k => z ((v, i) :: k) := by simp [average]; rfl

theorem map_average (L : E →ₗ[ℝ] F) (z l) : L (average S l z) = average S l fun k => L (z k) := by
  induction l generalizing z <;> simp [average_cons, *]

variable {S} {l : List C}

theorem average_mem {V : Submodule ℝ E} {z} (h : ∀ k : List (C × I), k.map Prod.fst = l → (∀ c ∈ k, c.2 ∈ S c.1) → z k ∈ V) : average S l z ∈ V := by
  induction l generalizing z with
  | nil => exact h [] rfl nofun
  | cons v l k => exact average_cons S z v l ▸ V.smul_mem _ (sum_mem fun i m => k fun _ e p => h _ (by simp [e]) (List.forall_mem_cons.2 ⟨m, p⟩))

theorem average_mem_fun {V : Submodule ℝ (X → E)} {z : X → List (C × I) → E} (h : ∀ k : List (C × I), k.map Prod.fst = l → (∀ c ∈ k, c.2 ∈ S c.1) → (z · k) ∈ V) :
    (fun x => average S l (z x)) ∈ V := by
  convert average_mem h using 2 with x; exact (map_average S (.proj x) (fun k x => z x k) l).symm

theorem delta_average (n : ∀ v, (S v).Nonempty) (z : List (C × I) → E) (l) : delta (average S · z) l = average S l (delta z) := by
  induction l generalizing z with
  | nil => rfl
  | cons v l h =>
    have e (i) : (fun k => delta z ((v, i) :: k)) = z - delta fun k => z ((v, i) :: k) := rfl
    rw [delta_cons, show (fun l => average S (v :: l) z) = (#(S v) : ℝ)⁻¹ • ∑ i ∈ S v, (average S · fun k => z ((v, i) :: k)) by ext; simp [average_cons]]
    simp [average_cons, e, h, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, (n v).ne_empty]

theorem average_closed (n : ∀ v, (S v).Nonempty) {D : Module.End ℝ A} {z} (h : z ∈ chainMaps (C × I) D) : (average S · z) ∈ chainMaps C D :=
  ⟨h.1, fun l => ⟨by simp [delta_average n, map_average, h.2], average_mem fun k e _ => by simpa [← e] using (h.2 k).2⟩⟩

theorem average_congr {S' : C → Finset I} {n n' : C × I → N} (z : List N → E) (φ : I ≃ I) (h : ∀ v ∈ l, ∀ i, i ∈ S v ↔ φ i ∈ S' v)
    (e : ∀ v ∈ l, ∀ i ∈ S v, n (v, i) = n' (v, φ i)) : (average S l fun k => z (k.map n)) = average S' l fun k => z (k.map n') := by
  induction l generalizing z with
  | nil => rfl
  | cons v l k =>
    rw [List.forall_mem_cons] at h e
    rw [average_cons, average_cons, card_equiv φ h.1]
    exact congrArg _ (sum_equiv φ h.1 fun i m => by simpa [e.1 i m] using k (fun k => z (n (v, i) :: k)) h.2 e.2)

theorem cup_mem_fun {z w : X → List C → A} {V : Submodule ℝ (X → A)} (h : ∀ a t b, l = a ++ t :: b → (z · (a ++ [t])) * (w · (t :: b)) ∈ V) :
    (fun x => cup (z x) (w x) l) ∈ V := by
  induction l generalizing z with
  | nil => exact zero_mem _
  | cons t l i => exact add_mem (h [] t l rfl) (i fun a s b e => h (t :: a) s b (by simp [e]))

end SteinbergForms.Minors
