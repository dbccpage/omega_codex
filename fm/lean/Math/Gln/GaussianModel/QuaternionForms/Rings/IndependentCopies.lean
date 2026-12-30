import Gln.GaussianModel.QuaternionForms.Foundations.Ring

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function

variable {α β γ δ ι : Type*} [MulAction 𝔖 α] [MulAction 𝔖 β] [MulAction 𝔖 γ] [MulAction 𝔖 δ] {x : α} {y : β} {z : γ} {g h : 𝔖}
  {S T : Set Site} {A B : Type} [Ring A] [Ring B] [MulSemiringAction 𝔖 A] [MulSemiringAction 𝔖 B] {a b : A}

instance (priority := 90) nominal_pi {α : ι → Type*} [Countable ι] [∀ i, MulAction 𝔖 (α i)] [∀ i, Nominal (α i)] : Nominal (∀ i, α i) :=
  ⟨fun x => by
    choose S c l using fun i => exists_lies (x i)
    exact ⟨⋃ i, S i, subset_univ _, countable_iUnion c, fun g e => funext fun i => (l i).fixed fun s m => e s (mem_iUnion.2 ⟨i, m⟩)⟩⟩

instance instNominalUnit : Nominal Unit := ⟨fun _ => .of_fixed fun _ => rfl⟩

theorem _root_.GaussianFoundations.Laurent.Apart.comm {R : Type} [NRing R] {a b : R} (h : a ⫫ b) : Commute a b := NRing.commute h

theorem _root_.GaussianFoundations.Laurent.Apart.exists_fresh [Nominal β] (h : x ⫫ z) {P : β → Prop} (ex : ∃ y, P y)
    (inv : ∀ g : 𝔖, g • x = x → ∀ y, P y → P (g • y)) : ∃ y, P y ∧ y ⫫ z :=
  let ⟨y, p⟩ := ex; let ⟨g, e, k⟩ := h.exists_copy y; ⟨_, inv g e y p, k⟩

theorem exists_frame [Nominal γ] (z : γ) : ∃ f : Frame, Lies (range f) z :=
  (Apart.of_fixed (x := ()) (z := z) fun _ => rfl).symm.exists_frame.imp fun _ h => h.2

theorem _root_.GaussianFoundations.Laurent.Lies.of_frame {f : Frame} (l : Lies (range f) z) (h : x ⫫ f) : x ⫫ z :=
  Apart.symm ⟨_, l, Frame.apart_iff.1 h.symm⟩

theorem apart_frame_iff {f : Frame} : x ⫫ f ↔ Lies (range f)ᶜ x := apart_comm.trans Frame.apart_iff

theorem pi_apart_frame [Countable ι] {f : Frame} {x : ι → α} : x ⫫ f ↔ ∀ i, x i ⫫ f := by simp only [apart_frame_iff, lies_pi]

theorem _root_.GaussianFoundations.Laurent.Frame.isClosed_apart {E : Type} [OpField E] (f : Frame) : IsClosed {a : E | a ⫫ f} := by
  simp only [apart_frame_iff]; exact isClosed_lying _

theorem _root_.GaussianFoundations.Laurent.Apart.apart_apply_dependent {α : ι → Type*} [∀ i, MulAction 𝔖 (α i)] {x : ∀ i, α i} (h : x ⫫ z) (i) : x i ⫫ z :=
  h.of fun _ e => congrFun e i

@[simp] theorem isUnit_copy_iff : IsUnit (g • a) ↔ IsUnit a :=
  ⟨fun u => by simpa using u.map (MulSemiringAction.toRingHom 𝔖 A g⁻¹), fun u => u.map (MulSemiringAction.toRingHom 𝔖 A g)⟩

@[simp] theorem smul_inverse : g • Ring.inverse a = Ring.inverse (g • a) := by
  by_cases u : IsUnit a
  · exact (isUnit_copy_iff.2 u).mul_left_cancel (by rw [← smul_mul', Ring.mul_inverse_cancel _ u, Ring.mul_inverse_cancel _ (by simpa), smul_one])
  · rw [Ring.inverse_non_unit _ u, Ring.inverse_non_unit _ (by simpa), smul_zero]

@[simp] theorem smul_natCast (n : ℕ) : g • (n : A) = n := map_natCast (MulSemiringAction.toRingHom 𝔖 A g) n
@[simp] theorem smul_intCast (n : ℤ) : g • (n : A) = n := map_intCast (MulSemiringAction.toRingHom 𝔖 A g) n

theorem inverse_apart (h : a ⫫ z) : Ring.inverse a ⫫ z := h.of (by simp +contextual)
theorem inv_apart {u : Aˣ} (h : (u : A) ⫫ z) : (↑u⁻¹ : A) ⫫ z := by simpa using inverse_apart h
@[simp] theorem natCast_apart [Nominal γ] {n : ℕ} : (n : A) ⫫ z := .of_fixed (by simp)
@[simp] theorem intCast_apart [Nominal γ] {n : ℤ} : (n : A) ⫫ z := .of_fixed (by simp)
theorem nsmul_apart {n : ℕ} (h : a ⫫ z) : n • a ⫫ z := h.of fun g e => by rw [smul_comm, e]
theorem zsmul_apart {n : ℤ} (h : a ⫫ z) : n • a ⫫ z := h.of fun g e => by rw [smul_comm, e]
theorem ite_apart {p : Prop} [Decidable p] {x' : α} (h : x ⫫ z) (k : x' ⫫ z) : (if p then x else x') ⫫ z := by split <;> assumption

theorem list_prod_apart [Nominal γ] {l : List A} (h : ∀ a ∈ l, a ⫫ z) : l.prod ⫫ z :=
  l.prod_induction (· ⫫ z) (fun _ _ => mul_apart) one_apart h

theorem noncommProd_apart [Nominal γ] {s : Finset ι} {f : ι → A} {c} (h : ∀ i ∈ s, f i ⫫ z) : s.noncommProd f c ⫫ z :=
  s.noncommProd_induction f c (· ⫫ z) (fun _ _ => mul_apart) one_apart h

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible first
  | exact natCast_apart | exact intCast_apart | apply inverse_apart | apply inv_apart | apply nsmul_apart | apply zsmul_apart | apply ite_apart
  | (apply noncommProd_apart; intro _ _))

macro "apart!" : tactic => `(tactic| focus ((try simp only [apart_prod, prod_apart] at *); (try casesm* _ ∧ _); and_intros <;> apart))

theorem exists_cofactor [Nominal A] (d : a ∣ b) (h : a ⫫ z) (k : b ⫫ z) : ∃ c, b = a * c ∧ c ⫫ z :=
  (h.prod k).exists_fresh d fun g e c i => by
    simp only [Prod.smul_mk, Prod.mk.injEq] at e; rw [← e.1, ← smul_mul', ← i, e.2]

theorem exists_cofactor_left [Nominal A] (d : ∃ c, b = c * a) (h : a ⫫ z) (k : b ⫫ z) : ∃ c, b = c * a ∧ c ⫫ z :=
  (h.prod k).exists_fresh d fun g e c i => by
    simp only [Prod.smul_mk, Prod.mk.injEq] at e; rw [← e.1, ← smul_mul', ← i, e.2]

theorem lies_mul (h : Lies S a) (k : Lies S b) : Lies S (a * b) := (lies_prod.2 ⟨h, k⟩).of (by simp +contextual)
theorem lies_add (h : Lies S a) (k : Lies S b) : Lies S (a + b) := (lies_prod.2 ⟨h, k⟩).of (by simp +contextual)
theorem lies_sub (h : Lies S a) (k : Lies S b) : Lies S (a - b) := (lies_prod.2 ⟨h, k⟩).of (by simp +contextual [smul_sub])
theorem lies_neg (h : Lies S a) : Lies S (-a) := h.of (by simp +contextual)
theorem lies_pow {n : ℕ} (h : Lies S a) : Lies S (a ^ n) := h.of (by simp +contextual [smul_pow'])
theorem lies_inverse (h : Lies S a) : Lies S (Ring.inverse a) := h.of (by simp +contextual)
@[simp] theorem lies_one : Lies S (1 : A) := .of_fixed smul_one
@[simp] theorem lies_zero : Lies S (0 : A) := .of_fixed smul_zero
theorem lies_pair (h : Lies S x) (k : Lies S y) : Lies S (x, y) := lies_prod.2 ⟨h, k⟩

theorem lies_sum {s : Finset ι} {f : ι → A} (h : ∀ i ∈ s, Lies S (f i)) : Lies S (∑ i ∈ s, f i) :=
  Finset.sum_induction f (Lies S) (fun _ _ => lies_add) lies_zero h

theorem Act.lies_apply {ρ : Act A B} (h : Lies S ρ) (k : Lies S a) : Lies S (ρ a) :=
  (lies_pair h k).of fun g e => by simp only [Prod.smul_mk, Prod.mk.injEq] at e; rw [← Act.smul_apply_smul, e.1, e.2]

syntax "lies_step" : tactic
macro_rules | `(tactic| lies_step) => `(tactic| with_reducible first
  | exact lies_one | exact lies_zero | apply lies_mul | apply lies_add | apply lies_sub | apply lies_neg | apply lies_pow | apply lies_inverse
  | apply lies_pair | apply NHom.lies | apply Act.lies_apply | apply (OpHom.lies_iff _).2 | (apply lies_sum; intro _ _))

macro "lies_on" : tactic => `(tactic| focus ((repeat' first | with_reducible assumption | lies_step) <;> fail "lies_on failed"))

variable (A) in
def onSites (S : Set Site) : Subring A := ⟨⟨⟨⟨{a | Lies S a}, lies_mul⟩, lies_one⟩, lies_add, lies_zero⟩, lies_neg⟩

@[simp] theorem mem_onSites : a ∈ onSites A S ↔ Lies S a := .rfl

variable (A) in
def apartFrom [Nominal γ] (z : γ) : Subring A := ⟨⟨⟨⟨{a | a ⫫ z}, mul_apart⟩, one_apart⟩, add_apart, zero_apart⟩, neg_apart⟩

@[simp] theorem mem_apartFrom [Nominal γ] : a ∈ apartFrom A z ↔ a ⫫ z := .rfl

theorem NHom.exists_preimage_apart [Nominal A] (φ : A →ᵣ B) (h : φ a ⫫ z) : ∃ b, φ b = φ a ∧ b ⫫ z :=
  h.exists_fresh ⟨a, rfl⟩ fun g e b i => by rw [map_smul, i, e]

theorem NHom.lies_iff {φ : A →ᵣ B} (i : Injective φ) : Lies S (φ a) ↔ Lies S a := by simp only [Lies, ← map_smul, i.eq_iff]
theorem NHom.apart_iff {φ : A →ᵣ B} (i : Injective φ) : φ a ⫫ z ↔ a ⫫ z := by simp only [Apart, NHom.lies_iff i]

end QuaternionForms
