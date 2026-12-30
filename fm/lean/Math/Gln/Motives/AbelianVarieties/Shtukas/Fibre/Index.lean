import Mathlib

noncomputable section
namespace ShtukaTheory
open Filter Topology MeasureTheory

structure Index where
  carrier : Type
  𝒰 : Ultrafilter carrier
  U : carrier → ℝ
  one_le (i) : 1 ≤ U i
  tendsto : Tendsto U 𝒰 atTop

namespace Index

instance : CoeSort Index Type := ⟨carrier⟩

variable (I : Index)

def lim (f : I → ℝ) : ℝ := limUnder I.𝒰 f

def SizeLE (m : I → ℝ) (a : ℝ) : Prop := ∀ b > a, ∀ᶠ i in I.𝒰, |m i| ≤ Real.exp (b * I.U i)

abbrev Negligible (m : I → ℝ) : Prop := I.SizeLE m 0

def Moderate (m : I → ℝ) : Prop := ∃ a, I.SizeLE m a

structure HasSize (m : I → ℝ) (a : ℝ) : Prop where
  pos : ∀ᶠ i in I.𝒰, 0 < m i
  tendsto : Tendsto (fun i => Real.log (m i) / I.U i) I.𝒰 (𝓝 a)

def Poly (m : I → ℝ) : Prop := ∃ k : ℕ, ∀ᶠ i in I.𝒰, |m i| ≤ I.U i ^ k

def Modulus (n : I → ℕ) : Prop := ∃ C : ℝ, ∀ᶠ i in I.𝒰, (n i : ℝ) ≤ C * I.U i

def Sample (Ω : I → Type) : Prop := I.Moderate fun i => Nat.card (Ω i)

def nearly {α : Type*} [MeasurableSpace α] (μ : I → Measure α) : Filter (I → α) where
  sets := {S | ∃ A : I → Set α, Tendsto (fun i => μ i (A i)) I.𝒰 (𝓝 0) ∧
    ∀ ω : I → α, (∀ᶠ i in I.𝒰, ω i ∉ A i) → ω ∈ S}
  univ_sets := ⟨fun _ => ∅, by simp, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨A, h, k⟩ le => ⟨A, h, fun ω e => le (k ω e)⟩
  inter_sets := fun ⟨A, h, k⟩ ⟨B, h', k'⟩ => ⟨fun i => A i ∪ B i,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using h.add h')
      (fun _ => bot_le) fun i => measure_union_le (μ := μ i) (A i) (B i),
    fun ω e => ⟨k ω (e.mono fun _ a b => a (.inl b)), k' ω (e.mono fun _ a b => a (.inr b))⟩⟩

def Often {α : Type*} [MeasurableSpace α] (μ : I → Measure α) (P : (I → α) → Prop) : Prop :=
  ∃ (A : I → Set α) (c : ℝ), 0 < c ∧ (∀ i, MeasurableSet (A i)) ∧ (∀ᶠ i in I.𝒰, c ≤ (μ i).real (A i)) ∧
    ∀ ω : I → α, (∀ᶠ i in I.𝒰, ω i ∈ A i) → P ω

end Index

class Adic (R : Type) [CommRing R] where
  L : ℕ
  one_lt : 1 < L
  squarefree : Squarefree L
  toZMod (n : ℕ) : R →+* ZMod (L ^ n)
  toZMod_eq_zero (n x) : toZMod n x = 0 ↔ (L : R) ^ n ∣ x
  complete : IsAdicComplete (Ideal.span {(L : R)}) R
  regular {m : ℤ} {x : R} : m ≠ 0 → (m : R) * x = 0 → x = 0

instance (ℓ : ℕ) [h : Fact ℓ.Prime] : Adic ℤ_[ℓ] where
  L := ℓ
  one_lt := h.out.one_lt
  squarefree := h.out.squarefree
  toZMod := PadicInt.toZModPow
  toZMod_eq_zero n x := by rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  complete := PadicInt.maximalIdeal_eq_span_p (p := ℓ) ▸ inferInstance
  regular hm e := (mul_eq_zero.1 e).resolve_left (Int.cast_ne_zero.2 hm)

variable (R : Type) [CommRing R] [Adic R] (M : Type) [AddCommGroup M] [Module R M]
  {M' : Type} [AddCommGroup M'] [Module R M']

def mults (n : ℕ) : Submodule R M := LinearMap.range ((Adic.L R : R) ^ n • LinearMap.id : M →ₗ[R] M)

theorem mem_mults {n : ℕ} {x : M} : x ∈ mults R M n ↔ ∃ y, (Adic.L R : R) ^ n • y = x := Iff.rfl

abbrev Res (n : ℕ) : Type := M ⧸ mults R M n

def Res.down (n n' : ℕ) : Res R M n →+ Res R M n' :=
  if h : n' ≤ n then (Submodule.mapQ _ _ LinearMap.id <| by
    rintro _ ⟨y, rfl⟩
    exact ⟨(Adic.L R : R) ^ (n - n') • y, by simp [smul_smul, ← pow_add, h]⟩).toAddMonoidHom else 0

variable {R M} in
def Res.map (n : ℕ) (f : M →ₗ[R] M') : Res R M n →+ Res R M' n :=
  (Submodule.mapQ _ _ f <| by rintro _ ⟨y, rfl⟩; exact ⟨f y, by simp⟩).toAddMonoidHom

variable {R} in
def Res.val {n : ℕ} (x : Res R R n) : ℕ := (Adic.toZMod n (Quotient.out x : R)).val

end ShtukaTheory
