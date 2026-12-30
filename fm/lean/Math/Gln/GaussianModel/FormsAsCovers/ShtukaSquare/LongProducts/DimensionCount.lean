import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.PartialFractions
import Gln.GaussianModel.MaassForms.Variety.IntersectionForm.SharpSubvarieties

noncomputable section

namespace FormsAsCovers.Blur.Long.Padded
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Cycles Filter Topology Evens

variable {I : Type} {Ω : Lin} [Tensor Ω] {𝕜 : SubField Ω} {𝓕 : Padded 𝕜 I} {X Y V : I → Sys Ω} {s : ℕ}

class Grows (𝓕 : Padded 𝕜 I) : Prop where
  out (s : ℕ) {X Y : I → Sys Ω} : 𝓕.Bounded X → 𝓕.Bounded Y → ∃ (c : ℝ) (d : ℕ), ∀ j ≥ (1 : ℕ), 𝓕.dimOver s (X * Y ^ j) ≤ c * j ^ d

variable (𝓕)

def bounded : Submonoid (I → Sys Ω) := ⟨⟨{X | 𝓕.Bounded X}, Bounded.mul⟩, Bounded.one⟩

def same : Con (bounded 𝓕) where
  r X Y := ∀ s M, 𝓕.Bounded M → 𝓕.dimOver s (X * M) = 𝓕.dimOver s (Y * M)
  iseqv := ⟨fun _ _ _ _ => rfl, fun h s M m => (h s M m).symm, fun h k s M m => (h s M m).trans (k s M m)⟩
  mul' {_ Y Z _} h k s M m := by
    simp only [Submonoid.coe_mul, mul_assoc]
    rw [h s _ (.mul Z.2 m), mul_left_comm, k s _ (.mul Y.2 m), mul_left_comm]

def Dims : Type := Additive (same 𝓕).Quotient

instance : AddCommMonoid (Dims 𝓕) := inferInstanceAs (AddCommMonoid (Additive _))

open Classical in
def dims (X : I → Sys Ω) : Dims 𝓕 := if h : 𝓕.Bounded X then Additive.ofMul ((same 𝓕).mk' ⟨X, h⟩) else 0

variable {𝓕}

def Dims.dim (s : ℕ) : Dims 𝓕 → ℝ :=
  Quotient.lift (fun X : bounded 𝓕 => 𝓕.dimOver s X) fun _ _ (h : same 𝓕 _ _) => by simpa using h s 1 .one

theorem dims_of (x : 𝓕.Bounded X) : dims 𝓕 X = (same 𝓕).mk' ⟨X, x⟩ := dite_eq_left x

theorem dims_mul (x : 𝓕.Bounded X) (y : 𝓕.Bounded Y) : dims 𝓕 X + dims 𝓕 Y = dims 𝓕 (X * Y) := by
  rw [dims_of x, dims_of y, dims_of (x.mul y)]; rfl

@[simp] theorem dims_one : dims 𝓕 1 = 0 := dims_of .one

theorem dims_pow (x : 𝓕.Bounded X) (j : ℕ) : j • dims 𝓕 X = dims 𝓕 (X ^ j) := by
  induction j <;> simp [*, succ_nsmul, pow_succ, dims_mul (x.pow _) x]

theorem dim_dims (x : 𝓕.Bounded X) : (dims 𝓕 X).dim s = 𝓕.dimOver s X := by rw [dims_of x]; rfl

theorem forall_dims {P : Dims 𝓕 → Prop} : (∀ Z, P Z) ↔ ∀ X, 𝓕.Bounded X → P (dims 𝓕 X) :=
  ⟨fun h _ _ => h _, fun h => Quotient.ind fun X => (show dims 𝓕 X = ⟦X⟧ from dims_of X.2) ▸ h X X.2⟩

theorem Dims.exists_eq (Z : Dims 𝓕) : ∃ X, 𝓕.Bounded X ∧ dims 𝓕 X = Z := by revert Z; exact forall_dims.2 fun X x => ⟨X, x, rfl⟩

theorem dims_le_iff (x : 𝓕.Bounded X) (y : 𝓕.Bounded Y) :
    (∀ M, (dims 𝓕 X + M).dim s ≤ (dims 𝓕 Y + M).dim s) ↔ ∀ M, 𝓕.Bounded M → 𝓕.dimOver s (X * M) ≤ 𝓕.dimOver s (Y * M) := by
  simp +contextual only [forall_dims, dims_mul, dim_dims, Bounded.mul, x, y]

theorem leastGrowth_dims (v : 𝓕.Bounded V) (x : 𝓕.Bounded X) : leastGrowth (Dims.dim s) (dims 𝓕 V) (dims 𝓕 X) = 𝓕.residues s V X := by
  symm
  unfold residues leastGrowth
  refine Function.Surjective.iInf_congr (fun Y => ⟨dims 𝓕 Y.1, (dims_le_iff x Y.2.1).2 Y.2.2⟩) ?_ fun Y => ?_
  · rintro ⟨Z, h⟩
    obtain ⟨Y, y, rfl⟩ := Z.exists_eq
    exact ⟨⟨Y, y, (dims_le_iff x y).1 h⟩, rfl⟩
  · simp only [dims_mul, dim_dims, Bounded.mul, v, Y.2.1]

variable [Complete Ω] [𝓕.Grows]

variable (𝓕) in
theorem exists_count : ∃ C : Count ℕ (Dims 𝓕), C.dim = Dims.dim := by
  choose r b e using Dims.exists_eq (𝓕 := 𝓕)
  choose B z f using fun N => exists_steps (b N)
  replace f N := areFractions (b N) (z N) (f N)
  refine ⟨⟨Dims.dim, fun N m => dims 𝓕 (B N m), fun s X => ?_, fun s X Y => ?_, fun s X N => ?_, fun s N X m => ?_, fun s N X m => ?_,
    fun s N N' X m L j p q => ?_⟩, rfl⟩
  on_goal 1 => have := dimOver_nonneg (s := s) (b X)
  on_goal 2 => have := dimOver_le_mul (s := s) (b X) (b Y)
  on_goal 3 => obtain ⟨c, d, this⟩ := Grows.out s (b X) (b N); use c, d
  on_goal 4 => have := (f N).dim_le s m (b X)
  on_goal 5 => have := (f N).le_dim s m (b X)
  on_goal 6 => have := (f N).gaps s j (b X) (b N') p q
  all_goals simpa (maxDischargeDepth := 6) only [← dim_dims, ← leastGrowth_dims, ← dims_mul, ← dims_pow, Bounded.mul, Bounded.pow, b, (f _).bounded, e] using this

variable (𝓕) in
def count : Count ℕ (Dims 𝓕) := (exists_count 𝓕).choose

@[simp] theorem count_dim : (count 𝓕).dim = Dims.dim := (exists_count 𝓕).choose_spec

theorem count_le (x : 𝓕.Bounded X) (y : 𝓕.Bounded Y) :
    (count 𝓕).IsCoveredInDimension s (dims 𝓕 X) (dims 𝓕 Y) ↔ ∀ M, 𝓕.Bounded M → 𝓕.dimOver s (X * M) ≤ 𝓕.dimOver s (Y * M) := by
  rw [Count.IsCoveredInDimension, count_dim, dims_le_iff x y]

theorem dims_eq (x : 𝓕.Bounded X) (y : 𝓕.Bounded Y) (h : ∀ s, (count 𝓕).IsCoveredInDimension s (dims 𝓕 X) (dims 𝓕 Y))
    (k : ∀ s, (count 𝓕).IsCoveredInDimension s (dims 𝓕 Y) (dims 𝓕 X)) : dims 𝓕 X = dims 𝓕 Y := by
  rw [dims_of x, dims_of y]
  exact (same 𝓕).eq.2 fun s M m => ((count_le x y).1 (h s) M m).antisymm ((count_le y x).1 (k s) M m)

end FormsAsCovers.Blur.Long.Padded
