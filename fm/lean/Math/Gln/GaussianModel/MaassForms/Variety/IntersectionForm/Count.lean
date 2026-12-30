import Gln.GaussianModel.MaassForms.Variety.Divisor.PartialFractionsExistence
import Gln.GaussianModel.MaassForms.Variety.StableHull.Basic
import Gln.GaussianModel.MaassForms.Variety.Cut.Main
import Gln.GaussianModel.MaassForms.Variety.IntersectionForm.Cycle

namespace Maass.Cycles
open GaussianFoundations GaussianFoundations.Galois Filter Topology Varieties
open scoped Nat
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  [DecidableEq ι] {X Y V : ∀ n, Sys (Ω n)} {s : Finset ι} {i : ι} {δ : ℝ}

theorem exists_growth (x : 𝓕.Bounded X) (y : 𝓕.Bounded Y) (s) : ∃ c : ℝ, ∀ j ≥ (1 : ℕ), 𝓕.dimOver s (X * Y ^ j) ≤ c * j ^ s.card := by
  obtain ⟨E, a, e, p⟩ := x.incl
  obtain ⟨F, b, f, q⟩ := y.incl
  have o (j) := x.over.mul (y.over.pow j)
  have (j : ℕ) : 𝓕.Even (E * F ^ j) (a + j • b) ∧ 𝓕.Incl (X * Y ^ j) (E * F ^ j) := by
    induction j with
    | zero => simp [e, p]
    | succ j h =>
      simp only [pow_succ, succ_nsmul, ← mul_assoc, ← add_assoc]
      exact ⟨h.1.mul f, (h.2.mul_right y.over).trans (by simpa only [mul_comm (E * _)] using q.mul_right h.1.over)
        ((o j).mul y.over) (h.1.over.mul y.over) (h.1.over.mul f.over)⟩
  refine ⟨∏ i ∈ s, (a i + b i), fun j l => ((this j).2.dimOver_le (o j) (this j).1).trans ?_⟩
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  gcongr with i
  · exact fun i _ => (this j).1.deg_eq ▸ deg_nonneg ..
  · have := le_mul_of_one_le_right (e.deg_eq ▸ deg_nonneg E i : 0 ≤ a i) (Nat.one_le_cast.2 l)
    simp; linarith

theorem dimOver_erase_le (m : i ∈ s) (x : 𝓕.Bounded X) (y : 𝓕.Bounded Y) (h : ∀ M, 𝓕.Bounded M → 𝓕.dimOver s (X * M) ≤ 𝓕.dimOver s (Y * M)) :
    𝓕.dimOver (s.erase i) X ≤ 𝓕.dimOver (s.erase i) Y := by
  refine le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨E, a, e, u⟩ := y.incl
  obtain ⟨Λ, q, l, l'⟩ := ((x.hullOver_eq (s.erase i)).and ((eventually_ge_atTop 0).and (eventually_ge_atTop (2 * ∏ j ∈ s.erase i, a j)))).exists
  obtain ⟨D, b, d, d'⟩ := ((eventually_hullOver_le m y.over l p).and ((eventually_gt_atTop 0).and (eventually_ge_atTop (a i)))).exists
  obtain ⟨V, v⟩ := 𝓕.exists_box (Pi.single_nonneg.2 d.le : (0 : ι → ℝ) ≤ Pi.single i D)
  have : ∏ j ∈ s, (a + Pi.single i D : ι → ℝ) j ≤ D * Λ := by
    have : 0 ≤ ∏ j ∈ s.erase i, a j := Finset.prod_nonneg fun _ _ => e.deg_eq ▸ deg_nonneg ..
    rw [← Finset.mul_prod_erase _ _ m, Finset.prod_congr rfl (g := a) (by simp +contextual)]
    simp; nlinarith
  refine le_of_mul_le_mul_left ?_ d
  grw [← q, mul_hullOver_erase_le m x.over v l, (x.mul v.bounded).hullOver_le (by positivity), h V v.bounded,
    ← (u.mul_right v.even.over).hullOver_eq (y.over.mul v.even.over) (e.mul v.even) this, b V v, y.hullOver_le l]

theorem newton_dim (m : i ∈ s) (x : 𝓕.Bounded X) (v : 𝓕.Box V (Pi.single i δ)) : 𝓕.dimOver s X + δ * 𝓕.dimOver (s.erase i) X ≤ 𝓕.dimOver s (X * V) := by
  obtain ⟨Λ, p, q, l⟩ := ((x.hullOver_eq s).and ((x.hullOver_eq (s.erase i)).and (eventually_ge_atTop 0))).exists
  have : 0 ≤ δ := by simpa [v.even.deg_eq] using deg_nonneg (𝓕 := 𝓕) V i
  grw [← p, ← q, newton m x.over v l l, (x.mul v.bounded).hullOver_le (by positivity)]

variable (𝓕)

def bounded : Submonoid (∀ n, Sys (Ω n)) := ⟨⟨{X | 𝓕.Bounded X}, Bounded.mul⟩, Bounded.one⟩

def same : Con (bounded 𝓕) where
  r X Y := ∀ s M, 𝓕.Bounded M → 𝓕.dimOver s (X * M) = 𝓕.dimOver s (Y * M)
  iseqv := ⟨fun _ _ _ _ => rfl, fun h s M m => (h s M m).symm, fun h k s M m => (h s M m).trans (k s M m)⟩
  mul' {_ Y Z _} h k s M m := by
    simp only [Submonoid.coe_mul, mul_assoc]
    rw [h s _ (.mul Z.2 m), mul_left_comm, k s _ (.mul Y.2 m), mul_left_comm]

def Dims : Type := Additive (same 𝓕).Quotient

instance : AddCommMonoid (Dims 𝓕) := inferInstanceAs (AddCommMonoid (Additive _))

open Classical in
def dims (X : ∀ n, Sys (Ω n)) : Dims 𝓕 := if h : 𝓕.Bounded X then Additive.ofMul ((same 𝓕).mk' ⟨X, h⟩) else 0

variable {𝓕}

def Dims.dim (s : Finset ι) : Dims 𝓕 → ℝ :=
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

variable (𝓕) in
theorem exists_count : ∃ C : Count (Finset ι) (Dims 𝓕), C.dim = Dims.dim := by
  choose r b e using Dims.exists_eq (𝓕 := 𝓕)
  choose B f using fun N => exists_fractions (b N)
  refine ⟨⟨Dims.dim, fun N m => dims 𝓕 (B N m), fun s X => ?_, fun s X Y => ?_, fun s X N => ?_, fun s N X m => ?_, fun s N X m => ?_,
    fun s N N' X m L j p q => ?_⟩, rfl⟩
  on_goal 1 => have := dimOver_nonneg (s := s) (b X).over
  on_goal 2 => have := dimOver_le_mul (s := s) (b X) (b Y)
  on_goal 3 => obtain ⟨c, this⟩ := exists_growth (b X) (b N) s; use c, s.card
  on_goal 4 => have := (f N).dim_le s m (b X)
  on_goal 5 => have := (f N).le_dim s m (b X)
  on_goal 6 => have := (f N).gaps s j (b X) (b N') p q
  all_goals simpa (maxDischargeDepth := 6) only [← dim_dims, ← leastGrowth_dims, ← dims_mul, ← dims_pow, Bounded.mul, Bounded.pow, b, (f _).bounded, e] using this

variable (𝓕) in
def count : Count (Finset ι) (Dims 𝓕) := (exists_count 𝓕).choose

@[simp] theorem count_dim : (count 𝓕).dim = Dims.dim := (exists_count 𝓕).choose_spec

theorem count_le (x : 𝓕.Bounded X) (y : 𝓕.Bounded Y) :
    (count 𝓕).IsCoveredInDimension s (dims 𝓕 X) (dims 𝓕 Y) ↔ ∀ M, 𝓕.Bounded M → 𝓕.dimOver s (X * M) ≤ 𝓕.dimOver s (Y * M) := by
  rw [Count.IsCoveredInDimension, count_dim, dims_le_iff x y]

theorem dims_eq (x : 𝓕.Bounded X) (y : 𝓕.Bounded Y) (h : ∀ s, (count 𝓕).IsCoveredInDimension s (dims 𝓕 X) (dims 𝓕 Y))
    (k : ∀ s, (count 𝓕).IsCoveredInDimension s (dims 𝓕 Y) (dims 𝓕 X)) : dims 𝓕 X = dims 𝓕 Y := by
  rw [dims_of x, dims_of y]
  exact (same 𝓕).eq.2 fun s M m => ((count_le x y).1 (h s) M m).antisymm ((count_le y x).1 (k s) M m)

theorem count_newton (m : i ∈ s) (v : 𝓕.Box V (Pi.single i δ)) (X Y) (h : (count 𝓕).IsCoveredInDimension s X Y) :
    δ * (count 𝓕).dim (s.erase i) X ≤ (count 𝓕).dim s (Y + dims 𝓕 V) - (count 𝓕).dim s Y := by
  obtain ⟨X, x, rfl⟩ := X.exists_eq
  obtain ⟨Y, y, rfl⟩ := Y.exists_eq
  have : 0 ≤ δ := by simpa [v.even.deg_eq] using deg_nonneg (𝓕 := 𝓕) V i
  simp only [count_dim, dims_mul, dim_dims, Bounded.mul, x, y, v.bounded]
  grw [← newton_dim m y v, dimOver_erase_le m x y ((count_le x y).1 h), add_sub_cancel_left]

end
end Maass.Cycles
