import Gln.GaussianModel.Ramanujan.FormalSchemes.LocalSystems

namespace RamanujanBound.Formal.Space
open TopologicalSpace Filter Topology
open MvPowerSeries (C order min_order_le_add le_order_mul)
variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k] {𝔛 : Space k p} {R R' : Type} [Ring R] [Algebra k R]
  [Ring R'] [Algebra k R'] {l m n : ℤ} {x : 𝔛.Z}

theorem scalar_comm (φ : 𝔛.Series) (t : 𝔛.SeriesOver R) : Commute (𝔛.scalar R φ) t := by
  ext α
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, ← Finsupp.sum_antidiagonal_swap α fun a b => t.coeff b * (𝔛.scalar R φ).coeff a]
  simp [Algebra.commutes]

theorem scalar_left_comm (φ : 𝔛.Series) (s t : 𝔛.SeriesOver R) : 𝔛.scalar R φ * (s * t) = s * (𝔛.scalar R φ * t) := (scalar_comm φ s).left_comm t

theorem le_order_add {N : ℕ∞} {s t : 𝔛.SeriesOver R} (a : N ≤ s.order) (b : N ≤ t.order) : N ≤ (s + t).order := (le_min a b).trans min_order_le_add
theorem le_order_mul_left {N : ℕ∞} {t : 𝔛.SeriesOver R} (s) (a : N ≤ t.order) : N ≤ (s * t).order := (le_add_left a).trans le_order_mul
theorem le_order_mul_right {N : ℕ∞} {s : 𝔛.SeriesOver R} (t) (a : N ≤ s.order) : N ≤ (s * t).order := (le_add_right a).trans le_order_mul

variable {F G : 𝔛.Z → 𝔛.SeriesOver R}

theorem IsGermOver.of_mem (h : F ∈ 𝔛.sums R n x) : 𝔛.IsGermOver n x F := fun _ => ⟨F, h, by simp⟩

namespace IsGerm
variable {f g : 𝔛.Z → 𝔛.Series}

theorem taylor {a : 𝔛.O ⊤} (h : a ∈ 𝔛.deg ⊤ n) : 𝔛.IsGerm n x (𝔛.taylor · a) := ⟨⊤, trivial, a, h, fun _ _ => rfl⟩
theorem zero : 𝔛.IsGerm n x fun _ => 0 := by simpa using taylor (x := x) (zero_mem (𝔛.deg ⊤ n))
theorem const (c : k) : 𝔛.IsGerm 0 x fun _ => algebraMap k _ c := by simpa using taylor (x := x) (SetLike.algebraMap_mem_graded (𝔛.deg ⊤) c)

theorem congr (h : 𝔛.IsGerm n x f) (e : f =ᶠ[𝓝 x] g) : 𝔛.IsGerm n x g := by
  obtain ⟨U, u, a, m, h⟩ := h
  obtain ⟨V, e, o, v⟩ := eventually_nhds_iff.1 e
  exact ⟨U ⊓ ⟨V, o⟩, ⟨u, v⟩, _, 𝔛.res_mem inf_le_left m, fun y i => by rw [series_res, h, e y i.2]⟩

theorem eventually (h : 𝔛.IsGerm n x f) : ∀ᶠ y in 𝓝 x, 𝔛.IsGerm n y f :=
  let ⟨U, u, h⟩ := h; (U.2.eventually_mem u).mono fun _ v => ⟨U, v, h⟩

theorem add : 𝔛.IsGerm n x f → 𝔛.IsGerm n x g → 𝔛.IsGerm n x fun y => f y + g y := fun ⟨U, u, _, a, e⟩ ⟨V, v, _, b, e'⟩ =>
  ⟨U ⊓ V, ⟨u, v⟩, _, add_mem (𝔛.res_mem inf_le_left a) (𝔛.res_mem inf_le_right b), by simp [e, e']⟩

theorem mul : 𝔛.IsGerm m x f → 𝔛.IsGerm n x g → 𝔛.IsGerm (m + n) x fun y => f y * g y := fun ⟨U, u, _, a, e⟩ ⟨V, v, _, b, e'⟩ =>
  ⟨U ⊓ V, ⟨u, v⟩, _, SetLike.mul_mem_graded (𝔛.res_mem inf_le_left a) (𝔛.res_mem inf_le_right b), by simp [e, e']⟩

theorem tmul (h : 𝔛.IsGerm n x f) (r : R) : 𝔛.IsGermOver n x fun y => C r * 𝔛.scalar R (f y) := .of_mem (AddSubmonoid.subset_closure ⟨r, f, h, rfl⟩)
theorem scalar (h : 𝔛.IsGerm n x f) : 𝔛.IsGermOver n x fun y => 𝔛.scalar R (f y) := by simpa using h.tmul (1 : R)

end IsGerm

namespace IsGermOver

theorem of_near (h : ∀ N : ℕ, ∃ G : 𝔛.Z → 𝔛.SeriesOver R, 𝔛.IsGermOver n x G ∧ ∀ᶠ y in 𝓝 x, N ≤ (F y - G y).order) : 𝔛.IsGermOver n x F := fun N =>
  let ⟨_, g, a⟩ := h N; let ⟨H, i, b⟩ := g N; ⟨H, i, (a.and b).mono fun _ h => by simpa using le_order_add h.1 h.2⟩

theorem congr (h : 𝔛.IsGermOver n x F) (e : F =ᶠ[𝓝 x] G) : 𝔛.IsGermOver n x G := of_near fun _ => ⟨F, h, e.mono fun _ e => by simp [e]⟩
theorem zero : 𝔛.IsGermOver (R := R) n x fun _ => 0 := of_mem (zero_mem _)
theorem const (c : R) : 𝔛.IsGermOver 0 x fun _ => C c := by simpa using (IsGerm.const (x := x) 1).tmul c

theorem add (h : 𝔛.IsGermOver n x F) (h' : 𝔛.IsGermOver n x G) : 𝔛.IsGermOver n x fun y => F y + G y := fun N =>
  let ⟨_, f, a⟩ := h N; let ⟨_, g, b⟩ := h' N
  ⟨_, add_mem f g, (a.and b).mono fun _ h => by simpa [add_sub_add_comm] using le_order_add h.1 h.2⟩

theorem sum {ι : Type*} {s : Finset ι} {F : ι → 𝔛.Z → 𝔛.SeriesOver R} (h : ∀ i ∈ s, 𝔛.IsGermOver n x (F i)) :
    𝔛.IsGermOver n x fun y => ∑ i ∈ s, F i y := by
  simpa only [Finset.sum_fn] using Finset.sum_induction F (𝔛.IsGermOver n x) (fun _ _ => add) zero h

theorem map (h : 𝔛.IsGermOver m x F) (T : 𝔛.Z → 𝔛.SeriesOver R →+ 𝔛.SeriesOver R')
    (cont : ∀ N : ℕ, ∃ M : ℕ, ∀ y (t : 𝔛.SeriesOver R), M ≤ t.order → N ≤ (T y t).order)
    (tmul : ∀ r f, 𝔛.IsGerm m x f → 𝔛.IsGermOver n x fun y => T y (C r * 𝔛.scalar R (f y))) : 𝔛.IsGermOver n x fun y => T y (F y) :=
  of_near fun N => by
    obtain ⟨M, c⟩ := cont N
    obtain ⟨G, g, e⟩ := h M
    refine ⟨fun y => T y (G y), ?_, e.mono fun y e => by simpa using c y _ e⟩
    clear e
    induction g using AddSubmonoid.closure_induction with
    | mem _ i => obtain ⟨r, f, h, rfl⟩ := i; exact tmul r f h
    | zero => simpa using zero
    | add _ _ _ _ a b => simpa using a.add b

theorem mul (h : 𝔛.IsGermOver m x F) (h' : 𝔛.IsGermOver n x G) (e : m + n = l := by first | rfl | (push_cast; ring)) :
    𝔛.IsGermOver l x fun y => F y * G y :=
  h.map (fun y => .mulRight (G y)) (fun N => ⟨N, fun _ _ => le_order_mul_right _⟩) fun r f a =>
    h'.map (fun y => .mulLeft (C r * 𝔛.scalar R (f y))) (fun N => ⟨N, fun _ _ => le_order_mul_left _⟩) fun s g b => by
      simpa [e, (scalar_comm (𝔛 := 𝔛) _ (C s)).mul_mul_mul_comm] using (a.mul b).tmul (r * s)

theorem sub (h : 𝔛.IsGermOver n x F) (h' : 𝔛.IsGermOver n x G) : 𝔛.IsGermOver n x fun y => F y - G y := by
  simpa [sub_eq_add_neg] using h.add ((const (-1)).mul h' (zero_add n))

end IsGermOver

namespace LocalSystem
variable {𝒱 : 𝔛.LocalSystem R}

theorem IsRow.mul_left (h : 𝒱.IsRow n F) (h' : ∀ x, 𝔛.IsGermOver m x G) (e : m + n = l := by first | rfl | (push_cast; ring)) :
    𝒱.IsRow l fun y => G y * F y := fun x => by simpa only [mul_assoc] using (h' x).mul (h x) e

theorem IsColumn.mul_right (h : 𝒱.IsColumn m F) (h' : ∀ x, 𝔛.IsGermOver n x G) (e : m + n = l := by first | rfl | (push_cast; ring)) :
    𝒱.IsColumn l fun y => F y * G y := fun x => by simpa only [mul_assoc] using (h x).mul (h' x) e

theorem IsColumn.sum {ι : Type*} {s : Finset ι} {F : ι → 𝔛.Z → 𝔛.SeriesOver R} (h : ∀ i ∈ s, 𝒱.IsColumn n (F i)) :
    𝒱.IsColumn n fun y => ∑ i ∈ s, F i y := fun x => by simpa only [Finset.mul_sum] using IsGermOver.sum fun i m => h i m x

theorem IsRow.mul (h : 𝒱.IsRow m F) (h' : 𝒱.IsColumn n G) (x : 𝔛.Z) : 𝔛.IsGermOver (m + n) x fun y => F y * G y :=
  ((h x).mul (h' x)).congr <| .of_forall fun y => by beta_reduce; rw [mul_assoc, ← mul_assoc _ _ (G y), ← map_mul]; simp

end LocalSystem
end RamanujanBound.Formal.Space
