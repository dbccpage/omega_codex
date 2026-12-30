import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.TropicalFunctions
import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Defs

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Lam Vertex Function MvPolynomial Filter
open scoped NNReal

variable [Datum] {ι : Type} [Fintype ι] {μ ν κ μ' ν' E E' : Lines ι}

@[simp] theorem Positive.zero : Positive (0 : Lines ι) := by simp [Positive]

theorem Positive.add (h : Positive μ) (k : Positive ν) : Positive (μ + ν) := fun g z => mul_pos (h g z) (k g z)

namespace Under

theorem of_below (h : μ.1.Below ν.1) : Under μ ν := ⟨0, 0, .zero, .zero, by simpa⟩

@[refl] theorem rfl : Under μ μ := .of_below .rfl

theorem of_positive (h : Positive μ) (k : Positive ν) : Under μ ν := ⟨ν, μ, k, h, by rw [add_comm]⟩

theorem add : Under μ ν → Under μ' ν' → Under (μ + μ') (ν + ν') := fun ⟨_, _, p, q, h⟩ ⟨_, _, r, s, k⟩ =>
  ⟨_, _, p.add r, q.add s, by rw [add_add_add_comm, add_add_add_comm ν]; exact h.add k⟩

theorem trans : Under μ ν → Under ν κ → Under μ κ := fun ⟨a, b, p, q, h⟩ ⟨c, d, r, s, k⟩ => ⟨_, _, p.add r, s.add q, by
  have x : (μ + a + c).1.Below (ν + b + c).1 := h.add .rfl
  rw [add_right_comm ν] at x; simp only [← add_assoc]; exact x.trans (k.add .rfl)⟩

end Under

variable (ι) in
structure Germ where
  𝒰 : Ultrafilter (ι → G)
  bounded : ∃ C ∈ 𝒰, IsCompact C
  v : Corner ι

namespace Germ

variable (o : Germ ι)

def ideal : Ideal (Poly ι) := .span {x | ∃ p : Piece ι, p.v = o.v ∧ p.Z ∈ o.𝒰 ∧ p.Relation x}

def R : Type := Poly ι ⧸ o.ideal

instance : CommRing o.R := inferInstanceAs (CommRing (Poly ι ⧸ o.ideal))

instance : Algebra ℝ o.R := inferInstanceAs (Algebra ℝ (Poly ι ⧸ o.ideal))

def res : Poly ι →ₐ[ℝ] o.R := Ideal.Quotient.mkₐ ℝ o.ideal

theorem res_eq_zero {x} : o.res x = 0 ↔ x ∈ o.ideal := Ideal.Quotient.eq_zero_iff_mem

theorem exists_piece {p : Set (ι → G) → Prop} (h : ∀ᶠ Z in Bundles.fine _, p Z) : ∃ q : Piece ι, q.v = o.v ∧ q.Z ∈ o.𝒰 ∧ p q.Z := by
  classical
  obtain ⟨C, m, c⟩ := o.bounded
  obtain ⟨S, s, h⟩ := h C c
  refine ⟨⟨C ∩ ⋂ A ∈ S, if A ∈ o.𝒰 then A else Aᶜ, o.v, c.measurableSet.inter (S.measurableSet_biInter fun A a => by split <;> simp [s A a]),
    c.closure_of_subset Set.inter_subset_left⟩, rfl, inter_mem m ((biInter_finset_mem _).2 fun A _ => ?_), h _ Set.inter_subset_left fun A a g x i g' y => ?_⟩
  · split; exacts [‹_›, Ultrafilter.compl_mem_iff_notMem.2 ‹_›]
  · have := Set.mem_iInter₂.1 x.2 A a; have := Set.mem_iInter₂.1 y.2 A a; grind

def line : Lines ι →+ o.R := .mk' (fun μ => o.res (X μ)) fun μ ν => by
  obtain ⟨q, a, b, -⟩ := o.exists_piece (eventually_true _)
  simpa [sub_sub, sub_eq_zero] using o.res_eq_zero.2 (Ideal.subset_span ⟨q, a, b, .add μ ν⟩)

@[simp] theorem res_X (μ) : o.res (X μ) = o.line μ := rfl

def Has (E : Lines ι) (ρ : (ι → Hs) → ℝ≥0) (c : o.R) : Prop := ∃ μ ν, Positive ν ∧ (E = 0 → Positive μ) ∧ Under μ E ∧ Under E μ ∧
  c = o.line μ - o.line ν ∧ ∀ᶠ g in o.𝒰, ∀ z ∈ o.v.star, μ.1.ω g z = ρ z * ν.1.ω g z

variable {o} {ρ τ : (ι → Hs) → ℝ≥0} {c d : o.R}

theorem Has.congr (h : o.Has E ρ c) (e : Set.EqOn ρ τ o.v.star) : o.Has E τ c :=
  let ⟨μ, ν, p, q, a, b, x, h⟩ := h; ⟨μ, ν, p, q, a, b, x, h.mono fun _ h z m => e m ▸ h z m⟩

theorem has_line (h : ∀ᶠ g in o.𝒰, Set.EqOn (μ.1.ω g) ρ o.v.star) : o.Has μ ρ (o.line μ) :=
  ⟨μ, 0, .zero, (· ▸ .zero), .rfl, .rfl, by simp, by simpa [Set.EqOn] using h⟩

theorem has_positive (p : Positive μ) (h : ∀ᶠ g in o.𝒰, Set.EqOn (μ.1.ω g) ρ o.v.star) : o.Has 0 ρ (o.line μ) :=
  ⟨μ, 0, .zero, fun _ => p, .of_positive p .zero, .of_positive .zero p, by simp, by simpa [Set.EqOn] using h⟩

theorem Has.one : o.Has 0 (fun _ => 1) 0 := by simpa using has_positive (o := o) .zero (ρ := fun _ => 1) (by simp [Set.EqOn])

theorem Has.mul : o.Has E ρ c → o.Has 0 τ d → o.Has E (fun z => ρ z * τ z) (c + d) := fun ⟨_, _, p, q, a, b, x, h⟩ ⟨_, _, p', q', a', b', y, k⟩ =>
  ⟨_, _, p.add p', fun e => (q e).add (q' rfl), by simpa using a.add a', by simpa using b.add b', by simp [x, y]; ring, by
    filter_upwards [h, k] with g h k z m; simp [h z m, k z m]; ring⟩

theorem prod_eq_zero {n : ℕ} {E E' : Fin n → Lines ι} {ρ τ : Fin n → _} {c d : Fin n → o.R} {f : Fin n → (ι → Hs) → Cl}
    (h : ∀ i, o.Has (E i) (ρ i) (c i)) (k : ∀ i, o.Has (E' i) (τ i) (d i)) (fn : ∀ i, IsFn ⊥ (f i)) (u : ∀ i, E' i = 0 ∨ f i = 1 ∧ Under (E' i) (E i))
    (e : ∀ z ∈ o.v.star, (∀ i, ‖f i z‖₊ * τ i z ≤ ρ i z) ∧ ∃ i, ‖f i z‖₊ * τ i z = ρ i z) : ∏ i, (c i - d i) = 0 := by
  choose μ ν p _ _ b x h using h
  choose μ' ν' p' q a _ y k using k
  obtain ⟨R, r⟩ := o.v.exists_region
  have S (μ : Fin n → Lines ι) := eventually_all.2 fun i => ((μ i).1.step R).fine
  obtain ⟨Z, v, m, s, t⟩ := o.exists_piece ((S (μ + ν')).and (S (μ' + ν)))
  obtain ⟨g₀, m₀, h, k⟩ := (Eventually.and m ((eventually_all.2 h).and (eventually_all.2 k))).exists
  convert o.res_eq_zero.2 (Ideal.subset_span ⟨Z, v, m, .apart (μ + ν') (μ' + ν) f fn (fun i => (u i).imp (fun e => (q i e).add (p i))
    (.imp_right fun u => (((a i).trans u).trans (b i)).add (.of_positive (p i) (p' i)))) fun g m z l => ?_⟩) using 1
  · rw [map_prod]; congr with i; simp [x, y]; ring
  · rw [v] at l
    have A (i) : ((μ + ν') i).1.ω g z = ρ i z * (ν i + ν' i).1.ω g₀ z := (congrFun (s i g m g₀ m₀) ⟨z, r l⟩).trans (by simp [h i z l, mul_assoc])
    have B (i) : ((μ' + ν) i).1.ω g z = τ i z * (ν i + ν' i).1.ω g₀ z := (congrFun (t i g m g₀ m₀) ⟨z, r l⟩).trans (by simp [k i z l]; ring)
    simp only [A, B, ← mul_assoc]
    exact (e z l).imp (fun e i => by grw [e]) (.imp fun i e => by rw [e])

end Germ

end SteinbergRankThree.Picard.Minors
