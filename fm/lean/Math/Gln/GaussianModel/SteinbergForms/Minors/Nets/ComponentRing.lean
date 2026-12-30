import Gln.GaussianModel.SteinbergForms.Minors.Nets.LaminationLines
import Gln.GaussianModel.SteinbergForms.Minors.Nets.NefWeightRatios
import Gln.GaussianModel.SteinbergForms.Minors.StandardChamber

noncomputable section
namespace SteinbergForms.Minors
open SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Picard SteinbergRankThree.Picard.Relations Function MvPolynomial Filter
open SteinbergRankThree.Bundles (IsUnitFn fine)
open scoped NNReal
variable [Datum] {ι α : Type} [Fintype ι] {μ ν κ μ' ν' E E' : Lines ι}

variable (ι) in
abbrev Poly : Type := MvPolynomial (Lines ι) ℝ

def Positive (μ : Lines ι) : Prop := ∀ g z, 0 < μ.1.ω g z

def Under (μ ν : Lines ι) : Prop := ∃ a b, Positive a ∧ Positive b ∧ (μ + a).1.Below (ν + b).1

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

theorem positive (h : Under μ ν) (p : Positive μ) : Positive ν := fun g z =>
  let ⟨_, _, a, _, h⟩ := h; pos_of_mul_pos_left (pos_of_below h (p.add a g z)) zero_le

end Under

variable (ι) in
structure Germ where
  𝒰 : Ultrafilter (ι → LeafGroup)
  bounded : ∃ C ∈ 𝒰, IsCompact C
  v : ι → Fin 2 → Fin (m + 1)

namespace Germ
variable (o : Germ ι)

def star : Set (ι → Hs₂) := {z | ∀ a i, z a i ∈ Hs.star (o.v a i)}

theorem star_subset : o.star ⊆ region _ 2 := fun _ h => mem_region_pi.2 fun a => mem_region_pi.2 fun i => Hs.star_subset _ (h a i)

inductive Relation : Poly ι → Prop
  | add (μ ν : Lines ι) : Relation (X (μ + ν) - X μ - X ν)
  | apart {k : ℕ} (μ ν : Fin k → Lines ι) (f : Fin k → (ι → Hs₂) → Cl) : (∀ i, IsFn ⊥ (f i)) → (∀ i, Positive (ν i) ∨ IsUnitFn (f i)) →
    (∀ᶠ g in o.𝒰, ∀ z ∈ o.star, (∀ i, ‖f i z‖₊ * (ν i).1.ω g z ≤ (μ i).1.ω g z) ∧ ∃ i, ‖f i z‖₊ * (ν i).1.ω g z = (μ i).1.ω g z) →
      Relation (∏ i, (X (μ i) - X (ν i)))

def ideal : Ideal (Poly ι) := .span {x | o.Relation x}

def R : Type := Poly ι ⧸ o.ideal

instance : CommRing o.R := inferInstanceAs (CommRing (Poly ι ⧸ o.ideal))

instance : Algebra ℝ o.R := inferInstanceAs (Algebra ℝ (Poly ι ⧸ o.ideal))

def res : Poly ι →ₐ[ℝ] o.R := Ideal.Quotient.mkₐ ℝ o.ideal

theorem res_eq_zero {x} : o.res x = 0 ↔ x ∈ o.ideal := Ideal.Quotient.eq_zero_iff_mem

theorem exists_fine {p : Set (ι → LeafGroup) → Prop} (h : ∀ᶠ Z in fine _, p Z) {W} (w : W ∈ o.𝒰) :
    ∃ Z ∈ o.𝒰, MeasurableSet Z ∧ IsCompact (closure Z) ∧ p Z ∧ ∃ g ∈ Z, g ∈ W := by
  classical
  obtain ⟨C, u, c⟩ := o.bounded
  obtain ⟨k, Z, -, rfl, h⟩ := SteinbergRankThree.Bundles.exists_fine_partition h c .rfl c.measurableSet
  obtain ⟨j, u⟩ := (Ultrafilter.eventually_exists_iff (P := fun j g => g ∈ Z j)).1 (mem_of_superset u fun _ => Set.mem_iUnion.1)
  exact ⟨Z j, u, (h j).1, c.closure_of_subset (Set.subset_iUnion Z j), (h j).2.2, (u.and w).exists⟩

def line : Lines ι →+ o.R := .mk' (fun μ => o.res (X μ)) fun μ ν => by
  simpa [sub_sub, sub_eq_zero] using o.res_eq_zero.2 (Ideal.subset_span (.add μ ν))

@[simp] theorem res_X (μ) : o.res (X μ) = o.line μ := rfl

def Has (E : Lines ι) (ρ : (ι → Hs₂) → ℝ≥0) (c : o.R) : Prop := ∃ μ ν, Positive ν ∧ (E = 0 → Positive μ) ∧ Under μ E ∧ Under E μ ∧
  c = o.line μ - o.line ν ∧ ∀ᶠ g in o.𝒰, ∀ z ∈ o.star, μ.1.ω g z = ρ z * ν.1.ω g z

variable {o} {ρ τ : (ι → Hs₂) → ℝ≥0} {c d : o.R}

theorem Has.congr (h : o.Has E ρ c) (e : Set.EqOn ρ τ o.star) : o.Has E τ c :=
  let ⟨μ, ν, p, q, a, b, x, h⟩ := h; ⟨μ, ν, p, q, a, b, x, h.mono fun _ h z m => e m ▸ h z m⟩

theorem has_line (h : ∀ᶠ g in o.𝒰, Set.EqOn (μ.1.ω g) ρ o.star) : o.Has μ ρ (o.line μ) :=
  ⟨μ, 0, .zero, (· ▸ .zero), .rfl, .rfl, by simp, by simpa [Set.EqOn] using h⟩

theorem has_positive (p : Positive μ) (h : ∀ᶠ g in o.𝒰, Set.EqOn (μ.1.ω g) ρ o.star) : o.Has 0 ρ (o.line μ) :=
  ⟨μ, 0, .zero, fun _ => p, .of_positive p .zero, .of_positive .zero p, by simp, by simpa [Set.EqOn] using h⟩

theorem Has.one : o.Has 0 (fun _ => 1) 0 := by simpa using has_positive (o := o) .zero (ρ := fun _ => 1) (by simp [Set.EqOn])

theorem Has.mul : o.Has E ρ c → o.Has 0 τ d → o.Has E (fun z => ρ z * τ z) (c + d) := fun ⟨_, _, p, q, a, b, x, h⟩ ⟨_, _, p', q', a', b', y, k⟩ =>
  ⟨_, _, p.add p', fun e => (q e).add (q' rfl), by simpa using a.add a', by simpa using b.add b', by simp [x, y]; ring, by
    filter_upwards [h, k] with g h k z m; simp [h z m, k z m]; ring⟩

theorem Has.div : o.Has E (ρ * τ) c → o.Has 0 τ d → o.Has E ρ (c - d) := fun ⟨_, _, p, q, a, b, x, h⟩ ⟨_, _, p', q', _, _, y, k⟩ =>
  ⟨_, _, p.add (q' rfl), fun e => (q e).add p', by simpa using a.add (.of_positive p' .zero), by simpa using b.add (.of_positive .zero p'),
    by simp [x, y]; ring, by filter_upwards [h, k] with g h k z m; simp [h z m, k z m]; ring⟩

theorem prod_eq_zero [Fintype α] {E E' : α → Lines ι} {ρ τ : α → _} {c d : α → o.R} {f : α → (ι → Hs₂) → Cl}
    (h : ∀ i, o.Has (E i) (ρ i) (c i)) (k : ∀ i, o.Has (E' i) (τ i) (d i)) (fn : ∀ i, IsFn ⊥ (f i)) (u : ∀ i, E' i = 0 ∨ IsUnitFn (f i))
    (e : ∀ z ∈ o.star, (∀ i, ‖f i z‖₊ * τ i z ≤ ρ i z) ∧ ∃ i, ‖f i z‖₊ * τ i z = ρ i z) : ∏ i, (c i - d i) = 0 := by
  choose μ ν p _ _ _ x h using h
  choose μ' ν' _ q _ _ y k using k
  have t := (Fintype.equivFin α).symm
  convert o.res_eq_zero.2 (Ideal.subset_span (.apart ((μ + ν') ∘ t) ((μ' + ν) ∘ t) (f ∘ t) (fun _ => fn _)
    (fun i => (u _).imp_left fun e => (q _ e).add (p _)) ?_)) using 1
  · rw [map_prod, ← t.prod_comp]; congr with i; simp [x, y]; ring
  filter_upwards [eventually_all.2 h, eventually_all.2 k] with g h k z l
  have A (i) : ((μ + ν') i).1.ω g z = ρ i z * (ν i + ν' i).1.ω g z := by simp [h i z l, mul_assoc]
  have B (i) : ((μ' + ν) i).1.ω g z = τ i z * (ν i + ν' i).1.ω g z := by simp [k i z l]; ring
  simp only [comp_apply, A, B, ← mul_assoc]
  exact (e z l).imp (fun e i => by grw [e]) fun ⟨i, e⟩ => ⟨t.symm i, by rw [t.apply_symm_apply, e]⟩

theorem Has.eq_of_unit (h : o.Has E ρ c) (k : o.Has E' τ d) {f} (u : IsUnitFn f) (e : ∀ z ∈ o.star, ‖f z‖₊ * τ z = ρ z) : c = d := by
  simpa [sub_eq_zero] using prod_eq_zero (α := Unit) (fun _ => h) (fun _ => k) (fun _ => u.1) (fun _ => .inr u) fun z s => ⟨fun _ => (e z s).le, (), e z s⟩

theorem Has.unique (h : o.Has E ρ c) (k : o.Has E' ρ d) : c = d := h.eq_of_unit k .one (by simp)

theorem exists_has (h : ∀ R, ∀ᶠ g in o.𝒰, ∃ ρ, Set.EqOn ρ τ o.star ∧ Ratio R ρ ∧ Dom R ρ (E.1.ω g) ∧ Dom R (E.1.ω g) ρ) : ∃ c, o.Has E τ c := by
  obtain ⟨R, ex⟩ := (exists_of_comparable (admissible_closed (ι := ι)) 2).exists
  obtain ⟨Z, mem, meas, bdd, ⟨al, s⟩, g₀, m₀, ρ, e, ⟨κ, a, p, b⟩, u, l⟩ :=
    o.exists_fine ((SteinbergRankThree.Bundles.fine_alone (P := ι → Hs₂) (Γ := ι → Γ) (H := ι → LeafGroup) R).and (E.1.step R).fine) (h R)
  have key {E : Lines ι} {ρ τ} (n : SemiOn R ρ) (e : ∀ g ∈ Z, ∀ z ∈ region _ R, E.1.ω g z = τ z) : Dom R ρ τ → Dom R τ ρ → ∃ c, o.Has E ρ c := by
    rintro ⟨A, u⟩ ⟨B, l⟩
    obtain ⟨μ, a, ν, b, k, p, e⟩ := ex E E.2 (C := A ⊔ B) ⟨meas, bdd, al⟩ n fun g i z j => by
      rw [e g i z j]; exact ⟨by grw [← le_sup_left, u z j], by grw [← le_sup_right, l z j]⟩
    have u : Under E ⟨μ, a⟩ := ⟨⟨ν, b⟩, 0, p, .zero, by simpa using k.2⟩
    exact ⟨_, ⟨μ, a⟩, ⟨ν, b⟩, p, fun e => u.positive (e ▸ .zero), ⟨0, ⟨ν, b⟩, .zero, p, by simpa using k.1⟩, u, rfl,
      Eventually.mono mem fun g i z j => e g i z (o.star_subset j)⟩
  obtain ⟨c, x⟩ := key (E := E) (τ := E.1.ω g₀) b (fun g i z j => congrFun (s g i g₀ m₀) ⟨z, j⟩) (by simpa using u.mul (dom_one a))
    (by simpa using l.mul (one_dom a p))
  obtain ⟨d, y⟩ := key (E := 0) a (fun _ _ _ _ => rfl) (dom_one a) (one_dom a p)
  exact ⟨_, (x.div y).congr e⟩

theorem exists_has_zero (h : ∀ R, Ratio R ρ) (p : ∀ z, 0 < ρ z) : ∃ c, o.Has 0 ρ c := exists_has fun R => .of_forall fun _ =>
  ⟨ρ, fun _ _ => rfl, h R, (h R).dom, ((h R).inv p).dom.imp fun C l z r => by simpa [inv_le_iff_one_le_mul₀ (p z)] using l z r⟩

end Germ
end SteinbergForms.Minors
