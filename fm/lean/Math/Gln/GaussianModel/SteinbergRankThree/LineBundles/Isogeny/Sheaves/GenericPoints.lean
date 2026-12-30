import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.EntireFunctions
import Mathlib.Order.Filter.CountableInter
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
namespace SteinbergRankThree.Isogeny
open Filter
variable {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedAddCommGroup Q] [NormedSpace ℂ Q]

variable (P) in
def generic : Filter P := countableGenerate {s | ∃ f : P → ℂ, Differentiable ℂ f ∧ f ≠ 0 ∧ s = {x | f x ≠ 0}}

instance : CountableInterFilter (generic P) := by unfold generic; infer_instance

theorem le_generic {l : Filter P} [CountableInterFilter l] (h : ∀ f : P → ℂ, Differentiable ℂ f → ∀ a, f a ≠ 0 → ∀ᶠ x in l, f x ≠ 0) :
    l ≤ generic P :=
  le_countableGenerate_iff_of_countableInterFilter.2 fun _ ⟨f, d, n, e⟩ => e ▸ (Function.ne_iff.1 n).elim (h f d)

theorem residual_le_generic : residual P ≤ generic P :=
  le_generic fun _ d a n => residual_of_dense_open (isOpen_ne_fun d.continuous continuous_const) (dense_ne_zero d (Function.ne_iff.2 ⟨a, n⟩))

theorem dense_of_generic [FiniteDimensional ℂ P] {p : P → Prop} (h : ∀ᶠ x in generic P, p x) : Dense {x | p x} :=
  have := FiniteDimensional.complete ℂ P
  dense_of_mem_residual (residual_le_generic h)

instance [FiniteDimensional ℂ P] : (generic P).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ h => (dense_of_generic h).nonempty

theorem generic_ne_zero {f : P → ℂ} (h : Differentiable ℂ f) (n : f ≠ 0) : ∀ᶠ x in generic P, f x ≠ 0 := CountableGenerateSets.basic ⟨f, h, n, rfl⟩

theorem generic_ne_zero_of {f : P → ℂ} (h : Differentiable ℂ f) (a : P) (n : f a ≠ 0) : ∀ᶠ x in generic P, f x ≠ 0 :=
  generic_ne_zero h (Function.ne_iff.2 ⟨a, n⟩)

theorem generic_ne (a : ℂ) : ∀ᶠ y in generic ℂ, y ≠ a := by
  simpa [sub_eq_zero] using generic_ne_zero_of (f := (· - a)) (by fun_prop) (a + 1) (by simp)

theorem generic_line {p : ℂ → Prop} : (∀ᶠ y in generic ℂ, p y) ↔ {y | ¬p y}.Countable := by
  refine ⟨fun h => ?_, fun h => ((eventually_countable_ball h).2 fun a _ => generic_ne a).mono fun y k => by_contra fun n => k y n rfl⟩
  obtain ⟨S, s, c, l⟩ := mem_countableGenerate_iff.1 h
  refine (c.biUnion (t := fun s _ => sᶜ) fun t m => ?_).mono fun y n => by simpa using mt (@l y) n
  obtain ⟨f, d, n, rfl⟩ := s m
  simpa [Set.compl_def] using countable_zeros d n

theorem tendsto_generic {φ : Q → P} (h : Differentiable ℂ φ) (s : φ.Surjective) : Tendsto φ (generic Q) (generic P) :=
  le_generic fun _ d => s.forall.2 (generic_ne_zero_of (d.comp h))

theorem generic_steps {α β : Type} {l : Filter α} {l' : Filter β} [CountableInterFilter l] [CountableInterFilter l'] (φ : α → β → P) {p : P → Prop}
    (k : ∀ f : P → ℂ, Differentiable ℂ f → ∀ a, f a ≠ 0 → ∀ᶠ x in l, ∀ᶠ y in l', f (φ x y) ≠ 0) (h : ∀ᶠ z in generic P, p z) :
    ∀ᶠ x in l, ∀ᶠ y in l', p (φ x y) := by
  obtain ⟨S, s, c, i⟩ := mem_countableGenerate_iff.1 h
  suffices ∀ᶠ x in l, ∀ᶠ y in l', ∀ t ∈ S, φ x y ∈ t from this.mono fun _ h => h.mono fun _ h => i h
  simp only [eventually_countable_ball c]
  intro t m
  obtain ⟨f, d, n, rfl⟩ := s m
  exact (Function.ne_iff.1 n).elim (k f d)

theorem generic_curry {p : P × Q → Prop} (h : ∀ᶠ z in generic (P × Q), p z) : ∀ᶠ x in generic P, ∀ᶠ y in generic Q, p (x, y) :=
  generic_steps _ (fun f d a n => (generic_ne_zero_of (f := fun x => f (x, a.2)) (by fun_prop) a.1 n).mono fun x =>
    generic_ne_zero_of (f := fun y => f (x, y)) (by fun_prop) a.2) h

theorem generic_along {p : P → Prop} {v : Q → P} (d : Differentiable ℂ v) (h : ∀ᶠ x in generic P, p x) :
    ∀ᶠ x in generic P, ∀ᶠ y in generic Q, p (x + v y) :=
  generic_curry ((tendsto_generic (φ := fun z : P × Q => z.1 + v z.2) (by fun_prop) fun x => ⟨(x - v 0, 0), by simp⟩).eventually h)
