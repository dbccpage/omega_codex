import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Cocycle
import Gln.GaussianModel.SteinbergRankThree.Lamination.Defs

noncomputable section

namespace SteinbergRankThree.Lam

open Maass Half Filter Topology Set Function MeasureTheory
open scoped NNReal

macro "lamination_instances " P:term:max Γ:term:max H:term:max : tactic => `(tactic| (
  have t := IsLamination.transversal (P := $P) (Γ := $Γ) (H := $H)
  have := IsLamination.leafAction (P := $P) (Γ := $Γ) (H := $H); have := IsLamination.openPos (P := $P) (Γ := $Γ) (H := $H)
  have := t.countable; have := t.t2; have := t.locallyCompact; have := t.secondCountable; have := t.borel; have := t.finite; have := t.continuous
  have := t.invariant))

variable [Datum] {σ : Scale} {ι : Type} [Fintype ι] {P Γ H : ι → Type} [∀ a, Leaf (P a)] [∀ a, Group (Γ a)] [∀ a, MulAction (Γ a) (P a)]
  {ρ : ∀ a, σ → H a → P a → ℝ≥0}

def piWeight (ρ : ∀ a, σ → H a → P a → ℝ≥0) (i : σ) (g : ∀ a, H a) (z : ∀ a, P a) : ℝ≥0 := ∏ a, ρ a i (g a) (z a)

namespace Cocycle

variable (P Γ) in
def eval (a : ι) (j : Cocycle σ (P a) (Γ a)) : Cocycle σ (∀ a, P a) (∀ a, Γ a) := j.comap (Pi.evalMonoidHom Γ a) (· a) (isFn_apply a) fun _ _ => rfl

@[simp] theorem eval_apply (a : ι) (j : Cocycle σ (P a) (Γ a)) (γ i z) : eval P Γ a j γ i z = j (γ a) i (z a) := rfl

@[simps] def pi (j : ∀ a, Cocycle σ (P a) (Γ a)) : Cocycle σ (∀ a, P a) (∀ a, Γ a) where
  toFun γ i z := ∏ a, j a (γ a) i (z a)
  isFn _ i := .prod fun a _ => ((j a).isFn _ i).comp (isFn_apply a)
  isMult _ := .prod fun a _ => ((j a).isMult _).comp (isFn_apply (𝕜 := ⊥) a)
  one := by simp [Cocycle.one]
  mul := by simp [Cocycle.mul, Finset.prod_mul_distrib]

variable {j k : ∀ a, Cocycle σ (P a) (Γ a)}

theorem pi_eq_prod : pi j = ∏ a, eval P Γ a (j a) := by ext; simp

theorem pi_mul : pi (fun a => j a * k a) = pi j * pi k := by ext; simp [Finset.prod_mul_distrib]

@[simp] theorem pi_one : pi (fun a => (1 : Cocycle σ (P a) (Γ a))) = 1 := by ext; simp

theorem pi_mulSingle [DecidableEq ι] (a : ι) (j : Cocycle σ (P a) (Γ a)) : pi (Pi.mulSingle a j) = eval P Γ a j := by
  ext; exact (Fintype.prod_eq_single a fun b n => by simp [n]).trans (by simp)

protected theorem Same.pi (h : ∀ a, (j a).Same (k a)) : (pi j).Same (pi k) := fun γ =>
  (eventually_all.2 fun a => h a (γ a)).mono fun _ e => by ext; simp [e]

protected theorem Same.eval (a : ι) {j k : Cocycle σ (P a) (Γ a)} (h : j.Same k) : (eval P Γ a j).Same (eval P Γ a k) := fun γ =>
  (h (γ a)).mono fun _ e => by ext; simp [e]

variable [∀ a, MulAction (Γ a) (H a)]

protected theorem Keeps.eval (a : ι) {j : Cocycle σ (P a) (Γ a)} {ρ : σ → H a → P a → ℝ≥0} (h : j.Keeps ρ) :
    (eval P Γ a j).Keeps fun i (g : ∀ a, H a) z => ρ i (g a) (z a) := fun γ => (h (γ a)).mono fun _ h _ _ => h _ _

protected theorem Keeps.pi (h : ∀ a, (j a).Keeps (ρ a)) : (pi j).Keeps (piWeight ρ) := pi_eq_prod (j := j) ▸ .prod fun a _ => (h a).eval a

end Cocycle

@[simps] def Polarisation.pi (p : ∀ a, Polarisation (P a) (Γ a)) : Polarisation (∀ a, P a) (∀ a, Γ a) where
  ω z := ∏ a, (p a).ω (z a)
  ample := .pi fun a => (p a).ample
  factor γ z := ∏ a, (p a).factor (γ a) (z a)
  isFn _ := .prod fun a _ => ((p a).isFn _).comp (isFn_apply a)
  one := by simp [Polarisation.one]
  mul := by simp [Polarisation.mul, Finset.prod_mul_distrib]
  keeps := by simp [← Finset.prod_mul_distrib, Polarisation.keeps]

theorem Polarisation.cocycle_pi (p : ∀ a, Polarisation (P a) (Γ a)) (t) : (pi p).cocycle (σ := σ) t = .pi fun a => (p a).cocycle t := by
  ext; simp [Finset.prod_pow]

theorem Polarisation.weight_pi (p : ∀ a, Polarisation (P a) (Γ a)) (t) : (pi p).weight (σ := σ) t = piWeight (H := H) fun a => (p a).weight t := by
  funext _ _ _; simp [weight, piWeight, Finset.prod_pow]

section

variable [∀ a, TopologicalSpace (H a)] [∀ a, MeasurableSpace (H a)]

protected theorem IsWeight.eval (a : ι) {ρ : σ → H a → P a → ℝ≥0} (h : IsWeight ρ) : IsWeight fun i (g : ∀ a, H a) (z : ∀ a, P a) => ρ i (g a) (z a) :=
  h.comp (continuous_apply a) (measurable_pi_apply a) (isFn_apply (𝕜 := ⊥) a)

protected theorem IsMetric.eval (a : ι) {ρ : σ → H a → P a → ℝ≥0} (h : IsMetric ρ) : IsMetric fun i (g : ∀ a, H a) (z : ∀ a, P a) => ρ i (g a) (z a) :=
  h.comp (continuous_apply a) (measurable_pi_apply a) (isFn_apply (𝕜 := ⊥) a)

protected theorem IsNef.eval (a : ι) {ρ : σ → H a → P a → ℝ≥0} (h : IsNef ρ) : IsNef fun i (g : ∀ a, H a) (z : ∀ a, P a) => ρ i (g a) (z a) :=
  h.comp (continuous_apply a) (measurable_pi_apply a) (isFn_apply (𝕜 := ⊥) a)

protected theorem IsWeight.pi (h : ∀ a, IsWeight (ρ a)) : IsWeight (piWeight ρ) := .prod fun a _ => (h a).eval a

protected theorem IsMetric.pi (h : ∀ a, IsMetric (ρ a)) : IsMetric (piWeight ρ) := .prod fun a _ => (h a).eval a

protected theorem IsNef.pi (h : ∀ a, IsNef (ρ a)) : IsNef (piWeight ρ) := .prod fun a _ => (h a).eval a

protected theorem IsWide.pi {p : ∀ a, Polarisation (P a) (Γ a)} (h : ∀ a, IsWide (p a).ω (ρ a)) : IsWide (Polarisation.pi p).ω (piWeight ρ) := by
  obtain ⟨ε, l, k⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 fun a => (h a).eventually (p a).ample)).exists
  refine ⟨.pi fun a => (h a).1, ε, l, ?_⟩
  convert IsNef.pi fun a => (k a).isNef (p a).ample
  simp [piWeight, Finset.prod_pow]

end

instance [∀ a, LeafAction (P a) (Γ a)] : LeafAction (∀ a, P a) (∀ a, Γ a) := ⟨fun γ => isFn_pi fun a => (LeafAction.isFn (γ a)).comp (isFn_apply a)⟩

variable [∀ a, TopologicalSpace (H a)] [∀ a, MeasureSpace (H a)] [∀ a, MulAction (Γ a) (H a)]

instance [t : ∀ a, Transversal (Γ a) (H a)] : Transversal (∀ a, Γ a) (∀ a, H a) := by
  have _ (a) := (t a).countable; have _ (a) := (t a).t2; have _ (a) := (t a).locallyCompact; have _ (a) := (t a).secondCountable
  have _ (a) := (t a).borel; have _ (a) := (t a).finite; have _ (a) := (t a).continuous; have _ (a) := (t a).invariant
  have : ContinuousConstSMul (∀ a, Γ a) (∀ a, H a) := ⟨fun γ => continuous_pi fun a => (continuous_apply a).const_smul (γ a)⟩
  have : SMulInvariantMeasure (∀ a, Γ a) (∀ a, H a) volume := ⟨fun γ _ m =>
    (volume_preserving_pi fun a => measurePreserving_smul (γ a) (volume : Measure (H a))).measure_preimage m.nullMeasurableSet⟩
  choose g d using fun a => (t a).dense
  exact ⟨g, DenseRange.piMap d⟩

instance [h : ∀ a, IsFoliation (P a) (Γ a) (H a)] : IsFoliation (∀ a, P a) (∀ a, Γ a) (∀ a, H a) := by
  have t (a) := (h a).transversal; have _ (a) := (h a).leafAction; have _ (a) := (h a).openPos
  have _ (a) := (t a).locallyCompact; have _ (a) := (t a).secondCountable; have _ (a) := (t a).finite
  refine ⟨inferInstance, inferInstance, inferInstance, fun e => funext fun a => (h a).free (congrFun e a), fun R c =>
    (Finite.pi fun a => (h a).proper R (c.image (continuous_apply a))).subset ?_⟩
  rintro γ ⟨⟨g, u, v⟩, z, x, y⟩ a -
  exact ⟨⟨_, ⟨g, u, rfl⟩, _, v, rfl⟩, z a, mem_region_pi.1 x a, mem_region_pi.1 y a⟩

instance [h : ∀ a, IsLamination (P a) (Γ a) (H a)] : IsLamination (∀ a, P a) (∀ a, Γ a) (∀ a, H a) where
  cocompact o := fun ⟨x, m⟩ => by
    obtain ⟨U, u, l⟩ := isOpen_pi_iff'.1 o x m
    choose R γ b c using fun a => (h a).cocompact (u a).1 ⟨_, (u a).2⟩
    exact ⟨Finset.univ.sup R, fun g z => ⟨fun a => γ a (g a) (z a), l fun a _ => b .., mem_region_pi.2 fun a => region_mono (Finset.le_sup (by simp)) (c ..)⟩⟩

macro_rules | `(tactic| ordinary) => `(tactic| ordinary_by IsWeight.pi, IsMetric.pi, IsNef.pi, IsWide.pi, Cocycle.Keeps.pi)

end SteinbergRankThree.Lam
