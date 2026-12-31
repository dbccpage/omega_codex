import Gln.GaussianModel.SteinbergForms.TrueCovers.Infinity.GammaFactor
import Gln.GaussianModel.SteinbergForms.TrueCovers.Infinity.GaloisRepresentations

namespace SteinbergForms.Actual
open NumberField Statement Infinity

open GaussianFoundations.Ideles Analysis.Standard in
theorem Infinity.exists_frame [Datum] {S} (f : Statement.Eigenform n F D) (l : f.S ⊆ S) (one : ∀ v ∉ S, ∀ i, ‖f.α v i‖ = 1) : ∃ g, IsForm g f.α f.φ := by
  let φ : AlgebraAdelesˣ → ℂ := f.φ
  have c : Continuous φ := f.continuous
  have left (δ g) : φ (rational δ * g) = φ g := f.left δ g
  have central (z g) : φ (scalar z * g) = f.ω z * φ g := f.central z g
  have satake (v h g) : Satake (fun a => φ (g * gl (f.ι v h) a)) (f.α v) := by
    have u (g a k) (c : k ∈ RamanujanBound.Statement.maximalCompact n v) : φ (g * gl (f.ι v h) (a * k)) = φ (g * gl (f.ι v h) a) := by
      rw [map_mul, ← mul_assoc]; exact f.unramified v h (g * gl (f.ι v h) a : AlgebraAdelesˣ) k c
    refine ⟨u g, fun j a => ?_⟩
    simp only [map_mul, ← mul_assoc]
    generalize g * gl (f.ι v h) a = g
    obtain rfl | p := j.eq_zero_or_pos
    · simpa using apply_rep (J := fun a => φ (g * gl (f.ι v h) a)) (u g) (one_smul ..)
    obtain q | q := lt_or_ge n j
    · simp [RamanujanBound.Lat.down_of_lt q, RamanujanBound.heckeValue_of_lt q]
    obtain ⟨ϖ, e⟩ := RamanujanBound.Cusp.exists_uniformiser v
    exact (hecke_eq (J := fun a => φ (g * gl (f.ι v h) a)) (u g) e q).symm.trans (f.eigen v h ϖ e j p q g)
  refine ⟨⟨S, fun v h => f.ι v (mt (@l v) h), fun d => (f.integral d).mono fun v k s => ?_⟩, show IsForm _ f.α φ from
    ⟨⟨c, bounded_of_periodic (fun _ k => (k.image c.norm).bddAbove) (by simp only [left, implies_true]) (by simp [central]), left⟩,
      fun z => ⟨_, central z⟩, fun v _ => satake v _, one⟩⟩
  have h := mt (@l v) s
  obtain ⟨a, l, e : emb (f.ι v h) a = adeleAt v 1 • Alg.of (Adele F) d⟩ := k h
  have := congrArg (mat (f.ι v h)) e
  rw [mat_emb, mat_smul, ev_adeleAt, one_smul] at this
  exact this ▸ l

variable {n a : ℕ} {F D : Type} [Field F] [NumberField F] [DivisionRing D] [Algebra F D] {f : Eigenform n F D}

theorem Infinity.exists_gamma (h : Admissible n F D) (r : f.Ramanujan) (alg : f.IsAlgebraic a) : ∃ ν, HasGamma f.α ν ∧ ∀ p ∈ ν, ∃ h ≤ a, p = a / 2 - h := by
  refine h.induction (P := fun n F _ _ D _ _ => ∀ f : Eigenform n F D, f.Ramanujan → f.IsAlgebraic a → ∃ ν, HasGamma f.α ν ∧ ∀ p ∈ ν, ∃ h ≤ a, p = a / 2 - h)
    (fun f r alg => ?_) f r alg
  obtain ⟨x, ne⟩ := Function.ne_iff.1 f.ne_zero
  obtain ⟨_, form⟩ := exists_frame (S := (f.S.finite_toSet.union (Filter.eventually_cofinite.1 r)).toFinset) f
    (fun _ m => by simp [m]) (by simp)
  have this (σ) : ∃ c : Factor σ, IsAlgebraicAt (R := Analysis.Standard.AlgebraAdeles) c.emb f.φ a := by
    obtain ⟨e, s, k⟩ := alg σ
    obtain ⟨c, rfl⟩ := exists_factor (σ := σ) e s
    exact ⟨c, k⟩
  choose c h le exps using this
  refine ⟨_, hasGamma form ne exps, fun p m => ?_⟩
  obtain ⟨σ, i, rfl⟩ : ∃ σ i, p = a / 2 - h σ i := by simpa [exponents, Multiset.mem_sum] using m
  exact ⟨_, le σ i, rfl⟩

theorem galois {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} (e : LanglandsGroupTheory.Equipped L) (h : Admissible n F D)
    (r : f.Ramanujan) (cover : LanglandsGroupTheory.Represents Θ f.satake) (alg : f.IsAlgebraic a) : FiniteCoverTheory.Statement.IsWeil f.satake a ∧ FiniteCoverTheory.Statement.IsCompatible f.satake n a :=
  have ⟨_, g, k⟩ := exists_gamma h r alg
  g.galois k e cover

end SteinbergForms.Actual
