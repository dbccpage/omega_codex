import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.NewtonSeries.Leibniz
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.NewtonSeries.CasimirPoissonBivector
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Resonant.PartialSums

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Series

open Infinity Newton Finset
open Tail (Fine Soft Deg)
open Capelli (special)
open True.ResonantSeries (boundedPreservingSubalgebra)
open Polynomial (aeval)
open scoped Polynomial

variable {n : ℕ} {A B : FormOperator n} {T : ℝ → FormOperator n} {U V : ℕ → ℝ → FormOperator n} {R : ℝ} {c d e : ℤ} {Q : ℂ[X][X]} {F : FormOperator n → FormOperator n}

structure Nice (d : ℤ) (B : FormOperator n) : Prop where
  fine : Fine d B
  mem : B ∈ boundedPreservingSubalgebra n ⊓ special n

theorem ops_nice : ops n ≤ boundedPreservingSubalgebra n ⊓ special n := le_inf (ops_le.trans True.ResonantSeries.diffOps_le_firm) Capelli.ops_le_special

namespace Nice

theorem zero : Nice d (0 : FormOperator n) := ⟨.zero, zero_mem _⟩
theorem one : Nice 0 (1 : FormOperator n) := ⟨.one, one_mem _⟩
theorem dd : Nice 1 (d₁ * d₂ : FormOperator n) := ⟨.dd, ops_nice (mul_mem d₁_mem d₂_mem)⟩
theorem add (a : Nice d A) (b : Nice d B) : Nice d (A + B) := ⟨a.1.add b.1, add_mem a.2 b.2⟩
theorem sub (a : Nice d A) (b : Nice d B) : Nice d (A - B) := ⟨a.1.sub b.1, sub_mem a.2 b.2⟩
theorem mul (a : Nice c A) (b : Nice d B) (h : c + d = e := by omega) : Nice e (A * B) := ⟨a.1.mul b.1 h, mul_mem a.2 b.2⟩
theorem sum {T : ℕ → FormOperator n} (s : Finset ℕ) (t : ∀ i, Nice d (T i)) : Nice d (∑ i ∈ s, T i) := sum_induction _ _ (fun _ _ => add) zero fun i _ => t i

theorem smul (a : Nice d A) (z : ℂ) : Nice d (z • A) := ⟨⟨fun γ => (a.1.1 γ).smul_right z, fun σ => Submodule.smul_mem _ z (a.1.2 σ),
  fun k W w => Submodule.smul_mem _ z (a.1.3 k W w), fun b c W w => Submodule.smul_mem _ z (a.1.4 b c W w), a.1.5.smul_right z⟩, Subalgebra.smul_mem _ a.2 z⟩

theorem hat (a : Nice (-1) A) : Nice 0 (hat A) :=
  have p := ops_nice (d₁_mem (n := n)); have q := ops_nice (d₂_mem (n := n)); have k := a.2
  ⟨a.1.hat, sub_mem (add_mem (sub_mem (mul_mem (mul_mem p q) k) (mul_mem (mul_mem p k) q)) (mul_mem (mul_mem q k) p)) (mul_mem (mul_mem k q) p)⟩

end Nice

theorem IsSymmetricOfDegree.nice (t : IsSymmetricOfDegree d T) (p : 0 < R) : Nice d (T R) := by
  suffices mild n ≤ (boundedPreservingSubalgebra n).comap (Pi.evalAlgHom ℂ _ R) from ⟨t.fine R p, this (fibred_le t.mem), t.special R p⟩
  exact Algebra.adjoin_le <| by rintro _ (b | _ | k); exacts [(ops_nice b).1, (boundedPreservingSubalgebra n).smul_mem (one_mem _) _, True.ResonantSeries.conv_mem_firm k R]

structure Tower (U : ℕ → ℝ → FormOperator n) : Prop where
  smooth (j W) : SmoothFam (U j · W)
  euler (j) : IsEuler (U j) (U (j + 1))

theorem exists_tower {p : (ℝ → FormOperator n) → Prop} (h : p T) (s : ∀ T, p T → ∀ W, SmoothFam (T · W)) (step : ∀ T, p T → ∃ T', p T' ∧ IsEuler T T') :
    ∃ U, Tower U ∧ U 0 = T ∧ ∀ j, p (U j) := by
  choose! D a b using step
  have all (j) : p (D^[j] T) := Function.Iterate.rec p h a j
  exact ⟨(D^[·] T), ⟨fun j => s _ (all j), fun j => Function.iterate_succ_apply' D j T ▸ b _ (all j)⟩, rfl, all⟩

theorem Tower.unique (u : Tower U) (v : Tower V) (e : U 0 = V 0) (j) (p : 0 < R) : U j R = V j R := by rw [← euler_iterate u.euler j R p, e, euler_iterate v.euler j R p]

theorem Tower.sub (u : Tower U) (v : Tower V) : Tower fun j R => U j R - V j R :=
  ⟨fun j W z m => (u.1 j W z m).sub (v.1 j W z m), fun j W x R p => ((u.2 j W x R p).sub (v.2 j W x R p)).congr_deriv (smul_sub ..).symm⟩

theorem IsSymmetricOfDegree.tower (t : IsSymmetricOfDegree d T) : ∃ U, Tower U ∧ U 0 = T ∧ ∀ j, ∀ R > 0, Nice d (U j R) :=
  (exists_tower t (fun _ t => smooth_mild (fibred_le t.mem)) fun _ => IsSymmetricOfDegree.exists_euler).imp fun _ h => ⟨h.1, h.2.1, fun j _ => (h.2.2 j).nice⟩

inductive Shape : (FormOperator n → FormOperator n) → Prop
  | id : Shape fun G => G
  | left {F D} : D = d₁ ∨ D = d₂ → Shape F → Shape (D * F ·)
  | right {F D} : D = d₁ ∨ D = d₂ → Shape F → Shape (F · * D)
  | sub {F E} : Shape F → Shape E → Shape fun G => F G - E G

def leaves (n : ℕ) : Submodule ℂ (Forms n) := ⨆ k, onLeaf n k

theorem keeps_leaves (h : ∀ k, ∀ W ∈ onLeaf n k, ∃ k, B W ∈ onLeaf n k) : ∀ ⦃W⦄, W ∈ leaves n → B W ∈ leaves n :=
  show leaves n ≤ (leaves n).comap B from iSup_le fun k W w => Submodule.mem_iSup_of_mem _ (h k W w).choose_spec

theorem leaves_d (h : B = d₁ ∨ B = d₂) : ∀ ⦃W⦄, W ∈ leaves n → B W ∈ leaves n :=
  keeps_leaves fun _ _ w => by obtain rfl | rfl := h; exacts [⟨_, d₁_onLeaf w⟩, ⟨_, d₂_onLeaf w⟩]

theorem leaves_fine (h : Fine d B) : ∀ ⦃W⦄, W ∈ leaves n → B W ∈ leaves n := keeps_leaves fun k W w => ⟨k, h.leaf k W w⟩

namespace Shape

variable (f : Shape F)
include f

theorem add {E} (e : Shape E) : Shape fun G => F G + E G := by simpa using f.sub ((e.sub e).sub e)

theorem tower (u : Tower U) : Tower fun j R => F (U j R) := by
  induction f with
  | id => exact u
  | @left _ D h _ t =>
    have m : D ∈ diffOps n := by obtain rfl | rfl := h; exacts [ops_le d₁_mem, ops_le d₂_mem]
    exact ⟨fun j W => (t.1 j W).op m, fun j => (t.2 j).left (t.1 j) m⟩
  | right _ _ t => exact ⟨fun j _ => t.1 j _, fun j => (t.2 j).right _⟩
  | sub _ _ a b => exact a.sub b

theorem linear (s : Finset ℕ) {C G : ℕ → FormOperator n} (c : ∀ j D, D = d₁ ∨ D = d₂ → Commute D (C j)) : F (∑ j ∈ s, C j * G j) = ∑ j ∈ s, C j * F (G j) := by
  induction f with
  | id => rfl
  | left h _ t => simp only [t, mul_sum, (c _ _ h).left_comm]
  | right _ _ t => simp only [t, sum_mul, mul_assoc]
  | sub _ _ a b => simp only [a, b, mul_sub, sum_sub_distrib]

theorem agree (h : ∀ W ∈ leaves n, B W ∈ leaves n ∧ A W = B W) : ∀ W ∈ leaves n, F B W ∈ leaves n ∧ F A W = F B W := by
  induction f with
  | id => exact h
  | @left _ D h _ t => exact fun W w => ⟨leaves_d h (t W w).1, congrArg D (t W w).2⟩
  | right h _ t => exact fun W w => t _ (leaves_d h w)
  | sub _ _ a b => exact fun W w => ⟨sub_mem (a W w).1 (b W w).1, congrArg₂ (· - ·) (a W w).2 (b W w).2⟩

end Shape

theorem shape_hat : Shape (hat (n := n)) := by
  have a : (d₁ : FormOperator n) = d₁ ∨ (d₁ : FormOperator n) = d₂ := .inl rfl; have b : (d₂ : FormOperator n) = d₁ ∨ (d₂ : FormOperator n) = d₂ := .inr rfl
  exact ((((Shape.id.left b).left a).sub ((Shape.id.left a).right b)).add ((Shape.id.left b).right a)).sub ((Shape.id.right b).right a)

def mix (Q : ℂ[X][X]) (U : ℕ → ℝ → FormOperator n) (R : ℝ) : FormOperator n := ∑ j ∈ Q.support, aeval (hat bivector) (Q.coeff j) * U j R

theorem Shape.mix (f : Shape F) : F (mix Q U R) = mix Q (fun j R => F (U j R)) R := f.linear _ fun _ _ h =>
  Algebra.commute_of_mem_adjoin_singleton_of_commute (Polynomial.aeval_mem_adjoin_singleton ℂ _) (by obtain rfl | rfl := h; exacts [d₁_hat _, d₂_hat _])

theorem aeval_casimir (q : ℂ[X]) : Nice 0 (aeval (hat bivector : FormOperator n) q) ∧ Deg 0 (aeval (hat bivector : FormOperator n) q) ∧
    ∀ W ∈ leaves n, aeval (casimir : FormOperator n) q W = aeval (hat bivector : FormOperator n) q W := by
  have nice : Nice (-1) (bivector : FormOperator n) := ⟨fine_bivector, ops_nice deg_bivector.mem⟩
  have a := Tail.deg_d₁ (n := n); have b := Tail.deg_d₂ (n := n); have k := deg_bivector (n := n)
  have deg : Deg 0 (hat bivector : FormOperator n) := ((((a.mul (w := -2) b).mul k).sub ((a.mul (w := 1) k).mul b)).add ((b.mul (w := 1) k).mul a)).sub ((k.mul (w := 1) b).mul a)
  have same := shape_hat.agree (A := poisson) fun W w => ⟨leaves_fine nice.1 w, (bivector_apply (iSup_le (a := (eulerOp false).ker) (fun _ _ w => w.2 _) w)).symm⟩
  induction q using Polynomial.induction_on with
  | C z => simpa [Algebra.algebraMap_eq_smul_one] using ⟨Nice.one.smul z, .const z⟩
  | add _ _ f g => simp only [map_add]; exact ⟨f.1.add g.1, f.2.1.add g.2.1, fun W w => congrArg₂ (· + ·) (f.2.2 W w) (g.2.2 W w)⟩
  | monomial j z f =>
    simp only [pow_succ, ← mul_assoc, map_mul (aeval _) _ Polynomial.X, Polynomial.aeval_X]
    exact ⟨f.1.mul nice.hat, f.2.1.mul deg, fun W w => (congrArg (aeval (casimir : FormOperator n) _) (same W w).2).trans (f.2.2 _ (same W w).1)⟩

structure Image (Q : ℂ[X][X]) (c d : ℤ) (T T' : ℝ → FormOperator n) : Prop where
  soft : Soft c T'
  nice : ∀ R > 0, Nice d (T' R)
  eq {F : FormOperator n → FormOperator n} : Shape F → ∀ R > 0, ∀ W ∈ leaves n, project Q (F <| T ·) R W = F (T' R) W

theorem exists_image (Q) (s : Soft c T) (t : IsSymmetricOfDegree d T) : ∃ U, Tower U ∧ U 0 = T ∧ Image Q c d T (mix Q U) := by
  obtain ⟨⟨U, u, rfl, soft⟩, V, v, e, nice⟩ := And.intro (exists_tower s (fun _ => Soft.smoothFam) fun _ => Soft.exists_euler) t.tower
  replace nice (j R) (p : 0 < R) : Nice d (U j R) := v.unique u e j p ▸ nice j R p
  refine ⟨U, u, rfl, ?_, fun R p => .sum _ fun j => (aeval_casimir _).1.mul (nice j R p), fun f R p W w => ?_⟩
  · convert sum_induction (s := Q.support) _ (Soft c) (fun _ _ => .add) .zero fun j _ => (aeval_casimir (Q.coeff j)).2.1.mild.left (soft j)
    ext1; simp only [mix, Finset.sum_apply, Pi.mul_apply]
  rw [f.mix]
  simp only [project, Polynomial.sum, mix, euler_iterate (f.tower u).euler _ R p, LinearMap.sum_apply]
  exact sum_congr rfl fun j _ => (aeval_casimir _).2.2 _ (f.agree (fun _ w => ⟨leaves_fine (nice j R p).1 w, rfl⟩) W w).1

variable (n Q) in
structure ProjectedNewtonOperators where
  (P S : ℝ → FormOperator n)
  K : FormOperator n
  p : Image Q 0 0 Newton.P P
  s : Image Q 2 (-1) Newton.S S
  k : Nice (-1) K
  comm : ∀ R > 0, Commute d₁ (P R) ∧ Commute d₂ (P R)
  hat_K : hat K = 1 - P 1
  hat_S : ∀ R > 0, hat (S R) = P R - P (2 * R)

theorem nonempty_projectedNewtonOperators (n) (one : Q.evalEval 0 0 = 1) : Nonempty (ProjectedNewtonOperators n Q) := by
  obtain ⟨⟨U, u, eu, p⟩, ⟨V, v, ev, s⟩, W, w, ew, k⟩ :=
    And.intro (exists_image (n := n) Q Tail.soft_P neat_zero_P) (And.intro (exists_image (n := n) Q Tail.soft_S neat_neg_one_S) (neat_neg_one_K (n := n)).tower)
  have unit : Tower fun j _ => if j = 0 then (1 : FormOperator n) else 0 := ⟨fun _ _ => smoothFam_const _, fun _ => .const _⟩
  obtain ⟨q, e⟩ : Polynomial.X ∣ 1 - Q.coeff 0 := Polynomial.X_dvd_iff.2 (by simpa [Polynomial.evalEval, ← Polynomial.coeff_zero_eq_eval_zero, sub_eq_zero] using one.symm)
  have first (R) (p : 0 < R) : hat (mix Q W R + aeval (hat bivector) q * bivector) = 1 - mix Q U R := by
    have a := (shape_hat.tower w).unique (R := R) (unit.sub u) (by simp [ew, eu, Newton.hat_K])
    have c {D : FormOperator n} := Algebra.commute_of_mem_adjoin_singleton_of_commute (a := D) (Polynomial.aeval_mem_adjoin_singleton ℂ (p := q) (hat bivector))
    have add (A B : FormOperator n) : hat (A + B) = hat A + hat B := by simp only [hat]; noncomm_ring
    rw [add, (hat_mul (c (d₁_hat _)) (c (d₂_hat _))).2, shape_hat.mix, show aeval (hat bivector) q * hat bivector = 1 - aeval (hat bivector : FormOperator n) (Q.coeff 0) by
      simpa using congrArg (aeval (hat bivector : FormOperator n)) (e.trans (mul_comm ..)).symm]
    by_cases z : Q.coeff 0 = 0 <;> simp [mix, a _ p, mul_sub, z, neg_add_eq_sub]
  refine ⟨_, _, _, p, s, (Nice.sum _ fun j => (aeval_casimir _).1.mul (k j 1 one_pos)).add ((aeval_casimir q).1.mul ⟨fine_bivector, ops_nice deg_bivector.mem⟩),
    fun R p => ?_, first 1 one_pos, fun R p => ?_⟩
  · rw [← sub_sub_cancel 1 (mix Q U R), ← first R p]; exact ⟨(Commute.one_right _).sub_right (d₁_hat _), (Commute.one_right _).sub_right (d₂_hat _)⟩
  have a := (shape_hat.tower v).unique (R := R) (u.sub (V := fun j R => U j (2 * R)) ⟨fun j W z m => (u.1 j W (z.1, 2 * z.2) m).comp z
    (f := fun z : Point n × ℝ => (z.1, 2 * z.2)) (by fun_prop), fun j => (u.2 j).dilate two_pos⟩) (by simp [ev, eu, Newton.hat_S])
  rw [shape_hat.mix]; simp [mix, a _ p, mul_sub]

end FormsAsCovers.Summit.Tempered.Series
