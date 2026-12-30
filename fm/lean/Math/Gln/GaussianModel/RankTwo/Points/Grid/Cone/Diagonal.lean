import Gln.GaussianModel.RankTwo.Points.Grid.Cone.Main
import Gln.GaussianModel.RankTwo.MainComponent.Grid.Defs

namespace RankTwoForms.Points.Grid
open Polynomial Finset

section
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {l k w θ : ℕ} {t u x y f g : A} {π : R} {I : Submodule R A} {O : Subalgebra R A}
  {J : Submodule O A} {q : R[X]}

variable (w t π O) in
def higherOrderForms : Submodule O A := .span O {f | ∃ i j, i + j + 1 = w ∧ f = π ^ (j + 1) • t ^ i}

theorem mem_higherOrderForms (i j) (h : i + j + 1 = w) : π ^ (j + 1) • t ^ i ∈ higherOrderForms w t π O := Submodule.subset_span ⟨i, j, h, rfl⟩

theorem mul_higherOrderForms (h : ∀ i j, i + j + 1 = w → g * π ^ (j + 1) • t ^ i ∈ J) (m : f ∈ higherOrderForms w t π O) : g * f ∈ J :=
  (Submodule.span_le (p := J.comap (.mulLeft O g))).2 (by rintro _ ⟨i, j, e, rfl⟩; exact h i j e) m

theorem term_mem (o : t ∈ O) (deep : π ^ θ • 1 ∈ J) (h : t ^ k * f ∈ J) (m : t ^ w - f ∈ higherOrderForms w t π O) (i j) (le : k + w + θ ≤ i + j) :
    π ^ j • t ^ i ∈ J := by
  obtain s | s := le_or_gt θ j
  · simpa [smul_smul, pow_sub_mul_pow _ s] using J.smul_of_tower_mem (π ^ (j - θ)) (mul_mem_module (pow_mem o i) deep)
  obtain ⟨i, e⟩ := Nat.exists_eq_add_of_le (show k + w ≤ i by omega)
  convert J.add_mem (mul_mem_module (O.smul_mem (pow_mem o i) (π ^ j)) h) (mul_higherOrderForms (g := π ^ j • t ^ (k + i)) (fun a b _ => ?_) m) using 1
  · simp only [e, Algebra.smul_def]; ring
  convert term_mem o deep h m (k + i + a) (j + b + 1) (by omega) using 1
  simp only [Algebra.smul_def, map_pow]; ring
termination_by θ - j

namespace IsModulus
variable (H : IsModulus l 1 θ t u x π I)
include H

theorem exists_monomial (hx : x ∈ stabiliser I) (o : u ∈ O) {b} (le : b + 2 * θ ≤ 2 * w) :
    ∃ f ∈ functions R l 1 t u x, t ^ w * x ^ b - f ∈ I ∧ f - t ^ w * (u ^ l) ^ b ∈ higherOrderForms w t π O := by
  have rel := H.rel; rw [pow_one] at rel
  have o := O.pow_mem o l
  obtain ⟨k, b, hk, hb, rfl⟩ : ∃ k c, k + θ ≤ w ∧ c + θ ≤ w ∧ b = k + c := ⟨b / 2, b - b / 2, by omega⟩
  have mem (j b : ℕ) (h : b ≤ w - j) : t ^ (w - j) * (u ^ l) ^ (k - j) * x ^ b ∈ functions R l 1 t u x := by
    rw [← pow_mul]; exact monomial_mem _ (Nat.mul_le_mul_left _ (by omega)) (by omega)
  have : t ^ w * x ^ (k + b) - t ^ w * (u ^ l) ^ k * x ^ b ∈ ring R l 1 0 t u x ⊓ (higherOrderForms w t π O).restrictScalars R ⊔ I := by
    rw [pow_add, ← mul_assoc, pow_mul_pow_eq_sum (y := x) (x := u ^ l) (π := -π) (by rw [map_neg, ← rel]; ring) (by omega), sum_range_succ', ← sub_mul]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_smul, Nat.sub_zero, add_sub_cancel_right, sum_mul, smul_mul_assoc, neg_pow π, mul_smul]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
    obtain s | s := le_total (j + 1) θ
    · refine Submodule.mem_sup_left ⟨Submodule.smul_mem _ _ (mem _ _ (by omega)), ?_⟩
      rw [mul_comm (t ^ _), mul_assoc, ← mul_smul_comm]
      exact mul_mem_module (O.pow_mem o _) (mem_of_terms rel o mem_higherOrderForms (by omega) (by omega) (mem_higherOrderForms _ _ (by omega)))
    · exact Submodule.mem_sup_right (H.smul_mem s (Subalgebra.mul_mem _ (H.le (by simpa using mem (j + 1) 0 (by omega))) (pow_mem hx _)))
  obtain ⟨f, ⟨m, later⟩, g, h, e⟩ := Submodule.mem_sup.1 this
  refine ⟨f + t ^ w * (u ^ l) ^ k * x ^ b, Subalgebra.add_mem _ m (mem 0 b (by omega)), by convert h using 1; linear_combination -e, ?_⟩
  convert (higherOrderForms w t π O).add_mem later (mul_mem_module (O.pow_mem o k) (sub_mem_of_terms (k := b) rel o mem_higherOrderForms (add_zero w) (by omega))) using 1
  rw [pow_zero, one_smul]; ring

theorem exists_diagonal (hx : x ∈ stabiliser I) (o : u ∈ O) (le : q.natDegree + 2 * θ ≤ 2 * w) :
    ∃ f ∈ functions R l 1 t u x, t ^ w * aeval x q - f ∈ I ∧ f - t ^ w * aeval (u ^ l) q ∈ higherOrderForms w t π O := by
  choose! f a b c using fun b (m : b ∈ range (q.natDegree + 1)) => H.exists_monomial (w := w) (b := b) hx o (by grind)
  refine ⟨∑ b ∈ range (q.natDegree + 1), q.coeff b • f b, sum_mem fun _ m => Subalgebra.smul_mem _ (a _ m) _, ?_⟩
  simp only [aeval_eq_sum_range, mul_sum, mul_smul_comm, ← sum_sub_distrib, ← smul_sub]
  exact ⟨sum_mem fun _ m => I.smul_mem _ (b _ m), sum_mem fun _ m => Submodule.smul_of_tower_mem _ _ (c _ m)⟩

theorem exists_quotient {c w'} (hu : u ∈ stabiliser I) (tail : t ^ k ∈ core (ring R l 1 0 t u x ⊔ I) (Algebra.adjoin R {t, u}))
    (hf : f ∈ functions R l 1 t u x) (hc : c ∈ Algebra.adjoin R {t, u}) (m : t ^ w - c * f ∈ higherOrderForms w t π (Algebra.adjoin R {t, u}))
    (le : k + w + θ ≤ w') (hg : g ∈ below R x (w' + 1)) : ∃ h ∈ functions R l 1 t u x, t ^ w' * g - h * f ∈ I := by
  let U := (ring R l 1 0 t u x).map (.mulRight R f) ⊔ I
  have terms := term_mem (J := core U (Algebra.adjoin R {t, u})) (k := k) (θ := θ) (Algebra.subset_adjoin (by simp))
    (fun g h => Submodule.mem_sup_right (by simpa using H.smul_mem le_rfl (H.adjoin_le hu h))) (fun g h => by
      obtain ⟨a, p, b, q, e⟩ := Submodule.mem_sup.1 (tail _ (Subalgebra.mul_mem _ hc h))
      exact Submodule.mem_sup.2 ⟨a * f, ⟨a, p, rfl⟩, _, H.le hf _ q, by linear_combination f * e⟩) m
  have : t ^ w' * g ∈ U := below_le (U := U.comap (.mulLeft R (t ^ w'))) (fun b s => by
    simpa using mem_of_terms H.rel (pow_mem (Algebra.subset_adjoin (by simp)) l) (fun i j _ => terms i (j + 1) (by omega)) (add_zero w')
      (Nat.le_of_lt_succ s) (terms w' 0 le) 1 (Subalgebra.one_mem _)) hg
  obtain ⟨_, ⟨h, p, rfl⟩, b, q, e⟩ := Submodule.mem_sup.1 this
  exact ⟨h, p, by simpa [← e]⟩

end IsModulus
end

open GaussianFoundations Maass ValuedField Component Filter
open Module (End)

variable {n : ℕ}

theorem Net.exists_diagonal {e w θ p} {a b : Side n} {V : Type} [AddCommGroup V] [Module (LocalRingAtPrime p) V] [Module.Free (LocalRingAtPrime p) V]
    {Z : Fin n → Fin n → Submodule (LocalRingAtPrime p) V} (N : Net e p a b Z) (one : b.ℓ = 1) {s : Finset (Fin n)} (le : b.mass s + 2 * θ ≤ 2 * w) :
    ∃ F, KeepsKernels Z F ∧ (∀ r c, F.range ≤ deep w p V ⊔ Z r c) ∧ (∀ c ∈ s, F.range ≤ deep θ p V ⊔ univ.inf (Z · c)) ∧
      ∀ r s' w' G, N.IsEqn w' ∅ s' G → e + θ + w + θ ≤ w' → ∃ H, KeepsKernels Z H ∧ (G - H * F).range ≤ deep θ p V ⊔ univ.inf (Z r) := by
  let O := Algebra.adjoin (LocalRingAtPrime p) {N.t, N.u}
  have o : N.u ∈ O := Algebra.subset_adjoin (by simp)
  obtain ⟨f, m, small, later⟩ := (one ▸ N.isModulus_inf θ s fun c _ c' => c' = c : IsModulus _ 1 ..).exists_diagonal (w := w) (q := b.eqn p s)
    (N.mem_stabiliser_inf fun _ => N.x_mem_stabiliser) o (by have := N.col.le_mass (s := s); rw [one] at this; rw [Side.natDegree_eqn]; omega)
  obtain ⟨F, h⟩ := N.exists_lifts (f := f) (by rwa [Net.functions, one])
  refine ⟨F, h.keeps, fun r c => h.range_sup_le (N.lifts_pow w) ?_, fun c m => ?_, fun r s' w' G k le => ?_⟩
  · have := mul_higherOrderForms (g := 1) (J := (Ideal.span {N.t ^ w}).restrictScalars O) (fun i j e => Ideal.mem_span_singleton.2
      ⟨(N.u ^ a.ℓ - N.x ^ b.ℓ) ^ (j + 1), by rw [Algebra.smul_def, map_pow, ← (N.isModulus 0 ⊥).rel, ← e, mul_pow]; ring⟩) later
    obtain ⟨g, rfl⟩ : N.t ^ w ∣ f := by simpa [Ideal.mem_span_singleton, dvd_sub_left] using this
    exact N.associated_t.pow_pow.dvd'.mul_right _
  · exact h.range_le ((Submodule.sub_mem_iff_right _ (N.mem_small fun r c' (e : c' = c) => by simp [N.aeval_col (e ▸ m : c' ∈ s)])).1
      (Submodule.mem_finsetInf.1 small c m)) (by simp +contextual)
  obtain ⟨g, inv⟩ : ∃ g, aeval (N.u ^ a.ℓ) (b.eqn p s) * g = 1 := IsUnit.exists_right_inv <| Pi.isUnit_iff.2 fun r => Pi.isUnit_iff.2 fun c => by
    rw [N.aeval_eqn]; refine IsUnit.prod_iff.2 fun c' _ => .pow _ ?_
    simpa using isUnit_pow_sub_pow (p := p) (l := a.ℓ) (m := 1) (x := (b.pt c' : N.T r c)) (c := b.pt c') (d' := 1) (N.u_pow r c) (by simp)
      (by simpa [N.row.fermat] using N.ne r c')
  have H := N.isModulus θ fun r' _ => r' = r; rw [one] at H
  obtain ⟨q, m, small⟩ := H.exists_quotient (c := g) N.u_mem_stabiliser (H.pow_mem_core (q := a.eqn p {r}) N.u_mem_stabiliser Side.monic_eqn
    (N.mem_small fun _ _ e => N.aeval_row (mem_singleton.2 e)) (by have := N.row.le; rw [Side.natDegree_eqn, card_singleton]; grind)) m
    (mem_of_mul_eq_one (Algebra.adjoin_singleton_le (O.pow_mem o _) (aeval_mem_adjoin_singleton _ _)) inv)
    (by convert mul_mem_module (O.neg_mem (mem_of_mul_eq_one (Algebra.adjoin_singleton_le (O.pow_mem o _) (aeval_mem_adjoin_singleton _ _)) inv)) later using 1
        linear_combination -N.t ^ w * inv) le (Side.aeval_eqn_mem (a := b) (s := s') (by simpa [one] using k.col))
  obtain ⟨Q, l⟩ := N.exists_lifts (f := q) (by rwa [Net.functions, one])
  exact ⟨Q, l.keeps, (k.lifts.sub (l.mul h)).range_le (E := fun r' _ => r' = r) (by simpa [Net.eqn, Side.eqn] using small) (by simp +contextual)⟩

variable {B : Base} {ε μ : ℝ} {row col : B.J → Side n} {K : Lin} [Tensor K] [ValuedField K] {S : Set Site} {V : B.J → Type} [∀ j, AddCommGroup (V j)]
  [∀ j, Module (LocalRingAtPrime (B.p j)) (V j)] [∀ j, Module.Free (LocalRingAtPrime (B.p j)) (V j)] [∀ j, Module.Finite (LocalRingAtPrime (B.p j)) (V j)]

theorem Plot.hasDiagonal (P : Plot V row col ε μ) (ψ : Rep K B V S) (one : ∀ j, (col j).ℓ = 1) : (P.cone ψ).HasDiagonal := by
  intro w θ (l : ε ≤ θ) _ t (m : #t * ε ≤ _)
  have pos := P.pos; have p := pos.trans_le l; have : 0 ≤ #t * ε := by positivity
  have q := B.ratio_nat p.le; have k := B.ratio_nat (w := w) (by linarith)
  have le := B.le_of_ratio (B.ratio_add (Side.ratio_mass t P.ratio_col) (B.ratio_add q q)) (B.ratio_add k k) (by linarith)
  simp only [← two_mul] at le
  choose! F keeps point column divides using fun j (h : Nonempty (P.At j) ∧ _) => h.1.some.exists_diagonal (w := B.nat w j) (θ := B.nat θ j) (s := t) (one j) h.2
  have h := P.net.and le
  refine ⟨_, ψ.isFunction (h.mono keeps), fun r c => (ψ.image_le_ball_sup k (h.mono (point · · r c)) le_rfl).trans (sup_le_sup_right (ball_le_ball (by linarith)) _),
    fun c m => ψ.image_le_ball_sup q (h.mono (column · · c m)) ψ.space_inf_le, fun r s m => ?_⟩
  have le := B.le_of_ratio (B.ratio_add (B.ratio_add (B.ratio_add (B.ratio_nat (w := 2 * ε)) q) k) q) (P.ratio_exponent (s := ∅) (by simp; linarith) m) (by linarith)
  obtain ⟨H, h⟩ := skolem.1 <| (h.and ((P.isEqn (w + 9 * θ) ∅ s).and le)).mono fun j h => divides j h.1 r _ _ _ h.2.1.2 h.2.2
  refine ⟨_, ψ.isFunction (h.mono fun _ => And.left), ?_⟩
  simpa only [map_sub, map_mul] using! ψ.image_le_ball_sup (F := P.eqn (w + 9 * θ) ∅ s - H * F) q (h.mono fun _ => And.right) ψ.space_inf_le

end RankTwoForms.Points.Grid
