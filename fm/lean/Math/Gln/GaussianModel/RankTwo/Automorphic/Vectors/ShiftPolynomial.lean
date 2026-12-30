import Gln.GaussianModel.RankTwo.Automorphic.Vectors.Shift

noncomputable section
namespace Automorphic.Vectors
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement ComplexConjugate Tate
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped ContDiff Matrix.Norms.Operator Classical NNReal
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {H : Fn F} {Ω : Set (GA F)} {ν ν' : Idele F →* ℝ≥0}

def shifts (P : List (Idele F × ℂ)) : Fn F →L[ℂ] Fn F := (P.map fun p => leftBy (diagonalGL p.1 1) - p.2 • 1).prod

@[simp] theorem shifts_nil (H : Fn F) : shifts [] H = H := rfl
theorem shifts_cons (p P) (H : Fn F) (g) : shifts (p :: P) H g = shifts P H (diagonalGL p.1 1 * g) - p.2 * shifts P H g := rfl
theorem shifts_append (P Q) (H : Fn F) : shifts (P ++ Q) H = shifts P (shifts Q H) := by simp [shifts]

theorem shifts_perm {P Q : List (Idele F × ℂ)} (h : P.Perm Q) : shifts P = shifts Q :=
  (h.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun p q => by ext; simp [← mul_assoc, diagonalGL_mul, mul_comm p.1]; ring))

theorem shifts_dominated (m : H ∈ dominated Ω ν) : ∀ P, shifts P H ∈ dominated Ω ν
  | [] => m
  | p :: P => sub_mem (leftBy_dominated p.1 (shifts_dominated m P)) (Submodule.smul_of_tower_mem _ p.2 (shifts_dominated m P))

open Polynomial in
theorem exists_mul_poly {p q : ℂ[X]} (a : p.Monic) (b : q.Monic) (t : GA F) : ∃ P : ℂ[X], P.Monic ∧ ∀ I : Ideal (Fn F), (∀ H ∈ I, leftBy t H ∈ I) →
    (∀ H ∈ I, star H ∈ I) → ∀ G H, aeval (leftBy t) p G ∈ I → aeval (leftBy t) q H ∈ I → aeval (leftBy t) P (G * star H) ∈ I := by
  induction a using monic_induction generalizing q with
  | one => exact ⟨1, monic_one, by simp +contextual [Ideal.mul_mem_right]⟩
  | step r p _ ih =>
  induction b using monic_induction with
  | one => exact ⟨1, monic_one, by simp +contextual [Ideal.mul_mem_left]⟩
  | step s q b k =>
  obtain ⟨Q, d, k⟩ := k
  obtain ⟨P, c, h⟩ := ih ((monic_X_sub_C s).mul b)
  refine ⟨P * Q * (X - C (r * conj s)), (c.mul d).mul (monic_X_sub_C _), fun I i j G H g h' => ?_⟩
  have dvd {p G} (m : aeval (leftBy t) p G ∈ I) (u v w : ℂ[X]) (e : u * v = w * p) : aeval (leftBy t) u (aeval (leftBy t) v G) ∈ I := by
    rw [← mul_apply_eq_comp, ← map_mul, e, map_mul]
    clear e
    induction w using Polynomial.induction_on with
    | C c => simpa using I.smul_of_tower_mem c m
    | add _ _ p q => rw [map_add]; exact add_mem p q
    | monomial n c p => rw [pow_succ', mul_left_comm, map_mul (aeval _), aeval_X]; exact i _ p
  rw [map_mul (aeval _), mul_apply_eq_comp]
  convert I.add_mem (dvd (h I i j _ _ (dvd g p (X - C r) 1 (by ring)) (dvd h' _ X X (mul_comm ..))) (P * Q) 1 Q (by ring))
    (dvd (k I i j _ _ (dvd g _ (C r) (C r) (mul_comm ..)) (dvd h' q (X - C s) 1 (by ring))) (P * Q) 1 P (by ring)) using 1
  rw [← map_add]; refine congrArg _ ?_
  ext; simp [Algebra.algebraMap_eq_smul_one]; ring

theorem le_of_two_bounds {x a b K L : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) (r : 0 ≤ K) (s : 0 ≤ L) (h : x ≤ K * (a * a)) (k : x ≤ L * (b * b)) : x ≤ (K + L) * (a * b) := by
  obtain l | l := le_total a b
  exacts [h.trans (by gcongr; linarith), k.trans (by gcongr; linarith)]

variable (R : Space f) (S : Finset (Place F))

def Space.Flat (ν : Idele F →* ℝ≥0) : Prop := ∃ P : List (Idele F × ℂ), (∀ p ∈ P, inorm p.1 < 1 ∧ ∀ v ∉ S, ev v p.1.1 = 1) ∧
  ∀ {T φ φ' Ω}, R.Has T φ → R.Has T φ' → IsCompact Ω → shifts P (W φ * star (W φ')) ∈ dominated Ω ν

variable {R S} in
theorem Space.Bounds.flat {t} (b : R.Bounds t ν) (l : inorm t < 1) (e : ∀ v ∉ S, ev v t.1 = 1) : R.Flat S ν := by
  obtain ⟨p, mon, b⟩ := b
  obtain ⟨q, mon, h⟩ := exists_mul_poly mon mon (diagonalGL t 1)
  obtain ⟨P, a, eq⟩ : ∃ P, (∀ p ∈ P, p.1 = t) ∧ shifts P = q.aeval (leftBy (diagonalGL t 1)) := by
    clear h
    induction mon using monic_induction with
    | one => exact ⟨[], by simp [shifts]⟩
    | step r p _ ih => obtain ⟨P, a, e⟩ := ih; exact ⟨(t, r) :: P, List.forall_mem_cons.2 ⟨rfl, a⟩, by simp [← e, shifts, Algebra.algebraMap_eq_smul_one]⟩
  exact ⟨P, fun p m => a p m ▸ ⟨l, e⟩, fun m m' c => eq ▸ h _ (fun _ => leftBy_dominated t) (fun _ ⟨K, l⟩ => ⟨K, by simpa using l⟩) _ _ (b m c) (b m' c)⟩

theorem Space.flat (A : ℕ) : R.Flat S (((∏ w, sizeInf w ^ w.mult) * ∏ v ∈ S, sizeAt v) ^ A) := by
  let M : Submonoid (Idele F →* ℝ≥0) := {
    carrier := {ν | ∀ A : ℕ, R.Flat S (ν ^ A)}
    one_mem' A := ⟨[], by simp, fun {_ φ φ'} _ _ _ _ => ⟨‖W φ * star (W φ')‖₊, fun _ _ _ => by simpa using (W φ * star (W φ')).norm_coe_le_norm _⟩⟩
    mul_mem' {ν ν'} p q A := by
      obtain ⟨⟨P, a, p⟩, Q, b, q⟩ := And.intro (p (A + A)) (q (A + A))
      refine ⟨P ++ Q, List.forall_mem_append.2 ⟨a, b⟩, fun m m' c => ?_⟩
      obtain ⟨⟨K, p⟩, L, q⟩ := And.intro (shifts_dominated (p m m' c) Q) (shifts_dominated (q m m' c) P)
      rw [← shifts_append, pow_add] at p q
      rw [shifts_perm List.perm_append_comm] at p
      rw [mul_pow]
      exact ⟨K + L, fun k i y => le_of_two_bounds ((ν ^ A) y).2 ((ν' ^ A) y).2 K.2 L.2 (p k i y) (q k i y)⟩ }
  refine M.mul_mem (M.prod_mem fun w _ => M.pow_mem (fun A => ?_) _) (M.prod_mem fun v m A => ?_) A
  · obtain ⟨t, l, b⟩ := R.bounds_infinite w A
    exact b.flat l (by simp)
  · exact (R.bounds_prime v A).flat (by simpa using inv_lt_one_of_one_lt₀ (one_lt_pnorm' v)) fun w n => ev_primeIdele_ne (ne_of_mem_of_not_mem m n).symm

theorem Space.exists_shifts (A : ℕ) : ∃ P : List (Idele F × ℂ), (∀ p ∈ P, inorm p.1 < 1 ∧ ∀ v ∉ S, ev v p.1.1 = 1) ∧
    ∀ {T φ φ'} {Ω : Set (GA F)}, R.Has T φ → R.Has T φ' → IsCompact Ω → ∃ N ≠ 0, ∀ B, ∃ C ≥ 0, ∀ k ∈ Ω, ∀ y,
      ‖shifts P (W φ * star (W φ')) (diagonalGL y 1 * k)‖ ≤ C * (mixedEmbedding.norm (arch y.1) * ∏ v ∈ S, ‖ev v y.1‖) ^ A * envelope N B y.1 := by
  obtain ⟨P, a, h⟩ := R.flat S (A + A)
  refine ⟨P, a, fun {T φ φ' Ω} m m' c => ?_⟩
  obtain ⟨N, n, l⟩ : ∃ N ≠ 0, ∀ B, ∃ C ≥ 0, ∀ k ∈ Ω, ∀ y, ‖shifts P (W φ * star (W φ')) (diagonalGL y 1 * k)‖ ≤ C * envelope N B y.1 := by
    clear a h
    induction P generalizing Ω with
    | nil =>
      refine (m.le_envelope c).imp fun N => .imp_right fun l B => ?_
      obtain ⟨C, p, l⟩ := l B
      exact ⟨C * ‖star (W φ')‖, by positivity, fun k i y => (norm_mul_le_of_le (l k i y) ((star (W φ')).norm_coe_le_norm _)).trans_eq (mul_right_comm ..)⟩
    | cons t P ih =>
      refine (ih (c.union (c.image (continuous_const_mul (diagonalGL t.1 1))))).imp fun N => .imp_right fun l B => ?_
      obtain ⟨C, p, l⟩ := l B
      refine ⟨C + ‖t.2‖ * C, by positivity, fun k i y => ?_⟩
      rw [shifts_cons, ← mul_assoc, diagonalGL_mul, mul_comm t.1, ← diagonalGL_mul, mul_assoc]
      grw [norm_sub_le, norm_mul, l k (.inl i), l _ (.inr ⟨k, i, rfl⟩), add_mul, mul_assoc]
  refine ⟨N, n, fun B => ?_⟩
  obtain ⟨⟨K, h⟩, C, p, l⟩ := And.intro (h m m' c) (l (B + B))
  refine ⟨K + C, by positivity, fun k i y => mul_assoc (K + C : ℝ) .. ▸ le_of_two_bounds ?_ ?_ K.2 p ((h k i y).trans_eq ?_) ((l k i y).trans_eq ?_)⟩
  · have := mixedEmbedding.norm_nonneg (arch y.1); positivity
  · unfold envelope; positivity
  · have e (w) : (inf w y).1 = y.1.1 w := rfl
    simp [← pow_add, mixedEmbedding.norm_apply, normAtPlace_arch, sizeInf, sizeAt, e]
  · unfold envelope; split <;> simp [pow_add]

end Automorphic.Vectors
