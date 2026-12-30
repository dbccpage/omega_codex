import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.Hartogs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.DirectImage
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers
open Function
open scoped UpperHalfPlane
variable {S M ι α β : Type} [Ring S] [AddCommGroup M] [Module S M] [Module ℂ M]

theorem apart_roots {τ : ℍ} {x : α → ℂ} (ap : Apart τ x) (n : ℕ) : Apart τ fun p : α × Fin n × Fin n => (x p.1 + smallPeriod τ p.2) / n := by
  rintro ⟨i, p⟩ ⟨j, q⟩ ne ⟨v, e⟩
  have z : (n : ℂ) ≠ 0 := mod_cast p.1.pos.ne'
  simp only [← sub_div, eq_div_iff z] at e
  obtain rfl : i = j := by_contra fun k => ap k <| by
    convert add_mem (int_mul_mem_periods n (period_mem v)) (sub_mem (smallPeriod_mem (τ := τ) q) (smallPeriod_mem p)) using 1
    push_cast; linear_combination -e
  have k : ((p.1.1, p.2.1) : ℤ × ℤ) = (q.1.1 + n * v.1, q.2.1 + n * v.2) := period_injective τ <| by
    simp only [smallPeriod, period_apply] at e ⊢; push_cast at e ⊢; linear_combination -e
  have one {a b : Fin n} {v : ℤ} (h : (a.1 : ℤ) = b.1 + n * v) : a = b :=
    Fin.ext ((Nat.modEq_iff_dvd.2 ⟨-v, by rw [h]; ring⟩).eq_of_lt_of_lt a.2 b.2)
  exact ne (Prod.ext rfl (Prod.ext (one (congrArg Prod.fst k)) (one (congrArg Prod.snd k))))

variable [Fintype α] [Fintype β]

theorem IsFlat.eq_zero_of_cosets {τ : ℍ} {Γ : Line S M} {d c φ} (h : IsFlat τ Γ) (m : φ ∈ Γ d c) (r r' : ℕ) {x : α → ℂ} {x' : β → ℂ}
    (ap : Apart τ x) (ap' : Apart τ x') (dis : ∀ i j, r' * x i - r * x' j ∉ periods τ) (z : ∀ i y, r * y - x i ∈ periods τ → φ y = 0)
    (z' : ∀ j y, r' * y - x' j ∈ periods τ → φ y = 0) (l : d ≤ Fintype.card α * r ^ 2 + Fintype.card β * r' ^ 2) : φ = 0 := by
  have k {n : ℕ} (x : ℂ) (p : Fin n × Fin n) : n * ((x + smallPeriod τ p) / n) - x ∈ periods τ := by
    rw [mul_div_cancel₀ _ (mod_cast p.1.pos.ne')]; simpa using smallPeriod_mem p
  have far {i j y y'} (a : r * y - x i ∈ periods τ) (b : r' * y' - x' j ∈ periods τ) : y - y' ∉ periods τ := fun e => dis i j <| by
    convert add_mem (sub_mem (int_mul_mem_periods r b) (int_mul_mem_periods r' a)) (int_mul_mem_periods (r * r') e) using 1
    push_cast; ring
  refine h.eq_zero m (y := Sum.elim (fun p : α × Fin r × Fin r => (x p.1 + smallPeriod τ p.2) / r)
    fun p : β × Fin r' × Fin r' => (x' p.1 + smallPeriod τ p.2) / r') ?_ (by simpa [sq] using l) ?_
  · rintro (p | p) (q | q) n
    exacts [apart_roots ap r (by simpa using n), far (k _ _) (k _ _), fun e => far (k _ q.2) (k _ p.2) (sub_mem_comm_iff.1 e),
      apart_roots ap' r' (by simpa using n)]
  · rintro (p | p)
    exacts [z _ _ (k _ _), z' _ _ (k _ _)]

namespace Sheaf
variable [Algebra ℂ S] [IsScalarTower ℂ S M] [Fintype ι] {τ : Bool → ℍ} (F : Sheaf S M ι τ) {f f' : Bool} {s t : ι → ℤ} {d d' : ℤ} {c c' : ℂ}
  {Φ : ℂ → ℂ → M}

theorem exists_extend (h : Compatible f s f' t) {g : α → ℂ} {g' : β → ℂ} {φ : β → ℂ → M} {ψ : α → ℂ → M} {d : ℕ} (ap : Apart (τ f) g)
    (ap' : Apart (τ f') g') (l : d ≤ Fintype.card α) (l' : d' ≤ Fintype.card β) (m : ∀ j, φ j ∈ F.Γ f s d c) (m' : ∀ i, ψ i ∈ F.Γ f' t d' c')
    (e : ∀ i j, φ j (g i) = ψ i (g' j)) : ∃ Φ ∈ plane (F.Γ f s d c) (F.Γ f' t d' c'), (∀ j y, Φ y (g' j) = φ j y) ∧ ∀ i, Φ (g i) = ψ i := by
  obtain ⟨k⟩ : Nonempty (Fin d ↪ α) := Embedding.nonempty_of_card_le (by simpa)
  let Φ y z := ∑ i, (F.Γ f s).lag (τ f) c (g ∘ k) i y (ψ (k i) z)
  have a (y) : Φ y ∈ F.Γ f' t d' c' := by
    simpa only [Finset.sum_fn] using sum_mem fun i (_ : i ∈ Finset.univ) => F.lagrangeBasis_comp_mem h (m' (k i)) c (g ∘ k) i y
  have b (j y) : Φ y (g' j) = φ j y := by rw [(F.flat f h.left).eq_sum_lagrangeBasis (m j) (ap.comp k.injective) (by simp)]; simp [Φ, e]
  exact ⟨Φ, ⟨fun z => by simpa using (F.flat f h.left).sum_lagrange_mem c (g ∘ k) fun i => ψ (k i) z, a⟩, b,
    fun i => (F.flat f' h.right).ext (a _) (m' i) ap' l' fun j => by rw [b, e]⟩

theorem exists_slant (h : Compatible f s f t) (p : Φ ∈ plane (F.Γ f s d c) (F.Γ f t d' c')) (m n : ℤ) (a : m ≠ 0) (b : n ≠ 0) (x x' : ℂ) :
    ∃ (Γ : Line S M) (e : ℂ), IsFlat (τ f) Γ ∧ (fun y => Φ (m * y + x) (n * y + x')) ∈ Γ (m ^ 2 * d + n ^ 2 * d') e := by
  have k := LinearIndependent.pair_iff.1 (show LinearIndependent ℤ ![s, t] by simpa [Compatible] using h)
  have z : m • s + n • t ≠ 0 := fun e => a (k _ _ e).1
  exact ⟨_, _, F.flat f z, F.diagonal_mem (Φ := fun y z => Φ (m * y + x) (n * z + x'))
    (.same (LinearIndependent.pair_iff.2 fun u v e => by simpa [a, b] using k (u * m) (v * n) (by simpa only [mul_smul] using e))) z
    ⟨fun _ => F.scale h.left a ((F.flat f h.left).shift (p.1 _) x), fun _ => F.scale h.right b ((F.flat f h.right).shift (p.2 _) x')⟩⟩

theorem eq_zero_on_slant (h : Compatible f s f t) (p : Φ ∈ plane (F.Γ f s d c) (F.Γ f t d' c')) {g : α → ℂ} {x y z : ℂ} (ap : Apart (τ f) g)
    (l : d ≤ Fintype.card α) (l' : d' ≤ Fintype.card α) (gen : ∀ i j, 2 * g i - g j + x ∉ periods (τ f))
    (row : ∀ j y, 2 * y - g j + x ∈ periods (τ f) → Φ y (g j) = 0) (col : ∀ i z, 2 * g i - z + x ∈ periods (τ f) → Φ (g i) z = 0)
    (e : 2 * y - z + x ∈ periods (τ f)) : Φ y z = 0 := by
  obtain ⟨Γ, _, k, m⟩ := F.exists_slant h p 1 2 one_ne_zero two_ne_zero 0 x
  simp only [Int.cast_one, one_mul, add_zero, Int.cast_ofNat] at m
  have A (z) := (F.flat f h.left).automorphic (p.1 z)
  have B (y) := (F.flat f h.right).automorphic (p.2 y)
  refine (B y).eq_zero_of_sub_mem (congrFun (k.eq_zero_of_cosets m 1 2 ap (ap.add_const (-x)) (fun i j => ?_) (fun i y e => ?_) (fun j y e => ?_)
    (by push_cast; omega)) y) (by convert neg_mem e using 1; ring)
  · convert gen i j using 2; push_cast; ring
  · exact (A _).eq_zero_of_sub_mem (col i _ (by convert int_mul_mem_periods (-2) e using 1; push_cast; ring)) (by simpa using e)
  · exact (B _).eq_zero_of_sub_mem (row j _ (by convert e using 1; push_cast; ring)) (by convert e using 1; push_cast; ring)

theorem eq_zero_of_slants (h : Compatible f s f t) (p : Φ ∈ plane (F.Γ f s d c) (F.Γ f t d' c')) {g : α → ℂ} {x : β → ℂ} (ap : Apart (τ f) g)
    (ap' : Apart (τ f) x) {a b : ℕ} (pa : 0 < a) (pb : 0 < b) (row : ∀ j y, Φ y (g j) = 0)
    (slant : ∀ k y z, 2 * y - z + x k ∈ periods (τ f) → Φ y z = 0)
    (l : (-2 * b) ^ 2 * d + a ^ 2 * d' ≤ Fintype.card α * a ^ 2 + Fintype.card β * (4 * b + a) ^ 2) (y z : ℂ) : Φ y z = 0 := by
  refine congrFun ((F.flat f h.left).eq_of_countable (p.1 z) (zero_mem _) (Set.countable_iUnion fun q : α × β => (countable_periods (τ f)).preimage
    (f := fun y => (4 * b + a : ℕ) * (g q.1 + -z) - a * (x q.2 + (2 * y - z))) fun _ _ e => by simpa [pa.ne'] using e) fun y gen => ?_) y
  obtain ⟨Γ, _, k, m⟩ := F.exists_slant h p (-2 * b) a (by omega) (by omega) y z
  simpa using congrFun (k.eq_zero_of_cosets m a (4 * b + a) (ap.add_const (-z)) (ap'.add_const (2 * y - z))
    (fun i j e => gen (Set.mem_iUnion.2 ⟨(i, j), e⟩))
    (fun j w e => ((F.flat f h.right).automorphic (p.2 _)).eq_zero_of_sub_mem (row j _) (by convert e using 1; push_cast; ring))
    (fun j w e => slant j _ _ (by convert neg_mem e using 1; push_cast; ring)) (mod_cast l)) 0

theorem grid_eq_zero (h : Compatible f s f t) (T : Bell τ) {w : Fin T.side → Fin T.side → M}
    (row : ∀ j, ∃ φ ∈ F.Γ f s (T.a f) (2 * T.b f * T.grid f j), ∀ i, φ (T.grid f i) = w i j)
    (col : ∀ i, ∃ φ ∈ F.Γ f t (T.c f) (2 * T.b f * T.grid f i), ∀ j, φ (T.grid f j) = w i j) (z : ∀ i j, j.1 < T.e f → w i j = 0) (i j) : w i j = 0 := by
  choose φ m e using row
  choose ψ m' e' using col
  obtain ⟨pa, pb, -⟩ := T.pos f
  have l := T.lt_side f
  have ap := T.apart f
  have le : T.e f ≤ T.c f := le_of_mul_le_mul_left (by rw [T.det]; omega) pa
  obtain ⟨x, ap', gen⟩ := exists_apart (τ f) (Fin (T.b f))
    (Set.countable_iUnion fun i => Set.countable_iUnion fun j => (countable_periods (τ f)).preimage (add_right_injective (2 * T.grid f i - T.grid f j)))
  simp only [Set.mem_iUnion, not_exists] at gen
  let θ y z := ∏ k, sigma (τ f) (2 * y - z + x k)
  have A (z) : (θ · z) ∈ Sec (τ f) (4 * T.b f) (2 * ∑ k, x k - 2 * T.b f * z) :=
    Sec.cast (Sec.prod .univ fun k _ => by simpa only [sub_add_eq_add_sub, add_sub_assoc, Int.cast_ofNat] using sigma_affine_mem (τ f) 2 (x k - z) :
      _ ∈ Sec _ (∑ _, 2 ^ 2) (∑ k, 2 * (x k - z))) (by simp [mul_comm]) (by simp [← Finset.mul_sum]; ring)
  have B (y) : θ y ∈ Sec (τ f) (T.b f) (-∑ k, x k - 2 * T.b f * y) :=
    Sec.cast (Sec.prod .univ fun k _ => by convert Sec.reflect (sigma_add_mem (τ f) (x k + 2 * y)) using 3; ring :
      _ ∈ Sec _ (∑ _, 1) (∑ k, -(x k + 2 * y))) (by simp) (by simp [Finset.sum_add_distrib]; ring)
  have Z {k y z} (e : 2 * y - z + x k ∈ periods (τ f)) : θ y z = 0 := Finset.prod_eq_zero (Finset.mem_univ k) (sigma_eq_zero.2 e)
  obtain ⟨Φ, p, r, c⟩ := F.exists_extend h (d := T.a f + 4 * T.b f) (d' := T.c f + T.b f) (c := 2 * ∑ k, x k) (c' := -∑ k, x k) ap ap
    (by simp; omega) (by simp; omega) (fun j => Line.cast ((F.flat f h.left).mul (A (T.grid f j)) (m j)) (by simp) (by simp))
    (fun i => Line.cast ((F.flat f h.right).mul (B (T.grid f i)) (m' i)) rfl (by simp)) (by simp [e, e'])
  have k := F.eq_zero_of_slants h p (ap.comp (Fin.castLE_injective (by omega : T.e f ≤ T.side))) ap' pa pb (fun j y => ?_)
    (fun k y z => F.eq_zero_on_slant h p ap (by simp; omega) (by simp; omega) (gen k) (fun j y e => by simp [r, Z e]) fun i z e => by simp [c, Z e])
    ?_ (T.grid f i) (T.grid f j)
  · rwa [r, e, smul_eq_zero_iff_right (Finset.prod_ne_zero_iff.2 fun k _ => sigma_ne_zero (gen k i j))] at k
  · rw [comp_apply, r, (F.flat f h.left).eq_zero (m _) (ap.comp (Fin.castLE_injective (by omega : T.a f ≤ T.side))) (by simp)
      fun i => (e _ _).trans (z _ _ j.2)]
    simp
  · have d := T.det f
    zify at d
    simp only [Fintype.card_fin]; push_cast; exact le_of_eq (by linear_combination T.a f * d)

end Sheaf
