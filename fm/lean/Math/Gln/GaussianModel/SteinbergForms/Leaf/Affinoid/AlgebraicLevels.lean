import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.Basic
import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.AlgebraicModels

noncomputable section

namespace SteinbergForms.Leaf

open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl Coef)
open Filter
open scoped NNReal Topology
open Rigid

attribute [local irreducible] spectralNorm

variable [SteinbergRankThree.Datum] {n : ℕ} {s : Stage} {Y V : Set (Pt n)} {A B : Subalgebra s.1.int (Pt n → Cl)}

namespace Rigid

open Roots

theorem slope_eq_iff {y : Roots Cl} {j c} : y.slope j = c ↔ y (ℓ ^ j) = 1 + ℓ ^ j * c := by
  rw [Roots.slope, div_eq_iff (by simp), sub_eq_iff_eq_add', mul_comm]

theorem norm_add_exp (x : Roots Cl) {c : Cl} (h : ‖c‖ ≤ (ℓ : ℝ)⁻¹ ^ 2) : ‖(x + exp c) 1 - x 1‖ ≤ (ℓ : ℝ)⁻¹ ^ 2 := by
  rwa [← norm_sub_apply, add_sub_cancel_left, norm_exp (by simpa using h.trans_lt sq_lt), norm_one, one_mul]

theorem exists_slope_eq {x : Roots Cl} {j} (h : ‖log x - x.slope j‖ ≤ (ℓ : ℝ)⁻¹ ^ 2) : ∃ y : Roots Cl, y.slope j = log x ∧ ‖y 1 - x 1‖ ≤ (ℓ : ℝ)⁻¹ ^ 2 := by
  have l : ‖(ℓ : ℚ_[ℓ]) ^ j‖ * ‖log x - x.slope j‖ < (ℓ : ℝ)⁻¹ :=
    (mul_le_of_le_one_left (norm_nonneg _) (by simpa using inv_le_one_of_one_le₀ (one_le_pow₀ ell_gt.le))).trans_lt (h.trans_lt sq_lt)
  have e : ‖(1 + ℓ ^ j * log x) / x (ℓ ^ j) - 1‖ = ‖(ℓ : ℚ_[ℓ]) ^ j‖ * ‖log x - x.slope j‖ := by
    rw [show (1 + ℓ ^ j * log x) / x (ℓ ^ j) - 1 = ℓ ^ j * (log x - x.slope j) / x (ℓ ^ j) by simp [Roots.slope, field]; ring]; simp
  obtain ⟨u, k⟩ := exists_apply_one (e.trans_lt (l.trans ell_inv_lt))
  rw [← k] at e
  have c : ‖log u / ℓ ^ j‖ = ‖log x - x.slope j‖ := by simp [norm_log (e.trans_lt l), e, field]
  refine ⟨_, slope_eq_iff.2 ?_, norm_add_exp x (c.trans_le h)⟩
  have := apply_eq_of_log (x := (ℓ ^ j : ℚ_[ℓ]) • exp (log u / ℓ ^ j)) (y := u) (a := 1) (by simp [Algebra.smul_def, field]) <| by
    rw [← sub_sub_sub_cancel_right _ _ 1]; exact (norm_sub_le' (by rw [Roots.smul_apply, mul_one, norm_exp (c ▸ l), c]) e.le).trans_lt l
  rw [Roots.smul_apply, mul_one] at this
  rw [Roots.add_apply, this, k, mul_div_cancel₀ _ (x.apply_ne_zero _)]

theorem pow_le_of_near {a b : Cl} {N : ℕ} (h : ‖b - a‖ ≤ (ℓ : ℝ)⁻¹ ^ 2) (l : ‖a - 1‖₊ ^ N ≤ (ℓ : ℝ≥0)⁻¹) : ‖b - 1‖₊ ^ N ≤ (ℓ : ℝ≥0)⁻¹ := by
  have h : ‖b - a‖₊ ≤ (ℓ : ℝ≥0)⁻¹ := h.trans sq_lt.le
  obtain k | k := le_total ‖a - 1‖₊ (ℓ : ℝ≥0)⁻¹
  · grw [tri h k]; exact pow_le_of_le_one zero_le inv_ell_lt.le (by rintro rfl; exact inv_ell_lt.not_ge l)
  · grw [tri (h.trans k) le_rfl, l]

variable (n) in
theorem exists_coordinates (k N : ℕ) : ∃ (ξ : Fin n × Fin n → Pt n → Cl) (m : ℕ) (c : ℚ_[ℓ]), m ≠ 0 ∧ c ≠ 0 ∧
    (∀ p, ∀ z ∈ box n k N, ξ p z ^ m - 1 = c • z.log p.1 p.2 ∧ ‖ξ p z - zeta k p z‖ ≤ (ℓ : ℝ)⁻¹ ^ 2) ∧
    (∀ p {𝕜 : Coef} {A : Subalgebra 𝕜.int _}, (·.log p.1 p.2) ∈ hull (box n k N) A → (ξ p ∈ hull (box n k N) A ↔ zeta k p ∈ hull (box n k N) A)) ∧
    ∀ v : Fin n × Fin n → Cl, (∀ p, ‖v p - 1‖₊ ^ N ≤ (ℓ : ℝ≥0)⁻¹) →
      (∀ i i' j j', (v (i, j) ^ m - 1) * (v (i', j') ^ m - 1) = (v (i, j') ^ m - 1) * (v (i', j) ^ m - 1)) → ∃ z ∈ box n k N, ∀ p, ξ p z = v p := by
  obtain ⟨r, o, R⟩ := exists_radius N
  obtain ⟨j, J⟩ := (eventually_small Cl (r := r) o (pow_pos (inv_pos.2 ell_gt_zero) 2)).exists
  let x (p : Fin n × Fin n) (z : Pt n) := (ℓ : ℚ_[ℓ])⁻¹ ^ k • z.entry p.1 p.2
  have X (p z) : x p z 1 = zeta k p z := by simp [x, zeta]
  choose! y a b using fun p z (m : z ∈ box n k N) => exists_slope_eq (J (x p z) (by rw [X]; exact R _ (m p))).2
  refine ⟨(y · · 1), ℓ ^ j, ℓ ^ j * (ℓ : ℚ_[ℓ])⁻¹ ^ k, by simp, by simp, fun p z m => ⟨?_, X p z ▸ b p z m⟩, fun p 𝕜 A L => ?_, fun v l e => ?_⟩
  · simp [← apply_nat_mul, slope_eq_iff.1 (a p z m), x, Algebra.smul_def, mul_assoc, Shtuka.log]
  · have S {f : Pt n → Cl} (c : ℚ_[ℓ]) (m : f ∈ hull (box n k N) A) : (c • f ·) ∈ hull (box n k N) A :=
      near_congr (mul_mem (const_hull (𝕜.algebraMap_mem c)) m) fun z _ => (Algebra.smul_def c (f z)).symm
    have L : (fun z => log (x p z)) ∈ hull (box n k N) A := by simpa only [x, map_smul, Shtuka.log] using S _ L
    have M := S (ℓ ^ j)⁻¹ <| Rigid.log_mem (w := ((ℓ ^ j : ℚ_[ℓ]) • y p ·)) (r := r) (near_congr (add_mem (one_mem _) (mul_mem (ell_pow_mem j) L))
      fun z m => by simp [slope_eq_iff.1 (a p z m)]) o fun z m => ((y p z).norm_mono (b := 1) (by simpa using inv_le_one_of_one_le₀ (one_le_pow₀ ell_gt.le))).trans
        (NNReal.coe_le_coe.2 (R _ (pow_le_of_near (b p z m) (X p z ▸ m p))))
    have u := exp_mem (w := y p - x p) (near_congr (sub_mem M L) (by simp)) fun z m => by rw [Pi.sub_apply, norm_sub_apply]; exact b p z m
    have v := exp_mem (w := x p - y p) (near_congr (sub_mem L M) (by simp)) fun z m => by rw [Pi.sub_apply, norm_sub_apply, norm_sub_rev]; exact b p z m
    exact ⟨fun m => near_congr (mul_mem v m) (by simp [← X]), fun m => near_congr (mul_mem u m) (by simp [← X])⟩
  · choose w W using fun p => exists_apply_one (c := v p) ((R _ (l p)).trans_lt o)
    simp only [← W] at l e ⊢
    have s (p) := norm_add_exp (w p) ((norm_sub_rev ..).trans_le (J _ (R _ (l p))).2)
    let z : Pt n := ⟨fun a b => (ℓ ^ k : ℚ_[ℓ]) • (w (a, b) + exp ((w (a, b)).slope j - log (w (a, b)))), fun a a' b b' => by
      simp only [map_smul, map_add, log_exp, add_sub_cancel, smul_mul_smul_comm, Roots.slope, div_mul_div_comm]; congr 2
      simpa [← apply_nat_mul] using e a a' b b'⟩
    have E (p) : x p z = w p + exp ((w p).slope j - log (w p)) := by simp [x, z]
    simp only [← E] at s
    have m : z ∈ box n k N := fun p => X p z ▸ pow_le_of_near (s p) (l p)
    refine ⟨z, m, fun p => apply_eq_of_log ?_ (lt_of_le_of_lt (by simpa using norm_add_le' (b p z m) (s p)) sq_lt)⟩
    simpa [sub_eq_zero] using log_of_eq_one (x := (ℓ ^ j : ℚ_[ℓ]) • (y p z - w p)) (by simp [slope_eq_iff.1 (a p z m), E, ← slope_eq_iff.1 rfl])

variable (Y) in
def radicals : Subalgebra Cl (Pt n → Cl) where
  carrier := {f | ∀ ⦃E : Type⦄ [Field E] (φ : (Pt n → Cl) →+* E) (F : Subfield E), (∀ f g, (∀ z ∈ Y, f z = g z) → φ f = φ g) →
    (∀ (x : E) (m : ℕ), m ≠ 0 → x ^ m ∈ F → x ∈ F) → (∀ c, φ (fun _ => c) ∈ F) → (∀ i j, φ (·.log i j) ∈ F) → φ f ∈ F}
  add_mem' h k _ _ φ F a b c d := by rw [map_add]; exact add_mem (h φ F a b c d) (k φ F a b c d)
  mul_mem' h k _ _ φ F a b c d := by rw [map_mul]; exact mul_mem (h φ F a b c d) (k φ F a b c d)
  algebraMap_mem' c _ _ _ _ _ _ h _ := h c

end Rigid

variable (s Y A) in
protected structure Stage.Model : Prop extends Rigid.Model Y A where
  inside : Inside Y
  le_ring : A ≤ s.ring Y
  zeta_mem (p) : zeta s.2 p ∈ hull Y A
  log (i j) : ∃ g ∈ frac A, ∀ z ∈ Y, g z = z.log i j

theorem Stage.zeta_mem (s : Stage) (p) : zeta s.2 p ∈ s.polys n := entry_mem_polys _ _ (by simp)

namespace Stage.Model

variable (h : s.Model Y A)
include h

theorem mem {f} : f ∈ hull Y A ↔ s.Analytic Y f := by
  have P {g} (m : g ∈ s.polys n) : g ∈ hull Y A := comp_mem id m (fun _ => const_hull) fun i j a l => by
    obtain ⟨q, o, b⟩ := h.inside.exists_le ((ℓ : ℚ_[ℓ])⁻¹ ^ s.2)
    simpa using apply_mem (w := fun z : Pt n => (ℓ : ℚ_[ℓ])⁻¹ ^ s.2 • z.entry i j) (near_congr (h.zeta_mem (i, j)) (by simp [zeta])) (r := q) o
      (by simpa [← NNReal.coe_le_coe] using b i j) (a := ℓ ^ s.2 * a) (by simpa [inv_mul_le_one₀ (pow_pos ell_gt_zero _)])
  refine ⟨fun m => mem_ring.1 (hull_le h.le_ring m), fun a => hull_le (A := s.fractions Y) (fun f ⟨g, a, d, b, k⟩ => ?_) a.mem⟩
  exact near_congr (mul_mem (P a) (h.inv_mem (P b) one_pos fun z m => (k z m).1)) fun z m => by simp [← (k z m).2, ne_of_le one_pos (k z m).1]

theorem of_le (k : Rigid.Model V B) (l : V ⊆ Y) (a : A ≤ B) (b : B ≤ s.ring V) : s.Model V B :=
  ⟨k, h.inside.subset l, b, fun p => hull_mono a (near_subset l (h.zeta_mem p)), fun i j => (h.log i j).imp fun _ k => ⟨frac_mono a k.1, fun z m => k.2 z (l m)⟩⟩

theorem le_subset (l : V ⊆ Y) : A ≤ s.ring V := fun _ m => ((mem_ring.1 (h.le_ring m)).subset l).mem

theorem sep {ι : Type} [Finite ι] {f} {g : ι → Pt n → Cl} {c} (a : s.Analytic Y f) (b : ∀ i, s.Analytic Y (g i)) (p : 0 < c) (l : ∀ z ∈ Y, c ≤ ‖f z‖₊ ∨ ∃ i, c ≤ ‖g i z‖₊)
    (v : V = {z ∈ Y | ∀ i, ‖g i z‖₊ ≤ ‖f z‖₊}) : ∃ B, s.Model V B ∧ (∀ i, s.Analytic V (g i / f)) ∧ B ≤ near V (join A (.range (g · / f))) := by
  obtain ⟨B, k, x, y⟩ := h.toModel.sep (h.mem.2 a) (fun i => h.mem.2 (b i)) p l v
  have u : V ⊆ Y := fun _ m => (v.le m).1
  have r (i) : s.Analytic V (g i / f) := div_eq_mul_inv (g i) f ▸ ((b i).subset u).mul
    ((a.subset u).inv p fun z m => (l z (u m)).elim id fun ⟨i, l⟩ => l.trans ((v.le m).2 i))
  exact ⟨B, h.of_le k u x (y.trans (near_le (join_le (h.le_subset u) (Set.forall_mem_range.2 fun i => (r i).mem)))), r, y⟩

theorem one_le {v} (i : v ∈ frac A) : s.Model {z ∈ Y | 1 ≤ ‖v z‖₊} (join A {v⁻¹}) := by
  refine h.of_le ?_ (Set.sep_subset ..) le_join (join_le (h.le_subset (Set.sep_subset ..))
    (forall_eq.2 (((h.mem.1 (h.frac_le i)).subset (Set.sep_subset ..)).inv one_pos fun _ => And.right).mem))
  convert h.subset (h.extend (Set.finite_singleton v⁻¹) i (le_frac (mem_join rfl)) (forall_eq.2 ⟨1, one_mem _, fun _ => inv_mul_cancel₀⟩)) (Set.sep_subset ..) using 1
  ext z; by_cases e : v z = 0 <;> simp [e, inv_le_one₀]

end Stage.Model

theorem Rigid.Inside.exists_model (h : Inside Y) (s : Stage) : ∃ W ⊇ Y, ∃ (κ : Type) (_ : Finite κ) (t : κ → Pt n → Cl),
    s.Model W (Algebra.adjoin _ (.range t)) ∧ ∀ j, t j ∈ radicals Y ∧ ∀ z ∈ Y, ‖t j z‖₊ < 1 := by
  obtain ⟨N, b⟩ := h.exists_box s.2
  have lt {x : ℝ≥0} {N : ℕ} (l : x ^ N ≤ (ℓ : ℝ≥0)⁻¹) : x < 1 := lt_of_not_ge fun k => inv_ell_lt.not_ge ((one_le_pow₀ k).trans l)
  have up {x : ℝ≥0} (l : x ^ N ≤ (ℓ : ℝ≥0)⁻¹) : x ^ (N + 1) < (ℓ : ℝ≥0)⁻¹ := by grw [pow_succ, l]; exact mul_lt_of_lt_one_right inv_ell_pos (lt l)
  have l : Y ⊆ box n s.2 (N + 1) := fun z m p => (up (b z m p).le).le
  obtain ⟨ξ, m, c, o, p, E, H, P⟩ := exists_coordinates n s.2 (N + 1)
  have I := inside_box n s.2 (N + 1)
  let t := Sum.elim (ξ · - 1) fun p => (ξ p - 1) ^ (N + 1) * fun _ => (ℓ : Cl)⁻¹
  let A := Algebra.adjoin s.1.int (.range t)
  have T (j) : t j ∈ A := Algebra.subset_adjoin ⟨j, rfl⟩
  have X (p) : ξ p ∈ A := by simpa [t] using add_mem (T (.inl p)) A.one_mem
  have M : Rigid.Model (box n s.2 (N + 1)) A := by
    refine ⟨⟨Subalgebra.fg_def.2 ⟨_, Set.toFinite _, rfl⟩, fun φ i o => ?_⟩, Algebra.adjoin_le (Set.range_subset_iff.2 fun j z m => ?_)⟩
    · let x (p) : A := ⟨_, X p⟩
      have e (p) : (φ (x p) - 1) ^ (N + 1) = φ ⟨_, T (.inr p)⟩ * ℓ := by
        rw [← map_natCast φ, ← map_mul, ← map_one φ, ← map_sub, ← map_pow]; congr 1; ext; simp [x, t]
      obtain ⟨z, u, k⟩ := P (φ <| x ·) (fun p => by grw [← nnnorm_pow, e, nnnorm_mul, i]; simp) fun a a' b b' => by
        simpa [sub_eq_zero] using o ((x (a, b) ^ m - 1) * (x (a', b') ^ m - 1) - (x (a, b') ^ m - 1) * (x (a', b) ^ m - 1)) <|
          mem_null.2 fun z m => by simp [x, (E _ z m).1, Shtuka.log, z.minor a a' b b']
      refine ⟨z, u, DFunLike.congr_fun (AlgHom.adjoin_ext (φ₂ := ev A z) ?_)⟩
      rintro _ ⟨p | p, rfl⟩
      exacts [show φ (x p - 1) = _ by simp [t, k], by simp [t, k, e]]
    · have := fun p => pow_le_of_near (E p z m).2 (m p)
      cases j; exacts [(lt (this _)).le, by simpa [t] using this _]
  have L (i j) : ∃ g ∈ frac A, ∀ z ∈ box n s.2 (N + 1), g z = z.log i j :=
    ⟨_, mul_mem (const_frac (s.1.algebraMap_mem c⁻¹)) (le_frac (sub_mem (pow_mem (X (i, j)) m) A.one_mem)), fun z m => by simp [(E _ z m).1, Algebra.smul_def, p]⟩
  have R (p) : ξ p - 1 ∈ radicals Y := (radicals Y).sub_mem (x := ξ p) (fun _ _ φ F e r k L => r _ m o <| by
    rw [← map_pow, e _ ((fun _ => algebraMap _ _ c) * (·.log p.1 p.2) + 1) fun z m => by simp [← Algebra.smul_def, ← (E p z (l m)).1], map_add, map_mul]
    exact add_mem (mul_mem (k _) (L _ _)) (k 1)) (one_mem _)
  have a (p) := sub_mem ((H p (I.analytic_log s _ _).mem).2 (Stage.Analytic.of_polys (s.zeta_mem p)).mem) (one_mem _)
  refine ⟨_, l, _, inferInstance, t, ⟨M, I, Algebra.adjoin_le (Set.range_subset_iff.2 (Sum.rec a fun p => mul_mem (pow_mem (a p) _) (const_hull (by simp)))), fun p => ?_, L⟩, ?_⟩
  · obtain ⟨g, m, e⟩ := L p.1 p.2
    exact (H p (near_congr (M.frac_le m) e)).1 (M.le_hull (X p))
  have s (p z m) := pow_le_of_near (E p z (l m)).2 (b z m p).le
  rintro (p | p)
  exacts [⟨R p, fun z m => lt (s p z m)⟩, ⟨mul_mem (pow_mem (R p) _) (Subalgebra.algebraMap_mem ..), fun z m => by simpa [t] using up (s p z m)⟩]

theorem Stage.Affinoid.exists_model [NeZero n] (h : s.Affinoid Y) : ∃ A, s.Model Y A := by
  obtain ⟨W, l, _, _, _, M, -⟩ := h.1.inside.exists_model s
  obtain ⟨-, d, a, t, b, rfl⟩ := h
  refine (M.sep (g := fun i : Option t => i.elim 1 (↑)) (.of_polys a) (Option.rec (.const (one_mem _)) fun i => .of_polys (b _ i.2)) one_pos
    (fun _ _ => .inr ⟨none, by simp⟩) (Set.ext fun z => ?_)).imp fun _ => And.left
  exact (and_iff_right_of_imp (@l z)).symm.trans (and_congr_right' (by simp [Option.forall]))

end SteinbergForms.Leaf
