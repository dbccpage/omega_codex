import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Reduction.FiniteGeneration

noncomputable section

namespace SteinbergForms.Abelian.Reduction
open Filter IsLocalRing

variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {A : Torus V ι} {H H' : Matrix ι ι ℂ} {Λ : Submodule ℤ V} {f g : Fn ι} {q m : ℕ}
  {O : ValuationSubring ℂ}

theorem Pos.exists_part (p : Pos A H) (k : ℕ) {d : ℕ} (h : A.Divisible Λ H (k * d)) (z : 0 < k := by decide) : ∃ K, Pos A K ∧ A.Divisible Λ K d ∧ H = k • K :=
  ⟨(k : ℚ)⁻¹ • H, p.smul (by positivity), fun a i b j => (h a i b j).imp fun n e => by simp [smul_form, e, mul_assoc, z.ne'],
    by rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by positivity)]⟩

theorem val_neg (a) : val A H (dilate (-1) f) a = val A H f (-a) := by simpa using val_dilate (A := A) (H := H) (-1) f a

theorem tr_neg (a) : tr A H (-a) (dilate (-1) f) = dilate (-1) (tr A H a f) := by simpa using tr_dilate (A := A) (H := H) (-1) (-a) f

theorem dilate_mem_integralSections (h : f ∈ integralSections A H Λ O) (r : ℚ) : dilate r f ∈ integralSections A (r ^ 2 • H) (divide Λ r) O :=
  ⟨dilate_mem h.1 r, fun a => val_dilate r f a ▸ h.2 _⟩

theorem dilate_neg_one_mem_integralSections (h : f ∈ integralSections A H Λ O) : dilate (-1) f ∈ integralSections A H Λ O := by
  convert dilate_mem_integralSections h (-1) using 2
  · simp
  · ext; simp

theorem pow_mem_integralSections (h : f ∈ integralSections A H Λ O) (n : ℕ) : f ^ n ∈ integralSections A (n • H) Λ O := ⟨Torus.pow_mem_theta h.1 n, (red_pow h.2 n).1⟩

theorem Pos.translate_mem_integralSections (p : Pos A H) (h : f ∈ integralSections A H Λ O) {b} (d : b ∈ dual A H Λ) : tr A H b f ∈ integralSections A H Λ O :=
  ⟨Torus.shift_mem_theta p.2.1 h.1 d, p.tr_mem_bdd h.2 b⟩

theorem root_mem {c : ℂ} (h : IsOfFinOrder c) : c ∈ O := O.mem_of_valuation_le_one _ (valuation_root O h).le

variable [Λ.IsLattice ℚ]

theorem Pos.cube_mem (p : Pos A H) {k} (a : f ∈ integralSections A H Λ O) (b : g ∈ integralSections A H Λ O) (c : k ∈ integralSections A H Λ O) (x y) :
    tr A H x f * tr A H y g * tr A H (-(x + y)) k ∈ integralSections A (H + H + H) Λ O :=
  ⟨Reduction.cube_mem p a.1 b.1 c.1 x y, mul_mem_bdd (mul_mem_bdd (p.tr_mem_bdd a.2 _) (p.tr_mem_bdd b.2 _)) (p.tr_mem_bdd c.2 _)⟩

theorem Pos.mem_span_dilate (p : Pos A H) (d : A.Divisible Λ H 2) (u : O.valuation m = 1) (h : f ∈ integralSections A (m ^ 2 • H) Λ O) :
    f ∈ Submodule.span O {f | ∃ b, m • b ∈ dual A H Λ ∧ ∃ g ∈ integralSections A H Λ O, dilate m (tr A H b g) = f} := by
  have z : (m : ℚ) ≠ 0 := by rintro z; simp [Nat.cast_eq_zero.1 z] at u
  have i := dilate_mem_integralSections h (m : ℚ)⁻¹
  rw [← sq_smul, inv_pow, inv_smul_smul₀ (pow_ne_zero 2 z)] at i
  obtain ⟨θ, t, n⟩ := Torus.exists_theta_ne p.1 d 0
  have := p.components (Λ := Λ) (W := A.theta Λ H) (sign := 1) (c := 1) u (by simp) (fun l j g k => (k.2 l j).trans (one_smul ..).symm)
    (fun b j g k => Torus.shift_mem_theta p.2.1 k j) (fun l j a k => d.int j k) ⟨p, _, isLattice_divide ‹_› (inv_ne_zero z), i.1⟩ ⟨p, Λ, ‹_›, t⟩
    (fun e => n (congrFun e 0)) t fun l j => (i.1.2 _ (by rwa [mem_divide, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ z])).trans (one_smul ..).symm
  rw [show f = dilate m (dilate (m : ℚ)⁻¹ f) by ext; simp only [dilate_apply, inv_smul_smul₀ z]]
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span ((dilate (m : ℚ)).toLinearMap.restrictScalars O) this)
  rintro _ ⟨_, ⟨o, b, ⟨g, k, rfl⟩, e⟩, rfl⟩
  refine ⟨b, mem_dual.2 fun l j => by simpa [form_nsmul, root_mul] using e l j, g, ⟨k, mem_bdd.2 fun a => ?_⟩, rfl⟩
  simpa [p.val_tr] using mem_bdd.1 (orbit_le_iff.2 (fun b _ => p.tr_mem_bdd i.2 b) o) (a - b)

namespace Good
variable (G : Good A q O)
include G

theorem exists_unit (p : Pos A H) (d : A.Divisible Λ H 4) (s : Finset V) : ∃ f ∈ integralSections A H Λ O, ∀ a ∈ s, O.valuation (val A H f a) = 1 := by
  obtain ⟨K, p, d, eq⟩ := p.exists_part 2 (d := 2) d
  obtain ⟨f, i, one⟩ := G.exists_integralSection_norm_eq_one p d
  have S : Sec A K f := ⟨p, Λ, ‹_›, i.1⟩
  have := G.neBot
  rw [eq, two_nsmul]
  obtain ⟨x, h, k⟩ := ((s.eventually_all.2 fun a _ => (S.tr a).eventually (q := q) (O := O)).and (s.eventually_all.2 fun a _ => (S.tr (-a)).eventually)).exists
  simp only [p.val_tr, G.nrm_tr S, one] at h k
  exact ⟨_, p.square_mem i (dilate_neg_one_mem_integralSections i) x, fun a m => by simp [val_mul, p.val_tr, val_neg, add_comm a x, h a m, k a m]⟩

theorem exists_one (p : Pos A H) (d : A.Divisible Λ H 4) (a) : ∃ f ∈ integralSections A H Λ O, val A H f a = 1 := by
  obtain ⟨f, i, h⟩ := G.exists_unit p d {a}
  replace h := h a (by simp)
  exact ⟨(val A H f a)⁻¹ • f, smul_mem_of_le (by simp [h]) i, by rw [map_smul]; exact inv_mul_cancel₀ fun z => by simp [z] at h⟩

theorem separates (am : A.Ample Λ H) (u : O.valuation m = 1) {x y : V} (t : m • (y - x) ∈ Λ) (n : y - x ∉ Λ) :
    ∃ f ∈ integralSections A H Λ O, val A H f x = 0 ∧ O.valuation (val A H f y) = 1 := by
  contrapose! n
  obtain ⟨c, prop⟩ : ∃ c, ∀ f ∈ integralSections A H Λ O, red A H O f y = red A H O f x * c := by
    obtain ⟨g, i, one⟩ := G.exists_one (.of am) (am.2.of_dvd (by decide)) x
    refine ⟨red A H O g y, fun f j => ?_⟩
    have k := smul_mem_of_le (mem_bdd.1 j.2 x) i
    have z := not_not.1 (res_ne_zero.not.2 (n _ (sub_mem j k) (by simp [one])))
    nth_rw 1 [← sub_add_cancel f (val A H f x • g)]
    rw [red_add (sub_mem j k).2 k.2, red_smul' (j.2 x) i.2, Pi.add_apply, red_apply, z, zero_add, red_apply (f := f)]; rfl
  obtain ⟨K, p, dv, rfl⟩ := (Pos.of am).exists_part 3 (d := 4) (am.2.of_dvd (by decide))
  rw [three'_nsmul] at prop
  obtain ⟨d, rfl⟩ : ∃ d, y = d + x := ⟨y - x, by simp⟩
  rw [add_sub_cancel_right] at t ⊢
  obtain ⟨r, hr⟩ : ∃ r : Fn ι → V → V → ResidueField O, ∀ f a, red A K O (tr A K a f) = r f a := ⟨_, fun _ _ => rfl⟩
  have three {f g k} (i : f ∈ integralSections A K Λ O) (j : g ∈ integralSections A K Λ O) (l : k ∈ integralSections A K Λ O) (a b) :
      r f a (d + x) * r g b (d + x) * r k (-(a + b)) (d + x) = r f a x * r g b x * r k (-(a + b)) x * c := by
    have := prop _ (p.cube_mem i j l a b)
    rwa [red_mul (mul_mem_bdd (p.tr_mem_bdd i.2 _) (p.tr_mem_bdd j.2 _)) (p.tr_mem_bdd l.2 _), red_mul (p.tr_mem_bdd i.2 _) (p.tr_mem_bdd j.2 _), hr, hr, hr] at this
  have ex (a) : ∃ f ∈ integralSections A K Λ O, r f a x ≠ 0 ∧ ∃ ρ ≠ 0, r f a (d + x) = ρ * r f a x := by
    classical
    obtain ⟨f, i, h⟩ := G.exists_unit p dv {x + a, d + x + a}
    have k : r f a x ≠ 0 ∧ r f a (d + x) ≠ 0 := by simp only [← hr, red_apply, res_ne_zero, p.val_tr]; simpa using h
    exact ⟨f, i, k.1, _, div_ne_zero k.2 k.1, (div_mul_cancel₀ _ k.1).symm⟩
  choose e mem ne ρ ρ0 he using ex
  have sum (a b) : ρ a * ρ b * ρ (-(a + b)) = c := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (ne a) (ne b)) (ne (-(a + b))))
    (by rw [← three (mem _) (mem _) (mem _), he, he, he]; ring)
  have all {f} (i : f ∈ integralSections A K Λ O) (a) : r f a (d + x) = ρ a * r f a x := by
    have := three i (mem 0) (mem (-(a + 0))) a 0
    rw [he, he, ← sum a 0] at this
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (ρ0 0) (ne 0)) (mul_ne_zero (ρ0 (-(a + 0))) (ne (-(a + 0))))) (by linear_combination this)
  have add (a b) : ρ (a + b) * ρ 0 = ρ a * ρ b := mul_right_cancel₀ (ρ0 (-(a + b))) (by rw [sum, ← sum (a + b) 0, add_zero])
  have fin (a b) : IsOfFinOrder (root (A.form K a b)) := let ⟨k, e⟩ := p.2.2 a b; e ▸ isOfFinOrder_root k
  have swap {f} (i : f ∈ integralSections A K Λ O) (a b) : r f a b = res O (root (A.form K a b)) * r f b a := by
    rw [← hr, ← hr, red_apply, red_apply, ← res_mul (root_mem (fin a b)) (p.tr_mem_bdd i.2 b a), val_apply, val_apply, tr_comm p.2.1]; rfl
  let ψ (a) := res O (root (A.form K d a)) * ρ a
  have ψ0 (a) : ψ a ≠ 0 := mul_ne_zero (res_ne_zero.2 (valuation_root O (fin ..))) (ρ0 a)
  have ψadd (a b) : ψ (a + b) = ψ a * (ψ b / ψ 0) := by
    rw [← mul_div_assoc, eq_div_iff (ψ0 0)]
    simp only [ψ, Torus.form_add_right, root_add, res_mul (root_mem (fin ..)) (root_mem (fin ..)), Torus.form_zero_right, root_eq_one.2 ⟨0, Int.cast_zero.symm⟩, res_one]
    linear_combination res O (root (A.form K d a)) * res O (root (A.form K d b)) * add a b
  have step {f} (i : f ∈ integralSections A K Λ O) (a) : r f (d + x) a = ψ a * r f x a := by
    rw [swap i, all i, swap i x, Torus.form_add_left, root_add, res_mul (root_mem (fin ..)) (root_mem (fin ..))]; ring
  choose z zfin hz using p.tr_tr
  have z0 (a b) : res O (z a b) ≠ 0 := res_ne_zero.2 (valuation_root O (zfin a b))
  have move {f} (i : f ∈ integralSections A K Λ O) (y a) : r f (d + y) a = res O (z a d) * r f y (a + d) / res O (z d y) := by
    rw [eq_div_iff (z0 d y), mul_comm, ← hr, ← hr, red_apply, red_apply, ← res_mul (root_mem (zfin ..)) (p.tr_mem_bdd i.2 ..),
      ← res_mul (root_mem (zfin ..)) (p.tr_mem_bdd i.2 ..), val_apply, val_apply]
    exact congrArg _ (.trans (by rw [hz d y, map_smul]; rfl) (congrFun (hz a d (tr A K y f)) 0))
  have iter (n : ℕ) : ∃ c, ∀ f ∈ integralSections A K Λ O, ∀ a, r f (n • d + x) a = c * ψ a ^ n * r f x a := by
    induction n with
    | zero => exact ⟨1, by simp⟩
    | succ n ih =>
      obtain ⟨c, h⟩ := ih
      refine ⟨c * (ψ d / ψ 0) ^ n * res O (z d x) / res O (z d (n • d + x)), fun f i a => ?_⟩
      rw [succ_nsmul', add_assoc, move i, h f i, ψadd, pow_succ, mul_assoc _ (_ * ψ a), mul_assoc _ (ψ a), ← step i, move i, mul_pow]
      field_simp [z0 d x]
  obtain ⟨c, h⟩ := iter m
  have const (a) : c * ψ a ^ m * res O (z x (m • d)) = 1 := by
    refine mul_right_cancel₀ (right_ne_zero_of_mul (swap (mem a) a x ▸ ne a)) ?_
    have := hz x (m • d) (e a)
    rw [show tr A K (m • d) (e a) = e a from (mem a).1.2 _ t, add_comm] at this
    rw [mul_right_comm, ← h _ (mem a), one_mul, ← hr _ x, this, red_smul' (root_mem (zfin ..)) (p.tr_mem_bdd (mem a).2 _), hr, mul_comm]; rfl
  have pow (a) (n : ℕ) : ψ (n • a) = ψ 0 * (ψ a / ψ 0) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, ψadd, ih, pow_succ, mul_assoc]
  have triv (b) : ψ b = ψ 0 := by
    obtain ⟨a, rfl⟩ : ∃ a, m • a = b := ⟨(m : ℚ)⁻¹ • b, by rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ fun z => by simp [Nat.cast_eq_zero.1 z] at u]⟩
    rw [pow, div_pow, show ψ a ^ m = ψ 0 ^ m by linear_combination ψ 0 ^ m * const a - ψ a ^ m * const 0, div_self (pow_ne_zero _ (ψ0 0)), mul_one]
  refine (Torus.emb_mem_lattice A _).1 (Torus.mem_lattice_of_form p.1 p.2 fun b i => ?_)
  have eq : ρ b = ρ 0 := mul_right_cancel₀ (ne b) (by rw [← he]; simpa only [← hr, tr_zero] using all (p.translate_mem_integralSections (mem b) i) 0)
  have one : res O (root (A.form K d b)) = 1 := by simpa [ψ, eq, ρ0, root_eq_one.2 ⟨0, Int.cast_zero.symm⟩] using triv b
  obtain ⟨k, e⟩ : ∃ k : ℤ, A.form K d b = k := root_eq_one.1 <| by
    by_contra n
    refine res_ne_zero.2 (valuation_sub u (valuation_root O (fin d b)) (map_one _) ?_ n) ?_
    · obtain ⟨k, e⟩ := i _ t
      rw [one_pow, ← root_mul, root_eq_one]; exact ⟨-k, by rw [← form_nsmul, form_swap p.2.1, e, Int.cast_neg]⟩
    simpa [one] using res_add (sub_mem (root_mem (O := O) (fin d b)) O.one_mem) O.one_mem
  exact ⟨-k, by rw [← Torus.form, form_swap p.2.1, e, Int.cast_neg]⟩

theorem le_mul_self (am : A.Ample Λ H) (u : O.valuation (2 : ℕ) = 1) : integralSections A (H + H) Λ O ≤ integralSections A H Λ O * integralSections A H Λ O := fun f h => by
  obtain ⟨r, e, a, repr, int⟩ := G.exists_basis am
  obtain ⟨K, p, d, eq⟩ := (Pos.of am).exists_part 2 (d := 4) (am.2.of_dvd (by decide))
  rw [two_nsmul] at eq
  subst eq
  refine Submodule.span_le.2 ?_ (p.mem_span_dilate (d.of_dvd (by decide)) u (f := f) (by convert h using 2; module))
  rintro _ ⟨b, i, f, j, rfl⟩
  obtain ⟨g, k, one⟩ := G.exists_one p d b
  have eq : dilate (2 : ℕ) (tr A K b f) = ∑ i, tr A K (a i) (tr A K b f) * dilate (-1) (tr A K (a i) (tr A K b g)) * (e i).1 := funext fun y => by
    have m : tr A (K + K) b (cross y g f) ∈ A.theta Λ (K + K) :=
      Torus.shift_mem_theta am.1.1 (cross_mem p.2.1 j.1 k.1 y) fun l h => by simpa [two_mul] using i l h
    rw [val_apply] at one
    simpa [val_apply, tr_cross, cross_apply, dilate_apply, one, two_smul] using congrFun (eq_sum repr m) y
  rw [SetLike.mem_coe, eq]
  refine sum_mem fun i _ => Submodule.mul_mem_mul ?_ (int i)
  obtain ⟨c, fin, h⟩ := p.tr_tr (a i) b
  rw [h, h, map_smul, smul_mul_smul_comm, ← tr_neg]
  exact smul_mem_of_le (valuation_root O (fin.mul fin)).le (p.square_mem j (dilate_neg_one_mem_integralSections k) _)

end Good
end SteinbergForms.Abelian.Reduction
