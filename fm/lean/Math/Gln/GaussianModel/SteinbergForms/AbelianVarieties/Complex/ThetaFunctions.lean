import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Complex.FockPoincareSeries
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Complex.Lattice
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Complex.TaylorSeries

noncomputable section
namespace SteinbergForms.Abelian
open Matrix Module
open scoped ComplexOrder ComplexConjugate Real
set_option linter.unusedSectionVars false

variable {V W ι κ : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [Fintype κ] {H H' : Matrix ι ι ℂ} {f g : (ι → ℂ) → ℂ}

open Polynomial in
theorem mem_span_eigen {E : Type*} [AddCommGroup E] [Module ℂ E] {T : End ℂ E} {S : Submodule ℂ E} (h : ∀ x ∈ S, T x ∈ S) {x} (m : x ∈ S) {k : ℕ} (p : 0 < k)
    (e : (T ^ k) x = x) : x ∈ Submodule.span ℂ {y | y ∈ S ∧ ∃ q : ℚ, T y = cis q • y} := by
  classical
  have s := congr(aeval T $(Lagrange.sum_basis (s := nthRootsFinset k (1 : ℂ)) (Set.injOn_id _) ⟨1, one_mem_nthRootsFinset p⟩) x)
  rw [map_one, End.one_apply, map_sum, LinearMap.sum_apply] at s
  rw [← s]; refine Submodule.sum_mem _ fun c n => Submodule.subset_span ⟨aeval_apply_smul_mem_of_le_comap m _ _ h, ?_⟩
  obtain ⟨q, r⟩ := exists_rat_eq_cis_of_pow_eq_one p ((mem_nthRootsFinset p _).1 n)
  have t : (X - C c) * Lagrange.basis (nthRootsFinset k (1 : ℂ)) id c = C (Lagrange.nodalWeight (nthRootsFinset k 1) id c) * (X ^ k - 1) := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div n, ← Lagrange.nodal_erase_eq_nodal_div n, mul_left_comm, X_pow_sub_one_eq_prod p (Complex.isPrimitiveRoot_exp k p.ne')]
    exact congrArg _ (Finset.mul_prod_erase _ (fun c => X - C c) n)
  exact ⟨q, by simpa [e, ← r, sub_eq_zero] using congr(aeval T $t x)⟩

theorem shift_square (h : H.IsHermitian) {x y : ι → ℂ} (e : H *ᵥ x + H' *ᵥ y = 0) (a) :
    shift (H + H') a (fun z => f (z + x) * g (z + y)) = fun z => shift H a f (z + x) * shift H' a g (z + y) := by
  have k : herm H x a + herm H' y a = 0 := by rw [herm, herm, ← dotProduct_add, e, dotProduct_zero]
  ext z; simp only [shift_apply, add_herm, herm_add_left, add_right_comm z a]
  rw [mul_mul_mul_comm, ← Complex.exp_add]; congr 2; linear_combination π * k

theorem shift_eigen (h : H.IsHermitian) {a} {c : ℂ} (e : shift H a f = c • f) (z) : shift H a (shift H z f) = (cis (2 * (herm H z a).im) * c) • shift H z f := by
  rw [shift_comm h, e, map_smul, mul_smul]

namespace Torus
variable {A : Torus V ι} {B : Torus W κ} {Λ Λ' : Submodule ℤ V}

theorem theta_eq_eigen : A.theta Λ H = eigen H (A.lattice Λ) 1 := Submodule.ext fun f => and_congr_right' (by simp)

theorem theta_mono (l : Λ' ≤ Λ) : A.theta Λ H ≤ A.theta Λ' H := fun _ m => ⟨m.1, fun a h => m.2 a (l h)⟩

theorem mul_mem_theta (a : f ∈ A.theta Λ H) (b : g ∈ A.theta Λ H') : f * g ∈ A.theta Λ (H + H') :=
  ⟨a.1.mul b.1, fun x m => by rw [shift_mul, a.2 x m, b.2 x m]⟩

theorem pow_mem_theta (a : f ∈ A.theta Λ H) (k : ℕ) : f ^ k ∈ A.theta Λ (k • H) := ⟨a.1.pow k, fun x m => by rw [shift_pow, a.2 x m]⟩

theorem shift_mem_theta (h : H.IsHermitian) (m : f ∈ A.theta Λ H) {b : V} (i : ∀ a ∈ Λ, ∃ k : ℤ, A.form H b a = k) :
    shift H (A.emb b) f ∈ A.theta Λ H :=
  ⟨differentiable_shift m.1 _, fun a n => by rw [shift_comm h, m.2 a n, ← form, cis_two_mul_eq_one_iff.2 (i a n), one_smul]⟩

theorem int_of_shift_mem (h : H.IsHermitian) (m : f ∈ A.theta Λ H) (n : f ≠ 0) {b : V} (k : shift H (A.emb b) f ∈ A.theta Λ H) :
    ∀ a ∈ Λ, ∃ k : ℤ, A.form H b a = k := fun a l => cis_two_mul_eq_one_iff.1 <| smul_left_injective ℂ (mt (shift_eq_zero (H := H) (a := A.emb b)).1 n) <| by
  have := k.2 a l; rw [shift_comm h, m.2 a l] at this; exact this.trans (one_smul ..).symm

theorem linear_mem_theta {P : Matrix κ ι ℂ} {L : Submodule ℤ W} (l : ∀ a ∈ Λ, P *ᵥ A.emb a ∈ B.lattice L) {K f} (m : f ∈ B.theta L K) :
    (fun z => f (P *ᵥ z)) ∈ A.theta Λ (Pᴴ * K * P) := ⟨m.1.comp (differentiable_mulVec P), fun a h => by
  obtain ⟨b, n, e : B.emb b = _⟩ := l a h; rw [shift_linear, ← e, m.2 b n]⟩

theorem Hom.comp_mem_theta (φ : A.Hom B) {L : Submodule ℤ W} (l : ∀ a ∈ Λ, φ.map a ∈ L) {K f} (m : f ∈ B.theta L K) :
    (fun z => f (φ.mat.map toC *ᵥ z)) ∈ A.theta Λ (φ.cls K) := linear_mem_theta (fun a h => ⟨_, l a h, φ.emb_map a⟩) m

theorem smul_mem_theta (q : ℚ) (l : ∀ a ∈ Λ', q • a ∈ Λ) (m : f ∈ A.theta Λ H) : (fun z => f ((q : ℝ) • z)) ∈ A.theta Λ' ((q : ℝ) ^ 2 • H) :=
  ⟨m.1.comp (by fun_prop), fun a h => by rw [shift_real, ← emb_rat, m.2 _ (l a h)]⟩

theorem neg_mem_theta (m : f ∈ A.theta Λ H) : (fun z => f (-z)) ∈ A.theta Λ H := by simpa using smul_mem_theta (Λ' := Λ) (-1) (by simp) m

theorem square_mem_theta (h : H.IsHermitian) (h' : H'.IsHermitian) (a : f ∈ A.theta Λ H) (b : g ∈ A.theta Λ H') {x y : ι → ℂ} (e : H *ᵥ x + H' *ᵥ y = 0) :
    (fun z => f (z + x) * g (z + y)) ∈ A.theta Λ (H + H') :=
  ⟨by have := a.1; have := b.1; fun_prop, fun x m => by rw [shift_square h e, a.2 x m, b.2 x m]⟩

variable [Λ.IsLattice ℚ]

theorem exists_norm_le (h : H.IsHermitian) (m : f ∈ A.theta Λ H) : ∃ c, ∀ z, ‖f z‖ * weight H z ≤ c :=
  FockSpace₂.exists_bound h (by simp) (theta_eq_eigen.le m)

theorem finrank_theta (p : H.PosDef) (d : A.Divisible Λ H 2) : finrank ℂ (A.theta Λ H) = A.vol Λ H := by
  classical
  rw [theta_eq_eigen]; refine FockSpace₂.finrank_eigen p ⟨by simp, ?_⟩
  rintro _ ⟨a, m, rfl⟩ _ ⟨b, n, rfl⟩
  simpa [form] using (cis_eq_one.2 (d b n a m)).symm

theorem finite_theta (p : H.PosDef) (d : A.Divisible Λ H 2) : FiniteDimensional ℂ (A.theta Λ H) :=
  finite_of_finrank_pos (Nat.cast_pos.1 ((vol_pos p).trans_eq (finrank_theta p d).symm))

theorem exists_semi (h : H.IsHermitian) (d : A.Divisible Λ H 1) : ∃ χ, IsSemi H (A.lattice Λ) χ ∧ ∀ z, χ z ^ 2 = 1 := by
  classical
  obtain ⟨n, b, l, e⟩ := A.exists_basis Λ
  let β := toBilin (A.realBasis b) (of fun i j => if i < j then A.form H (b i) (b j) else 0)
  have i (x) (m : x ∈ A.lattice Λ) (y) (n : y ∈ A.lattice Λ) : ∃ k : ℤ, k = β x y := by
    rw [e, Basis.mem_span_iff_repr_mem] at m n
    rw [toBilin_apply]
    refine (algebraMap ℤ ℝ).range.sum_mem fun i _ => sum_mem fun j _ => mul_mem (mul_mem (m i) ?_) (n j)
    obtain ⟨k, e⟩ := d.int (l.ge (Submodule.subset_span ⟨i, rfl⟩)) (l.ge (Submodule.subset_span ⟨j, rfl⟩))
    rw [of_apply, e]; split_ifs <;> simp
  have s : imForm H = β - β.flip := LinearMap.BilinForm.ext_basis (A.realBasis b) fun i j => by
    have k (i j) : β (A.emb (b i)) (A.emb (b j)) = if i < j then A.form H (b i) (b j) else 0 := by
      rw [← realBasis_apply, ← realBasis_apply, ← LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix_toBilin]; rfl
    obtain l | rfl | l := lt_trichotomy i j
    · simp [k, l, l.not_gt, form]
    · simp [im_herm_self h]
    · simpa [k, l, l.not_gt, form] using im_herm_comm h ..
  refine ⟨fun z => if z ∈ A.lattice Λ then cis (β z z) else 1, ⟨fun a m => by rw [ite_eq_left m, norm_cis], fun x m y n => ?_⟩, fun z => ?_⟩
  · obtain ⟨k, e⟩ := i y n x m
    rw [ite_eq_left m, ite_eq_left n, ite_eq_left (add_mem m n), ← imForm_apply, s, ← one_mul (_ * _), ← cis_two_mul_eq_one_iff.2 ⟨k, e.symm⟩]
    simp [← cis_add]; ring_nf
  · beta_reduce; split_ifs with m
    · obtain ⟨k, e⟩ := i z m z m; rw [cis_pow]; exact cis_two_mul_eq_one_iff.2 ⟨k, e.symm⟩
    · simp

variable (A H) in
structure Principal where
  level : Submodule ℤ V
  isLattice : level.IsLattice ℚ
  posDef : H.PosDef
  mem_iff (b : V) : b ∈ level ↔ ∀ a ∈ level, ∃ k : ℤ, A.form H b a = k
  θ : (ι → ℂ) → ℂ
  differentiable : Differentiable ℂ θ
  ne_zero : θ ≠ 0
  sign : V → ℂ
  sign_sq (a : V) : sign a ^ 2 = 1
  shift_eq : ∀ a ∈ level, shift H (A.emb a) θ = sign a • θ
  unique {f : (ι → ℂ) → ℂ} : Differentiable ℂ f → (∀ a ∈ level, shift H (A.emb a) f = sign a • f) → ∃ c : ℂ, f = c • θ

attribute [instance] Principal.isLattice

theorem exists_selfDual (p : H.PosDef) (d : A.Divisible Λ H 1) : ∃ L ≥ Λ, L.IsLattice ℚ ∧ ∀ b, b ∈ L ↔ ∀ a ∈ L, ∃ k : ℤ, A.form H b a = k := by
  classical
  have v (L : Submodule ℤ V) [L.IsLattice ℚ] (d : A.Divisible L H 1) : ∃ n : ℕ, n = A.vol L H := let ⟨_, s, _⟩ := exists_semi p.1 d; ⟨_, FockSpace₂.finrank_eigen p s⟩
  obtain ⟨n, e⟩ := v Λ d
  induction n using Nat.strong_induction_on generalizing Λ with | _ n ih
  by_cases h : ∀ b, (∀ a ∈ Λ, ∃ k : ℤ, A.form H b a = k) → b ∈ Λ
  · exact ⟨Λ, le_rfl, ‹_›, fun b => ⟨fun m a => d.int m, h b⟩⟩
  obtain ⟨b, i, m⟩ := by simpa only [not_forall, exists_prop] using h
  have := Submodule.IsLattice.of_le_of_isLattice_of_fg ℚ (M := Λ) le_sup_left ((Submodule.IsLattice.fg (M := Λ)).sup (Submodule.fg_span_singleton b))
  have d' : A.Divisible (Λ ⊔ .span ℤ {b}) H 1 := by
    simp only [Divisible, Submodule.mem_sup, Submodule.mem_span_singleton]
    rintro _ ⟨x, m, _, ⟨j, rfl⟩, rfl⟩ _ ⟨y, n, _, ⟨k, rfl⟩, rfl⟩
    obtain ⟨⟨u, e⟩, ⟨v, f⟩, w, g⟩ := And.intro (d.int m n) (And.intro (i x m) (i y n))
    exact ⟨u - k * v + j * w, by simp [form_self p.1, form_comm p.1 x b, e, f, g]; ring⟩
  obtain ⟨n', e'⟩ := v _ d'
  have k : n = Λ.toAddSubgroup.relIndex (Λ ⊔ .span ℤ {b}).toAddSubgroup * n' := Nat.cast_injective (R := ℝ) <| by
    rw [Nat.cast_mul, e, e', vol, vol, covol_of_le (le_sup_left (b := .span ℤ {b})), mul_assoc]
  have z : 0 < n := Nat.cast_pos.1 ((vol_pos p).trans_eq e.symm)
  obtain ⟨L, l, h⟩ := ih n' ((Nat.le_of_dvd z (Dvd.intro_left _ k.symm)).lt_of_ne fun c =>
    m (AddSubgroup.relIndex_eq_one.1 ((Nat.mul_eq_right z.ne').1 (c ▸ k).symm) (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b)))) d' e'
  exact ⟨L, le_sup_left.trans l, h⟩

theorem exists_principal (p : H.PosDef) (d : A.Divisible Λ H 1) : ∃ P : A.Principal H, Λ ≤ P.level := by
  classical
  obtain ⟨L, l, _, h⟩ := exists_selfDual p d
  replace d : A.Divisible L H 1 := fun a m => by simpa using (h a).1 m
  obtain ⟨χ, s, q⟩ := exists_semi p.1 d
  have v : finrank ℂ (eigen H (A.lattice L) χ) = 1 := by
    obtain ⟨n, b, l, e⟩ := A.exists_basis L
    obtain ⟨c, u⟩ := exists_dual p (d.rational p.1) b
    have r {a} (m : a ∈ L) := ((A.realBasis b).mem_span_iff_repr_mem ℤ (A.emb a)).1 (e.le ⟨a, m, rfl⟩)
    choose N k using fun i => r ((h (c i)).2 fun a m => (r m i).imp fun _ k => (u ..).trans k.symm)
    have g : (of N).map (↑) * (of fun i j => (herm H (A.realBasis b i) (A.realBasis b j)).im) = (1 : Matrix _ _ ℝ) := by
      ext i j
      have := u i (A.realBasis b j)
      rw [← imForm_apply, ← (A.realBasis b).sum_repr (A.emb (c i)), Basis.repr_self_apply] at this
      simpa only [← k, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, mul_apply, one_apply, map_apply, of_apply, imForm_apply, smul_eq_mul,
        eq_intCast, eq_comm (a := j)] using this
    replace g := congrArg det g
    rw [det_mul, FockSpace₂.det_gram p, ← e, ← FockSpace₂.finrank_eigen p s, ← Int.cast_det, det_one] at g
    simpa using Nat.cast_eq_one.1 (Int.eq_one_of_mul_eq_one_left (Nat.cast_nonneg _) (show (of N).det * (finrank ℂ (eigen H (A.lattice L) χ) ^ 2 : ℕ) = 1 by exact_mod_cast g))
  obtain ⟨θ, n, u⟩ := finrank_eq_one_iff'.1 v
  exact ⟨⟨L, ‹_›, p, h, θ, θ.2.1, by simpa using n, fun a => χ (A.emb a), fun _ => q _, fun a m => θ.2.2 _ ⟨a, m, rfl⟩,
    fun d e => (u ⟨_, d, Set.forall_mem_image.2 e⟩).imp fun c e => (congrArg Subtype.val e).symm⟩, l⟩

theorem nonempty_principal (p : H.PosDef) (r : A.Rational H) : Nonempty (A.Principal H) := by
  obtain ⟨L, _⟩ := A.exists_isLattice
  obtain ⟨L', -, _, d⟩ := r.exists_sublattice L 1 one_pos
  exact (exists_principal p d).nonempty

theorem Principal.shift_two (P : A.Principal H) {a} (m : a ∈ P.level) : shift H (A.emb (2 • a)) P.θ = P.θ := by
  rw [map_nsmul, shift_nsmul P.posDef.1, sq, End.mul_apply, P.shift_eq a m, map_smul, P.shift_eq a m, smul_smul, ← sq, P.sign_sq, one_smul]

theorem Principal.shift_shift (P : A.Principal H) {a} (m : a ∈ P.level) (z) :
    shift H (A.emb a) (shift H z P.θ) = (Complex.exp (2 * π * (herm H z (A.emb a)).im * .I) * P.sign a) • shift H z P.θ := by
  rw [shift_eigen P.posDef.1 (P.shift_eq a m), cis]; push_cast; ring_nf

theorem Principal.integral (P : A.Principal H) : A.Divisible P.level H 1 := fun a m => by simpa using (P.mem_iff a).1 m

theorem Principal.exists_mem_theta (P : A.Principal H) : ∃ L ≤ P.level, L.IsLattice ℚ ∧ P.θ ∈ A.theta L H :=
  ⟨_, inf_le_left, isLattice_inf_comap P.level P.level ((2 : ℚ)⁻¹ • .id), P.differentiable, fun a m => by
    have := P.shift_two (a := (2 : ℚ)⁻¹ • a) m.2
    rwa [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero] at this⟩

theorem exists_theta_ne (p : H.PosDef) (d : A.Divisible Λ H 2) (z) : ∃ f ∈ A.theta Λ H, f z ≠ 0 := by
  obtain ⟨P, l⟩ := exists_principal (p.smul (by positivity)) (d.div (k := 2) (d := 1) two_pos)
  have := P.differentiable
  have := this.continuous
  obtain ⟨x, a, b⟩ := exists_both_ne (f := fun x => P.θ (z + x)) (g := fun x => P.θ (z + -x)) (by fun_prop) (by fun_prop)
    (fun e => P.ne_zero (funext fun x => by simpa using congrFun e (x - z))) fun e => P.ne_zero (funext fun x => by simpa using congrFun e (z - x))
  refine ⟨fun z => P.θ (z + x) * P.θ (z + -x), ⟨by fun_prop, fun a m => ?_⟩, mul_ne_zero a b⟩
  convert shift_square (f := P.θ) (g := P.θ) (H' := ((2 : ℕ) : ℝ)⁻¹ • H) (x := x) (y := -x) P.posDef.1 (by simp [mulVec_neg]) (A.emb a) using 1
  · congr 2; module
  · ext; simp only [P.shift_eq a (l m), Pi.smul_apply, smul_eq_mul]; rw [mul_mul_mul_comm, ← sq, P.sign_sq, one_mul]

theorem le_span_eigen [Λ'.IsLattice ℚ] (p : H.PosDef) (d : A.Divisible Λ' H 1) {S} (l : S ≤ A.theta Λ H) (h : ∀ a ∈ Λ', ∀ f ∈ S, shift H (A.emb a) f ∈ S)
    {θ} (n : θ ≠ 0) {χ : V → ℂ} (q : ∀ a, χ a ^ 2 = 1) (e : ∀ a ∈ Λ', shift H (A.emb a) θ = χ a • θ) :
    S ≤ .span ℂ {f | f ∈ S ∧ ∃ b g, Differentiable ℂ g ∧ f = shift H (A.emb b) g ∧ ∀ a ∈ Λ', shift H (A.emb a) g = χ a • g} := by
  obtain ⟨r, b, v, -⟩ := A.exists_basis Λ'
  have m (i) : b i ∈ Λ' := v.ge (Submodule.subset_span ⟨i, rfl⟩)
  have k (s : Finset (Fin r)) : S ≤ .span ℂ {g | g ∈ S ∧ ∀ i ∈ s, ∃ q : ℚ, shift H (A.emb (b i)) g = cis q • g} := by
    induction s using Finset.induction generalizing S with
    | empty => simp
    | insert j s _ ih =>
      intro f x
      obtain ⟨k, z, y⟩ := exists_nsmul_mem Λ (b j)
      refine Submodule.span_le.2 ?_ (mem_span_eigen (h _ (m j)) x z (by rw [← shift_nsmul p.1, ← map_nsmul, (l x).2 _ y]))
      rintro g ⟨x, q, e⟩
      refine Submodule.span_mono (fun g x => ?_) (ih (S := S ⊓ End.eigenspace (shift H (A.emb (b j))) (cis q)) (inf_le_left.trans l)
        (fun a y f x => ⟨h a y f x.1, End.mem_eigenspace_iff.2 ?_⟩) ⟨x, End.mem_eigenspace_iff.2 e⟩)
      · exact ⟨x.1.1, (Finset.forall_mem_insert ..).2 ⟨⟨q, End.mem_eigenspace_iff.1 x.1.2⟩, x.2⟩⟩
      · rw [shift_eigen p.1 (End.mem_eigenspace_iff.1 x.2), ← form, cis_two_mul_eq_one_iff.2 (d.int y (m j)), one_mul]
  refine (k .univ).trans (Submodule.span_mono fun f x => ⟨x.1, ?_⟩)
  choose s u using fun i => x.2 i (Finset.mem_univ i)
  choose t w using fun i => exists_rat_eq_cis_of_pow_eq_one two_pos (q (b i))
  obtain ⟨c, y⟩ := exists_dual p (d.rational p.1) b
  obtain ⟨z, y⟩ : ∃ z, ∀ i, imForm H (A.emb z) (A.emb (b i)) = (s i - t i) / 2 := ⟨∑ i, ((s i - t i) / 2) • c i, fun i => by
    rw [map_sum]; simp only [emb_rat]; simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, imForm_apply, y]
    simp [Finsupp.single_apply, apply_ite]⟩
  refine ⟨z, _, differentiable_shift (l x.1).1 _, (shift_shift_neg p.1 ..).symm, fun a k => ?_⟩
  obtain ⟨c, -, i, j⟩ := Submodule.span_le (p := ((common p.1 (shift H (-A.emb z) f) θ).comap A.emb.toAddMonoidHom).toIntSubmodule).2
    (Set.range_subset_iff.2 fun i => ⟨cis (t i), cis_ne_zero₂ _, by
      change shift H (A.emb _) _ = _
      rw [shift_eigen p.1 (u i), ← cis_add, herm_neg_left, Complex.neg_im, ← imForm_apply, y]; ring_nf, w i ▸ e _ (m i)⟩) (v.le k)
  rwa [smul_left_injective ℂ n ((e a k).symm.trans j)]

theorem Principal.le_span (P : A.Principal H) {S} (l : S ≤ A.theta Λ H) (h : ∀ a ∈ P.level, ∀ f ∈ S, shift H (A.emb a) f ∈ S) :
    S ≤ .span ℂ ((fun b => shift H (A.emb b) P.θ) '' {b | shift H (A.emb b) P.θ ∈ S}) := by
  refine (le_span_eigen P.posDef P.integral l h P.ne_zero P.sign_sq P.shift_eq).trans (Submodule.span_le.2 ?_)
  rintro _ ⟨m, b, g, d, rfl, e⟩
  obtain ⟨c, rfl⟩ := P.unique d e
  rw [map_smul] at m ⊢
  obtain rfl | n := eq_or_ne c 0
  · simp
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨b, (S.smul_mem_iff n).1 m, rfl⟩)

theorem Principal.theta_eq (P : A.Principal H) (m : P.θ ∈ A.theta Λ H) (l : Λ ≤ P.level) :
    A.theta Λ H = .span ℂ ((fun b => shift H (A.emb b) P.θ) '' {b | ∀ a ∈ Λ, ∃ k : ℤ, A.form H b a = k}) :=
  ((P.le_span le_rfl fun _ x _ m => shift_mem_theta P.posDef.1 m fun _ y => P.integral.int x (l y)).trans
    (Submodule.span_mono (Set.image_mono fun _ => int_of_shift_mem P.posDef.1 m P.ne_zero))).antisymm
    (Submodule.span_le.2 (Set.image_subset_iff.2 fun _ => shift_mem_theta P.posDef.1 m))

theorem theta_irreducible (p : H.PosDef) (d : A.Divisible Λ H 1) {S} (l : S ≤ A.theta Λ H) (n : S ≠ ⊥)
    (h : ∀ b, (∀ a ∈ Λ, ∃ k : ℤ, A.form H b a = k) → ∀ f ∈ S, shift H (A.emb b) f ∈ S) : A.theta Λ H ≤ S := by
  obtain ⟨P, k⟩ := exists_principal p d
  have i {b} (m : b ∈ P.level) (a) (n : a ∈ Λ) := P.integral.int m (k n)
  obtain ⟨b, m⟩ : ∃ b, shift H (A.emb b) P.θ ∈ S := by by_contra! e; exact n (by simpa [e] using P.le_span l fun b m => h b (i m))
  refine (P.le_span le_rfl fun _ x _ m => shift_mem_theta p.1 m (i x)).trans (Submodule.span_le.2 (Set.image_subset_iff.2 fun c x => ?_))
  have e := shift_add p.1 (A.emb (c - b)) (A.emb b) P.θ
  rw [← map_add, sub_add_cancel] at e
  exact (S.smul_mem_iff (cis_ne_zero₂ _)).1 (e ▸ h _ (int_of_shift_mem p.1 (l m) (by simpa using P.ne_zero) (e ▸ Submodule.smul_mem _ _ x)) _ m)

theorem theta_le_span [Λ'.IsLattice ℚ] (p : H.PosDef) (r : A.Rational H) (m : f ∈ A.theta Λ H) (n : f ≠ 0) :
    A.theta Λ' H ≤ .span ℂ (Set.range fun b => shift H (A.emb b) f) := by
  have := A.finite
  obtain ⟨P⟩ := nonempty_principal p r
  set S := Submodule.span ℂ (Set.range fun b => shift H (A.emb b) f)
  have s (a) : S ≤ S.comap (shift H (A.emb a)) := Submodule.span_le.2 <| Set.range_subset_iff.2 fun b => by
    change shift H _ _ ∈ S; rw [shift_add p.1, ← map_add]; exact S.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)
  have t : P.θ ∈ S := by
    by_contra h
    refine n (Submodule.span_le (p := ⊥).2 ?_ (P.le_span (S := A.theta (Λ ⊓ P.level) H ⊓ S) inf_le_left
      (fun a x _ m => ⟨shift_mem_theta p.1 m.1 fun _ y => P.integral.int x y.2, s a m.2⟩) ⟨theta_mono inf_le_left m, Submodule.subset_span ⟨0, by simp⟩⟩))
    rintro _ ⟨b, m, rfl⟩
    exact (h (by simpa [shift_neg_shift p.1] using s (-b) m.2)).elim
  obtain ⟨L, l, _, k⟩ := P.exists_mem_theta
  exact (theta_mono (inf_le_right (a := L))).trans ((P.theta_eq (theta_mono inf_le_left k) (inf_le_left.trans l)).trans_le
    (Submodule.span_le.2 (Set.image_subset_iff.2 fun b _ => s b t)))

end Torus
end SteinbergForms.Abelian
