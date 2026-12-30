import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Galois.Eisenstein
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Galois.AlgebraicRelations
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Galois.JetField

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries Matrix Module
open scoped ComplexOrder ComplexConjugate Real
set_option linter.unusedSectionVars false

namespace Galois
open Torus

variable {V W ι κ : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [Fintype κ] {σ : ℂ ≃+* ℂ} {A : Torus V ι} {Λ : Submodule ℤ V}
  {H H' : Matrix ι ι ℂ} {f g : (ι → ℂ) → ℂ}

theorem exists_polynomial (F : MvPowerSeries ι Qbar) (n) : ∃ p : MvPolynomial ι Qbar, F - p.toMvPowerSeries ∈ deep ι Qbar n := by
  classical exact ⟨truncFinset _ (Majorant.low n) F, mem_deep.2 fun d l => by simp [coeff_truncFinset, l.le]⟩

theorem pderiv_comp (x : Germ ι κ Qbar) (F j) : pderiv j (x.pull F) = ∑ i, x.pull (pderiv i F) * pderiv j (x i) := eq_of_deep fun n => by
  classical
  obtain ⟨p, h⟩ := exists_polynomial F (n + 1)
  have d {ι} {F : MvPowerSeries ι Qbar} (h : F ∈ deep ι Qbar (n + 1)) (i) : pderiv i F ∈ deep ι Qbar n :=
    mem_deep.2 fun d l => by rw [coeff_pderiv, mem_deep.1 h _ (by simpa using l), zero_mul]
  have e : pderiv j (x.pull p) = ∑ i, x.pull (pderiv i p.toMvPowerSeries) * pderiv j (x i) := by
    clear h
    induction p using MvPolynomial.induction_on <;> simp [add_mul, Finset.sum_add_distrib, pderiv_X, Pi.single_apply, apply_ite x.pull, Finset.mul_sum, mul_assoc, *]
  simpa [e, sub_mul] using sub_mem (d (x.pull_deep h) j) (Ideal.sum_mem _ (t := .univ) fun i _ => Ideal.mul_mem_right (pderiv j (x i)) _ (x.pull_deep (d h i)))

variable (A) in
def Den (s : Set (MvPowerSeries ι Qbar)) : Prop :=
  ∃ (Λ : Submodule ℤ V) (_ : Λ.IsLattice ℚ) (H : _), A.Ample Λ H ∧ ∃ G ∈ A.Θ Λ H, constantCoeff (G 0) ≠ 0 ∧ ∀ y ∈ s, ∃ F ∈ A.Θ Λ H, F 0 = y * G 0

theorem Den.union {s t} (a : Den A s) (b : Den A t) : Den A (s ∪ t) := by
  obtain ⟨Λ, _, H, a, G, m, n, u⟩ := a
  obtain ⟨L, _, K, b, E, k, o, v⟩ := b
  have := A.finite
  have mul {F G} (m : F ∈ A.Θ Λ H) (n : G ∈ A.Θ L K) := mul_mem_Θ (Θ_mono inf_le_left m) (Θ_mono inf_le_right n)
  refine ⟨Λ ⊓ L, inferInstance, _, (a.mono inf_le_left).add (b.mono inf_le_right), _, mul m k, by simp [n, o], ?_⟩
  rintro y (h | h)
  · obtain ⟨F, l, e⟩ := u y h; exact ⟨_, mul l k, by simp [e, mul_assoc]⟩
  · obtain ⟨F, l, e⟩ := v y h; exact ⟨_, mul m l, by simp [e, mul_left_comm]⟩

variable [A.Algebraic]

theorem den_const : Den A (Set.range (algebraMap Qbar _)) := by
  obtain ⟨Λ, _⟩ := A.exists_isLattice
  obtain ⟨H, a⟩ := A.exists_ample Λ
  obtain ⟨G, m, n⟩ := exists_Θ_unit a.1 a.even {0}
  exact ⟨Λ, ‹_›, H, a, G, m, n 0 (by simp), Set.forall_mem_range.2 fun c => ⟨_, Submodule.smul_mem _ c m, Algebra.smul_def c (G 0)⟩⟩

variable (A) in
def ratios : Subalgebra Qbar (MvPowerSeries ι Qbar) := Algebra.adjoin Qbar {y | Den A {y}}

theorem den_of_mem {y} (m : y ∈ ratios A) : Den A {y} := by
  induction m using Algebra.adjoin_induction with
  | mem _ h => exact h
  | algebraMap c => obtain ⟨Λ, i, H, a, G, m, n, u⟩ := den_const (A := A); exact ⟨Λ, i, H, a, G, m, n, fun y e => u y ⟨c, e.symm⟩⟩
  | add x y _ _ u v =>
    obtain ⟨Λ, i, H, a, G, m, n, u⟩ := u.union v
    obtain ⟨⟨F, k, e⟩, E, l, f⟩ := And.intro (u x (.inl rfl)) (u y (.inr rfl))
    exact ⟨Λ, i, H, a, G, m, n, forall_eq.2 ⟨_, add_mem k l, by simp [e, f, add_mul]⟩⟩
  | mul x y _ _ u v =>
    obtain ⟨Λ, i, H, a, G, m, n, u⟩ := u.union v
    obtain ⟨⟨F, k, e⟩, E, l, f⟩ := And.intro (u x (.inl rfl)) (u y (.inr rfl))
    exact ⟨Λ, i, _, a.add a, _, mul_mem_Θ m m, by simp [n], forall_eq.2 ⟨_, mul_mem_Θ k l, by simp [e, f, mul_mul_mul_comm]⟩⟩

theorem mem_ratios [Λ.IsLattice ℚ] (a : A.Ample Λ H) {F G} (m : F ∈ A.Θ Λ H) (k : G ∈ A.Θ Λ H) {b} (n : constantCoeff (G b) ≠ 0) : F b * (G b)⁻¹ ∈ ratios A := by
  obtain ⟨L, l, i, h⟩ := exists_level a.rational Λ b
  have t {F} (m : F ∈ A.Θ Λ H) : ∃ E ∈ A.Θ L H, E 0 = F b :=
    let ⟨f, m, j⟩ := exists_hasJet m
    have k := j.translate a.rational b
    ⟨_, k.mem (h f m), series_map_injective toC (k.origin.taylor_eq.symm.trans (j b).taylor_eq)⟩
  obtain ⟨E, k, e⟩ := t k
  exact Algebra.subset_adjoin ⟨L, i, H, a.mono l, E, k, e ▸ n, by simpa [e, mul_assoc, n] using t m⟩

theorem isAlgebraic_ratio {x l : Germ ι ι Qbar} (e : x.comp l = .id) (h : ∀ i, x i ∈ ratios A) {y} (m : y ∈ ratios A) : IsAlgebraic (MvPolynomial ι Qbar) (l.pull y) := by
  classical
  have d (s : Finset ι) : Den A (x '' s ∪ {y}) := by
    induction s using Finset.induction with
    | empty => simpa using den_of_mem m
    | insert i s _ d => rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_union]; exact (den_of_mem (h i)).union d
  obtain ⟨Λ, _, H, a, G, m, n, u⟩ := d .univ
  have b (k : ℕ) := a.nsmul k.succ_pos
  have fin (k) := finite_Θ (b k).1 (b k).even
  let S (k : ℕ) := (A.Θ Λ ((k + 1) • H)).map (l.pull.toLinearMap ∘ₗ .mulRight Qbar ((G 0)⁻¹ ^ (k + 1)) ∘ₗ .proj 0)
  have mul {y} (h : ∃ F ∈ A.Θ Λ H, F 0 = y * G 0) (k u) : u ∈ S k → u * l.pull y ∈ S (k + 1) := by
    rintro ⟨E, m, rfl⟩
    obtain ⟨F, t, e⟩ := h
    refine ⟨E * F, succ_nsmul H _ ▸ mul_mem_Θ m t, (congrArg l.pull ?_).trans (map_mul ..)⟩
    change E 0 * F 0 * _ = E 0 * _ * y
    rw [e]; linear_combination E 0 * (G 0)⁻¹ ^ (k + 1) * y * (G 0).mul_inv_cancel n
  obtain ⟨p, z, n, -⟩ := exists_simple S (fun _ => inferInstance) (c := A.vol Λ H)
    (fun k => (Nat.cast_le.2 (Submodule.finrank_map_le ..)).trans (by rw [finrank_Θ (b k).1 (b k).even, vol_nsmul]; simp))
    ⟨G, by simpa using m, by simp [n]⟩ (monotone_nat_of_le_succ fun k u t => by simpa using mul (y := 1) ⟨G, m, by simp⟩ k u t) (x := (X : ι → _)) (y := l.pull y)
    (by simpa [Function.comp_def] using (MvPolynomial.algebraicIndependent_X ι Qbar).map' (f := MvPolynomial.coeToMvPowerSeries.algHom Qbar) (MvPolynomial.coe_injective _ _))
    fun k i => i.rec (mul (u y (.inr rfl)) k) fun i => by simpa only [← Germ.comp_apply, e] using! mul (u (x i) (by simp)) k
  exact ⟨p, by rintro rfl; simp at n, (congrArg (p.eval₂ · _) (MvPolynomial.ringHom_ext (by simp [algebraMap_apply', MvPowerSeries.algebraMap_apply])
    (by simp [algebraMap_apply']))).trans z⟩

theorem isAlgebraic_proj {F : MvPowerSeries ι Qbar} (h : IsAlgebraic (MvPolynomial ι Qbar) F) {p : ι → κ} (i : Function.Injective p) :
    IsAlgebraic (MvPolynomial κ Qbar) ((Germ.proj p).pull F) :=
  h.ringHom_of_comp_eq (MvPolynomial.rename p) (Germ.proj p).pull (MvPolynomial.rename_injective p i)
    (MvPolynomial.ringHom_ext (by simp [algebraMap_apply']) (by simp [algebraMap_apply']))

end Galois

namespace Torus
open Galois

variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {A : Torus V ι} [A.Algebraic]

variable (A) in
structure Coords where
  log : Germ ι ι Qbar
  exp : Germ ι ι Qbar
  log_exp : log.comp exp = .id
  exp_log : exp.comp log = .id
  law : Law ι Qbar
  log_add (i : ι) : law.add.pull (log i) = (Germ.proj .inl).pull (log i) + (Germ.proj .inr).pull (log i)
  add (i : ι) : Eisenstein (law.add i)
  neg (i : ι) : Eisenstein (law.neg i)
  deriv (i j : ι) : Eisenstein (log.pull (pderiv i (exp j)))
  ratio {Λ : Submodule ℤ V} [Λ.IsLattice ℚ] {H : Matrix ι ι ℂ} : A.Ample Λ H → ∀ F ∈ A.Θ Λ H, ∀ G ∈ A.Θ Λ H, ∀ a,
    constantCoeff (G a) ≠ 0 → Eisenstein (log.pull (F a * (G a)⁻¹))

theorem exists_coords (A : Torus V ι) [A.Algebraic] (ν : ℕ) : ∃ t : A.Coords, ∀ i (d : ι →₀ ℕ), d.degree ≤ ν → coeff d (t.log i) = coeff d (X i) := by
  classical
  obtain ⟨x, r, near⟩ : ∃ x : Germ ι ι Qbar, (∀ i, x i ∈ ratios A) ∧ ∀ i, X i - x i ∈ deep ι Qbar (ν + 2) := by
    obtain ⟨Λ, _⟩ := A.exists_isLattice
    obtain ⟨H, a⟩ := A.exists_ample Λ
    choose F m z d using a.exists_linear
    replace a := a.nsmul two_pos
    obtain ⟨G, k, n⟩ := exists_Θ_unit a.1 a.even {0}
    replace n := n 0 (by simp)
    let x : Germ ι ι Qbar := ⟨fun i => F i 0 * (G 0)⁻¹, by simp [z]⟩
    have j : jacobian x = diagonal fun _ => (constantCoeff (G 0))⁻¹ := Matrix.ext fun i j => by
      have := (mem_deep_two.1 (mul_mem_deep (mem_deep_one.2 (z i)) (mem_deep_one (f := (G 0)⁻¹ - C (constantCoeff (G 0))⁻¹).2 (by simp)))).2 j
      rw [mul_sub, map_sub, sub_eq_zero] at this
      simpa [d, jacobian, x, diagonal_apply] using this
    choose p h using fun i => exists_polynomial (x.inv i) (ν + 2)
    replace h (i) : X i - x.pull (p i) ∈ deep ι Qbar (ν + 2) := by
      simpa only [map_sub, ← Germ.comp_apply, x.inv_comp (by simp [j, Pi.isUnit_iff, n])] using! x.pull_deep (h i)
    refine ⟨⟨fun i => x.pull (p i), fun i => by simpa using mem_deep.1 (h i) 0⟩, fun i => ?_, h⟩
    change x.pull (p i) ∈ _
    induction p i using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.coe_C, Germ.pull_C]; exact (ratios A).algebraMap_mem c
    | add _ _ u v => simpa using add_mem u v
    | mul_X _ i u => simpa using! mul_mem u (mem_ratios a (m i) k n)
  obtain ⟨l, u, v⟩ := Germ.exists_inverse (z := x) <| by
    rw [show jacobian x = jacobian (.id : Germ ι ι Qbar) from Matrix.ext fun i j => (sub_eq_zero.1 (mem_deep.1 (near i) (.single j 1) (by simp))).symm]; simp
  have alg {y} := isAlgebraic_ratio (y := y) u r
  have c {σ} (y : Germ σ ι Qbar) : l.comp (x.comp y) = y := by rw [← Germ.comp_assoc, v, Germ.id_comp]
  let L : Germ (ι ⊕ ι) (ι ⊕ ι) Qbar := .pair (l.comp (.proj .inl)) (l.comp (.proj .inr))
  let add := x.comp ((Germ.ofMatrix (fromCols 1 1)).comp L)
  let neg := x.comp ((Germ.ofMatrix (Hom.scalar A (-1)).mat).comp l)
  have op_add₂ (i) : add.pull (l i) = (Germ.proj .inl).pull (l i) + (Germ.proj .inr).pull (l i) := by
    rw [← Germ.comp_apply, c, Germ.ofMatrix_comp_apply]; simp [L, one_apply]
  have lneg (i) : neg.pull (l i) = -l i := by rw [← Germ.comp_apply, c, Germ.ofMatrix_comp_apply]; simp [one_apply]
  have ext {σ} {y z : Germ σ ι Qbar} (h : ∀ i, y.pull (l i) = z.pull (l i)) : y = z := by
    simpa [← Germ.comp_assoc, u] using congrArg x.comp (Germ.ext h : l.comp y = l.comp z)
  have sum {σ} (y z : Germ σ ι Qbar) (i) : (add.comp (.pair y z)).pull (l i) = y.pull (l i) + z.pull (l i) := by
    rw [Germ.comp_pull, op_add₂]; simp [← Germ.comp_pull]
  refine ⟨⟨l, x, v, u, ⟨add, neg, ext fun i => by simp only [sum]; simp [Germ.comp_pull, op_add₂, add_assoc], ext (by simp [sum, op_add₂, add_comm]), ext (by simp [sum]),
    ext (by simp [sum, lneg])⟩, op_add₂, fun i => eisenstein_of_isAlgebraic ?_, fun i => eisenstein_of_isAlgebraic ?_, fun j i => eisenstein_of_isAlgebraic (alg ?_),
    fun a _ m _ k _ n => eisenstein_of_isAlgebraic (alg (mem_ratios a m k n))⟩, fun i d h => by
      simpa [← Germ.comp_apply, u, sub_eq_zero] using mem_deep.1 (l.pull_deep (near i)) d (by omega)⟩
  all_goals obtain ⟨Λ, _, H, a, G, k, n, h⟩ := den_of_mem (r i); obtain ⟨F, m, e⟩ := h _ rfl; have sq := a.Θ_sq.le (Submodule.mul_mem_mul k k)
  · let w := (Germ.proj .inl).pull (l.pull ((G * G) 0)⁻¹) * (Germ.proj (σ := ι ⊕ ι) .inr).pull (l.pull ((G * G) 0)⁻¹)
    have t {F} (m : F ∈ A.Θ Λ H) : IsAlgebraic (MvPolynomial (ι ⊕ ι) Qbar)
        (L.pull ((Germ.ofMatrix (fromCols 1 1)).pull (F 0) * (Germ.ofMatrix (fromCols 1 (-1))).pull (G 0)) * w) := by
      obtain ⟨r, u, v, h⟩ := exists_addition_Θ a.1 a.even m k
      have q (F : A.Θ Λ (2 • H)) := alg (mem_ratios (b := 0) (a.nsmul two_pos) F.2 sq (by simp [n]))
      convert! (Subalgebra.algebraicClosure (MvPolynomial (ι ⊕ ι) Qbar) (MvPowerSeries (ι ⊕ ι) Qbar)).sum_mem (t := .univ) fun i _ =>
        (isAlgebraic_proj (q (u i)) Sum.inl_injective).mul (isAlgebraic_proj (q (v i)) Sum.inr_injective) using 0
      have := h 0 0; rw [add_zero, sub_zero] at this
      rw [this, map_sum, Finset.sum_mul, Subalgebra.mem_algebraicClosure]; congr! 2
      simp only [map_mul, ← Germ.comp_pull, L, w, Germ.inl_comp, Germ.inr_comp]; ring
    refine .of_mul (mem_nonZeroDivisors_of_ne_zero fun e => by simpa [w, n] using congrArg constantCoeff e) (t k) ?_
    convert t m using 1; simp only [add, Germ.comp_apply, Germ.comp_pull, e, map_mul]; ring
  · have t {F} (m : F ∈ A.Θ Λ H) : (Hom.scalar A (-1)).pull F ∈ A.Θ Λ H := by simpa [scalar_cls] using (Hom.scalar A (-1)).pull_mem_Θ (Λ := Λ) (by simp) m
    simp only [neg, Germ.comp_apply, Germ.comp_pull]
    exact alg (Algebra.subset_adjoin ⟨Λ, ‹_›, H, a, _, t k, by simpa [Hom.pull_apply] using n, forall_eq.2 ⟨_, t m, by simp [Hom.pull_apply, e]⟩⟩)
  obtain ⟨r, u, v, h⟩ := exists_addition_Θ a.1 a.even m k
  refine Algebra.subset_adjoin ⟨Λ, ‹_›, _, a.nsmul two_pos, _, sq, by simp [n], forall_eq.2
    ⟨∑ k, constantCoeff (pderiv j ((v k).1 0)) • (u k).1, sum_mem fun k _ => Submodule.smul_mem _ _ (u k).2, ?_⟩⟩
  have z (P : Matrix ι ι Qbar) : (Germ.ofMatrix (fromCols 1 P)).comp (.pair .id 0) = .id := Germ.ext fun i => by rw [Germ.ofMatrix_comp_apply]; simp [one_apply]
  have d (P : Matrix ι ι Qbar) (i) : pderiv (.inr j) (Germ.ofMatrix (fromCols (1 : Matrix ι ι Qbar) P) i) = P i j • 1 := by
    simp [Germ.ofMatrix_apply, pderiv_X, Pi.single_apply]
  have := congr((Germ.pair (.id : Germ ι ι Qbar) 0).pull (pderiv (.inr j) $(h 0 0)))
  simp [pderiv_comp, ← Germ.comp_pull, z, d, one_apply, pderiv_X, Pi.single_apply] at this
  simp [smul_eq_C_mul, mul_comm (C _), ← this, e]; ring

theorem Coords.exists_gauge (t : A.Coords) (Λ : Submodule ℤ V) [Λ.IsLattice ℚ] :
    ∃ (G : Matrix ι ι ℂ → MvPowerSeries ι Qbar) (s : Finset (MvPowerSeries ι Qbar)), (∀ f ∈ s, Eisenstein f) ∧ (∀ H, constantCoeff (G H) = 1) ∧
      (∀ H H', A.Ample Λ H → A.Ample Λ H' → G (H + H') = G H * G H') ∧
      ∀ H, A.Ample Λ H → ∀ F ∈ A.Θ Λ H, t.log.pull (F 0 * (G H)⁻¹) ∈ Algebra.adjoin Qbar (s : Set (MvPowerSeries ι Qbar)) := by
  classical
  have fg : (Submodule.span ℤ {H | A.Ample Λ H}).FG := by
    obtain ⟨n, b, e, -⟩ := A.exists_basis Λ
    let φ := (AddMonoidHom.mk' (fun H (x : _ × _) => A.form H (b x.1) (b x.2)) fun _ _ => by ext; simp).toIntLinearMap
    refine Submodule.fg_of_fg_map_injective φ (fun H K e => herm_ext (LinearMap.congr_fun₂ (f := imForm H) (g := imForm K)
      (LinearMap.BilinForm.ext_basis (A.realBasis b) fun i j => by simpa [form, φ] using congrFun e (i, j))))
      ((Submodule.fg_range ((Algebra.linearMap ℤ ℝ).compLeft _)).of_le ((Submodule.map_span_le ..).2 fun H a => ?_))
    choose k h using fun x : _ × _ => a.2.int (e.ge (Submodule.subset_span ⟨x.1, rfl⟩)) (e.ge (Submodule.subset_span ⟨x.2, rfl⟩))
    exact ⟨k, (funext h).symm⟩
  obtain ⟨S, l, e, o⟩ : ∃ S : Finset (Matrix ι ι ℂ), (∀ H : S, A.Ample Λ H) ∧ (∀ H, A.Ample Λ H → H ∈ Submodule.span ℤ (Set.range ((↑) : S → Matrix ι ι ℂ))) ∧ Nonempty S := by
    obtain ⟨S, l, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 fg
    obtain ⟨H, a⟩ := A.exists_ample Λ
    exact ⟨insert H S, by simpa using ⟨a, l⟩, fun K b => Submodule.span_mono (by simp +contextual [Set.subset_def]) (e.le (Submodule.subset_span b)), ⟨H, by simp⟩⟩
  obtain ⟨n, add, sum⟩ : ∃ n : Matrix ι ι ℂ → S → ℤ, (∀ H H', A.Ample Λ H → A.Ample Λ H' → n (H + H') = n H + n H') ∧ ∀ H, A.Ample Λ H → ∑ K, n H K • K.1 = H := by
    let φ := Fintype.linearCombination ℤ ((↑) : S → Matrix ι ι ℂ)
    have : IsAddTorsionFree (Matrix ι ι ℂ) := inferInstanceAs (IsAddTorsionFree (ι → ι → ℂ))
    obtain ⟨ψ, h⟩ := φ.rangeRestrict.exists_rightInverse_of_surjective φ.range_rangeRestrict
    replace e {H} (a : A.Ample Λ H) : H ∈ φ.range := by rw [Fintype.range_linearCombination]; exact e H a
    exact ⟨fun H => if m : H ∈ φ.range then ψ ⟨H, m⟩ else 0, fun H K a b => by simp only [e a, e b, e (a.add b), dite_true, ← map_add]; rfl,
      fun H a => by simp only [e a, dite_true]; exact congr(($h ⟨H, e a⟩).1)⟩
  have k (K : S) : ∃ G ∈ A.Θ Λ K, ∃ u : (MvPowerSeries ι Qbar)ˣ, G 0 = u ∧ u.map constantCoeff.toMonoidHom = 1 := by
    obtain ⟨G, m, n⟩ := exists_Θ_unit (l K).1 (l K).even {0}
    have : constantCoeff (((constantCoeff (G 0))⁻¹ • G) 0) = 1 := by simp [n 0]
    exact ⟨_, Submodule.smul_mem _ _ m, (isUnit_iff_constantCoeff.2 (this ▸ isUnit_one)).unit, rfl, Units.ext this⟩
  choose G m u v one using k
  have a : A.Ample Λ (∑ K : S, K.1) := Finset.sum_induction_nonempty _ _ (fun _ _ => Ample.add) Finset.univ_nonempty fun K _ => l K
  have prod (k : S → ℕ) : ∏ K, G K ^ k K ∈ A.Θ Λ (∑ K, k K • K.1) :=
    have : SetLike.GradedMonoid (A.Θ Λ) :=
      { one_mem := HasJet.mem (f := 1) (fun a => by rw [show shift 0 (A.emb a) 1 = 1 by ext; simp]; simpa using .one) ⟨differentiable_const 1, fun _ _ => by ext; simp⟩
        mul_mem _ _ _ _ := mul_mem_Θ }
    SetLike.prod_pow_mem_graded _ _ _ _ fun K _ => m K
  have inv (u : (MvPowerSeries ι Qbar)ˣ) : u.1⁻¹ = u⁻¹.1 := (MvPowerSeries.inv_eq_iff_mul_eq_one (u.isUnit.map constantCoeff).ne_zero).2 u.inv_mul
  obtain ⟨s, e⟩ := Module.Finite.iff_fg.1 (finite_Θ a.1 a.even)
  refine ⟨fun H => (∏ K, u K ^ n H K : (MvPowerSeries ι Qbar)ˣ), s.image fun F => t.log.pull (F 0 * (∏ K, u K)⁻¹.1), Finset.forall_mem_image.2 fun F h => ?_,
    fun H => congrArg Units.val (show (∏ K, u K ^ n H K).map constantCoeff.toMonoidHom = 1 by simp only [map_prod, map_zpow, one]; simp),
    fun H K a b => by simp [add H K a b, _root_.zpow_add, Finset.prod_mul_distrib], fun H b F h => ?_⟩
  · simpa [← inv, v] using t.ratio a F (e.le (Submodule.subset_span h)) (∏ K, G K) (by simpa using prod 1) 0
      (by simpa [v] using ((∏ K, u K).isUnit.map constantCoeff).ne_zero)
  set R := Algebra.adjoin Qbar (_ : Set (MvPowerSeries ι Qbar))
  have k (k : ℕ) : A.Θ Λ (2 ^ k • ∑ K : S, K.1) ≤ R.toSubmodule.comap (t.log.pull.toLinearMap ∘ₗ .mulRight Qbar ((∏ K, u K)⁻¹.1 ^ 2 ^ k) ∘ₗ .proj 0) := by
    induction k with
    | zero => rw [pow_zero, one_smul, pow_one, ← e]; exact Submodule.span_le.2 fun F m => Algebra.subset_adjoin (Finset.mem_image_of_mem _ m)
    | succ k h =>
      rw [pow_succ', mul_smul, ← (a.nsmul (by positivity)).Θ_sq]
      refine Submodule.mul_le.2 fun F m G n => show t.log.pull (F 0 * G 0 * _) ∈ R from ?_
      rw [two_mul, pow_add, mul_mul_mul_comm, map_mul]; exact R.mul_mem (h m) (h n)
  obtain ⟨j, q⟩ := (Filter.eventually_all.2 fun K => (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop (n H K)).exists
  choose c q using fun K => Int.le.dest (q K)
  have w := mul_mem_Θ h (prod c)
  rw [show H + _ = 2 ^ j • ∑ K : S, K.1 by
    conv_lhs => rw [← sum H b]
    simp only [← natCast_zsmul, ← Finset.sum_add_distrib, ← add_smul, q, Finset.smul_sum, Nat.cast_pow, Nat.cast_ofNat]] at w
  have z : (∏ K, u K ^ n H K)⁻¹ = (∏ K, u K ^ c K) * (∏ K, u K)⁻¹ ^ 2 ^ j := by
    rw [inv_pow, eq_mul_inv_iff_mul_eq, inv_mul_eq_iff_eq_mul, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    simp only [← zpow_natCast, ← _root_.zpow_add, q, Nat.cast_pow, Nat.cast_ofNat]
  convert (show t.log.pull _ ∈ R from k j w) using 2
  rw [inv, z]; simp [v, mul_assoc]

end Torus
end SteinbergForms.Abelian
