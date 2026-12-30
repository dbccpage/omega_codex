import Gln.GaussianModel.Varieties.Jets.VectorFields
import Gln.GaussianModel.Varieties.Jets.ThickGraph
import Gln.GaussianModel.Varieties.Transfer.FactorLatticeTerm
import Mathlib.Algebra.DualNumber

noncomputable section
namespace GaussianVarieties.Heart
open RamanujanBound RamanujanBound.Variety MvPolynomial Jets Finset
variable {X : Variety Qbar} {S : Blocks} (e : Embedded X S)

theorem aeval_mem {k : Type} [CommRing k] [Algebra k Qbar] [Algebra k X.A] [IsScalarTower k Qbar X.A] {i} {f : MvPolynomial _ k} {n} (h : f.IsHomogeneous n) :
    aeval (e.system i).val f ∈ X.deg (n • (e.system i).deg) := by
  convert e.reduce_mem (Blocks.aeval_mem_forms (A := Qbar) h) using 2
  exacts [(map_nsmul ..).symm, (comp_aeval_apply _ (e.reduce.restrictScalars k) f).symm]

variable (X) in
theorem exists_proj : ∃ π : X.G → X.A →ₗ[Qbar] X.A, (∀ g a, π g a ∈ X.deg g) ∧ (∀ g, ∀ a ∈ X.deg g, π g a = a) ∧ ∀ g, ∀ a ∈ X.deg g, ∀ h b, π (g + h) (a * b) = a * π h b :=
  ⟨GradedAlgebra.proj X.deg, fun _ _ => Subtype.prop _, fun _ _ => DirectSum.decompose_of_mem_same _, fun _ _ m _ _ => DirectSum.coe_decompose_mul_add_of_left_mem _ m⟩

theorem exists_tangent (i) : ∃ (n : ℕ) (h : X.A) (z : Option (Fin (S.factor i).d) → _ → Qbar) (c : Option (Fin (S.factor i).d) → _ → X.A),
    h ∈ X.deg (n • (e.system i).deg) ∧ h ∈ nonZeroDivisors X.A ∧ (∀ k j, c k j ∈ X.deg (n • (e.system i).deg)) ∧
    (∀ k, ∀ g ∈ (S.factor i).eqs, ∑ j, aeval (e.system i).val (pderiv j g) * c k j = 0) ∧ ∀ k l, ∑ j, z l j • c k j = if l = k then h else 0 := by
  obtain ⟨ν, h, ⟨f, mem, -, euler⟩, ⟨n, hom⟩, reg⟩ := Transfer.exists_chart (S.factor i).finite (S.factor i).smooth ((S.factor i).regular 0)
  obtain ⟨z, v, kill, dual⟩ : ∃ z v : Option (Fin (S.factor i).d) → _ → Qbar, (∀ l p, ∑ j, ν p j * z l j = 0) ∧ ∀ l k, ∑ j, z l j * v k j = if l = k then 1 else 0 := by
    let N := (Matrix.of fun p j => (ν p j : Qbar)).mulVecLin
    obtain ⟨u, inj⟩ := (finrank_le_iff_exists_linearMap (R := Qbar) (M := Option (Fin (S.factor i).d) → Qbar) (M' := N.ker)).1 <| by
      have a := N.finrank_range_add_finrank_ker; have b := N.range.finrank_le; simp at a b ⊢; omega
    obtain ⟨g, w⟩ := (N.ker.subtype ∘ₗ u).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp inj))
    refine ⟨fun l => u (Pi.single l 1), LinearMap.toMatrix' g, fun l => congrFun (u _).2, fun l k => (dotProduct_comm ..).trans ?_⟩
    exact (congrFun ((LinearMap.toMatrix'_mulVec g _).trans (LinearMap.congr_fun w _)) k).trans (by simp [Pi.single_apply, eq_comm])
  set ev := aeval (R := ℤ) (e.system i).val
  have zero : ∀ g ∈ Ideal.span (S.factor i).eqs, ev g = 0 := Ideal.span_le (I := RingHom.ker ev) |>.2 (e.aeval_system i)
  have key (g) (m : g ∈ (S.factor i).eqs) (j) : ev (pderiv j g) * ev h = ∑ p, (∑ q, ev (pderiv q g) * ν p q) * ev (pderiv j (f p)) := by
    have : ∀ g ∈ Ideal.span (S.factor i).eqs ^ 2, ev (pderiv j g) = 0 := fun _ m =>
      Submodule.mul_induction_on (C := fun g => ev (pderiv j g) = 0) ((sq (Ideal.span (S.factor i).eqs)).le m) (by simp +contextual [zero]) (by simp +contextual)
    simpa [zero _ (Ideal.subset_span m), zero _ (mem _), sub_eq_zero, Transfer.deriv_eq, mul_comm] using this _ (euler g (Ideal.subset_span m))
  obtain ⟨π, π_mem, fix, mul⟩ := exists_proj X
  let c (k j) := v k j • ev h - ∑ p, ν p j * ∑ q, v k q • ev (pderiv q (f p))
  refine ⟨n, ev h, z, fun k j => π (n • (e.system i).deg) (c k j), aeval_mem e hom, ?_, fun _ _ => π_mem .., fun k g m => ?_, fun k l => ?_⟩
  · have := aeval_regular (X := X) (i := i) (f := h.map (algebraMap ℤ _)) fun P m =>
      have ⟨_, a, b⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes P.2 m; a (Transfer.regular_ideal reg _ b)
    rwa [aeval_map_algebraMap] at this
  · obtain ⟨d, hom⟩ := (S.factor i).homogeneous m
    have : ∑ j, ev (pderiv j g) * c k j = 0 := by
      simp only [c, mul_sub, sum_sub_distrib, sub_eq_zero, mul_smul_comm, key g m, smul_sum, mul_sum (univ (α := Fin (S.factor i).c)), ← mul_assoc]
      refine sum_comm.trans (.trans ?_ sum_comm)
      simp only [← mul_smul_comm, ← mul_sum, ← sum_mul]
    refine .trans ?_ ((congrArg (π ((d - 1) • (e.system i).deg + n • (e.system i).deg)) this).trans (map_zero _))
    rw [map_sum]; exact sum_congr rfl fun j _ => (mul _ _ (aeval_mem e hom.pderiv) ..).symm
  · have : ∑ j, z l j • c k j = if l = k then ev h else 0 := by
      simp only [c, smul_sub, sum_sub_distrib, smul_smul, ← zsmul_eq_mul, ← Int.cast_smul_eq_zsmul Qbar, smul_sum (s := univ (α := Fin (S.factor i).c))]
      rw [sum_comm]; simp [← sum_smul, dual, mul_comm (z l _) (Int.cast _), kill]
    simp only [← map_smul, ← map_sum, this]
    split; exacts [fix _ _ (aeval_mem e hom), map_zero _]

open TrivSqZeroExt in
theorem exists_derivation (c : ∀ i, (S.factor i).Var → X.A) (h : ∀ i, ∀ g ∈ (S.factor i).eqs, ∑ j, aeval (e.system i).val (pderiv j g) * c i j = 0) :
    ∃ D : Derivation Qbar X.A X.A, ∀ i j, D ((e.system i).val j) = c i j := by
  let x (i j) : DualNumber X.A := inl ((e.system i).val j) + inr (c i j)
  have taylor (i) (g : MvPolynomial _ ℤ) : (aeval (x i) g).fst = aeval (e.system i).val g ∧ (aeval (x i) g).snd = ∑ j, aeval (e.system i).val (pderiv j g) * c i j := by
    induction g using MvPolynomial.induction_on with
    | C => simp
    | add _ _ p q => simp [p, q, add_mul, sum_add_distrib]
    | mul_X _ _ p => simp only [map_mul, snd_mul, fst_mul, p]; simp [x, add_mul, sum_add_distrib, Pi.single_apply, mul_sum, mul_assoc, apply_ite, op_smul_eq_smul, -MulOpposite.smul_eq_mul_unop]
  obtain ⟨φ, val⟩ : ∃ φ : X.A →ₐ[Qbar] DualNumber X.A, ∀ i j, φ ((e.system i).val j) = x i j :=
    ⟨e.desc (aeval fun v => x v.1 v.2) (Blocks.ideal_le_ker fun i g m => by
      simpa only [aeval_X] using! TrivSqZeroExt.ext (y := 0) ((taylor i g).1.trans (e.aeval_system i g m)) ((taylor i g).2.trans (h i g m))),
      fun _ _ => (AlgHom.liftOfSurjective_apply ..).trans (aeval_X ..)⟩
  have one : (fstHom Qbar _ _).comp (φ.comp e.reduce) = e.reduce := algHom_ext fun v => (congrArg fst (val v.1 v.2)).trans (add_zero _)
  replace one : ∀ a, (φ a).fst = a := e.surjective.forall.2 (AlgHom.congr_fun one)
  exact ⟨.mk' ((sndHom X.A X.A).restrictScalars Qbar ∘ₗ φ.toLinearMap) (by simp [one, mul_comm]), by simp [val, x]⟩

theorem derivation_mem {D : Derivation Qbar X.A X.A} {d} (h : ∀ i j, D ((e.system i).val j) ∈ X.deg ((e.system i).deg + d)) {g a} (m : a ∈ X.deg g) : D a ∈ X.deg (g + d) :=
  e.form_induction (C := fun g a => D a ∈ X.deg (g + d)) (by simp) (by simp) (by simp +contextual [add_mem]) (fun g i j a m k => by
    rw [D.leibniz]; exact add_mem (X.O.smul_mem' m (h i j)) (X.O.smul_mem' ((e.system i).mem j) k)) m

def _root_.GaussianVarieties.Embedded.step : X.G := e.unit fun i => if S.moving i then 1 else 0

variable (S) in
abbrev Dir := Σ i, Fin (S.factor i).d

structure Fields where
  γ : ℕ
  pos : 0 < γ
  (x F : X.A)
  y : Dir S → X.A
  D : Dir S → Derivation Qbar X.A X.A
  x_mem : x ∈ X.deg e.step
  y_mem (k) : y k ∈ X.deg e.step
  F_mem : F ∈ X.deg ((γ + 2) • e.step)
  regular : F ∈ nonZeroDivisors X.A
  x_dvd : ∃ a ∈ X.deg ((γ + 1) • e.step), F = x * a
  D_mem (k) {g a} : a ∈ X.deg g → D k a ∈ X.deg (g + γ • e.step)
  D_x (k) : D k x = 0
  D_y (k) {l} : S.moving l.1 → x * D k (y l) = if k = l then F else 0
  D_F (k) : ∃ a ∈ X.deg (γ • e.step), D k F = F * a
  D_other {k i} (j) : k.1 ≠ i → D k ((e.system i).val j) = 0

instance : Nonempty (Fields e) := by
  choose n h z c h_mem reg c_mem tangent dual using exists_tangent e
  choose D val using fun k : Σ i, Option (Fin (S.factor i).d) => exists_derivation e (Pi.single k.1 (c k.1 k.2)) fun i => by obtain rfl | n := eq_or_ne i k.1 <;> simp +contextual [*]
  obtain ⟨N, le⟩ := Finite.exists_le n
  let M := univ.filter (S.moving ·)
  have step : e.step = ∑ i ∈ M, (e.system i).deg := by
    simp only [← e.unit_single]; exact .trans (congrArg e.unit (funext (by simp [M, Pi.single_apply]))) (map_sum e.unitHom ..)
  let u (i l) := ∑ j, z i l j • (e.system i).val j
  have u_mem (i l) : u i l ∈ X.deg (e.system i).deg := sum_mem fun j _ => Submodule.smul_mem _ _ ((e.system i).mem j)
  have Du (k i l) : D k (u i l) = if ⟨i, l⟩ = k then h i else 0 := by
    obtain ⟨j, k⟩ := k
    obtain rfl | n := eq_or_ne i j <;> simp [u, *]
  have Dx (i k) (s : Finset _) : D ⟨i, some k⟩ (∏ i ∈ s, u i none) = 0 :=
    prod_induction _ (D _ · = 0) (by simp +contextual) (by simp) fun _ _ => (Du ..).trans (ite_eq_right (by rintro ⟨⟩))
  have u_reg (i) : u i none ∈ nonZeroDivisors X.A := mem_nonZeroDivisors_iff_right.2 fun a z => by
    have := reduced X
    have d := congrArg (D ⟨i, none⟩) z
    simp only [Derivation.leibniz, Du, ite_true, smul_eq_mul, map_zero] at d
    exact IsNilpotent.eq_zero ⟨2, (reg i).2 _ (by linear_combination a * d - D ⟨i, none⟩ a * z)⟩
  let p (i) := (e.system i).val 0 ^ (N - n i)
  have p_mem (i) {a} (m : a ∈ X.deg (n i • (e.system i).deg)) : p i * a ∈ X.deg (N • (e.system i).deg) :=
    X.O.smul_mem' (SetLike.pow_mem_graded _ ((e.system i).mem 0)) m (by rw [← add_smul, Nat.sub_add_cancel (le i)])
  let x (s : Finset _) := ∏ i ∈ s, u i none
  let H (s : Finset _) := ∏ i ∈ s, p i * h i
  have x_mem (s) : x s ∈ X.deg (∑ i ∈ s, (e.system i).deg) := SetLike.prod_mem_graded _ _ _ fun _ _ => u_mem ..
  have H_mem (s) : H s ∈ X.deg (N • ∑ i ∈ s, (e.system i).deg) := by rw [smul_sum]; exact SetLike.prod_mem_graded _ _ _ fun i _ => p_mem i (h_mem i)
  let E (k : Dir S) := if S.moving k.1 then (u k.1 none * (H (M.erase k.1) * p k.1)) • D ⟨k.1, k.2⟩ else 0
  have E_mem (k) {g a} : a ∈ X.deg g → E k a ∈ X.deg (g + N • e.step) := derivation_mem e fun i j => by
    unfold E; split_ifs with m
    · obtain rfl | n := eq_or_ne i k.1
      · rw [step, ← sum_erase_add M _ (a := k.1) (by simpa [M]), smul_add]
        simpa only [Derivation.smul_apply, val, Pi.single_eq_same, smul_eq_mul, mul_assoc] using
          SetLike.mul_mem_graded (u_mem k.1 none) (SetLike.mul_mem_graded (H_mem (M.erase k.1)) (p_mem _ (c_mem k.1 k.2 j)))
      · simp [val, n]
    · simp
  obtain ⟨G, hG⟩ : ∃ G, G = x M * (x M * H M) := ⟨_, rfl⟩
  have xM : x M ∈ X.deg e.step := step ▸ x_mem M
  have xH : x M * H M ∈ X.deg (e.step + N • e.step) := step ▸ SetLike.mul_mem_graded (x_mem M) (H_mem M)
  have G_mem := hG ▸ SetLike.mul_mem_graded xM xH
  have x_reg : x M ∈ nonZeroDivisors X.A := prod_mem fun i _ => u_reg i
  have G_reg : G ∈ nonZeroDivisors X.A := hG ▸ Submonoid.mul_mem _ x_reg (Submonoid.mul_mem _ x_reg (prod_mem fun i _ =>
    Submonoid.mul_mem _ (by simpa [mon, Pi.single_apply] using mon_regular (e := e) 0 (Pi.single i (N - n i))) (reg i)))
  refine ⟨2 * N + 2, by simp, x M, G * G, fun k => if S.moving k.1 then x (M.erase k.1) * u k.1 k.2 else 0, (G • E ·), xM, fun k => ?_, X.O.smul_mem' G_mem G_mem (by module), Submonoid.mul_mem _ G_reg G_reg,
    ⟨x M * H M * G, X.O.smul_mem' xH G_mem (by module), by rw [hG]; ring⟩, fun k _ _ m => X.O.smul_mem' G_mem (E_mem k m) (by module),
    fun k => by by_cases m : S.moving k.1 <;> simp [E, x, Dx, m], ?_,
    fun k => ⟨2 • E k G, nsmul_mem (by convert E_mem k G_mem using 2; module) 2, by simp; ring⟩, fun {k i} j n => by by_cases m : S.moving k.1 <;> simp [E, val, m, n.symm]⟩
  · split_ifs with m
    exacts [X.O.smul_mem' (x_mem _) (u_mem ..) (by rw [sum_erase_add _ _ (by simpa [M]), step]), zero_mem _]
  rintro ⟨i, k⟩ ⟨j, l⟩ m
  have mem : j ∈ M := by simpa [M]
  by_cases w : (⟨i, k⟩ : Dir S) = ⟨j, l⟩
  · cases w
    simp [E, m, x, Dx, Du]
    rw [hG]; simp only [x, H, ← mul_prod_erase M _ mem]; ring
  · have : D ⟨i, k⟩ (u j l) = 0 := (Du ..).trans (ite_eq_right (by rintro ⟨⟩; exact w rfl))
    by_cases m' : S.moving i <;> simp [E, m, m', x, Dx, this, w]

end GaussianVarieties.Heart
