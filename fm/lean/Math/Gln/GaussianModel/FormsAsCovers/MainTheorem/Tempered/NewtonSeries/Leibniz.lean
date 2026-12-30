import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.NewtonSeries.EulerDerivative

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Series

open Infinity Newton MeasureTheory Filter Topology
open Tail (Fine)
open Capelli (special)
open scoped ContDiff

variable {n : ℕ} {B : FormOperator n} {T T' U U' : ℝ → FormOperator n} {R : ℝ} {Ω : Type} [MeasurableSpace Ω] {d : ℤ}

def Leibniz (T T' : ℝ → FormOperator n) : Prop := ∀ {V : ℝ → Forms n}, SmoothFam V → (SmoothFam fun R => T R (V R)) ∧ ∀ {R} {W : Forms n},
  (∀ x, HasDerivAt (V · x) (W x) R) → ∀ x, HasDerivAt (fun R => T R (V R) x) ((T' R (V R) + T R W) x) R

theorem leibniz_conv (k : Kernel n Ω) : ∃ T' ∈ mild n, Leibniz (conv k) T' := by
  have c (q : Bool × Period n) : Continuous fun v : Flat n => tw q.1 (v q.2) := (contDiff_tw (k := 0) _).continuous.comp (continuous_apply _)
  refine ⟨∑ q, conv (k.weight (c q)) * fun _ => flatDeriv q.1 (Pi.single q.2 1),
    sum_mem fun q _ => mul_mem (IsMild.conv _).mem (IsMild.op ((Tail.differentialOrder_flat _).wd _).mem).mem, fun {V} s => ?_⟩
  have f (y : (Point n × ℝ) × Flat n) (m : y.1.1 ∈ dom n) : ContDiffAt ℝ ∞ (fun y : (Point n × ℝ) × Flat n => V y.1.2 (shift (y.1.2 • y.2) y.1.1)) y :=
    ContDiffAt.comp (g := fun z : Point n × ℝ => V z.2 z.1) (f := fun y : (Point n × ℝ) × Flat n => (shift (y.1.2 • y.2) y.1.1, y.1.2)) y (s _ ((shift_mem ..).2 m))
      (((contDiffAt_shift (z := (y.1.1, y.1.2 • y.2)) m).comp (f := fun y : (Point n × ℝ) × Flat n => (y.1.1, y.1.2 • y.2)) y (by fun_prop)).prodMk (by fun_prop))
  have o := (isOpen_dom (n := n)).preimage (continuous_fst (Y := ℝ))
  refine ⟨fun z m => (k.contDiffAt_integral o f m).congr_of_eventuallyEq (eventually_of_mem (o.mem_nhds m) fun z m => conv_apply k _ _ m), fun {R W} h x => ?_⟩
  by_cases m : x ∈ dom n; swap
  · simp only [Forms.apply_of_notMem _ m]; exact hasDerivAt_const ..
  replace f (z : ℝ × Flat n) : ContDiffAt ℝ ∞ (fun z : ℝ × Flat n => V z.1 (shift (z.1 • z.2) x)) z :=
    (f ((x, z.1), z.2) m).comp (f := fun z : ℝ × Flat n => ((x, z.1), z.2)) z (by fun_prop)
  obtain ⟨d, eq⟩ := k.deriv_integral isOpen_univ (fun z _ => f z) (x := R) trivial
  have slope (v) : fderiv ℝ (fun z : ℝ × Flat n => V z.1 (shift (z.1 • z.2) x)) (R, v) (1, 0) =
      ∑ q : Bool × Period n, tw q.1 (v q.2) • flatDeriv q.1 (Pi.single q.2 1) (V R) (shift (R • v) x) + W (shift (R • v) x) := by
    have o := (shift_mem (R • v) x).2 m
    have e (t : ℝ) : shift (t • v) x = x + t • flatVectorField v x := by simp only [shift_eq, ← Complex.coe_smul, flatVectorField_smul]
    have path : HasDerivAt (fun t : ℝ => shift (t • v) x) (flatVectorField v x) R := by simpa only [e, one_smul] using ((hasDerivAt_id' R).smul_const (flatVectorField v x)).const_add x
    have F := ((s (shift (R • v) x, R) o).differentiableAt (by simp)).hasFDerivAt
    refine ((((f (R, v)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt R ((hasDerivAt_id' R).prodMk (hasDerivAt_const R v))).unique
      (F.comp_hasDerivAt (f := fun t : ℝ => (shift (t • v) x, t)) R (path.prodMk (hasDerivAt_id' R)) :)).trans ?_
    rw [(h (shift (R • v) x)).unique (F.comp_hasDerivAt R ((hasDerivAt_const R (shift (R • v) x)).prodMk (hasDerivAt_id' R)) :), ← Prod.fst_add_snd (flatVectorField v x, 1), map_add, ← s.fderiv_eq o,
      fderiv_eq_wirtinger_add, flatVectorField_eq_sum v]
    simp [flatDeriv, wd_apply o, wirtinger_sum_right, wirtinger_smul_right, Fintype.sum_prod_type, -Fintype.sum_sum_type, add_comm]
  simp only [conv_apply _ _ _ m]
  refine d.hasFDerivAt.hasDerivAt.congr_deriv ((eq 1).trans ?_)
  simp only [slope, smul_add, Finset.smul_sum, smul_smul, Finset.sum_apply, LinearMap.sum_apply, Forms.sum_apply, Forms.add_apply, Pi.mul_apply, Module.End.mul_apply,
    conv_apply _ _ _ m]
  have i q := conv_integrable (k.weight (c q)) R (flatDeriv q.1 (Pi.single q.2 1) (V R)) m
  exact (integral_add (integrable_finsetSum _ fun q _ => i q) (conv_integrable k R W m)).trans (congrArg (· + _) (integral_finsetSum _ fun q _ => i q))

theorem exists_leibniz (t : T ∈ mild n) : ∃ T' ∈ mild n, Leibniz T T' := by
  have const {B} (b : B ∈ ops n) : ∃ T' ∈ mild n, Leibniz (fun _ => B) T' :=
    ⟨0, zero_mem _, fun s => ⟨s.op (ops_le b), fun h x => by simpa using hasDerivAt_op s h (ops_le b) x⟩⟩
  induction t using Algebra.adjoin_induction with
  | algebraMap c => exact const (algebraMap_mem _ c)
  | add _ _ _ _ f g =>
    obtain ⟨⟨_, a, f⟩, _, b, g⟩ := And.intro f g
    exact ⟨_, add_mem a b, fun s => ⟨fun z m => ((f s).1 z m).add ((g s).1 z m), fun h x => (((f s).2 h x).add ((g s).2 h x)).congr_deriv (add_add_add_comm ..)⟩⟩
  | mul _ _ t u f g =>
    obtain ⟨⟨_, a, f⟩, _, b, g⟩ := And.intro f g
    exact ⟨_, add_mem (mul_mem a u) (mul_mem t b), fun s => ⟨(f (g s).1).1, fun h x => ((f (g s).1).2 ((g s).2 h) x).congr_deriv (by simp [add_assoc])⟩⟩
  | mem _ m =>
    obtain b | _ | k := m
    exacts [const b, ⟨1, one_mem _, fun s => ⟨fun z m => (Complex.ofRealCLM.contDiff.contDiffAt.comp z contDiffAt_snd).smul (s z m), fun {R _} h x =>
      ((hasDerivAt_id' (R : ℂ)).comp_ofReal.fun_smul (h x)).congr_deriv (by simp [add_comm, -Complex.coe_smul])⟩⟩, leibniz_conv k]

theorem smoothFam_const (W : Forms n) : SmoothFam fun _ : ℝ => W := fun z m => ContDiffAt.comp (g := W) z (W.smooth _ m) contDiffAt_fst

theorem smooth_mild (t : T ∈ mild n) (W) : SmoothFam (T · W) := ((exists_leibniz t).choose_spec.2 (smoothFam_const W)).1

theorem Leibniz.mul (l : Leibniz T T') (s : ∀ W, SmoothFam (U · W)) (h : IsEuler U U') : IsEuler (T * U) fun R => (R : ℂ) • T' R * U R + T R * U' R := fun W x R p =>
  ((l (s W)).2 (W := ((R⁻¹ : ℝ) : ℂ) • U' R W) (h W · R p) x).congr_deriv (by rw [← Complex.coe_smul]; simp [-Complex.coe_smul, p.ne'])

theorem exists_mul (t : T ∈ mild n) : ∃ T' ∈ mild n, IsEuler T T' ∧ ∀ {U U'}, U ∈ mild n → IsEuler U U' → IsEuler (T * U) (T' * U + T * U') :=
  let ⟨_, m, l⟩ := exists_leibniz t
  ⟨_, mul_mem IsMild.radius.mem m, (Leibniz.mul l (smooth_mild (one_mem _)) (.const 1)).congr (by simp) (by simp [-Complex.coe_smul]),
    fun u h => (Leibniz.mul l (smooth_mild u) h).congr (by simp) (by simp [-Complex.coe_smul])⟩

theorem commute_euler (h : IsEuler T T') (t : T ∈ mild n) (b : B ∈ diffOps n) (c : ∀ R > 0, Commute B (T R)) : ∀ R > 0, Commute B (T' R) :=
  fun _ => (h.left (smooth_mild t) b).unique ((h.right B).congr c fun _ _ => rfl)

theorem clOp_diffOps (o e h) : Tail.clOp o e h ∈ diffOps n := Subalgebra.sum_mem _ fun _ _ => mul_mem (mul_mem_diffOps _) (cliff_mem_diffOps _)

theorem dyWedgeOperator_diffOps (e) : dyWedgeOperator e ∈ diffOps n := clOp_diffOps true e _

def fibred (n : ℕ) : Subalgebra ℂ (ℝ → FormOperator n) :=
  Algebra.adjoin ℂ {T | (T = fun _ => d₁) ∨ (T = fun _ => d₂) ∨ T ∈ mild n ∧ ∀ b c B, IsEqn b c B → ∀ R > 0, Commute B (T R)}

theorem fibred_le : fibred n ≤ mild n := Algebra.adjoin_le <| by rintro _ (rfl | rfl | h); exacts [(IsMild.op d₁_mem).mem, (IsMild.op d₂_mem).mem, h.1]

theorem fibred_ideal (t : T ∈ fibred n) (p : 0 < R) (b c W) (w : W ∈ ideal n b c) : T R W ∈ ideal n b c := by
  induction t using Algebra.adjoin_induction generalizing W with
  | algebraMap c => exact Submodule.smul_mem _ c w
  | add _ _ _ _ f g => exact add_mem (f W w) (g W w)
  | mul _ _ _ _ f g => exact f _ (g W w)
  | mem _ m =>
    obtain rfl | rfl | h := m
    exacts [d₁_ideal w, d₂_ideal w, keeps_ideal (fun B V k => Tail.commute_apply (h.2 b c B k R p) V ▸ k.mem _) w]

theorem exists_fibred (t : T ∈ fibred n) : ∃ T' ∈ fibred n, IsEuler T T' := by
  induction t using Algebra.adjoin_induction with
  | algebraMap c => exact ⟨0, zero_mem _, .const _⟩
  | add _ _ _ _ f g => obtain ⟨⟨_, a, f⟩, _, b, g⟩ := And.intro f g; exact ⟨_, add_mem a b, f.add g⟩
  | mul _ _ t u f g =>
    obtain ⟨⟨_, a, f⟩, ⟨_, b, g⟩, _, -, h, mul⟩ := And.intro f (And.intro g (exists_mul (fibred_le t)))
    exact ⟨_, add_mem (mul_mem a u) (mul_mem t b), (mul (fibred_le u) g).congr (fun _ _ => rfl) fun R p => by simp [f.unique h p]⟩
  | mem _ m =>
    obtain rfl | rfl | ⟨t, k⟩ := m
    iterate 2 exact ⟨0, zero_mem _, .const _⟩
    obtain ⟨_, m, h, -⟩ := exists_mul t
    exact ⟨_, Algebra.subset_adjoin (.inr (.inr ⟨m, fun b c B e => commute_euler h t (by cases e; exacts [mul_mem_diffOps _, mul_mem_diffOps _, dyWedgeOperator_diffOps _]) (k b c B e)⟩)), h⟩

structure IsSymmetricOfDegree (d : ℤ) (T : ℝ → FormOperator n) : Prop where
  mem : T ∈ fibred n
  fine : ∀ R > 0, Fine d (T R)
  special : ∀ R > 0, T R ∈ special n

theorem IsSymmetricOfDegree.exists_euler (t : IsSymmetricOfDegree d T) : ∃ T', IsSymmetricOfDegree d T' ∧ IsEuler T T' := by
  obtain ⟨T', m, h⟩ := exists_fibred t.mem
  have comm {B} := commute_euler (B := B) h (fibred_le t.mem)
  have same (A : ExteriorFockSpace (Idx n) →L[ℂ] ExteriorFockSpace (Idx n)) (c : ℂ) {V W x y} (e : ∀ R > 0, A (T R V x) = c • T R W y) {R} (p : 0 < R) : A (T' R V x) = c • T' R W y :=
    smul_right_injective _ (inv_ne_zero p.ne') <| (A.map_smul_of_tower ..).symm.trans <| (((A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt R (h V x R p)).unique
      (((h W y R p).const_smul c).congr_of_eventuallyEq ((lt_mem_nhds p).mono e))).trans (smul_comm ..)
  have scales {R} (p : 0 < R) (σ : Scaling) : T' R ∈ σ.scales n ((σ.t false * σ.t true) ^ d) := fun l W w x m => same _ _ (fun R p => (t.fine R p).scales σ l W w x m) p
  refine ⟨T', ⟨m, fun R p => ⟨fun γ => FormOperator.ext fun W x _ => ?_, scales p, fun k W w => ⟨fun σ e => by simpa [e] using scales p σ _ W (w.1 σ e), fun e => ?_⟩,
    fibred_ideal m p, comm (mul_mem (dyWedgeOperator_diffOps _) (dyWedgeOperator_diffOps _)) (fun R p => (t.fine R p).dy) R p⟩,
    fun R p => Capelli.mem_special.2 fun e a b ne => comm (Thom.R_diffOps e a b) (fun R p => Capelli.mem_special.1 (t.special R p) e a b ne) R p⟩, h⟩
  · simpa [right_apply] using same (LinearMap.toContinuousLinearMap (Newton.rightF γ : _ →ₗ[ℂ] _)) 1 (V := W) (W := right γ W) (x := rightAt γ x) (y := x)
      (fun R p => by simpa [right_apply] using congr($(((t.fine R p).right γ).eq) W x)) p
  refine Forms.ext fun x _ => (smul_eq_zero_iff_right (inv_ne_zero p.ne')).1 <|
    (h.left (B := eulerOp e) (smooth_mild (fibred_le t.mem)) (clOp_diffOps false e _) W x R p).unique <|
      (hasDerivAt_const R 0).congr_of_eventuallyEq ((lt_mem_nhds p).mono fun R p => congr($(((t.fine R p).leaf k W w).2 e) x))

theorem newton_fibred (r : ℝ) : (fun R => P (r * R)) ∈ fibred n ∧ (fun R => K (r * R)) ∈ fibred n := by
  have k : (fun R => K₀ (r * R)) ∈ fibred n := Algebra.subset_adjoin (.inr (.inr ⟨mild_dilate K₀_mild r, fun _ _ _ h _ _ => h.commute_K₀ _⟩))
  have p : (fun _ => d₁) ∈ fibred n := Algebra.subset_adjoin (.inl rfl)
  have q : (fun _ => d₂) ∈ fibred n := Algebra.subset_adjoin (.inr (.inl rfl))
  have s : (fun R => 1 - hat (K₀ (r * R))) ∈ fibred n :=
    sub_mem (one_mem _) (sub_mem (add_mem (sub_mem (mul_mem (mul_mem p q) k) (mul_mem (mul_mem p k) q)) (mul_mem (mul_mem q k) p)) (mul_mem (mul_mem k q) p))
  exact ⟨pow_mem s _, by convert mul_mem k (sum_mem (t := .range (2 * n + 1)) fun i _ => pow_mem s i) using 1; ext1; simp only [K, Pi.mul_apply, Finset.sum_apply, Pi.pow_apply]⟩

theorem neat_zero_P : IsSymmetricOfDegree 0 (P (n := n)) := ⟨by simpa using (newton_fibred 1).1, fun R _ => (Fine.newton R).1, fun R _ => (Thom.P_good R).1.1⟩

theorem neat_neg_one_K : IsSymmetricOfDegree (-1) (K (n := n)) := ⟨by simpa using (newton_fibred 1).2, fun R _ => (Fine.newton R).2, fun R _ => (Thom.K_good R).1.1⟩

attribute [local irreducible] Newton.P Newton.K in
theorem neat_neg_one_S : IsSymmetricOfDegree (-1) (S (n := n)) := ⟨sub_mem (mul_mem neat_zero_P.mem (newton_fibred 2).2) (mul_mem neat_neg_one_K.mem (newton_fibred 2).1),
  fun _ _ => ((Fine.newton _).1.mul (Fine.newton _).2).sub ((Fine.newton _).2.mul (Fine.newton _).1), fun R _ => (Thom.S_good R).1.1⟩

end FormsAsCovers.Summit.Tempered.Series
