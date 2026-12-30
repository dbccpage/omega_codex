import Gln.GaussianModel.Varieties.CycleClasses.Ideal
import Gln.GaussianModel.Varieties.CycleClasses.SplitComplex
import Gln.GaussianModel.Varieties.Jets.SmallDefect
import Gln.GaussianModel.Varieties.Transfer.Koszul
import Gln.GaussianModel.Varieties.WeilCohomology.IdealPowerPolynomial

noncomputable section
namespace GaussianVarieties.Fibre.Generic
open GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety TensorProduct Finset GaussianVarieties.Class Jets
open Fintype (card)

variable {R α β ι κ : Type} [OpField R] [Algebra Qbar R] {S : Blocks} {Y : Variety Qbar} [e : Embedded Y S] [Fintype α] [Fintype β] [Fintype ι] [Fintype κ]

variable (S R α) in
abbrev Row := α → R ⊗[Qbar] S.Ring

abbrev intCastVector₂ (v : S.ι → ℕ) (k : S.ι) : ℤ := v k

abbrev scalar [DecidableEq ι] (y : Y.A) : Matrix ι ι Y.A := y • 1

def times (f : Matrix ι κ Y.A) : (ι → Row R α S) →ₗ[R] κ → Row R α S := .pi fun k => ∑ i, (LinearMap.mulRight R (1 ⊗ₜ toRing Y (f i k))).compLeft α ∘ₗ .proj i

omit [Fintype α] [Fintype κ] in
theorem times_apply (f : Matrix ι κ Y.A) (v : ι → Row R α S) (k a) : times f v k a = ∑ i, v i a * 1 ⊗ₜ toRing Y (f i k) := by simp [times]

omit [Fintype α] in
theorem times_times {μ : Type} (f : Matrix ι κ Y.A) (g : Matrix κ μ Y.A) (v : ι → Row R α S) : times g (times f v) = times (f * g) v := by
  ext; simpa [times_apply, Matrix.mul_apply, tmul_sum, mul_sum, sum_mul, mul_assoc] using sum_comm

variable (ι) in
abbrev all (U : Submodule R (Row R α S)) := Submodule.pi .univ fun _ : ι => U

omit [Fintype α] in
theorem rdim_all_eq_card_mul (U : Submodule R (Row R α S)) [FinDim R U] : rdim R (all ι U) = card ι * rdim R U := by simp [rdim_pi_univ_eq_sum]

theorem realDim_inf_le {M : Type} [AddCommGroup M] [Module R M] {U V : Submodule R M} [FinDim R U] [FinDim R V] (l : U ≤ V) (K) :
    rdim R ↥(V ⊓ K) ≤ rdim R ↥(U ⊓ K) + (rdim R V - rdim R U) := by
  have := realModuleDim_sup_add_inf U (V ⊓ K)
  rw [← inf_assoc, inf_eq_left.2 l] at this
  linarith [realModuleDim_mono (sup_le l (inf_le_left (b := K)))]

omit [Fintype κ] in
theorem times_mem {f : Matrix ι κ Y.A} {W : Problem S R α} {u d g h v} (m : ∀ i k, f i k ∈ Y.deg (e.degree d)) (k : v ∈ all ι (W.sol u g)) (eq : g + d = h) :
    times f v ∈ all κ (W.sol u h) := fun q _ => by
  simpa [times, ← eq] using! Submodule.sum_mem _ fun i (_ : i ∈ univ) => (Transfer.solutionGradedModule W u).act_mem ((map_toRing d).le ⟨_, m i q, rfl⟩) (k i trivial)

variable (Y ι) in
structure Retract (v : S.ι → ℕ) (c : ℕ) (ρ : Fin (S.width + 1) → Matrix ι ι Y.A) : Prop where
  mem (j p q) : ρ j p q ∈ Y.deg (c • e.unit v)
  eq (i j) : ρ i * ρ j = (e.axes v).val j ^ c • ρ i

variable [DecidableEq ι] (v : S.ι → ℕ) (c : ℕ) (ρ : Fin (S.width + 1) → Matrix ι ι Y.A)

def stack : Matrix (Fin (S.width + 1) × ι) ι Y.A := .of fun p => ρ p.1 p.2

variable (R α) in
def kept : Submodule R (ι → Row R α S) := ⨅ j, (times (ρ j)).eqLocus (times (scalar ((e.axes v).val j ^ c)))

abbrev dimIn (U : Submodule R (Row R α S)) : ℝ := rdim R ↥(all ι U ⊓ kept R α v c ρ)
abbrev rankOn (U : Submodule R (Row R α S)) : ℝ := rdim R ((all _ U).map (times (stack ρ)))

variable {v c ρ} {U V : Submodule R (Row R α S)} [FinDim R U] [FinDim R V] {W : Problem S R α} {u : S.ι → ℕ}

omit [Fintype α] in
theorem times_scalar (y : Y.A) (x : ι → Row R α S) : times (scalar y) x = fun k a => x k a * 1 ⊗ₜ toRing Y y := by
  ext; simp [times_apply, Matrix.one_apply, apply_ite (toRing Y), tmul_ite]

omit [Fintype α] in
variable (U) in
theorem dimIn_le_card : dimIn v c ρ U ≤ card ι * rdim R U := (realModuleDim_mono inf_le_left).trans (rdim_all_eq_card_mul U).le

omit [Fintype α] in
theorem dimIn_sub (l : U ≤ V) : dimIn v c ρ U ≤ dimIn v c ρ V ∧ dimIn v c ρ V ≤ dimIn v c ρ U + card ι * (rdim R V - rdim R U) :=
  have l : all ι U ≤ all ι V := Submodule.pi_mono fun _ _ => l
  ⟨realModuleDim_mono (inf_le_inf_right _ l), by simpa only [rdim_all_eq_card_mul, mul_sub] using realDim_inf_le l _⟩

omit [Fintype α] [DecidableEq ι] in
theorem rankOn_sub (l : U ≤ V) : rankOn ρ V ≤ rankOn ρ U + (S.width + 1) * card ι * (rdim R V - rdim R U) := by
  have a := realModuleDim_inf_ker_add_map (times (stack ρ)) (all _ U); have b := realModuleDim_inf_ker_add_map (times (stack ρ)) (all _ V)
  have : rdim R ↥(all _ U ⊓ (times (stack ρ)).ker) ≤ rdim R ↥(all _ V ⊓ (times (stack ρ)).ker) := realModuleDim_mono (inf_le_inf_right _ (Submodule.pi_mono fun _ _ => l))
  simp [rdim_all_eq_card_mul] at a b; linarith

theorem axes_add (u v j) : (e.axes (u + v)).val j = (e.axes u).val j * (e.axes v).val j := by simp [Embedded.axes, Blocks.axes, pow_add, prod_mul_distrib]
theorem axes_nsmul (n : ℕ) (u j) : (e.axes (n • u)).val j = (e.axes u).val j ^ n := by simp [Embedded.axes, Blocks.axes, pow_mul', prod_pow]

variable (W u v) in
abbrev line (g : S.ι → ℤ) : Axial (Fin (S.width + 1)) R (Row R α S) :=
  (Transfer.solutionGradedModule W u).axial (u := intCastVector₂ v) (x := fun j => S.reduce (S.axes Qbar v j)) (fun j => GradedSubspaceAction.raises _ (((S.embedded Qbar).axes v).mem j)) g

theorem line_pow (g j n) : ((line v W u g).pi ι 0).axis j ^ n = times (scalar ((e.axes v).val j ^ n)) := LinearMap.ext fun x => by
  rw [times_scalar]
  induction n with
  | zero => simp [← Algebra.TensorProduct.one_def]
  | succ n h => rw [pow_succ', Module.End.mul_apply, h]; ext; exact (mul_assoc ..).trans (by simp [pow_succ, Embedded.axes])

variable (W u v) in
abbrev defectFor : (S.ι → ℤ) → ℝ := (Transfer.solutionGradedModule W u).defect (S.reduce <| S.axes Qbar v ·) fun _ => intCastVector₂ v

namespace Retract
variable (r : Retract ι Y v c ρ)
include r

theorem mem' (j p q) : ρ j p q ∈ Y.deg (e.degree (c • intCastVector₂ v)) := map_nsmul e.degree .. ▸ r.mem j p q
theorem stack_mul (j) : stack ρ * ρ j = (e.axes v).val j ^ c • stack ρ := funext fun p => congrFun (r.eq p.1 j) p.2

omit [Fintype α] in
theorem mem_kept (x) : times (stack ρ) x ∈ kept R α v c ρ := by simp [kept, times_times, r.stack_mul]

theorem dimIn_le {n : ℕ} (l : v ≤ n • u) {g h ε} (eq : g + c • intCastVector₂ v = h)
    (small : ∀ q : ℤ, |q| ≤ (S.width + 1) * (n * c) → W.homology u (g + q • intCastVector₂ u) ≤ ε ∧ W.homology u (h + q • intCastVector₂ u) ≤ ε) :
    dimIn v c ρ (W.sol u h) ≤ rankOn ρ (W.sol u g) + loss (Fin (S.width + 1)) (n * c) * ((S.width + 1) * card ι * ε) := by
  classical
  obtain ⟨w, k⟩ := exists_add_of_le l
  have fin (g) : (line u W u g).Finite := fun _ => (Transfer.solutionGradedModule W u).finite _
  have hom {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {f : Matrix ι κ Y.A} {d g h} {n : ℤ} (m : ∀ i k, f i k ∈ Y.deg (e.degree d))
      (k : g + d = h + n • intCastVector₂ u) : ((line u W u g).pi ι 0).Hom ((line u W u h).pi κ 0) n (times f) :=
    ⟨fun x => times_mem m x (by linear_combination (norm := module) k), fun j x => by
      rw [← pow_one (Axial.axis _ j), ← pow_one (Axial.axis ((line u W u h).pi κ 0) j), line_pow (Y := Y), line_pow (Y := Y)]; simp [times_times]⟩
  have d (g) (q : ℤ) : (line u W u g).defect q = W.homology u (g + q • intCastVector₂ u) := (GradedSubspaceAction.defect_axial ..).trans (Transfer.defect_eq_homology rfl _)
  let H (j : Fin (S.width + 1)) : Matrix ι (_ × ι) Y.A := (e.axes w).val j ^ c • (1 : Matrix (Fin (S.width + 1) × ι) (Fin (S.width + 1) × ι) Y.A).submatrix (j, ·) id
  have := Axial.near_le (A := all ι (W.sol u h) ⊓ kept R α v c ρ) (c := n * c) (ε := (S.width + 1) * card ι * ε) (fin g).pi (fin h).pi
    (hom (f := stack ρ) (fun _ => r.mem' _ _) (by simpa using eq)) (times <| H ·) (fun j => hom (d := c • intCastVector₂ w) (fun p q => ?_) ?_)
    (inf_le_left.trans_eq (by simp [Transfer.solutionGradedModule])) (fun j x m => ?_) fun q l => ?_
  · exact this.trans_eq (congrArg (fun U => rankOn ρ U + _) (congrArg (W.sol u) (by simp)))
  · change (e.axes w).val j ^ c * (if (j, p) = q then 1 else 0) ∈ Y.deg _
    split_ifs <;> simp [-nsmul_eq_mul, map_nsmul]; exact Y.pow_mem ((e.axes w).mem j) c
  · exact eq ▸ funext fun i => by have := congrFun k i; simp at this ⊢; zify at this; linear_combination -c * this
  · have : times (ρ j) x = _ := (Submodule.mem_iInf _).1 (m.elim (·.2) fun ⟨y, e⟩ => e ▸ r.mem_kept y) j
    rw [line_pow (Y := Y), times_times, show H j * stack ρ = ρ j * scalar ((e.axes w).val j ^ c) by ext; simp [H, stack, Matrix.mul_apply, Matrix.one_apply, mul_comm],
      ← times_times, this, times_times, pow_mul, ← axes_nsmul n, k, axes_add]
    simp [mul_pow, smul_smul, mul_comm]
  obtain ⟨a, b⟩ := small q (by simpa using l)
  have := Problem.homology_nonneg.trans a
  constructor <;> grw [Axial.defect_pi (fin _), add_zero, d]
  exacts [by grw [a]; simp, by grw [b]; gcongr; exact le_mul_of_one_le_left (by simp) (by simp)]

theorem comm (x : ι → Row R α S) (y : S.Ring) (m : x ∈ kept R α v c ρ) : ((Transfer.solutionGradedModule W u).act y).compLeft ι x ∈ kept R α v c ρ := by
  have : ((Transfer.solutionGradedModule W u).act y).compLeft ι = times (scalar ((toRing Y).symm y)) := LinearMap.ext fun x => by rw [times_scalar, AlgEquiv.apply_symm_apply]; rfl
  have k (f : Matrix ι ι Y.A) (y : Y.A) : times f (times (scalar y) x) = times (scalar y) (times f x) := by simp [times_times]
  exact this ▸ (Submodule.mem_iInf _).2 fun j => (k ..).trans ((congrArg _ ((Submodule.mem_iInf _).1 m j)).trans (k ..).symm)

variable (W u) in
def inside : GradedSubspaceAction (S.sections · |>.carrier) R (ι → Row R α S) where
  deg g := all ι (W.sol u g) ⊓ kept R α v c ρ
  act := RingHom.comp ⟨⟨⟨fun f : Module.End R (Row R α S) => f.compLeft ι, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩ (Transfer.solutionGradedModule W u).act
  act_mem a m := ⟨fun p t => (Transfer.solutionGradedModule W u).act_mem a (m.1 p t), r.comm _ _ m.2⟩
  finite _ := FinDim.ne_top

theorem defect_le {g ε} (small : ∀ q : ℤ, |q| ≤ (S.width + 2) * (c + 2) → defectFor v W u (g + q • intCastVector₂ v) ≤ ε) :
    (r.inside W u).defect (S.reduce <| S.axes Qbar v ·) (fun _ => intCastVector₂ v) g ≤ loss (Fin (S.width + 1)) (c + 1) * (2 ^ (S.width + 1) * ((S.width + 2) * (card ι * ε))) := by
  let P := (line v W u g).pi ι 0
  have fin : (line v W u g).Finite := fun _ => (Transfer.solutionGradedModule W u).finite _
  have := Axial.defect_retract (P := P) (Q := (r.inside W u).axial (u := intCastVector₂ v) (x := (S.reduce <| S.axes Qbar v ·))
    (fun j => GradedSubspaceAction.raises _ (((S.embedded Qbar).axes v).mem j)) g) (g := 0) (c := c)
    (ε := card ι * ε) fin.pi rfl (fun q => congrArg (fun q : ℤ => all ι (W.sol u (g + q • intCastVector₂ v)) ⊓ kept R α v c ρ) (add_zero q).symm) (fun _ x => r.comm x _) (times <| ρ ·)
    (fun j => ⟨fun x => times_mem (r.mem' j) x (by module), fun j x => by rw [← pow_one (P.axis j), line_pow (Y := Y)]; simp [times_times]⟩) (by simp [kept, times_times, r.eq])
    (fun j x m => by rw [line_pow (Y := Y)]; exact (Submodule.mem_iInf _).1 m j) fun q l => by
      grw [Axial.defect_pi fin, GradedSubspaceAction.defect_axial, zero_add, add_zero, ← small q (by simpa [add_assoc] using l)]
  rw [GradedSubspaceAction.defect_axial, zero_smul, add_zero] at this
  exact this.trans_eq (by simp only [Fintype.card_fin]; push_cast; ring)

theorem euler_le {g ε} (small : ∀ q : ℤ, |q| ≤ (S.width + 2) * (c + 2) → W.homology v (g + q • intCastVector₂ v) ≤ ε) (n : ℕ) :
    ∑ T : Finset (Fin (S.width + 1)), (-1) ^ (#T + n) * dimIn v c ρ (W.sol v (g + #T • intCastVector₂ v)) ≤
      loss (Fin (S.width + 1)) (c + 1) * (2 ^ (S.width + 1) * ((S.width + 2) * (card ι * ε))) := by
  classical
  let Q := (r.inside W v).axial (u := intCastVector₂ v) (x := (S.reduce <| S.axes Qbar v ·))
    (fun j => GradedSubspaceAction.raises _ (((S.embedded Qbar).axes v).mem j)) g
  have (j : ℤ) : FinDim R (Q.deg j) := inferInstanceAs (FinDim R ↥(all ι (W.sol ..) ⊓ _))
  refine le_of_eq_of_le (sum_congr rfl fun T _ => congrArg (fun g => _ * dimIn v c ρ (W.sol v g)) (by simp)) ((Class.euler_le Q 0 n).trans ?_)
  unfold Q; rw [GradedSubspaceAction.defect_axial, zero_smul, add_zero]
  exact r.defect_le fun q l => (Transfer.defect_eq_homology rfl _).trans_le (small q l)

abbrev link : Link (e.axes v) c (-c) 0 := ⟨.of (_ × ι), .of ι, stack ρ, fun j => Matrix.submatrix 1 (j, ·) id, fun p q => show _ ∈ Y.deg _ by simpa using! r.mem p.1 p.2 q,
  fun j p q => show (if (j, p) = q then 1 else 0) ∈ Y.deg _ by split_ifs <;> simp [Y.one_mem], fun j => by rw [← r.stack_mul, Matrix.mul_assoc]; congr 1; ext; simp [stack, Matrix.mul_apply, Matrix.one_apply]⟩

variable (R) in
omit r in
abbrev _root_.GaussianVarieties.Fibre.Generic.ordSpan (s : Set (ι → Y.A)) : ClassSpace Y R := Weil.ordSub R (.pi fun _ : ι => Y.O) (.span Y.A s)

theorem homog : (Mod.pi fun _ : ι => Y.O).Homog (.span Y.A (.range (stack ρ))) := Mod.homog_span _ (Set.forall_mem_range.2 fun _ => ⟨_, Mod.mem_pi.2 (r.mem _ _)⟩)

abbrev sheaf : Y.Mod := letI := r.homog; (Mod.pi fun _ : ι => Y.O).sub (.span Y.A (.range (stack ρ)))

set_option backward.isDefEq.respectTransparency false in
theorem presents : Y.Bundle r.sheaf ∧ ∃ x, r.link.cx.tail.Presents r.sheaf x := by
  let O : Y.Mod := .pi fun _ : ι => Y.O
  have m (p) : stack ρ p ∈ O.deg (c • e.unit v) := Mod.mem_pi.2 (r.mem _ _)
  have := O.homog_span (s := .range (stack ρ)) (Set.forall_mem_range.2 fun p => ⟨_, m p⟩)
  let B := O.sub (.span Y.A (.range (stack ρ)))
  let x (p) : B := ⟨_, Submodule.subset_span ⟨p, rfl⟩⟩
  have val (y) : (Fintype.linearCombination Y.A x y).1 = Matrix.vecMul y (stack ρ) := (Submodule.coe_sum ..).trans (Matrix.vecMul_eq_sum ..).symm
  have onto : Function.Surjective (Fintype.linearCombination Y.A x) := fun b =>
    ((Submodule.mem_span_range_iff_exists_fun _).1 b.2).imp fun _ h => Subtype.ext ((Submodule.coe_sum ..).trans h)
  have b : IsBundle (e.axes v) c (card ι) B := isBundle_of fun j => ⟨.of ι, (x ⟨j, ·⟩), fun i => (e.axes v).val j ^ c • (LinearMap.proj i ∘ₗ (O.incl _).hom), le_rfl,
    fun _ => m _, onto.forall.2 fun y => Subtype.ext <| by
      have := congr((e.axes v).val j ^ c • Matrix.vecMul y $(r.stack_mul j))
      rw [← Matrix.vecMul_vecMul, Matrix.vecMul_smul, ← val, Matrix.vecMul_eq_sum, smul_sum, smul_smul, ← pow_add, ← two_mul] at this
      exact (Submodule.coe_sum ..).trans ((sum_congr rfl fun _ _ => mul_smul ..).trans this)⟩
  have p : r.link.cx.tail.Presents B x := ⟨fun p => by simpa [Link.tw] using! m p, fun q => Subtype.ext ((val _).trans (congrFun (r.link.cx.d_d 0) q)), .of_surjective onto,
    (exactOn_congr (a := .id) (b := .id) (c := (O.incl _).hom) (.of_surjective Function.surjective_id) (.of_bijective Function.bijective_id) (.of_injective Subtype.val_injective)
      (by rfl) (LinearMap.ext fun y => (val y).symm)).2 ((r.link.split 1).exact 0 one_pos)⟩
  exact ⟨⟨inferInstance, b.flatOn⟩, x, p⟩

theorem ord_sheaf : ordSpan R (.range (stack ρ)) = .ord R r.sheaf := have := r.homog; Weil.ordSub_eq ..

theorem cl_syzygy_eq_ordSpan_mul {H : Y.Rep R} (h : H.IsSheaf) : (syz H r.link.cx 1).cl = ordSpan R (.range (stack ρ)) * H.cl := by
  rw [r.ord_sheaf, ← ClassSpace.times_eq_mul r.presents.1, ClassSpace.times_cl r.presents.1 h]
  exact (syzygy_zero_like_tensor H r.presents.2.choose_spec).cl

set_option backward.isDefEq.respectTransparency false in
theorem rankOn_eq {H : Y.Rep R} [Spaced H] {V : Submodule R (Row R α S)} {j} (k : Realises H V j) (h : H.IsSheaf) {g}
    (good : ∀ p ≤ 2 + Y.width, ∀ q : ℤ, -((S.width + 1) * c) ≤ q → H.Good (e.degree (g + c • intCastVector₂ v) + (q + Link.tw c (-c) 0 p) • e.unit v)) :
    rankOn ρ (Omega.rows S R α g ⊓ V) = ClassSpace.chi (ClassSpace.twist (e.degree (g + c • intCastVector₂ v)) 1 * ordSpan R (.range (stack ρ)) * H.cl) := by
  have G : (syz H r.link.cx 1).Good (e.degree (g + c • intCastVector₂ v)) := good_syzygy r.link.split h fun p l => by simpa only [zero_add] using! good p l 0 (neg_nonpos.2 (by positivity))
  have s := isSheaf_syzygy r.link.split h 1
  have z := dim_ker_toTerm H (p := 0) (g := e.degree (g + c • intCastVector₂ v)) (ε := 0) r.link.split fun p m q l => by
    rw [defect_of_good _ fun n => ?_, mul_zero]
    convert good p (by grind) (q + n) (by simp [abs_le] at l; omega) using 1
    change _ + _ • e.unit v + _ • e.unit v = _; module
  rw [mul_assoc, ← ClassSpace.twist_eq_mul, ← r.cl_syzygy_eq_ordSpan_mul h, ClassSpace.chi_twist_cl s, (Variety.Rep.Fine.of_good G inferInstance inferInstance).chi]
  refine .trans ?_ (realModuleDim_congr (.ofBijective _ (Rep.bijective_toCohomology_part G)))
  refine .trans ?_ (sub_eq_zero.1 ((dim_ker ..).symm.trans ((z.trans (by simp)).antisymm (dim_nonneg ..)))).symm
  rw [← lrank_step, ← rdim_map_level_eq_lrank]
  let J : term H r.link.cx 0 →ₗ[R] ι → Row R α S := ⟨⟨(j ∘ ·), fun _ _ => funext fun _ => j.map_add ..⟩, fun _ _ => funext fun _ => j.map_smul ..⟩
  have e' (m) : J ((step H r.link.cx 0).lin m) = times (stack ρ) (j ∘ m) := funext₂ fun q a => by
    have (y : Y.A) (m) : j (y • m) a = j m a * 1 ⊗ₜ toRing Y y := by obtain ⟨y, rfl⟩ := e.surjective y; simp [k.smul]
    exact (congrArg (j · a) (mulMat_apply (M := H) (stack ρ) m q)).trans (by simp [times_apply, this])
  refine .trans (realModuleDim_congr (.ofEq _ _ (le_antisymm ?_ ?_))) (realModuleDim_congr (Submodule.equivMapOfInjective J k.inj.comp_left _)).symm
  all_goals have d : e.degree (g + c • intCastVector₂ v) + Link.tw c (-c) 0 1 • (e.axes v).deg = e.degree g := by rw [map_add, map_nsmul]; simp [Link.tw]; exact add_neg_cancel_right ..
  · rintro _ ⟨x, m, rfl⟩
    choose y a b using fun p => (k.level g).ge (m p trivial)
    exact ⟨_, ⟨y, Mod.mem_pi.2 fun p => show y p ∈ H.deg _ from d.symm ▸ a p, rfl⟩, (e' y).trans (congrArg _ (funext b))⟩
  · rintro _ ⟨_, ⟨y, m, rfl⟩, rfl⟩
    exact ⟨_, fun p _ => (k.level g).le ⟨y p, d ▸ Mod.mem_pi.1 m p, rfl⟩, (e' y).symm⟩

end Retract
end GaussianVarieties.Fibre.Generic
