import Gln.GaussianModel.Varieties.WeilCohomology.HodgeHyperplaneClass
import Gln.GaussianModel.Varieties.WeilCohomology.Grading

noncomputable section
namespace GaussianVarieties.Weil
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Function Super RamanujanBound GaussianVarieties.Statement
open CategoryTheory.CartesianMonoidalCategory (fst snd)

variable {F R Z : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] {γ : Germs F R} [Group Z] [TopologicalSpace Z]

variable (γ) in
structure Acts (t : Z →* ℝ) (σ : Z →* Qbar ≃+* Qbar) (φ : Z → F →ₒ[Qbar] F) : Prop where
  symm (z) : γ.IsSymmetry (σ z) (t z) (φ z)
  const (z x) : φ z (γ.const x) = γ.const x
  one (x) : φ 1 x = x
  mul (y z x) : φ (y * z) x = φ y (φ z x)
  central : ∃ z, 1 < t z ∧ ∀ y, Commute z y
  modulus : Continuous t
  points (x) : IsLocallyConstant (σ · x)
  tendsto (x) : Tendsto (φ · x) (𝓝 1) (𝓝 x)
  giant : HyperplaneClassStatement γ

namespace Acts
variable [IsHard (lin F)] [AlgClosed F] [γ.HasModels] {t : Z →* ℝ} {σ : Z →* Qbar ≃+* Qbar} {φ : Z → F →ₒ[Qbar] F} (A : Acts γ t σ φ) {W : Obj} {X Y P : Factor} {w : ℝ}

theorem move_one (x : Λ W.var γ) : move (A.symm 1) x = x := by
  induction x using cycle_induction with
  | cl α V c => rw [move_cl _ c, map_one, map_one, funext A.one]; exact congrArg _ (move_id V)
  | _ => simp_all

theorem move_mul (y z) (x : Λ W.var γ) : move (A.symm y) (move (A.symm z) x) = move (A.symm (y * z)) x := by
  induction x using cycle_induction with
  | cl α V c => rw [move_cl _ c, move_cl _ c, move_cl _ ((A.symm z).isCycle c), move_move, map_mul, map_mul, funext (A.mul y z)]; rfl
  | _ => simp_all

def act : Z →* (super γ).H W →ₐ[ℂ] (super γ).H W where
  toFun z := (symmetry (A.symm z) (A.const z)).onH
  map_one' := AlgHom.ext fun _ => Symmetry.onH_id _ _ fun W x => by
    obtain ⟨a, b, rfl⟩ := (scaledCurve γ).exists_real x
    have (x : (scaled γ).A W) : Weil.act (A.symm 1) x = x := A.move_one x
    rw [symmetry_act, map_add, map_smul, complexifiedAct_real, complexifiedAct_real, this, this]
  map_mul' y z := AlgHom.ext fun _ => .symm <| Symmetry.onH_onH _ _ fun W x => by
    obtain ⟨a, b, rfl⟩ := (scaledCurve γ).exists_real x
    simp [show ∀ x : (scaled γ).A W, Weil.act (A.symm y) (Weil.act (A.symm z) x) = Weil.act (A.symm (y * z)) x from A.move_mul y z]

@[simp] theorem act_toH (z) (x : Λ W.var γ) : A.act z (toH γ x) = toH γ (move (A.symm z) x) := onH_toH ..

theorem move_ω (z) : move (A.symm z) (ω γ X) = t z • ω γ X :=
  Weil.move_ω X _ (A.const z) fun x => ⟨_, (A.move_mul z z⁻¹ x).trans (by rw [mul_inv_cancel, A.move_one])⟩

theorem act_ω (z) : A.act z (toH γ (ω γ X)) = (t z : ℂ) • toH γ (ω γ X) := by rw [act_toH, A.move_ω, map_smul, Complex.coe_smul]

variable (X)

theorem dilates (z) : (A.giant.hodge X).polar.IsSimilitude₂ (A.act z).toLinearMap (t z) := Hodge.dilates _ (A.symm z).pos
  ((complexifiedAct_real ..).trans ((congrArg _ (A.move_ω z)).trans (map_smul (scaledCurve γ).real (t z) _))) (by simp)

def flow : Flow ((super γ).H (obj X)) := (A.giant.hodge X).flow A.central.choose_spec.1 (A.dilates X _)

theorem moves (z) : (A.flow X).Moves (A.act z).toLinearMap (t z) := ⟨A.dilates X z, AlgHom.congr_fun ((A.central.choose_spec.2 z).map A.act)⟩

@[simp] theorem flow_d : (A.flow X).d = X.d := rfl
@[simp] theorem flow_pow (n : ℕ) (x) : ((A.flow X).ω ^ n) x = toH γ (ω γ X) ^ n * x := (A.giant.hodge X).polar_pow n

theorem one_mem : 1 ∈ (A.flow X).deg 0 := Hodge.one_mem _ A.central.choose_spec.1 (A.dilates X _)

variable {X}

theorem pull_mem (f : Morphism X Y) {y} : y ∈ (A.flow Y).deg w → pull γ f y ∈ (A.flow X).deg w := Flow.map_mem _ _ (pull γ f).toLinearMap rfl (onH_pull _ _ f)

theorem par_eq {j : ℕ} {x} : x ∈ (A.flow X).deg j → x.par = (-1 : ℂ) ^ j • x := Hodge.par_eq _ A.central.choose_spec.1 (A.dilates X _)
theorem conj_mem {x} : x ∈ (A.flow X).deg w → x.conj ∈ (A.flow X).deg w := Hodge.conj_mem _ A.central.choose_spec.1 (A.dilates X _)

theorem mul_mem {v x y} : x ∈ (A.flow X).deg v → y ∈ (A.flow X).deg w → x * y ∈ (A.flow X).deg (v + w) := Hodge.mul_mem _ A.central.choose_spec.1 (A.dilates X _)

theorem act_mem (z) {x} : x ∈ (A.flow X).deg w → A.act z x ∈ (A.flow X).deg w := Flow.map_mem (A.flow X) _ (A.act z).toLinearMap rfl (A.moves X z).comm

theorem act_conj (z) (x : (super γ).H W) : A.act z x.par.conj = (A.act z x).par.conj := (Symmetry.onH_conj ..).trans (congrArg H.conj (Symmetry.onH_par ..))
theorem chi_act (z) (x : (super γ).H (obj X)) : (A.act z x).chi = t z ^ X.d * x.chi := (Symmetry.chi_onH _ x).trans (by simp)

theorem unitary (X : Factor) (j : ℕ) : ∃ (n : ℕ) (e : (super γ).H (obj X) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n)),
    ∀ z, ∀ x ∈ (A.flow X).deg j, ‖e (A.act z x)‖ ^ 2 = t z ^ j * ‖e x‖ ^ 2 :=
  have ⟨n, e, h⟩ := (A.flow X).euclidean j; ⟨n, e, fun z x m => by rw [← h _ _ (A.moves X z) x m, AlgHom.toLinearMap_apply]⟩

theorem par_mem {x} : x ∈ (A.flow X).deg w → x.par ∈ (A.flow X).deg w := Flow.map_mem _ _ H.par.toLinearMap rfl (Symmetry.onH_par _)

omit [IsHard (lin F)] [AlgClosed F] [γ.HasModels] in
theorem pull_inverse {f : Morphism X Y} {g : Morphism Y X} (h : LeftInverse g f) : LeftInverse (pull γ f) (pull γ g) := fun _ =>
  (pull_comp γ f g (ident X) (h · |>.symm) _).symm.trans (pull_ident ..)

include A in
theorem chi_iso {f : Morphism X Y} {g : Morphism Y X} (l : LeftInverse g f) (r : LeftInverse f g) (y) : (pull γ f y).chi = y.chi := by
  have le {X Y} (f : Morphism X Y) (i : Injective (pull γ f)) [Nontrivial ((super γ).H (obj Y))] : Y.d ≤ X.d := not_lt.1 fun h =>
    have m := A.one_mem Y
    one_ne_zero ((A.flow Y).injective m ((map_eq_zero_iff _ i).1 (((A.flow X).deg_eq_bot (by simpa)).le (A.pull_mem f ((A.flow Y).pow_mem m Y.d rfl)))) (by simp))
  obtain _ | _ := subsingleton_or_nontrivial ((super γ).H (obj Y))
  · simp [Subsingleton.elim y 0]
  have := (pull_inverse (γ := γ) r).injective.nontrivial
  exact chi_pull γ f g l r ((le g (pull_inverse l).injective).antisymm (le f (pull_inverse r).injective)) y

include A in
theorem kunneth (p : Morphism P X) (q : Morphism P Y) (h : IsProduct p q) :
    Bijective (LinearMap.mul' ℂ _ ∘ₗ TensorProduct.map (pull γ p).toLinearMap (pull γ q).toLinearMap) ∧ ∀ x y, (pull γ p x * pull γ q y).chi = x.chi * y.chi := by
  obtain ⟨⟨f, a, -⟩, g, b, -⟩ := And.intro (h _ (left X Y) (right X Y)) (isProduct_segre X Y _ p q)
  have l : LeftInverse g f := fun x => congr(($((isProduct_segre X Y _ (left X Y) (right X Y)).unique (y₁ := comp g f) (y₂ := ident _) (by simp [comp, a, b]) (by simp [ident]))).toFun x)
  have r : LeftInverse f g := fun x => congr(($((h _ p q).unique (y₁ := comp f g) (y₂ := ident _) (by simp [comp, a, b]) (by simp [ident]))).toFun x)
  have e (x y) : H.pull (seg X Y) (pull γ f (pull γ p x * pull γ q y)) = H.box (x ⊗ₜ y) := by
    rw [map_mul, map_mul, ← pull_comp γ f p _ (a · |>.1.symm), ← pull_comp γ f q _ (a · |>.2.symm), seg_left, seg_right]; rfl
  refine ⟨(((segEquiv γ X Y).bijective.comp ⟨(pull_inverse r).injective, (pull_inverse l).surjective⟩).of_comp_iff' _).1 ?_, fun x y => ?_⟩
  · convert H.box_bijective (T := super γ) (X := obj X) (Y := obj Y) using 1
    exact congrArg DFunLike.coe (TensorProduct.ext' (g := (H.pull (seg X Y)).toLinearMap ∘ₗ (pull γ f).toLinearMap ∘ₗ LinearMap.mul' ℂ _ ∘ₗ
      TensorProduct.map (pull γ p).toLinearMap (pull γ q).toLinearMap) e)
  · rw [← A.chi_iso l r, ← (same_seg X Y).chi γ (by simp [Obj.dim_tensor]), e, H.chi_box]

theorem tendsto_move (x : Λ W.var γ) : Tendsto (fun z => move (A.symm z) x) (𝓝 1) (𝓝 x) := by
  induction x using cycle_induction with
  | zero => simp
  | add _ _ a b => simpa using a.add b
  | smul c _ a => simpa using a.const_smul c
  | cl α V c =>
  refine (Module.finBasis ℝ _).equivFunL.toHomeomorph.isInducing.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun i => tendsto_iff_dist_tendsto_zero.2 ?_)
  obtain ⟨a, reg⟩ := eventually_atTop.1 c
  obtain ⟨b, high⟩ := eventually_atTop.1 ((γ.defect_move one_half_pos 2 a).and (c.and ((eventually_ge_atTop 1).and (eventually_ge_atTop (a + 1)))))
  obtain ⟨grid, C, l, h⟩ := exists_cl_sub (α := α) γ ((Module.finBasis ℝ (Λ W.var γ)).coord i) b
  have one := A.modulus.tendsto' 1 1 (map_one t)
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ((one.eventually (Icc_mem_nhds one_half_lt_one one_lt_two)).mono fun z m =>
    (dist_comm ..).trans_le (le_of_eq_of_le (by rw [← move_cl (A.symm z) c]; rfl) (h V (V.move (σ z) (t z) (φ z)) fun d l => ⟨(high d l).2.1, ?_⟩))) ?_
  · obtain ⟨g, C, l, e⟩ := (high d l).1 _ _ _ (A.symm z) m
    exact γ.defect_nonneg.antisymm' ((e α V).trans (by rw [Finset.sum_eq_zero fun b m => reg b (l b m), mul_zero]))
  convert (tendsto_finsetSum grid fun d m => tendsto_dim_move A.symm (fun x => by simpa using (A.points x).eventually_eq 1) one A.tendsto V
    (fun j => one_pos.trans_le ((high d (l d m)).2.2.1 j)) ?_).const_mul C
  · simp
  have u (j) : ContinuousAt (fun t => d j / W.S.units t j) 1 := by unfold Blocks.units; split_ifs <;> fun_prop (disch := simp)
  refine ContinuousAt.congr (f := (fun d => Λ.chi (Λ.line _ γ d * γ.cl W.var V)) ∘ fun t j => if W.S.moving j then d j / W.S.units t j else ⌈d j / W.S.units t j⌉)
    (.comp (Continuous.continuousAt (by unfold Λ.line; fun_prop)) (continuousAt_pi.2 fun j => by split_ifs with e; exacts [u j, by simp [Blocks.units, e, continuousAt_const]])) ?_
  filter_upwards [eventually_all.2 fun j => (u j).tendsto.eventually_const_le (u := a j) (by simpa [Blocks.units] using (lt_add_one (a j)).trans_le ((high d (l d m)).2.2.2 j))] with e l
  exact (γ.dim_eq_chi _ fun b k => reg b (le_trans l k)).symm

theorem continuous [IsTopologicalGroup Z] (x : (super γ).H W) (ℓ : _ →ₗ[ℂ] ℂ) : Continuous fun z => ℓ (A.act z x) := by
  have real {W : Obj} (x : Λ W.var γ) : Continuous fun z => move (A.symm z) x := continuous_iff_continuousAt.2 fun z =>
    ((A.tendsto_move _).comp ((continuous_mul_const z⁻¹).tendsto' z 1 (by simp))).congr fun y => (A.move_mul ..).trans (by rw [inv_mul_cancel_right])
  have even {W} (x : (super γ).A W) (ℓ : _ →ₗ[ℂ] ℂ) : Continuous fun z => ℓ (A.act z (.of x)) := by
    obtain ⟨a, b, e⟩ := exists_toH γ (.of x)
    have c (a) := (ℓ.restrictScalars ℝ ∘ₗ (toH γ).toLinearMap).continuous_of_finiteDimensional.comp (real a)
    exact ((c a).add ((c b).const_smul Complex.I)).congr (by simp [show H.of x = _ from e])
  refine ((even x.even ℓ).add (even (H.odd (fst W E) false (snd ..) x) (ℓ ∘ₗ H.int ∘ₗ .mulRight ℂ (H.pull (snd ..) (.spinor true))))).congr fun z => ?_
  rw [← (A.act z x).expand]; simp [act, Symmetry.odd_onH]

end Acts
end GaussianVarieties.Weil
