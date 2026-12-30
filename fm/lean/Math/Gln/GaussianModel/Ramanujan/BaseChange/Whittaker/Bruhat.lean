import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.Defs
import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.EquivariantDistributions
import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.TorusConjugation
import Gln.GaussianModel.Ramanujan.BaseChange.LocalHaarMeasure

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Matrix Filter Topology
variable {n k : ℕ}

namespace Whittaker
variable {K : Type}

theorem pivot_or [Field K] (M : Matrix (Fin n) (Fin k) K) (i : Fin n) :
    (∃ c, (M *ᵥ c) i ≠ 0 ∧ ∀ j, i < j → (M *ᵥ c) j = 0) ∨ ∃ ξ, ξ ᵥ* M = 0 ∧ ξ i ≠ 0 ∧ ∀ j < i, ξ j = 0 := or_iff_not_imp_left.2 fun h => by
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (mem_span_of_iInf_ker_le_ker
    (L := fun j => (if i < j then (1 : K) else 0) • dotProductBilin K K (M j)) (K := dotProductBilin K K (M i)) fun c m =>
      by_contra fun ne => h ⟨c, ne, fun j l => by simpa [l, mulVec] using (Submodule.mem_iInf _).1 m j⟩)
  refine ⟨(fun j => if i < j then c j else 0) - Pi.single i 1, funext fun l => ?_, by simp, fun j l => by simp [l.ne, l.not_gt]⟩
  have := congr($e (Pi.single l 1))
  simp only [LinearMap.sum_apply, LinearMap.smul_apply] at this
  rw [sub_vecMul, single_one_vecMul, Pi.sub_apply, Pi.zero_apply, sub_eq_zero, vecMul, dotProduct]
  simpa using this

theorem exists_stabiliser [Field K] {g : GL (Fin n) K} (h : ¬Regular (g.1.submatrix Fin.rev id)) (t : K) :
    ∃ j k u u', simple (entries (unipotent j u).1) = t ∧ unipotent j u * g * unipotent k u' = g := by
  classical
  simp only [Regular, not_forall, not_not] at h
  obtain ⟨k, l, h⟩ := h
  let J : Matrix (Fin n) (Fin k) K := submatrix 1 id (Fin.castLE l)
  let M : Matrix (Fin n) (Fin k) K := g.1 * J
  have hM : M = g.1.submatrix id (Fin.castLE l) := by ext; simp [M, J, Matrix.mul_apply, Matrix.one_apply]
  let P (i : Fin n) := ∃ c, (M *ᵥ c) i ≠ 0 ∧ ∀ j, i < j → (M *ᵥ c) j = 0
  obtain ⟨i, j, e, ⟨c, xi, xz⟩, q⟩ : ∃ i j : Fin n, i.1 + 1 = j ∧ P i ∧ ¬P j := by
    by_contra! next
    obtain ⟨c, ne, z⟩ := exists_mulVec_eq_zero_iff.2 h
    obtain ⟨i, ne, max⟩ := Set.exists_max_image {i | (M *ᵥ c) i ≠ 0} id (Set.toFinite _) (Function.ne_iff.1 fun z : M *ᵥ c = 0 => ne (funext fun i => by
      have := congr((g⁻¹.1 *ᵥ $z) (.castLE l i))
      rw [mulVec_mulVec, ← Matrix.mul_assoc, Units.inv_mul] at this
      simpa [J, mulVec, dotProduct, Matrix.one_apply] using this))
    have lt : i.1 + k < n := by_contra fun p => ne (by rw [hM, ← i.rev_rev]; exact congrFun z (i.rev.castLT (by simp; omega)))
    have all (j) (p : i.1 ≤ j) : ∀ q, P ⟨j, q⟩ := by
      induction j, p using Nat.le_induction with
      | base => exact fun _ => ⟨c, ne, fun j p => by_contra fun ne => (max j ne).not_gt p⟩
      | succ j _ ih => exact fun _ => next _ _ rfl (ih (by omega))
    obtain ⟨ξ, ne, z⟩ := exists_vecMul_eq_zero_iff.2 h
    obtain ⟨j, ne, min⟩ := Set.exists_max_image {i | ξ i ≠ 0} id (Set.toFinite _) (Function.ne_iff.1 ne)
    obtain ⟨c, p, q⟩ : P (j.castLE l).rev := all _ (by simp; omega) _
    have := congr($z ⬝ᵥ c)
    rw [hM] at p q
    rw [← dotProduct_mulVec, zero_dotProduct, dotProduct, Finset.sum_eq_single_of_mem j (by simp)] at this
    exacts [mul_ne_zero ne p this, fun b _ h => mul_eq_zero_of_ne_zero_imp_eq_zero fun m => q (b.castLE l).rev (Fin.rev_lt_rev.2 ((min b m).lt_of_ne h))]
  obtain ⟨ξ, z, ξj, ξz⟩ := (pivot_or M j).resolve_left q
  have uni {r : ℕ} {x ξ : Fin n → K} (p : ∀ i : Fin n, r ≤ i → x i = 0) (q : ∀ i : Fin n, i < r → ξ i = 0) : (unipotent r (vecMulVec x ξ)).1 = 1 + vecMulVec x ξ := by
    ext a b; refine (unipotent_apply ..).trans ?_; simp only [Matrix.add_apply, Matrix.one_apply, vecMulVec_apply]; grind
  let η := (t / ((M *ᵥ c) i * ξ j)) • ξ
  let u := vecMulVec (J *ᵥ c) (η ᵥ* g.1)
  have : unipotent j (vecMulVec (M *ᵥ c) η) * g = g * unipotent k u := Units.ext <| by
    rw [Units.val_mul, Units.val_mul, uni (fun a p => xz a (by omega)) fun a p => by simp [η, ξz a p], uni]
    · simp [add_mul, mul_add, vecMulVec_mul, mul_vecMulVec, M]
    · intro a p
      rw [mulVec, dotProduct]
      exact Finset.sum_eq_zero fun b _ => by simp [J, Matrix.one_apply]; grind
    · intro a p
      rw [hM] at z
      rw [smul_vecMul]
      exact mul_eq_zero_of_right _ (congrFun z ⟨a, p⟩)
  refine ⟨j, k, vecMulVec (M *ᵥ c) η, -u, by simp [simple_unipotent e, vecMulVec_apply, η, field], ?_⟩
  rw [this, mul_assoc, ← unipotent_add, add_neg_cancel, unipotent_zero, mul_one]

theorem bruhat [NormedField K] [ProperSpace K] [IsUltrametricDist K] {ψ : K → ℂ} (c : IsLocallyConstant ψ) {t} (ne : ψ t ≠ 1)
    {I : Submodule ℂ (GL (Fin n) K → ℂ)} (move : ∀ y z f, IsStep f → (fun x => f (upper y * x * upper z)) - ψ (simple y) • f ∈ I)
    (cell : Good I {x | Regular (x.1.submatrix Fin.rev id)}) {f} (s : IsStep f) : f ∈ I := by
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) K) := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → K))
  have : TotallyDisconnectedSpace (Matrix (Fin n) (Fin n) K) := inferInstanceAs (TotallyDisconnectedSpace (Fin n → Fin n → K))
  have : TotallyDisconnectedSpace (GL (Fin n) K) :=
    ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  let χ (k : ℕ × ℕ × ℕ) (a : (Fin n → Fin n → K) × (Fin n → Fin n → K)) := ψ (simple (entries (unipotent k.1 a.1).1))
  refine mem_of_step (χ := χ) (C := fun k => Metric.closedBall 0 k.2.2 ∩ {a | χ k a ≠ 1}) (fun k a x => unipotent k.1 a.1 * x * unipotent k.2.1 a.2) (by simp)
    (fun k a b x => by simp only [Prod.fst_add, Prod.snd_add, add_comm a.2, unipotent_add, mul_assoc]) (fun k => by unfold Function.uncurry; fun_prop)
    (fun k a f s => by simpa only [upper_unipotent] using move (entries (unipotent k.1 a.1).1) (entries (unipotent k.2.1 a.2).1) f s)
    (fun k => (isCompact_closedBall ..).inter_right (IsOpen.isClosed_compl (s := χ k ⁻¹' {1}) (c.comp_continuous (by fun_prop) _))) (fun _ _ m => m.2) ?_ cell
    (fun x h => ?_) s
  · convert isOpen_iInter_of_finite fun k : Fin (n + 1) => isOpen_ne_fun (f := fun x : GL (Fin n) K =>
      ((x.1.submatrix Fin.rev id).submatrix (Fin.castLE k.is_le) (Fin.castLE k.is_le)).det) (g := 0) (by fun_prop) continuous_const
    ext; simp [Regular, Fin.forall_iff]
  · obtain ⟨j, k, u, u', rfl, e⟩ := exists_stabiliser h t
    exact ⟨(j, k, ⌈‖(u, u')‖⌉₊), (u, u'), ⟨mem_closedBall_zero_iff.2 (Nat.le_ceil _), ne⟩, e⟩

end Whittaker

open Whittaker RamanujanBound.Cusp.Bounded
variable {E : Type} [Field E] [NumberField E] {v : Place E} {ψ : AddChar (Loc v) ℂ}

variable (n) in
theorem exists_deep (s : SelfDual ψ) : ∃ ε > 0, ∀ B, IsSingular ψ B → ∀ t, Deep ε t →
    B (fun x => (maximalCompact n v : Set (GL (Fin n) (Loc v))).indicator 1 (x * Lat.torus t)) = 0 := by
  have st {f : GL (Fin n) (Loc v) → ℂ} (s : IsStep f) (g) : IsStep fun x => f (x * g) := step_comp s (.mulRight g)
  let I : Submodule ℂ (GL (Fin n) (Loc v) → ℂ) :=
    { carrier := {f | IsStep f ∧ ∀ᶠ ε in 𝓝 0, ∀ B, IsSingular ψ B → ∀ t, Deep ε t → B (fun x => f (x * Lat.torus t)) = 0}
      add_mem' p q := ⟨(steps _).add_mem p.1 q.1, (p.2.and q.2).mono fun ε h B b t d =>
        (b.add (st p.1 _) (st q.1 _)).trans (by rw [h.1 B b t d, h.2 B b t d, add_zero])⟩
      zero_mem' := ⟨(steps _).zero_mem, .of_forall fun _ B b _ _ => b.cell (steps _).zero_mem fun _ h => (h rfl).elim⟩
      smul_mem' z _ p := ⟨(steps _).smul_mem z p.1, p.2.mono fun ε h B b t d => (b.smul z (st p.1 _)).trans (by rw [h B b t d, mul_zero])⟩ }
  obtain ⟨t, ne⟩ : ∃ t, ψ t ≠ 1 := not_forall.1 fun h => ((s (algebraMap E _ (uniformiser v))⁻¹).1 fun _ _ => h _).not_gt
    (by rw [norm_inv, norm_uniformiser, inv_inv]; exact one_lt_pnorm' v)
  refine (bruhat (I := I) s.constant ne (fun y z f p => ?_) (fun f p c => ⟨p, .of_forall fun _ B b t _ => b.cell (st p _) fun x h k l z => c h k l ?_⟩)
    ⟨step_indicator .one ⟨isCompact_maximalCompact.isClosed, isOpen_maximalCompact⟩,
      .intro isCompact_maximalCompact fun _ m => Set.indicator_of_notMem m _⟩).2.exists_gt
  · have l {f : GL (Fin n) (Loc v) → ℂ} (s : IsStep f) : IsStep fun x => f (upper y * x) := step_comp s (.mulLeft (upper y))
    refine ⟨(steps _).sub_mem (l (st p _)) ((steps _).smul_mem _ p), ?_⟩
    filter_upwards [eventually_all.2 fun p => ((continuous_mul_const ‖z p‖).tendsto' 0 0 (zero_mul _)).eventually_le_const one_pos] with ε h B b t d
    have := b.add (st (l (st p (upper z))) (Lat.torus t)) ((steps _).smul_mem (-ψ (simple y)) (st p (Lat.torus t)))
    refine (congrArg B (funext fun x => ?_)).trans (this.trans ?_)
    · simp [sub_eq_add_neg]
    simp only [mul_assoc, torus_upper]
    have := b.right (fun p => t p.1.1 / t p.1.2 * z p) (l (st p (Lat.torus t)))
    rw [b.left y (st p _), simple, s.eq_one (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun p _ => .trans ?_ (h p))] at this
    · simp only [mul_assoc] at this
      rw [this, b.smul _ (st p _)]; ring
    · rw [norm_mul, norm_div]; gcongr; exact (div_le_iff₀ (t _).norm_pos).2 (d _ _ p.2)
  · rw [← zero_mul (diagonal fun i => (t (.castLE l i)).1).det, ← z, ← det_mul]
    congr 1; ext : 1; simp [Lat.torus_val]

end RamanujanBound.Change
