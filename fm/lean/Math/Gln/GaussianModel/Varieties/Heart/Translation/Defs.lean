import Gln.GaussianModel.Varieties.Heart.Translation.FormalFlow
import Gln.GaussianModel.Varieties.Jets.TaylorCoefficients
import Gln.GaussianModel.Varieties.Jets.FinitelyManyPoints

noncomputable section
namespace GaussianVarieties.Heart
open RamanujanBound RamanujanBound.Variety Jets Finset Submodule Matrix
variable {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {N : Type} [Fintype N] [DecidableEq N]

structure Moves (ht : N → ℕ) (τ : X.A →ₐ[Qbar] Matrix N N X.A) : Prop where
  mem {g : X.G} {a : X.A} : a ∈ X.deg g → ∀ i j, τ a i j ∈ X.deg (g + ht j • e.step - ht i • e.step)
  diag (a : X.A) {i j : N} : ht j ≤ ht i → τ a i j = if i = j then a else 0

def shear {A : Type} [Ring A] (τ : A → Matrix N N A) (v : N → A) : N → A := ∑ i, τ (v i) i

variable (V : Fields e) (t : S.ι → ℕ)

def Fields.basic (s : ℕ) (α : Multi S) : X.A := V.x ^ (s - order α) * power V.y α

theorem Fields.basic_mem {s α} (l : order α ≤ s) : V.basic s α ∈ X.deg (s • e.step) :=
  X.O.smul_mem' (SetLike.pow_mem_graded _ V.x_mem) (SetLike.prod_pow_mem_graded _ _ _ _ fun k _ => V.y_mem k) (by rw [← sum_smul, ← add_smul]; exact congrArg (· • _) (Nat.sub_add_cancel l))

abbrev Fields.ht (α : boundedMultiIndices t) : ℕ := V.γ * order α.1

def reach : ℕ := ∑ i, (t i - 1)

def Generate (o : boundedMultiIndices t) (τ θ : X.A →ₐ[Qbar] Matrix (boundedMultiIndices t) (boundedMultiIndices t) X.A) : Prop := ∀ {s n}, reach t ≤ s → s ≤ n → ∀ {g z}, (∀ j, z j ∈ X.deg (g + V.ht t j • e.step)) →
  ∃ c : boundedMultiIndices t → X.A, (∀ α, c α ∈ X.deg (g + n • (V.γ + 2) • e.step - s • e.step)) ∧ ∑ α, (τ (c α) * θ (V.basic s α)) o = V.F ^ n • z

structure Move where
  o : boundedMultiIndices t
  ht_o : V.ht t o = 0
  (τ θ : X.A →ₐ[Qbar] Matrix (boundedMultiIndices t) (boundedMultiIndices t) X.A)
  moves : Moves (V.ht t) τ
  moves' : Moves (V.ht t) θ
  inv (v : boundedMultiIndices t → X.A) : shear τ (shear θ v) = v ∧ shear θ (shear τ v) = v
  unit (n : ℕ) : ∃ U, θ (V.F ^ n) = V.F ^ n • U ∧ (∀ a, Commute U (θ a)) ∧ ∀ i j, U i j ∈ X.deg (V.ht t j • e.step - V.ht t i • e.step)
  thin : Generate V t o (Algebra.ofId X.A _ |>.restrictScalars Qbar) θ
  total : Generate V t o θ (Algebra.ofId X.A _ |>.restrictScalars Qbar)
  onto : Generate V t o τ (Algebra.ofId X.A _ |>.restrictScalars Qbar)
  ball {q n f} : f ∈ ball X q (n + (t - 1)) → ∀ i j, τ f i j ∈ ball X q n
  op (j) : ∃ D : FirstVariableOperator X, D.Kills (e.thick t) ∧ ∀ a, D.hom ((X.fst X).ring a) = τ a o j

variable {V t}

namespace Jet
variable (J : Jet V t) {c c' : Qbar} {τ θ : J.B →ₐ[Qbar] J.B} {o : boundedMultiIndices t}

theorem exists_matrix : ∃ M : J.B →ₐ[X.A] Matrix (boundedMultiIndices t) (boundedMultiIndices t) X.A, ∀ z i, M z i = J.basis.repr (z * J.basis i) := by
  obtain ⟨L, h⟩ : ∃ L : J.B →ₐ[X.A] Matrix (boundedMultiIndices t) (boundedMultiIndices t) X.A, ∀ z i j, L z i j = J.basis.repr (z * J.basis j) i := ⟨_, Algebra.leftMulMatrix_eq_repr_mul J.basis⟩
  exact ⟨⟨⟨⟨⟨fun z => (L z)ᵀ, by simp⟩, fun x y => by rw [mul_comm x]; simp⟩, by simp, by simp⟩, by simp [algebraMap_eq_diagonal]⟩, fun _ _ => funext fun _ => h ..⟩

def M := J.exists_matrix.choose

theorem val : ∀ z i, J.M z i = J.basis.repr (z * J.basis i) := J.exists_matrix.choose_spec

def hom (τ : J.B →ₐ[Qbar] J.B) := (J.M.restrictScalars Qbar).comp (τ.comp (IsScalarTower.toAlgHom Qbar X.A _))

variable {J}

theorem first (h : o.1 = 0) (z) : J.M z o = J.basis.repr z := by simp [val, J.basis_eq, h]

theorem entry_mem {g z} (h : z ∈ J.fil g 0) (i j) : J.M z i j ∈ X.deg (g + V.ht t j • e.step - V.ht t i • e.step) := by
  rw [val, J.basis_eq, add_sub_right_comm]; exact mem_fil.1 (mul_mem h (J.power_mem _)) j

theorem moves (f : Flow J.δ c τ) : Moves (V.ht t) (J.hom τ) := by
  have high {g a} (h : a ∈ X.deg g) := f.sub _ (fun _ m => Jet.fil_mono (Jet.δ_mem m)) (Jet.δ_mem (J.form_mem h))
  refine ⟨fun h => entry_mem ((Submodule.sub_mem_iff_left _ (J.form_mem h)).1 (Jet.fil_mono (high h))), fun a i j l => ?_⟩
  replace l := Nat.le_of_mul_le_mul_left l V.pos
  induction a using DirectSum.Decomposition.inductionOn X.deg with
  | zero => simp
  | add _ _ p q => simp [p, q, ite_add_ite]
  | homogeneous a =>
    have := span_map ((entryLinearMap X.A _ i j ∘ₗ J.M.toLinearMap).restrictScalars Qbar) (high a.2) (P := ⊥) <| by
      rintro _ ⟨α, _, a, -, rfl⟩
      suffices J.basis.repr (power J.h (α + i)) j = 0 by simp [val, J.basis_eq, ← power_add, this]
      by_cases k : α + i ∈ boundedMultiIndices t
      · rw [← J.basis_eq ⟨_, k⟩, J.basis.repr_self]; exact Finsupp.single_eq_of_ne (by rintro rfl; simp at l; omega)
      · simp [J.zero k]
    simpa [hom, sub_eq_zero, algebraMap_matrix_apply] using this

theorem shear_eq (f : Flow J.δ c τ) (z) : shear (J.hom τ) (J.basis.equivFun z) = J.basis.equivFun (τ z) := by
  conv_rhs => rw [← J.basis.sum_repr z]
  rw [map_sum, map_sum]
  exact sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_mul, f.fix (z := J.basis i) (J.basis_eq i ▸ J.δ_power _)]; exact val ..

theorem generates (fixed : ∀ i, ¬ S.moving i → t i = 1) (zero : o.1 = 0) (f : Flow J.δ c τ) (f' : Flow J.δ c' θ) (ne : c' ≠ c) :
    Generate V t o (J.hom τ) (J.hom θ) := fun {s n} big le g z h => by
  obtain ⟨z, rfl⟩ := J.basis.equivFun.surjective z
  suffices ∃ c : boundedMultiIndices t → X.A, (∀ α, c α ∈ X.deg (g + n • (V.γ + 2) • e.step - s • e.step)) ∧ ∑ α, τ (algebraMap _ _ (c α)) * θ (algebraMap _ _ (V.basic s α)) = V.F ^ n • z by
    refine this.imp fun c => .imp_right fun w => ?_
    rw [← map_smul, ← w, map_sum]
    exact sum_congr rfl fun _ _ => (congrFun (map_mul J.M _ _) o).symm.trans (first zero _)
  refine span_induction ?_ ⟨0, by simp⟩ (fun _ _ _ _ ⟨c, p, v⟩ ⟨d, q, w⟩ => ⟨c + d, fun α => add_mem (p α) (q α), by simp [add_mul, sum_add_distrib, ← v, ← w]⟩)
    (fun a _ _ ⟨c, p, w⟩ => ⟨a • c, fun α => Submodule.smul_mem _ _ (p α), by simp [← w, smul_sum, Algebra.algebraMap_eq_smul_one]⟩) (generate fixed f f' ne big le (mem_fil.2 h))
  rintro _ ⟨a, m, α, k, rfl⟩
  exact ⟨Pi.single ⟨α, k⟩ a, fun β => by rw [Pi.single_apply]; split <;> simp [m], by rw [sum_eq_single ⟨α, k⟩] <;> simp +contextual [Fields.basic]⟩

theorem mem_ball (f : Flow J.δ c τ) {q n a} (h : a ∈ ball X q (n + (t - 1))) (i j) : J.hom τ a i j ∈ ball X q n := by
  choose H nil near using exists_nil f
  have : ball X q (n + (t - 1)) ≤ ((ball X q n).map (algebraMap _ J.B)).comap (τ.toRingHom.comp (algebraMap _ _)) := iSup_le fun i => by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    have : (pointIdeal X i (q i)).map (τ.toRingHom.comp (algebraMap _ _)) ≤ (pointIdeal X i (q i)).map (algebraMap _ J.B) + H i :=
      Ideal.map_le_iff_le_comap.2 <| Ideal.map_le_iff_le_comap.2 fun p m =>
        Submodule.mem_sup.2 ⟨_, Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ m), _, near i p, add_sub_cancel ..⟩
    refine (Ideal.pow_right_mono this _).trans ?_
    rw [add_pow, Ideal.sum_eq_sup]
    refine Finset.sup_le fun k _ => Ideal.mul_le_inf.trans (inf_le_of_left_le (Ideal.mul_le_inf.trans ((le_or_gt (n i) k).elim (fun l => inf_le_of_left_le ?_) fun l => ?_)))
    · exact (Ideal.map_pow ..).ge.trans (Ideal.map_mono (le_iSup_of_le i (Ideal.pow_le_pow_right l)))
    · exact inf_le_of_right_le ((Ideal.pow_le_pow_right (by simp; omega)).trans ((nil i).trans_le bot_le))
  have k := Ideal.mul_mem_right (J.basis i) _ (Ideal.mem_comap.1 (this h))
  rw [← restrictScalars_mem X.A, ← Ideal.smul_top_eq_map] at k
  change J.M _ i j ∈ _
  rw [val]
  exact (smul_le (P := comap (J.basis.coord j) (ball X q n)) |>.2 (fun a m z _ => by rw [mem_comap, map_smul]; exact Ideal.mul_mem_right _ _ m) k)

theorem exists_op (zero : o.1 = 0) (f : Flow J.δ c τ) (j) : ∃ D : FirstVariableOperator X, D.Kills (e.thick t) ∧ ∀ a, D.hom ((X.fst X).ring a) = J.hom τ a o j := by
  choose H nil near using exists_nil f
  let φ : (X.prod X).A →+* J.B := (Algebra.TensorProduct.productMap (τ.comp (IsScalarTower.toAlgHom Qbar X.A _)) (IsScalarTower.toAlgHom Qbar X.A _)).toRingHom
  have left a : φ ((X.fst X).ring a) = τ (algebraMap _ _ a) := Algebra.TensorProduct.productMap_left_apply ..
  have right a : φ ((X.snd X).ring a) = algebraMap _ _ a := Algebra.TensorProduct.productMap_right_apply ..
  have ker : e.thick t ≤ RingHom.ker φ := iSup_le fun i => Ideal.map_le_iff_le_comap.1 <| (Ideal.map_pow ..).trans_le <| .trans (Ideal.pow_right_mono
    (Ideal.map_le_iff_le_comap.2 <| Ideal.span_le.2 <| Set.range_subset_iff.2 fun p => show φ _ ∈ H i by
      convert sub_mem ((H i).mul_mem_right (algebraMap _ _ ((e.system i).val p.2)) (near i (.X p.1))) ((H i).mul_mem_right (algebraMap _ _ ((e.system i).val p.1)) (near i (.X p.2))) using 1
      simp only [Embedded.minor, map_sub, map_mul, left, right, MvPolynomial.aeval_X]; ring) _) (nil i).le
  exact ⟨⟨(J.basis.coord j).toAddMonoidHom.comp φ, fun a r => show J.basis.coord j (φ _) = _ by rw [map_mul, right, ← Algebra.smul_def]; exact map_smul ..⟩,
    fun r m => (congrArg (J.basis.coord j) (ker m)).trans (map_zero _), fun a => (congrArg (J.basis.coord j) (left a)).trans (congrFun (first zero _) j).symm⟩

end Jet

theorem nonempty_move (pos : ∀ i, 0 < t i) (fixed : ∀ i, ¬ S.moving i → t i = 1) : Nonempty (Move V t) := by
  obtain ⟨J⟩ : Nonempty (Jet V t) := inferInstance
  obtain ⟨τ, θ, f, f', inv⟩ := exists_flow J.δ J.nilpotent
  obtain ⟨o, z⟩ : ∃ o : boundedMultiIndices t, o.1 = 0 := ⟨⟨0, mem_boundedMultiIndices.2 (by simpa [Multi.ord])⟩, rfl⟩
  have one : J.hom (.id ..) = (Algebra.ofId X.A _).restrictScalars Qbar := AlgHom.ext J.M.commutes
  refine ⟨o, by simp [z, Fields.ht], _, _, J.moves f, J.moves f', J.basis.equivFun.surjective.forall.2 fun _ => by simp only [J.shear_eq f, J.shear_eq f', inv, and_self], fun n => ?_,
    one ▸ J.generates fixed z (flow_id _) f' (by simp), one ▸ J.generates fixed z f' (flow_id _) (by simp), one ▸ J.generates fixed z f (flow_id _) (by simp), J.mem_ball f, J.exists_op z f⟩
  obtain ⟨u, y, k, w⟩ := J.lead_pow f' n
  exact ⟨J.M (1 + y), (congrArg J.M w).trans (map_smul ..), fun _ => (Commute.all ..).map J.M, by simpa only [zero_add] using J.entry_mem (add_mem u (J.fil_mono k))⟩

variable (V) in
theorem eventually_mem_thick : ∀ᶠ a : ℕ in .atTop, ∀ (z : Size S) (M : Move V z.t), ∀ v ≥ a • z.t, ∀ w ≥ a • z.t, e.unit v - (reach z.t * (V.γ + 1)) • e.step ∈ e.cone →
    ∀ f ∈ (X.prod X).deg (e.unit v, e.unit w), (∀ j, (M.op j).choose.hom f = 0) → f ∈ e.thick z.t := by
  obtain ⟨_, E, _, W⟩ := exists_words X
  obtain ⟨c, exact⟩ := exists_exact (X := X)
  filter_upwards [W.mem_thick, (Filter.tendsto_sub_atTop_nat 1).eventually (Jets.eventually_le c), Filter.eventually_gt_atTop 0] with a all le pos z M v hv w hw ⟨d, room⟩ f m zero
  refine all z v hv w hw f m fun β k => eq_zero_of_minimal fun P => ?_
  have := P.2.1.1
  have out {a} (h : a ∈ nonZeroDivisors X.A) : a ∉ P.1 := (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes P.2).notMem_of_mem_right h
  choose χ den using fun i => exists_den (e := e) (Q := P.1) (i := i) (j := 0) (out (by simpa [mon, Pi.single_apply] using mon_regular (e := e) 0 (Pi.single i 1)))
  obtain ⟨x, n, expand⟩ : ∃ x ∉ P.1, ∀ g, ∀ f ∈ (X.prod X).deg (e.unit v, g), ∃ u : boundedMultiIndices z.t → X.A, ∀ D : FirstVariableOperator X, D.Kills (e.thick z.t) →
      x * D.hom f = ∑ α, u α * D.hom (Jets.basic e χ v α) := by
    obtain ⟨C, h⟩ := exact χ
    obtain ⟨T, taylor⟩ := (exists_taylor e χ).choose_spec z.t
    refine ⟨_, this.mul_notMem (prod_pow_notMem den fun i => (exists_taylor e χ).choose + 2 * z.t i) (out (mon_regular (e := e) (Charts.axis χ) v)),
      fun g f m => ⟨(T · |>.hom f), fun D k => ?_⟩⟩
    refine box_deg_induction m (fun a m b _ => ?_) (by simp +contextual [mul_add, add_mul, sum_add_distrib])
    have := k _ (h _ _ _ taylor v (le_trans (by grw [le _ z.t_pos, ← succ_nsmul, Nat.sub_add_cancel pos]) hv) a m)
    rw [D.map_mul, mul_left_mem_nonZeroDivisors_eq_zero_iff (Submonoid.mul_mem _ (pow_mem (mon_regular ..) _) (mon_regular ..)), map_sub, sub_eq_zero, map_sum, ← sum_coe_sort] at this
    simp only [D.map_mul] at this
    simp only [FirstVariableOperator.map_mul, mul_assoc b, ← mul_sum, ← this]
    exact mul_left_comm ..
  let B : Matrix _ _ X.A := of fun (α : boundedMultiIndices z.t) j => (M.op j).choose.hom (Jets.basic e χ v α)
  let p (i) := mon e 0 d * mon e 0 (fun i => if S.moving i then 1 else 0) ^ V.ht z.t i
  have row i : x • V.F ^ reach z.t • Pi.single i (p i) ∈ B.vecMulLinear.range := by
    obtain ⟨c, m, w⟩ := M.onto le_rfl le_rfl (g := e.unit d) (z := Pi.single i (p i)) fun j => by
      rw [Pi.single_apply]; split_ifs with k; exacts [k ▸ SetLike.mul_mem_graded (mon_mem ..) (SetLike.pow_mem_graded _ (mon_mem ..)), zero_mem _]
    rw [← w, smul_sum]
    refine sum_mem fun α _ => ?_
    obtain ⟨u, w⟩ := expand _ _ (box_mem (show c α ∈ _ by convert m α using 2; rw [show e.unit d = _ from room]; module) (V.basic_mem (order_le α.2)))
    refine ⟨u, funext fun j => (w _ (M.op j).choose_spec.1).symm.trans (congrArg (x * ·) ?_)⟩
    rw [FirstVariableOperator.map_mul, (M.op j).choose_spec.2, mul_comm]; exact (mul_diagonal (fun _ => _) ..).symm
  choose C inv using row
  obtain ⟨u, w⟩ := expand _ f m
  have det : B.det ∉ P.1 := fun m => by
    have k := P.1.mul_mem_left (of C).det m
    rw [← det_mul, show of C * B = Matrix.diagonal fun i => x * (V.F ^ reach z.t * p i) from funext fun i => (inv i).trans (by ext; simp [Pi.single_apply, diagonal_apply, eq_comm]),
      det_diagonal, this.prod_mem_iff] at k
    exact k.elim fun _ k => this.mul_notMem n (out (Submonoid.mul_mem _ (pow_mem V.regular _) (Submonoid.mul_mem _ (mon_regular ..) (pow_mem (mon_regular ..) _)))) k.2
  have null : u ᵥ* B = 0 := funext fun j => (w _ (M.op j).choose_spec.1).symm.trans (mul_eq_zero_of_right _ (zero j))
  refine (this.mem_or_mem (w _ (.iSup fun i r m => W.kills_of_mem k i r (Ideal.pow_right_mono (diag_le_affine e i) _ m)) ▸ P.1.sum_mem fun α _ => P.1.mul_mem_right _ ?_)).resolve_left n
  exact (this.mem_or_mem_of_mul_eq_zero (by simpa [mul_adjugate, vecMul_smul] using congr(($null ᵥ* B.adjugate) α))).resolve_left det

end GaussianVarieties.Heart
