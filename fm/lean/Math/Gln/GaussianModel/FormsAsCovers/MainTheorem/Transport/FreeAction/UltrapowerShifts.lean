import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.ToeplitzFolnerShifts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.VariableExchange
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Ambient.RingsOfFractions

noncomputable section
namespace FormsAsCovers.Summit.Transport
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Finset Filter Topology Toeplitz MulOpposite

variable {K F G A E : Type} [OpField K] [OpField F] [OpField G] [Ring A]

theorem exists_extension (a : A →+* F) (b : A →+* G) (norm : ∀ x, ‖b x‖ = ‖a x‖)
    (units : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (x : ι → ι → A), ∃ κ : Matrix ι ι ℚ →+* A, ∀ m i j, Commute (κ m) (x i j))
    (dense : ∀ z, ∀ ε > 0, ∃ q p, IsUnit (a q) ∧ ‖z * a q - a p‖ ≤ ε) : ∃ ψ : F →+* G, (∀ z, ‖ψ z‖ = ‖z‖) ∧ ∀ x, ψ (a x) = b x := by
  classical
  have pure : Rate.IsPure ((a.prod b).range : Set (F × G)) := fun ι _ y m => by
    obtain _ | _ := isEmpty_or_nonempty ι
    · rw [Subsingleton.elim (Matrix.of _) 0, Subsingleton.elim (Matrix.of _) 0, Mx.rk_zero, Mx.rk_zero]
    choose x e using m
    obtain ⟨κ, c⟩ := units ι x
    have {F : Type} [OpField F] (a : A →+* F) : Mx.rk (.of fun i j => a (x i j)) = Fintype.card ι * ‖a (∑ i, ∑ j, κ (.single i j 1) * x i j)‖ := by
      simpa using rk_eq_norm (a.comp κ) (.of fun i j => a (x i j)) fun m i j => (c m i j).map a
    simpa only [← e, RingHom.prod_apply] using (this a).trans (norm _ ▸ this b).symm
  let S := (Rate.fractions (a.prod b).range.zero_mem (a.prod b).range.one_mem).topologicalClosure
  have eq {z} (m : z ∈ S) : ‖z.1‖ = ‖z.2‖ := closure_minimal (fun _ => pure.norm_eq) (isClosed_eq continuous_fst.norm continuous_snd.norm) m
  let π := (RingHom.fst F G).comp S.subtype
  have iso : Isometry π := AddMonoidHomClass.isometry_of_norm π fun z => (max_eq_left (eq z.2).ge).symm
  have : CompleteSpace S := (Subring.isClosed_topologicalClosure _).completeSpace_coe
  let e := RingEquiv.ofBijective π ⟨iso.injective, fun z => iso.isClosedEmbedding.isClosed_range.closure_subset <| Metric.mem_closure_iff.2 fun ε pos => by
    obtain ⟨q, p, u, l⟩ := dense z _ (half_pos pos)
    have v : IsUnit (a.prod b q) := Prod.isUnit_iff.2 ⟨u, isUnit_iff_rank.2 ((norm q).trans (isUnit_iff_rank.1 u))⟩
    obtain ⟨y, k⟩ : ∃ y, y * a.prod b q = a.prod b p := ⟨a.prod b p * ↑v.unit⁻¹, by rw [mul_assoc, v.val_inv_mul, mul_one]⟩
    refine ⟨y.1, ⟨⟨y, subset_closure (Rate.mem_fractions _ _ ⟨q, rfl⟩ v ⟨p, k.symm⟩)⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm, ← rank_mul_unit u, sub_mul, show y.1 * a q = a p from congrArg Prod.fst k]; linarith⟩
  exact ⟨((RingHom.snd F G).comp S.subtype).comp e.symm.toRingHom, fun z => (eq (e.symm z).2).symm.trans (congrArg _ (e.apply_symm_apply z)),
    fun x => congrArg (·.1.2) (e.symm_apply_apply ⟨a.prod b x, subset_closure (Rate.subset_fractions _ _ ⟨x, rfl⟩)⟩)⟩

variable [AddCommGroup E] [DecidableEq E]

variable (K E) in
structure Shifts where
  Φ : ℕ → Finset E
  nonempty (j) : (Φ j).Nonempty
  κ (j) : Matrix (Φ j) (Φ j) ℚ →+* K
  folner (A : Finset E) {ε : ℝ} : 0 < ε → ∀ᶠ j in late, IsFolner A (Φ j) ε

variable [Algebra ℚ K] [Module ℚ E] [Countable E]

instance : Nonempty (Shifts K E) := by
  obtain ⟨A, top⟩ := exists_seq_tendsto (atTop : Filter (Finset E))
  choose Φ ne h using fun j => exists_isFolner (A j) (Nat.one_div_pos_of_nat (n := j))
  refine ⟨Φ, ne, fun j => have := (ne j).to_subtype; (nonempty_units K _).some, fun B ε p => Nat.hyperfilter_le_atTop ?_⟩
  filter_upwards [top.eventually_ge_atTop B, tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p] with j sub l
  obtain ⟨T, S, a, b, c, d, e, f⟩ := h j
  exact ⟨T, S, a, b, fun _ m => c _ (sub m), fun _ m => d _ (sub m), by grw [← e, l], by grw [f, l]⟩

namespace Shifts
variable (S : Shifts K E) [Consts K F] [HasPoints K F]

def op (w : E) : UltraPower K late := .mk late fun j => S.κ j (slide (S.Φ j) w)

def char : AddChar E (UltraPower K late) where
  toFun := S.op
  map_zero_eq_one' := by
    have (Φ : Finset E) : slide Φ 0 = 1 := by ext; simp [slide, Matrix.one_apply, eq_comm]
    simp only [op, this, map_one]; exact map_one (UltraPower.mk (F := K) late)
  map_add_eq_mul' a b := .trans ((UltraPower.mk_eq_mk late).2 <| Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => (S.folner {b} p).mono fun j h => by
    simpa using h.norm_mul (S.nonempty j) (S.κ j) a (mem_singleton_self b)) (map_mul ..)

theorem norm_sum (R : Line.Rational (UltraPower K late) (UltraPower F late) E) (A : Finset E) (p : E → UltraPower F late) :
    ‖∑ w ∈ A, ev (p w) * od (emb _ _ (S.op w))‖ = ‖∑ w ∈ A, emb _ R.G (p w) * R.x w‖ := by
  obtain ⟨p, rfl⟩ := (UltraPower.mk_surjective late).comp_left p
  have lim (u : ℕ → ℕ) := UltraPower.tendsto_rank late (∑ w : A, (fun j => ev (p w j)) * fun j => od (emb K F (S.κ (u j) (slide _ w))))
  simp only [map_sum, map_mul, ← ev_mk, ← oddEmbedding_mk, ← emb_mk, Finset.sum_apply, Pi.mul_apply] at lim
  refine eq_of_forall_dist_le fun ε pos => ?_
  have e := S.folner A (div_pos pos three_pos)
  obtain ⟨k, h⟩ := e.exists
  have a := h.norm_sum (S.nonempty k) (((emb _ (UltraPower F late)).comp (UltraPower.diag late)).toRingHom.comp (S.κ k)) R.independent R.commute (w := ((↑) : A → E)) (·.2)
    fun w => .mk late (p w)
  have near {k} (h : IsFolner A (S.Φ k) (ε / 3)) j := h.norm_sum (S.nonempty k) ((emb K F).toRingHom.comp (S.κ k)) (Line.rational K F E).independent
    (Line.rational K F E).commute (w := ((↑) : A → E)) (·.2) (p · j)
  have b := le_of_tendsto ((lim id).dist (lim fun _ => k)) (e.mono fun j l => (dist_triangle_right ..).trans (add_le_add (near l j) (near h j)))
  simp only [← A.sum_coe_sort]
  exact (dist_triangle ..).trans ((add_le_add b a).trans (add_thirds ε).le)

theorem exists_hom (R : Line.Rational (UltraPower K late) (UltraPower F late) E) : ∃ ψ : R.G →+* UltraPower F late, (∀ z, ‖ψ z‖ = ‖z‖) ∧
    (∀ s, ψ (emb _ R.G s) = ev s) ∧ ∀ w, ψ (R.x w) = od (emb _ _ (S.op w)) := by
  let U := UltraPower F late
  let a : AddMonoidAlgebra U E →+* R.G := AddMonoidAlgebra.liftNCRingHom (emb U _).toRingHom R.x.toMonoidHom fun _ _ => (R.commute ..).symm
  let b : AddMonoidAlgebra U E →+* U := AddMonoidAlgebra.liftNCRingHom ev ((od.comp (emb _ U).toRingHom).toMonoidHom.compAddChar S.char).toMonoidHom fun _ _ => commute_evenEmbedding_oddEmbedding ..
  have ha (w c) : a (.single w c) = emb U _ c * R.x w := AddMonoidAlgebra.liftNC_single ..
  have hb (w c) : b (.single w c) = ev c * od (emb _ _ (S.op w)) := AddMonoidAlgebra.liftNC_single ..
  have onto {z} (m : z ∈ R.polys) : ∃ p, a p = z := by
    induction m using Submodule.span_induction with
    | mem _ h => obtain ⟨w, -, rfl⟩ := h; exact ⟨.single w 1, by simp [ha]⟩
    | zero => exact a.range.zero_mem
    | add _ _ _ _ h k => exact a.range.add_mem h k
    | smul c _ _ h => exact a.range.mul_mem h ⟨.single 0 c.unop, by simp [ha]; rfl⟩
  refine (exists_extension a b (fun p => S.norm_sum R p.coeff.support p.coeff) (fun ι _ _ _ x => ?_) fun z ε pos => ?_).imp fun ψ h =>
    ⟨h.1, fun s => by simpa [ha, hb, show S.op 0 = 1 from S.char.map_zero_eq_one] using h.2 (.single 0 s), fun w => by simpa [ha, hb] using h.2 (.single w 1)⟩
  · obtain ⟨T, c, l⟩ := exists_lies_all (Set.countable_range fun i : ι × ι × E => (x i.1 i.2.1).coeff i.2.2)
    obtain ⟨g, e⟩ := GaussianFoundations.Site.exists_extend c GaussianFoundations.TestsBoundedBy.even.injective.injOn
    let κ := ((MulSemiringAction.toRingHom 𝔖 U g⁻¹).comp (od.comp (emb _ U).toRingHom)).comp (nonempty_units (UltraPower K late) ι).some
    refine ⟨AddMonoidAlgebra.singleZeroRingHom.comp κ, fun m i j => ?_⟩
    have k w : Commute (κ m) ((x i j).coeff w) := by
      rw [← inv_smul_eq_iff.2 (move_eq _ (l ((x i j).coeff w) ⟨(i, j, w), rfl⟩) e)]; exact (commute_evenEmbedding_oddEmbedding ..).symm.map (MulSemiringAction.toRingHom 𝔖 U g⁻¹)
    change AddMonoidAlgebra.single 0 (κ m) * x i j = x i j * AddMonoidAlgebra.single 0 (κ m)
    ext w; simpa using (k w).eq
  · obtain ⟨_, m, u, _, n, l⟩ := R.isFraction z ε pos
    obtain ⟨⟨q, rfl⟩, p, rfl⟩ := And.intro (onto m) (onto n)
    exact ⟨q, p, u, l⟩

end Shifts
end FormsAsCovers.Summit.Transport
