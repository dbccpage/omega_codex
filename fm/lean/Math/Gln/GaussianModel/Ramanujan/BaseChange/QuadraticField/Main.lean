import Gln.GaussianModel.Ramanujan.BaseChange.QuadraticField.InertPrime
import Gln.GaussianModel.Ramanujan.BaseChange.QuadraticField.HermitianCount
import Gln.GaussianModel.Ramanujan.BaseChange.PoincareSeries.CuspVolume

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped ENNReal NNReal
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E} {c : E}

structure Model (c : E) (v : Place E) (L : Type) [Field L] [NumberField L] where
  equiv : Adele L ≃+* Quad (algebraMap E (Adele E) c)
  homeomorph : IsHomeomorph fun x => (first (equiv x), (equiv x).re)
  rational (x) : x ∈ Set.range (algebraMap L (Adele L)) ↔ ∃ a b : E, equiv x = pair _ (algebraMap E _ a) (algebraMap E _ b)
  trace {a : E} : a ≠ 0 → ∃ b : L, b ≠ 0 ∧ ∀ x, adeleClassCharacter b x = adeleClassCharacter a (first (equiv x) + (equiv x).re)
  w : Place L
  inert : Inert (algebraMap E (Loc v) c) w
  equiv_adeleAt (x) : equiv (adeleAt w x) = pair _ (adeleAt v (first (inert.equiv x))) (adeleAt v (inert.equiv x).re)
  degree : Module.finrank ℚ L = Module.finrank ℚ E * 2
  equiv_dilate (t) : equiv (dilate L t).1 = algebraMap _ _ (dilate E t).1

open Quadratic (both ext_both both_self addChar_both_eq_fourierChar_trace) in
theorem nonempty_model {L : Type} [Field L] [NumberField L] [Algebra E L] (e : L ≃ₐ[E] Quad c) (l : ‖algebraMap E (Loc v) c‖ ≤ 1)
    (u : ‖1 + 4 * algebraMap E (Loc v) c‖ = 1) (no : ∀ r : Loc v, r * r ≠ algebraMap E (Loc v) c + r) : Nonempty (Model c v L) := by
  obtain ⟨Φ, h, val⟩ := Quadratic.exists_coordinates e.toRingEquiv
  simp only [AlgEquiv.coe_ringEquiv] at val
  have c₁ : Continuous fun x => first (Φ x) := h.continuous.fst
  have c₂ : Continuous fun x => (Φ x).re := h.continuous.snd
  have base (a b : E) : Φ (both L (algebraMap E L a, algebraMap E L b)) = algebraMap _ _ (both E (a, b)) := by simp [val, first, Quadratic.pair_self]
  obtain ⟨w, f, eq⟩ := Quadratic.exists_completion (v := v) (C := algebraMap E _ c) no Φ (by simpa only [map_one, map_zero] using base 1 0)
  obtain ⟨I, rfl⟩ := Quadratic.exists_inert l u no f <| (((continuous_ev v).prodMap (continuous_ev v)).comp (h.continuous.comp continuous_adeleAt)).congr fun x => by
    simp only [Function.comp, eq, Prod.map, first_pair, re_pair, ev_adeleAt]; rfl
  refine ⟨Φ, h, fun x => ⟨?_, fun ⟨a, b, k⟩ => ⟨e.symm (pair c a b), Φ.injective ?_⟩⟩,
    fun {a} ne => ⟨algebraMap E L a, by simpa, ext_both (fun x y => ?_) continuous_additiveCharacter₆ (continuous_additiveCharacter₆.comp (c₁.add c₂))⟩, w, I, eq, ?_, fun t => ?_⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, _, by rw [← both_self a, val, both_self, both_self]⟩
  · rw [k, ← both_self (e.symm _), val]; simp [both_self]
  · have tr (z : Quad c) : Algebra.trace E _ z = first z + z.re := by
      simp [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis c 1), Matrix.trace, Algebra.leftMulMatrix_eq_repr_mul, first, QuadraticAlgebra.basis, add_comm]
    rw [val, first_pair, re_pair, ← map_add, Prod.mk_add_mk, addChar_both_eq_fourierChar_trace, addChar_both_eq_fourierChar_trace, ← Algebra.trace_trace (S := E), ← Algebra.smul_def, map_smul, map_sub,
      ← Algebra.trace_eq_of_algEquiv e, ← Algebra.trace_eq_of_algEquiv e, tr, tr, smul_eq_mul]
  · rw [← Module.finrank_mul_finrank ℚ E L, e.toLinearEquiv.finrank_eq, QuadraticAlgebra.finrank_eq_two]
  have real (F : Type) [Field F] [NumberField F] : (dilate F t).1 = withArch (algebraMap ℝ _ t.exp) 1 := Adele.ext (by simp) (by simp)
  have rat (F : Type) [Field F] [NumberField F] (q : ℚ) : withArch (algebraMap ℝ _ q) 1 = both F (q, 1) :=
    Adele.ext (by rw [arch_withArch, Quadratic.arch_both]; exact RingHom.congr_fun (RingHom.ext_rat ((algebraMap ℝ _).comp (Rat.castHom ℝ)) ((mixedEmbedding F).comp (Rat.castHom F))) q) (by simp)
  have key (q : ℚ) := base q 1
  simp only [map_ratCast, map_one, ← rat, ← Quadratic.pair_self] at key
  rw [real, real, ← Quadratic.pair_self]
  generalize t.exp = r
  refine Quadratic.ext_first ?_ ?_ <;> simp only [first_pair, re_pair]
  · exact Rat.denseRange_cast.induction_on r (isClosed_eq (c₁.comp' (by fun_prop)) (by fun_prop)) fun q => by rw [key, first_pair]
  · exact Rat.denseRange_cast.induction_on r (isClosed_eq (c₂.comp' (by fun_prop)) (by fun_prop)) fun q => by rw [key, re_pair]

theorem exists_model (l : ‖algebraMap E (Loc v) c‖ ≤ 1) (u : ‖1 + 4 * algebraMap E (Loc v) c‖ = 1)
    (no : ∀ r : Loc v, r * r ≠ algebraMap E (Loc v) c + r) : ∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (Model c v L) :=
  have : Fact (∀ r : E, r ^ 2 ≠ c + 1 * r) := ⟨fun r e => no (algebraMap E _ r) (by rw [← map_mul, ← sq, e, one_mul, map_add])⟩
  have : NumberField (Quad c) := .of_module_finite E _
  ⟨Quad c, _, this, nonempty_model .refl l u no⟩

theorem Model.count [NeZero n] {L : Type} [Field L] [NumberField L] (M : Model c v L) {C : Set (Matrix (Fin n) (Fin n) (Adele E))} (k : IsCompact C)
    (T : ℝ) {p : ℝ} (l : 1 ≤ p) (lt : p < 2) :
    ∫⁻ g in boundedDeterminantSet₂ n L T, ({X : Matrix (Fin n) (Fin n) E | disc c X ≠ 0 ∧
      move (g.1.map M.equiv) (X.map (algebraMap E (Adele E))) ∈ C}.encard : ℝ≥0∞) ^ p ∂vol n L < ⊤ := by
  refine lintegral_boundedDeterminantSet₂_lt_top (s := Module.finrank ℚ E * p) (by rw [M.degree]; push_cast; exact mul_lt_mul_of_pos_left lt (mod_cast Module.finrank_pos)) T fun D d => ?_
  obtain ⟨Φ, val⟩ : ∃ Φ : GA n L →* Matrix (Fin n) (Fin n) (Quad (algebraMap E (Adele E) c)), ∀ g, Φ g = g.1.map M.equiv :=
    ⟨(M.equiv.mapMatrix (m := Fin n)).toMonoidHom.comp (Units.coeHom _), fun _ => rfl⟩
  have cont : Continuous fun x : GA n L × _ => move (Φ x.1⁻¹) x.2 :=
    Quadratic.continuous_move (fun i j => by simp only [val]; exact M.homeomorph.continuous.comp (Units.continuous_coe_inv.fst'.matrix_elem i j)) continuous_snd
  obtain ⟨B, le⟩ := Quadratic.count_forms (n := n) (isCompact_iUnion fun i => isCompact_iUnion fun j => (d.prod k).image (cont.matrix_elem i j))
  refine ⟨(B * p).exp.toNNReal, fun γ t anti zero g m => ?_⟩
  obtain ⟨G, e⟩ : ∃ G : Matrix (Fin n) (Fin n) (Quad c), G.map (Quadratic.quadMap (algebraMap E (Adele E))) = Φ (global γ) := by
    choose a b e using fun i j => (M.rational _).1 ⟨γ i j, rfl⟩
    rw [val]
    exact ⟨of fun i j => pair c (a i j) (b i j), Matrix.ext fun i j => (Quadratic.quadMap_pair ..).trans (e i j).symm⟩
  have back (g X) : move (Φ g⁻¹) (move (Φ g) X) = X := by rw [← move_mul, ← map_mul, mul_inv_cancel, map_one, move_one]
  have inj := AdeleRing.algebraMap_injective (𝓞 E) E
  refine (ENNReal.rpow_le_rpow ((le t anti zero).trans' ?_) (zero_le_one.trans l)).trans_eq <| by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← ENNReal.ofReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_add]
    congr 2; ring
  refine ENat.toENNReal_le.2 (Set.encard_le_encard_of_injOn (f := move G) (fun X h => ⟨?_, fun i j => ?_⟩) fun X _ Y _ h => ?_)
  · refine Quadratic.exists_perm (c := c) fun z => h.1 (inj ?_)
    have := congr((herm (algebraMap E (Adele E) c) $(back (global γ) (X.map (algebraMap E _)))).det)
    rw [← e, Quadratic.move_map, herm_move] at this
    simp only [det_mul, Quadratic.herm_map, ← RingHom.mapMatrix_apply _ (herm c _), ← RingHom.map_det, z, map_zero, mul_zero, zero_mul] at this
    exact (congrArg (·.re) this).symm.trans (map_zero (algebraMap E (Adele E))).symm
  · refine Set.mem_iUnion₂.2 ⟨i, j, (g, move _ _), Set.mk_mem_prod m h.2, ?_⟩
    simp only [← val]
    rw [map_mul, map_mul, move_mul, back, move_mul, ← e, Quadratic.move_map,
      show Φ (torus L t) = diagonal fun i => algebraMap _ _ (dilate E (t i)).1 by simp only [val, coe_torus, diagonal_map M.equiv.map_zero, M.equiv_dilate],
      Quadratic.move_diagonal, dilate_add]; rfl
  · refine Matrix.map_injective inj (Function.LeftInverse.injective (back (global γ)) ?_)
    simp only [← e, Quadratic.move_map, h]

end RamanujanBound.Change
