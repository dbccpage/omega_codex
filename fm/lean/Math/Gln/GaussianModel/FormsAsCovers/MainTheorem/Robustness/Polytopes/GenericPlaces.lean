import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.CoverSquare
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Lattices
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Volume.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.UnitFlatBound

namespace FormsAsCovers.Summit.Robustness.Polytopes
open Grand Grand.Limit FormsAsCovers.Graph Filter Topology
open FormsAsCovers.Blur.Hodge (IsGeneric)
open FormsAsCovers.Tests.Flat (IsUnits)

variable {P : Type} {n d : ℕ} [Meets d P] {c : P → Chain n} (U : IsUnits c)
include U

theorem isHull_z : IsHull (c · |>.z) := by
  convert ((IsHull.of_unit (neg_mem (U.unit (Chain.shrink 2 (Chain.origin n))))).sup (.of_unit (zero_mem _))).smul (t := (Real.log 2)⁻¹) (by positivity) using 1
  exact funext fun _ => div_eq_inv_mul ..

theorem class_eq_log_smul {k : ℕ} (z : k ≠ 0) : cl (c · |>.zp k) = Real.log k • cl (c · |>.z) := by
  rw [← sub_eq_zero, ← map_smul, ← map_sub]
  exact cl_unit (Set.mem_of_eq_of_mem (funext fun p => .trans (by dsimp; ring) ((c p).anomaly_nat z).symm) (U.unit _))

theorem cl_z_mul : cl (c · |>.z) * cl (c · |>.z) = 0 := by
  have := cl_mul_cl (isHull_z U).convex.isDivisor (v := (c · |>.zp 2)) ((IsDivisor.of_unit (U.unit _)).max .zero) fun p => mul_eq_zero.1 ((c p).z_mul_fibreWeight 2)
  rwa [class_eq_log_smul U two_ne_zero, mul_smul_comm, smul_eq_zero_iff_right (by norm_num)] at this

theorem along_generic [HasField n] (f : ∀ p, (c p).IsFixed) : ∀ᶠ p in along (point c), IsGeneric (c p) := by
  obtain ⟨S, count, h, k⟩ := Blur.Hodge.exists_special_divisors U f
  refine ((eventually_countable_ball count).2 fun D m => Misses.eventually ⟨(h D m).1, (h D m).2.1, fun x => ?_⟩).mono k
  have := (h D m).2.2
  rw [class_eq_log_smul U two_ne_zero, class_eq_log_smul U.mirror three_ne_zero, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_eq_zero_iff_right (by norm_num),
    smul_eq_zero_iff_right (by norm_num)] at this
  simp [← mul_assoc, this]

end Robustness.Polytopes

namespace Total
open Filter Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Cover.Model NumberField Robustness.Polytopes
open GaussianFoundations (Lin World)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n} (T : Total 𝓖 𝓗 S)

local notation "𝔠" => fun p => Pair.chain (Prod.fst (place T p))

theorem isUnits_chain : FormsAsCovers.Tests.Flat.IsUnits 𝔠 := ⟨T.places.chains.2, T.places.chains.3⟩

theorem exists_volOn : ∃ r > 0, ∀ Q, IsPolytope Q → volOn (point 𝔠) (fun p => Q (-(𝔠 p).val)) = r * Blur.Volume.genericVol 𝓖 Q := by
  obtain ⟨r, z, e⟩ := T.count.restrict
  have key {j} (D : Fin j → Val (Exponent n) → ℝ) (t : ∀ i, IsToric (D i)) : deg (∏ i, cl fun p => D i (-(𝔠 p).val)) = r * 𝓖.numbers.num (∏ i, Chow.of (D i)) := by
    refine .trans ?_ ((T.places.computes fun i => (t i).comp (Host.Has.Count.old n)).trans (.trans ?_ (LinearMap.congr_fun e _)))
    · congr! 5; ext; simp [Over.val, Pair.val]
    · simp only [Numbers.comap_num, map_prod, Chow.map_of _ (t _)]
  have seg (c : Chain n) : Toric.seg (anomalyExponent (JointVariety.two n)) (-c.val) = Real.log 2 * c.z := by
    rw [Chain.z, mul_div_cancel₀ _ (by positivity)]; simp [Toric.seg, JointVariety.val_two, Chain.anomaly]
  have seg' (c : Chain n) : Toric.seg (anomalyExponent (JointVariety.two n)).exponentFieldMirror (-c.val) = Real.log 2 * c.mirror.z := by
    simpa only [Toric.seg, AddMonoidHom.neg_apply, Chain.fieldMirror_val, Chain.fieldMirror_z] using seg c.fieldMirror
  refine ⟨r / Real.log 2 ^ 2, by positivity, fun Q q => ?_⟩
  have := key (Fin.cons (Toric.seg (anomalyExponent (JointVariety.two n))) (Fin.cons (Toric.seg (anomalyExponent (JointVariety.two n)).exponentFieldMirror) fun _ : Fin (2 * frank n - 2) => Q))
    (by simp [Fin.forall_fin_succ, q.toric])
  have out (u : T.P → ℝ) : cl (fun p => Real.log 2 * u p) = Real.log 2 • cl u := map_smul cl _ u
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.prod_const, seg, seg', out, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul] at this
  rw [Blur.Volume.genericVol, div_mul_div_comm, ← this, volOn, mul_assoc, Nat.sub_sub]; field_simp

theorem areLegs : AreLegs (𝔠 · |>.z) (𝔠 · |>.mirror.z) := by
  have U := T.isUnits_chain
  obtain ⟨⟨r, z, e⟩, Q, q, -, pos⟩ := And.intro T.exists_volOn (Blur.Volume.exists_genericVol_pos 𝓖)
  refine ⟨by have := T.rank; omega, ⟨isHull_z U, isHull_z U.mirror⟩, ⟨fun _ => Chain.z_nonneg _, fun _ => Chain.z_nonneg _⟩, ⟨cl_z_mul U, cl_z_mul U.mirror⟩,
    _, ?_, (mul_pos z pos).trans_eq (e Q q).symm⟩
  obtain ⟨s, a, b⟩ := isPolytope_iff.1 q
  exact ⟨(fun ψ p => (-(𝔠 p).val) ψ) '' s, Set.toFinite _, Set.forall_mem_image.2 fun ψ m => ⟨neg_mem (U.unit ψ.val), fun _ => a ψ m _⟩,
    fun _ => Set.exists_mem_image.2 (b _)⟩

theorem generic : ∀ᶠ p in along (point 𝔠), Blur.Hodge.IsGeneric (𝔠 p) := along_generic T.isUnits_chain T.places.chains.1

theorem along_base {u U : T.P → ℝ} (a : IsDivisor u) (flat : FlatOn {p | IsFinite (T.place p).1.det} U) (le : ∀ p, IsFinite (T.place p).1.det → |u p| ≤ U p) :
    ∀ᶠ p in along (point 𝔠), u p = 0 := by
  obtain ⟨_, K, -, k, e⟩ := flat
  refine (T.areLegs.misses_of_concave a.abs (fun _ => abs_nonneg _) k (T.generic.mono fun p g => ?_)).eventually.mono fun _ => abs_eq_zero.1
  have f : IsFinite (T.place p).1.det := (T.place p).1.isFinite_det.2 ⟨g.proper.1, g.proper.2⟩
  exact (le p f).trans_eq (e p f).2

theorem along_val (φ) : ∀ᶠ p in along (point 𝔠), Over.val (T.place p) φ = (𝔠 p).val φ.1.1 := by
  have unit (ψ) := (T.places.mem_units _).2 ⟨ψ, rfl⟩
  obtain ⟨⟨U, flat, a⟩, ψ, b⟩ := And.intro (T.places.dets.exists_flat_le φ.1.2.val) (T.bounded.extra φ.2)
  filter_upwards [T.along_base (.of_unit (T.places.dets.unit _)) flat a, T.along_base (.of_unit (unit (0, φ.2))) (.of_unit (unit ψ)) fun p f =>
    le_of_eq_of_le (by simp [Over.val]) (b _ (T.mem_base p) f)] with p x y
  simpa [Over.val, Pair.val, show (T.place p).1.det.val φ.1.2 = 0 from x] using y

theorem isShtukas (A : T.counted.Atlas) : IsShtukas A.model 𝔠 := by
  refine ⟨rfl, rfl, T.isUnits_chain, T.areLegs, T.generic, ?_⟩
  obtain ⟨φ, -, le, C, sum⟩ := T.places.order
  have cost := Blur.Hodge.cost_heightConstant_nonneg (n := n) (a := 1)
  refine ⟨max (3 * Blur.Hodge.cost n 1 * C) 1, by positivity, ?_⟩
  filter_upwards [T.generic, eventually_countable_forall.2 fun i => T.along_val (φ i)] with p g e
  have pos := Blur.Hodge.height_nonneg 1 (𝔠 p)
  replace sum := (sum.mul_left (3 * Blur.Hodge.cost n 1)).mul_right (Blur.Hodge.height 1 (𝔠 p))
  refine le_trans ((fun l => (le p _ (sum.summable.of_nonneg_of_le (fun _ => abs_nonneg _) l).hasSum).trans
    (hasSum_le l (sum.summable.of_nonneg_of_le (fun _ => abs_nonneg _) l).hasSum sum)) fun i => ?_) (mul_le_mul_of_nonneg_right (le_max_left ..) pos)
  rw [e, g.val_eq]
  refine (g.abs_divisor_le one_ne_zero _).trans ?_
  gcongr
  exact (max_le_max (Test.gauge_mono _ (l := n + 6) (by omega)) (Test.gauge_mono _ (l := n + 6) (by omega))).trans (le_mul_of_one_le_left (Build.size_nonneg ..) (one_le_pow₀ (Nat.one_le_cast.2 (Test.level_ne_zero _).bot_lt)))

theorem same_legs (p q : T.P) (e : ((T.place p).1.det, (T.place p).2) = ((T.place q).1.det, (T.place q).2)) : (𝔠 p).z = (𝔠 q).z ∧ (𝔠 p).mirror.z = (𝔠 q).mirror.z := by
  simp only [← Chain.fieldMirror_z, ← z_eq_of_fieldAnomaly (Pair.first _), ← z_eq_of_fieldAnomaly (Pair.second _), (Prod.mk.inj e).1, and_self]

theorem negligible_flat (A : T.counted.Atlas) {u U : T.P → ℝ} (a : IsDivisor u) (flat : FlatOn {p | IsFinite (T.place p).1.det} U)
    (le : ∀ p, IsFinite (T.place p).1.det → |u p| ≤ U p) : A.model.Negligible (Robustness.Polytopes.legs 𝔠) |u| :=
  Model.Negligible.mono (T.areLegs.atMost (X := A.model) rfl a.abs .zero (by simpa using T.along_base a flat le)) fun _ => le_max_of_le_left (sub_zero _).ge

theorem negligible_base (A : T.counted.Atlas) (φ χ) : A.model.Negligible (Robustness.Polytopes.legs 𝔠) |fun p => Over.val (T.place p) ((0, φ), χ)| :=
  Model.Negligible.mono (T.areLegs.atMost (X := A.model) rfl (IsDivisor.of_unit ((T.places.mem_units _).2 ⟨((0, φ), χ), rfl⟩)).abs .zero
    (by simpa using T.along_val ((0, φ), χ))) fun _ => le_max_of_le_left (sub_zero _).ge

end FormsAsCovers.Summit.Total
