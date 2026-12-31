import Gln.Reciprocity.FontaineMazur.Extension.Position.Distributivity
import Gln.Reciprocity.FontaineMazur.Ground.Product.Reduction
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.AbstractPairings

noncomputable section

open Set Filter Topology MeasureTheory MetricLattice CatZeroCone EuclideanCone
open RealFiltration (const lovasz)
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory

open Bundle

namespace Position

section

variable {L : Type*} [CompleteMetricLattice L]

open RealFiltration in
theorem inner_indicator_coneAdd {S T U : L} (h : Distributes S T U) :
    ⟪indicator S, indicator T ∔ indicator U⟫ = ⟪indicator S, indicator T⟫ + ⟪indicator S, indicator U⟫ := by
  have eq : layerCakeIntegrand (fun X => val (S ⊓ X)) (indicator T ∔ indicator U).step =
      fun a => (Ioc 0 1).indicator (fun _ => val (S ⊓ (T ⊔ U))) a +
        (Ioc 1 2).indicator (fun _ => val (S ⊓ (T ⊓ U))) a := by
    ext a
    simp only [indicator_coneAdd_indicator, layerCakeIntegrand, step_sup, step_smul two_ne_zero, step_indicator,
      Set.indicator_apply, mem_Ioc, NNReal.coe_ofNat]
    have := CompleteMetricLattice.val_bot (L := L)
    split_ifs <;> first | (exfalso; grind) | simp [this]
  rw [inner_indicator_indicator, inner_indicator_indicator, ← distributes_iff_val.1 h,
    inner_indicator_eq_lovasz_val_inf, lovasz, eq, integral_add]
  · norm_num
  all_goals exact (integrable_indicator_iff measurableSet_Ioc).2 (by simp)

open RealFiltration in
theorem inner_coneAdd_of_distributes {x y z : RealFiltration L}
    (h : ∀ a b c, Distributes (x.step a) (y.step b) (z.step c)) : ⟪x, y ∔ z⟫ = ⟪x, y⟫ + ⟪x, z⟫ :=
  inner_coneAdd_iff_forall_step.2 fun a => inner_coneAdd_rotate <| inner_coneAdd_iff_forall_step.2 fun c =>
    inner_coneAdd_rotate <| inner_coneAdd_iff_forall_step.2 fun b => inner_indicator_coneAdd (h a b c).rotate

end

variable {Λ : DepthSpace} {G : Ground Λ} {δ : Λ} {h : 0 < δ}

def move (f : ℕ ↪ ℕ) (x : RealFiltration (G.Red h)) : RealFiltration (G.Red h) :=
  IsDimensionScalingReading.filt ((G.rename f).red h) x

variable (f g : ℕ ↪ ℕ) (x y : RealFiltration (G.Red h))

theorem move_move : move g (move f x) = move (f.trans g) x := by
  ext a; exact G.rename_rename_lat ..

theorem isConeEmbedding_move : IsConeEmbedding (move (G := G) (h := h) f) :=
  ⟨fun _ _ => (IsDimensionScalingReading.inner_filt ..).trans (one_mul _)⟩

theorem inner_move : ⟪move f x, move f y⟫ = ⟪x, y⟫ := (isConeEmbedding_move f).1 x y

theorem norm_move : ‖move f x‖ = ‖x‖ := (isConeEmbedding_move f).norm_map x

theorem dist_move : dist (move f x) (move f y) = dist x y := by simp [move, IsDimensionScalingReading.dist_filt]

@[fun_prop] theorem continuous_move : Continuous (move (G := G) (h := h) f) := IsDimensionScalingReading.continuous_filt _

def across : ℝ := ⟪move IndexRelabelling.odd x, move IndexRelabelling.even y⟫

variable {f g} in
theorem inner_move_move (ne : ∀ m n, f m ≠ g n) : ⟪move g x, move f y⟫ = across x y := by
  rw [across, ← inner_move (IndexRelabelling.join f g ne) (move IndexRelabelling.odd x), move_move, move_move, IndexRelabelling.odd_trans_join,
    IndexRelabelling.even_trans_join]

theorem across_comm : across x y = across y x := by
  rw [across, inner_comm, inner_move_move _ _ fun m n => by simp; omega]

def halve : RealFiltration (G.Red h) := (2⁻¹ : ℝ≥0) • (move IndexRelabelling.even x ∔ move IndexRelabelling.odd x)

theorem across_halve : across y (halve x) = across y x := by
  have eq : move IndexRelabelling.even (halve x) =
      (2⁻¹ : ℝ≥0) • (move IndexRelabelling.even (move IndexRelabelling.even x) ∔ move IndexRelabelling.even (move IndexRelabelling.odd x)) := by
    simp only [halve, move, IsDimensionScalingReading.filt_smul, IsDimensionScalingReading.filt_coneAdd]
  rw [across, eq, EuclideanCone.inner_smul_right, inner_coneAdd_of_distributes, move_move, move_move,
    inner_move_move _ _ fun m n => by simp; omega, inner_move_move _ _ fun m n => by simp; omega]
  · push_cast; ring
  · exact fun a b c => distributes_iff.2 (Red.ext (G.distributes_rename_lat _ _ _).inf_sup)

theorem norm_halve : ‖halve x‖ ^ 2 = (‖x‖ ^ 2 + across x x) / 2 := by
  rw [halve, EuclideanCone.norm_smul, mul_pow, norm_coneAdd_sq, norm_move, norm_move, inner_comm, across]
  push_cast; ring

theorem halve_const (c : ℝ) : halve (const c : RealFiltration (G.Red h)) = const c := by
  have : (const c : RealFiltration (G.Red h)) ∔ const c = const (c + c) := by
    ext a : 1; simp [RealFiltration.coneAdd_const, RealFiltration.step_translate, RealFiltration.step_const]
  simp only [halve, move, IsDimensionScalingReading.filt_const, this, RealFiltration.smul_const]
  congr 1; push_cast; ring

theorem halve_mono : Monotone (halve (G := G) (h := h)) := fun _ _ le =>
  RealFiltration.smul_le_smul_of_le _
    (RealFiltration.coneAdd_mono (IsDimensionScalingReading.filt_mono _ le) (IsDimensionScalingReading.filt_mono _ le))

theorem across_iterate (n : ℕ) : across y (halve^[n] x) = across y x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', across_halve, ih]

theorem across_iterate_iterate (m n : ℕ) : across (halve^[m] x) (halve^[n] x) = across x x := by
  rw [across_iterate, across_comm, across_iterate]

theorem tendsto_norm_iterate : Tendsto (fun n => ‖halve^[n] x‖ ^ 2) atTop (𝓝 (across x x)) := by
  have eq (n : ℕ) : ‖halve^[n] x‖ ^ 2 = across x x + 2⁻¹ ^ n * (‖x‖ ^ 2 - across x x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', norm_halve, ih, across_iterate_iterate]; ring
  simpa only [eq, zero_mul, add_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num)
    (by norm_num)).mul_const (‖x‖ ^ 2 - across x x)).const_add (across x x)

theorem tendsto_dist_iterate {ι : Type*} {l : Filter ι} {m n : ι → ℕ} (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) :
    Tendsto (fun i => dist (move IndexRelabelling.odd (halve^[m i] x)) (move IndexRelabelling.even (halve^[n i] x))) l (𝓝 0) := by
  convert ((((tendsto_norm_iterate x).comp hm).add ((tendsto_norm_iterate x).comp hn)).sub_const
    (2 * across x x)).sqrt using 2 with i
  · rw [← Real.sqrt_sq dist_nonneg, dist_sq_eq, norm_move, norm_move, ← across, across_iterate_iterate]; rfl
  · simp [two_mul]

theorem exists_invariant {x : RealFiltration (G.Red h)} {a b : ℝ} (ge : const a ≤ x) (le : x ≤ const b) :
    ∃ y, const a ≤ y ∧ y ≤ const b ∧ move IndexRelabelling.odd y = move IndexRelabelling.even y ∧ ∀ z, across z y = across z x := by
  have cauchy : CauchySeq fun n => halve^[n] x := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    have := (tendsto_dist_iterate x tendsto_fst tendsto_fst).add (tendsto_dist_iterate x tendsto_fst tendsto_snd)
    rw [add_zero] at this
    exact squeeze_zero (fun _ => dist_nonneg) (fun p => (dist_move ..).ge.trans (dist_triangle_left ..)) this
  obtain ⟨y, lim⟩ := cauchySeq_tendsto_of_complete cauchy
  have moved (f) := ((continuous_move f).tendsto y).comp lim
  refine ⟨y, ge_of_tendsto' lim fun n => ?_, le_of_tendsto' lim fun n => ?_, ?_, fun z => ?_⟩
  · exact (Function.iterate_fixed (halve_const a) n).ge.trans (halve_mono.iterate n ge)
  · exact (halve_mono.iterate n le).trans (Function.iterate_fixed (halve_const b) n).le
  · exact dist_eq_zero.1 (tendsto_nhds_unique ((moved _).dist (moved _)) (tendsto_dist_iterate x tendsto_id tendsto_id))
  · have : Continuous (across z) := by unfold across; fun_prop
    exact tendsto_nhds_unique ((this.tendsto y).comp lim) (tendsto_const_nhds.congr fun n => (across_iterate ..).symm)

theorem val_inf_window {L : Type*} [Lattice L] [ValuedLattice L] {N U X : L} (ge : N ≤ X) (le : X ≤ U) (Z : L) :
    val ((Z ⊓ U ⊔ N) ⊓ X) = val (X ⊓ Z) + relVal N Z := by
  have := val_sup_add_val_inf N (X ⊓ Z)
  rw [← inf_assoc, inf_of_le_left ge] at this
  rw [sup_comm, sup_inf_assoc_of_le _ ge, inf_assoc, inf_of_le_right le, inf_comm Z, relVal]
  linarith

end Position

namespace Ground

open Position

variable {Λ : DepthSpace} {G : Ground Λ} {δ : Λ} {Y : G.Lat}

theorem rename_lat_eq_of_odd_eq_even (h : (G.rename IndexRelabelling.odd).lat Y = (G.rename IndexRelabelling.even).lat Y) (f : ℕ ↪ ℕ) :
    (G.rename f).lat Y = Y := by
  have := congrArg (G.rename (IndexRelabelling.join (f.trans IndexRelabelling.even) IndexRelabelling.odd fun m n => by simp; omega)).lat h
  rw [rename_rename_lat, rename_rename_lat, IndexRelabelling.odd_trans_join, IndexRelabelling.even_trans_join, h, ← rename_rename_lat] at this
  exact le_antisymm ((Embedding.lat_le_lat _).1 this.ge) ((Embedding.lat_le_lat _).1 this.le)

theorem exists_scalars {h : 0 < δ} (Y : G.Red h) : ∃ Q : ℝ → G.Red h, Antitone Q ∧
    (∀ θ f, (G.rename f).lat (Q θ).lat = (Q θ).lat) ∧
    ∀ Z, val (G.tensor.lat Y.lat G.o ⊓ G.tensor.lat G.o Z) = ∫ θ in (0 : ℝ)..1, val ((Q θ).lat ⊓ Z) := by
  obtain ⟨y, ge, le, fixed, eq⟩ := exists_invariant (x := .indicator Y) (a := 0) (b := 1)
    (RealFiltration.const_le_iff.2 fun a ha => by simp [RealFiltration.step_indicator, ha])
    (RealFiltration.le_const_iff.2 fun a ha => by grind [RealFiltration.step_indicator])
  refine ⟨y.step, y.antitone_step, fun θ => rename_lat_eq_of_odd_eq_even congr((($fixed).step θ).lat), fun Z => ?_⟩
  have int : IntervalIntegrable (fun θ => val ((y.step θ).lat ⊓ Z)) volume 0 1 :=
    Antitone.intervalIntegrable fun _ _ le => val_mono (inf_le_inf_right _ (y.antitone_step le))
  have window (X : G.Red h) (Z) : size δ * val (Red.ofLat h Z ⊓ X) =
      val (X.lat ⊓ Z) + (size δ + relVal (-δ +ᵥ G.o) Z) := by
    have := Red.val_lat (Red.ofLat h Z ⊓ X)
    rw [Red.lat_inf, Red.ofLat_lat, val_inf_window X.ge X.le, G.dim_eq] at this
    linarith
  have odd : (G.rename IndexRelabelling.odd).red h (.ofLat h Z) = .ofLat h ((G.rename IndexRelabelling.odd).lat Z) := Red.ext (by simp)
  have rel : relVal (-δ +ᵥ G.o) ((G.rename IndexRelabelling.odd).lat Z) = relVal (-δ +ᵥ G.o) Z := by
    rw [← (G.rename IndexRelabelling.odd).relVal_lat _ Z, Embedding.lat_vadd, Embedding.lat_o]
  have := congrArg (size δ * ·) (eq (.indicator (.ofLat h Z)))
  rw [across, across, ← fixed, inner_move, RealFiltration.inner_indicator_eq_lovasz_val_inf,
    Pairing.lovasz_eq_intervalIntegral (lipschitzWith_val_inf _) zero_le_one ge le] at this
  simp only [move, IsDimensionScalingReading.filt_indicator, RealFiltration.inner_indicator_indicator, odd, zero_mul, zero_add,
    inf_bot_eq, Red.val_bot, sub_zero, ← intervalIntegral.integral_const_mul, window, rel] at this
  rw [intervalIntegral.integral_add int intervalIntegrable_const] at this
  simpa [G.lat_unit, G.unit_lat] using this.symm

end Ground

end FontaineMazurTheory
