import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.Unipotent
import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.Torus
import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.HaarMeasure

noncomputable section

open MeasureTheory Set Function ProbabilityTheory
open scoped ENNReal
open LocalHarmonicAnalysis.FlathNumberField (φK)

namespace FontaineMazurTheory.Automorphy

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {u : G K n} {S A : Set (G K n)}

theorem rat_upper (q : Fin n → Fin n → K) : rat K (upper q) = upper fun i j => φK K (q i j) := map_upper _ q

theorem rat_mem_unipotent {γ : GL (Fin n) K} (h : γ ∈ unipotent n K) : rat K γ ∈ unipotent n (Adele K) :=
  map_mem_unipotent _ h

namespace Nil

abbrev Pos (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def spread (x : Pos n → Adele K) (i j : Fin n) : Adele K := if h : i < j then x ⟨(i, j), h⟩ else 0

def entries (g : G K n) (p : Pos n) : Adele K := g.val p.1.1 p.1.2

@[fun_prop] theorem continuous_spread : Continuous (spread (K := K) (n := n)) :=
  continuous_pi fun i => continuous_pi fun j => by unfold spread; split_ifs <;> fun_prop

@[fun_prop] theorem continuous_entries : Continuous (entries (K := K) (n := n)) :=
  continuous_pi fun _ => Units.continuous_val.matrix_elem _ _

theorem measurable_chart : Measurable fun x : Pos n → Adele K => upper (spread x) := Continuous.measurable (by fun_prop)

theorem chart_entries (h : u ∈ unipotent n (Adele K)) : upper (spread (entries u)) = u := (upper_congr (x := spread (entries u)) (y := u.val) fun _ _ lt => by exact dif_pos lt).trans (upper_val h)

theorem entries_chart (x : Pos n → Adele K) : entries (upper (spread x)) = x :=
  funext fun p => (if_pos p.2).trans (dif_pos p.2)

variable (K n) in
def box : Set (G K n) := entries ⁻¹' univ.pi fun _ => RankinSelbergTheory.AdeleFundamentalDomain K

theorem measurableSet_box : MeasurableSet (box K n) := continuous_entries.measurable <| .univ_pi fun _ =>
  (ZSpan.fundamentalDomain_measurableSet _).prod AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.measurableSet

def reducer (x : Fin n → Fin n → Adele K) (i j : Fin n) : K :=
  (RankinSelbergTheory.existsUnique_add_mem_DA (x i j + ∑ l : Finset.Ioo i j, φK K (reducer x i l.1) * x l.1 j)).choose
termination_by j.val
decreasing_by all_goals exact (Finset.mem_Ioo.1 l.2).2

theorem existsUnique_box (h : u ∈ unipotent n (Adele K)) : ∃! γ : unipotent n K, rat K γ.1 * u ∈ box K n := by
  obtain ⟨x, rfl⟩ := mem_unipotent_iff_exists.1 h
  have mem (q : Fin n → Fin n → K) : rat K (upper q) * upper x ∈ box K n ↔
      ∀ i j, i < j → φK K (q i j) + (x i j + ∑ l ∈ Finset.Ioo i j, φK K (q i l) * x l j) ∈ RankinSelbergTheory.AdeleFundamentalDomain K := by
    simp +contextual only [box, mem_preimage, mem_univ_pi, Subtype.forall, Prod.forall, entries, rat_upper,
      upper_mul_upper_apply, add_assoc]
  have good (i j : Fin n) :
      φK K (reducer x i j) + (x i j + ∑ l ∈ Finset.Ioo i j, φK K (reducer x i l) * x l j) ∈ RankinSelbergTheory.AdeleFundamentalDomain K := by
    rw [← Finset.sum_coe_sort, reducer]
    exact (RankinSelbergTheory.existsUnique_add_mem_DA _).choose_spec.1
  refine ⟨⟨_, upper_mem (reducer x)⟩, (mem _).2 fun i j _ => good i j, fun ⟨γ, hγ⟩ k => ?_⟩
  obtain ⟨q, rfl⟩ := mem_unipotent_iff_exists.1 hγ
  refine Subtype.ext (upper_congr fun i j => ?_)
  induction j using WellFoundedLT.induction with | _ j ih => ?_
  refine fun lt => (RankinSelbergTheory.existsUnique_add_mem_DA _).unique ((mem q).1 k i j lt) ?_
  rw [Finset.sum_congr rfl fun l hl => by rw [ih l (Finset.mem_Ioo.1 hl).2 (Finset.mem_Ioo.1 hl).1]]
  exact good i j

theorem measurePreserving_select : MeasurePreserving (fun x (p : Pos n) => x p.1.1 p.1.2) (matrixMeasure K n)
    (.pi fun _ => torusMeasure K) := by
  have m : Measurable fun (x : Fin n → Fin n → Adele K) (p : Pos n) => x p.1.1 p.1.2 := by fun_prop
  refine ⟨m, (Measure.pi_eq fun A hA => ?_).symm⟩
  have eq : (fun (x : Fin n → Fin n → Adele K) (p : Pos n) => x p.1.1 p.1.2) ⁻¹' univ.pi A =
      univ.pi fun i => univ.pi fun j => if h : i < j then A ⟨(i, j), h⟩ else univ := by
    ext x; simp [mem_dite]
  simp only [Measure.map_apply m (.univ_pi hA), eq, matrixMeasure, Measure.pi_pi, apply_dite (torusMeasure K), measure_univ]
  rw [← Fintype.prod_prod_type', Fintype.prod_dite]
  simp

end Nil

open Nil

variable (K n) in
def unipotentMeasure : Measure (G K n) := (Measure.pi fun _ : Pos n => adeleMeasure K).map fun x => upper (spread x)

instance sFinite_unipotentMeasure : SFinite (unipotentMeasure K n) := by unfold unipotentMeasure; infer_instance

theorem ae_mem_unipotent : ∀ᵐ u ∂unipotentMeasure K n, u ∈ unipotent n (Adele K) :=
  (ae_map_iff measurable_chart.aemeasurable isClosed_unipotent.measurableSet).2 (.of_forall fun _ => upper_mem _)

private theorem keeps {T : G K n → G K n} (c : Continuous T)
    (φ : (Fin n → Fin n → Adele K) → Fin n → Fin n → Adele K) (eq : ∀ x, T (upper x) = upper (x + φ x))
    (dep : ∀ x y (i j : Fin n), (∀ a b : Fin n, b.val - a < j.val - i → x a b = y a b) → φ x i j = φ y i j) :
    MeasurePreserving T (unipotentMeasure K n) (unipotentMeasure K n) := by
  have val (x : Pos n → Adele K) (p : Pos n) : entries (T (upper (spread x))) p = x p + φ (spread x) p.1.1 p.1.2 := by
    simp [eq, entries, upper_apply, spread, p.2]
  have same (p q : Pos n) (le : p.1.2.val - p.1.1 ≤ q.1.2.val - q.1.1) (x t) :
      φ (spread (update x q t)) p.1.1 p.1.2 = φ (spread x) p.1.1 p.1.2 :=
    dep _ _ _ _ fun a b lt => dite_congr rfl (fun _ => update_of_ne (by rintro rfl; exact lt.not_ge le) _ _) fun _ => rfl
  refine MeasurePreserving.of_semiconj ⟨measurable_chart, rfl⟩ (measurePreserving_triangular
    (T := fun x => entries (T (upper (spread x)))) (fun p => p.1.2.val - p.1.1) (Continuous.measurable (by fun_prop))
    (fun p q ne le x t => ?_) fun p x => ?_) (fun x => chart_entries (eq _ ▸ upper_mem _)) c.measurable
  · simp only [val, same p q le, update_of_ne ne]
  · simp only [val, same p p le_rfl, update_self]
    exact measurePreserving_add_right _ _

theorem unipotentMeasure_mul_left (h : u ∈ unipotent n (Adele K)) :
    MeasurePreserving (u * ·) (unipotentMeasure K n) (unipotentMeasure K n) := by
  obtain ⟨a, rfl⟩ := mem_unipotent_iff_exists.1 h
  refine keeps (by fun_prop) (fun x i j => a i j + ∑ l ∈ Finset.Ioo i j, a i l * x l j)
    (fun x => (upper_mul_upper ..).trans (upper_congr fun _ _ _ => by simp only [Pi.add_apply]; ring)) fun x y i j e => ?_
  exact congrArg _ (Finset.sum_congr rfl fun l hl => by rw [e l j (by rw [Finset.mem_Ioo] at hl; omega)])

theorem unipotentMeasure_mul_right (h : u ∈ unipotent n (Adele K)) :
    MeasurePreserving (· * u) (unipotentMeasure K n) (unipotentMeasure K n) := by
  obtain ⟨a, rfl⟩ := mem_unipotent_iff_exists.1 h
  refine keeps (by fun_prop) (fun x i j => a i j + ∑ l ∈ Finset.Ioo i j, x i l * a l j)
    (fun x => (upper_mul_upper ..).trans (upper_congr fun _ _ _ => add_assoc ..)) fun x y i j e => ?_
  exact congrArg _ (Finset.sum_congr rfl fun l hl => by rw [e i l (by rw [Finset.mem_Ioo] at hl; omega)])

@[fun_prop] theorem measurable_upper : Measurable (upper : _ → G K n) := continuous_upper.measurable

theorem map_upper_matrixMeasure : (matrixMeasure K n).map upper = (unipotentMeasure K n).restrict (box K n) := by
  rw [unipotentMeasure, Measure.restrict_map measurable_chart measurableSet_box]
  simp only [box, preimage_preimage, entries_chart, preimage_id', Measure.restrict_pi_pi, ← torusMeasure_eq]
  rw [← measurePreserving_select.map_eq, Measure.map_map measurable_chart measurePreserving_select.1]
  exact congrArg (Measure.map · _) (funext fun x => upper_congr fun i j lt => by simp [spread, lt])

theorem tiles_matrixMeasure : Tiles (unipotent n K) ((matrixMeasure K n).map upper) (unipotentMeasure K n) :=
  map_upper_matrixMeasure (K := K) ▸ tiles_restrict measurableSet_box (ae_mem_unipotent.mono fun _ => existsUnique_box)
    fun _ h => unipotentMeasure_mul_left (rat_mem_unipotent h)

variable (K n) in
theorem exists_isCompact_unipotent : ∃ C : Set (G K n), IsCompact C ∧
    ∀ u ∈ unipotent n (Adele K), ∃ γ ∈ unipotent n K, rat K γ * u ∈ C := by
  obtain ⟨C, c, le⟩ := RankinSelbergTheory.exists_isCompact_superset_DV (K := K) (ι := Pos n)
  refine ⟨_, c.image (continuous_upper.comp continuous_spread), fun u h => ?_⟩
  obtain ⟨γ, mem, -⟩ := existsUnique_box h
  exact ⟨γ, γ.2, _, le mem, chart_entries (mul_mem (rat_mem_unipotent γ.2) h)⟩

theorem FixedBy.integral_upper_mul {f : G K n → ℂ} (h : FixedBy (unipotent n K) f) (hf : Measurable f)
    (hu : u ∈ unipotent n (Adele K)) : ∫ x, f (upper x * u) ∂matrixMeasure K n = ∫ x, f (upper x) ∂matrixMeasure K n := by
  have t := tiles_matrixMeasure.mul_right u
  rw [(unipotentMeasure_mul_right hu).map_eq] at t
  have e := (t.identDistrib tiles_matrixMeasure h hf).integral_eq
  rwa [(measurableEmbedding_mulRight u).integral_map, integral_map measurable_upper.aemeasurable hf.aestronglyMeasurable,
    integral_map measurable_upper.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))] at e

theorem unipotentMeasure_domain (m : MeasurableSet S) (hS : FixedBy (unipotent n K) (· ∈ S)) (g : G K n) :
    unipotentMeasure K n {u | u * g ∈ domain (unipotent n K) ∩ S} = matrixMeasure K n {x | upper x * g ∈ S} := by
  have e := (tiles_matrixMeasure.mul_right g).measure_eq m hS
  simp only [(measurableEmbedding_mulRight g).map_apply, Measure.map_apply measurable_upper (measurable_mul_const g m)] at e
  exact e.symm

theorem unipotentMeasure_domain_eq_one (g : G K n) : unipotentMeasure K n {u | u * g ∈ domain (unipotent n K)} = 1 := by
  simpa using unipotentMeasure_domain .univ (fun _ _ _ => rfl) g

instance isInvInvariant_unipotentMeasure : (unipotentMeasure K n).IsInvInvariant := by
  refine ⟨Measure.ext_of_lintegral _ fun f hf => (lintegral_map hf measurable_inv).trans ?_⟩
  obtain ⟨b, hb, one⟩ : ∃ b : G K n → ℝ≥0∞, Measurable b ∧ ∫⁻ x, b x ∂unipotentMeasure K n = 1 :=
    ⟨_, measurable_one.indicator (measurableSet_domain (Γ := unipotent n K)),
      (lintegral_indicator_one measurableSet_domain).trans (by simpa using unipotentMeasure_domain_eq_one (1 : G K n))⟩
  set ν := unipotentMeasure K n
  calc ∫⁻ y, f y⁻¹ ∂ν = ∫⁻ y, ∫⁻ x, f y⁻¹ * b (x * y) ∂ν ∂ν := lintegral_congr_ae <| ae_mem_unipotent.mono fun y h => by
        dsimp only
        rw [lintegral_const_mul _ (by fun_prop), (unipotentMeasure_mul_right h).lintegral_comp hb, one, mul_one]
    _ = ∫⁻ x, ∫⁻ y, f (y⁻¹ * x) * b y ∂ν ∂ν := (lintegral_lintegral_swap (by fun_prop)).trans <|
        lintegral_congr_ae <| ae_mem_unipotent.mono fun x h => by
          simpa using (unipotentMeasure_mul_left h).lintegral_comp (f := fun y => f (y⁻¹ * x) * b y) (by fun_prop)
    _ = ∫⁻ y, (∫⁻ x, f x ∂ν) * b y ∂ν := (lintegral_lintegral_swap (by fun_prop)).trans <|
        lintegral_congr_ae <| ae_mem_unipotent.mono fun y h => by
          dsimp only
          rw [lintegral_mul_const _ (by fun_prop), (unipotentMeasure_mul_left (inv_mem h)).lintegral_comp hf]
    _ = _ := by rw [lintegral_const_mul _ hb, one, mul_one]

theorem lintegral_unipotentMeasure (m : MeasurableSet A) :
    ∫⁻ g, unipotentMeasure K n {u | u * g ∈ A} ∂quotientMeasure (unipotent n K) = groupMeasure K n A := by
  have swap {A : Set (G K n)} (m : MeasurableSet A) (B) :
      ∫⁻ g in B, unipotentMeasure K n {u | u * g ∈ A} ∂groupMeasure K n =
        ∫⁻ u, groupMeasure K n ((u * ·) ⁻¹' A ∩ B) ∂unipotentMeasure K n :=
    (Measure.prod_apply_symm (measurable_mul m)).symm.trans <| (Measure.prod_apply (measurable_mul m)).trans <|
      lintegral_congr fun u => Measure.restrict_apply (measurable_const_mul u m)
  have e := swap (measurableSet_domain (Γ := unipotent n K)) A
  simp only [unipotentMeasure_domain_eq_one, setLIntegral_one] at e
  rw [swap m, e, ← lintegral_inv_eq_self]
  refine lintegral_congr fun u => ?_
  rw [← measure_preimage_mul _ u]
  congr 1; ext g; simp [and_comm]

theorem FixedBy.integral_integral_upper {f : G K n → ℂ} (h : FixedBy (unipotent n K) f) (hf : Measurable f)
    (int : Integrable f (quotientMeasure (unipotent n K))) :
    ∫ g, ∫ x, f (upper x * g) ∂matrixMeasure K n ∂quotientMeasure (unipotent n K) =
      ∫ g, f g ∂quotientMeasure (unipotent n K) := by
  have mul : Measurable fun p : G K n × (Fin n → Fin n → Adele K) => upper p.2 * p.1 := by fun_prop
  have same := h.identDistrib hf (μ' := quotientMeasure (unipotent n K))
    (μ := ((quotientMeasure (unipotent n K)).prod (matrixMeasure K n)).map fun p => upper p.2 * p.1) fun S m hS => by
      rw [Measure.map_apply mul m, Measure.prod_apply (mul m), (tiles_quotientMeasure _).measure_eq m hS,
        ← lintegral_unipotentMeasure (measurableSet_domain.inter m)]
      exact lintegral_congr fun g => (unipotentMeasure_domain m hS g).symm
  rw [← same.integral_eq, integral_map mul.aemeasurable hf.aestronglyMeasurable]
  exact (integral_prod _ ((same.integrable_iff.2 int).comp_measurable mul)).symm

end FontaineMazurTheory.Automorphy
