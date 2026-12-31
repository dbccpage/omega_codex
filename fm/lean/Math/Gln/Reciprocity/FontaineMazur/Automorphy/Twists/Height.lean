import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.InnerOuterParts
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

open NumberField Matrix MeasureTheory Filter Topology Real
open UnitaryLift (GG OddUnitaryBorelRadical UQ mG uG uX mat whittakerArgument rationalPointsToAdelic₂)
open UnitaryWhittaker (ht)
open UnitaryWhittaker.AdelicUnitaryHeight (one_le_ht)
open LocalHarmonicAnalysis.FlathNumberField (LogIdeleNorm φK)
open AutomorphicRepresentationsGL (dK)
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Twists

open Geometry

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {M r : ℕ} {g k u : UnitaryLift.AdelicOddUnitary E r}

def logHt (g : UnitaryLift.AdelicOddUnitary E r) : ℝ := log (ht g.1)

def modHt (g : UnitaryLift.AdelicOddUnitary E r) : ℝ := ⨅ u : OddUnitaryBorelRadical r (Adele E), logHt (u.1 * g)

theorem ht_pos (g : UnitaryLift.AdelicOddUnitary E r) : 0 < ht g.1 := one_pos.trans_le (one_le_ht _)

theorem exp_logHt (g : UnitaryLift.AdelicOddUnitary E r) : exp (logHt g) = ht g.1 := exp_log (ht_pos g)

theorem logHt_nonneg (g : UnitaryLift.AdelicOddUnitary E r) : 0 ≤ logHt g := log_nonneg (one_le_ht _)

theorem logHt_mul_le (g k : UnitaryLift.AdelicOddUnitary E r) : logHt (g * k) ≤ logHt g + logHt k := by
  rw [← exp_le_exp, exp_add]; simp only [exp_logHt]; exact UnitaryWhittaker.AdelicUnitaryHeight.ht_mul ..

theorem logHt_inv (hE : UnitaryLift.Unr E) (g : UnitaryLift.AdelicOddUnitary E r) : logHt g⁻¹ = logHt g :=
  congrArg log ((UnitaryWhittaker.tMeas' E _ _ (UnitaryWhittaker.unitaryDatumG E r) hE).1 g)

@[fun_prop] theorem continuous_logHt : Continuous (logHt : UnitaryLift.AdelicOddUnitary E r → ℝ) :=
  (UnitaryWhittaker.AdelicUnitaryHeight.ht_cont.comp continuous_subtype_val).log fun g => (ht_pos g).ne'

theorem modHt_le (hu : u ∈ OddUnitaryBorelRadical r (Adele E)) (g : UnitaryLift.AdelicOddUnitary E r) : modHt g ≤ logHt (u * g) :=
  ciInf_le (f := fun u : OddUnitaryBorelRadical r (Adele E) => logHt (u.1 * g)) ⟨0, by rintro _ ⟨u, rfl⟩; exact logHt_nonneg _⟩ ⟨u, hu⟩

theorem modHt_le_logHt (g : UnitaryLift.AdelicOddUnitary E r) : modHt g ≤ logHt g := by simpa using modHt_le (one_mem _) g

theorem le_modHt {c : ℝ} (h : ∀ u ∈ OddUnitaryBorelRadical r (Adele E), c ≤ logHt (u * g)) : c ≤ modHt g := le_ciInf fun u => h u.1 u.2

theorem modHt_nonneg (g : UnitaryLift.AdelicOddUnitary E r) : 0 ≤ modHt g := le_modHt fun _ _ => logHt_nonneg _

theorem modHt_lt {c : ℝ} : modHt g < c ↔ ∃ u ∈ OddUnitaryBorelRadical r (Adele E), logHt (u * g) < c :=
  ⟨fun h => by by_contra! k; exact h.not_ge (le_modHt k), fun ⟨_, hu, h⟩ => (modHt_le hu g).trans_lt h⟩

theorem exists_modHt (g : UnitaryLift.AdelicOddUnitary E r) : ∃ u ∈ OddUnitaryBorelRadical r (Adele E), logHt (u * g) < modHt g + 1 := modHt_lt.1 (lt_add_one _)

theorem modHt_unipotent_mul (hu : u ∈ OddUnitaryBorelRadical r (Adele E)) (g : UnitaryLift.AdelicOddUnitary E r) : modHt (u * g) = modHt g :=
  le_antisymm (le_modHt fun w hw => by simpa [mul_assoc] using modHt_le (mul_mem hw (inv_mem hu)) (u * g))
    (le_modHt fun w hw => mul_assoc w u g ▸ modHt_le (mul_mem hw hu) g)

theorem modHt_mul_le (g k : UnitaryLift.AdelicOddUnitary E r) : modHt (g * k) ≤ modHt g + logHt k :=
  sub_le_iff_le_add.1 <| le_modHt fun u hu => by linarith [mul_assoc u g k ▸ modHt_le hu (g * k), logHt_mul_le (u * g) k]

theorem le_modHt_mul (hE : UnitaryLift.Unr E) (g k : UnitaryLift.AdelicOddUnitary E r) : modHt g ≤ modHt (g * k) + logHt k := by
  simpa [logHt_inv hE] using modHt_mul_le (g * k) k⁻¹

theorem isOpen_modHt_lt (c : ℝ) : IsOpen {g : UnitaryLift.AdelicOddUnitary E r | modHt g < c} := by
  simp only [modHt_lt, Set.setOf_exists]
  exact isOpen_iUnion fun u => isOpen_const.and (isOpen_lt (by fun_prop) continuous_const)

theorem mat_rationalPoint (γ : GG r E) (i j) : mat (rationalPointsToAdelic₂ γ) i j = φK E (mat γ i j) := rfl

theorem rationalPoint_leviElement (γ : GL (Fin r) E) : rationalPointsToAdelic₂ (mG γ) = mG (rat E γ) := UnitaryLift.mapOddUnitary_oddLevi ..

theorem rationalPoint_mem_unipotentRadical_iff {wt : UnitaryLift.OddUnitaryIndex r → ℤ} {γ : GG r E} :
    rationalPointsToAdelic₂ γ ∈ UnitaryLift.unitaryUnipotentRadical (UnitaryLift.OddFormMatrix r (Adele E)) wt ↔ γ ∈ UnitaryLift.unitaryUnipotentRadical (UnitaryLift.OddFormMatrix r E) wt := by
  refine ⟨fun h => UnitaryLift.mem_unitaryRadical_iff.2 fun a b le => (φK E).injective ((UnitaryLift.mem_unitaryRadical_iff.1 h a b le).trans ?_),
    UnitaryLift.mapUnitary_mem_unitaryRadical _ UnitaryLift.φK_star (UnitaryLift.oddFormMatrix_map _)⟩
  simp [Matrix.one_apply, apply_ite (φK E)]

private theorem exists_near_compact {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
    {Γ U : Subgroup H} {ν D} (h : SymplecticTransfer.IsQ Γ U ν D) {f : H → ℝ} (cont : Continuous f) (sub : ∀ x y, f (x * y) ≤ f x + f y) :
    ∃ C, ∀ u ∈ U, ∃ γ ∈ Γ, γ ∈ U ∧ f (γ * u) ≤ C := by
  obtain ⟨haar, fd, -, K, hK, le⟩ := h
  obtain ⟨C, hC⟩ := hK.bddAbove_image (cont.comp continuous_subtype_val).continuousOn
  refine ⟨C + (f 1 + 1), fun u hu => ?_⟩
  obtain ⟨x, ⟨γ, hγ⟩, hx⟩ := (Measure.dense_of_ae fd.ae_covers).exists_mem_open
    (U := {x | f (x.1⁻¹ * u) < f 1 + 1}) (isOpen_lt (by fun_prop) continuous_const) ⟨⟨u, hu⟩, by simp⟩
  refine ⟨γ.1.1, γ.2, γ.1.2, ?_⟩
  rw [show γ.1.1 * u = γ.1.1 * x.1 * (x.1⁻¹ * u) by group]
  exact (sub ..).trans (add_le_add (hC ⟨_, le hγ, rfl⟩) (le_of_lt hx))

theorem exists_reduce_radical (hE : UnitaryLift.Unr E) (wt : UnitaryLift.OddUnitaryIndex r → ℤ) (neg : ∀ i, wt ((UnitaryWhittaker.unitaryDatumG E r).τ i) = -wt i)
    (mono : ∀ i j, (UnitaryWhittaker.unitaryDatumG E r).wt i ≤ (UnitaryWhittaker.unitaryDatumG E r).wt j → wt i ≤ wt j) :
    ∃ C, ∀ u ∈ UnitaryLift.unitaryUnipotentRadical (UnitaryLift.OddFormMatrix r (Adele E)) wt, ∃ δ ∈ UnitaryLift.unitaryUnipotentRadical (UnitaryLift.OddFormMatrix r E) wt, logHt (rationalPointsToAdelic₂ δ * u) ≤ C := by
  obtain ⟨⟨ν, D, h⟩, -⟩ := (UnitaryWhittaker.tMeas' E _ _ (UnitaryWhittaker.unitaryDatumG E r) hE).2.2.2.2 wt neg mono
  obtain ⟨C, hC⟩ := exists_near_compact h continuous_logHt logHt_mul_le
  rw [← UnitaryWhittaker.Pl.ΓG_eq] at hC
  refine ⟨C, fun u hu => ?_⟩
  obtain ⟨_, ⟨δ, rfl⟩, mem, le⟩ := hC u hu
  exact ⟨δ, rationalPoint_mem_unipotentRadical_iff.1 mem, le⟩

variable (E r) in
theorem exists_sum_logHt_le : ∃ (κ : ℕ) (C : ℝ), ∀ s : Finset (GG r E), ∑ γ ∈ s, exp (-(κ * logHt (rationalPointsToAdelic₂ γ))) ≤ C := by
  obtain ⟨C, ρ, h⟩ := UnitaryWhittaker.AdelicUnitaryHeight.ht_count (E := E) (ι := UnitaryLift.OddUnitaryIndex r)
  obtain ⟨κ, hκ⟩ := exists_nat_gt ρ
  have sum := (summable_exp_nat_mul_iff.2 (sub_neg.2 hκ)).mul_left (|C| * exp ρ)
  refine ⟨κ, _, fun s => le_trans ?_ (sum.sum_le_tsum (s.image fun γ => ⌊logHt (rationalPointsToAdelic₂ γ)⌋₊) fun _ _ => by positivity)⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ => ⌊logHt (rationalPointsToAdelic₂ γ)⌋₊) fun _ => Finset.mem_image_of_mem _]
  refine Finset.sum_le_sum fun j _ => ?_
  obtain ⟨fin, card⟩ := h (exp (j + 1)) (one_le_exp (by positivity))
  have le : (({γ ∈ s | ⌊logHt (rationalPointsToAdelic₂ γ)⌋₊ = j} : Finset _).card : ℝ) ≤ |C| * exp (j + 1) ^ ρ := by
    refine le_trans ?_ (card.trans (by gcongr; exact le_abs_self C))
    rw [← Set.ncard_coe_finset, Nat.cast_le]
    refine Set.ncard_le_ncard_of_injOn Subtype.val (fun γ hγ => ?_) Subtype.val_injective.injOn fin
    exact (exp_logHt (rationalPointsToAdelic₂ γ)).ge.trans (exp_le_exp.2 ((Finset.mem_filter.1 hγ).2 ▸ Nat.lt_floor_add_one _).le)
  refine (Finset.sum_le_card_nsmul _ _ (exp (-(κ * j))) fun γ hγ => ?_).trans ?_
  · rw [← (Finset.mem_filter.1 hγ).2]; gcongr; exact Nat.floor_le (logHt_nonneg _)
  · grw [nsmul_eq_mul, le, ← exp_mul, mul_assoc, mul_assoc, ← exp_add, ← exp_add]
    exact le_of_eq (by congr 2; ring)

def Distinct {X : Type} (f : X → GG r E) : Prop := ∀ x y, f x * (f y)⁻¹ ∈ OddUnitaryBorelRadical r E → x = y

theorem distinct_out : Distinct fun γ : GG r E ⧸ OddUnitaryBorelRadical r E => γ.out⁻¹ := fun x y h => by
  rw [← x.out_eq', ← y.out_eq']; exact QuotientGroup.eq.2 (by simpa using h)

variable (E r) in
def Counts (κ : ℕ) (C : ℝ) : Prop := ∀ (X : Type) (f : X → GG r E), Distinct f → ∀ (g : UnitaryLift.AdelicOddUnitary E r) (s : Finset X),
  ∑ x ∈ s, exp (-(κ * modHt (rationalPointsToAdelic₂ (f x) * g))) ≤ C

theorem exists_counts (hE : UnitaryLift.Unr E) (r : ℕ) : ∃ κ C, Counts E r κ (exp C) := by
  obtain ⟨κ, C, hC⟩ := exists_sum_logHt_le E r
  obtain ⟨B, hB⟩ := exists_reduce_radical hE (UnitaryLift.wG (SymplecticTransfer.wtB r)) (UnitaryWhittaker.unitaryDatumG E r).neg fun _ _ h => h
  have rep (g : UnitaryLift.AdelicOddUnitary E r) : ∃ δ ∈ OddUnitaryBorelRadical r E, logHt (rationalPointsToAdelic₂ δ * g) ≤ modHt g + (B + 1) := by
    obtain ⟨u, hu, lt⟩ := exists_modHt g
    obtain ⟨δ, hδ, le⟩ := hB u⁻¹ (inv_mem hu)
    refine ⟨δ, hδ, ?_⟩
    rw [show rationalPointsToAdelic₂ δ * g = rationalPointsToAdelic₂ δ * u⁻¹ * (u * g) by group]
    linarith [logHt_mul_le (rationalPointsToAdelic₂ δ * u⁻¹) (u * g)]
  refine ⟨2 * κ, 2 * κ * (B + 1) + C, fun X f hf g s => ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | ne
  · exact (exp_pos _).le
  choose δ hδ le using fun x => rep (rationalPointsToAdelic₂ (f x) * g)
  obtain ⟨y, -, hy⟩ := s.exists_min_image (fun x => modHt (rationalPointsToAdelic₂ (f x) * g)) ne
  have h := (hC (s.image fun x => δ x * f x * (δ y * f y)⁻¹)).trans (show C ≤ exp C by linarith [add_one_le_exp C])
  rw [Finset.sum_image fun x _ z _ e => hf x z <| by
    rw [eq_inv_mul_iff_mul_eq.2 (mul_right_cancel e)]
    simpa [mul_assoc] using mul_mem (inv_mem (hδ x)) (hδ z)] at h
  grw [exp_add, ← h, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  have : logHt (rationalPointsToAdelic₂ (δ x * f x * (δ y * f y)⁻¹)) ≤ 2 * modHt (rationalPointsToAdelic₂ (f x) * g) + 2 * (B + 1) := by
    rw [show rationalPointsToAdelic₂ (δ x * f x * (δ y * f y)⁻¹) = rationalPointsToAdelic₂ (δ x) * (rationalPointsToAdelic₂ (f x) * g) * (rationalPointsToAdelic₂ (δ y) * (rationalPointsToAdelic₂ (f y) * g))⁻¹ by
      simp only [map_mul, map_inv]; group]
    refine (logHt_mul_le ..).trans ?_
    rw [logHt_inv hE]; linarith [le x, le y, hy x hx]
  rw [← exp_add, exp_le_exp]; push_cast
  linarith [mul_le_mul_of_nonneg_left this κ.cast_nonneg]

namespace Counts

variable {κ : ℕ} {C η : ℝ} {X : Type} {f : X → GG r E} {F : X → ℂ}

theorem summable (h : Counts E r κ C) (hf : Distinct f) (η : ℝ) (g : UnitaryLift.AdelicOddUnitary E r) :
    Summable fun x => exp (η - κ * modHt (rationalPointsToAdelic₂ (f x) * g)) := by
  simp only [sub_eq_add_neg, exp_add]
  exact (summable_of_sum_le (fun _ => (exp_pos _).le) (h X f hf g)).mul_left _

theorem norm_tsum_le (h : Counts E r κ (exp C)) (hf : Distinct f)
    (le : ∀ x, ‖F x‖ ≤ exp (η - κ * modHt (rationalPointsToAdelic₂ (f x) * g))) : ‖∑' x, F x‖ ≤ exp (η + C) := by
  refine (tsum_of_norm_bounded (h.summable hf η g).hasSum le).trans ?_
  simp only [sub_eq_add_neg, exp_add, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_le (fun _ => (exp_pos _).le) (h X f hf g)) (exp_pos _).le

end Counts

open UnitaryWhittaker.AdelicUnitaryHeight in
theorem norm_infinite_entry_le (g : UnitaryLift.AdelicOddUnitary E r) (i j) : ‖(mat g i j).1‖ ≤ RR (mat g) :=
  le_add_of_nonneg_of_le zero_le_one <| (Finset.single_le_sum (f := fun j => ‖(mat g i j).1‖) (by simp) (by simp)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ‖(mat g i j).1‖) (fun _ _ => by positivity) (by simp))

open UnitaryWhittaker.AdelicUnitaryHeight in
theorem finite_mulSupport_localHeight (g : UnitaryLift.AdelicOddUnitary E r) : (Function.mulSupport fun v => lw v (fM (mat g))).Finite :=
  let ⟨T, hT⟩ := exists_Off (fM (mat g))
  T.finite_toSet.subset fun _ h => by_contra fun k => h (lw_eq_one_of_not_mem hT k)

open UnitaryWhittaker.AdelicUnitaryHeight in
variable (E r) in
theorem exists_logHt_le_of_entries : ∃ C, ∀ (g k : UnitaryLift.AdelicOddUnitary E r), ∀ c ≥ 0,
    (∀ i j, ∃ a b, ‖(mat k i j).1‖ ≤ exp c * ‖(mat g a b).1‖) →
    (∀ v i j, ∃ a b, ‖at_ v (mat k i j)‖ ≤ max 1 ‖at_ v (mat g a b)‖) → logHt k ≤ C + c + logHt g := by
  refine ⟨log (1 + Fintype.card (UnitaryLift.OddUnitaryIndex r) ^ 2), fun g k c hc arch fin => ?_⟩
  have one := one_le_mul_of_one_le_of_one_le (one_le_exp hc) (one_le_archimedeanEntrySize (mat g))
  have h1 : RR (mat k) ≤ (1 + Fintype.card (UnitaryLift.OddUnitaryIndex r) ^ 2) * exp c * RR (mat g) := by
    have this (i j) : ‖(mat k i j).1‖ ≤ exp c * RR (mat g) :=
      let ⟨a, b, h⟩ := arch i j
      h.trans (mul_le_mul_of_nonneg_left (norm_infinite_entry_le g a b) (exp_pos c).le)
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => this i j
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    rw [RR]; linarith
  have h2 : PP (fM (mat k)) ≤ PP (fM (mat g)) :=
    finprod_le_finprod₀ (finite_mulSupport_localHeight k) (fun _ => zero_le_one.trans (one_le_localHeight ..)) (finite_mulSupport_localHeight g) fun v =>
      localHeight_le (one_le_localHeight ..) fun i j => let ⟨a, b, h⟩ := fin v i j; h.trans (max_le (one_le_localHeight ..) (norm_entry_le_localHeight v (fM (mat g)) a b))
  rw [← exp_le_exp, exp_add, exp_add, exp_logHt, exp_logHt, exp_log (by positivity), ht_eq, ht_eq, ← mul_assoc]
  exact mul_le_mul h1 h2 (zero_le_one.trans (one_le_finiteHeight _)) (zero_le_one.trans ((one_le_archimedeanEntrySize _).trans h1))

omit [IsCMField E] in
theorem norm_one_entry {ι : Type} [DecidableEq ι] (v : Place E) (i j : ι) : ‖(1 : Matrix ι ι (v.adicCompletion E)) i j‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

variable (E M r) in
theorem exists_logHt_innerU_le : ∃ C, ∀ g : UnitaryLift.AdelicOddUnitary E r, logHt (innerU M g) ≤ C + logHt g := by
  obtain ⟨C, h⟩ := exists_logHt_le_of_entries E r
  refine ⟨C + 0, fun g => h g _ 0 le_rfl (fun i j => ⟨i, j, ?_⟩) fun v i j => ⟨i, j, ?_⟩⟩
  · rw [mat, val_innerU, innerPart_entry_fst, exp_zero, one_mul]
  · rw [mat, val_innerU, innerPart_entry]; split_ifs
    exacts [le_max_right .., le_max_of_le_left (norm_one_entry ..)]

omit [IsCMField E] in
theorem finite_norm_at {z : Adele E} (hz : IsUnit z) : (Function.mulSupport fun v => ‖at_ v z‖).Finite := by
  simpa using (IsPrimitive.of_isUnit (x := fun _ : Unit => z) () hz).finite

open UnitaryWhittaker.AdelicUnitaryHeight in
theorem logHt_outerU_le {z : Adele E} (hz : IsUnit z) (one : z.1 = 1) (le : ∀ v, ‖at_ v z‖ ≤ 1)
    (den : ∀ v, ¬Divides v M → ∀ i j, ‖at_ v z‖ * ‖at_ v (mat g i j)‖ ≤ 1) :
    logHt (outerU M g) ≤ logHt (1 : UnitaryLift.AdelicOddUnitary E r) - LogIdeleNorm z := by
  have pos (v) : 0 < ‖at_ v z‖ := norm_pos_iff.2 (hz.map _).ne_zero
  have h1 : RR (mat (outerU M g)) ≤ ht (1 : UnitaryLift.AdelicOddUnitary E r).1 := by
    refine le_trans (le_of_eq ?_) (le_mul_of_one_le_right (zero_le_one.trans (one_le_archimedeanEntrySize (mat (1 : UnitaryLift.AdelicOddUnitary E r)))) (one_le_finiteHeight (fM (mat (1 : UnitaryLift.AdelicOddUnitary E r)))))
    rw [← map_one (outerU M)]
    simp only [RR, mat, val_outerU, outerPart_entry_fst]
  have h2 : PP (fM (mat (outerU M g))) ≤ ∏ᶠ v, ‖at_ v z‖⁻¹ := by
    refine finprod_le_finprod₀ (finite_mulSupport_localHeight _) (fun _ => zero_le_one.trans (one_le_localHeight ..))
      ((finite_norm_at hz).subset fun v h => by simpa using h) fun v => ?_
    have := (one_le_inv₀ (pos v)).2 (le v)
    refine localHeight_le this fun i j => (congrArg norm (outerPart_entry g.1 v i j)).trans_le ?_
    split_ifs with h
    · exact (norm_one_entry ..).trans this
    · simpa using (le_div_iff₀' (pos v)).2 (den v h i j)
  rw [← exp_le_exp, exp_sub, exp_logHt, exp_logHt, ht_eq, exp_logIdeleNorm hz, one]
  rw [finprod_inv_distrib] at h2
  simpa [div_eq_mul_inv] using mul_le_mul h1 h2 (zero_le_one.trans (one_le_finiteHeight _)) (ht_pos _).le

theorem logHt_outerU_le_of_integral (h : ∀ v, ¬Divides v M → ∀ i j, ‖at_ v (mat g i j)‖ ≤ 1) :
    logHt (outerU M g) ≤ logHt (1 : UnitaryLift.AdelicOddUnitary E r) := by
  have zero : LogIdeleNorm (1 : Adele E) = 0 := by simpa using logIdelicNorm_rat (K := E) one_ne_zero
  simpa [zero] using logHt_outerU_le (M := M) (g := g) isUnit_one rfl (by simp) (by simpa only [map_one, norm_one, one_mul])

omit [IsCMField E] in
theorem norm_det_le_one {x : Matrix (Fin r) (Fin r) (Adele E)} {v : Place E} (h : ∀ i j, ‖at_ v (x i j)‖ ≤ 1) :
    ‖at_ v x.det‖ ≤ 1 := by
  rw [det_apply', map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  rw [map_mul, map_intCast, map_prod, norm_mul, norm_prod]
  exact mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one ..) (by positivity)
    (Finset.prod_le_one₀ (by simp) fun _ _ => h ..)

theorem logHeight_leviElement_outerPart_le {y : G E r} (int : IsIntegral (outerPart M y).val) :
    logHt (mG (outerPart M y)) ≤ logHt (1 : UnitaryLift.AdelicOddUnitary E r) + degree (outerPart M y) := by
  have out : outerU M (mG (outerPart M y)) = mG (outerPart M y) := by simp
  have one := outerPart_det_fst (M := M) y
  generalize outerPart M y = y at *
  have le (v) : ‖at_ v (star y.val.det)‖ ≤ 1 := by rw [norm_at_star]; exact norm_det_le_one (int _)
  have adj (v i j) : ‖at_ v y.val.det‖ * ‖at_ v ((y⁻¹).val i j)‖ ≤ 1 := by
    have : y.val.det • (y⁻¹).val = y.val.adjugate := by rw [← smul_one_mul, ← adjugate_mul, Units.mul_inv_cancel_right]
    rw [← norm_mul, ← map_mul, show y.val.det * (y⁻¹).val i j = _ from congrFun₂ this i j, adjugate_apply]
    refine norm_det_le_one fun a b => ?_
    rw [updateRow_apply, Pi.single_apply]; split_ifs
    exacts [by simp, by simp, int ..]
  rw [← out, degree_eq_neg_logIdeleNorm_det, ← UnitaryWhittaker.Red.LK_star_eq, ← sub_eq_add_neg]
  refine logHt_outerU_le (isUnits_det_units y).star (by simp [one]) le fun v _ => ?_
  rw [UnitaryLift.mat_oddLevi]
  generalize (y⁻¹).val = z at adj
  rintro ((i | i) | i) ((j | j) | j) <;> simp
  · exact mul_le_one₀ (le v) (norm_nonneg _) (int v i j)
  · simp only [norm_at_star, adj]
  · simpa using le v

variable (E r) in
theorem exists_logIdeleNorm_minor_le : ∃ C : ℕ, ∀ (g : UnitaryLift.AdelicOddUnitary E r) (f f' : Fin r → UnitaryLift.OddUnitaryIndex r), IsUnit ((mat g).submatrix f f').det →
    LogIdeleNorm ((mat g).submatrix f f').det ≤ C * (logHt g + 1) := by
  refine ⟨dK E * (2 * r + r.factorial), fun g f f' unit => ?_⟩
  obtain ⟨N, pos, le, int⟩ := UnitaryWhittaker.AdelicUnitaryHeight.den (UnitaryWhittaker.AdelicUnitaryHeight.fM (mat g))
  have hg := ht_pos g
  have hN : log N ≤ logHt g := log_le_log (by positivity) (le.trans (UnitaryWhittaker.AdelicUnitaryHeight.finiteHeight_le_height _))
  refine (logIdelicNorm_le (N := N ^ r) (c := r.factorial * ht g.1 ^ r) unit (by positivity) (fun v => ?_) ?_).trans ?_
  · have := norm_det_le_one (x := (N : Adele E) • (mat g).submatrix f f') (v := v) fun i j => int (f i) (f' j) v
    simpa [det_smul] using this
  · rw [det_apply, Prod.fst_sum]
    refine (norm_sum_le_of_le _ (n := fun _ => ht g.1 ^ r) fun σ _ => ?_).trans (by simp [Fintype.card_perm])
    rw [Prod.smul_fst, norm_units_zsmul, Prod.fst_prod]
    rcases r.eq_zero_or_pos with rfl | hr
    · simp [Prod.norm_def, pi_norm_le_iff_of_nonneg]
    refine (Finset.norm_prod_le' _ ⟨⟨0, hr⟩, by simp⟩ _).trans ?_
    exact (Finset.prod_le_prod₀ (by simp) fun i _ => UnitaryWhittaker.AdelicUnitaryHeight.ent_le (g := g.1) (f (σ i)) (f' i)).trans (by simp)
  · push_cast
    rw [mul_assoc, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow, log_pow]
    gcongr _ * ?_
    have := log_le_self (r.factorial.cast_nonneg (α := ℝ))
    change _ + (_ + _ * logHt g) ≤ _
    nlinarith [logHt_nonneg g, r.cast_nonneg (α := ℝ), r.factorial.cast_nonneg (α := ℝ)]

end FontaineMazurTheory.Automorphy.Twists
