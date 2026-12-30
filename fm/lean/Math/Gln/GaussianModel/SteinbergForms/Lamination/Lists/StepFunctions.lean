import Gln.GaussianModel.SteinbergForms.Lamination.Lists.TaylorPolynomials
import Gln.GaussianModel.SteinbergForms.Variety.Cell.CellSeparation
import Gln.GaussianModel.SteinbergForms.HalfSpace.Defs

noncomputable section
namespace SteinbergForms.Lam.Lists
open SteinbergRankThree.Half SteinbergRankThree.Lam Maass Filter Topology Finset Function MeasureTheory

variable {G : DimGroup} {T : Finset Width} {s : G → Finset Width}

def staircaseSet (T : Finset Width) : Set Width := ⋃ t ∈ T, {a | a.Pos ∧ ∀ e, a e < t e}

def mass (G : DimGroup) (T : Finset Width) : ℝ := G.orders.real (staircaseSet T)

theorem mem_staircaseSet {a} : a ∈ staircaseSet T ↔ a.Pos ∧ ∃ t ∈ T, ∀ e, a e < t e := by simp only [staircaseSet, Set.mem_iUnion, Set.mem_ofPred_eq]; grind

theorem orders_ne_top (G : DimGroup) (T) : G.orders (staircaseSet T) ≠ ⊤ := measure_biUnion_ne_top T.finite_toSet fun t _ =>
  measure_ne_top_of_subset (s := .Icc 0 t) (fun _ m => ⟨m.1.le, fun e => (m.2 e).le⟩) isCompact_Icc.measure_ne_top

theorem mass_nonneg (G T) : 0 ≤ mass G T := measureReal_nonneg
@[simp] theorem mass_empty : mass G ∅ = 0 := by simp [mass, staircaseSet]

theorem mass_singleton {t : Width} (p : 0 ≤ t) : mass G {t} = G.vol t := by
  rw [mass, staircaseSet, set_biUnion_singleton, Measure.real, G.orders_box p, ENNReal.toReal_ofReal (G.vol_nonneg p)]

def Below (T T' : Finset Width) : Prop := ∀ t ∈ T, ∃ t' ∈ T', t ≤ t'

theorem Below.rfl : Below T T := fun t m => ⟨t, m, le_rfl⟩
theorem Below.nonempty {T'} (l : Below T T') : T.Nonempty → T'.Nonempty := fun ⟨t, m⟩ => (l t m).imp fun _ => And.left

structure IsStepFunctionCorners (s : G → Finset Width) : Prop where
  finite : (Set.range s).Finite
  fibre (T : Finset Width) : MeasurableSet (s ⁻¹' {T})
  bounded : ∃ C, IsCompact C ∧ ∀ u, (s u).Nonempty → u ∈ C

def staircaseArea (s : G → Finset Width) : ℝ := ∫ u, mass G (s u)

theorem staircaseArea_nonneg (s : G → _) : 0 ≤ staircaseArea s := integral_nonneg fun _ => mass_nonneg ..

theorem IsStepFunctionCorners.measurable (h : IsStepFunctionCorners s) {X : Type} [MeasurableSpace X] (f : Finset Width → X) : Measurable fun u => f (s u) :=
  (SimpleFunc.map f ⟨s, h.fibre, h.finite⟩).measurable

theorem IsStepFunctionCorners.comp (h : IsStepFunctionCorners s) (e : G ≃ₜ G) : IsStepFunctionCorners fun u => s (e u) :=
  ⟨h.finite.subset (Set.range_comp_subset_range e s), fun T => e.continuous.measurable (h.fibre T),
    let ⟨_, c, l⟩ := h.bounded; ⟨_, e.isCompact_preimage.2 c, fun _ => l _⟩⟩

open Classical in
theorem IsStepFunctionCorners.filter {Y : Width → Set G} (m : ∀ t, MeasurableSet (Y t)) {C} (c : IsCompact C) (l : ∀ t, Y t ⊆ C) (T : Finset Width) :
    IsStepFunctionCorners fun u => {t ∈ T | u ∈ Y t} := by
  refine ⟨T.powerset.finite_toSet.subset (by rintro _ ⟨u, rfl⟩; exact mem_powerset.2 (filter_subset ..)), fun S => ?_, C, c, fun u ⟨t, k⟩ => l t (mem_filter.1 k).2⟩
  have : MeasurableSet {u | S ⊆ T ∧ ∀ t : T, u ∈ Y t ↔ t.1 ∈ S} :=
    measurableSet_setOfPred.2 (measurable_const.and (.forall fun t => (m _).mem.iff measurable_const))
  convert this using 1; ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Subtype.forall]; grind

open Classical in
def plateau (Y : Set G) (t : Width) (u : G) : Finset Width := {_a ∈ {t} | u ∈ Y}

@[simp] theorem mem_plateau {Y : Set G} {t a u} : a ∈ plateau Y t u ↔ u ∈ Y ∧ a = t := by simp only [plateau, mem_filter, mem_singleton, and_comm]
theorem plateau_nonempty {Y : Set G} {t u} : (plateau Y t u).Nonempty ↔ u ∈ Y := by simp [Finset.Nonempty]

theorem IsStepFunctionCorners.plateau {Y C : Set G} (m : MeasurableSet Y) (c : IsCompact C) (l : Y ⊆ C) (t) : IsStepFunctionCorners (plateau Y t) := .filter (fun _ => m) c (fun _ => l) _

theorem staircaseArea_plateau {Y : Set G} (m : MeasurableSet Y) {t} (p : 0 ≤ t) : staircaseArea (plateau Y t) = volume.real Y * G.vol t := by
  refine (integral_congr_ae (.of_forall fun u => ?_)).trans (integral_indicator_const (G.vol t) m)
  by_cases h : u ∈ Y <;> simp [plateau, h, mass_singleton p]

theorem area_eq_integral (ψ : Cell G) : ψ.area = ∫ u, G.orders.real (Prod.mk u ⁻¹' (ψ : Set (G × Width))) := by
  rw [Cell.area, ← integral_indicator_one ψ.isOpen.measurableSet]
  refine (integral_prod _ ((integrableOn_const ψ.finite).integrable_indicator ψ.isOpen.measurableSet)).trans (congrArg _ (funext fun u => ?_))
  exact integral_indicator_one (measurable_prodMk_left ψ.isOpen.measurableSet)

theorem exists_stair {φ ψ : Cell G} (i : φ.Inside ψ) : ∃ s, IsStepFunctionCorners s ∧ (∀ u, ∀ t ∈ s u, (u, t) ∈ ψ) ∧ (∀ u a, (u, a) ∈ φ → a ∈ staircaseSet (s u)) ∧
    φ.area ≤ staircaseArea s ∧ staircaseArea s ≤ ψ.area := by
  obtain ⟨δ, p, h⟩ := Cell.inside_iff.1 i
  obtain ⟨T, c⟩ := (isCompact_Icc (a := 0) (b := φ.peak)).elim_finite_subcover (fun t : Width => .pi .univ fun e => .Ioo (t e - δ) (t e))
    (fun _ => isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo) fun a _ => Set.mem_iUnion.2 ⟨(a · + δ / 2), fun _ _ => ⟨by linarith, by linarith⟩⟩
  obtain ⟨s, k, e⟩ : ∃ s, IsStepFunctionCorners s ∧ ∀ u t, t ∈ s u ↔ t ∈ T ∧ (u, t) ∈ ψ :=
    ⟨_, .filter (Y := fun t => {u | (u, t) ∈ ψ}) (fun _ => measurable_prodMk_right ψ.isOpen.measurableSet) ψ.isCompact_supp (fun _ _ => Cell.mem_supp) T, by simp⟩
  have a (u) : Prod.mk u ⁻¹' (φ : Set (G × Width)) ⊆ staircaseSet (s u) := fun a m => by
    have q := Cell.pos m
    obtain ⟨t, i, l⟩ := Set.mem_iUnion₂.1 (c ⟨q.le, Cell.le_peak m⟩)
    exact mem_staircaseSet.2 ⟨q, t, (e u t).2 ⟨i, Cell.mem_of_le (h u a m) (fun e => (q e).trans (l e trivial).2) fun e => by linarith [(l e trivial).1]⟩,
      fun e => (l e trivial).2⟩
  have b (u) : mass G (s u) ≤ G.orders.real (Prod.mk u ⁻¹' (ψ : Set (G × Width))) :=
    measureReal_mono (Set.iUnion₂_subset fun t i a m => Cell.mem_of_le ((e u t).1 i).2 m.1 fun e => (m.2 e).le)
      (measure_ne_top_of_subset (s := .Icc 0 ψ.peak) (fun _ m => ⟨(Cell.pos m).le, Cell.le_peak m⟩) isCompact_Icc.measure_ne_top)
  have j := Measure.integrable_measure_prodMk_left ψ.isOpen.measurableSet ψ.finite
  refine ⟨s, k, fun u t m => ((e u t).1 m).2, a, ?_, ?_⟩ <;> rw [area_eq_integral]
  · exact integral_mono_of_nonneg (.of_forall fun _ => measureReal_nonneg) (j.mono' (k.measurable _).aestronglyMeasurable
      (.of_forall fun u => (Real.norm_of_nonneg (mass_nonneg ..)).trans_le (b u))) (.of_forall fun u => measureReal_mono (a u) (orders_ne_top G _))
  · exact integral_mono_of_nonneg (.of_forall fun _ => mass_nonneg ..) j (.of_forall b)

variable [SteinbergRankThree.Datum] {σ : Scale} {𝔪 : ℕ} {i : σ}

def orders (d : Var (Fin 2 → Hs 𝔪) →₀ ℕ) (e : Fin 2) : ℕ := (d.split e).degree

def staircaseJets (𝔪 : ℕ) (T : Finset Width) (i : σ) : Finset (Var (Fin 2 → Hs 𝔪) →₀ ℕ) := T.biUnion fun t => piJets fun e => lowJets _ (expo (t e) i)

theorem mem_staircaseJets {d} : d ∈ staircaseJets 𝔪 T i ↔ ∃ t ∈ T, ∀ e, orders d e < expo (t e) i := 
  mem_biUnion.trans (exists_congr fun _ => and_congr_right' (mem_piJets.trans (forall_congr' fun _ => mem_lowJets)))

theorem Below.jets {T'} (l : Below T T') (𝔪) : ∀ᶠ i : σ in σ.𝒰, staircaseJets 𝔪 T i ⊆ staircaseJets 𝔪 T' i := by
  choose! f m l using l
  filter_upwards [T.eventually_all.2 fun t m => eventually_all.2 fun e => scaledExponent_mono (σ := σ) (l t m e)] with i l d h
  obtain ⟨t, k, h⟩ := mem_staircaseJets.1 h
  exact mem_staircaseJets.2 ⟨_, m t k, fun e => (h e).trans_le (l t k e)⟩

theorem isShape_box (G : DimGroup) (t : Width) : IsShape (staircaseJets (σ := σ) G.m {t}) (mass G {t} / G.m.factorial ^ 2) := by
  by_cases p : t.Pos
  · convert IsShape.pi fun e => IsShape.low (σ := σ) (P := Hs G.m) (p e) using 1
    · ext1; simp [staircaseJets]
    · simp [mass_singleton p.le, DimGroup.vol]
  obtain ⟨e, l⟩ := not_forall.1 p
  convert IsShape.empty using 1
  · ext i d; simp only [mem_staircaseJets, mem_singleton, exists_eq_left, notMem_empty, iff_false]
    exact fun h => by simpa [exponent_eq_zero_of_nonpos (not_lt.1 l)] using h e
  · rw [mass, staircaseSet, set_biUnion_singleton, Set.eq_empty_of_forall_notMem (s := {_a | _}) fun a m => l ((m.1 e).trans (m.2 e))]; simp

theorem isShape_stair (G : DimGroup) (T) : IsShape (staircaseJets (σ := σ) G.m T) (mass G T / G.m.factorial ^ 2) := by
  classical
  induction c : #T using Nat.strong_induction_on generalizing T with | _ n h
  obtain rfl | ⟨t, m⟩ := T.eq_empty_or_nonempty
  · rw [mass_empty, zero_div]; exact .empty
  have l := c ▸ card_erase_lt_of_mem m
  rw [← insert_erase m]; generalize T.erase t = S at l
  convert (isShape_box (σ := σ) G t).union (h _ l S rfl) (h _ (card_image_le.trans_lt l) (S.image (t ⊓ ·)) rfl) ?_ using 1
  · ext1; simp [staircaseJets]
  · have a : staircaseSet (insert t S) = staircaseSet {t} ∪ staircaseSet S := by simp [staircaseSet]
    have b : staircaseSet (S.image (t ⊓ ·)) = staircaseSet {t} ∩ staircaseSet S := by
      ext a; simp only [Set.mem_inter_iff, mem_staircaseSet, exists_mem_image, mem_singleton, exists_eq_left, Pi.inf_apply, lt_inf_iff]; grind
    have o : IsOpen (staircaseSet S) := isOpen_biUnion fun t _ => Width.isOpen_pos.and (by
      rw [Set.ofPred_forall]; exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) (by fun_prop))
    simp only [mass, a, b, ← add_div, ← sub_div, ← measureReal_union_add_inter o.measurableSet (orders_ne_top G _) (orders_ne_top G _), add_sub_cancel_right]
  have k (a b : ℝ) : ∀ᶠ i : σ in σ.𝒰, expo (a ⊓ b) i = expo a i ⊓ expo b i := by
    obtain l | l := le_total a b <;> exact (scaledExponent_mono l).mono fun i k => by simp [l, k]
  filter_upwards [S.eventually_all.2 fun a _ => eventually_all.2 fun e => k (t e) (a e)] with i k
  ext d; simp only [mem_inter, mem_staircaseJets, exists_mem_image, mem_singleton, exists_eq_left, Pi.inf_apply]
  exact ⟨fun ⟨p, a, m, q⟩ => ⟨a, m, fun e => k a m e ▸ lt_min (p e) (q e)⟩, fun ⟨a, m, q⟩ => by
    simp only [k a m, lt_inf_iff, forall_and] at q; exact ⟨q.1, a, m, q.2⟩⟩

end SteinbergForms.Lam.Lists
