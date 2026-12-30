import Gln.GaussianModel.Foundations.Motives.Reductions.Reductions
import Gln.GaussianModel.Foundations.Motives.Averages.Main

noncomputable section
namespace ShtukaTheory.ModelOverPrimes
open GaussianFoundations (Lin Sheaves Places PrimeDivisors)
open GaussianFoundations.Motives (LiesOver IsMarks RegularPlace loads)
open GaussianFoundations.Integers (PrimePlace placesOver)
open MeasureTheory Filter

variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] (D : PrimeDivisors L Nat.Primes)

def allPlaces : Measure (PrimePlace L) := .sum fun r => (placesOver D r).map (Prod.mk r)

theorem ae_allPlaces {P : PrimePlace L → Prop} : (∀ᵐ ω ∂allPlaces D, P ω) ↔ ∀ r, ∀ᵐ v ∂placesOver D r, P (r, v) :=
  Measure.ae_sum_iff.trans (forall_congr' fun r => (measurableEmbedding_prodMk_left r).ae_map_iff)

theorem lintegral_allPlaces (f : PrimePlace L → ENNReal) : ∫⁻ ω, f ω ∂allPlaces D = ∑' r, ∫⁻ v, f (r, v) ∂placesOver D r :=
  (lintegral_sum_measure ..).trans (tsum_congr fun r => (measurableEmbedding_prodMk_left r).lintegral_map f)

theorem restrict_allPlaces_finset (T : Finset Nat.Primes) :
    (allPlaces D).restrict {ω | ω.1 ∈ T} = ∑ r ∈ T, (placesOver D r).map (Prod.mk r) := by
  ext U u
  rw [Measure.restrict_apply u, allPlaces, Measure.sum_apply_of_countable, Measure.coe_finsetSum, Finset.sum_apply,
    tsum_eq_sum (s := T) fun r n => by simp [(measurableEmbedding_prodMk_left r).map_apply, n]]
  exact Finset.sum_congr rfl fun r n => by simp [(measurableEmbedding_prodMk_left r).map_apply, n]

theorem restrict_allPlaces (r : Nat.Primes) : (allPlaces D).restrict {ω | ω.1 = r} = (placesOver D r).map (Prod.mk r) := by
  simpa using restrict_allPlaces_finset D {r}

instance : SigmaFinite (allPlaces D) := by
  refine Measure.sigmaFinite_of_countable (Set.countable_range fun r : Nat.Primes => {ω : PrimePlace L | ω.1 = r}) ?_ ?_
  · rintro _ ⟨r, rfl⟩
    rw [← Measure.restrict_apply_univ, restrict_allPlaces]
    exact measure_lt_top _ _
  · exact Set.eq_univ_of_forall fun ω => ⟨_, ⟨ω.1, rfl⟩, rfl⟩

def unitLoads (T : Finset Nat.Primes) : Nat.Primes →₀ ℝ := Finsupp.indicator T fun _ _ => 1

theorem unitLoads_of_mem {T : Finset Nat.Primes} {r : Nat.Primes} (h : r ∈ T) : unitLoads T r = 1 := Finsupp.indicator_of_mem h _
theorem unitLoads_of_notMem {T : Finset Nat.Primes} {r : Nat.Primes} (h : r ∉ T) : unitLoads T r = 0 := Finsupp.indicator_of_notMem h _

theorem unitLoads_nonneg (T : Finset Nat.Primes) (r : Nat.Primes) : 0 ≤ unitLoads T r := by
  by_cases h : r ∈ T
  · rw [unitLoads_of_mem h]; exact zero_le_one
  · rw [unitLoads_of_notMem h]

theorem loads_unitLoads (T : Finset Nat.Primes) : loads D (unitLoads T) = (allPlaces D).restrict {ω | ω.1 ∈ T} := by
  rw [restrict_allPlaces_finset, GaussianFoundations.Motives.loads_eq (w := unitLoads T) (S := T) (Finsupp.support_indicator_subset ..)]
  exact Finset.sum_congr rfl fun r n => by rw [unitLoads_of_mem n, Real.toNNReal_one, one_smul]

structure Marks {β : Type*} [Zero β] (m : PrimePlace L → β) : Prop where
  marks : IsMarks D m
  supp : ∃ T : Finset Nat.Primes, ∀ ω : PrimePlace L, ω.1 ∉ T → m ω = 0

section
variable {D} {α β γ : Type*} [Zero α] [Zero β] [Zero γ] {m : PrimePlace L → α} {m' : PrimePlace L → β}

theorem Marks.zero : Marks D fun _ => (0 : α) := ⟨.const _, ∅, fun _ _ => rfl⟩

theorem Marks.map (h : Marks D m) (φ : α → β) (z : φ 0 = 0) : Marks D fun ω => φ (m ω) :=
  ⟨h.marks.map φ, h.supp.imp fun _ t ω n => by rw [t ω n, z]⟩

theorem Marks.map₂ (h : Marks D m) (k : Marks D m') (φ : α → β → γ) (z : φ 0 0 = 0) : Marks D fun ω => φ (m ω) (m' ω) := by
  classical
  obtain ⟨T, t⟩ := h.supp
  obtain ⟨T', t'⟩ := k.supp
  refine ⟨h.marks.map₂ k.marks φ, T ∪ T', fun ω n => ?_⟩
  rw [t ω fun i => n (Finset.mem_union_left _ i), t' ω fun i => n (Finset.mem_union_right _ i), z]

theorem Marks.finite (h : Marks D m) : (Set.range m).Finite := by
  obtain ⟨T, t⟩ := h.supp
  refine ((T.finite_toSet.biUnion fun r _ => h.marks.finite r).insert 0).subset ?_
  rintro _ ⟨ω, rfl⟩
  by_cases i : ω.1 ∈ T
  · exact .inr (Set.mem_biUnion i ⟨ω.2, rfl⟩)
  · exact .inl (t ω i)

theorem Marks.measurable [MeasurableSpace α] (h : Marks D m) : Measurable m := h.marks.measurable (fun b _ => b) fun _ => measurable_const

theorem Marks.integrable {c : PrimePlace L → ℝ} (h : Marks D c) : Integrable c (allPlaces D) := by
  obtain ⟨T, t⟩ := h.supp
  have i : Integrable c (loads D (unitLoads T)) := h.marks.integrable fun b => b
  rw [loads_unitLoads] at i
  exact IntegrableOn.integrable_of_forall_notMem_eq_zero i t

theorem Marks.single [DecidableEq Nat.Primes] (r : Nat.Primes) (a : α) : Marks D fun ω => if ω.1 = r then a else 0 :=
  ⟨.of_prime fun q => if q = r then a else 0, {r}, fun _ n => if_neg (mt Finset.mem_singleton.2 n)⟩

end

structure Sites where
  good : Set (PrimePlace L)
  measurableSet : MeasurableSet good
  conull : ∀ᵐ ω ∂allPlaces D, ω ∈ good
  liesOver {ω} : ω ∈ good → LiesOver D ω.1 ω.2

theorem exists_sites {P : PrimePlace L → Prop} (h : ∀ r, ∀ᵐ v ∂placesOver D r, P (r, v)) : ∃ S : Sites D, ∀ ω ∈ S.good, P ω := by
  have a : ∀ᵐ ω ∂allPlaces D, P ω ∧ LiesOver D ω.1 ω.2 := (ae_allPlaces D).2 fun r => (h r).and (GaussianFoundations.Motives.ae_liesOver D r)
  obtain ⟨G, g, m, k⟩ := a.exists_measurable_mem
  exact ⟨⟨G, m, g, fun i => (k _ i).2⟩, fun ω i => (k ω i).1⟩

variable {D}

def Site (S : Sites D) : Type := {ω : PrimePlace L // ω ∈ S.good}

namespace Site
variable {S : Sites D} (ω : Site S)

instance instMeasurableSpace : MeasurableSpace (Site S) := inferInstanceAs (MeasurableSpace {ω : PrimePlace L // ω ∈ S.good})
instance : MeasureSpace (Site S) := ⟨(allPlaces D).comap Subtype.val⟩

def x : PrimePlace L := Subtype.val ω
abbrev r : Nat.Primes := ω.x.1
abbrev v : L.Place := ω.x.2
abbrev ord : ℝ := D.ord ω.r ω.v

theorem mem : ω.x ∈ S.good := Subtype.prop ω
theorem liesOver : LiesOver D ω.r ω.v := S.liesOver ω.mem
theorem ord_pos : 0 < ω.ord := ω.liesOver.pos
theorem regular : RegularPlace ω.v := ω.liesOver.regular

theorem measurableEmbedding_x : MeasurableEmbedding (x : Site S → _) := .subtype_coe S.measurableSet
theorem measurePreserving_x : MeasurePreserving (x : Site S → _) volume (allPlaces D) :=
  ⟨measurableEmbedding_x.measurable, (map_comap_subtype_coe S.measurableSet _).trans (Measure.restrict_eq_self_of_ae_mem S.conull)⟩
theorem measurable_ord : Measurable (ord : Site S → ℝ) :=
  (measurable_from_prod_countable_right (f := fun ω : PrimePlace L => D.ord ω.1 ω.2) fun p => Places.measurable_order (D.div p)).comp
    measurableEmbedding_x.measurable
theorem range_x : Set.range (x : Site S → _) = S.good := Subtype.range_val

instance : SigmaFinite (volume : Measure (Site S)) := measurePreserving_x.sigmaFinite

theorem integral_x (f : PrimePlace L → ℝ) : ∫ ω : Site S, f ω.x = ∫ ω, f ω ∂allPlaces D :=
  measurePreserving_x.integral_comp measurableEmbedding_x f

theorem lintegral_x (f : PrimePlace L → ENNReal) : ∫⁻ ω : Site S, f ω.x = ∫⁻ ω, f ω ∂allPlaces D :=
  measurePreserving_x.lintegral_comp_emb measurableEmbedding_x f

end Site
end ShtukaTheory.ModelOverPrimes
