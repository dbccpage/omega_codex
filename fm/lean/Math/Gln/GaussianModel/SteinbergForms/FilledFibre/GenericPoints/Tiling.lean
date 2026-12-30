import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Positivity.Finset

noncomputable section
namespace SteinbergForms.Filling.Typical
open Filter Topology Set MeasureTheory Function
open scoped Pointwise
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] {Γ : Subgroup H}

variable (Γ) in
structure Tiling where
  J : Type
  [fintype : Fintype J]
  cell : J → Set H
  measurable (j) : MeasurableSet (cell j)
  hull : Set H
  compact : IsCompact hull
  subset (j) : cell j ⊆ hull
  unique (x : H) : ∃! p : Γ × J, p.1.1 * x ∈ cell p.2

namespace Tiling
attribute [instance] fintype
variable (A B : Tiling Γ) (μ : Measure H)

def weight (j : A.J) : ℝ := μ.real (A.cell j) / ∑ k, μ.real (A.cell k)
def mean (c : A.J → ℝ) : ℝ := ∑ j, A.weight μ j * c j

theorem weight_nonneg (j) : 0 ≤ A.weight μ j := by unfold weight; positivity

theorem mean_mono {c d : A.J → ℝ} (h : ∀ j, c j ≤ d j) : A.mean μ c ≤ A.mean μ d := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (A.weight_nonneg μ j)

theorem nonempty : A.hull.Nonempty := let ⟨_, h, _⟩ := A.unique 1; ⟨_, A.subset _ h⟩

abbrev split {β : Type} [Fintype β] (φ : H → β) (h : ∀ b, MeasurableSet (φ ⁻¹' {b})) : Tiling Γ :=
  ⟨A.J × β, fun j => A.cell j.1 ∩ φ ⁻¹' {j.2}, fun _ => (A.measurable _).inter (h _), _, A.compact, fun _ => inter_subset_left.trans (A.subset _), fun x =>
    let ⟨p, m, u⟩ := A.unique x; ⟨(p.1, p.2, φ (p.1.1 * x)), ⟨m, rfl⟩, fun ⟨γ, j, _⟩ ⟨a, b⟩ => by cases u (γ, j) a; simpa [eq_comm] using b⟩⟩

variable [BorelSpace H]

theorem exists_fine {R : H → H → Prop} (h : ∀ x, ∀ᶠ p in 𝓝 x ×ˢ 𝓝 x, R p.1 p.2) : ∃ B : Tiling Γ, ∃ c : B.J → H, (∀ j, B.cell j ⊆ A.hull) ∧
    ∀ j, c j ∈ A.hull ∧ ∀ x ∈ B.cell j, R x (c j) ∧ R (c j) x := by
  classical
  choose O o h using fun x => (nhds_basis_opens x).prod_self.mem_iff.1 (h x)
  obtain ⟨t, -, l⟩ := A.compact.elim_nhds_subcover O fun x _ => (o x).2.mem_nhds (o x).1
  suffices ∃ B : Tiling Γ, B.hull = A.hull ∧ ∀ j, ∃ c ∈ A.hull, ∀ x ∈ B.cell j, R x c ∧ R c x from
    let ⟨B, e, h⟩ := this; ⟨B, _, e ▸ B.subset, (h · |>.choose_spec)⟩
  refine ⟨A.split (fun x (u : t) => x ∈ O u) fun _ => measurable_pi_iff.2 (fun u : t => (o u).2.measurableSet.mem) (.singleton _), rfl, fun j => ?_⟩
  obtain e | ⟨c, m, e⟩ := (A.cell j.1 ∩ (fun x (u : t) => x ∈ O u) ⁻¹' {j.2}).eq_empty_or_nonempty
  · exact A.nonempty.imp fun _ m => ⟨m, fun _ i => (e.le i).elim⟩
  obtain ⟨u, i, k⟩ := mem_iUnion₂.1 (l (A.subset _ m))
  exact ⟨c, A.subset _ m, fun x a => have b : x ∈ O u := (congrFun (e.trans a.2.symm) ⟨u, i⟩).mp k; ⟨h u (mk_mem_prod b k), h u (mk_mem_prod k b)⟩⟩

variable [IsTopologicalGroup H] [Countable Γ] [μ.IsHaarMeasure]

theorem finite (j) : μ (A.cell j) ≠ ⊤ := measure_ne_top_of_subset (A.subset j) A.compact.measure_ne_top

omit [μ.IsHaarMeasure] in
theorem measure_eq {S : Set H} (h : MeasurableSet S) : μ S = ∑ j, ∑' γ : Γ, μ (S ∩ (γ.1 * ·) ⁻¹' A.cell j) := by
  rw [← tsum_fintype (L := .unconditional _), ENNReal.tsum_comm, ← ENNReal.tsum_prod, ← measure_iUnion (f := fun p : Γ × A.J => S ∩ (p.1.1 * ·) ⁻¹' A.cell p.2)
    (fun _ _ n => disjoint_left.2 fun x a b => n ((A.unique x).unique a.2 b.2)) fun _ => h.inter (measurable_const_mul _ (A.measurable _)), ← inter_iUnion]
  exact congrArg μ (inter_eq_left.2 fun x _ => mem_iUnion.2 (A.unique x).exists).symm

theorem sum_le {c : A.J → ℝ} {d : B.J → ℝ} (h : ∀ j k, ∀ x ∈ A.cell j, ∀ γ ∈ Γ, γ * x ∈ B.cell k → c j ≤ d k) :
    ∑ j, μ.real (A.cell j) * c j ≤ ∑ k, μ.real (B.cell k) * d k := by
  have e (A B : Tiling Γ) (j) : μ.real (A.cell j) = ∑ k, (∑' γ : Γ, μ (A.cell j ∩ (γ.1 * ·) ⁻¹' B.cell k)).toReal := by
    have := A.finite μ j
    rw [Measure.real]; rw [B.measure_eq μ (A.measurable j)] at this ⊢; exact ENNReal.toReal_sum (ENNReal.sum_ne_top.1 this)
  simp only [e A B, e B A, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => ?_
  rw [show ∑' γ : Γ, μ (B.cell k ∩ (γ.1 * ·) ⁻¹' A.cell j) = ∑' γ : Γ, μ (A.cell j ∩ (γ.1 * ·) ⁻¹' B.cell k) from ((Equiv.inv Γ).tsum_eq _).symm.trans <|
    tsum_congr fun γ => by rw [← measure_preimage_mul μ γ.1]; simp [preimage_preimage, inter_comm]]
  by_cases l : c j ≤ d k; · gcongr
  simp [show ∀ γ : Γ, A.cell j ∩ (γ.1 * ·) ⁻¹' B.cell k = ∅ from fun γ => eq_empty_of_forall_notMem fun x m => l (h j k x m.1 γ γ.2 m.2)]

theorem sum_pos : 0 < ∑ j, μ.real (A.cell j) := lt_of_le_of_ne' (by positivity) fun h => isOpen_univ.measure_ne_zero μ univ_nonempty <| by
  simpa [A.measure_eq μ .univ, Finset.sum_eq_zero_iff_of_nonneg, measureReal_eq_zero_iff (A.finite μ _)] using h

theorem mean_le {c : A.J → ℝ} {d : B.J → ℝ} (h : ∀ j k, ∀ x ∈ A.cell j, ∀ γ ∈ Γ, γ * x ∈ B.cell k → c j ≤ d k) : A.mean μ c ≤ B.mean μ d := by
  have e (A B : Tiling Γ) : ∑ j, μ.real (A.cell j) ≤ ∑ j, μ.real (B.cell j) := by simpa using A.sum_le B μ (c := 1) (d := 1) (by simp)
  simp only [mean, weight, div_mul_eq_mul_div, ← Finset.sum_div, (e A B).antisymm (e B A)]
  exact div_le_div_of_nonneg_right (A.sum_le B μ h) (B.sum_pos μ).le

@[simp] theorem mean_const (t : ℝ) : A.mean μ (fun _ => t) = t := by simp [mean, weight, ← Finset.sum_mul, ← Finset.sum_div, (A.sum_pos μ).ne']

theorem mean_add (c : A.J → ℝ) (t) : A.mean μ (c · + t) = A.mean μ c + t := by simpa [mean, mul_add, Finset.sum_add_distrib] using A.mean_const μ t

abbrev right (s : H) : Tiling Γ := ⟨A.J, fun j => (· * s) ⁻¹' A.cell j, fun j => measurable_mul_const s (A.measurable j), _,
  (Homeomorph.mulRight s).isCompact_preimage.2 A.compact, fun j => preimage_mono (A.subset j), fun x => by simpa only [mem_preimage, mul_assoc] using A.unique (x * s)⟩

theorem mean_right [LocallyCompactSpace H] [SecondCountableTopology H] (s c) : (A.right s).mean μ c = A.mean μ c := by
  have e (j) : μ.real ((· * s) ⁻¹' A.cell j) = (μ.map (· * s)).haarScalarFactor μ * μ.real (A.cell j) := by
    simpa [map_measureReal_apply (measurable_mul_const s) (A.measurable j)] using congr($((μ.map (· * s)).isMulLeftInvariant_eq_smul μ).real (A.cell j))
  simp only [mean, weight, e, ← Finset.mul_sum, mul_div_mul_left _ _ (NNReal.coe_ne_zero.2 (Measure.haarScalarFactor_pos_of_isHaarMeasure (μ.map (· * s)) μ).ne')]

end Tiling

variable (Γ) in
def lowerMean (μ : Measure H) (f : H → ℝ) : ℝ := sSup {t | ∃ (A : Tiling Γ) (c : _), (∀ j, ∀ x ∈ A.cell j, c j ≤ f x) ∧ A.mean μ c = t}

variable [BorelSpace H] [IsTopologicalGroup H] [Countable Γ] (μ : Measure H) [μ.IsHaarMeasure] {f : H → ℝ}

theorem lowerMean_right [LocallyCompactSpace H] [SecondCountableTopology H] (f : H → ℝ) (s) : lowerMean Γ μ (f <| · * s) = lowerMean Γ μ f :=
  congrArg sSup <| Set.ext fun _ => ⟨fun ⟨A, c, h, e⟩ => ⟨A.right s⁻¹, c, fun j x m => by simpa using h j _ m, (A.mean_right ..).trans e⟩,
    fun ⟨A, c, h, e⟩ => ⟨A.right s, c, fun j _ => h j _, (A.mean_right ..).trans e⟩⟩

theorem Tiling.le_lower (A : Tiling Γ) (b : ∀ x, f x ≤ 1) {c : A.J → ℝ} (h : ∀ j, ∀ x ∈ A.cell j, c j ≤ f x) : A.mean μ c ≤ lowerMean Γ μ f :=
  le_csSup ⟨1, fun _ ⟨B, _, h, e⟩ => e ▸ (B.mean_le B μ fun j _ x m _ _ _ => (h j x m).trans (b x)).trans (B.mean_const μ 1).le⟩ ⟨A, c, h, rfl⟩

theorem Tiling.lower_le (A : Tiling Γ) (b : ∀ x, 0 ≤ f x) (i : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x) {c : A.J → ℝ} (h : ∀ j, ∀ x ∈ A.cell j, f x ≤ c j) :
    lowerMean Γ μ f ≤ A.mean μ c :=
  csSup_le ⟨_, A, 0, fun _ x _ => b x, rfl⟩ fun _ ⟨B, _, k, e⟩ => e ▸ B.mean_le A μ fun j l x m γ g n => (k j x m).trans (i γ g x ▸ h l _ n)

theorem Tiling.exists_large (A : Tiling Γ) {S : ℕ → Set H} (m : Monotone S) (h : ∀ᵐ x ∂μ, x ∈ A.hull → ∃ k, x ∈ S k) {ε : ℝ} (p : 0 < ε) (t : ℝ) :
    ∃ k, ∀ f : H → ℝ, (∀ x, f x ∈ Icc 0 1) → (∀ x ∈ A.hull ∩ closure (S k), t ≤ f x) → t - ε ≤ lowerMean Γ μ f := by
  classical
  have l (j) : Tendsto (fun k => μ.real (A.cell j ∩ closure (S k))) atTop (𝓝 (μ.real (A.cell j))) := by
    have := tendsto_measure_iUnion_atTop (μ := μ) ((monotone_const (c := A.cell j)).inter m)
    rw [measure_congr (t := A.cell j) (eventuallyEqSet_iff.2 (h.mono fun x h => by simpa using fun i => h (A.subset j i)))] at this
    exact (ENNReal.tendsto_toReal (A.finite μ j)).comp (this.squeeze tendsto_const_nhds (fun _ => measure_mono (inter_subset_inter_right _ subset_closure))
      fun _ => measure_mono inter_subset_left)
  obtain ⟨k, l⟩ := ((((tendsto_finsetSum .univ fun j _ => l j).div_const (∑ j, μ.real (A.cell j))).mul_const t).eventually_const_le (u := t - ε)
    (by simpa [(A.sum_pos μ).ne'])).exists
  refine ⟨k, fun f b h => l.trans ?_⟩
  let B := A.split (· ∈ closure (S k)) fun _ => isClosed_closure.measurableSet.mem (.singleton _)
  have e (A B : Tiling Γ) : ∑ j, μ.real (A.cell j) ≤ ∑ j, μ.real (B.cell j) := by simpa using A.sum_le B μ (c := 1) (d := 1) (by simp)
  refine le_of_eq_of_le ?_ (B.le_lower μ (b · |>.2) (c := fun j => if j.2 then t else 0) fun j x i => ?_)
  · simp only [Tiling.mean, Tiling.weight, (e B A).antisymm (e A B)]; simp [B, Fintype.sum_prod_type, Finset.sum_div, Finset.sum_mul]
  split; exacts [h x ⟨A.subset _ i.1, Eq.mpr i.2 ‹_›⟩, (b x).1]

end SteinbergForms.Filling.Typical
