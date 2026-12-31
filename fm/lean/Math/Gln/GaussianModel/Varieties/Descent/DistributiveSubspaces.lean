import Gln.GaussianModel.Cohomology.CommutingProjectors.CommutingIdempotents02
import Gln.GaussianModel.Cohomology.Formula.RelativeDimension
import Gln.GaussianModel.Cohomology.Field.Saturated
noncomputable section
namespace GaussianVarieties.Descent
open Function Filter GaussianCohomology Formula GaussianFoundations.Laurent Submodule
section
variable {N : Type} [Ring N] {ι κ : Type} {e f x : N} {X Y : Submodule N N}

structure Projects (e : N) (X : Submodule N N) : Prop where
  mem : e ∈ X
  mul {x : N} : x ∈ X → x * e = x

namespace Projects
variable (h : Projects e X)
include h
theorem idem : e * e = e := h.mul h.mem
theorem mem_iff : x ∈ X ↔ x * e = x := ⟨h.mul, fun k => k ▸ X.smul_mem x h.mem⟩
theorem span : N ∙ e = X := le_antisymm ((span_singleton_le_iff_mem ..).2 h.mem) fun x m => mem_span_singleton.2 ⟨x, h.mul m⟩
theorem finite : Module.Finite N X := h.span ▸ inferInstance
theorem keeping_iff : x ∈ keeping X ↔ e * x * e = e * x :=
  ⟨fun k => h.mul (k _ h.mem), fun k u m => by rw [← h.mul m, mul_assoc]; exact X.smul_mem u (h.mem_iff.2 k)⟩
theorem keeps (c : Commute e x) : x ∈ keeping X := h.keeping_iff.2 (by rw [c.eq, mul_assoc, h.idem])
theorem inf (k : Projects f Y) (c : Commute e f) : Projects (e * f) (X ⊓ Y) :=
  ⟨⟨c.eq ▸ X.smul_mem f h.mem, Y.smul_mem e k.mem⟩, fun m => by rw [← mul_assoc, h.mul m.1, k.mul m.2]⟩
theorem dim [Norm N] [Neumann N] : rdim N X = ‖e‖ := by rw [← h.span, realDim_span_singleton]
end Projects

theorem projects_span (i : e * e = e) : Projects e (N ∙ e) :=
  ⟨mem_span_singleton_self _, fun m => by obtain ⟨a, rfl⟩ := mem_span_singleton.1 m; simp [mul_assoc, i]⟩

theorem exists_projects [RegularRing N] (X : Submodule N N) [Module.Finite N X] : ∃ e, Projects e X :=
  let ⟨p, h⟩ := exists_retraction X
  ⟨p 1, (p 1).2, fun {x} m => by simpa [h ⟨x, m⟩] using (congrArg Subtype.val (p.map_smul x 1)).symm⟩

def Distributive (V : ι → Submodule N N) : Prop := ∀ S T : Finset ι, Disjoint S T → S.inf V ⊓ T.sup V ≤ T.sup (S.inf V ⊓ V ·)

theorem Distributive.comp {V : ι → Submodule N N} (h : Distributive V) (f : κ ↪ ι) : Distributive (V ∘ f) := fun S T d => by
  simpa only [Finset.inf_map, Finset.sup_map] using! h _ _ ((Finset.disjoint_map f).2 d)
end

variable {F ι : Type} [OpField F] {Z : F} {X Y : Submodule F F} {V : ι → Submodule F F}

theorem isClosed_keeping (X : Submodule F F) [Module.Finite F X] : IsClosed (keeping X : Set F) := by
  obtain ⟨e, h⟩ := exists_projects X
  rw [show (keeping X : Set F) = {x | e * x * e = e * x} from Set.ext fun _ => h.keeping_iff]
  exact isClosed_eq (by fun_prop) (by fun_prop)

private theorem commute_diagonal (i : Z * Z = Z) (q : F) : Commute Z (Z * q * Z + (1 - Z) * q * (1 - Z)) := by
  simp [commute_iff_eq, mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, i, mul_assoc _ Z Z]

private theorem exists_commuting (i : Z * Z = Z) (k : Z ∈ keeping X) (_ : Module.Finite F X) : ∃ e, Projects e X ∧ Commute Z e := by
  obtain ⟨e, h⟩ := exists_projects X
  have k' : 1 - Z ∈ keeping X := sub_mem (one_mem _) k
  refine ⟨_, ⟨add_mem (k _ (X.smul_mem Z h.mem)) (k' _ (X.smul_mem (1 - Z) h.mem)), fun m => ?_⟩, commute_diagonal i e⟩
  simp only [mul_add, smul_eq_mul, ← mul_assoc, h.mul (k _ m), h.mul (k' _ m)]
  simp [mul_assoc, mul_sub, sub_mul, i]

private theorem exists_cell (i : Z * Z = Z) (a : Z ∈ keeping X ∧ Module.Finite F X) (b : Z ∈ keeping Y ∧ Module.Finite F Y) :
    ∃ c ∈ X, Commute Z c ∧ c * c = c ∧ (∀ y ∈ Y, y * c = 0) ∧ ∀ x ∈ X, x - x * c ∈ Y := by
  obtain ⟨n, p, cn⟩ := exists_commuting i a.1 a.2
  obtain ⟨u, r, cu⟩ := exists_commuting i b.1 b.2
  have m y : y ∈ Y ↔ y * (1 - u) = 0 := by rw [r.mem_iff, mul_one_sub, sub_eq_zero, eq_comm]
  replace cu := (Commute.one_right Z).sub_right cu
  generalize 1 - u = v at m cu
  obtain ⟨q, e, cq⟩ : ∃ q, n * v * q * (n * v) = n * v ∧ Commute Z q := by
    have c := cn.mul_right cu
    generalize n * v = x at c
    obtain ⟨q, e⟩ := OpField.regular x
    have h {Z} (c : Commute Z x) : x * (Z * q * Z) * x = Z * Z * x := by
      rw [mul_assoc Z Z, c.eq]; conv_rhs => rw [← e]
      simp only [mul_assoc, c.left_comm, c.eq]
    refine ⟨_, ?_, commute_diagonal i q⟩
    rw [mul_add, add_mul, h c, h (.sub_left (.one_left _) c)]; simp [mul_sub, sub_mul, i]
  have e' x : x * n * v * q * n * v = x * n * v := by simpa [mul_assoc] using congr(x * $e)
  refine ⟨v * q * n * v * q * n, X.smul_mem _ p.mem, ((((cu.mul_right cq).mul_right cn).mul_right cu).mul_right cq).mul_right cn,
    by simp [← mul_assoc, e'], fun y k => by simp [← mul_assoc, (m y).1 k], fun x k => ?_⟩
  rw [m, ← p.mul k]; simp [sub_mul, ← mul_assoc, e']

theorem Distributive.exists_finite [Fintype ι] (h : Distributive V) (fin : ∀ i, Module.Finite F (V i)) (i : Z * Z = Z) (k : ∀ i, Z ∈ keeping (V i)) :
    ∃ e : ι → F, ∀ i, Projects (e i) (V i) ∧ Commute Z (e i) ∧ ∀ j, Commute (e i) (e j) := by
  classical
  choose c mem com idem kills rest using fun S : Finset ι => exists_cell (X := S.inf V) (Y := Sᶜ.sup V) i
    (Finset.inf_induction (p := fun X : Submodule F F => Z ∈ keeping X ∧ Module.Finite F X) ⟨fun _ _ => trivial, inferInstance⟩
      (fun _ ⟨a, _⟩ _ ⟨b, _⟩ => ⟨keeping_inf a b, inferInstance⟩) fun i _ => ⟨k i, fin i⟩)
    (Finset.sup_induction (p := fun X : Submodule F F => Z ∈ keeping X ∧ Module.Finite F X) ⟨mem_keeping.2 (by simp), inferInstance⟩
      (fun _ ⟨a, _⟩ _ ⟨b, _⟩ => ⟨keeping_sup a b, inferInstance⟩) fun i _ => ⟨k i, fin i⟩)
  have spans (S : Finset ι) : S.inf V ≤ ⨆ T ≥ S, F ∙ c T := by
    induction S using WellFoundedGT.induction with | _ S ih
    intro x m
    rw [← sub_add_cancel x (x * c S)]
    refine add_mem (Finset.sup_le (a := ⨆ T ≥ S, F ∙ c T) (fun t n => ?_) (h S Sᶜ disjoint_compl_right ⟨sub_mem m (smul_mem _ x (mem S)), rest S x m⟩))
      (mem_iSup_of_mem S (mem_iSup_of_mem (subset_refl S) (mem_span_singleton.2 ⟨x, rfl⟩)))
    rw [inf_comm, ← Finset.inf_insert]
    exact (ih _ (Finset.ssubset_insert (by simpa using n))).trans (biSup_mono fun _ => (Finset.subset_insert ..).trans)
  have indep (x y : Finset ι → F) (e : ∑ S, x S * c S = ∑ S, y S * c S) (S) : x S * c S = y S * c S := by
    induction S using WellFoundedLT.induction with | _ S ih
    have := congr($e * c S)
    rwa [← sub_eq_zero, ← sub_mul, ← Finset.sum_sub_distrib, Finset.sum_mul, Fintype.sum_eq_single S, ← sub_mul, mul_assoc, idem, sub_mul, sub_eq_zero] at this
    intro T n
    by_cases l : T ⊆ S; · simp [ih T (l.ssubset_of_ne n)]
    obtain ⟨t, a, b⟩ := Finset.not_subset.1 l
    rw [← sub_mul, mul_assoc, kills S _ (Finset.le_sup (f := V) (Finset.mem_compl.2 b) (Finset.inf_le (f := V) a (mem T))), mul_zero]
  obtain ⟨y, one⟩ := (mem_span_range_iff_exists_fun F (v := c) (x := 1)).1 (by simpa [span_range_eq_iSup] using spans ∅ (x := 1) trivial)
  simp only [smul_eq_mul] at one
  have orth T S : c T * (y S * c S) = if T = S then c S else 0 := by
    simpa [mul_assoc] using indep (c T * y ·) (if T = · then 1 else 0) (by simp [mul_assoc, ← Finset.mul_sum, one]) S
  refine ⟨fun t => ∑ S with t ∈ S, y S * c S, fun t => ⟨⟨sum_mem fun S m => (V t).smul_mem (y S) (Finset.inf_le (f := V) (Finset.mem_filter.1 m).2 (mem S)), fun {x} m => ?_⟩,
    .sum_right _ _ _ fun S _ => ?_, fun _ => .sum_right _ _ _ fun S _ => .sum_left _ _ _ fun T _ => ?_⟩⟩
  · refine (spans {t}).trans (c := LinearMap.eqLocus (.mulRight F (∑ S with t ∈ S, y S * c S)) .id) (iSup₂_le fun T l => ?_) (x := x) (by simpa)
    simp [Finset.mul_sum, orth, l (Finset.mem_singleton_self t)]
  · simpa only [mul_assoc, (com S).eq, commute_iff_eq] using indep (Z * y ·) (y · * Z)
      (by simp only [mul_assoc, (com _).eq, ← Finset.mul_sum, one]; simp [← mul_assoc, ← Finset.sum_mul, one]) S
  · obtain rfl | n := eq_or_ne S T; · rfl
    simp [commute_iff_eq, mul_assoc, orth, n, n.symm]

structure Splits {Ω : Type} [MeasurableSpace Ω] (P : Label F Ω) (A : ι → Set Ω) (V : ι → Submodule F F) : Prop where
  meas (i) : MeasurableSet (A i)
  projects (i) : Projects (P (A i)) (V i)

theorem Distributive.exists_splits [Saturated F] [Countable ι] (h : Distributive V) (fin : ∀ i, Module.Finite F (V i)) (i : Z * Z = Z) (k : ∀ i, Z ∈ keeping (V i)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Label F Ω) (A : ι → Set Ω), Splits P A V ∧ ∃ B, MeasurableSet B ∧ P B = Z := by
  classical
  choose e H using fun s : Finset ι => (h.comp (.subtype (· ∈ s))).exists_finite (fun _ => fin _) i fun _ => k _
  choose g p using fun i => exists_projects (V i)
  let E (i : ι) (s : Finset ι) : F := if m : i ∈ s then e s ⟨i, m⟩ else 0
  let U := Ultrafilter.of (atTop : Filter (Finset ι))
  have ev i j : ∀ᶠ s in U, Projects (E i s) (V i) ∧ Commute Z (E i s) ∧ Commute (E i s) (E j s) :=
    Ultrafilter.of_le _ <| (eventually_ge_atTop {i, j}).mono fun s l => by
      have a : i ∈ s := l (by simp)
      have b : j ∈ s := l (by simp)
      simp only [E, a, b, dite_true]; exact ⟨(H s ⟨i, a⟩).1, (H ..).2.1, (H ..).2.2 _⟩
  have := Saturated.neBot (R := F) U
  obtain ⟨L, l⟩ := Eventually.exists (f := limits F U) <| eventually_countable_forall.2 fun i => eventually_countable_forall.2 fun j =>
    (Limit.eq_of_eventually (s := fun L => L (E i) * g i) (t := (· (E i))) ((ev i j).mono fun _ h => (p i).mul h.1.mem)).and <|
    (Limit.eq_of_eventually (s := fun L => g i * L (E i)) (t := fun _ => g i) ((ev i j).mono fun _ h => h.1.mul (p i).mem)).and <|
    (Limit.eq_of_eventually (s := fun L => Z * L (E i)) (t := fun L => L (E i) * Z) ((ev i j).mono fun _ h => h.2.1.eq)).and <|
    Limit.commute ((ev i j).mono fun _ h => h.2.2)
  have pr i : Projects (L (E i)) (V i) := ⟨(p i).mem_iff.2 (l i i).1, fun m => by rw [← (p i).mul m, mul_assoc, (l i i).2.1]⟩
  obtain ⟨P, e⟩ := Spin.exists_events (fun o : Option ι => o.elim Z (L <| E ·)) (Option.rec i fun i => (pr i).idem) <| by
    rintro (_ | i) (_ | j)
    exacts [rfl, (l j j).2.2.1, (l i i).2.2.1.symm, (l i j).2.2.2]
  have m (o : Option ι) : MeasurableSet {x : Option ι → Bool | x o} := measurableSet_eq_fun (measurable_pi_apply o) measurable_const
  exact ⟨_, _, P, fun i => {x | x (some i)}, ⟨fun _ => m _, fun i => e (some i) ▸ pr i⟩, _, m none, e none⟩
end GaussianVarieties.Descent
