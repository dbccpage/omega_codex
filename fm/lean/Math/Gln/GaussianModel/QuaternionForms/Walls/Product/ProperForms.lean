import Gln.GaussianModel.QuaternionForms.Walls.Concave.Main
import Gln.GaussianModel.QuaternionForms.Walls.Product.Overdetermined

noncomputable section
namespace QuaternionForms
open Walls Walls.Brackets Variety Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

variable {B B' R R' ι ι' α : Type} [NRing B] [NRing R] [Fintype ι] [NRing B'] [NRing R'] [Fintype ι'] {Z : Variety B R ι} {y : Pt B} {y' : Pt B'}

namespace Walls.Product

theorem exists_family {c : Multiset α} (n : c.card = Fintype.card ι) : ∃ f : ι → α, Finset.univ.val.map f = c := by
  classical
  have σ : ι ≃ c := Fintype.equivOfCardEq (by simp [n])
  exact ⟨(fun a : c => a.1) ∘ σ, by rw [← Multiset.map_map, Multiset.map_univ_val_equiv, Multiset.map_univ_coe]⟩

theorem exists_extend (j : ι ↪ ι') (f : ι → α) {c : Multiset α} (n : Fintype.card ι + c.card = Fintype.card ι') :
    ∃ F : ι' → α, (∀ i, F (j i) = f i) ∧ (∀ l ∉ range j, F l ∈ c) ∧ Finset.univ.val.map F = Finset.univ.val.map f + c := by
  classical
  obtain ⟨σ, e⟩ : ∃ σ : ι ⊕ ↥(range j)ᶜ ≃ ι', ∀ i, σ (.inl i) = j i :=
    ⟨((Equiv.ofInjective j j.injective).sumCongr (.refl _)).trans (Equiv.Set.sumCompl _), fun _ => rfl⟩
  obtain ⟨g, rfl⟩ := exists_family (ι := ↥(range j)ᶜ) (c := c) (by rw [← Fintype.card_congr σ, Fintype.card_sum] at n; exact Nat.add_left_cancel n)
  refine ⟨Sum.elim f g ∘ σ.symm, by simp [← e], σ.surjective.forall.2 (Sum.rec (by simp [e]) (by simp)), ?_⟩
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv, ← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.map_disjSum]
  rfl

theorem polyhedralOn_linear {H K} {f : Z.space y → ℝ} (m : f ∈ linearOn H K) : PolyhedralOn H f K := ⟨0, fun _ => f, fun _ => m, by simp⟩

theorem proper {i ψ} (h : Z.IsMinimum y i ψ) : ∃ n, Z.Proper y i n ψ := by
  obtain ⟨n, b, m, c, h, p, q, a, e⟩ := h
  have (s : Finset (Fin m)) : Z.Proper y i n fun x => min (min (n * Z.depth i x) b) (⨅ a ∈ s, c a + h a x) := by
    induction s using Finset.induction with
    | empty => simpa using isProper_min_const p q
    | insert j s _ ih => exact (ih.min_add (a j).1 (a j).2.isPot).congr fun x _ => by simp only [Finset.iInf_insert]; ac_rfl
  exact ⟨n, (this .univ).congr fun x m => by simp [e x m]⟩

theorem isForm_mono {K L δ ε i f ψ} (h : Z.IsForm y K δ i f ψ) (s : L ⊆ K) (l : δ ≤ ε) : Z.IsForm y L ε i f ψ :=
  let ⟨a, ⟨n, g, m, e⟩, k, b, c⟩ := h
  ⟨a, ⟨n, g, fun a => Elem.linearOn_mono s (m a), fun x m => e x (s m)⟩, k, Elem.linearOn_mono s b, fun x m => (c x (s m)).trans l⟩

theorem isForm_comap {P : Variety B' R' ι'} (π : Z.Hom P) (e : y'.comap π.base = y) {K δ i f ψ} (h : Z.IsForm y K δ i f ψ) :
    P.IsForm y' (π.map e ⁻¹' K) δ (π.line i) (f ∘ π.map e) fun x => ψ (x.comap π.ring) := by
  obtain ⟨⟨n, b, m, c, h, p, q, a, r⟩, s, k, l, t⟩ := h
  exact ⟨⟨n, b, m, c, _, p, q, fun j => ⟨(a j).1, π.coord e (a j).2⟩, fun x m => by rw [π.depth_eq]; exact r _ (π.mapsTo e m)⟩,
    (π.pulls e).polyhedralOn s, _, (π.pulls e).linearOn l, fun x => t (π.map e x)⟩

variable (Z y) in
theorem embedding : MeasurableEmbedding (Subtype.val : Z.space y → Pt R) := .subtype_coe (Z.measurableSet_space y)

theorem restrict_forms {μ} (W : Z.HasWalls y μ) {K f} {ψ : ι → Pt R → ℝ≥0∞} (h : ∀ i, Z.IsForm y K 0 i (f i) (ψ i)) :
    (μ (Finset.univ.val.map f)).restrict (inner (Z.coords y) K) = (Z.zerosOn y ψ).restrict (inner (Z.coords y) K) := by
  have := restrict_family W.1 (K := K) (g := f) (fun i => ⟨(h i).polyhedral.concOn, by
    obtain ⟨l, m, e⟩ := (h i).near
    exact ⟨_, (affineOn_linear m).const_mul (r := -1), fun x m => by linarith [abs_nonpos_iff.1 (e x m)]⟩⟩) Finset.univ.val 0
  rw [add_zero, add_zero] at this
  ext S m
  rw [this, Measure.restrict_apply m, Measure.restrict_apply m]
  exact W.zeros (fun i => ⟨(h i).1, (h i).2⟩) (m.inter isOpen_inner.measurableSet) fun _ m => m.2

theorem fibred [y.IsAnchored] [y'.IsAnchored] {P : Variety B' R' ι'} (π : Z.Hom P) (e : y'.comap π.base = y) {μ} (W : P.HasWalls y' μ) :
    Fibred (P.coords y') (Z.coords y) (π.map e) μ (Fintype.card ι) := by
  classical
  intro x K b K' b'
  obtain ⟨L, b, -, form⟩ := P.exists_form y' b
  obtain ⟨L', b', -, form'⟩ := Z.exists_form y b'
  refine ⟨inner _ _, boxes_nhds (inter_mem b (mem_map.1 ((π.pulls e).tendsto x b'))), fun p n a => ?_⟩
  obtain ⟨f, rfl⟩ := exists_family n
  choose ψ h using fun i => form' i (f i) (a _ (by simp))
  refine ⟨Z.zerosOn y ψ, by unfold zerosOn; infer_instance, fun c a N m z => ?_⟩
  by_cases n : Fintype.card ι + c.card = Fintype.card ι'
  swap
  · rw [W.card (by simpa using n)]; rfl
  obtain ⟨F, old, new, E⟩ := exists_extend π.line ((· ∘ π.map e) ∘ f) n
  have k (l : ι') : ∃ χ, P.IsForm y' (L ∩ π.map e ⁻¹' L') 0 l (F l) χ ∧ ∀ i, π.line i = l → ∀ x, χ x = ψ i (x.comap π.ring) := by
    obtain ⟨i, rfl⟩ | n := em (l ∈ range π.line)
    · rw [old]
      exact ⟨_, isForm_mono (isForm_comap π e (h i)) inter_subset_right le_rfl, by simp⟩
    · exact (form l _ (a _ (new l n))).imp fun χ k => ⟨isForm_mono k inter_subset_left le_rfl, fun i e => (n ⟨i, e⟩).elim⟩
  choose χ k r using k
  choose u U using fun i => proper (h i).1
  choose v V using fun i => proper (k i).1
  rw [Multiset.map_map, ← E, ← Measure.restrict_apply (m.preimage (π.continuous_map e).measurable), restrict_forms W k]
  refine Measure.absolutelyContinuous_restrict ?_
  rw [zerosOn, (embedding ..).comap_apply] at z ⊢
  refine measure_mono_null (t := Pt.comap π.ring ⁻¹' (Subtype.val '' N)) (image_subset_iff.2 fun x m => ⟨_, m, rfl⟩)
    (Measure.preimage_null_of_map_null (Continuous.aemeasurable (by fun_prop)) ?_)
  rw [π.map_zeros e U (fun l _ => V l) fun i x _ => r _ i rfl x, Measure.smul_apply, z, smul_zero]

end Walls.Product

namespace Variety
open Walls.Product
variable [y.IsAnchored] [y'.IsAnchored]

theorem inter_depths {φ : Z.space y → ℝ} (c : Continuous φ) (k : HasCompactSupport φ) (n : ∀ x ∈ tsupport φ, ∀ i, Z.depth i x ≠ ⊤) :
    Z.inter y φ (Finset.univ.val.map fun i => .sq (Z.realDepth y i)) =
      ∫ s : ι → ℝ in univ.pi fun _ => Ioi 0, ∫ x, φ x ∂(Z.gauss y fun i => (s i).toNNReal).comap Subtype.val := by
  obtain ⟨μ, W⟩ := Z.exists_walls y
  obtain ⟨χ, b, one⟩ := exists_bump (H := Z.coords y) (U := {x | ∀ i, Z.depth i x ≠ ⊤}) k fun x m => eventually_all.2 fun i =>
    (tendsto_coord (depth_mem_coords i) (by fun_prop)).eventually_ne (n x m i)
  have t : Inside (Z.coords y) (tsupport χ) φ := ⟨b.isTest.compact, c, fun x m => (one x m).mono fun z e => subset_tsupport _ (by simp [e])⟩
  have fin (i x) (m : x ∈ tsupport χ) := b.tsupport_subset m i
  have lin (i) : Z.realDepth y i ∈ linearOn (Z.coords y) (tsupport χ) := Elem.coord_mem_linearOn (depth_mem_coords i) (by fun_prop) (fin i)
  have a (i) := affineOn_linear (lin i)
  have E := W.isBrackets.eq_sq (h := Finset.univ.val.map (Z.realDepth y)) t.testOn.1 (Multiset.forall_mem_map_iff.2 fun i _ x m => ⟨_, t.box m, a i⟩)
  have F := pair_squares W.1 t (c := 0) (by simp) a
  simp only [Multiset.map_map, add_zero] at E F
  refine (E.trans F).trans ((setIntegral_eq_integral_of_forall_compl_eq_zero fun s n => ?_).symm.trans
    (setIntegral_congr_fun (.univ_pi fun _ => measurableSet_Ioi) fun s m => ?_))
  · obtain ⟨i, n⟩ := not_forall.1 (mem_univ_pi.not.1 n)
    obtain ⟨m, e⟩ := Multiset.exists_cons_of_mem (Finset.mem_univ_val i)
    rw [e, Multiset.map_cons]
    exact pair_wall_eq_zero W.1 t (a i) fun ⟨x, m, e⟩ => n (e ▸ ENNReal.toReal_pos (x.2.2 i).ne' (fin i x m))
  have p (i) : 0 < s i := m i trivial
  refine (pair_eq_setIntegral t.box).trans ?_
  rw [restrict_forms W (ψ := fun i x => min (Z.depth i x) (s i).toNNReal)]
  · exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x n => image_eq_zero_of_notMem_tsupport fun m => n (t.box m)
  intro i
  have e (x) (m : x ∈ tsupport χ) : (min (Z.depth i x) (s i).toNNReal).toReal = min (Z.realDepth y i x) (s i) := by
    simp [ENNReal.toReal_min (fin i x m), (p i).le, realDepth]
  refine ⟨⟨1, (s i).toNNReal, 0, nofun, nofun, one_pos, by simpa using p i, nofun, by simp⟩, ?_, 0, zero_mem _, fun x m => by simp [e x m]⟩
  obtain ⟨n, l, q, r⟩ := Elem.polyhedralOn_min (polyhedralOn_linear (lin i)) (polyhedralOn_linear (Submodule.smul_mem _ (s i) Elem.one_mem_linearOn))
  exact ⟨n, l, q, fun x m => (e x m).trans (by simpa using r x m)⟩

theorem inter_depth [Unique ι] {φ : Z.space y → ℝ} (c : Continuous φ) (k : HasCompactSupport φ) (n : ∀ x ∈ tsupport φ, Z.depth default x ≠ ⊤) :
    Z.inter y φ {.sq (Z.realDepth y default)} = ∫ s : ℝ in Ioi 0, ∫ x, φ x ∂(Z.gauss y fun _ => s.toNNReal).comap Subtype.val := by
  have := inter_depths c k fun x m => Unique.forall_iff.2 (n x m)
  obtain rfl : ‹Fintype ι› = Unique.fintype := Subsingleton.elim ..
  rw [← (volume_preserving_funUnique ι ℝ).symm.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)] at this
  refine this.trans ?_
  congr 2
  ext; simp

theorem Hom.inter_legs {P : Variety B' R' ι'} (π : Z.Hom P) (e : y'.comap π.base = y) {φ q} (c : Multiset (Form (Z.space y)))
    (l : Multiset ((Z.space y → ℝ) × (P.space y' → ℝ))) (t : Tests (P.coords y') φ q)
    (m : c.map (.comap (π.map e)) + l.map (fun p => .mul (p.1 ∘ π.map e) p.2) ≤ q)
    (a : ∀ x ∈ tsupport φ, (∀ q ∈ c, q.SmoothAt (Z.coords y) (π.map e x)) ∧ ∀ p ∈ l, SmoothAt (Z.coords y) p.1 (π.map e x))
    (n : 2 * Fintype.card ι < 2 * c.card + l.card) : P.inter y' φ q = 0 :=
  let ⟨_, W⟩ := P.exists_walls y'
  (fibred π e W).legs W.1 (π.pulls e) W.isBrackets t m (fun q m x i => (a x i).1 q m) (fun p m x i => (a x i).2 p m) n

end Variety
end QuaternionForms
