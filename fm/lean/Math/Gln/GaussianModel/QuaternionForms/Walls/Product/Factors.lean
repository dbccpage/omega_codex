import Gln.GaussianModel.QuaternionForms.Walls.Product.ProperForms

noncomputable section
namespace QuaternionForms
open Walls Walls.Brackets Variety Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false

variable {B B' R R' R'' ι ι' ι'' α : Type} [NRing B] [NRing R] [Fintype ι] [NRing B'] [NRing R'] [Fintype ι'] [NRing R''] [Fintype ι'']
  {Z : Variety B R ι} {y : Pt B} {y' : Pt B'} [y.IsAnchored] [y'.IsAnchored]

namespace Walls.Product

theorem isCurrent_add {I J} (C : IsCurrent (Z.coords y) I) (D : IsCurrent (Z.coords y) J) : IsCurrent (Z.coords y) fun φ c => I φ c + J φ c where
  measure c := (C.measure c).add (D.measure c)
  mul_comm t := by rw [C.mul_comm t, D.mul_comm t]
  hess_affine t a := by rw [C.hess_affine t a, D.hess_affine t a, add_zero]
  chain t a d e := by
    obtain ⟨p, q⟩ := C.chain t a d e
    obtain ⟨r, s⟩ := D.chain t a d e
    simp only [Finset.sum_add_distrib]
    exact ⟨fun g b => by rw [p g b, r g b], by rw [q, s]; ring⟩

structure Basic (φ : Z.space y → ℝ) (c : Multiset (Form (Z.space y))) : Prop where
  continuous : Continuous φ
  compact : HasCompactSupport φ
  out : ∃ (K : _) (f : ι → Z.space y → ℝ) (ψ : ℕ → ι → Pt R → ℝ≥0∞) (δ : ℕ → ℝ),
    (∀ x ∈ tsupport φ, K ∈ boxes (Z.coords y) x ∧ ∀ i, SmoothAt (Z.coords y) (f i) x) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ n i, Z.IsForm y K (δ n) i (f i) (ψ n i)) ∧ c = Finset.univ.val.map fun i => .hess (-f i)

theorem eq_of_basic {I φ c} {r : ℝ} (C : IsCurrent (Z.coords y) I) (n : ∀ φ c, c.card ≠ Fintype.card ι → I φ c = 0)
    (e : ∀ φ c, Tests (Z.coords y) φ c → Basic φ c → I φ c = r * Z.inter y φ c) (t : Tests (Z.coords y) φ c) : I φ c = r * Z.inter y φ c := by
  have D := Z.isInter y
  suffices Z.IsInter y fun φ c => I φ c + (1 - r) * Z.inter y φ c by linarith [this.unique t]
  refine ⟨isCurrent_add C (D.1.const_mul _), fun k => by simp [n _ _ k, D.card k], fun c k b z f => ?_⟩
  rw [e _ _ ⟨.of_continuous c k, Multiset.forall_mem_map_iff.2 fun i _ x m => by exact ((b x m).2 i).neg⟩ ⟨c, k, _, _, _, _, b, z, f, rfl⟩,
    ← add_mul, add_sub_cancel, one_mul]
  exact D.zeros c k b z f

theorem integral_zerosOn (ψ) (f : Pt R → ℝ) : ∫ x, f x ∂Z.zerosOn y ψ = ∫ x, f x ∂Z.zeros y ψ := by
  rw [zerosOn, integral_subtype_comap (Z.measurableSet_space y), Measure.restrict_eq_self_of_ae_mem ae_mem_space]

variable {P : Variety B' R' ι'} {J : Type} [Fintype J] {C S I : J → Type} [∀ j, NRing (C j)] [∀ j, NRing (S j)] [∀ j, Fintype (I j)]
  {Z : ∀ j, Variety (C j) (S j) (I j)} {π : ∀ j, (Z j).Hom P} (p : IsProduct π) {y : ∀ j, Pt (C j)} [∀ j, (y j).IsAnchored]
  (e : ∀ j, y'.comap (π j).base = y j) {φ : ∀ j, (Z j).space (y j) → ℝ} {c : ∀ j, Multiset (Form ((Z j).space (y j)))}
include p

theorem bijective_lines : Bijective fun a : Σ j, I j => (π a.1).line a.2 := by
  refine ⟨fun ⟨j, a⟩ ⟨k, b⟩ e => ?_, fun l => Sigma.exists.2 (p.line l)⟩
  obtain rfl : j = k := by_contra fun n => (p.indep n).line a b e
  simpa using e

theorem exists_glue (f : ∀ j, I j → α) : ∃ F : ι' → α, ∀ j i, F ((π j).line i) = f j i :=
  ((bijective_lines p).comp_right.2 fun a => f a.1 a.2).imp fun _ e j i => congrFun e ⟨j, i⟩

theorem map_lines (F : ι' → α) : Finset.univ.val.map F = ∑ j, Finset.univ.val.map fun i => F ((π j).line i) := by
  have {κ : Type} (s : Finset κ) (f : κ → α) : s.val.map f = ∑ i ∈ s, {f i} := by
    rw [← Finset.sum_multiset_singleton]; exact map_sum (Multiset.mapAddMonoidHom f) ..
  simp only [this]
  rw [← (bijective_lines p).sum_comp, Fintype.sum_sigma]

theorem card_lines : ∑ j, Fintype.card (I j) = Fintype.card ι' := by simpa using Fintype.card_of_bijective (bijective_lines p)

omit p in
theorem mem_tsupport {s : Finset J} {x} (m : x ∈ tsupport (∏ j ∈ s, φ j ∘ (π j).map (e j))) {j} (i : j ∈ s) : (π j).map (e j) x ∈ tsupport (φ j) := by
  obtain ⟨f, h⟩ := Finset.dvd_prod_of_mem (fun j => φ j ∘ (π j).map (e j)) i
  rw [h] at m
  exact tsupport_comp_subset_preimage (φ j) ((π j).continuous_map (e j)) (tsupport_mul_subset_left m)

theorem tests_prod_comp_projection (t : ∀ j, Tests ((Z j).coords (y j)) (φ j) (c j)) :
    Tests (P.coords y') (∏ j, φ j ∘ (π j).map (e j)) (∑ j, (c j).map (.comap ((π j).map (e j)))) := by
  choose r b using fun j => (t j).bounded
  refine ⟨⟨?_, ⟨∏ j, r j, fun x => ?_⟩, ((p.isProperMap e).isCompact_preimage (isCompact_univ_pi fun j => (t j).compact)).of_isClosed_subset
    (isClosed_tsupport _) fun x m j _ => mem_tsupport e m (by simp)⟩, fun q m x i => ?_⟩
  · rw [Finset.prod_fn]
    exact Finset.measurable_prod _ fun j _ => (t j).measurable.comp ((π j).continuous_map _).measurable
  · rw [Finset.prod_apply, Finset.abs_prod]
    gcongr
    apply b
  · obtain ⟨j, k, m⟩ := Multiset.mem_sum.1 m
    obtain ⟨q, n, rfl⟩ := Multiset.mem_map.1 m
    exact ((t j).smooth q n _ (mem_tsupport e i k)).comap ((π j).pulls _)

theorem integral_factors {ψ : ∀ j, I j → Pt (S j) → ℝ≥0∞} {χ} (h : ∀ j i, (Z j).IsMinimum (y j) i (ψ j i))
    (r : ∀ j i, χ ((π j).line i) = fun x : Pt R' => ψ j i (x.comap (π j).ring)) (m : ∀ j, Measurable (φ j)) :
    ∫ x, (∏ j, φ j ∘ (π j).map (e j)) x ∂P.zerosOn y' χ = ∏ j, ∫ x, φ j x ∂(Z j).zerosOn (y j) (ψ j) := by
  choose n h using fun j i => proper (h j i)
  choose f m E using fun j => (embedding (Z j) (y j)).exists_measurable_extend (m j) fun _ => ⟨0⟩
  simp only [← E, Finset.prod_apply, comp_apply, Hom.coe_map, integral_zerosOn]
  rw [integral_zerosOn χ fun x => ∏ j, f j (x.comap (π j).ring), ← integral_fintype_prod_eq_prod, ← p.map_zeros e h fun j i x _ => congrFun (r j i) x,
    integral_map (Measurable.aemeasurable (measurable_pi_iff.2 fun j => Continuous.measurable (by fun_prop)))]
  exact (Finset.measurable_prod _ fun j _ => (m j).comp (measurable_pi_apply j)).aestronglyMeasurable

variable (φ c) in
def Factors : Prop :=
  P.inter y' (∏ j, φ j ∘ (π j).map (e j)) (∑ j, (c j).map (.comap ((π j).map (e j)))) = ∏ j, (Z j).inter (y j) (φ j) (c j)

theorem factors_basic (b : ∀ j, Basic (φ j) (c j)) : Factors e φ c := by
  choose K f ψ δ s z h E using fun j => (b j).out
  obtain ⟨F, u⟩ := exists_glue p fun j i => f j i ∘ (π j).map (e j)
  choose χ v using fun n => exists_glue p fun j i (x : Pt R') => ψ j n i (x.comap (π j).ring)
  have T := tests_prod_comp_projection p e (c := 0) fun j => tests_zero_iff_isTest.2 (.of_continuous (b j).1 (b j).2)
  have s (x) (m : x ∈ tsupport (∏ j, φ j ∘ (π j).map (e j))) (j) := s j _ (mem_tsupport e m (Finset.mem_univ j))
  have := (P.isInter y').zeros (K := ⋂ j, (π j).map (e j) ⁻¹' K j) (f := F) (ψ := χ) (δ := fun n => ∑ j, |δ j n|)
    (by rw [Finset.prod_fn]; exact continuous_finsetProd _ fun j _ => (b j).1.comp (by fun_prop)) T.compact
    (fun x m => ⟨iInter_mem.2 fun j => ((π j).pulls _).tendsto x (s x m j).1, fun l => by
      obtain ⟨j, i, rfl⟩ := p.line l
      exact u j i ▸ ((π j).pulls _).smoothAt ((s x m j).2 i)⟩)
    (by simpa using tendsto_finsetSum .univ fun j _ => (z j).abs) fun n l => by
      obtain ⟨j, i, rfl⟩ := p.line l
      rw [u, v]
      exact isForm_mono (isForm_comap (π j) (e j) (h j n i)) (iInter_subset _ j)
        ((le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (δ j n)) (Finset.mem_univ j)))
  simp only [integral_factors p e (fun j i => (h j _ i).1) (v _) fun j => (b j).1.measurable] at this
  have := tendsto_nhds_unique this (tendsto_finsetProd .univ fun j _ => ((Z j).isInter (y j)).zeros (b j).1 (b j).2 (‹∀ j, ∀ x ∈ tsupport (φ j), _› j) (z j) (h j))
  simp only [map_lines p, u] at this
  simp only [Factors, E, Multiset.map_map]
  exact this

theorem factors_card (t : ∀ j, Tests ((Z j).coords (y j)) (φ j) (c j)) (n : ∀ j, (c j).card = Fintype.card (I j)) (s : Finset J)
    (b : ∀ j ∉ s, Basic (φ j) (c j)) : Factors e φ c := by
  classical
  induction s using Finset.induction generalizing φ c with
  | empty => exact factors_basic p e fun j => b j (by simp)
  | insert j s _ ih =>
    have U (ψ) : ∏ i, update φ j ψ i ∘ (π i).map (e i) = (∏ i ∈ .univ \ {j}, φ i ∘ (π i).map (e i)) * ψ ∘ (π j).map (e j) := by
      simp only [apply_update fun i (f : _ → ℝ) => f ∘ (π i).map (e i), Finset.prod_update_of_mem (Finset.mem_univ j), mul_comm]
    have V (q) : ∑ i, (update c j q i).map (Form.comap ((π i).map (e i))) =
        q.map (Form.comap ((π j).map (e j))) + ∑ i ∈ .univ \ {j}, (c i).map (Form.comap ((π i).map (e i))) := by
      simp only [apply_update fun i => Multiset.map (Form.comap ((π i).map (e i))), Finset.sum_update_of_mem (Finset.mem_univ j)]
    have T {ψ q} (u : Tests ((Z j).coords (y j)) ψ q) (i) : Tests ((Z i).coords (y i)) (update φ j ψ i) (update c j q i) := by
      obtain rfl | h := eq_or_ne i j
      · simpa
      · simpa [h] using t i
    have D := isCurrent_map (P.isInter y').1 ((π j).pulls (e j)) fun ψ u => (tests_add_iff.1 (V 0 ▸ U ψ ▸ tests_prod_comp_projection p e (T (tests_zero_iff_isTest.2 u)))).2
    rw [Factors, Finset.prod_eq_prod_sdiff_singleton_mul (Finset.mem_univ j), Finset.prod_eq_prod_sdiff_singleton_mul (Finset.mem_univ j),
      Finset.sum_eq_sum_sdiff_singleton_add (Finset.mem_univ j), add_comm]
    refine eq_of_basic D (fun ψ q k => (P.isInter y').card ?_) (fun ψ q u k => ?_) (t j)
    · rw [← card_lines p, Finset.sum_eq_sum_sdiff_singleton_add (Finset.mem_univ j), add_comm]
      simpa [n]
    have := ih (T u) (fun i => ?_) fun i m => ?_
    · rw [← U, ← V, this, Finset.prod_eq_prod_sdiff_singleton_mul (Finset.mem_univ j)]
      exact congrArg₂ _ (Finset.prod_congr rfl (by simp +contextual)) (by simp)
    all_goals obtain rfl | h := eq_or_ne i j
    · obtain ⟨_, _, _, _, -, -, -, rfl⟩ := k.out
      simp
    · simp [h, n]
    · simpa
    · simpa [h] using b i (by simp [h, m])

theorem factors (t : ∀ j, Tests ((Z j).coords (y j)) (φ j) (c j)) : Factors e φ c := by
  by_cases! n : ∀ j, (c j).card = Fintype.card (I j)
  · exact factors_card p e t n .univ (by simp)
  obtain ⟨j, n⟩ := n
  refine .trans ?_ (Finset.prod_eq_zero (Finset.mem_univ j) (((Z j).isInter _).card n)).symm
  by_cases! l : ∀ j, (c j).card ≤ Fintype.card (I j)
  · refine (P.isInter y').card ?_
    simpa [← card_lines p] using (Finset.sum_lt_sum (fun j _ => l j) ⟨j, Finset.mem_univ j, (l j).lt_of_ne n⟩).ne
  obtain ⟨i, l⟩ := l
  refine (π i).inter_legs (e i) (c i) 0 (tests_prod_comp_projection p e t) ?_
    (fun x m => ⟨fun q k => (t i).smooth q k _ (mem_tsupport e m (by simp)), by simp⟩) (by simpa)
  simpa using Finset.single_le_sum (f := fun j => (c j).map (Form.comap ((π j).map (e j)))) (by simp) (Finset.mem_univ i)

end Walls.Product

namespace Variety
open Walls.Product

theorem Hom.inter_map {P : Variety B' R' ι'} (π : Z.Hom P) (e : y'.comap π.base = y) (s : Surjective π.line) {φ c} (t : Tests (Z.coords y) φ c) :
    P.inter y' (φ ∘ π.map e) (c.map (.comap (π.map e))) = Z.inter y φ c := by
  simpa only [Product.Factors, Fintype.prod_unique, Fintype.sum_unique] using
    factors (π := fun _ : Unit => π) ⟨Subsingleton.pairwise, fun l => ⟨(), s l⟩⟩ (fun _ => e) fun _ => t

variable {P : Variety B R' ι'}

theorem Hom.Indep.inter_prod {Y : Variety B R'' ι''} {π : Z.Hom P} {σ : Y.Hom P} (p : π.Indep σ) (s : ∀ l, l ∈ range π.line ∨ l ∈ range σ.line)
    (e : y.comap π.base = y) (e' : y.comap σ.base = y) {φ φ' c c'} (t : Tests (Z.coords y) φ c) (t' : Tests (Y.coords y) φ' c') :
    P.inter y (φ ∘ π.map e * φ' ∘ σ.map e') (c.map (.comap (π.map e)) + c'.map (.comap (σ.map e'))) = Z.inter y φ c * Y.inter y φ' c' := by
  let S : Bool → Type := (cond · R R'')
  let I : Bool → Type := (cond · ι ι'')
  let _ : ∀ j : Bool, NRing (S j) := fun | false => ‹NRing R''› | true => ‹NRing R›
  let _ : ∀ j, Fintype (I j) := fun | false => ‹Fintype ι''› | true => ‹Fintype ι›
  let V : ∀ j : Bool, Variety B (S j) (I j) := fun | false => Y | true => Z
  let τ : ∀ j : Bool, (V j).Hom P := fun | false => σ | true => π
  have q : IsProduct τ := ⟨by rintro (_ | _) (_ | _) n; exacts [(n rfl).elim, p.symm, p, (n rfl).elim], fun l => Bool.exists_bool.2 (s l).symm⟩
  have := factors q (y' := y) (y := fun _ => y) (Bool.rec e' e) (φ := Bool.rec φ' φ) (c := Bool.rec c' c) (Bool.rec t' t)
  rwa [Product.Factors, Fintype.prod_bool, Fintype.prod_bool, Fintype.sum_bool] at this

variable {J : Type} [Fintype J] {S I : J → Type} [∀ j, NRing (S j)] [∀ j, Fintype (I j)] {Z : ∀ j, Variety B (S j) (I j)} {π : ∀ j, (Z j).Hom P}

theorem IsProduct.isTest (p : IsProduct π) (e : ∀ j, y.comap (π j).base = y) {φ : ∀ j, (Z j).space y → ℝ} (t : ∀ j, IsTest (φ j)) :
    IsTest (∏ j, φ j ∘ (π j).map (e j)) ∧ ∀ x ∈ tsupport (∏ j, φ j ∘ (π j).map (e j)), ∀ j, (π j).map (e j) x ∈ tsupport (φ j) :=
  ⟨(tests_prod_comp_projection p e (c := 0) fun j => tests_zero_iff_isTest.2 (t j)).1, fun _ m j => mem_tsupport e m (Finset.mem_univ j)⟩

theorem IsProduct.inter_prod (p : IsProduct π) (e : ∀ j, y.comap (π j).base = y) {φ : ∀ j, (Z j).space y → ℝ} {c : ∀ j, Multiset (Form ((Z j).space y))}
    (t : ∀ j, Tests ((Z j).coords y) (φ j) (c j)) :
    P.inter y (∏ j, φ j ∘ (π j).map (e j)) (∑ j, (c j).map (.comap ((π j).map (e j)))) = ∏ j, (Z j).inter y (φ j) (c j) := factors p e t

end Variety
end QuaternionForms
