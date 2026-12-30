import Gln.GaussianModel.QuaternionForms.Walls.Defs
import Gln.GaussianModel.QuaternionForms.Zeros.Theorems

noncomputable section
namespace QuaternionForms.Variety
open Walls Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

variable {B B' B'' R R' R'' ι ι' ι'' : Type} [NRing B] [NRing R] [Fintype ι] [NRing B'] [NRing R'] [Fintype ι'] [NRing B''] [NRing R''] [Fintype ι'']
  {Z : Variety B R ι} {P : Variety B' R' ι'} {Q : Variety B'' R'' ι''} {y : Pt B} {y' : Pt B'} {y'' : Pt B''}

theorem Coord.mem {h} (k : Z.Coord y h) : (fun x => h x.1) ∈ Z.coords y := ⟨h, k, rfl⟩
@[simp] theorem depth_mem_coords (i) : (fun x => Z.depth i x.1) ∈ Z.coords y := (Coord.depth i).mem

variable (Z y) in
theorem isCompact_deep {c : ι → ℝ≥0∞} (p : ∀ i, 0 < c i) : IsCompact {x : Z.space y | ∀ i, c i ≤ Z.depth i x} := by
  have : Subtype.val '' {x : Z.space y | ∀ i, c i ≤ Z.depth i x} = {x | x.comap Z.alg = y} ∩ ⋂ i, {x | c i ≤ Z.depth i x} := by
    ext x
    simp only [mem_inter_iff, mem_iInter]
    exact ⟨fun ⟨z, h, e⟩ => e ▸ ⟨z.2.1, h⟩, fun h => ⟨⟨x, h.1, fun i => (p i).trans_le (h.2 i)⟩, h.2, rfl⟩⟩
  rw [Subtype.isCompact_iff, this]
  exact ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop))).isCompact

private theorem exists_pos_le {X : Type} [TopologicalSpace X] {K : Set X} (k : IsCompact K) {t : X → ℝ≥0∞} (c : Continuous t) (p : ∀ x, 0 < t x) :
    ∃ c > 0, ∀ x ∈ K, c ≤ t x := by
  obtain rfl | n := K.eq_empty_or_nonempty
  · exact ⟨1, by simp⟩
  obtain ⟨x, -, m⟩ := k.exists_isMinOn n c.continuousOn
  exact ⟨_, p x, m⟩

theorem exists_deep {K : Set (Z.space y)} (k : IsCompact K) (i) : ∃ c > 0, ∀ x ∈ K, c ≤ Z.depth i x :=
  exists_pos_le k (by fun_prop) fun x => x.2.2 i

instance : SigmaCompactSpace (Z.space y) := by
  refine ⟨fun n : ℕ => _, fun n => Z.isCompact_deep y (c := fun _ => (n : ℝ≥0∞)⁻¹) (by simp), eq_univ_of_forall fun x => mem_iUnion.2 ?_⟩
  exact (eventually_all.2 fun i => ENNReal.tendsto_inv_nat_nhds_zero.eventually_le_const (x.2.2 i)).exists

theorem boxed {H : Set (Z.space y → ℝ≥0∞)} (m : ∀ i, (fun x => Z.depth i x.1) ∈ H) : Boxed H := by
  refine ⟨fun x => ?_⟩
  choose c p l using fun i => exists_between (x.2.2 i)
  refine ⟨_, eventually_all.2 fun i => ?_, Z.isCompact_deep y p⟩
  refine Tendsto.eventually_const_le (l i) (tendsto_iff_comap.2 ?_)
  exact (iInf₂_le _ (m i)).trans (iInf_le _ (by fun_prop))

instance : Boxed (Z.coords y) := boxed depth_mem_coords

instance : WeaklyLocallyCompactSpace (Z.space y) := ⟨fun x =>
  let ⟨K, m, k⟩ := Boxed.out (H := Z.coords y) x
  ⟨K, k, (le_iInf₂ fun _ _ => le_iInf fun c => (c.tendsto x).le_comap : 𝓝 x ≤ boxes (Z.coords y) x) m⟩⟩

theorem isProperMap_of_depths {X : Type} [TopologicalSpace X] [T2Space X] [WeaklyLocallyCompactSpace X] {f : Z.space y → X} (c : Continuous f)
    (h : ∀ i, ∃ t : X → ℝ≥0∞, Continuous t ∧ (∀ x, 0 < t x) ∧ ∀ x, t (f x) = Z.depth i x) : IsProperMap f := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨c, fun K k => ?_⟩
  choose t a b e using h
  choose r p l using fun i => exists_pos_le k (a i) (b i)
  exact (Z.isCompact_deep y p).of_isClosed_subset (k.isClosed.preimage c) fun x m i => e i x ▸ l i _ m

namespace Hom
variable (π : Z.Hom P) (e : y'.comap π.base = y)

def map (x : P.space y') : Z.space y := ⟨x.1.comap π.ring, π.mapsTo e x.2⟩

@[simp] theorem coe_map (x) : (π.map e x : Pt R) = x.1.comap π.ring := rfl
@[fun_prop] theorem continuous_map : Continuous (π.map e) := by unfold map; fun_prop
theorem map_comp (σ : P.Hom Q) (e' : y''.comap σ.base = y') (e'') : (σ.comp π).map e'' = π.map e ∘ σ.map e' := rfl

theorem pulls : Pulls (π.map e) (P.coords y') (Z.coords y) := ⟨π.continuous_map e, by rintro _ ⟨h, k, rfl⟩; exact (π.coord e k).mem⟩

theorem realDepth_map (i) : Z.realDepth y i ∘ π.map e = P.realDepth y' (π.line i) := by ext; simp [realDepth, π.depth_eq]

theorem isProperMap (s : Surjective π.line) : IsProperMap (π.map e) :=
  isProperMap_of_depths (by fun_prop) <| s.forall.2 fun i => ⟨fun x => Z.depth i x, by fun_prop, fun x => x.2.2 i, fun _ => (π.depth_eq ..).symm⟩

theorem isProperMap_pair (σ : Q.Hom P) (e' : y'.comap σ.base = y'') (s : ∀ l, l ∈ range π.line ∨ l ∈ range σ.line) :
    IsProperMap fun x => (π.map e x, σ.map e' x) := by
  refine isProperMap_of_depths (by fun_prop) fun l => ?_
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := s l
  · exact ⟨fun x => Z.depth i x.1, by fun_prop, fun x => x.1.2.2 i, fun _ => (π.depth_eq ..).symm⟩
  · exact ⟨fun x => Q.depth i x.2, by fun_prop, fun x => x.2.2.2 i, fun _ => (σ.depth_eq ..).symm⟩

theorem comap_eq {P : Variety B R' ι'} {π : Z.Hom P} (b : π.base = .id B) (y : Pt B) : y.comap π.base = y := by rw [b]; rfl

end Hom

theorem IsProduct.isProperMap {J : Type} [Finite J] {C S I : J → Type} [∀ j, NRing (C j)] [∀ j, NRing (S j)] [∀ j, Fintype (I j)]
    {Z : ∀ j, Variety (C j) (S j) (I j)} {π : ∀ j, (Z j).Hom P} (p : IsProduct π) {y : ∀ j, Pt (C j)} (e : ∀ j, y'.comap (π j).base = y j) :
    IsProperMap fun x j => (π j).map (e j) x := by
  refine isProperMap_of_depths (by fun_prop) fun l => ?_
  obtain ⟨j, i, rfl⟩ := p.line l
  exact ⟨fun x => (Z j).depth i (x j), by fun_prop, fun x => (x j).2.2 i, fun _ => ((π j).depth_eq ..).symm⟩

end QuaternionForms.Variety
