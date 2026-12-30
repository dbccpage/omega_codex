import Gln.GaussianModel.QuaternionForms.Walls.Smooth.Defs

noncomputable section
namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff

variable {X X' X'' κ : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X''] {H H₁ : Set (X → ℝ≥0∞)} {H' : Set (X' → ℝ≥0∞)}
  {H'' : Set (X'' → ℝ≥0∞)} {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : X} {K U V : Set X} {f g φ ψ : X → ℝ} {u w : X → F} {h : X → ℝ≥0∞} {r : ℝ} {q : Form X} {c c' : Multiset (Form X)} {π : X' → X}

attribute [fun_prop] AffineAt SmoothAt

namespace Elem

def ev (H : Set (X → ℝ≥0∞)) (x : X) (h : {h // h ∈ H ∧ Continuous h}) : ℝ≥0∞ := h.1 x

theorem continuous_ev : Continuous (ev H) := continuous_pi fun h => h.2.2

theorem boxes_eq : boxes H x = comap (ev H) (𝓝 (ev H x)) := by
  simp only [boxes, nhds_pi, Filter.pi, comap_iInf, comap_comap, iInf_subtype, iInf_and]
  rfl

theorem isRegion_ev {O} (o : IsOpen O) : IsRegion H (ev H ⁻¹' O) := fun x m => by
  rw [boxes_eq]
  exact preimage_mem_comap (o.mem_nhds m)

theorem boxes_induction {P : Set X → Prop} (m : K ∈ boxes H x) (top : P univ) (mono : ∀ U V, P U → U ⊆ V → P V)
    (inter : ∀ U V, P U → P V → P (U ∩ V)) (lt : ∀ h ∈ H, Continuous h → ∀ a < h x, P {y | a < h y})
    (gt : ∀ h ∈ H, Continuous h → ∀ a > h x, P {y | h y < a}) : P K := by
  let l : Filter X := ⟨{U | P U}, top, mono _ _, inter _ _⟩
  have : l ≤ boxes H x := le_iInf₂ fun h m => le_iInf fun k => (tendsto_order.2 ⟨lt h m k, gt h m k⟩ : Tendsto h l _).le_comap
  exact this m

theorem boxes_dichotomy (H : Set (X → ℝ≥0∞)) (k : IsCompact K) (x) : Kᶜ ∈ boxes H x ∨ ∃ y ∈ K, boxes H y = boxes H x := by
  by_cases m : ev H x ∈ ev H '' K
  · obtain ⟨y, m, e⟩ := m
    exact .inr ⟨y, m, by rw [boxes_eq, boxes_eq, e]⟩
  · exact .inl (mem_of_superset (isRegion_ev (k.image continuous_ev).isClosed.isOpen_compl x m) fun y a b => a ⟨y, b, rfl⟩)

end Elem
open Elem

theorem nhds_le_boxes : 𝓝 x ≤ boxes H x := boxes_eq (H := H) ▸ (continuous_ev.tendsto x).le_comap
theorem mem_of_mem_boxes (m : K ∈ boxes H x) : x ∈ K := mem_of_mem_nhds (nhds_le_boxes m)

theorem tendsto_coord (m : h ∈ H) (k : Continuous h) : Tendsto h (boxes H x) (𝓝 (h x)) :=
  tendsto_iff_comap.2 (iInf₂_le_of_le h m (iInf_le _ k))

theorem isRegion_interior : IsRegion H {x | K ∈ boxes H x} := fun x (m : K ∈ boxes H x) => by
  rw [boxes_eq, ((nhds_basis_opens _).comap _).mem_iff] at m
  obtain ⟨O, ⟨m, o⟩, s⟩ := m
  exact mem_of_superset (isRegion_ev o x m) fun y m => mem_of_superset (isRegion_ev o y m) s

theorem isRegion_affineAt : IsRegion H {x | AffineAt H f x} := fun x ⟨K, m, a⟩ =>
  mem_of_superset (isRegion_interior x m) fun _ m => ⟨K, m, a⟩

theorem isRegion_concaveAt : IsRegion H {x | ConcaveAt H f x} := fun x ⟨K, m, a⟩ =>
  mem_of_superset (isRegion_interior x m) fun _ m => ⟨K, m, a⟩

theorem isRegion_smoothAt : IsRegion H {x | SmoothAt H u x} := fun x ⟨n, h, Φ, d, a, e⟩ => by
  filter_upwards [isRegion_interior x e, eventually_all.2 fun i => isRegion_affineAt x (a i)] with y e a using ⟨n, h, Φ, d, a, e⟩

theorem isRegion_preimage {t : κ → X → ℝ≥0∞} {O} (m : ∀ a, t a ∈ H) (k : ∀ a, Continuous (t a)) (o : IsOpen O) : IsRegion H {x | (t · x) ∈ O} :=
  fun _ i => tendsto_pi_nhds.2 (fun a => tendsto_coord (m a) (k a)) (o.mem_nhds i)

@[simp] theorem isRegion_univ : IsRegion H univ := fun _ _ => univ_mem
theorem IsRegion.isOpen (o : IsRegion H U) : IsOpen U := isOpen_iff_mem_nhds.2 fun x m => nhds_le_boxes (o x m)
theorem IsRegion.inter (o : IsRegion H U) (p : IsRegion H V) : IsRegion H (U ∩ V) := fun x m => inter_mem (o x m.1) (p x m.2)

theorem exists_box [T2Space X] [Boxed H] (m : U ∈ boxes H x) : ∃ K ∈ boxes H x, K ⊆ U ∧ IsCompact K ∧ IsRegion H Kᶜ := by
  obtain ⟨C, n, k⟩ := Boxed.out (H := H) x
  have m := inter_mem m n
  rw [boxes_eq] at m ⊢
  obtain ⟨N, ⟨n, c⟩, s⟩ := ((closed_nhds_basis _).comap _).mem_iff.1 m
  exact ⟨_, preimage_mem_comap n, s.trans inter_subset_left, k.of_isClosed_subset (c.preimage continuous_ev) (s.trans inter_subset_right),
    isRegion_ev c.isOpen_compl⟩

theorem Boxed.locallyCompact [T2Space X] (H : Set (X → ℝ≥0∞)) [Boxed H] : LocallyCompactSpace X :=
  have : WeaklyLocallyCompactSpace X := ⟨fun x => (Boxed.out (H := H) x).imp fun _ k => ⟨k.2, nhds_le_boxes k.1⟩⟩
  inferInstance

end QuaternionForms.Walls
