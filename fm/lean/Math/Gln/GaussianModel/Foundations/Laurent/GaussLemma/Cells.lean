import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.Cover

noncomputable section
namespace GaussianFoundations.Laurent.Gauss
open Set Function Filter Topology MeasureTheory
variable {R G : Type} [OpField R] [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] {Γ : Subgroup G} {B B' T T' : Set G} {a b p q : Frame}

structure Meets (Γ : Subgroup G) (B : Set G) : Prop where
  isOpen : IsOpen B
  out (g g') : ∃ x ∈ Γ, g * x * g' ∈ B

theorem sum_cells {α β : Type*} [MeasurableSpace α] (u : Label R α) (f : SimpleFunc α β) : ∑ γ ∈ f.range, u (f ⁻¹' {γ}) = 1 := by
  rw [u.sum (fun _ _ => f.measurableSet_fiber _) (pairwiseDisjoint_fiber ..), ← u.univ]
  congr; ext; simp

namespace Meets
variable (h : Meets Γ B)
include h

theorem measurable : MeasurableSet B := h.isOpen.measurableSet

theorem inv : Meets Γ B⁻¹ := ⟨h.isOpen.inv, fun g g' => let ⟨x, m, k⟩ := h.out g'⁻¹ g⁻¹; ⟨x⁻¹, inv_mem m, by simpa [mul_assoc] using k⟩⟩

theorem translate (γ γ' : G) : Meets Γ {y | γ * y * γ' ∈ B} :=
  ⟨h.isOpen.preimage (by fun_prop), fun g g' => by simpa [mul_assoc] using h.out (γ * g) (g' * γ')⟩

theorem shrink : ∃ V ∈ 𝓝 (1 : G), ∃ B', Meets Γ B' ∧ ∀ y ∈ B', ∀ v ∈ V, ∀ w ∈ V, v * y * w ∈ B := by
  let S (V : (𝓝 (1 : G)).sets) := interior {y | ∀ v ∈ V.1, ∀ w ∈ V.1, v * y * w ∈ B}
  have : Nonempty (𝓝 (1 : G)).sets := ⟨_, univ_mem⟩
  obtain ⟨V, k⟩ := isCompact_univ.elim_directed_cover (fun V => ⋃ x ∈ Γ, (fun g : G × G => g.1 * x * g.2) ⁻¹' S V)
    (fun V => isOpen_biUnion fun x _ => isOpen_interior.preimage (by fun_prop))
    (fun g _ => by
      obtain ⟨x, m, k⟩ := h.out g.1 g.2
      have : (fun z : (G × G) × G => z.1.1 * z.2 * z.1.2) ⁻¹' B ∈ 𝓝 ((1, 1), g.1 * x * g.2) := (h.isOpen.preimage (by fun_prop)).mem_nhds (by simpa)
      obtain ⟨W, w, N, n, s⟩ := mem_nhds_prod_iff.1 this
      obtain ⟨V, v, l⟩ := mem_prod_self_iff.1 (nhds_prod_eq (x := (1 : G)) (y := (1 : G)) ▸ w)
      exact mem_iUnion_of_mem ⟨V, v⟩ (mem_biUnion m (mem_interior_iff_mem_nhds.2 (mem_of_superset n fun y i v j w k =>
        @s ((v, w), y) ⟨l ⟨j, k⟩, i⟩))))
    fun V W => ⟨⟨_, inter_mem V.2 W.2⟩, by constructor <;> exact iUnion₂_mono fun _ _ => preimage_mono (interior_mono (by grind))⟩
  exact ⟨V, V.2, S V, ⟨isOpen_interior, fun g g' => by simpa using k (mem_univ (g, g'))⟩, fun _ m => interior_subset m⟩

theorem exists_cells : ∃ (f : SimpleFunc G G) (B' : G → G → Set G), (∀ γ γ', Meets Γ (B' γ γ')) ∧ ∀ x y z, x * y * z⁻¹ ∈ B' (f x) (f z) → y ∈ B := by
  obtain ⟨V, v, B', m, s⟩ := h.shrink
  obtain ⟨W, l, o, w⟩ := mem_nhds_iff.1 v
  let N (γ : G) := {x | x⁻¹ * γ ∈ W ∧ γ⁻¹ * x ∈ W}
  replace o (γ) : IsOpen (N γ) := (o.preimage (by fun_prop)).and (o.preimage (by fun_prop))
  obtain ⟨f, k⟩ : ∃ f : SimpleFunc G G, ∀ x ∈ univ, x ∈ N (f x) := by
    refine isCompact_univ.induction_on (p := fun S => ∃ f : SimpleFunc G G, ∀ x ∈ S, x ∈ N (f x)) (by simp)
      (fun _ _ s => .imp fun _ k x m => k x (s m)) ?_ fun γ _ => ⟨N γ, mem_nhdsWithin_of_mem_nhds ((o γ).mem_nhds (by simpa [N])), .const G γ, fun _ => id⟩
    rintro S S' ⟨f, k⟩ ⟨f', k'⟩
    classical exact ⟨.piecewise _ (f.measurableSet_cut (· ∈ N ·) fun γ => (o γ).measurableSet) f f', by simp only [SimpleFunc.piecewise_apply]; grind⟩
  refine ⟨f, _, fun γ γ' => m.translate γ⁻¹ γ', fun x y z i => ?_⟩
  simpa [mul_assoc] using s _ i _ (l (k x trivial).1) _ (l (k z trivial).2)

end Meets

variable (Y : Cover R G) (m : MeasurableSet B) (m' : MeasurableSet B') (n : MeasurableSet T) (n' : MeasurableSet T') (ab : a ⫫ b)
include m m' n ab

theorem insert_one (h : p ⫫ (a, b)) (s : ∀ x ∈ T, ∀ y, x * y ∈ B' → y ∈ B) : Y p b B' * Y p a T = Y p b B' * Y p a T * Y a b B := by
  obtain ⟨pa, pb⟩ := apart_prod.1 h
  obtain ⟨c, e⟩ := Y.comp pa pb ab
  obtain ⟨P, i, j⟩ := c.exists_pair
  rw [← e, ← i, ← j, Label.map_mul_map, P.map_apply m, P.map_apply m', P.map_apply n, P.mul, P.mul]
  · congr 1; grind
  all_goals measurability

include n' in
theorem insert_two (h : p ⫫ (a, b)) (k : q ⫫ (p, a, b)) (s : ∀ x ∈ T, ∀ z ∈ T', ∀ y, x * y * z⁻¹ ∈ B' → y ∈ B) :
    Y p q B' * (Y p a T * Y q b T') = Y p a T * (Y q b T' * Y a b B) * Y p q B' := by
  simp only [apart_prod] at h k; casesm* _ ∧ _
  obtain ⟨P, e⟩ := Y.exists_joint (a := ![p, a, b, q]) (by frames_apart)
  rw [show Y p q = _ from e 0 3 (by decide), show Y p a = _ from e 0 1 (by decide), show Y a b = _ from e 1 2 (by decide),
    show Y q b = _ from e 3 2 (by decide), P.map_apply m, P.map_apply m', P.map_apply n, P.map_apply n', P.mul, P.mul, P.mul, P.mul, P.mul]
  · congr 1; ext x
    have := fun i j => s (x 0 * (x 1)⁻¹) i (x 3 * (x 2)⁻¹) j (x 1 * (x 2)⁻¹)
    simp [mul_assoc] at this ⊢; tauto
  all_goals (repeat' with_reducible apply MeasurableSet.inter) <;> exact MeasurableSet.preimage ‹_› (by fun_prop)

end GaussianFoundations.Laurent.Gauss
