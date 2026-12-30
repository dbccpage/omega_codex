import Gln.GaussianModel.RationalPoints.SquareVolumes.AxisSections
import Gln.GaussianModel.RationalPoints.SquareVolumes.VanishingSections

noncomputable section
namespace GaussianFoundations.Points.Square
open Lin.Sub Filter Herm Rules Sum
open Point hiding push
variable {k : Type} [Field k] [Ground k] {I ι κ σ τ : Type} [Finite ι] [Finite κ] [Fintype σ] [Fintype τ] {L L' : Lin} [World L] [World L'] [Sheaves L]
  [Places L] [Module k L.M] [Scalars k L] [Module k L'.M] [Scalars k L'] {Z : Flow} {c : Curve L Z} [c.C.toClass.HasScalars k] {Λ : Flat c L'}
  [Λ.emb.KeepsScalars k] {P : σ → Point k L'} {Q : τ → Point k L'} {l : Filter I} {N : Herm (σ ⊕ τ)}

theorem determinantal_coe {χ : Herm σ → I → ℝ} (h : ∀ i, Determinantal (χ · i)) : Determinantal fun N => (χ N : Germ l ℝ) :=
  fun N a => Germ.coe_eq.2 (.of_forall fun i => h i N a)

variable (P Q) in
def bulk (N : Herm (σ ⊕ τ)) (w w' : ℝ) : ℝ := w * w' - w * degree Q (block inr N) - w' * degree P (block inl N)

theorem determinantal_bulk (w w') : Determinantal (bulk P Q · w w') := fun N a => by simp only [bulk, map_add, map_sub, two_smul]; ring

theorem bulk_swap (w w') : bulk Q P (push swap N) w' w = bulk P Q N w w' := by rw [push_swap, bulk, mul_comm, sub_right_comm]; rfl

variable (Λ P Q) in
def Model.vol (m : Model k N) (F G : Axis c) : ℝ := F.width * G.width * rk (mix m.f (Λ.Γ F (Point.pi P m.E₁)) (Λ.Γ G (Point.pi Q m.E₂)))

theorem Model.vol_swap (m : Model k N) (F G : Axis c) : m.swap.vol Λ Q P G F = m.vol Λ P Q F G := by simp only [vol, mix_swap, mul_comm]

variable (Λ P Q l) in
def volume (F G : I → Axis c) (N : Herm (σ ⊕ τ)) : Germ l ℝ :=
  widths l F * widths l G * poly k l (Sum.elim (secs Λ P F) (secs Λ Q G)) N

theorem determinantal_volume (F G : I → Axis c) : Determinantal (volume Λ P Q l F G) := (determinantal_poly k l _).map (.mulLeft _)

variable (P Q l) in
structure WidthsTendstoAtTop (F G : I → Axis c) : Prop where
  axes (i) : Axes P Q (F i) (G i)
  tendsto : Tendsto (fun i => (F i).width) l atTop
  tendsto' : Tendsto (fun i => (G i).width) l atTop

theorem indep_Γ {F : Axis c} {X : L'.Sub ι} {Y : L'.Sub κ} (o : On F.sitesᶜ Y) : Indep X Y → Indep (Λ.Γ F X) Y :=
  fun ⟨S, a, b⟩ => ⟨F.sites ∪ S, Λ.on_Γ F Set.subset_union_left (On.inr a), Set.compl_union .. ▸ On.inter o b⟩

namespace WidthsTendstoAtTop
variable {F G : I → Axis c} (a : WidthsTendstoAtTop P Q l F G)
include a

theorem left : Wide P l F := ⟨a.tendsto, fun i j => (a.axes i).on (inl j)⟩
theorem right : Wide Q l G := ⟨a.tendsto', fun i j => (a.axes i).on' (inr j)⟩
theorem comp {J : Type} {l' : Filter J} {e} (t : Tendsto e l' l) : WidthsTendstoAtTop P Q l' (F ∘ e) (G ∘ e) := ⟨fun _ => a.axes _, a.tendsto.comp t, a.tendsto'.comp t⟩
theorem symm : WidthsTendstoAtTop Q P l G F := ⟨fun i => (a.axes i).symm, a.tendsto', a.tendsto⟩

variable (h : Sharps Λ (Sum.elim P Q))
include h

theorem far : Far (secs Λ P F) (secs Λ Q G) := fun j m i =>
  indep_Γ (Λ.on_Γ _ (a.axes i).disjoint.subset_compl_left ((a.axes i).on (inr m))) (indep_Γ ((a.axes i).on' (inl j)) (@h.on_distinct_sites (inr m) (inl j) inr_ne_inl)).symm

theorem lined : Lined k l (Sum.elim (secs Λ P F) (secs Λ Q G)) := (h.left.lined a.left).sum (h.right.lined a.right) (a.far h)

theorem volume_model (m : Model k N) : volume Λ P Q l F G N = ↑fun i => m.vol Λ P Q (F i) (G i) := by
  rw [volume, m.poly_eq (a.lined h) (h.left.point_eq a.left m.bundle₁) (h.right.point_eq a.right m.bundle₂)]; rfl

theorem volume_diag (N N') : volume Λ P Q l F G (push inl N + push inr N') = ↑fun i => ((F i).width - degree P N) * ((G i).width - degree Q N') := by
  rw [volume, (a.lined h).poly_add (e := inl) (e' := inr) (a.far h), mul_mul_mul_comm, elim_comp_inl, elim_comp_inr, h.left.poly_eq a.left, h.right.poly_eq a.right]; rfl

end WidthsTendstoAtTop

variable (c P Q) in
theorem exists_wides : ∃ F G : ℝ → Axis c, WidthsTendstoAtTop P Q atTop F G := by
  choose F a b _ using exists_axis c (Sum.elim P Q) Set.countable_empty
  choose G a' b' d using fun w => exists_axis c (Sum.elim P Q) (F w).countable w
  exact ⟨F, G, fun i => ⟨b i, b' i, d i⟩, tendsto_atTop_mono a tendsto_id, tendsto_atTop_mono a' tendsto_id⟩

namespace Model
variable (m : Model k N) (h : Sharps Λ (Sum.elim P Q))
include h

theorem vol_eq {F G : Axis c} (a : Axes P Q F G) : m.vol Λ P Q F G = F.width * h0 ⊥ (m.V Λ P Q F) G.width := by
  rw [vol, mul_assoc, (a.crossed h _ _).rk_mix]

theorem exists_increment : ∃ w, ∀ F G G' : Axis c, Axes P Q F G → Axes P Q F G' → w ≤ F.width → w ≤ G.width → G.width ≤ G'.width →
    m.vol Λ P Q F G' - m.vol Λ P Q F G = (F.width - degree P (block inl N)) * (G'.width - G.width) := by
  by_contra! n
  choose F G G' a a' x y z n using n
  have u : WidthsTendstoAtTop P Q atTop F G := ⟨a, tendsto_atTop_mono x tendsto_id, tendsto_atTop_mono y tendsto_id⟩
  have v : WidthsTendstoAtTop P Q atTop F G' := ⟨a', u.tendsto, tendsto_atTop_mono z u.tendsto'⟩
  have d := (determinantal_coe (l := atTop) (χ := fun (N : Herm (σ ⊕ τ)) i => ((F i).width - degree P (block inl N)) * ((G' i).width - (G i).width))
    fun i N a => by simp only [map_add, map_sub, two_smul]; ring).sub
      ((determinantal_volume (Λ := Λ) (P := P) (Q := Q) F G').sub (determinantal_volume (Λ := Λ) (P := P) (Q := Q) F G))
  have e := d.eq_zero (fun N n => ?_) (fun n => ?_) N
  · rw [u.volume_model h m, v.volume_model h m] at e
    exact (Germ.coe_eq.1 e).exists.elim fun i e => n i (sub_eq_zero.1 e).symm
  · obtain ⟨m⟩ := nonempty_model k n
    rw [u.volume_model h m, v.volume_model h m, sub_nonneg]
    refine (u.tendsto.eventually_ge_atTop (degree P (block inl N))).mono fun i l => ?_
    simpa [m.vol_eq h (a i), m.vol_eq h (a' i), mul_sub] using m.h0_sub_le h (a i).on .zero (by simpa) (z i)
  · rw [smul_one_eq, u.volume_diag h, v.volume_diag h, sub_nonpos]
    exact Eventually.of_forall fun i => le_of_eq (by simp; ring)

theorem exists_vol : ∃ x w, ∀ F G : Axis c, Axes P Q F G → w ≤ F.width → w ≤ G.width → m.vol Λ P Q F G = bulk P Q N F.width G.width + x := by
  obtain ⟨w, p⟩ := m.exists_increment h
  obtain ⟨w', q⟩ := m.swap.exists_increment h.swap
  obtain ⟨F₀, x₀, a, -⟩ := exists_axis c (Sum.elim P Q) Set.countable_empty (max w w')
  obtain ⟨G₀, y₀, b, d⟩ := exists_axis c (Sum.elim P Q) F₀.countable (max w w')
  refine ⟨m.vol Λ P Q F₀ G₀ - bulk P Q N F₀.width G₀.width, F₀.width, fun F G e x y => ?_⟩
  obtain ⟨G', z, b', d'⟩ := exists_axis c (Sum.elim P Q) (F₀.countable.union F.countable) (max G₀.width G.width)
  simp only [max_le_iff, Set.disjoint_union_left] at x₀ y₀ z d'
  have r := q G' F₀ F (Axes.symm ⟨a, b', d'.1⟩) (Axes.symm ⟨e.on, b', d'.2⟩) (y₀.2.trans z.1) x₀.2 x
  rw [m.vol_swap, m.vol_swap, show block inl (push Sum.swap N) = block inr N by rw [push_swap]; rfl] at r
  unfold bulk
  linear_combination r + p F₀ G₀ G' ⟨a, b, d⟩ ⟨a, b', d'.1⟩ x₀.1 y₀.1 z.1 - p F G G' e ⟨e.on, b', d'.2⟩ (x₀.1.trans x) (x₀.1.trans y) z.2

end Model

variable (Λ P Q) in
def IsCorner (χ : Herm (σ ⊕ τ) → ℝ) : Prop := Determinantal χ ∧ ∀ {N} (m : Model k N),
  ∃ w, ∀ F G : Axis c, Axes P Q F G → w ≤ F.width → w ≤ G.width → m.vol Λ P Q F G = bulk P Q N F.width G.width + χ N

variable (Λ P Q) in
@[irreducible] def corner : Herm (σ ⊕ τ) → ℝ := Classical.epsilon (IsCorner Λ P Q)

namespace Sharps
variable (h : Sharps Λ (Sum.elim P Q))
include h

theorem isCorner : IsCorner Λ P Q (corner Λ P Q) := by
  obtain ⟨F, G, a⟩ := exists_wides c P Q
  obtain ⟨f, one⟩ := Module.Projective.exists_dual_eq_one ℝ (one_ne_zero (α := Germ (atTop : Filter ℝ) ℝ))
  unfold corner
  refine Classical.epsilon_spec ⟨fun N => f (volume Λ P Q atTop F G N - ↑fun i => bulk P Q N (F i).width (G i).width),
    ((determinantal_volume F G).sub (determinantal_coe fun _ => determinantal_bulk _ _)).map f.toAddMonoidHom, fun {N} m => ?_⟩
  obtain ⟨x, w, e⟩ := m.exists_vol h
  have : (volume Λ P Q atTop F G N - ↑fun i => bulk P Q N (F i).width (G i).width) = x • 1 := by
    rw [a.volume_model h m]
    exact Germ.coe_eq.2 (((a.tendsto.eventually_ge_atTop w).and (a.tendsto'.eventually_ge_atTop w)).mono fun i l => by simp [e _ _ (a.axes i) l.1 l.2])
  exact ⟨w, by simpa only [this, map_smul, one, smul_eq_mul, mul_one] using e⟩

theorem volume_eq {F G : I → Axis c} (a : WidthsTendstoAtTop P Q l F G) (N) :
    volume Λ P Q l F G N = ↑fun i => bulk P Q N (F i).width (G i).width + corner Λ P Q N := by
  refine congrFun ((determinantal_volume F G).ext (determinantal_coe fun _ => (determinantal_bulk _ _).add h.isCorner.1) fun N n => ?_) N
  obtain ⟨m⟩ := nonempty_model k n
  obtain ⟨w, e⟩ := h.isCorner.2 m
  rw [a.volume_model h m]
  exact Germ.coe_eq.2 (((a.tendsto.eventually_ge_atTop w).and (a.tendsto'.eventually_ge_atTop w)).mono fun i l => e _ _ (a.axes i) l.1 l.2)

theorem quadric : Quadric (degree P) (degree Q) (corner Λ P Q) := by
  obtain ⟨F, G, a⟩ := exists_wides c P Q
  refine ⟨h.isCorner.1, fun N N' => ?_, fun {N} n => ?_⟩
  · obtain ⟨i, e⟩ := (Germ.coe_eq.1 ((h.volume_eq a _).symm.trans (a.volume_diag h N N'))).exists
    simp [bulk] at e; linarith
  obtain ⟨m⟩ := nonempty_model k n
  obtain ⟨i, e, x, y⟩ := ((Germ.coe_eq.1 ((h.volume_eq a _).symm.trans (a.volume_model h m))).and
    ((a.tendsto.eventually_ge_atTop (degree P (block inl N))).and (a.tendsto'.eventually_ge_atTop (degree Q (block inr N))))).exists
  have := m.hodge h (a.axes i) .zero (by simp) (by simpa) (by simpa [comass])
  simp [bulk, m.vol_eq h (a.axes i), comass] at e this; linarith

theorem exists_ht_V (m : Model k N) : ∃ w, ∀ F : Axis c, w ≤ F.width → (∀ j, On F.sitesᶜ (Sum.elim P Q j line)) →
    F.width * rk (m.V Λ P Q F) = F.width - degree P (block inl N) ∧ F.width * ht (m.V Λ P Q F) = F.width * degree Q (block inr N) - corner Λ P Q N := by
  refine (h.isCorner.2 m).imp fun w e F l o => of_h0 (mix_mem _ (Λ.C_le_neutral (Λ.const_Γ ..)).1 (h.right.bundle_pi _)) (frequently_atTop.2 fun t => ?_)
  obtain ⟨G, x, o', d⟩ := exists_axis c (Sum.elim P Q) F.countable (max t w)
  refine ⟨G.width, le_of_max_le_left x, ?_⟩
  rw [← m.vol_eq h ⟨o, o', d⟩, e F G ⟨o, o', d⟩ l (le_of_max_le_right x), bulk]; ring

end Sharps
end GaussianFoundations.Points.Square
