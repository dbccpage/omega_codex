import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Defs
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Frame
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace RankTwoForms.Integers.Pascal.Intrinsic
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs Maass Planes Set
open Maass.Reduction.ValuationRanks.Valuations (ord)
variable {τ : Scale} {L : Lin} [World L] {S S' T : Set Site} {U V : (L.Map Unit Unit)ˣ} {X Y : L.Sub Unit}

theorem bijective_unit (U : (L.Map Unit Unit)ˣ) : Function.Bijective U.1 :=
  Function.bijective_iff_has_inverse.2 ⟨U⁻¹.1, fun _ => by rw [← Lin.Map.mul_apply]; simp, fun _ => by rw [← Lin.Map.mul_apply]; simp⟩

def back (U : (L.Map Unit Unit)ˣ) : L.Sub Unit ≃o L.Sub Unit :=
  Equiv.toOrderIso ⟨U.1.preimage, U.1.image, fun X => by ext x; obtain ⟨x, rfl⟩ := (bijective_unit U).2 x; simp [(bijective_unit U).1.eq_iff],
    fun X => by ext; simp [(bijective_unit U).1.eq_iff]⟩ U.1.gc.monotone_u U.1.gc.monotone_l

theorem back_apply : back U X = U.1.preimage X := rfl

theorem dist_image : dist (U.1.image X) Y = dist X (back U Y) :=
  le_antisymm ((congrArg _ ((back U).left_inv Y)).ge.trans (U.1.dist_image_le ..)) ((congrArg (dist · _) ((back U).right_inv X)).ge.trans (U.1.dist_preimage_le ..))

theorem back_eq (h : (On S).HasMap U.1) (o : On T X) (d : Disjoint S T) : back U X = X := by
  have l : X ≤ back U X := fun x m => Lin.Map.mem_preimage.2 (mem_of_rk_tens (Tensor.rk_tens h (On.compl o d)) m)
  rw [eq_comm, ← dist_eq_zero, dist_of_le l, sub_eq_zero]
  exact (U.1.rk_image_eq _ (bijective_unit U).1).symm.trans (congrArg _ ((back U).left_inv X))

theorem dist_back : dist (back U X) (back U Y) = dist X Y := dist_image.symm.trans (congrArg (dist · Y) ((back U).left_inv X))

theorem back_mul : back (U * V) X = back V (back U X) := by ext; simp [back_apply]

theorem exists_prod {T : ℕ → Set Site} (d : Pairwise fun i j => Disjoint (T i) (T j)) {U : ℕ → (L.Map Unit Unit)ˣ} (o : ∀ i, (On (T i)).HasMap (U i).1)
    (s : ∀ i, Disjoint S (T i)) (k) : ∃ V : (L.Map Unit Unit)ˣ, (On Sᶜ).HasMap V.1 ∧ ∀ i < k, ∀ X, On (T i) X → back V X = back (U i) X := by
  suffices ∃ V : (L.Map Unit Unit)ˣ, (On (⋃ i < k, T i)).HasMap V.1 ∧ ∀ i < k, ∀ X, On (T i) X → back V X = back (U i) X from
    this.imp fun _ => .imp_left (On.mono · (iUnion₂_subset fun i _ => (s i).subset_compl_left))
  induction k with
  | zero => exact ⟨1, ((On _).subring Unit).one_mem, nofun⟩
  | succ k h =>
    obtain ⟨V, v, h⟩ := h
    have apart : Disjoint (⋃ i < k, T i) (T k) := disjoint_iUnion₂_left.2 fun _ l => d l.ne
    rw [biUnion_lt_succ]
    refine ⟨V * U k, Class.HasMap.comp (On.inl v) (On.inr (o k)), fun i l X x => ?_⟩
    obtain l | rfl := Nat.lt_succ_iff_lt_or_eq.1 l
    · rw [back_mul, h i l X x]; exact back_eq (o k) ((o i).preimage x) (d l.ne')
    · rw [back_mul, back_eq v x apart]

variable {W : AllFields τ L} {ε : ℝ}

theorem on_step {M : Width τ} [M.Linear] (F : Frame W M) (b t) : On F.sites (step F b t) := by
  cases b; exacts [(F.on_jet).image (Class.top _), F.on_kernel]

theorem step_move {M} (F : Frame W M) (g b t) : step (F.move g) b t = perm g (step F b t) := by cases b; exacts [F.map_polys _, F.map_kernel _]

variable [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {v : L.Place} {s s' : Finset (Option Fld)} {A : Option Fld → ℝ → L.Sub Unit}

theorem isUnitAt_mul : IsUnitAt v U.1 → IsUnitAt v V.1 → IsUnitAt v (U * V).1 := fun ⟨u, h⟩ ⟨w, k⟩ => by
  have r {f : L.Map Unit Unit} {g : Lin.Map _ Unit Unit} (h : val v f.graph = g.graph) : Reduction.Reduces (val v) f g := ⟨f.graph, by simp [h]⟩
  refine ⟨u * w, Lin.Sub.ext fun x => ?_⟩
  rw [← Sum.elim_comp_inl_inr x]
  exact (((r h).comp (r k)).rel_iff (R := (U * V).1.graph) (by simp) _ _).trans (.trans (by simp) Lin.Map.rel_graph.symm)

variable (Q) in
def Always (S : Set Site) (P : ∀ M : Width τ, Frame W M → Posn → (L.Map Unit Unit)ˣ → Prop) : Prop :=
  ∀ (M : Width τ) [M.Linear] (F : Frame W M) (T : Set Site), 0 < M.scale → T.Infinite → [S, F.sites, T].Pairwise Disjoint →
    ∀ p v, 0 < Q.unit (p, v) → 0 < ord (power W p 1) v → ∀ ξ : Posn, ξ.1 = Real.log M.scale →
      ∃ U : (L.Map Unit Unit)ˣ, (On (S ∪ F.sites ∪ T)).HasMap U.1 ∧ IsUnitAt v U.1 ∧ P M F ξ U

variable (Θ) in
def seen (ξ : Posn) (U : (L.Map Unit Unit)ˣ) (A : L.Sub Unit) : L.Sub Unit := back U (Θ.tr ξ A)

variable (Θ W s ε A) in
def Fits (M : Width τ) (F : Frame W M) (ξ : Posn) (U : (L.Map Unit Unit)ˣ) : Prop := ∀ b ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, dist (step F b t) (seen Θ ξ U (A b t)) ≤ ε

theorem models_iff : Q.Models W s ↔ ∀ ε > 0, ∃ (A : Option Fld → ℝ → L.Sub Unit) (S : Set Site),
    S.Countable ∧ (∀ b t, Θ.field (A b t) ∧ On S (A b t)) ∧ Always Q S (Fits W ε Θ s A) := by simp only [Square.Models, dist_image]; rfl

namespace Always
variable {P P' : ∀ M : Width τ, Frame W M → Posn → (L.Map Unit Unit)ˣ → Prop}

theorem mono (h : Always Q S P) (k : S ⊆ S') (l : ∀ (M : Width τ) [M.Linear] F (ξ : Posn) U, M.scale = Real.exp ξ.1 → P M F ξ U → P' M F ξ U) : Always Q S' P' := by
  intro M _ F T s i d p v u o ξ e
  obtain ⟨U, a, b, c⟩ := h M F T s i (.cons (fun _ m => (List.rel_of_pairwise_cons d m).mono_left k) d.of_cons) p v u o ξ e
  exact ⟨U, On.mono a (by gcongr), b, l _ _ _ _ (by rw [e, Real.exp_log s]) c⟩

theorem move (h : Always Q S (Fits W ε Θ s A)) (m : ∀ b t, Θ.field (A b t)) (g : Equiv.Perm Site) :
    Always Q (g '' S) (Fits W ε Θ s fun b t => perm g (A b t)) := fun M _ F T s i d p v u o ξ x => by
  obtain ⟨U, a, ⟨w, b⟩, c⟩ := h M (F.move g⁻¹) (⇑g⁻¹ '' T) s (i.image g⁻¹.injective.injOn)
    (by simpa using d.map (⇑g⁻¹ '' ·) fun _ _ => disjoint_image_of_injective g⁻¹.injective) p v u o ξ x
  let φ (L : Lin) [Sited L] : L.Map Unit Unit →* L.Map Unit Unit := ⟨⟨(perm g).onMap, Hom.onMap_one _⟩, fun _ _ => Hom.onMap_mul ..⟩
  have e (L : Lin) [Sited L] (U) : (Units.map (φ L) U).1.graph = perm g U.1.graph := (Hom.map_graph ..).symm
  refine ⟨U.map (φ L), ?_, ⟨w.map (φ _), by rw [e, e, val_perm, b]⟩, fun b k t l => ?_⟩
  · rw [Class.HasMap, e, on_perm]
    exact On.mono a (by simp [Equiv.image_eq_preimage_symm])
  have e X : back (U.map (φ L)) (perm g X) = perm g (back U X) := (Hom.map_preimage ..).symm
  rw [seen, (Θ.tr _).map_perm g (m b t), e, ← perm_perm_inv g (step F b t), ← step_move F]
  exact (Emb.dist_eq ..).trans_le (c b k t l)

end Always

theorem exists_fresh (h : Q.Models W s) (e : 0 < ε) (c : S.Countable) : ∃ (A : Option Fld → ℝ → L.Sub Unit) (T : Set Site),
    Disjoint S T ∧ T.Countable ∧ (∀ b t, Θ.field (A b t) ∧ On T (A b t)) ∧ Always Q T (Fits W ε Θ s A) := by
  obtain ⟨A, T, t, o, h⟩ := models_iff.1 h ε e
  obtain ⟨g, d⟩ := Site.exists_disjoint t c
  exact ⟨fun b t => perm g (A b t), _, d, t.image g, by simpa [on_perm] using o, h.move (fun b t => (o b t).1) g⟩

theorem _root_.RankTwoForms.Square.Models.subset (h : Q.Models W s) (l : s' ⊆ s) : Q.Models W s' := models_iff.2 fun ε e =>
  let ⟨A, S, c, o, h⟩ := models_iff.1 h ε e; ⟨A, S, c, o, h.mono le_rfl fun _ _ _ _ _ _ f b m => f b (l m)⟩

end RankTwoForms.Integers.Pascal.Intrinsic
