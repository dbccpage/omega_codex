import Gln.GaussianModel.Ramanujan.Averaging.LinkedCubes.FaceEdges
import Gln.GaussianModel.Ramanujan.Averaging.LinkedCubes.ApproximateEquality

noncomputable section
namespace RamanujanBound.Average.Link
open CategoryTheory Limits Function

variable {s : ℕ} {i l : Fin s} {c d : Corner s} {v : Face s} {σ : Bool} {C : Type*} [Category C] [Abelian C] [SemiLength C] {δ : ℝ}

section
variable {ι : Type} {U V M J U' V' M' J' : C}

structure Presents (d : U ⟶ V) (r : ι → (U ⟶ J)) (j : ι → (M ⟶ J)) : Prop where
  onto : Nearly 0 M fun _ q => ∃ u, u ≫ d = 0 ∧ ∀ x, q ≫ j x = u ≫ r x
  back {T : C} (u : T ⟶ U) : u ≫ d = 0 → ∃ q, ∀ x, q ≫ j x = u ≫ r x

structure Pairs (δ : ℝ) (j : ι → (M ⟶ J)) (j' : ι → (M' ⟶ J')) (φ : J ⟶ J') : Prop where
  fwd : Nearly δ M fun _ p => ∃ q, ∀ x, p ≫ j x ≫ φ = q ≫ j' x
  bwd : Nearly δ M' fun _ q => ∃ p, ∀ x, p ≫ j x ≫ φ = q ≫ j' x

theorem Presents.pairs [Fintype ι] {d : U ⟶ V} {r : ι → (U ⟶ J)} {j : ι → (M ⟶ J)} {d' : U' ⟶ V'} {r' : ι → (U' ⟶ J')} {j' : ι → (M' ⟶ J')}
    (h : Presents d r j) (h' : Presents d' r' j') {a : U ⟶ U'} {b : V ⟶ V'} {φ : J ⟶ J'} (ia : isoError a ≤ δ) (ib : isoError b ≤ δ)
    (cd : rank (d ≫ b - a ≫ d') ≤ δ) (cr : ∀ x, rank (r x ≫ φ - a ≫ r' x) ≤ δ) : Pairs ((3 + Fintype.card ι) * δ) j j' φ := by
  have n := (isoError_nonneg a).trans ia
  have key {X} (u : X ⟶ U) : Nearly (δ + Fintype.card ι * δ) X fun _ p =>
      p ≫ u ≫ d ≫ b = p ≫ u ≫ a ≫ d' ∧ ∀ x, p ≫ u ≫ r x ≫ φ = p ≫ u ≫ a ≫ r' x := by
    refine ((Nearly.eq cd).comap u fun _ _ _ _ e => by simp [e]).bind fun T p e => ?_
    refine ((Nearly.eqs (fun _ => True) _ _ n fun x _ => cr x).comap (p ≫ u) fun _ _ _ _ e x _ => by simp [e]).mono le_rfl fun W q w => ?_
    exact ⟨by simpa using q ≫= e, by simpa using w⟩
  constructor
  · refine (h.onto.bind fun T p ⟨u, z, e⟩ => (key u).mono le_rfl fun W q w => ?_).mono (by linarith) fun _ _ => id
    obtain ⟨m, hm⟩ := h'.back (q ≫ u ≫ a) (by simp [← w.1, reassoc_of% z])
    exact ⟨m, fun x => by simp [hm, reassoc_of% e, w.2]⟩
  · refine (h'.onto.bind (ε := δ + (δ + Fintype.card ι * δ + δ)) fun T p ⟨u', z, e⟩ => ?_).mono (by linarith) fun _ _ => id
    refine (Nearly.lift u' a (by linarith [isoError_eq a, rank_le_src a])).bind fun T q ⟨u, l⟩ => (key u).bind fun T t w => ?_
    have y : (t ≫ u ≫ d) ≫ b = 0 := by simp [w.1, ← reassoc_of% l, z]
    refine (Nearly.zero (f := t ≫ u ≫ d) ((rank_le_comp_add _ b).trans (by rwa [y, rank_zero, zero_add]))).mono le_rfl fun W k y => ?_
    obtain ⟨m, hm⟩ := h.back (k ≫ t ≫ u) (by simpa using y)
    exact ⟨m, fun x => by simp [reassoc_of% hm, e, w.2, reassoc_of% l]⟩

end

variable {N : Type} {M J : Corner s → C} {j : ∀ c, Fin s → N → (M c ⟶ J c)} {φ : ∀ c d, J c ⟶ J d} {X : C}

structure Tight (i : Fin s) (δ : ℝ) (j : ∀ c, Fin s → N → (M c ⟶ J c)) (φ : ∀ c d, J c ⟶ J d) : Prop where
  inj (c : Corner s) {T : C} (f : T ⟶ M c) : (∀ x, f ≫ j c i x = 0) → f = 0
  iso {c d : Corner s} : IsEdge i c d → isoError (φ c d) ≤ δ
  pairs {c d : Corner s} : IsEdge i c d → Pairs δ (fun x : Fin s × N => j c x.1 x.2) (fun x => j d x.1 x.2) (φ c d)
  square {l : Fin s} {c d c' d' : Corner s} : l < i → IsEdge l c d → IsEdge l c' d' → IsEdge i c c' → IsEdge i d d' →
    rank (φ c d ≫ φ d d' - φ c c' ≫ φ c' d') ≤ δ

namespace Tight
variable (h : Tight i δ j φ) (n : 0 ≤ δ)
include h n

theorem extend (e : ∀ c, X ⟶ M c) (σ : Bool) : Nearly (Fintype.card (Corner s) * δ) X fun T p => ∃ g : ∀ c, T ⟶ M c,
    (∀ c, c i = σ → g c = p ≫ e c) ∧ ∀ c d, IsEdge i c d → ∀ l x, g c ≫ j c l x ≫ φ c d = g d ≫ j d l x := by
  refine (Nearly.all (H := fun _ => True) (P := fun c T p => ∃ g : T ⟶ M c, (c i = σ → g = p ≫ e c) ∧
    (σ = false → ∀ d, IsEdge i c d → ∀ l x, g ≫ j c l x ≫ φ c d = p ≫ e d ≫ j d l x) ∧
    (σ = true → ∀ d, IsEdge i d c → ∀ l x, p ≫ e d ≫ j d l x ≫ φ d c = g ≫ j c l x)) n (fun c _ => ?_) ?_).mono le_rfl fun T p w => ?_
  · by_cases z : c i = σ
    · exact ⟨X, 𝟙 X, by simpa, e c, by simp, fun a d b => by simp [← z, b.src] at a, fun a d b => by simp [← z, b.tgt] at a⟩
    cases σ
    · have b : IsEdge i c (update c i false) := ⟨by simpa using z, by simp, by simp +contextual⟩
      refine ((h.pairs b).bwd.comap (e _) fun _ _ _ q ⟨g, w⟩ => ⟨q ≫ g, fun x => by simpa using q ≫= w x⟩).mono le_rfl fun T p ⟨g, w⟩ => ?_
      exact ⟨g, (absurd · z), fun _ d b l x => by obtain rfl := b.update_tgt; simpa using w (l, x), nofun⟩
    · have b : IsEdge i (update c i true) c := ⟨by simp, by simpa using z, by simp +contextual⟩
      refine ((h.pairs b).fwd.comap (e _) fun _ _ _ q ⟨g, w⟩ => ⟨q ≫ g, fun x => by simpa using q ≫= w x⟩).mono le_rfl fun T p ⟨g, w⟩ => ?_
      exact ⟨g, (absurd · z), nofun, fun _ d b l x => by obtain rfl := b.update_src; simpa using w (l, x)⟩
  · rintro c T p U q ⟨g, a, b, w⟩
    exact ⟨q ≫ g, fun z => by simp [a z], fun z d y => by simp [b z d y], fun z d y => by simp [w z d y]⟩
  choose g a b w using fun c => w c trivial
  refine ⟨g, a, fun c d y l x => ?_⟩
  cases σ
  · simp [b c rfl d y, a d y.tgt]
  · simp [w d rfl c y, a c y.src]

theorem defect (vi : v i = none) (last : ∀ l, i < l → v l ≠ none) {g : ∀ c, X ⟶ M c} (o : Obeys j φ (update v i (some σ)) g)
    (w : ∀ c d, IsEdge i c d → ∀ l x, g c ≫ j c l x ≫ φ c d = g d ≫ j d l x) (y : IsEdge l c d) (hc : v.Has c) (hd : v.Has d) (x : N) :
    rank (g c ≫ j c l x ≫ φ c d - g d ≫ j d l x) ≤ 2 * δ := by
  obtain rfl | lt := (not_lt.1 fun k => last l k (y.varies hc hd)).eq_or_lt
  · simpa [w c d y]
  have same := y.eq i lt.ne'
  by_cases z : c i = σ
  · simpa [o l c d y ((has_side vi).2 ⟨hc, z⟩) ((has_side vi).2 ⟨hd, same ▸ z⟩)]
  have y' := y.update lt.ne σ
  have o := o l _ _ y' (has_update hc) (has_update hd) x
  cases σ
  · have b {c : Corner s} (z : ¬c i = false) : IsEdge i c (update c i false) := ⟨by simpa using z, by simp, by simp +contextual⟩
    have bd := b (same ▸ z)
    have r := (rank_comp_le_right (g c ≫ j c l x) _).trans (h.square lt y y' (b z) bd)
    refine (rank_le_comp_add _ _).trans ((add_le_add ?_ (h.iso bd)).trans (two_mul δ).ge)
    simpa [w _ _ bd, reassoc_of% w _ _ (b z), o] using r
  · have b {c : Corner s} (z : ¬c i = true) : IsEdge i (update c i true) c := ⟨by simp, by simpa using z, by simp +contextual⟩
    have bd := b (same ▸ z)
    have r := (rank_comp_le_right (g _ ≫ j _ l x) _).trans (h.square lt y' y (b z) bd)
    refine le_trans (b := δ) ?_ (by linarith)
    rw [rank_sub_comm]
    simpa [w _ _ bd, reassoc_of% w _ _ (b z), reassoc_of% o] using r

theorem jets (vi : v i = none) {g : ∀ c, X ⟶ M c} (o : Obeys j φ v g) (z : ∀ c, v.Has c → c i = σ → g c = 0) (hc : v.Has c) (x : N) :
    rank (g c ≫ j c i x) ≤ δ := by
  by_cases e : c i = σ
  · simpa [z c hc e]
  obtain ⟨a, b⟩ := (has_side vi).1 (has_update (i := i) (σ := σ) hc)
  cases σ
  · have y : IsEdge i c (update c i false) := ⟨by simpa using e, by simp, by simp +contextual⟩
    refine (rank_le_comp_add _ (φ c (update c i false))).trans ?_
    simpa [o i _ _ y hc a, z _ a b] using h.iso y
  · simpa [← o i _ c ⟨b, by simpa using e, by simp +contextual⟩ a hc, z _ a b]

end Tight

theorem Tight.accurate [Fintype N] (h : Tight i δ j φ) (n : 0 ≤ δ) {η : ℝ}
    (le : (Fintype.card (Corner s × N) + Fintype.card (Corner s) + 2 * Fintype.card (Fin s × Corner s × Corner s × N)) * δ ≤ η) :
    Accurate j φ i η := by
  intro v vi last σ T T' e e' f F F' fe
  have one : Nearly (Fintype.card (Corner s × N) * δ) (kernel f) fun _ p => p = 0 := by
    refine (Nearly.eqs (fun y : Corner s × N => v.Has y.1) (fun y => (kernel.ι f ≫ e y.1) ≫ j y.1 i y.2) (fun _ => 0) n fun y m => ?_).mono le_rfl
      fun U p z => zero_of_comp_mono (kernel.ι f) (F.ext _ fun c m => h.inj c _ fun x => by simpa using z (c, x) m)
    rw [sub_zero]
    exact h.jets n vi (σ := σ) (g := fun c => kernel.ι f ≫ e c) (fun l c d y a b x => by simp [F.obeys l c d y a b])
      (fun c a b => by simp [← fe c ((has_side vi).2 ⟨a, b⟩)]) m _
  have two : Nearly (Fintype.card (Corner s) * δ + Fintype.card (Fin s × Corner s × Corner s × N) * (2 * δ)) T' fun _ p => ∃ q, p = q ≫ f := by
    refine (h.extend n e' σ).bind fun U p ⟨g, side, w⟩ => ?_
    have side (c) (m : Face.Has (update v i (some σ)) c) := side c ((has_side vi).1 m).2
    have o : Obeys j φ (update v i (some σ)) g := fun l c d y a b x => by simp [side c a, side d b, F'.obeys l c d y a b]
    refine (Nearly.eqs (fun y : Fin s × Corner s × Corner s × N => IsEdge y.1 y.2.1 y.2.2.1 ∧ v.Has y.2.1 ∧ v.Has y.2.2.1) _ _ (by positivity)
      fun y m => h.defect n vi last o w m.1 m.2.1 m.2.2 y.2.2.2).mono le_rfl fun W q z => ?_
    obtain ⟨k, hk⟩ := F.lift (fun c => q ≫ g c) fun l c d y a b x => by simpa using z (l, c, d, x) ⟨y, a, b⟩
    exact ⟨k, sub_eq_zero.1 (F'.ext _ fun c m => by simp [fe c m, hk c ((has_side vi).1 m).1, side c m])⟩
  obtain ⟨_, _, a, rfl⟩ := one
  obtain ⟨_, _, b, q, rfl⟩ := two
  rw [rank_zero] at a
  rw [isoError, len_cokernel]
  linarith [rank_comp_le_right q f]

theorem accurate_of_iso {η : ℝ} (h : Accurate j φ i η) {M' J' : Corner s → C} {j' : ∀ c, Fin s → N → (M' c ⟶ J' c)} (α : ∀ c, M' c ≅ M c)
    (β : ∀ c, J' c ≅ J c) (w : ∀ c l x, j' c l x ≫ (β c).hom = (α c).hom ≫ j c l x) :
    Accurate j' (fun c d => (β c).hom ≫ φ c d ≫ (β d).inv) i η := by
  have o (v) {T : C} (e : ∀ c, T ⟶ M' c) : Obeys j' (fun c d => (β c).hom ≫ φ c d ≫ (β d).inv) v e ↔ Obeys j φ v fun c => e c ≫ (α c).hom := by
    refine forall₄_congr fun l c d _ => forall₃_congr fun _ _ x => ?_
    rw [← cancel_mono (β d).hom]; simp [w, reassoc_of% w]
  have face {v} {T : C} {e : ∀ c, T ⟶ M' c} (F : IsFace j' (fun c d => (β c).hom ≫ φ c d ≫ (β d).inv) v e) :
      IsFace j φ v fun c => e c ≫ (α c).hom := by
    refine ⟨(o v e).1 F.obeys, fun f z => F.ext f fun c m => zero_of_comp_mono (α c).hom (by simpa only [Category.assoc] using z c m), fun g z => ?_⟩
    obtain ⟨f, e⟩ := F.lift (fun c => g c ≫ (α c).inv) ((o v _).2 (by simpa using z))
    exact ⟨f, fun c m => by simp [reassoc_of% e c m]⟩
  exact fun v vi last σ T T' e e' f F F' z => h v vi last σ _ _ f (face F) (face F') fun c m => by simp [reassoc_of% z c m]

end RamanujanBound.Average.Link
