import Gln.GaussianModel.Foundations.Moduli.Germ.Strip.Plane

noncomputable section
namespace GaussianFoundations.Moduli.Germ.Strip
open Set
variable {α : Type} [Lattice α] [BoundedOrder α] [RankLattice α] {N t c w w' η Δ : ℝ} {lies : Set (Fin 4) → α → Prop}
  {e : Fin 4 → Fin 4 → ℝ → α}

theorem inf_sup_le (h : IsLegs lies) {S T} {A P Q : α} (a : lies S A) (p : lies T P) (q : lies T Q) (d : Disjoint S T) :
    A ⊓ (P ⊔ Q) ≤ A ⊓ P ⊔ A ⊓ Q := by
  refine (eq_of_le_of_rk_le le_inf_sup ?_).ge
  have := rk_sup_add_inf (A ⊓ P) (A ⊓ Q)
  rw [← inf_inf_distrib_left, h.indep a p d, h.indep a q d, h.indep a ((h.lat _).inf p q) d] at this
  rw [h.indep a ((h.lat _).sup p q) d]
  linear_combination rk A * rk_sup_add_inf P Q - this

theorem excess_inf_add_excess_le {A K Y S Z : α} (s : S ≤ A ⊔ K) (k : K ≤ Z) (y : Y ≤ Z) : exc (A ⊓ K) Y + exc S Z ≤ exc A Y := by
  have h₁ := (excess_mono₃ s le_rfl).trans (excess_sup_le₂ A K Z)
  have h₂ := excess_mono₃ (le_refl A) (show A ⊓ K ⊔ Y ≤ Z by order)
  rw [excess_eq_zero₂.2 k] at h₁
  rw [exc.eq_1 A (_ ⊔ _), show A ⊔ (A ⊓ K ⊔ Y) = A ⊔ Y by order] at h₂
  rw [exc.eq_1 _ Y, exc.eq_1 _ Y]; linarith

variable [CompleteSpace α]

abbrev stripRegion (w w' η : ℝ) : Set (Fin 4 → ℝ) := {p | w + w' + η ≤ p 0 + p 1 + p 2 + p 3 ∧ w ≤ p 3 + p 0 ∧ w' ≤ p 2 + p 1}

variable (N e) in
def graph (w w' η Δ c : ℝ) : α := event N (tree e id) (stripRegion w w' η) ⊓
  event N (tree e ![0, 0, 2, 2]) {p | c ≤ p 3 ∨ η ≤ p 1 ∨ w + w' + η + Δ ≤ p 0 + p 1 + p 2 + p 3}

theorem graph_anti : Antitone (graph N e w w' η Δ) := fun _ _ _ => inf_le_inf_left _ event_mono

variable (F : IsFamily N lies e) (pos : 0 < N) (hη : 0 ≤ η) (hΔ : 0 ≤ Δ) (hN : w + w' + η + Δ ≤ N) (ht : 0 ≤ t) (hw : t ≤ w) (hw' : t ≤ w')
include F pos hη hΔ hN ht hw hw'

theorem onto : event N (tree e id) {p | w + w' + η ≤ p 0 + p 1 + p 2 + p 3 ∧ w + w' + η - t ≤ p 0 + p 1} ≤
    event N (tree e id) (stripRegion w w' η) ⊔ e 1 0 η := event_le fun c m k W h => by
  have T := isTree F pos id
  obtain ⟨a, b, a₀, a₁, a₂, b₀, b₁, b₂, l⟩ : ∃ a b, 0 ≤ a ∧ a ≤ w ∧ a ≤ c 3 ∧ 0 ≤ b ∧ b ≤ w' ∧ b ≤ c 2 ∧ w + w' + η - a - b ≤ c 1 + c 0 :=
    ⟨min w (c 3), min w' (c 2), by have := (k 3).1; have := (k 2).1; obtain ⟨_, _⟩ := m; clear k h; grind -funext (splits := 40)⟩
  have o := lies_order F pos (i := 1) (j := 0) (t := w + w' + η - a - b) (by linarith) (by linarith)
  have on {i} {S : Set (Fin 4)} (m : i ∈ S) a : lies S (e i i a) := F.mono (F.on_edge le_rfl a) (by simpa)
  have k : W ≤ e 3 3 a ⊓ e 2 2 b ⊓ order N e 1 0 (w + w' + η - a - b) :=
    le_inf (le_inf ((h 3).trans (T.anti 3 a₂)) ((h 2).trans (T.anti 2 b₂))) ((le_inf (h 1) (h 0)).trans (inf_le_order F pos (k 1).2 (k 0).2 l))
  rw [← order_split F pos (by decide) (sub_nonneg.2 b₁) (sub_nonneg.2 a₁) hη (by ring) (by linarith)] at k
  refine k.trans ((inf_sup_le F.toIsLegs (S := {3, 2}) (T := {1, 0}) ((F.lat _).inf (on (by simp) _) (on (by simp) _))
    ((F.lat _).inf ((F.lat _).inf (on (by simp) _) (on (by simp) _)) o) ((F.lat _).inf (F.on_edge (by decide) _) o) (by simp)).trans
    (sup_le_sup ?_ (inf_le_of_right_le inf_le_left)))
  change tree e id 3 _ ⊓ tree e id 2 _ ⊓ (tree e id 1 _ ⊓ tree e id 0 _ ⊓ _) ≤ _
  rw [T.coord 3 (by linarith), T.coord 2 (by linarith), T.coord 1 (by linarith), T.coord 0 (by linarith), order]
  clear * - T
  rw [T.inter, T.inter, T.inter, T.inter]; exact event_mono

variable (hc : 0 ≤ c)
include hc

theorem excess_strip_graph_le :
    exc (event N (tree e id) (stripRegion w w' η ∩ {p | w + w' + η + Δ - t ≤ p 0 + p 1})) (graph N e w w' η Δ c) ≤ (area t - area (t - c)) * η * Δ / (24 * N ^ 4) := by
  refine (excess_inf_le₂ ..).trans ?_
  rw [excess_eq_zero₂.2 (event_mono fun _ m _ => m.1), zero_add]
  obtain ⟨U, h⟩ : ∃ U, U = {p : Fin 4 → ℝ | w + w' + η ≤ p 0 + p 1 + p 2 + p 3 ∧ w + w' + η + Δ - t ≤ p 0 + p 1} := ⟨_, rfl⟩
  refine (excess_mono₃ (((event_mono ?_).trans (move F pos id ![0, 0, 2, 3] 1 0 U U (v := ?_) (h := ?_))).trans
    (move F pos _ ![0, 0, 2, 2] 3 2 U U (v := ?_) (h := ?_))) le_rfl).trans
    ((isTree F pos _).excess_le_of_isUpperSet coords_diagonal hc t 0 hη (w + w' + η) hΔ (u := ?_) (h := ?_)) <;> subst h <;> coords

theorem graph_excess {q} (hq : q = id ∨ q = ![0, 1, 1, 0]) :
    exc (graph N e w w' η Δ c) (event N (tree e q) {p | t ≤ p 3 + p 2 ∨ w + w' + η + Δ ≤ p 0 + p 1 + p 2 + p 3}) ≤
      (area t * (η + Δ) - (area (t - η) - area (t - η - c)) * η) * Δ / (24 * N ^ 4) := by
  obtain ⟨S, hS⟩ : ∃ S, S = {p : Fin 4 → ℝ | w + w' + η ≤ p 0 + p 1 + p 2 + p 3 ∧ w + w' + η - t ≤ p 0 + p 1} := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = {p : Fin 4 → ℝ | c ≤ p 3 ∨ η ≤ p 1 ∨ w + w' + η + Δ ≤ p 0 + p 1 + p 2 + p 3} := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = {p : Fin 4 → ℝ | t ≤ p 3 + p 2 ∨ w + w' + η + Δ ≤ p 0 + p 1 + p 2 + p 3} := ⟨_, rfl⟩
  obtain ⟨Y', hY'⟩ : ∃ Y, Y = {p : Fin 4 → ℝ | t ≤ p 3 + p 2 + p 1 ∨ w + w' + η + Δ ≤ p 0 + p 1 + p 2 + p 3} := ⟨_, rfl⟩
  have uS : IsUpperSet S := by rw [hS]; clear * -; coords
  have uY : IsUpperSet Y := by rw [hY]; clear * -; coords
  have uY' : IsUpperSet Y' := by rw [hY']; clear * -; coords
  have s : event N (tree e ![0, 0, 2, 2]) S ≤ event N (tree e id) (stripRegion w w' η) ⊔ event N (tree e ![0, 0, 2, 2]) K := by
    refine (move F pos _ ![0, 0, 2, 3] 3 2 S S (v := uS) (h := ?_)).trans ((move F pos _ id 1 0 S S (v := uS) (h := ?_)).trans
      ((hS ▸ onto F pos hη hΔ hN ht hw hw').trans (sup_le_sup_left
      (((isTree F pos ![0, 0, 2, 2]).coord 1 (by linarith)).trans_le (event_mono ?_)) _))) <;> clear uS uY uY' <;> subst_vars <;> coords
  obtain ⟨r, tq, tr, b, k, y, s'⟩ : ∃ r, (∀ i, q i ≤ i) ∧ (∀ i, r i ≤ i) ∧ event N (tree e id) (stripRegion w w' η) ≤ event N (tree e q) (stripRegion w w' η) ∧
      event N (tree e ![0, 0, 2, 2]) K ≤ event N (tree e r) K ∧ event N (tree e q) Y ≤ event N (tree e r) Y' ∧
      event N (tree e r) S ≤ event N (tree e id) (stripRegion w w' η) ⊔ event N (tree e ![0, 0, 2, 2]) K := by
    obtain rfl | rfl := hq
    · refine ⟨![0, 0, 2, 2], by decide, by decide, le_rfl, le_rfl, (move F pos _ ![0, 0, 2, 3] 1 0 Y Y (v := uY) (h := ?_)).trans
        (move F pos _ _ 3 2 Y Y' (v := uY') (h := ?_)), s⟩ <;> clear uS uY uY' s <;> subst_vars <;> coords
    · refine ⟨![0, 0, 0, 2], by decide, by decide,
        (move F pos _ ![0, 1, 2, 0] 3 0 _ (stripRegion w w' η) (v := ?_) (h := ?_)).trans (move F pos _ _ 2 1 _ _ (v := ?_) (h := ?_)),
        move F pos _ _ 2 0 K K (v := ?_) (h := ?_), (move F pos _ ![0, 0, 1, 0] 1 0 Y Y (v := uY) (h := ?_)).trans
        ((move F pos _ ![0, 0, 0, 0] 2 1 Y Y' (v := uY') (h := ?_)).trans (move F pos _ _ 3 2 Y' Y' (v := uY') (h := ?_))),
        (move F pos _ _ 2 0 S S (v := uS) (h := ?_)).trans s⟩ <;> clear uS uY uY' s <;> subst_vars <;> coords
  have h := excess_inf_add_excess_le s' (k.trans (le_sup_left.trans_eq event_union)) (y.trans (le_sup_right.trans_eq event_union))
  replace h := h.trans (excess_mono₃ b le_rfl)
  clear s s' b k y uS uY uY' hq
  have h₁ : exc (event N (tree e q) (stripRegion w w' η)) (event N (tree e q) Y) ≤ (area t - area (t - t)) * (η + Δ) * Δ / (24 * N ^ 4) := by
    clear h; subst_vars; exact (isTree F pos q tq).excess_le_of_isUpperSet coords_strip ht t w (add_nonneg hη hΔ) (w + w' + η) hΔ
  have h₂ : (area (t - η) - area (t - η - c)) * η * Δ / (24 * N ^ 4) ≤ exc (event N (tree e r) S) (event N (tree e r) (K ∪ Y')) := by
    clear h h₁; subst_vars; exact (isTree F pos r tr).le_excess_of_isUpperSet coords_diagonal hc (t - η) 0 hη (w + w' + η) hΔ
  rw [sub_self, area_zero] at h₁; rw [graph, ← hK, ← hY]
  linear_combination h + h₁ + h₂

end GaussianFoundations.Moduli.Germ.Strip
