import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.DiagonalLattices

noncomputable section
namespace FormsAsCovers.Summit.Robustness
open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks Set
open QuaternionForms (Gauge consts)
open Grand.Variety (ev od)
open FormsAsCovers.Blur.True (IsScalar)
open scoped ENNReal NNReal

variable {R Λ ι : Type} [Sections R] [Ring Λ] {G : Gauge Λ}
variable {k l j : ℕ} {A : Ambient R Λ} {U U' : Submodule Λ A.V} {x y z : R} {ε δ : ℝ≥0∞}

theorem near_inf {X X' : Submodule Λ A.V} (h : G X U ≤ ε) (k : G X' U' ≤ δ) : G (X ⊓ X') (U ⊓ U') ≤ ε + δ :=
  near_trans (Y := X ⊓ X' ⊓ U) (by grw [G.self_inf, G.mono_left inf_le_left, h]) ((G.anti_right (inf_le_inf_right _ inf_le_right)).trans
    ((G.self_inf (X ⊓ X' ⊓ U) U').trans_le ((G.mono_left (inf_le_left.trans inf_le_right)).trans k)))

theorem near_sup {X X' : Submodule Λ A.V} (h : G X U ≤ ε) (k : G X' U ≤ δ) : G (X ⊔ X') U ≤ ε + δ := by grw [G.sup_left, h, G.anti_right le_sup_right, k]

namespace Ambient
variable (A)

def Holds (U : Submodule Λ A.V) (x : R) : Prop := ∀ ξ ∈ U, A.act x ξ ∈ U

theorem act_mul (x y ξ) : A.act x (A.act y ξ) = A.act (x * y) ξ := by rw [map_mul]; rfl

@[simp] theorem row_apply [Fintype ι] (q : ι → R) (ξ) : A.row q ξ = ∑ i, A.act (q i) (ξ i) := by simp [row]

theorem im_row [Fintype ι] (q : ι → R) (x W) : A.im x (.map (A.row q) W) = W.map (A.row (x * q ·)) := (W.map_comp ..).symm.trans (congrArg (W.map ·) (LinearMap.ext (by simp)))

theorem map_row [Fintype ι] (q : ι → R) (U) : (Submodule.pi univ fun _ => U).map (A.row q) = ⨆ i, A.im (q i) U := by
  classical
  simp only [← Submodule.iSup_map_single, Submodule.map_iSup, ← Submodule.map_comp]
  exact iSup_congr fun i => congrArg (U.map ·) (LinearMap.ext fun ξ => by simp [Pi.single_apply, apply_ite (A.act _)])

variable {A}

namespace Holds

theorem le (h : A.Holds U y) (x) : A.im (x * y) U ≤ A.im x U := (A.im_mul ..).trans_le (Submodule.map_mono (Submodule.map_le_iff_le_comap.2 h))

theorem inf (h : A.Holds U x) (k : A.Holds U' x) : A.Holds (U ⊓ U') x := fun _ m => ⟨h _ m.1, k _ m.2⟩

theorem im (h : A.Holds U x) (c : Commute x y) : A.Holds (A.im y U) x := by rintro _ ⟨ξ, m, rfl⟩; exact ⟨_, h ξ m, by rw [act_mul, act_mul, c]⟩

theorem comap (h : A.Holds U x) (c : Commute x y) : A.Holds (U.comap (A.act y)) x := fun ξ m => by simpa only [Submodule.mem_comap, act_mul, c.eq] using h _ m

theorem iSup {U : ι → Submodule Λ A.V} (h : ∀ i, A.Holds (U i) x) : A.Holds (⨆ i, U i) x :=
  show ⨆ i, U i ≤ (⨆ i, U i).comap (A.act x) from iSup_le fun i ξ m => le_iSup U i (h i ξ m)

end Holds

theorem holds (m : x ∈ consts R) (t) : A.Holds (A.Γ t) x := A.maps (by simpa [sections] using const_mem m)

theorem IsThick.holds {Y 𝒢 m Z} (h : A.IsThick G Y 𝒢 m Z) (c : x ∈ consts R) (t) : A.Holds (Z t) x := h.thick.top (a := t) (by simpa [sections] using const_mem c)

end Ambient

theorem aside_shared (h : Lies aside x) (s : R) : Commute x (shared s) :=
  (h.apart (QuaternionForms.lies_move _ (QuaternionForms.lies_move _ (QuaternionForms.lies_move _ (QuaternionForms.lies_move _ (Nominal.lies s)))))
    (disjoint_compl_left.mono_right (by rw [image_univ]; exact image_mono subset_union_right))).commute

theorem aside_ev (h : Lies aside x) (s : R) : Commute x (ev (ev s)) :=
  (h.apart (QuaternionForms.lies_move _ (QuaternionForms.lies_move _ (Nominal.lies s))) (disjoint_compl_left.mono_right (by rw [image_univ]; exact image_mono subset_union_left))).commute

theorem Chart.corner_le (C : Chart R j) (h : ∀ a b, A.Holds U (C.E a b)) (k : ∀ a b, A.Holds U' (C.E a b)) (le : G U U' ≤ ε) : G (A.im (C.E 0 0) U) (A.im (C.E 0 0) U') ≤ ε / (j + 1) := by
  have := G.pi (fun _ : Fin (j + 1) => A.im (C.E 0 0) U) fun _ => A.im (C.E 0 0) U'
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul', Nat.cast_succ] at this
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), ← this]
  refine le_trans (G.mono (fun ξ m => ?_) ?_) ((G.map_le (.pi fun i => A.act (C.E 0 i)) ..).trans le)
  · choose ζ m e using (m · trivial)
    exact ⟨∑ i, A.act (C.E i 0) (ζ i), sum_mem fun i _ => h _ _ _ (m i), funext fun i => by
      simp only [LinearMap.pi_apply, map_sum (A.act _), A.act_mul, C.units.mul]; rw [Finset.sum_eq_single i] <;> simp +contextual [e, eq_comm]⟩
  · rintro _ ⟨ξ, m, rfl⟩ i -; exact ⟨_, k 0 i ξ m, by rw [A.act_mul, C.units.mul]; rfl⟩

theorem Chart.le_corner' (C : Chart R j) (h : ∀ a b, A.Holds U (C.E a b)) (k : ∀ a b, A.Holds U' (C.E a b)) : G U U' / (j + 1) ≤ G (A.im (C.E 0 0) U) (A.im (C.E 0 0) U') := by
  refine ENNReal.div_le_of_le_mul' ((G.mono_left (show _ ≤ ⨆ i, A.im (C.E i 0) (A.im (C.E 0 0) U) from fun ξ m => ?_)).trans ((G.iSup_le_sum ..).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (G.anti_right (by rintro _ ⟨_, ⟨ξ, m, rfl⟩, rfl⟩; exact k _ _ _ (k _ _ ξ m))).trans (G.map_le _ _ (A.im (C.E 0 0) U'))).trans (by simp))))
  refine mem_of_eq_of_mem ?_ (Submodule.sum_mem_iSup fun i => ⟨_, ⟨_, h 0 i ξ m, rfl⟩, rfl⟩)
  simp only [A.act_mul, C.units.mul, ↓reduceIte, ← LinearMap.sum_apply, ← map_sum, C.units.sum]; simp

theorem Chart.le_corner (C : Chart R j) (h : ∀ a b, A.Holds U (C.E a b)) : G U ⊥ / (j + 1) ≤ G (A.im (C.E 0 0) U) ⊥ := by
  simpa using C.le_corner' (G := G) (U' := ⊥) h (by simp [Ambient.Holds])

namespace Scheme
variable (X : Scheme R k l) {l' : ℕ} {r : ProportionalRows R l'} {q : Fin l' → R}

variable (A) in
abbrev reach (r : ProportionalRows R l') : Submodule Λ A.V := ⨆ i, A.im (shared (r.p i)) (A.Γ (X.ω - X.w))

variable (A G) in
def Moves (r : ProportionalRows R l') (q : Fin l' → R) (z : R) (δ : ℝ≥0∞) : Prop := G (⨆ i, A.im (q i * shared r.σ - z * shared (r.p i)) (A.Γ (X.ω - X.w))) ⊥ ≤ δ

theorem holds_reach (m : x ∈ consts R) (c : ∀ i, Commute x (shared (r.p i))) : A.Holds (X.reach A r) x := .iSup fun i => (A.holds m _).im (c i)

variable {X} in
theorem Moves.near (h : X.Moves G A r q z δ) (U) :
    G ((X.values A r U).map (A.row q)) (A.im z U) ≤ δ ∧ G (A.im z (U ⊓ X.reach A r)) ((X.values A r U).map (A.row q)) ≤ δ := by
  have key (W : Submodule Λ (Fin l' → A.V)) (f g : _ →ₗ[Λ] A.V) : G (W.map f) (W.map g) ≤ G (W.map (f - g)) ⊥ := by
    nth_rw 1 [← add_sub_cancel g f]; exact (G.mono_left (W.map_add_le ..)).trans ((near_sup (G.eq_zero le_rfl).le (G.anti_right bot_le)).trans_eq (zero_add _))
  rw [Moves, ← A.map_row, show A.row _ = A.row q ∘ₗ (A.act (shared r.σ)).compLeft _ - A.act z ∘ₗ A.row (shared <| r.p ·) from LinearMap.ext (by simp [-map_mul, ← A.act_mul])] at h
  replace h := (G.mono_left (Submodule.map_mono (inf_le_left (b := U.comap (A.row (shared <| r.p ·)))))).trans h
  have a := (key ..).trans h
  rw [← neg_sub, Submodule.map_neg] at h
  have b := (key ..).trans h
  rw [Submodule.map_comp _ (A.act z), Submodule.map_comp, ← Submodule.map_inf_eq_map_inf_comap, A.map_row, inf_comm _ U] at a b
  exact ⟨(G.anti_right (Submodule.map_mono inf_le_left)).trans a, b⟩

end Scheme

structure Link (X : Scheme R k l) (C : Chart R j) (A : Ambient R Λ) (G : Gauge Λ) (Y : Space R) (π : ℚ → ℚ → R → consts R) (s : ℚ → consts R) (T : ℚ) (m : ℝ≥0) (δ : ℝ≥0∞) (t : ℚ) : Prop where
  source : C.L t * π t t 1 = C.L t
  into {Z} : A.IsThick G Y {0, T} m Z → ∀ g ∈ ({0, T} : Finset ℚ), G (A.im (C.L (t - g)) (Z (g + X.ω))) (A.im (C.E 0 0) (Z t)) ≤ δ
  onto : ∃ y : ℚ → Fin X.l' → consts R, (∀ g i n, Commute (y g i).1 (shared (X.row.p n))) ∧ ∀ 𝒢 ⊆ {0, T}, ∀ Z, A.IsThick G Y 𝒢 m Z →
    G (A.im (C.E 0 0) (Z t)) (⨆ g ∈ 𝒢, ⨆ i, A.im (C.L (t - g) * s (t - g) * y g i * C.E 0 0) (Z (g + X.ω))) ≤ δ
  row : X.Moves G A X.row (fun i => C.L t * π (t - (T + X.w)) t (od (X.row.q i))) (C.L (t - T) * s (t - T)) δ
  fill : X.l' * (G (A.Γ (T + X.ω)) (X.reach A X.row) / (j + 1)) ≤ δ
  rels : G (A.im (C.L t) (X.rels A π t)) ⊥ ≤ δ
  sub : X.rels A π t ≤ X.top A π t
  upper : G (X.top A π t) (X.rels A π t) ≤ G (A.im (C.E 0 0) (A.Γ t)) ⊥ + δ
  finite : G (A.im (C.E 0 0) (A.Γ t)) ⊥ ≠ ∞
  few : X.gens A ≤ A.Γ X.ω ∧ G (A.im (C.L t) (A.Γ X.ω)) (A.im (C.L t) (X.gens A)) ≤ δ
  free : A.IsThick G Y {0} m A.Γ
  thick : A.IsThick G Y {0, T} m A.Γ

namespace Link
variable {X : Scheme R k l} {C : Chart R j} {Y : Space R} {π : ℚ → ℚ → R → consts R} {s : ℚ → consts R} {T t : ℚ} {m : ℝ≥0} {Z Z' Rel : ℚ → Submodule Λ A.V} (h : Link X C A G Y π s T m δ t)
include h

theorem im_top (U) : A.im (C.L t) (A.im (π t t 1) U) = A.im (C.L t) U := by rw [← A.im_mul, h.source]

theorem into' (z : A.IsThick G Y {0, T} m Z) : G (A.im (C.L t) (Z X.ω)) (A.im (C.E 0 0) (Z t)) ≤ δ := by simpa using h.into z 0

theorem onto' (z : A.IsThick G Y {0} m Z) : G (A.im (C.E 0 0) (Z t)) (A.im (C.L t) (Z X.ω)) ≤ δ := by
  obtain ⟨y, -, onto⟩ := h.onto
  refine (G.anti_right ?_).trans (onto _ (by simp) Z z)
  rw [Finset.iSup_singleton, sub_zero, zero_add]
  exact iSup_le fun i => ((z.holds (C.const ..).1 _).le _).trans (((z.holds (y ..).2 _).le _).trans ((z.holds (s _).2 _).le _))

theorem ker : G (X.top A π t ⊓ (A.act (C.L t)).ker) (X.rels A π t) ≤ 3 * δ := by
  have one := G.sup_left (X.top A π t ⊓ (A.act (C.L t)).ker) (X.top A π t) (X.rels A π t)
  have two : G (A.im (C.L t) (A.Γ X.ω)) (A.im (C.L t) (X.rels A π t)) ≤ G (X.top A π t) (X.top A π t ⊓ (A.act (C.L t)).ker ⊔ X.rels A π t) :=
    le_trans (G.mono (h.im_top _).ge (Submodule.map_le_iff_le_comap.2 (sup_le (inf_le_right.trans (LinearMap.ker_le_comap _)) (Submodule.le_comap_map ..)))) (G.map_le ..)
  rw [sup_eq_right.2 inf_le_left] at one
  rw [← ENNReal.add_le_add_iff_right h.finite]
  refine (add_le_add le_rfl (near_trans (h.onto' h.free) (near_trans two h.rels))).trans ?_
  convert add_le_add_left (one ▸ h.upper) (2 * δ) using 1 <;> ring

theorem back (a : U ≤ X.top A π t) (b : U' ≤ X.top A π t) (le : G (A.im (C.L t) U) (A.im (C.L t) U') ≤ ε) : G U (U' ⊔ X.rels A π t) ≤ ε + 3 * δ := by
  refine near_trans (Y := U' ⊔ X.top A π t ⊓ (A.act (C.L t)).ker) (le_trans ?_ le) ((near_sup (G.eq_zero le_sup_left).le ((G.anti_right le_sup_right).trans h.ker)).trans_eq (zero_add _))
  rw [G.map_left, Submodule.comap_map_eq, ← G.self_inf U (U' ⊔ (A.act (C.L t)).ker), inf_comm, ← sup_inf_assoc_of_le _ b]
  exact G.anti_right (le_inf inf_le_right (inf_le_left.trans a))

theorem rows_into (z : A.IsThick G Y {0, T} m Z) : G (A.im (C.L t) (X.rows A π T Z t)) (A.im (C.E 0 0) (Z t)) ≤ 3 * δ := by
  rw [Scheme.rows, Ambient.im, Submodule.map_sup]
  exact (near_sup ((G.mono_left (h.im_top _).le).trans (h.into' z)) ((G.mono_left (A.im_row ..).le).trans
    (near_trans (h.row.near _).1 ((G.mono_left ((z.holds (s _).2 _).le _)).trans (h.into z T (by simp)))))).trans_eq (by ring)

theorem rows_onto (z : A.IsThick G Y {0, T} m Z) : G (A.im (C.E 0 0) (Z t)) (A.im (C.L t) (X.rows A π T Z t)) ≤ 3 * δ := by
  obtain ⟨y, comm, onto⟩ := h.onto
  refine (near_trans (b := 0 + (δ + δ)) (onto _ subset_rfl Z z) ?_).trans_eq (by ring)
  rw [Finset.iSup_insert, Finset.iSup_singleton, sub_zero, zero_add X.ω]
  refine near_sup (G.eq_zero (iSup_le fun i => ((z.holds (C.const ..).1 _).le _).trans <| ((z.holds (y ..).2 _).le _).trans <| ((z.holds (s _).2 _).le _).trans <|
    (h.im_top _).ge.trans (Submodule.map_mono le_sup_left))).le (near_trans ((G.iSup_le_sum ..).trans (le_trans ?_ h.fill))
      ((G.anti_right ((A.im_row ..).ge.trans (Submodule.map_mono le_sup_right))).trans (h.row.near _).2))
  refine (Finset.sum_le_card_nsmul _ _ (G (A.Γ (T + X.ω)) (X.reach A X.row) / (j + 1)) fun i _ => (G.anti_right ?_).trans ((G.mono_left (A.im_mul ..).le).trans ((G.map_le ..).trans
    (C.corner_le (fun _ _ => z.holds (C.const ..).1 _) (U' := Z (T + X.ω) ⊓ X.reach A X.row) ?st ((G.self_inf ..).trans_le (G.mono_left (z.le _))))))).trans (by simp)
  case st => exact fun _ _ => (z.holds (C.const ..).1 _).inf (X.holds_reach (C.const ..).1 fun _ => aside_shared (C.const ..).2 _)
  exact (A.im_mul ..).ge.trans ((((z.holds (C.const ..).1 _).inf (X.holds_reach (C.const ..).1 fun _ => aside_shared (C.const ..).2 _)).le _).trans
    (((z.holds (y ..).2 _).inf (X.holds_reach (y ..).2 (comm T i))).le _))

theorem gens : G (X.top A π t) (A.im (π t t 1) (X.gens A) ⊔ X.rels A π t) ≤ δ + 3 * δ := h.back le_rfl (Submodule.map_mono h.few.1) (by rw [h.im_top, h.im_top]; exact h.few.2)

end Link

structure Liftable (X : Scheme R k l) (C : Chart R j) (A : Ambient R Λ) (G : Gauge Λ) (π : ℚ → ℚ → R → consts R) (Rel : ℚ → Submodule Λ A.V) (δ : ℝ≥0∞) (t : ℚ) : Prop where
  le : Rel t ≤ A.Γ t
  holds (a b : Fin (j + 1)) : A.Holds (Rel t) (C.E a b)
  row : X.Moves G A (X.lifts t) (fun i => C.L t * (π (X.ω - 2 * X.w) t (od ((X.lifts t).q i)) * C.E 0 0)) (C.E 0 0) δ
  fill : G (A.Γ t) (X.reach A (X.lifts t)) / (j + 1) ≤ δ
  sub : X.lift A π (C.E 0 0) Rel t ≤ X.top A π t

namespace Liftable
variable {X : Scheme R k l} {C : Chart R j} {Y : Space R} {π : ℚ → ℚ → R → consts R} {s : ℚ → consts R} {T t t' : ℚ} {m : ℝ≥0} {Z Z' Rel : ℚ → Submodule Λ A.V} (r : Liftable X C A G π Rel δ t)
include r

theorem into : G (A.im (C.L t) (X.lift A π (C.E 0 0) Rel t)) (A.im (C.E 0 0) (Rel t)) ≤ δ := (G.mono_left (A.im_row ..).le).trans (r.row.near _).1

theorem onto : G (A.im (C.E 0 0) (Rel t)) (A.im (C.L t) (X.lift A π (C.E 0 0) Rel t)) ≤ δ + δ :=
  near_trans ((C.corner_le r.holds (fun a b => (r.holds a b).inf (X.holds_reach (C.const ..).1 fun _ => aside_shared (C.const ..).2 _)) ((G.self_inf ..).trans_le (G.mono_left r.le))).trans r.fill)
    ((G.anti_right (A.im_row ..).ge).trans (r.row.near _).2)

variable (h : Link X C A G Y π s T m δ t)
include h

theorem defect {den num : R} {e} (r' : Liftable X C A G π Rel δ t') (sub : A.im x (X.top A π t') ≤ X.top A π t) (comm : ∀ a b, Commute (C.E a b) den ∧ Commute (C.E a b) num)
    (row : X.Moves G A (X.lifts t') (fun i => C.L t * (x * (π (X.ω - 2 * X.w) t' (od ((X.lifts t').q i)) * C.E 0 0))) (z * C.E 0 0) δ) (ratio : z * C.E 0 0 * den = C.E 0 0 * num)
    (onto : G (A.Γ t') (A.im den (A.Γ e)) / (j + 1) ≤ δ) : G (A.im x (X.lift A π (C.E 0 0) Rel t')) (X.lift A π (C.E 0 0) Rel t ⊔ X.rels A π t) ≤
      G (A.im num (A.Γ e ⊓ (Rel t').comap (A.act den))) (Rel t) / (j + 1) + 7 * δ := by
  have one := (G.map_le (A.act z) ..).trans ((C.corner_le r'.holds (fun a b => (r'.holds a b).inf ((A.holds (C.const ..).1 e).im (comm a b).1))
    ((G.self_inf ..).trans_le (G.mono_left r'.le))).trans onto)
  have two := C.corner_le (G := G) (fun a b => ((A.holds (C.const ..).1 e).inf ((r'.holds a b).comap (comm a b).1)).im (comm a b).2) r.holds le_rfl
  rw [inf_comm, Ambient.im.eq_1 _ den, Submodule.map_inf_eq_map_inf_comap] at one
  simp only [← A.im_mul, ← mul_assoc, ratio] at one two
  refine (h.back ((Submodule.map_mono r'.sub).trans sub) r.sub ((G.mono_left ?_).trans (near_trans (row.near _).1 (near_trans one (near_trans two r.onto))))).trans_eq (by ring)
  rw [Scheme.lift]; simp only [A.im_row]; rfl

end Liftable
end FormsAsCovers.Summit.Robustness
