import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.LengthIndependence

noncomputable section

namespace FormsAsCovers.Summit.Robustness

open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply lin_left lin_right unshared HasConsts moveConsts)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

variable {R Λ Ω Ω' : Type} [Sections R] [Ring Λ] {k : ℕ} {G : Gauge Λ} {a t : ℚ}

section

variable {M : Presentation R Λ k} {π : Rep R} {𝓡 : Graded ℚ R} {x y : Row R k Ω} {A B : Set (Row R k Ω)} {u : Ω' → Ω → R}

theorem Rows.mono (h : Rows B) (sub : A ⊆ B) : Rows A := ⟨h.1.subset sub, fun x m => h.2 x (sub m)⟩

theorem rows_iUnion {ι : Sort*} [Finite ι] {A : ι → Set (Row R k Ω)} (h : ∀ i, Rows (A i)) : Rows (⋃ i, A i) :=
  ⟨finite_iUnion (h · |>.1), fun x m => (mem_iUnion.1 m).elim fun i => (h i).2 x⟩

theorem Rows.image (h : Rows A) {f : Row R k Ω → Row R k Ω'} (deg : ∀ x, 0 ≤ x.deg → 0 ≤ (f x).deg) (mem : ∀ x, x.In (sections R) → (f x).In (sections R)) : Rows (f '' A) :=
  ⟨h.1.image f, forall_mem_image.2 fun x m => (h.2 x m).imp (deg x) (mem x)⟩

theorem Rows.inl (h : Rows A) : Rows (Row.inl (Ω' := Ω') '' A) := h.image (fun _ => id) fun _ h => Sum.rec h fun _ _ => zero_mem _

theorem Rows.inr (h : Rows A) : Rows (Row.inr (Ω' := Ω') '' A) := h.image (fun _ => id) fun _ h => Sum.rec (fun _ _ => zero_mem _) h

theorem Rows.mul [Fintype Ω] (h : Rows A) (pos : 0 ≤ a) (mem : ∀ ω' ω, u ω' ω ∈ (sections R).sec a) : Rows ((·.mul a u) '' A) :=
  h.image (fun _ => add_nonneg pos) fun _ h _ i => sum_mem fun ω _ => Graded.mul_mem _ (mem ..) (h ω i)

theorem Formal.Fits.prod {P P' : Formal R k} {w} (h : P.Fits (sections R) w) (h' : P'.Fits (sections R) w) (e : P.e = P'.e) : (P.prod P').Fits (sections R) w :=
  fits_iff.2 ⟨rows_union.2 ⟨h.gen.inl, h'.gen.inr⟩, rows_union.2 ⟨h.rel.inl, h'.rel.inr⟩, by
    rintro _ (⟨x, m, rfl⟩ | ⟨x, m, rfl⟩); exacts [h.low m, mem_of_eq_of_mem (congrArg (· + x.deg) e) (h'.low m)]⟩

theorem spans_mono (sub : A ⊆ B) : spans M π A t ≤ spans M π B t := biSup_mono sub

theorem spans_image {f : Row R k Ω → Row R k Ω'} {φ : (Ω → M.W) →ₗ[Λ] Ω' → M.W} {t'} (h : ∀ x ∈ A, (f x).span M π t = (x.span M π t').map φ) :
    spans M π (f '' A) t = (spans M π A t').map φ := by
  simp only [spans, iSup_image, Submodule.map_iSup]; exact biSup_congr h

variable (rep : IsRep 𝓡 π)
include rep

theorem spans_prod {B : Set (Row R k Ω')} : spans M π (Row.inl '' A ∪ Row.inr '' B) t =
    ((spans M π A t).prod (spans M π B t)).map (LinearEquiv.sumArrowLequivProdArrow Ω Ω' Λ M.W).symm.toLinearMap := by
  rw [spans_union, LinearMap.prod_eq_sup_map, Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1 <;> refine spans_image fun x _ => .trans (congrArg (Submodule.map · _) (LinearMap.ext fun w => funext ?_)) (Submodule.map_comp ..) <;>
    rintro (ω | ω) <;> simp [lin_apply, rep.zero]

variable (full : HasConsts 𝓡)
include full

theorem Row.span_mul [Fintype Ω] (h : x.In 𝓡) (mem : ∀ ω' ω, u ω' ω ∈ 𝓡.sec a) :
    (x.mul a u).span M π t = (x.span M π (t - a)).map (.pi fun ω' => lin M.const fun ω => π (t - a) t (od (u ω' ω))) := by
  refine .trans (congrArg (Submodule.map · _) (LinearMap.ext fun w => funext fun ω' => ?_)) (Submodule.map_comp ..)
  have m (ω) : od (u ω' ω) ∈ 𝓡.sec (t - (t - a)) := by rw [sub_sub_cancel]; exact full.move odd (mem ..)
  simp only [LinearMap.comp_apply, LinearMap.pi_apply, lin_apply, map_sum, ← sub_sub, map_mul]
  rw [Finset.sum_comm]; congr 1; ext1 i
  simp only [rep.map_sum _ fun ω => Graded.mul_mem' (m ω) (h.od full _ ω i), rep.mul (m _) (h.od full ..), map_sum, map_mul, LinearMap.sum_apply, Module.End.mul_apply]

end

variable [Fintype Ω] {K : Type} [OpField K] {d : ℕ} [NeZero d] {X : Polarised K Unit d} {M : Presentation X.Lim Λ k} {A B C A' B' A₁ B₁ : Set (Row X.Lim k Ω)} {e : ℚ}

variable (M) in
def Within (A B : Set (Row X.Lim k Ω)) : Prop := ∀ᶠ μ in scaledLengthModels X, ∀ t, spans M μ.π A t ≤ spans M μ.π B t

omit [Fintype Ω] [NeZero d] in
theorem within_of_subset (h : A ⊆ B) : Within M A B := .of_forall fun _ _ => spans_mono h

omit [Fintype Ω] [NeZero d] in
theorem Within.union (h : Within M A C) (k : Within M B C) : Within M (A ∪ B) C := by
  filter_upwards [h, k] with μ h k t using spans_union.trans_le (sup_le (h t) (k t))

omit [Fintype Ω] [NeZero d] in
theorem Within.mono (h : Within M A B) (sub : B ⊆ C) : Within M A C := Eventually.mono h fun _ h t => (h t).trans (spans_mono sub)

theorem Rows.within (a : Rows A) (b : Rows B) (h : ∀ y ∈ A, ∃ x ∈ B, ∃ s ∈ (sections X.Lim).sec (y.deg - x.deg),
    (x.src = none ∨ y.src = x.src ∧ Lies (range even)ᶜ s) ∧ ∀ ω i, y.q ω i = x.q ω i * s) : Within M A B := by
  refine (a.1.eventually_all (p := fun y (μ : ScaledLengthModel X) => ∀ t, y.span M μ.π t ≤ spans M μ.π B t) |>.2 fun y m => ?_).mono fun _ h t => iSup₂_le fun y m => h y m t
  obtain ⟨x, i, s, mem, off, e⟩ := h y m
  filter_upwards [b.eventually, scaledLengthModels_ring (Graded.eventually_mem mem)] with μ h mem t
  have m : od s ∈ μ.𝓡.sec (t - x.deg - (t - y.deg)) := by rw [sub_sub_sub_cancel_left]; exact μ.full.move odd mem
  rintro _ ⟨w, j, rfl⟩
  refine le_spans i ⟨(M.const (μ.π (t - y.deg) (t - x.deg) (od s)) <| w ·), ?_, funext fun ω => (lin_right ..).symm.trans ?_⟩
  · obtain e | ⟨e, l⟩ := off; rw [e]; trivial
    exact isShut_const_elim M _ (Layer.model_off μ.is m ((QuaternionForms.lies_move odd l).mono (by rintro _ ⟨u, n, rfl⟩; simpa using n))) w (e ▸ j)
  simp only [LinearMap.pi_apply, e, map_mul, μ.is.isRep.mul ((h x i).od μ.full ..) m]

variable (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞)
include fin

theorem len_nonneg (a : Rows A) (b : Rows B) : 0 ≤ (Formal.mk e A B).len M G t :=
  have ⟨μ, h⟩ := (a.len fin b e t).exists; h ▸ div_nonneg ENNReal.toReal_nonneg μ.pos.le

theorem Within.len (h : Within M A B) (a : Rows A) (b : Rows B) : (Formal.mk e A B).len M G t = 0 := by
  obtain ⟨μ, e, h⟩ := ((a.len fin b e t).and h).exists; rw [e, G.eq_zero (h _)]; simp

theorem len_mono (a : Rows A) (b : Rows B) (a' : Rows A') (b' : Rows B') (h : Within M A A') (k : Within M B' B) :
    (Formal.mk e A B).len M G t ≤ (Formal.mk e A' B').len M G t := by
  obtain ⟨μ, x, y, h, k⟩ := ((a.len fin b e t).and ((a'.len fin b' e t).and (h.and k))).exists
  rw [x, y]; exact div_le_div_of_nonneg_right (ENNReal.toReal_mono (gauge_ne_top fin _ _) (G.mono (h _) (k _))) μ.pos.le

theorem len_union (a : Rows A) (b : Rows B) (c : Rows C) : (Formal.mk e (A ∪ B) C).len M G t = (Formal.mk e A (B ∪ C)).len M G t + (Formal.mk e B C).len M G t := by
  obtain ⟨μ, x, y, z⟩ := (((rows_union.2 ⟨a, b⟩).len fin c e t).and ((a.len fin (rows_union.2 ⟨b, c⟩) e t).and (b.len fin c e t))).exists
  rw [x, y, z, spans_union, spans_union, sup_comm, G.sup_left, add_comm, ENNReal.toReal_add (gauge_ne_top fin _ _) (gauge_ne_top fin _ _), add_div]

theorem len_triangle (a : Rows A) (b : Rows B) (c : Rows C) : (Formal.mk e A C).len M G t ≤ (Formal.mk e A (B ∪ C)).len M G t + (Formal.mk e B C).len M G t :=
  (len_mono fin a c (rows_union.2 ⟨a, b⟩) c (within_of_subset subset_union_left) (within_of_subset le_rfl)).trans (len_union fin a b c).le

theorem len_mul [Fintype Ω'] {u : Ω' → Ω → X.Lim} {e'} (a : Rows A) (b : Rows B) (l : e' ≤ e) (mem : ∀ ω' ω, u ω' ω ∈ (sections _).sec (e - e')) :
    (Formal.mk e' ((·.mul (e - e') u) '' A) ((·.mul (e - e') u) '' B)).len M G t ≤ (Formal.mk e A B).len M G t := by
  obtain ⟨μ, x, y, a, b, m⟩ := (((a.mul (sub_nonneg.2 l) mem).len fin (b.mul (sub_nonneg.2 l) mem) e' t).and <| (a.len fin b e t).and <| a.eventually.and <| b.eventually.and <|
    scaledLengthModels_ring (eventually_all.2 fun i => eventually_all.2 fun j => Graded.eventually_mem (mem i j))).exists
  rw [x, y, spans_image fun x i => Row.span_mul μ.is.isRep μ.full (a x i) m, spans_image fun x i => Row.span_mul μ.is.isRep μ.full (b x i) m, sub_sub_sub_cancel_right]
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono (gauge_ne_top fin _ _) (G.map_le ..)) μ.pos.le

theorem len_prod {P P' : Formal X.Lim k} {w} (h : P.Fits (sections _) w) (h' : P'.Fits (sections _) w) (e : P.e = P'.e) : (P.prod P').len M G t = P.len M G t + P'.len M G t := by
  obtain ⟨μ, x, y, z⟩ := (((h.prod h' e).gen.len fin (h.prod h' e).rel P.e t).and ((h.gen.len fin h.rel P.e t).and (h'.gen.len fin h'.rel P'.e t))).exists
  refine x.trans (.trans ?_ (congrArg₂ (· + ·) y z).symm)
  rw [spans_prod μ.is.isRep, spans_prod μ.is.isRep, G.map_eq (LinearEquiv.injective _), G.prod, ENNReal.toReal_add (gauge_ne_top fin _ _) (gauge_ne_top fin _ _), add_div, e]

end FormsAsCovers.Summit.Robustness
