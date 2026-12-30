import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.BracketRanks

noncomputable section

namespace FormsAsCovers.Summit.Robustness

open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply lin_left lin_right unshared HasConsts moveConsts)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

variable {R Λ Ω Ω' : Type} [Sections R] [Ring Λ] [Fintype Ω] [Fintype Ω'] {k : ℕ} {G : Gauge Λ} {w t : ℚ}

abbrev Row.pick (f : Ω' → Ω) (x : Row R k Ω) : Row R k Ω' := ⟨x.src, x.deg, (x.q <| f ·)⟩

omit [Fintype Ω] [Fintype Ω'] in
theorem Rows.pick {A : Set (Row R k Ω)} (h : Rows A) (f : Ω' → Ω) : Rows (Row.pick f '' A) := h.image (fun _ => id) fun _ h _ => h _

omit [Fintype Ω] [Fintype Ω'] in
theorem spans_pick (M : Presentation R Λ k) (π) (f : Ω' → Ω) (A) : spans M π (Row.pick f '' A) t = (spans M π A t).map (.funLeft Λ M.W f) :=
  spans_image fun x _ => by rw [Row.span, Row.span, ← Submodule.map_comp]; rfl

theorem exists_pick (f : Ω' → Ω) {A C : Set (Row R k Ω)} {A' C'} (a : Row.pick f '' A ⊆ A') (c : Row.pick f '' C ⊆ C') :
    ∃ g : (Formal.mk 0 A C).Arrow ⟨0, A', C'⟩ (sections R), g.coker = ⟨0, A', C' ∪ Row.pick f '' A⟩ := by
  classical
  have e : (fun x : Row R k Ω => x.mul (0 - 0) fun i j => if f i = j then 1 else 0) = Row.pick f := by funext x; simp [Row.mul]
  exact ⟨⟨fun (i : Ω') (j : Ω) => if f i = j then 1 else 0, le_rfl, fun _ _ => by split_ifs; exacts [Graded.one_mem' .., zero_mem _], (congrArg (· '' A) e).le.trans a,
    (congrArg (· '' C) e).le.trans c⟩, congrArg (fun f => Formal.mk 0 A' (C' ∪ f '' A)) e⟩

def RowsIn (𝓡 : Graded ℚ R) (A : Set (Row R k Ω)) : Prop := Rows A ∧ ∀ x ∈ A, x.In 𝓡

omit [Fintype Ω] in
theorem RowsIn.union {𝓡} {A B : Set (Row R k Ω)} (a : RowsIn 𝓡 A) (b : RowsIn 𝓡 B) : RowsIn 𝓡 (A ∪ B) := ⟨rows_union.2 ⟨a.1, b.1⟩, fun x m => m.elim (a.2 x) (b.2 x)⟩

omit [Fintype Ω] [Fintype Ω'] in
theorem RowsIn.pick {𝓡} {A : Set (Row R k Ω)} (a : RowsIn 𝓡 A) (f : Ω' → Ω) : RowsIn 𝓡 (Row.pick f '' A) := ⟨a.1.pick f, forall_mem_image.2 fun x m _ => a.2 x m _⟩

variable {K : Type} [OpField K] {d : ℕ} [NeZero d] {X : Polarised K Unit d} {M : Presentation X.Lim Λ k} {𝓓 : Finset ℚ} {σ : Formal X.Lim k → ℝ} {μ : ScaledLengthModel X} {δ : ℝ}
  (h : IsTaut M G 𝓓 w σ) (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞) (pos : 0 ≤ w) (top : ∀ t ∈ 𝓓, t ≤ μ.τ) (pδ : 0 ≤ δ)
include h fin pos top pδ

set_option maxHeartbeats 800000

theorem IsTaut.pick (f : Ω' → Ω) {A C : Set (Row X.Lim k Ω)} {A' C'} (a : RowsIn μ.𝓡 A) (c : RowsIn μ.𝓡 C) (a' : RowsIn μ.𝓡 A') (c' : RowsIn μ.𝓡 C') (zero : ∀ x ∈ A', x.deg = 0)
    (gen : Row.pick f '' A ⊆ A') (rel : Row.pick f '' C ⊆ C')
    (ker : ∀ t ∈ 𝓓, G (spans M μ.π A t ⊓ (spans M μ.π C' t).comap (.funLeft Λ M.W f)) (spans M μ.π C t) ≤ .ofReal (μ.ν * δ))
    (coker : ∀ t ∈ 𝓓, G (spans M μ.π A' t) (spans M μ.π (C' ∪ Row.pick f '' A) t) ≤ .ofReal (μ.ν * δ)) : |σ ⟨0, A, C⟩ - σ ⟨0, A', C'⟩| ≤ 𝓓.card * (3 * δ) := by
  obtain ⟨g, e⟩ := exists_pick f gen rel
  have key := h g (Formal.fits_iff.2 ⟨a.1, c.1, fun x m => by simp [pos, show x.deg = 0 from zero _ (gen ⟨x, m, rfl⟩)]⟩) (Formal.fits_iff.2 ⟨a'.1, c'.1, fun x m => by simp [pos, zero x m]⟩)
  rw [e] at key
  refine key.trans (le_of_eq_of_le (by simp only [Formal.mass, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]; rfl)
    ((𝓓.sum_le_card_nsmul _ _ fun t m => ?_).trans_eq (nsmul_eq_mul ..)))
  have len {Ω : Type} [Fintype Ω] {A C : Set (Row X.Lim k Ω)} (a : RowsIn μ.𝓡 A) (c : RowsIn μ.𝓡 C) :
      (G (spans M μ.π A t) (spans M μ.π C t)).toReal = μ.ν * (Formal.mk 0 A C).len M G t := by
    rw [← ENNReal.toReal_ofReal (mul_nonneg μ.pos.le (len_nonneg fin a.1 c.1)),
      ← Formal.gauge_eq (P := ⟨0, A, C⟩) fin (a.union c).1.1.countable μ (a.union c).2 ((sub_zero t).trans_le (top t m)), sub_zero]
  have p := mul_nonneg μ.pos.le pδ
  have x := ENNReal.toReal_le_of_le_ofReal p (coker t m)
  have y := ENNReal.toReal_le_add ((Fixed.through G _ _ _).trans (add_le_add ((G.map_left ..).ge.trans (G.mono_left ((spans_pick M μ.π f A).ge.trans (spans_mono gen)))) (ker t m)))
    (gauge_ne_top fin _ _) ENNReal.ofReal_ne_top
  rw [len a' (c'.union (a.pick f))] at x; rw [len a c, len a' c', ENNReal.toReal_ofReal p] at y
  exact le_of_mul_le_mul_left (by linear_combination y + 2 * x) μ.pos

theorem IsTaut.link {A B : Set (Row X.Lim k Ω)} {C : Bool → Set (Row X.Lim k Ω)} (a : RowsIn μ.𝓡 A) (b : RowsIn μ.𝓡 B) (c : ∀ j, RowsIn μ.𝓡 (C j)) (zero : ∀ x ∈ A ∪ B, x.deg = 0)
    (near : ∀ t ∈ 𝓓, spans M μ.π B t ≤ spans M μ.π A t ∧ ∀ j, G (spans M μ.π A t) (spans M μ.π B t ⊔ spans M μ.π (C j) t) ≤ .ofReal (μ.ν * δ) ∧
      G (spans M μ.π B t ⊓ spans M μ.π (C j) t) (spans M μ.π (C !j) t) ≤ .ofReal (μ.ν * δ)) : |σ ⟨0, A, C true⟩ - σ ⟨0, A, C false⟩| ≤ 𝓓.card * (12 * δ) := by
  let D := Row.inl '' C true ∪ Row.inr '' C false
  have r : RowsIn μ.𝓡 D := .union ⟨(c _).1.inl, forall_mem_image.2 fun x m => Sum.rec ((c _).2 x m) fun _ _ => zero_mem _⟩
    ⟨(c _).1.inr, forall_mem_image.2 fun x m => Sum.rec (fun _ _ => zero_mem _) ((c _).2 x m)⟩
  let f (j) : Ω → Ω ⊕ Ω := cond j .inl .inr
  have mem {t ξ} : ξ ∈ spans M μ.π D t ↔ ∀ j, ξ ∘ f j ∈ spans M μ.π (C j) t := by
    rw [spans_prod μ.is.isRep, Submodule.mem_map_equiv, Bool.forall_bool]; exact and_comm
  have key (j) : |σ ⟨0, A, C j⟩ - σ ⟨0, Row.pick (Sum.elim id id) '' B, D⟩| ≤ 𝓓.card * (3 * δ) + 𝓓.card * (3 * δ) := by
    have back : Row.pick (f j) '' (Row.pick (Sum.elim id id) '' B) = B := by rw [image_image]; cases j <;> exact image_id B
    have same (t) : spans M μ.π (C j ∪ Row.pick (f j) '' D) t = spans M μ.π (C j) t := by
      rw [spans_union, spans_pick, sup_eq_left]; exact Submodule.map_le_iff_le_comap.2 fun _ m => mem.1 m j
    have one (A : Set (Row X.Lim k Ω)) : Row.pick id '' A = A := image_id A
    refine (abs_sub_le _ (σ ⟨0, A ∪ B, C j ∪ Row.pick (f j) '' D⟩) _).trans (add_le_add ?_ ((abs_sub_comm ..).trans_le ?_))
    · refine h.pick fin pos top pδ id a (c j) (a.union b) ((c j).union (r.pick _)) zero ((one _).le.trans subset_union_left) ((one _).le.trans subset_union_left)
        (fun t _ => ?_) fun t m => ?_ <;> refine (G.eq_zero ?_).trans_le zero_le
      · rw [same]; exact inf_le_right
      · rw [one, spans_union, sup_eq_left.2 (near t m).1]; exact spans_mono subset_union_right
    refine h.pick fin pos top pδ (f j) (b.pick _) r (a.union b) ((c j).union (r.pick _)) zero (back.le.trans subset_union_right) subset_union_right (fun t m => ?_) fun t m => ?_
    · rw [same, spans_pick, Submodule.map_inf_eq_map_inf_comap, G.map_left]
      refine le_trans (Fixed.le_of_inf G (X' := spans M μ.π B t ⊓ spans M μ.π (C j) t) (by cases j <;> exact le_rfl) fun ξ x y => mem.2 ?_) ((near t m).2 j).2
      cases j; exacts [Bool.rec x.2 y, Bool.rec y x.2]
    rw [back, spans_union, spans_union, same, sup_eq_left.2 (near t m).1, sup_comm]; exact ((near t m).2 j).1
  exact (abs_sub_le ..).trans ((add_le_add (key true) ((abs_sub_comm ..).trans_le (key false))).trans_eq (by ring))

end FormsAsCovers.Summit.Robustness
