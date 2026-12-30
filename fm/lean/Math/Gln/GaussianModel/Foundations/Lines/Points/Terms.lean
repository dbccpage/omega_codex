import Gln.GaussianModel.Foundations.Lines.Points.Division

noncomputable section
namespace GaussianFoundations.Lines.Line
open Points
variable {N L ι : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r r' r'' : N} {A : Line L r} {A' : Line L r'} {A'' : Line L r''}
  {k l : Fin 8} {P : Set (N × Fin 8)} {D : ℝ → L} {Y : L} {c u v w : ℝ}
  {i j : N × Fin 8}

theorem _root_.GaussianFoundations.Lines.Points.mem_terms_swap (G : Graded L i) (B : Graded L j) (h p) :
    p ∈ (B.plane G h).terms Y ↔ p.swap ∈ (G.plane B h.symm).terms Y := by
  rw [Graded.mem_terms, Graded.mem_terms]
  exact forall₂_congr fun _ _ => by rw [sup_comm]; rfl

omit [Legs (N × Fin 8) L] in
theorem _root_.GaussianFoundations.Lines.Points.inf_sup_of_total [IsModularLattice L] {E X : L} (h : E ≤ X ∨ X ≤ E) (Z) :
    E ⊓ (X ⊔ Z) = E ⊓ X ⊔ E ⊓ Z := by
  obtain h | h := h
  · simp [h, le_sup_of_le_left h]
  · rw [inf_comm, sup_inf_assoc_of_le _ h, inf_of_le_right h, inf_comm]

structure IsImage (φ : A.Point → A'.Point) (k l : Fin 8) (j : N × Fin 8) (Y Y' : L) : Prop where
  lies : Lies {(r', l), j} Y'
  eq_bot : Y' = ⊥ ↔ Y = ⊥
  passive {V} : Lies {j} V → (Y' ≤ V ↔ Y ≤ V)
  deg (t) : Y' ≤ (A'.tripod l).deg t ↔ Y ≤ (A.tripod k).deg t
  deg_sup (t) {V} : Lies {j} V → (Y' ≤ (A'.tripod l).deg t ⊔ V ↔ Y ≤ (A.tripod k).deg t ⊔ V)
  sup (a u) {V} : Lies {j} V → (Y' ≤ (φ a).step l u ⊔ V ↔ Y ≤ a.step k u ⊔ V)
  order (a) (B : Graded L j) (t) : Y' ≤ total ((φ a).step l) B.x t ↔ Y ≤ total (a.step k) B.x t
  terms (a) (B : Graded L j) (h h') : (((φ a).graded l).plane B h').terms Y' = ((a.graded k).plane B h).terms Y
  terms' (a) (B : Graded L j) (h h') : (B.plane ((φ a).graded l) h').terms Y' = (B.plane (a.graded k) h).terms Y

theorem Acts.isImage {g : Corr L (r, k) (r', l) {j}} {φ : A.Point → A'.Point} (h : Acts g φ) (Y : L) :
    IsImage φ k l j Y (g.image Y) := by
  have le {X X'} (a : g X X') := g.image_le_iff (Y := Y) h.top le_top a
  have sup {X X' V} (a : g X X') (hV : Lies {j} V) := le (g.sup a (g.passive h.top V))
  have terms (a) (B : Graded L j) (n n') : (((φ a).graded l).plane B n').terms (g.image Y) = ((a.graded k).plane B n).terms Y := by
    ext p
    rw [Graded.mem_terms, Graded.mem_terms]
    exact forall₂_congr fun _ _ => (sup (g.sup (h.deg _) (h.step a _)) (by legs)).not
  exact ⟨g.lies_image Y, g.image_eq_bot_iff h.top le_top, fun hV => le (g.passive h.top _ hV), fun t => le (h.deg t),
    fun t _ => sup (h.deg t), fun a u _ => sup (h.step a u), fun a B t => le ((h.step a).total B.x B.lies_x t), terms,
    fun a B n n' => Set.ext fun p => by rw [mem_terms_swap _ B, mem_terms_swap _ B, terms]⟩

structure IsReversal (A : Line L r) [Infinite A.Point] (k : Fin 8) (j : N × Fin 8) (w : ℝ) (Y Y' : L) : Prop where
  lies : Lies {(r, k), j} Y'
  eq_bot : Y' = ⊥ ↔ Y = ⊥
  passive {V} : Lies {j} V → (Y' ≤ V ↔ Y ≤ V)
  deg : Y' ≤ (A.tripod k).deg w
  sup {a : A.Point} (_ : a ≠ 0) (u) {V} : Lies {j} V → (Y' ≤ a⁻¹.step k u ⊔ V ↔ Y ≤ a.step k u ⊔ V)
  order {a : A.Point} (_ : a ≠ 0) (B : Graded L j) (t) : Y' ≤ total (a⁻¹.step k) B.x t ↔ Y ≤ total (a.step k) B.x t
  terms (B : Graded L j) (h p) : p ∈ ((A.tripod k).plane B h).terms Y' ↔ (w - p.1, p.2) ∈ ((A.tripod k).plane B h).terms Y
  terms' (B : Graded L j) (h p) : p ∈ (B.plane (A.tripod k).1 h).terms Y' ↔ (p.1, w - p.2) ∈ (B.plane (A.tripod k).1 h).terms Y

theorem exists_isReversal [Infinite A.Point] (h : Y ≤ (A.tripod k).deg w) (j) (ne : (r, k) ≠ j := by legs) :
    ∃ Y', A.IsReversal k j w Y Y' := by
  obtain ⟨g, hg, step⟩ := A.exists_reversal w k {j}
  have le {X X'} := g.image_le_iff_of_inf (X := X) (X' := X') hg.whole h
  have terms (B : Graded L j) (n p) :
      p ∈ ((A.tripod k).plane B n).terms (g.image Y) ↔ (w - p.1, p.2) ∈ ((A.tripod k).plane B n).terms Y := by
    rw [Graded.mem_terms, Graded.mem_terms]
    refine forall₂_congr fun δ _ => (le (g.sup_passive hg.whole ?_ _)).not
    simp only [inf_sup_of_total ((le_total w _).imp ((A.tripod k).mono ·) ((A.tripod k).mono ·))]
    rw [sup_comm]
    convert g.sup (hg.x (w - p.1 + δ)) (hg.deg (w - p.1 - δ)) using 4 <;> ring
  exact ⟨_, g.lies_image Y, g.image_eq_bot_iff hg.whole h, fun hV => le (g.inf_passive hg.whole _ hV), g.image_le hg.whole h,
    fun n u V hV => le (g.sup_passive hg.whole (step _ n u) V),
    fun n B t => le (g.inf_total (step _ n) (Point.flag _ k) (Point.flag _ k) B.flag_x t), terms,
    fun B n p => by rw [mem_terms_swap _ B, mem_terms_swap _ B, terms]; rfl⟩

structure Point.IsQuotient (a : A.Point) (k : Fin 8) (j : N × Fin 8) (c : ℝ) (Y Y' : L) : Prop where
  lies : Lies {(r, k), j} Y'
  eq_bot : Y' = ⊥ ↔ Y = ⊥
  passive {V} : Lies {j} V → (Y' ≤ V ↔ Y ≤ V)
  deg (t) : Y' ≤ (A.tripod k).deg t ↔ Y ≤ (A.tripod k).deg (t + c)
  deg_sup (t) {V} : Lies {j} V → (Y' ≤ (A.tripod k).deg t ⊔ V ↔ Y ≤ (A.tripod k).deg (t + c) ⊔ V)
  sup {b} (_ : b ≠ a) (u) {V} : Lies {j} V → (Y' ≤ b.step k u ⊔ V ↔ Y ≤ b.step k u ⊔ V)
  order {b} (_ : b ≠ a) (B : Graded L j) (t) : Y' ≤ total (b.step k) B.x t ↔ Y ≤ total (b.step k) B.x t
  order_self (B : Graded L j) (t) : Y' ≤ total (a.step k) B.x t ↔ Y ≤ total (a.step k) B.x (t + c)
  terms (B : Graded L j) (h p) : p ∈ ((a.graded k).plane B h).terms Y' ↔ (p.1 + c, p.2) ∈ ((a.graded k).plane B h).terms Y
  terms' (B : Graded L j) (h p) : p ∈ (B.plane (a.graded k) h).terms Y' ↔ (p.1, p.2 + c) ∈ (B.plane (a.graded k) h).terms Y

theorem Point.exists_isQuotient (a : A.Point) (hc : 0 ≤ c) (h : Y ≤ a.step k c) (j) (ne : (r, k) ≠ j := by legs) :
    ∃ Y', a.IsQuotient k j c Y Y' := by
  obtain ⟨g, hg⟩ := a.exists_shift hc k {j}
  have top : g.symm (a.step k c) ⊤ := hg.top
  have symm {X X'} (h : g X X') : g.symm X' (⊤ ⊓ X) := by simpa
  have le {X X'} := g.symm.image_le_iff_of_inf (X := X) (X' := X') top h
  have terms (B : Graded L j) (n p) :
      p ∈ ((a.graded k).plane B n).terms (g.symm.image Y) ↔ (p.1 + c, p.2) ∈ ((a.graded k).plane B n).terms Y := by
    rw [Graded.mem_terms, Graded.mem_terms]
    refine forall₂_congr fun δ _ => (le (g.symm.sup_passive top (symm ?_) _)).not
    simp only [graded_x, graded_deg, sup_comm ((A.tripod k).deg _)]
    rw [inf_sup_of_total ((le_total _ c).imp ((a.flag k).anti ·) ((a.flag k).anti ·)), add_right_comm, add_sub_right_comm]
    exact g.sup (hg.self _) (hg.deg _)
  refine ⟨_, g.symm.lies_image Y, g.symm.image_eq_bot_iff top h, fun hV => le (g.symm.inf_passive top _ hV),
    fun t => le (symm (hg.deg t)), fun t V hV => le (g.symm.sup_passive top (symm (hg.deg t)) V),
    fun n u V hV => le (g.symm.sup_passive top (symm (hg.other n u)) V),
    fun n B t => le (g.symm.inf_total (fun u => symm (hg.other n u)) (Point.flag _ k) (Point.flag _ k) B.flag_x t), fun B t => ?_, terms,
    fun B n p => by rw [mem_terms_swap _ B, mem_terms_swap _ B, terms]; rfl⟩
  refine ((a.graded k).terms_total_x B ne).trans (.trans ?_ ((a.graded k).terms_total_x B ne).symm)
  simp only [terms, Prod.forall]
  exact ⟨fun H x y m => by linarith [H (x - c) y (by simpa)], fun H x y m => by linarith [H _ _ m]⟩

end GaussianFoundations.Lines.Line
