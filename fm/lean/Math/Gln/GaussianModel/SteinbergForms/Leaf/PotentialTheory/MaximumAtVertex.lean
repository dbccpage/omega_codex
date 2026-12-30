import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.MaximumOnPolydisc
import Gln.GaussianModel.SteinbergForms.Leaf.Weight.VertexCoordinates

noncomputable section
namespace SteinbergForms.Leaf.Potential
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter Set Matrix
open MvPolynomial (aeval)
open Roots (log)
open scoped NNReal MatrixGroups Topology Pointwise
variable [SteinbergRankThree.Datum] {m : ℕ} (v : Vertex m) {B K V : Set (Pt (m + 1))} {z : Pt (m + 1)} {q ε : ℝ≥0} {p : Fin 2 → Equiv.Perm (Fin (m + 1))}

theorem Rel.eq {a b} (h : Rel q 0 a b) (l : q < 1) : ‖b‖₊ = ‖a‖₊ := by simpa using max_eq_of_near l h
theorem Rel.akin {a b} (h : Rel q 0 a b) (l : q < 1) (p : 0 < ε) : Akin ε a b := .of_le p l (le_trans h (by gcongr))

theorem Rel.div {a b c d} (h : Rel q 0 a b) (k : Rel q 0 c d) (l : q < 1) : Rel q 0 (a / c) (b / d) := by
  obtain rfl | o := eq_or_ne c 0; · simp [Rel, show d = 0 by simpa using k.eq l]
  simp only [Rel, max_eq_right zero_le] at *
  exact nn_div_sub_le o l (by simpa [mul_assoc, o]) k le_rfl

theorem isUnit_row (k) : IsUnit (of (v.row k)) := by
  convert (isUnit_diagonal (v := fun i => teich (Function.surjInv untilt_surjective (toC (scalar (v.height k i)))⁻¹))).2 (Pi.isUnit_iff.2 fun i =>
    (Ne.isUnit ((map_ne_zero untilt).1 (by simp [Function.surjInv_eq]))).map teich) |>.mul ((v.basis k).isUnit.map (algebraMap _ Curve).mapMatrix)
  ext; simp [Vertex.row, Algebra.smul_def, mul_comm]

variable (p) in
def axes : Axes m := fun k => ((isUnit_submatrix_equiv (p k) (.refl _)).2 (isUnit_row v k)).unit

@[simp] theorem axes_apply (k i) : axes v p k i = v.row k (p k i) := rfl

theorem form_row (o : log z.base ≠ 0) (k i) : Rel z.base.blur 0 (v.form k i z) (z.form k (v.row k i)) := by
  refine (Rel.of_le (v.form_near k i) (Roots.le_blur _)).trans (.of_le ?_ (z.blur_side k)) (Roots.blur_le_one _)
  have := sharp_near (Shtuka.side_ne o k) (f := v.row k i ⬝ᵥ z.vector k) (g := (algebraMap ℚ_[ℓ] _ ∘ v.basis k i) ⬝ᵥ z.vector k)
    (b := Function.surjInv untilt_surjective (toC (scalar (v.height k i)))⁻¹) (by simp [Vertex.row, dotProduct, Finset.mul_sum, Algebra.smul_def, mul_left_comm, mul_assoc]) le_rfl
  rw [← nnnorm_untilt, Function.surjInv_eq untilt_surjective, ← nn_form, mul_assoc, ← nnnorm_mul, inv_mul_eq_div, inv_mul_eq_div, ← nnnorm_neg, neg_sub] at this
  exact this

theorem nn_row (o : log z.base ≠ 0) (k i) : ‖z.form k (v.row k i)‖₊ = ‖v.form k i z‖₊ := (form_row v o k i).eq (Roots.blur_lt_one (Roots.ne_of_log o))

def place (j : Option (Fin 2 × Fin m)) (z : Pt (m + 1)) : ℂ_[ℓ] := j.elim (rim (v.centre, v.depth) z.base) (gap (axes v 1) · 0 z)

theorem comparable_untilt_div_discCoordinate (e : _ × ℚ) (y) (p : 0 < ε) : Akin ε (untilt (y - e.1 : Roots ℂ_[ℓ]).coord / toC (scalar e.2)) (rim e y) :=
  (Rel.mul (ε := 0) (.of_le (by simpa only [nnnorm_untilt, Roots.nnnorm_coord] using Roots.coord_sub_tilt (y - e.1)) le_rfl) (by simp)).akin
    (max_lt (by simp) (NNReal.rpow_lt_one (y - e.1).norm_lt_one (by have := ell_gt_zero; positivity))) p

theorem akin_place (o : log z.base ≠ 0) (p : 0 < ε) : ∀ j, Akin ε (v.coord j z) (place v j z)
  | none => comparable_untilt_div_discCoordinate (v.centre, v.depth) _ p
  | some (k, i) => have l := Roots.blur_lt_one (Roots.ne_of_log o); by
    simpa only [place, Option.elim, gap, zero_smul, sub_zero] using! ((form_row v o k i.succ).div (form_row v o k 0) l).akin l p

theorem metric_eq (o : log z.base ≠ 0) (k) : v.metric k z = Finset.univ.sup fun i => ‖z.form k (v.row k i)‖₊ := by simp only [nn_row v o, v.nnnorm_form o]; rfl

theorem mem_poly : z ∈ poly (axes v p) ↔ ∀ k, z.form k (v.row k (p k 0)) ≠ 0 ∧ ∀ i, ‖z.form k (v.row k i)‖₊ ≤ ‖z.form k (v.row k (p k 0))‖₊ := by
  refine (and_congr_right fun o => Prod.forall.trans (forall_congr' fun k => ?_)).trans forall_and.symm
  rw [← (p k).forall_congr_right, Fin.forall_fin_succ]; simp [gap, div_le_one, show z.form k (v.row k (p k 0)) ≠ 0 from o k]

def Cell (S : Finset (Roots ℂ_[ℓ] × ℚ)) (V : Set (Pt (m + 1))) : Prop := (∀ k, ∃ i, ∀ z ∈ V, v.metric k z = ‖z.form k (v.row k i)‖₊) ∧
  ∀ e ∈ S, (∀ z ∈ V, ‖z.base - e.1‖₊ ≤ pw e.2) ∨ ∀ z ∈ V, pw e.2 ≤ ‖z.base - e.1‖₊

variable {v} in
theorem Cell.subset {S} (h : Cell v S V) (l : K ⊆ V) : Cell v S K :=
  ⟨fun k => (h.1 k).imp fun _ h z m => h z (l m), fun e m => (h.2 e m).imp (fun h z m => h z (l m)) fun h z m => h z (l m)⟩

theorem exists_peaks (A₀ : Annulus) (h : Bounded K) : ∃ B ⊇ K, Bounded B ∧ ∃ C ≥ 0, ∀ (A : Annulus) S F (σ : Pt (m + 1) → ℝ) E L, A.set 0 ⊆ A₀.set 0 → A.edges ⊆ S →
    Prim F → 0 < E → (∀ (γ : SL(m + 1, ℚ_[ℓ])) z, σ (γ • z) = σ z) → BddAbove (σ '' {z ∈ B | z.base ∈ A.set 0}) →
      (∀ V ⊆ {z ∈ B | z.base ∈ A.set 0}, Cell v S V → Peaks V σ E) → (∀ z ∈ B ∩ v.pieces S F, z.base ∈ A.set 0 → σ z ≤ L) → ∀ z ∈ K, z.base ∈ A.set 0 → σ z ≤ L + C * E := by
  have : Dom fun U Y => ∃ p up down, (up ∪ down).Finite ∧ discMinusDiscs up down ⊆ A₀.set 0 ∧ U = {z ∈ poly (axes v p) | z.base ∈ discMinusDiscs up down} ∧ Y = poly (axes v 1) := fun K b => by
    choose B b C p h using fun p => dom_chart (axes v p) A₀ K b
    refine ⟨Finset.univ.sup B, Finset.sup_induction ((b 1).subset (empty_subset _)) (fun _ a _ => a.union) fun p _ => b p, ∑ p, C p, Finset.sum_nonneg fun i _ => p i, ?_⟩
    rintro _ _ ⟨i, up, down, f, sub, rfl, rfl⟩ σ E L s low z m
    have l := Finset.le_sup (f := B) (Finset.mem_univ i)
    refine (h i _ _ ⟨up, down, f, sub, 1, by simp, rfl, rfl⟩ σ E L (s.subset (inter_subset_inter_left _ l)) (fun z m ⟨_, _, _, e, _⟩ => low z ⟨l m.1, m.2⟩ ?_) z m).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => p i) (Finset.mem_univ i)) s.pos.le) _)
    refine (mem_poly v).2 fun k => ?_
    have : ∀ a, ‖z.form k (v.row k a)‖₊ = ‖z.form k (v.row k (i k 0))‖₊ := (i k).forall_congr_right.1 (Fin.cases rfl fun a => eq_of_div_eq_one (by simpa [gap] using e (k, a)))
    exact ⟨nnnorm_ne_zero_iff.1 ((this _).trans_ne (nnnorm_ne_zero_iff.2 (m.2.1.1 k))), fun a => (this a).trans_le (this _).ge⟩
  obtain ⟨B, b, C, p, first⟩ := this K h
  obtain ⟨B', b', D, q, next⟩ := dom_chart (axes v 1) A₀ B b
  refine ⟨_, subset_union_left, h.union (b.union b'), D + C, add_nonneg q p, fun A S F σ E L sub edges f pos inv bdd peaks low x k a => ?_⟩
  obtain ⟨up, down, all, mem, l⟩ : ∃ up down, up ∪ down = ↑S ∧ x.base ∈ discMinusDiscs up down ∧ discMinusDiscs up down ⊆ A.set 0 := by
    refine ⟨{e | e ∈ S ∧ ‖x.base - e.1‖₊ ≤ pw e.2}, {e | e ∈ S ∧ pw e.2 ≤ ‖x.base - e.1‖₊}, by ext; simp [← and_or_left, le_total], ⟨fun _ => And.right, fun _ => And.right⟩, ?_⟩
    simp only [Annulus.set, add_zero, sub_zero] at a ⊢
    exact fun y h => ⟨h.1 (A.centre, A.depth) ⟨edges (by simp [Annulus.edges]), a.1⟩, fun e m => h.2 e ⟨edges (by simp [Annulus.edges, m]), a.2 e m⟩⟩
  have fin := all ▸ S.finite_toSet
  have is (p) {Z : Set (Pt (m + 1))} (o : Z ⊆ B ∪ B') : IsSub (Z ∩ {z ∈ poly (axes v p) | z.base ∈ discMinusDiscs up down}) σ E := by
    refine ⟨pos, inv, bdd.mono (image_mono (by exact fun z m => ⟨.inr (o m.1), l m.2.2⟩)), fun W w => peaks W (fun z m => ⟨.inr (o (w m).1), l (w m).2.2⟩)
      ⟨fun k => ⟨p k 0, fun z m => ?_⟩, fun e m => (all.ge m).imp (fun u z m => (w m).2.2.1 e u) fun u z m => (w m).2.2.2 e u⟩⟩
    rw [metric_eq v ((steady_over A).log_ne (l (w m).2.2))]
    exact (Finset.sup_le fun i _ => ((mem_poly v).1 (w m).2.1 k).2 i).antisymm (Finset.le_sup_of_le (Finset.mem_univ (p k 0)) le_rfl)
  choose i top using fun k => Finite.exists_max fun i => ‖x.form k (v.row k i)‖₊
  refine (first _ _ ⟨fun k => .swap 0 (i k), up, down, fin, l.trans sub, rfl, rfl⟩ σ E (L + D * E) (is _ subset_union_left) (fun z m y =>
    next _ _ ⟨up, down, fin, l.trans sub, F, f, rfl, rfl⟩ σ E L (is _ subset_union_right) (fun z m ⟨e, s, r, g, u⟩ => ?_) z ⟨m.1, y, m.2.2⟩) x
      ⟨k, (mem_poly v).2 fun k => ?_, mem⟩).trans_eq (by ring)
  · have o := (steady_over A).log_ne (l m.2.2)
    have p : 0 < e.2 := Rat.cast_pos.1 (powNeg_lt_one_iff.1 (eq_of_div_eq_one ((nnnorm_discCoordinate ..).symm.trans r) ▸ (z.base - e.1).norm_lt_one))
    have one : ∀ j, ‖place ⟨v.basis, v.height, e.1, e.2, p⟩ j z‖₊ = 1 := Option.rec r g
    have k := akin_place ⟨v.basis, v.height, e.1, e.2, p⟩ o one_pos
    have le (j) := (k j).le_iff.2 (one j).le
    exact low z ⟨.inr (.inr m.1), e, all.le s, p, o, fun j => by simpa only [neg_zero, negPower_zero] using ⟨(k j).ge_iff.2 (one j).ge, le j⟩,
      negPower_zero.trans_le ((unit_congr F le fun j => (k j).lt (le j)).2 u)⟩ (l m.2.2)
  · obtain ⟨c, p, h⟩ := exists_row (axes v 1) (steady_over A) k
    obtain ⟨j, h⟩ := h x a
    rw [Equiv.swap_apply_left]; exact ⟨nnnorm_pos.1 (p.trans_le (h.trans (top k j))), top k⟩

theorem exists_steady (b : Bounded B) : ∃ U ⊇ B, Steady U :=
  let ⟨r, o, u⟩ := b.family_base.bdd; let ⟨_, _, c, p, v⟩ := b
  ⟨{z | ‖z.base‖ ≤ r ∧ c ≤ ‖log z.base‖}, fun z m => ⟨u z m, (v z m).2⟩, ⟨r, o, c, p, fun _ => id⟩, by simp⟩

theorem above_metric (b : Bounded B) (k) : Above B (v.metric k) := let ⟨_, l, s⟩ := exists_steady b
  (exists_row (axes v 1) s k).imp fun _ => .imp_right fun h z m => (h z (l m)).elim fun i h => metric_eq v (b.log_ne m) k ▸ Finset.le_sup_of_le (Finset.mem_univ i) h

theorem fine_green (b : Bounded B) : ∀ᶠ V in fine B, ∀ S l, Cell v S V → Above V (·.wall l.1 l.2) → Harmonic V (v.green l) := by
  filter_upwards [fine_ratio b, fine_bounded b] with V h b S l c a
  obtain ⟨i, e⟩ := c.1 l.1
  replace a := a.mono fun z m => (Shtuka.wall_eq (b.log_ne m) ..).le
  obtain ⟨C, p, k⟩ := (vertical_form l.1 (algebraMap ℚ_[ℓ] _ ∘ l.2) 0).exists_le b
  refine (Harmonic.of_leading (h _ (v.row l.1 i) _ a) (((above_metric v b l.1).mul (.const (inv_pos.2 p))).mono fun z m => ?_)).congr fun z m => ?_
  · rw [nnnorm_div, ← e z m]; exact div_le_div_of_nonneg_left zero_le (a.pos m) (max_le_iff.1 (k z m)).2
  · rw [Vertex.green, e z m, Shtuka.wall_eq (b.log_ne m), nnnorm_div]

theorem isClosed_annulus (A : Annulus) (μ) : IsClosed (A.set μ) := by
  simp only [Annulus.set, ofPred_and, ofPred_forall]
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_biInter fun _ _ => isClosed_le (by fun_prop) (by fun_prop))

theorem fine_toric (b : Bounded B) : ∀ᶠ V in fine B, ∀ (A : Annulus) S W, ∀ c > 0, V ⊆ A.zone 0 W c → Cell v S V → ∀ Ψ ∈ v.toric A S W, Harmonic V Ψ := by
  filter_upwards [fine_green v b, fine_bounded b] with V h b A S W c p l cell Ψ m
  refine .span m ?_
  rintro _ (rfl | ⟨w, m, rfl⟩ | ⟨y, m, rfl⟩ | ⟨e, m, rfl⟩)
  · exact .const 1
  · exact h S w cell ⟨c, p, fun z k => (l k).2 w m⟩
  · obtain ⟨r, p, k⟩ := Metric.isOpen_iff.1 (isClosed_annulus A 0).isOpen_compl y m
    exact .dist b ⟨⟨r, p.le⟩, p, fun z m => le_of_not_gt fun o => k (mem_ball_iff_norm.2 o) (l m).1⟩
  obtain k | k := cell.2 e m
  exacts [(Harmonic.const (lg (pw e.2))).congr fun z m => by simp only [max_eq_right (k z m)], (Harmonic.dist b ⟨_, negPower_pos _, k⟩).congr fun z m => by simp only [max_eq_left (k z m)]]

theorem green_smul (o : log z.base ≠ 0) (γ : SL(m + 1, ℚ_[ℓ])) (l) : v.green l (γ • z) = v.green l z := by simp only [Vertex.green, Vertex.metric, Shtuka.wall_sl_smul o]

theorem toric_smul {A S W Ψ} (h : Ψ ∈ v.toric A S W) (o : log z.base ≠ 0) (γ : SL(m + 1, ℚ_[ℓ])) : Ψ (γ • z) = Ψ z := by
  refine LinearMap.eqOn_span (f := .proj (γ • z)) (g := .proj z) ?_ h
  rintro _ (rfl | ⟨w, m, rfl⟩ | ⟨y, m, rfl⟩ | ⟨e, m, rfl⟩) <;> simp [green_smul v o]

end SteinbergForms.Leaf.Potential
