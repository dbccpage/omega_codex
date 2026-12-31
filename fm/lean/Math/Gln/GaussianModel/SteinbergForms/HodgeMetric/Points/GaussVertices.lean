import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.RungeIdeal
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.SubmoduleLayers

noncomputable section

namespace SteinbergForms.Cover.Points

open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Filling.FilledFibreForms Finset
open SteinbergRankThree (Bop)
open Divisor (deg std)
open scoped NNReal

variable {n : ℕ} [n.AtLeastTwo]

theorem exists_grid (x : ℝ≥0) (N Q : ℕ) [NeZero Q] : ∃ (I : Type) (_ : Fintype I) (α : I → Fin 2 → Fin n → ℝ≥0) (κ : I → ℕ),
    Fintype.card I = N ^ (2 * (n - 1)) * Q ∧ (∀ i k, α i k 0 = 0 ∧ ∑ l, α i k l ≤ n * (x * N)) ∧ (∀ i, ∑ k, ∑ l, α i k l = x * (κ i / Q)) ∧
      ∀ i j, j ≠ i → κ j = κ i → ∃ k l, l ≠ 0 ∧ α i k l + x ≤ α j k l := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.AtLeastTwo.prop (n := n))
  refine ⟨(Fin 2 × Fin (m + 1) → Fin N) × Fin Q, inferInstance, fun i k => Fin.cons 0 fun l => x * (i.1 (k, l) + if (k, l) = 0 then (i.2 / Q : ℝ≥0) else 0),
    fun i => Q * ∑ p, (i.1 p).1 + i.2, by simp, fun i k => ⟨rfl, ?_⟩, fun i => ?_, fun i j d e => ?_⟩
  · refine (sum_le_card_nsmul _ _ (x * N) (Fin.cases (by simp) fun l _ => ?_)).trans (by rw [card_fin, nsmul_eq_mul])
    refine mul_le_mul_right (le_trans (add_le_add_right (c := 1) ?_ _) (mod_cast (i.1 (k, l)).2)) x
    split; exacts [div_le_one_of_le₀ (by simp) zero_le, zero_le]
  · simp only [Fin.sum_cons, zero_add, ← mul_sum, ← Fintype.sum_prod_type']; simp [sum_add_distrib, add_div, NeZero.ne]
  have a : j.2 = i.2 := Fin.ext (by simpa [Nat.mod_eq_of_lt] using congr($e % Q))
  obtain ⟨⟨k, l⟩, h⟩ : ∃ p, (i.1 p).1 < j.1 p := by
    by_contra! h
    exact d (Prod.ext (funext fun p => Fin.ext ((sum_eq_sum_iff_of_le fun p _ => h p).1 (by simpa [a, NeZero.ne] using e) p (mem_univ p))) a)
  refine ⟨k, l.succ, by simp, ?_⟩
  simp only [Fin.cons_succ, a, ← mul_add_one, add_right_comm _ _ (1 : ℝ≥0)]; gcongr; exact_mod_cast h

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {G : Type} [Group G] {T : Y.Toric G}
  {D E : Divisor n} {A : Set Y.Pt} {e f : Y.Pt → Bop K} {b b' B w : Fin 2 → ℝ} {c r t : ℝ} {α : Fin 2 → Fin n → ℝ≥0} {R : Set (Y.Pt → Bop K)}

set_option linter.unusedSectionVars false

abbrev zeros (α : Fin 2 → Fin n → ℝ≥0) : Divisor n := .mono Wall.coord α

theorem zeros_toric : zeros α ∈ toric n := sum_mem fun _ _ => sum_mem fun _ _ => single_toric ..

theorem sub_zeros_le (D α) : D - zeros (n := n) α ≤ D := sub_le_self _ (sum_nonneg fun _ _ => sum_nonneg (by simp))

theorem deg_zeros (k) : deg (zeros α) k = ∑ i, (α k i : ℝ) := by fin_cases k <;> simp [Divisor.mono]

theorem height_zeros : (ray T r).height (zeros α) = (∑ k, ∑ i, if i = 0 then 0 else (α k i : ℝ)) * r := by
  simp only [Divisor.mono, map_sum, height_coord, sum_mul]; simp

theorem direct {v : Y.Vertex} (g : v.Graded Wall.coord) (h : IsForm Y.toFrames E e) {s : Finset (Fin 2 → Fin n → ℝ≥0)}
    (d : ∀ β ∈ s, ∃ k l, α k l + deg (D - zeros α + E) k ≤ β k l) : sub (Y.frame (D - zeros α)) ⊓
      (Y.act _ D 1).submodulePreimage (productValuationModule v D E e t ⊔ sub (s.sup fun β => Y.part D (zeros β))) ≤ productValuationModule v _ E e t := by
  classical
  have i := Frames.Acts.one (Y := Y.toFrames) (sub_zeros_le D α)
  have p (β) : (Y.act D _ e).image (Y.part D (zeros β)) ≤ Y.part (D + E) (zeros β) := by
    rw [Frames.part, ← Lin.Map.image_comp, ← (h.acts D).act_mul (.one (sub_zeros_le D β)), mul_one, ← one_mul e,
      (Frames.Acts.one (sub_zeros_le (D + E) β)).act_mul (.of_mem h.1 h.2), Lin.Map.image_comp]
    exact Lin.Map.image_mono _ le_top
  have z := (g.distrib (D + E) s α).trans <| (Finset.sup_eq_bot_iff ..).2 fun β m => by
    obtain ⟨k, l, u⟩ := d β m
    rw [Frames.part, ← (Frames.Acts.one (sub_zeros_le _ _)).image_frame, Y.frame_eq_bot fun a => ?_, Lin.Map.image_bot]
    have := single_le_sum (f := fun i => ((β ⊔ α) k i : ℝ) - α k i) (by simp) (mem_univ l)
    have a := a k
    simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply, deg_zeros, sum_sub_distrib] at a u this
    linarith [show (β k l : ℝ) ≤ (β ⊔ α) k l by simp]
  have sat := (g.saturated (D + E) (insert α s)).trans sup_insert
  rw [← g.saturated, sup_insert] at sat
  replace sat := congr(twist (t + v.height (D + E)) $sat)
  simp only [Hom.map_inf, Hom.map_sup, twist_sub] at sat
  have key : sub (Y.part D (zeros α)) ⊓ (productValuationModule v D E e t ⊔ sub (s.sup fun β => Y.part D (zeros β))) ≤ productValuationModule v D E e t := by
    refine le_inf (inf_le_left.trans (sub.mono (i.image_le _))) (act_le_iff.1 (le_trans (b := sub (Y.part (D + E) (zeros α)) ⊓
      (above v _ t ⊔ sub (s.sup fun β => Y.part (D + E) (zeros β)))) (le_inf (by grw [inf_le_left, act_sub, p]) ?_) fun x ⟨a, u⟩ => ?_))
    · grw [inf_le_right, act_sup, act_sub]
      exact sup_le_sup (act_le_iff.2 inf_le_right) (sub.mono (Lin.Map.image_le_iff.2 (Finset.sup_le fun β m =>
        Lin.Map.image_le_iff.1 ((p β).trans (le_sup (f := fun β => Y.part (D + E) (zeros β)) m)))))
    obtain ⟨y, l, q, m, rfl⟩ := Lin.Sub.mem_sup.1 u
    obtain ⟨y, ⟨l, k⟩, q', ⟨-, m'⟩, rfl⟩ := Lin.Sub.mem_sup.1 (sat.le ⟨l, Lin.Sub.mem_sup.2 ⟨_, a, _, neg_mem m, by simp⟩⟩)
    have : q' + q ∈ sub (_ ⊓ _) := (Hom.map_inf ..).ge ⟨add_mem m' m, (AddSubgroup.add_mem_cancel_left _ k).1 (add_assoc y q' q ▸ a)⟩
    rwa [add_assoc, show q' + q = 0 by simpa [z] using this, add_zero]
  have := preact_vanishingModule_eq_mul v (t := t) h i (H := E) (by simpa)
  rw [mul_one] at this
  exact this ▸ le_inf inf_le_left (act_le_iff.1 (by rwa [act_inf_preact, act_sub, i.image_frame]))

theorem IsLabel.circles {θ τ a : ℝ} (h : IsLabel T A e b c) (k : IsLabel T A f b' θ) (p : 0 ≤ r) (m : τ ∈ Set.Icc 0 1) (q : τ * θ = c) :
    above (ray T r) (std n B) 0 ⊓ productValuationModule (ray T r) _ (std n b') f θ ⊓ above (ray T 0) _ (-a) ⊔ above (ray T r) _ 0 ⊓ above (ray T 0) _ (c - a) ≤
      productValuationModule (ray T (τ * r)) _ (std n b) e ((1 - τ) * (c - a)) := by
  have v : (τ • fun _ => r) + (1 - τ) • (fun _ => 0) = fun _ : Fin 2 => τ * r := by ext; simp
  have z := mul_nonneg m.1 p
  refine _root_.sup_le (le_trans (le_inf ?_ ?_) (h.above_inf_productValuationModule_ray_le k z (s := (1 - τ) * -a) (by nlinarith [h.pos, m.1]))) ((above_concave T m v (by simp) B).trans (h.above_le z))
  · exact (inf_le_inf_right _ inf_le_left).trans (above_concave T m v (by simp) B)
  exact (inf_le_inf inf_le_right (k.above_le le_rfl)).trans (vanishingModule_deep_inf_le T m v (by nlinarith [h.pos, m.1]) ..)

theorem Built.above (h : D ∈ toric n) (r t) : Built T R D (above (deep T r) D t) := (Built.lattice r h).twist _

theorem Built.finsetSup {I : Type} {M} {U : I → K.Mod (Fin (Y.dim D))} (h : Built T R D M) (k : ∀ i, Built T R D (U i)) (s : Finset I) : Built T R D (M ⊔ s.sup U) :=
  s.cons_induction (by rwa [sup_empty, sup_bot_eq]) fun i _ _ a => by rw [sup_cons, sup_left_comm]; exact (k i).sup a

theorem IsLabel.layer {x θ τ : ℝ} {I : Type} [Fintype I] [Nonempty I] {α β : I → Fin 2 → Fin n → ℝ≥0} {κ : I → ℕ} (h : IsLabel T A e b c)
    (k : IsLabel T A f b' θ) (p : 0 ≤ r) (x0 : 0 ≤ x) (m : τ ∈ Set.Icc 0 1) (q : τ * θ = c) (xr : x * r = θ) (w0 : 0 ≤ w)
    (le : ∀ i, zeros (α i) ≤ zeros (β i)) (wide : ∀ i k, n * x ≤ deg (std n B - zeros (α i)) k) (narrow : ∀ i, deg (std n B - zeros (β i)) = w)
    (level : ∀ i, (ray T r).height (zeros (α i)) = κ i * c ∧ (ray T r).height (zeros (β i)) = κ i * c)
    (far : ∀ i j, j ≠ i → κ j = κ i → ∃ k l, β i k l + (w + b) k ≤ β j k l)
    {S} (s : Built T R (std n B) S) (lo : above (ray T r) _ θ ≤ S) (hi : S ≤ above (ray T r) _ 0) :
    let S' := above (ray T r) (std n B) 0 ⊓ productValuationModule (ray T r) _ (std n b') f θ
    ∃ D ∈ toric n, deg D = w ∧ ∃ X, Built T R D X ∧ X ∈ Set.Icc (above (ray T 0) D c) (above (ray T 0) D 0) ∧
      len X (productValuationModule (ray T 0) D (std n b) e (c - τ * (c + r * ∑ k, (w + b) k))) + len (above (ray T 0) D 0 ⊓ productValuationModule (ray T 0) D (std n b) e c) X ≤
        (len S S' + len S' S) / Fintype.card I := by
  classical
  intro S'
  have c0 := h.pos
  have lo' : above (ray T r) _ θ ≤ S' := le_inf (above_mono _ k.pos.le) (k.above_le p)
  have w₁ := (above_within ..).mono hi lo'
  have w₂ : S' ≲ S := (above_within ..).mono inf_le_left lo
  have tor (α) : std n B - zeros α ∈ toric n := sub_mem (std_toric B) zeros_toric
  have inc := sub_zeros_le (std n B)
  let U (i) := (Y.act (std n B - zeros (β i)) (std n B) 1).act (above (ray T 0) _ (-(κ i * c)))
  have U₀ (i) : U i ≤ above (ray T 0) _ (-(κ i * c)) := (act_above _ (inc _)).trans_le inf_le_right
  have Ur {α a} (d : 0 ≤ deg (std n B - zeros α)) (l : (ray T r).height (zeros α) = a) :
      (Y.act (std n B - zeros α) (std n B) 1).act (above (ray T 0) _ (-a)) ≤ above (ray T r) _ 0 :=
    (act_mono _ (above_le_ray T (tor α) d p (by simp [l]))).trans ((act_above _ (inc _)).trans_le inf_le_right)
  have UL {α a} (d l) : (Y.act (std n B - zeros α) (std n B) 1).act (above (ray T 0) _ (c - a)) ≤ above (ray T r) _ 0 ⊓ above (ray T 0) _ (c - a) :=
    le_inf ((act_mono _ (above_mono _ (by linarith))).trans (@Ur α a d l)) ((act_above _ (inc _)).trans_le inf_le_right)
  obtain ⟨i, t, same, near⟩ := exists_layer w₁ w₂ (L := fun j => above (ray T r) _ 0 ⊓ above (ray T 0) _ (c - j * c)) (U := U) (κ := κ)
    (fun _ _ l => by beta_reduce; gcongr) fun i => le_inf (Ur (narrow i ▸ w0) (level i).2) ((U₀ i).trans (above_mono _ (by push_cast; linarith)))
  extract_lets F at near
  obtain ⟨lα, lβ⟩ := level i
  set a := κ i * c
  set D := std n B - zeros (β i)
  have lower : (Y.act D _ 1).act (above (ray T 0) D (-a) ⊓ productValuationModule (ray T 0) D (std n b) e (c - a)) ≤ S' ⊔ F := by
    have l : D ≤ _ := sub_le_sub_left (le i) (std n B)
    have d : 0 ≤ deg (std n B - zeros (α i)) := fun k => le_trans (by simp; positivity) (wide i k)
    have := (twist (-a)).mono (h.runge (xr ▸ k) (tor (α i)) p x0 (wide i) (t := a + θ) (by simp [lα, xr]))
    simp only [Hom.map_inf, Hom.map_sup, twist_above, twist_vanishingModule, add_zero, neg_add_cancel_left, neg_add_eq_sub a c] at this
    replace := (le_inf this inf_le_left).trans (sup_inf_assoc_of_le _ (above_mono _ (by linarith))).le
    rw [← act_act l (inc _)]
    refine (act_mono _ (le_trans (le_inf (by grw [inf_le_left, act_above _ l, inf_le_right]) (by grw [inf_le_right, act_one_vanishingModule_le _ h.form l])) this)).trans ?_
    rw [act_sup, sup_comm]
    exact sup_le_sup (le_inf ((act_mono _ inf_le_right).trans (Ur d lα)) (by grw [inf_le_left, act_one_vanishingModule_le _ k.form (inc _)])) ((UL d lα).trans le_sup_left)
  have upper : above (ray T 0) D (-a) ⊓ (Y.act D _ 1).submodulePreimage (S' ⊔ F) ≤ productValuationModule (ray T 0) D (std n b) e (c - τ * (c + r * ∑ k, (w + b) k) - a) := by
    refine le_trans (le_inf (inf_le_left.trans (Points.above_le _)) (act_le_iff.1 ?_)) ((direct (t := (1 - τ) * (c - a)) (graded_deep T fun _ => τ * r) h.form
      (s := t.image β) (forall_mem_image.2 fun j m => by rw [map_add, narrow, Divisor.deg_std]; exact far i j (same j m).1 (same j m).2)).trans
        (inf_le_inf_left _ (preact_mono _ (above_le_above T (by rw [map_add, narrow, Divisor.deg_std]; exact add_nonneg w0 h.nonneg) ?_))))
    · have : F ≤ above (ray T 0) _ (-a) := _root_.sup_le (inf_le_right.trans (above_mono _ (by linarith))) (Finset.sup_le fun j m => by simpa only [(same j m).2] using U₀ j)
      grw [act_inf_preact, show Lin.Map.act _ _ ≤ _ from U₀ i, ← inf_sup_assoc_of_le _ this, inf_comm, ← sup_assoc, sup_image]
      exact sup_le_sup (h.circles k p m q) (Finset.sup_le fun j m => (act_above _ (inc _)).trans_le
        (inf_le_left.trans (sub.mono (le_sup (f := fun j => Y.part (std n B) (zeros (β j))) m))))
    rw [map_add deg, narrow, Divisor.deg_std, ← sum_mul, sub_zero, max_eq_left (mul_nonneg m.1 p)]
    simp only [map_add, map_sub, height_std, ← lβ, height_zeros]; linarith
  set X := above (ray T 0) D (-a) ⊓ (Y.act D _ 1).submodulePreimage (S ⊔ F)
  have bx : above (ray T 0) D (c - a) ≤ X := le_inf (above_mono _ (by linarith)) (act_le_iff.1 ((UL (narrow i ▸ w0) lβ).trans (le_sup_of_le_right le_sup_left)))
  have w₃ := (above_within (ray T 0) D (-a) _).mono (inf_le_left (b := productValuationModule (ray T 0) D (std n b) e (c - a))) bx
  have w₄ (t) : X ≲ _ := (above_within (ray T 0) D (-a) t).mono inf_le_left (h.above_le le_rfl)
  refine ⟨D, tor _, narrow i, twist a X, .twist _ ?_, ⟨by simpa using (twist a).mono bx, twist_le_iff.2 (inf_le_left.trans (by simp))⟩, le_trans (add_le_add ?_ ?_) near⟩
  · have := (Built.above (tor (β i)) (fun _ => 0) (-a)).inf ((s.sup (B := F) (((Built.above (std_toric B) ..).inf (.above (std_toric B) ..)).finsetSup
      (fun j => (Built.above (tor _) ..).act (std_toric B) (.inl rfl) (.one (inc _))) t)).restrict (tor _) (inc _))
    rwa [← inf_assoc, inf_eq_left.2 (Points.above_le _)] at this
  · have v : (Y.act D (std n B) 1).act X ≲ S' ⊔ F := (act_le_iff.2 inf_le_right).trans_within (w₁.sup_sup .rfl)
    rw [len_twist_left _ _ _ (w₄ _), twist_vanishingModule, neg_add_eq_sub, ← act_inf_preact, FilledFibreForms.len_act_eq _ _ _ v, ← ValuedField.len_inf X (Lin.Map.submodulePreimage ..)]
    exact len_mono_right _ ((inf_le_inf_right _ inf_le_left).trans upper) (.inf .rfl ((act_le_iff.1 le_rfl).trans_within (v.submodulePreimage_mono _)))
  have := len_twist a _ _ w₃
  rw [Hom.map_inf, twist_above, twist_vanishingModule, add_neg_cancel, add_sub_cancel] at this
  rw [this, show X = _ from inf_comm (above (ray T 0) D (-a)) _, len_inf_of_le inf_le_left, ← FilledFibreForms.len_act_eq _ _ _ (lower.trans_within (w₂.sup_sup .rfl))]
  exact len_mono_left (le_inf (act_mono _ inf_le_left) lower) _ (inf_le_right.trans_within (w₂.sup_sup .rfl))

end SteinbergForms.Cover.Points
