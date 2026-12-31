import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.SharpLaw.Siegel

noncomputable section

namespace FormsAsCovers.Blur.Thick.Ladder
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Volume Filter Topology MulOpposite
open Grand.Variety hiding Term
open Submodule (span subset_span span_le)
open scoped Pointwise

variable {K F Φ E : Type} [OpField K] [OpField F] [OpField Φ] [Consts K F] {Λ η c : ℝ}

section
variable [OpField E] {y x : F →ₒ Φ} {y' x' : F →ₒ E}

variable (y x y' x') in
def polys : AddSubgroup (Φ × E) where
  carrier := {r | ∃ (ι : Type) (_ : Fintype ι) (a b : ι → F), (∑ i, y (a i) * x (b i), ∑ i, y' (a i) * x' (b i)) = r}
  zero_mem' := ⟨Empty, inferInstance, 0, 0, by simp⟩
  add_mem' := by rintro _ _ ⟨ι, _, a, b, rfl⟩ ⟨κ, _, c, d, rfl⟩; exact ⟨ι ⊕ κ, inferInstance, Sum.elim a c, Sum.elim b d, by simp⟩
  neg_mem' := by rintro _ ⟨ι, _, a, b, rfl⟩; exact ⟨ι, ‹_›, -a, b, by simp⟩

theorem mem_polys (a b : F) : (y a * x b, y' a * x' b) ∈ polys y x y' x' := ⟨Unit, inferInstance, fun _ => a, fun _ => b, by simp⟩

variable (K) in
theorem exists_fresh_units (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] {α : Type} [MulAction 𝔖 α] [Nominal α] (z : α) :
    ∃ e : ι → ι → K, (∀ i j k l, e i j * e k l = if j = k then e i l else 0) ∧ ∀ i j, 0 < ‖e i j‖ ∧ e i j ⫫ z := by
  obtain ⟨e, m, -, n⟩ := exists_matrix_units (R := K) ι
  obtain ⟨g, a⟩ := exists_apart_copy e z
  exact ⟨g • e, fun i j k l => by simp [← smul_mul', m], fun i j => ⟨by simp [n, Fintype.card_pos], (a.apply i).apply j⟩⟩

theorem apart_const {e : K} {z : Φ} (h : e ⫫ z) (x : F →ₒ Φ) : z ⫫ x (emb K F e) := (h.of fun g e => by rw [← map_smul, ← map_smul, e]).symm

variable (same : ∀ c, y (emb K F c) = x (emb K F c)) (same' : ∀ c, y' (emb K F c) = x' (emb K F c)) (spec : ∀ a b, ‖y' a * x' b‖ ≤ ‖y a * x b‖)
include same same' spec

theorem norm_le_of_mem {r} (m : r ∈ polys y x y' x') : ‖r.2‖ ≤ ‖r.1‖ := by
  classical
  obtain ⟨ι, _, a, b, eq⟩ := m
  obtain _ | ne := isEmpty_or_nonempty ι
  · simp [← eq]
  obtain ⟨e, mul, h⟩ := exists_fresh_units K ι (b, r.1, r.2)
  obtain ⟨o⟩ := ne
  obtain ⟨pos, off⟩ := h o o
  subst eq; simp only [apart_prod] at off
  have key {Φ : Type} [OpField Φ] {y x : F →ₒ Φ} (same : ∀ c, y (emb K F c) = x (emb K F c)) (ap : e o o ⫫ ∑ i, y (a i) * x (b i)) :
      ‖y (∑ i, a i * emb K F (e o i)) * x (∑ i, emb K F (e i o) * b i)‖ = ‖∑ i, y (a i) * x (b i)‖ * ‖e o o‖ := by
    rw [← (emb K F).rank_map, ← x.rank_map, ← (OpField.tensor (apart_const ap x)).2, map_sum, map_sum, Finset.sum_mul_sum, Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    have this (j) : y (a i * emb K F (e o i)) * x (emb K F (e j o) * b j) = y (a i) * x (emb K F (e o i * e j o) * b j) := by simp only [map_mul, same, mul_assoc]
    rw [Fintype.sum_eq_single i fun j n => by rw [this, mul]; simp [n.symm], this, mul, mul_assoc, ← map_mul]
    simp only [ite_true]; rw [← (OpField.tensor (apart_const (off.1.symm.apply i).symm (.id F))).1.symm.symm.trans (rfl : _ = emb K F _ * b i)]; rfl
  exact le_of_mul_le_mul_right ((key same' off.2.2).ge.trans ((spec ..).trans (key same off.2.1).le)) pos

theorem exists_dvd_of_mem {ι : Type} [Fintype ι] {r : ι → Φ × E} (m : ∀ i, r i ∈ polys y x y' x') {w} (h : ∀ i, w ∣ (r i).1) : ∃ w', ‖w'‖ ≤ ‖w‖ ∧ ∀ i, w' ∣ (r i).2 := by
  classical
  obtain _ | ne := isEmpty_or_nonempty ι
  · exact ⟨0, by simp⟩
  obtain ⟨w', mem, dvd⟩ : ∃ w ∈ span Eᵐᵒᵖ (.range (r · |>.2)), ∀ i ∈ Finset.univ, w ∣ (r i).2 := by
    let _ : Consts K E := ⟨x'.comp (emb K F)⟩
    induction (Finset.univ : Finset ι) using Finset.cons_induction with
    | empty => exact ⟨0, by simp⟩
    | cons i s _ ih =>
      obtain ⟨w, m, h⟩ := ih
      obtain ⟨z, -, e, -⟩ := exists_lattice (K := K) (r i).2 w
      obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, k⟩ := Submodule.mem_sup.1 (e.le (dvd_refl z))
      exact ⟨z, k ▸ add_mem (Submodule.smul_mem _ (op a) (subset_span ⟨i, rfl⟩)) (Submodule.smul_mem _ (op b) m), (Finset.forall_mem_cons ..).2
        ⟨e.ge (Submodule.mem_sup_left (dvd_refl _)), fun j m => e.ge (Submodule.mem_sup_right (h j m))⟩⟩
  obtain ⟨u, eq⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 mem
  obtain ⟨e, mul, k⟩ := exists_fresh_units K ι (w, w', (r · |>.1), (u · |>.unop))
  obtain ⟨o⟩ := ne
  simp only [apart_prod] at k
  have le := norm_le_of_mem same same' spec (sum_mem (t := .univ) (f := fun i => ((r i).1 * x (emb K F (e o i)), (r i).2 * x' (emb K F (e o i)))) fun i _ =>
    let ⟨κ, _, a, b, h⟩ := m i; ⟨κ, ‹_›, a, (b · * emb K F (e o i)), by simp [← h, Finset.sum_mul, mul_assoc]⟩)
  simp only [Prod.fst_sum, Prod.snd_sum] at le
  have a : w' * x' (emb K F (e o o)) = (∑ i, (r i).2 * x' (emb K F (e o i))) * ∑ i, x' (emb K F (e i o)) * (u i).unop := by
    rw [← eq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_assoc, ← mul_assoc (x' _), ← map_mul, mul]
    rw [Fintype.sum_eq_single i fun j n => by simp [n.symm]]
    simp only [ite_true]; rw [← (OpField.tensor (apart_const ((k o o).2.2.2.2.symm.apply i).symm x')).1]; exact mul_assoc ..
  obtain ⟨z, b⟩ : w * x (emb K F (e o o)) ∣ ∑ i, (r i).1 * x (emb K F (e o i)) := Finset.dvd_sum fun i _ => by
    rw [show e o i = e o o * e o i by simp [mul], map_mul, map_mul, ← mul_assoc, (OpField.tensor (apart_const (k o o).2.1 x)).1,
      (OpField.tensor (apart_const ((k o o).2.2.2.1.symm.apply i).symm x)).1]
    exact (mul_dvd_mul_left _ (h i)).mul_right _
  have := (congrArg norm a).trans_le ((rank_mul_le_left ..).trans (le.trans ((congrArg norm b).trans_le (rank_mul_le_left ..))))
  rw [(OpField.tensor (apart_const (k o o).2.1 x)).2, (OpField.tensor (apart_const (k o o).2.2.1 x')).2] at this
  simp only [OpHom.rank_map] at this
  exact ⟨w', le_of_mul_le_mul_right this (k o o).1, fun i => dvd i (by simp)⟩

end

variable [Consts K Φ] [Consts F Φ] [Serves K F] {y : F →ₒ Φ} (sq : True.IsSquare K y)
include sq

theorem exists_constants (A : Finset F) {Y : Submodule Fᵐᵒᵖ Φ} {r} (h : Rk (span Fᵐᵒᵖ (y '' A)) Y < r) :
    ∃ B : Finset F, sp K B ≤ sp K A ∧ Rk (sp K B) ⊥ ≤ r ∧ ∀ a ∈ A, y a ∈ span Fᵐᵒᵖ (y '' B) ⊔ Y := by
  induction A using Finset.induction generalizing r with
  | empty => exact ⟨∅, by simp [sp]⟩
  | insert a A _ ih =>
    have : Rk (Fᵐᵒᵖ ∙ y a) (span Fᵐᵒᵖ (y '' A) ⊔ Y) + Rk (span Fᵐᵒᵖ (y '' A)) Y < r := by
      rwa [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm, Rk.sup_left, add_comm] at h
    obtain ⟨s, -, l, l'⟩ := ENNReal.lt_iff_exists_real_btwn.1 (lt_tsub_iff_right.2 this)
    obtain ⟨B, sub, rank, all⟩ := ih (lt_tsub_comm.1 l')
    obtain ⟨α, small, mem⟩ := exists_of_Rk_lt l
    obtain ⟨c, le, u, e⟩ := exists_isUnit_add K (1 - α)
    have mono : span Fᵐᵒᵖ (y '' B) ⊔ Y ≤ span Fᵐᵒᵖ (y '' ↑(insert (a * emb K F c) B)) ⊔ Y := sup_le_sup_right (Submodule.span_mono (Set.image_mono (by simp))) _
    refine ⟨insert (a * emb K F c) B, finsetSpan_le.2 (Finset.forall_mem_insert .. |>.2 ⟨Submodule.smul_mem _ (op c) (subset_span (by simp)),
      finsetSpan_le.1 (sub.trans (finsetSpan_mono (by simp)))⟩), ?_, Finset.forall_mem_insert .. |>.2 ⟨?_, fun a m => mono (all a m)⟩⟩
    · obtain ⟨v, k⟩ := OpField.regular c
      have := norm_sub_norm_le 1 α
      rw [norm_one] at this
      grw [sp, Finset.coe_insert, Submodule.span_insert, Rk.sup_le_add, rank, Rk_span_le_norm (a := v * c) (by simp [-map_mul, mul_assoc a, ← map_mul, ← mul_assoc c, k]),
        rank_mul_le_right, show ‖c‖ ≤ s by linarith, add_tsub_cancel_of_le (l'.le.trans tsub_le_self)]
    rw [← Submodule.smul_mem_iff_of_isUnit _ u.isUnit.op, e, op_add, add_smul, op_sub, sub_smul, op_one, one_smul]
    exact add_mem (mono (sup_le (span_le.2 (Set.image_subset_iff.2 all)) le_sup_right mem))
      (Submodule.mem_sup_left (subset_span ⟨a * emb K F c, by simp, by simp [sq.y_emb, sq.x_emb]⟩))

theorem exists_equation {ι : Type} [Fintype ι] {a b : ι → F} {N A : Finset F} (sub : ∀ i, a i ∈ N) (one : 1 ∈ N) (off : ∀ s ∈ A, ∀ i, s ⫫ b i) (Λ0 : 0 < Λ) (c1 : 1 ≤ c)
    (full : 1 - η ≤ ‖∑ i, y (a i) * emb F Φ (b i)‖) (many : 1 - η ≤ tail K Λ A) (few : (c + 1) * tail K (Λ * c) (N * A) < 1 + η) :
    ∃ e : Equation F, Set.range e.a = A ∧ Strong K e η (3 * η) ∧ ∀ {E : Type} [VField E] (y' x' : F →ₒ E), (∀ c, y' (emb K F c) = x' (emb K F c)) →
      (∀ a b, ‖y' a * x' b‖ ≤ ‖y a * emb F Φ b‖) → (∀ a, 0 ≤ v (y' a) ∧ 0 ≤ v (x' a)) → ∀ {θ θ'}, θ' < θ →
        Dense.Thin θ' (rks θ (∑ i, y' (a i) * x' (b i)) + 3 * η) (.range fun i => y' (e.a i) - ∑ j, y' (e.b j) * x' (e.m j i)) := by
  set f := ∑ i, y (a i) * emb F Φ (b i) with hf
  have mul {E : Type} [OpField E] (y x : F →ₒ E) {s} (m : s ∈ A) : (∑ i, y (a i) * x (b i)) * y s = ∑ i, y (a i * s) * x (b i) :=
    (Finset.sum_mul ..).trans (Finset.sum_congr rfl fun i _ => by
      rw [map_mul, mul_assoc, mul_assoc, (OpField.tensor (((off s m i).of (y := y s) fun g e => by rw [← map_smul, e]).symm.of (y := x (b i)) fun g e => by rw [← map_smul, e])).1])
  obtain ⟨w, r, r0, rank, lt⟩ := exists_of_excess_lt (K := F) (Λ := Λ) (S := y '' A) (T := {f} * y '' A) (c := 3 * η) <| by
    have h : excess F (Λ * c) ({f} * y '' A ∪ y '' A) ∅ ≤ tail K (Λ * c) (N * A) := by
      refine le_trans (excess_le_of_span ?_ (by simp)) (excess_image_le (emb K F).toRingHom y.toRingHom (fun _ => (sq.y_emb _).trans (sq.x_emb _).symm) ..)
      rintro _ (⟨_, rfl, _, ⟨s, m, rfl⟩, rfl⟩ | ⟨s, m, rfl⟩)
      · exact Set.mem_of_eq_of_mem (mul y _ m) (sum_mem fun i _ => Submodule.smul_mem _ (op (b i)) (subset_span ⟨_, Finset.mul_mem_mul (sub i) m, rfl⟩))
      · exact subset_span ⟨s, Finset.subset_mul_right _ one m, rfl⟩
    nlinarith [excess_add_le (K := F) Λ0 (one_pos.trans_le c1) (y '' A) ({f} * y '' A), excess_le_mul (K := F) (Λ := Λ) (S := {f} * y '' A) (T := ∅) c1,
      excess_le_smul (K := F) (Λ := Λ) f (y '' A), many.trans (sq.le _ A.finite_toSet Λ Λ0)]
  have w0 := norm_nonneg w
  obtain ⟨B, inside, small, all⟩ := exists_constants sq A (rank.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 (mul_lt_mul_of_pos_left (show r < 3 * η by linarith) Λ0)))
  have ex (s : A) : ∃ (m : B → Fᵐᵒᵖ) (g : A → Fᵐᵒᵖ), w ∣ y s - ∑ j : B, y j * emb F Φ (m j).unop - ∑ k : A, f * y k * emb F Φ (g k).unop := by
    obtain ⟨p, m, _, k', e⟩ := Submodule.mem_sup.1 (all s s.2)
    obtain ⟨q, k, z, d, rfl⟩ := Submodule.mem_sup.1 k'
    rw [Set.singleton_mul, Set.image_image] at k
    rw [Set.image_eq_range, Submodule.mem_span_range_iff_exists_fun] at m k
    obtain ⟨m, rfl⟩ := m; obtain ⟨g, rfl⟩ := k
    exact ⟨m, g, by rw [← e, sub_sub, ← add_assoc]; exact (add_sub_cancel_left _ z).symm ▸ d⟩
  choose m g dvd using ex
  refine ⟨⟨A, B, (↑), (↑), fun j i => (m i j).unop⟩, by simp, by simpa [Strong, Set.subset_def] using! ⟨finsetSpan_le.1 inside, Λ, Λ0, sub_le_iff_le_add.1 many, small⟩, fun {E} _ y' x' same spec int θ θ' l => ?_⟩
  obtain ⟨w', nw, dvd⟩ := exists_dvd_of_mem (fun _ => (sq.y_emb _).trans (sq.x_emb _).symm) same spec (w := w)
    (fun s : A => sub_mem (sub_mem (mem_polys s.1 1) (sum_mem (t := .univ) fun (j : B) _ => mem_polys j.1 (m s j).unop))
      (sum_mem (t := .univ) fun (k : A) _ => sum_mem (t := .univ) fun i _ => mem_polys (a i * k) (b i * (g s k).unop))) fun s => by
    have := dvd s
    simp only [hf, mul _ _ (Subtype.prop _)] at this
    simpa only [Prod.fst_sub, Prod.fst_sum, map_one, mul_one, Finset.sum_mul, map_mul, mul_assoc] using this
  obtain ⟨e, ne, h⟩ := Dense.thin_single l (∑ i, y' (a i) * x' (b i))
  obtain ⟨u, low⟩ := h _ rfl
  obtain ⟨z, p, q, nz⟩ := exists_gcd e w'
  refine ⟨z, by linarith, Set.forall_mem_range.2 fun s => ?_⟩
  obtain ⟨t, k⟩ := dvd s
  let G : 𝒪 E := ∑ k : A, .mk _ (int k).1 * .mk _ (int (g s k).unop).2
  refine ⟨e * u * G + w' * t, le_of_eq_of_le (congrArg _ ?_) ((rks_mul_int_le G.v_nonneg ..).trans low)⟩
  have : (∑ i, y' (a i) * x' (b i)) * G = ∑ k : A, ∑ i, y' (a i * k) * x' (b i * (g s k).unop) := by
    rw [show (G : E) = _ from map_sum (𝒪.incl E) _ _, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => (mul_assoc _ (y' k) (x' _)).symm.trans (by rw [mul _ _ k.2]; simp only [Finset.sum_mul, map_mul, mul_assoc])
  simp only [mul_add, ← mul_assoc, p, q]
  rw [← k, sub_mul, this]; simp only [Prod.snd_sub, Prod.snd_sum, map_one, mul_one]; abel

end FormsAsCovers.Blur.Thick.Ladder
