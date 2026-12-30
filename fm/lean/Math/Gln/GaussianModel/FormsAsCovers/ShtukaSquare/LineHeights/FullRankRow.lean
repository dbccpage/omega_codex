import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SmallSystems

namespace FormsAsCovers.Blur.Lines
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Variety Grand.Volume Finset
open QuaternionForms

section
variable {K F K' F' : Type} [OpField K] [OpField F] [Consts K F] [OpField K'] [OpField F'] [Consts K' F'] {q σ y : F} {N : Set F} {m : ℝ}
local notation "ι" => emb K F

variable (K) in
def Spreads (q : F) (N : Set F) (m : ℝ) : Prop := ∃ (r : ℕ) (E : Fin (r + 1) → Fin (r + 1) → K), (∀ i j k l, E i j * E k l = if j = k then E i l else 0) ∧
  ∑ i, E i i = 1 ∧ ‖E 0 0‖ ≤ m ∧ emb K F (E 0 0) * q = q ∧ ∀ j, emb K F (E j 0) * q ∈ N

theorem Spreads.map {Φ : Type} [FunLike Φ F F'] [MulHomClass Φ F F'] (c : K →+* K') (f : Φ) (e : ∀ a, f (ι a) = emb K' F' (c a)) : Spreads K q N m → Spreads K' (f q) (f '' N) m
  | ⟨r, E, mul, sum, rank, fix, mem⟩ => ⟨r, fun i j => c (E i j), by simp [← map_mul, mul, apply_ite c], by rw [← map_sum, sum, map_one], (norm_hom c _).trans_le rank,
    by rw [← e, ← map_mul, fix], fun j => ⟨_, mem j, by rw [map_mul, e]⟩⟩

theorem Spreads.exists_near (h : Spreads K q N m) (unit : IsUnit σ) {S : Submodule Kᵐᵒᵖ F} (sub : ∀ s ∈ N, σ * s ∈ S ⊔ ideal K y) :
    ∃ p ∈ S, ∃ u, IsUnit u ∧ ‖p + u * q‖ ≤ ‖y‖ * m := by
  obtain ⟨r, E, mul, sum, rank, fix, mem⟩ := h
  have (j : Fin (r + 1)) : ∃ x ∈ S, ∃ w, x + y * w = σ * (ι (E j 0) * q) := by
    obtain ⟨x, i, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 (sub _ (mem j)); exact ⟨x, i, w, e⟩
  choose x span w eq using this
  obtain ⟨g, a⟩ := exists_apart_copy E ((q, y), E, w)
  simp only [apart_prod] at a
  have off {s : F} (h : g • E ⫫ s) (i j) : ι (g • E i j) ⫫ s := (ι).apart ((h.apply i).apply j)
  have comm (i j k l) : Commute (ι (g • E i j)) (ι (E k l)) := (off ((ι).apart ((a.2.1.symm.apply k).apply l)).symm i j).commute
  have old (i j k l) : ι (E i j) * ι (E k l) = if j = k then ι (E i l) else 0 := by rw [← map_mul, mul]; split_ifs <;> simp
  have new (i j k l) : ι (g • E i j) * ι (g • E k l) = if j = k then ι (g • E i l) else 0 := by rw [← map_mul, ← smul_mul', mul]; split_ifs <;> simp
  let swap := ∑ i, ∑ j, ι (E i j) * ι (g • E j i)
  have step (k l i j) : swap * (ι (E k l) * ι (g • E i j)) = ι (E i l) * ι (g • E k j) := by
    simp only [swap, sum_mul, (comm ..).mul_mul_mul_comm, old, new, ite_mul, mul_ite, zero_mul, mul_zero, sum_ite_irrel, sum_const_zero, Fintype.sum_ite_eq']
  have one : ∑ i, ι (g • E i i) = 1 := by rw [← map_sum, ← smul_sum, sum, smul_one, map_one]
  have square : swap * swap = 1 := by
    change swap * ∑ i, ∑ j, _ = 1
    simp only [mul_sum, step]; simp only [← sum_mul, ← map_sum (ι) (fun i => E i i), sum, map_one, one_mul, one]
  have move : swap * q = ∑ j, ι (E j 0) * q * ι (g • E 0 j) := by
    rw [show swap * q = swap * (ι (E 0 0) * ∑ i, ι (g • E i i)) * q by rw [one, mul_one, mul_assoc, fix]]
    simp only [mul_sum, step]; simp only [sum_mul, mul_assoc, (off a.1.1 ..).commute.eq]
  refine ⟨-∑ j, x j * ι (g • E 0 j), neg_mem (sum_mem fun j _ => S.smul_mem (.op (g • E 0 j)) (span j)), σ * swap, unit.mul ⟨⟨_, _, square, square⟩, rfl⟩, ?_⟩
  rw [show -∑ j, x j * ι (g • E 0 j) + σ * swap * q = y * ι (g • E 0 0) * ∑ j, w j * ι (g • E 0 j) by
    rw [mul_assoc σ, move, neg_add_eq_iff_eq_add, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_assoc σ, ← eq, add_mul, mul_assoc y, mul_assoc y, (off (a.2.2.symm.apply j).symm 0 0).commute.left_comm, new]; rfl]
  grw [rank_mul_le_left, (off a.1.2 0 0).symm.rank_mul, OpHom.rank_map, rank_smul, rank]
end

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] (k : SubField Ω) [Exact k]
local notation "𝕂" => Op k.lin
local notation "ι" => emb (Op k.lin) (Op Ω)

theorem exists_projection_graph_le_ker (q : Op Ω) : ∃ u f, IsUnit u ∧ f * f = f ∧ ‖f‖ ≤ ‖q‖ ∧ ι f * (u * q) = u * q ∧ ∀ h : Lower.Cost k, h (u * q).graph ≤ h q.ker := by
  obtain ⟨c, small, u, sum⟩ := exists_isUnit_add (K := 𝕂) q
  obtain ⟨w, reg⟩ := OpField.regular c
  have idem : w * c * (w * c) = w * c := by rw [mul_assoc, ← mul_assoc c, reg]
  have big := norm_add_le q (ι c)
  rw [← sum, isUnit_iff_rank.1 u.isUnit, OpHom.rank_map] at big
  have val {x y : Unit → Ω.M} (a : y ∈ (ι c).ker) (b : x - y ∈ q.ker) : (u⁻¹.1 * q) (x ()) = y () := by
    have : q (x ()) = u.1 (y ()) := by
      rw [sum]; change _ = q _ + ι c _
      rw [Op.mem_ker.1 a, add_zero, ← sub_eq_zero, ← map_sub]; exact Op.mem_ker.1 b
    exact (congrArg u⁻¹.1 this).trans (DFunLike.congr_fun u.inv_mul _)
  have bot : (ι c).ker ⊓ q.ker = ⊥ := bot_unique fun y m => by
    simpa [funext_iff, eq_comm, Unique.forall_iff] using val (x := 0) m.1 (sub_mem (zero_mem _) m.2)
  have top : (ι c).ker ⊔ q.ker = ⊤ := eq_of_le_of_rk_le le_top <| by
    have := rk_sup_add_inf (ι c).ker q.ker
    simp [bot] at this ⊢; linarith
  have split (x : Unit → Ω.M) : (fun _ => (u⁻¹.1 * q) (x ())) ∈ (ι c).ker ∧ x - (fun _ => (u⁻¹.1 * q) (x ())) ∈ q.ker := by
    obtain ⟨y, a, b⟩ := Lin.Sub.mem_sup_iff_sub.1 (top.ge (Lin.Sub.mem_top (x := x)))
    rw [val a b]; exact ⟨a, b⟩
  have zero : ι c * (u⁻¹.1 * q) = 0 := Op.ext fun x => Op.mem_ker.1 (split fun _ => x).1
  refine ⟨u⁻¹.1, 1 - w * c, u⁻¹.isUnit, IsIdempotentElem.one_sub idem, by rw [rank_one_sub idem, rank_quasi_mul reg]; linarith,
    by rw [map_sub, map_one, map_mul, sub_mul, mul_assoc (ι w), zero]; simp, fun h => ?_⟩
  rw [show (u⁻¹.1 * q).graph = (ι c).ker.comap .snd ⊓ q.ker.comap (.fst - .snd) from Lin.Sub.rel_ext fun x y => Op.rel_graph.trans <|
    .trans (b := y ∈ (ι c).ker ∧ x - y ∈ q.ker) ⟨fun e => by simpa only [e] using split x, fun m => val m.1 m.2⟩ (by simp [Lin.Sub.Rel])]
  grw [h.inf_le, h.comap_le, h.comap_le, h.const (A := (ι c).ker) (k.comap ((const_iff k).2 ⟨c, rfl⟩)), zero_add]

theorem exists_row (H : Count.Sizes k) {q : Op Ω} (p : 0 < ‖q‖) :
    ∃ u X A, IsUnit u ∧ Rep k X A ∧ 1 ∈ A ∧ Spreads 𝕂 (u * q) A (2 * ‖q‖) ∧ H.tilt X 1 * ‖q‖ ≤ ∑ h ∈ H, tiltHt 1 (h.emb q.ker) := by
  classical
  obtain ⟨u, f, unit, idem, thin, fix, cost⟩ := exists_projection_graph_le_ker k q
  have z : 0 ≤ 1 / ‖q‖ - 1 := sub_nonneg.2 (one_le_one_div p (Laurent.rank_le_one q))
  obtain ⟨r, lo, hi⟩ : ∃ r : ℕ, (r + 1) * ‖q‖ ≤ 1 ∧ 1 ≤ (r + 2) * ‖q‖ := ⟨⌊1 / ‖q‖ - 1⌋₊, (le_div_iff₀ p).1 (by linarith [Nat.floor_le z]),
    (div_le_iff₀ p).1 (by linarith [Nat.lt_floor_add_one (1 / ‖q‖ - 1)])⟩
  obtain ⟨E, mul, sum, rank⟩ := exists_matrix_units 𝕂 (Fin (r + 1))
  simp only [Fintype.card_fin, Nat.cast_succ, inv_eq_one_div] at rank
  obtain ⟨e, i, sub, -, same⟩ := exists_part_rank (f := E 0 0) (x := f) (by simp [mul]) (thin.trans (by rwa [rank, le_div_iff₀' r.cast_add_one_pos]))
  obtain ⟨w, inv, conj⟩ := exists_conjugate i idem same
  choose a eq using fun j => ofMap_surjective (ι (E j 0 * w) * (u * q))
  obtain ⟨X, span⟩ := Lower.exists_spans (Exact.rich k) fun b : Option _ => b.elim 1 a
  refine ⟨ι w * u, X, _, (inv.map _).mul unit, .of_spans span, by simp only [mem_image]; exact ⟨none, by simp⟩, ⟨r, E, mul, sum, ?_, ?_, fun j => ?_⟩, ?_⟩
  · rw [rank, div_le_iff₀ r.cast_add_one_pos]; linarith [mul_nonneg r.cast_nonneg p.le]
  · rw [mul_assoc, ← fix, ← mul_assoc (ι w), ← mul_assoc (ι (E 0 0)), ← map_mul, ← map_mul, ← conj, ← mul_assoc (E 0 0), sub]
  · simp only [mem_coe, mem_image]; exact ⟨some j, mem_univ _, (eq j).trans (by simp only [map_mul, mul_assoc])⟩
  have each (j) : Lower.sumCost H 1 (a j).graph ≤ Lower.sumCost H 1 q.ker := by
    rw [← graph_ofMap, eq, Op.graph_mul]
    grw [Lower.Cost.relComp_le, Lower.Cost.const _ ((const_iff k).2 ⟨_, rfl⟩), zero_add, cost]
  have def' {β : Type} [Finite β] (A : Ω.Sub β) : ∑ h ∈ H, tiltHt 1 (h.emb A) = Lower.sumCost H 1 A := by simp [Lower.sumCost]
  grw [tilt_le_of_spans span (o := none) isUnit_one zero_le_one]
  simp only [def', Fintype.sum_option, Option.elim]
  grw [Lower.Cost.const _ (Class.HasMap.one (P := k.toClass)), sum_le_card_nsmul _ _ _ fun j _ => each j]
  simp only [card_fin, nsmul_eq_mul, Nat.cast_succ]
  linarith [mul_le_mul_of_nonneg_right lo ((Lower.sumCost H 1).nonneg q.ker)]

end FormsAsCovers.Blur.Lines
