import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Uniqueness
import Gln.GaussianModel.FormsAsCovers.HallTheorem.RankRings

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety MulOpposite
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

variable {K F ι : Type} [OpField K] [OpField F] [Consts K F] {E : Fin 2 → Fin 2 → F} {V J : Submodule Kᵐᵒᵖ F} {u : ι → F} {m : F} {η ε : ℝ}

def reach (u : ι → F) (V : Submodule Kᵐᵒᵖ F) : Submodule Kᵐᵒᵖ F := ⨆ j, V.map (lmul K (u j))

theorem mul_mem_reach {ξ} (h : ξ ∈ V) (u : ι → F) (j) : u j * ξ ∈ reach u V := Submodule.mem_iSup_of_mem j ⟨ξ, h, rfl⟩

theorem Rk_triangular [DecidableEq ι] {u' U : ι → F} (h : Hall.IsUnits E) (v : ∀ i j, ∀ ξ ∈ V, E i j * ξ ∈ V) (kept : ∀ i j, ∀ ξ ∈ J, E i j * ξ ∈ J)
    (cu : ∀ l i j, Commute (u l) (E i j)) (cu' : ∀ l i j, Commute (u' l) (E i j)) (cm : ∀ i j, Commute m (E i j)) (l : ι) {S : Set ι} (out : l ∉ S)
    (eq : ∀ j, U j = u' j * E 0 0 + u j * E 1 1 + if j = l then m * E 0 1 else 0) :
    Rk (reach u V) J + Rk (reach u' V ⊔ (V ⊓ ((⨆ j ∈ S, V.map (lmul K (u j))) ⊔ J).comap (lmul K (u l))).map (lmul K m)) J ≤ 2 * Rk (reach U V) J := by
  have half {X X' : Submodule Kᵐᵒᵖ F} (i) (l : ∀ k, X ≤ X'.comap (lmul K (E i k))) : Rk X J ≤ 2 * Rk X' J := by
    have : X ≤ reach (E · i) X' := fun ξ m => by
      rw [← one_mul ξ, ← h.sum, Finset.sum_mul]; exact sum_mem fun k _ => by simpa [h.mul'] using mul_mem_reach (V := X') (ξ := E i k * ξ) (l k m) (E · i) k
    have each (k) : Rk (X'.map (lmul K (E k i))) J ≤ Rk X' J := by rw [Rk.map_left]; exact Rk.anti_right fun ξ => kept k i ξ
    grw [Rk.mono_left this, reach, Rk.iSup_le_sum, Fin.sum_univ_two, each, each, two_mul]
  generalize e : reach U V ⊔ J = W
  have mem (j : ι) (i k : Fin 2) {ξ : F} (x : ξ ∈ V) : U j * (E i k * ξ) ∈ W := by rw [← e]; exact Submodule.mem_sup_left (mul_mem_reach (v i k ξ x) U j)
  have top (j : ι) (k : Fin 2) {ξ : F} (x : ξ ∈ V) : E 0 k * (u' j * ξ) ∈ W := by
    rw [← (cu' j 0 k).left_comm]; simpa [eq, add_mul, mul_assoc, h.mul'] using mem j 0 k x
  have low (j : ι) (k : Fin 2) {ξ : F} (x : ξ ∈ V) : E 1 k * (u j * ξ) + (if j = l then E 0 k * (m * ξ) else 0) ∈ W := by
    rw [← (cu j 1 k).left_comm, ← (cm 0 k).left_comm]; simpa [eq, add_mul, mul_assoc, h.mul'] using mem j 1 k x
  have le : J ≤ W := e ▸ le_sup_right
  conv_rhs => rw [← Rk.sup_self, e]
  rw [← Rk.map_add_comap (f := lmul K (E 1 1)) (Y := J) (Y' := J) (kept 1 1) W, mul_add]
  refine add_le_add (half 1 fun k => iSup_le fun j => Submodule.map_le_iff_le_comap.2 fun ξ x => ?_) (half 0 fun k ξ x => ?_)
  · simp only [Submodule.mem_comap, Submodule.mem_map, lmul_apply]; exact ⟨_, low j k x, by simp [mul_add, h.mul']⟩
  refine Submodule.mem_inf.2 ⟨?_, by simp [h.mul']⟩
  refine sup_le (c := W.comap (lmul K (E 0 k))) (iSup_le fun j => Submodule.map_le_iff_le_comap.2 fun ξ x => by simpa using top j k x)
    (Submodule.map_le_iff_le_comap.2 fun ξ x => ?_) x
  have := sup_le (c := W.comap (lmul K (E 1 k))) (iSup₂_le fun j (s : j ∈ S) => Submodule.map_le_iff_le_comap.2 fun ξ x => by
    simpa [ne_of_mem_of_not_mem s out] using low j k x) (fun _ x => le (kept 1 k _ x)) x.2
  simpa using sub_mem (low l k x.1) this

theorem Rk_corner [DecidableEq ι] (h : Hall.IsUnits E) (v : ∀ i j, ∀ ξ ∈ V, E i j * ξ ∈ V) (kept : ∀ i j, ∀ ξ ∈ J, E i j * ξ ∈ J) (cu : ∀ l i j, Commute (u l) (E i j))
    (cm : ∀ i j, Commute m (E i j)) (l : ι) {S : Set ι} (out : l ∉ S) :
    2 * Rk (reach u V) J + Rk ((V ⊓ ((⨆ j ∈ S, V.map (lmul K (u j))) ⊔ J).comap (lmul K (u l))).map (lmul K m)) (reach u V ⊔ J) ≤
      2 * Rk (reach (u + Pi.single l (m * E 0 1)) V) J := by
  rw [two_mul, add_assoc, ← Rk.sup_left]
  exact Rk_triangular h v kept cu cu cm l out fun j => by rw [← mul_add, ← Fin.sum_univ_two fun i => E i i, h.sum, mul_one, Pi.add_apply, Pi.single_apply]

theorem exists_column {N : ℕ} (f : Fin (N + 1) → Submodule Kᵐᵒᵖ F) (J) : ∃ l, (N + 1) * Rk (f l) ((⨆ j ∈ Iio l, f j) ⊔ J) ≤ Rk (⨆ j, f j) J := by
  obtain ⟨l, min⟩ := Finite.exists_min fun l => Rk (f l) ((⨆ j ∈ Iio l, f j) ⊔ J)
  have this (k : ℕ) (le : k ≤ N + 1) : k * Rk (f l) ((⨆ j ∈ Iio l, f j) ⊔ J) ≤ Rk (⨆ (j : Fin (N + 1)) (_ : j.1 < k), f j) J := by
    induction k with
    | zero => simp
    | succ k i =>
      rw [Nat.cast_succ, add_one_mul]
      exact (add_le_add (i (by omega)) (min ⟨k, le⟩)).trans ((Rk.sup_left ..).ge.trans (Rk.mono_left (sup_le (biSup_mono fun _ => Nat.lt_succ_of_lt)
        (le_iSup₂_of_le ⟨k, le⟩ k.lt_succ_self le_rfl))))
  exact ⟨l, le_trans (by simp) ((this _ le_rfl).trans (Rk.mono_left (iSup₂_le_iSup ..)))⟩

theorem times_le_of {Z : Submodule Kᵐᵒᵖ F} {z} (h : z ∈ Z) (A : Set F) : (span Kᵐᵒᵖ (od '' A)).map (lmul K (ev z)) ≤ times A Z := by
  rw [Submodule.map_span, image_image]; exact Submodule.span_mono (image_subset_iff.2 fun a m => by rw [tens_eq]; exact mem_image2_of_mem h m)

variable [Serves K F]

set_option maxHeartbeats 800000 in
theorem exists_best_row {A : ℕ → Set F} {w : ℕ → F} {κ : ℕ → ℝ} {U : Ultrafilter ℕ} {v : ℝ} (fin : ∀ i, (A i).Finite) (pos : ∀ i, 0 < κ i) (Z : Finset F) (N : ℕ) (p : 0 < η)
    (bound : ∀ᶠ i in U, rk (times (A i) (span Kᵐᵒᵖ Z)) (ideal K (w i)) ≤ κ i * v) : ∃ u : Fin (N + 1) → F, (∀ j, u j ∈ span Kᵐᵒᵖ Z) ∧ ∀ᶠ i in U,
      ∃ (B : Set F) (w' : F), B.Finite ∧ ‖w'‖ ≤ ‖w i‖ ∧ rk (span Kᵐᵒᵖ (od '' A i)) (span Kᵐᵒᵖ B) ≤ κ i * ((v + 1) / (N + 1)) ∧
        rk (times B (span Kᵐᵒᵖ Z)) (ideal K w') ≤ rk (reach (ev ∘ u) (span Kᵐᵒᵖ (od '' A i))) (ideal K (w i)) + κ i * η := by
  let V (i) := span Kᵐᵒᵖ (od '' A i)
  have le {u : Fin (N + 1) → F} (h : ∀ j, u j ∈ span Kᵐᵒᵖ Z) (i) : reach (ev ∘ u) (V i) ≤ span Kᵐᵒᵖ (tens Z (A i)) := iSup_le fun j => by
    rw [← times_span, comp_apply]; exact times_le_of (h j) (A i)
  have f (i) := finite_tens Z.finite_toSet (fin i)
  simp only [times_span] at bound
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt p (Z.card * 2)
  let 𝒮 := {x | ∃ u : Fin (N + 1) → F, (∀ j, u j ∈ span Kᵐᵒᵖ Z) ∧ ∀ᶠ i in U, κ i * x ≤ rk (reach (ev ∘ u) (V i)) (ideal K (w i))}
  have bdd : BddAbove 𝒮 := ⟨v, fun x ⟨u, h, l⟩ => let ⟨i, a, b⟩ := (l.and bound).exists
    le_of_mul_le_mul_left (a.trans ((rk_mono (f i) le_rfl (le h i) le_rfl).trans b)) (pos i)⟩
  obtain ⟨x, ⟨u, mem, big⟩, near⟩ := exists_lt_of_lt_csSup (s := 𝒮) ⟨0, 0, by simp [rk_nonneg]⟩ (sub_lt_self _ q)
  choose l few using fun i => exists_column (fun j => (V i).map (lmul K (ev (u j)))) (ideal K (w i))
  let X (i) := V i ⊓ ((⨆ j ∈ Iio (l i), (V i).map (lmul K (ev (u j)))) ⊔ ideal K (w i)).comap (lmul K (ev (u (l i))))
  have this (i) : ∃ B : Finset F, span Kᵐᵒᵖ B ≤ X i ∧ rk (X i) (span Kᵐᵒᵖ B) ≤ κ i / (N + 1) := by
    have := pos i
    obtain ⟨_, a, ⟨B, rfl⟩, b⟩ := Rk.exists_fg_near (ne_top (X := X i) (Y := ⊥) ((fin i).image od) inf_le_left) (ε := .ofReal (κ i / (N + 1))) (by positivity)
    exact ⟨B, a, ENNReal.toReal_le_of_le_ofReal (by positivity) (by simpa using b.le)⟩
  choose B sub dense using this
  obtain ⟨S, c, lies⟩ := exists_lies fun b : Σ i, B i => b.2.1
  obtain ⟨g, off⟩ := Hall.exists_smul_off (fun z : Z => z.1) (c.preimage TestsBoundedBy.even.injective)
  obtain ⟨y, range⟩ := countable_iff_exists_subset_range.1 (Z.finite_toSet.image (g • ·)).countable
  obtain ⟨θ, unit, -, swap⟩ := Serves.out (K := K) g⁻¹ ∅ y countable_empty (by simp)
  replace swap (z) (m : z ∈ Z) : z * emb K F θ = emb K F θ * g • z := by obtain ⟨k, e⟩ := range ⟨z, m, rfl⟩; simpa [e] using (swap k).symm
  obtain ⟨S', c', lies'⟩ := exists_lies (w, ev ∘ u, fun z : Z => ev (z.1 * emb K F θ))
  obtain ⟨E, T, units, -, d, onT⟩ := Hall.exists_units (R := K) (ι := Fin 2) (c'.preimage TestsBoundedBy.even.injective)
  have comm {s : F} (h : Lies S' s) (a b) : Commute s (ev (emb K F (E a b))) :=
    (h.apart (lies_move _ ((OpHom.lies_iff _).2 (onT a b))) (disjoint_image_right.2 d)).comm
  simp only [lies_prod] at lies'
  have corner (z : Z) (j) : ∀ᶠ i in U, rk (reach (ev ∘ (u + Pi.single j (z * emb K F θ * emb K F (E 0 1)))) (V i)) (ideal K (w i)) ≤ κ i * (x + δ) := by
    by_contra no
    refine (le_csSup bdd (a := x + δ) ⟨_, fun k => add_mem (mem k) ?_, (Ultrafilter.eventually_not.2 no).mono fun _ => le_of_not_ge⟩).not_gt (by linarith)
    rw [Pi.single_apply]; split_ifs
    exacts [Submodule.smul_mem _ (op (E 0 1)) (Submodule.smul_mem _ (op θ) (subset_span z.2)), zero_mem _]
  refine ⟨u, mem, ?_⟩
  filter_upwards [bound, big, eventually_all.2 fun z => eventually_all.2 (corner z)] with i bound big corner
  have pi := pos i
  have each (z : Z) : Rk ((span Kᵐᵒᵖ (B i)).map (lmul K (ev (z.1 * emb K F θ)))) (reach (ev ∘ u) (V i) ⊔ ideal K (w i)) ≤ .ofReal (κ i * (2 * δ)) := by
    have key := Rk_corner (V := V i) (J := ideal K (w i)) (u := ev ∘ u) (E := fun a b => ev (emb K F (E a b))) (units.map (ev.comp (emb K F).toRingHom))
      (fun a b => span_le (p := (V i).comap (lmul K _)) |>.2 (image_subset_iff.2 fun s m => by
        convert (V i).smul_mem (op (ev (E a b))) (subset_span (mem_image_of_mem od m)) using 0
        simp only [mem_preimage, SetLike.mem_coe, Submodule.mem_comap, lmul_apply, (commute_evenEmbedding_oddEmbedding ..).eq]
        exact iff_of_eq (congrArg (od s * · ∈ V i) (map_move _ (emb K F) (by simp) _).symm)))
      (fun a b _ ⟨t, e⟩ => ⟨ev (emb K F (E a b)) * t, by rw [e, ← (comm (lies'.1.apply i) a b).left_comm]⟩) (fun j => comm (lies'.2.1.apply j)) (comm (lies'.2.2.apply z)) (l i) self_notMem_Iio
    have e : ev ∘ (u + Pi.single (l i) (z * emb K F θ * emb K F (E 0 1))) = ev ∘ u + Pi.single (l i) (ev (z.1 * emb K F θ) * ev (emb K F (E 0 1))) := by
      ext j; by_cases j = l i <;> simp [*, -swap]
    have top (u : Fin (N + 1) → F) : Rk (reach u (V i)) (ideal K (w i)) = .ofReal (rk (reach u (V i)) (ideal K (w i))) :=
      (ENNReal.ofReal_toReal (Rk_ne_top (Submodule.fg_iSup _ fun _ => (Submodule.fg_span ((fin i).image od)).map _) _)).symm
    refine (Rk.mono_left (Submodule.map_mono (sub i))).trans (ENNReal.le_of_add_le_add_left (by rw [top]; finiteness) (key.trans ?_))
    rw [← e, top, top, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two]
    exact (ENNReal.ofReal_le_ofReal (by linarith [corner z (l i)])).trans ENNReal.ofReal_add_le
  obtain ⟨θ', inv⟩ := ((unit.map (emb K F)).map ev).exists_left_inv
  have pos' := add_nonneg (rk_nonneg (reach (ev ∘ u) (V i)) (ideal K (w i))) (mul_pos pi p).le
  have close : Close K ‖w i‖ (rk (reach (ev ∘ u) (V i)) (ideal K (w i)) + κ i * η) (image2 (fun z b : F => ev (g • z) * b) (Z : Set F) (B i : Set F)) ∅ := by
    refine ⟨pos', θ' * w i, rank_mul_le_right .., (Rk.mono ?_ ?_).trans
      ((Rk.map_le (lmul K θ') (reach (fun z : Z => ev (z.1 * emb K F θ)) (span Kᵐᵒᵖ (B i))) (ideal K (w i))).trans ?_)⟩
    · exact span_le.2 (image2_subset_iff.2 fun z m b k => ⟨_, mul_mem_reach (subset_span k) _ ⟨z, m⟩, by simp only [swap z m, map_mul, lmul_apply, ← mul_assoc, inv, one_mul]⟩)
    · exact le_sup_of_le_right (Submodule.map_le_iff_le_comap.2 fun _ => mul_dvd_mul_left _)
    rw [add_comm, ENNReal.ofReal_add (by positivity) (rk_nonneg ..), rk, ENNReal.ofReal_toReal (ne_top (f i) (le mem i)), ← Rk.sup_self (reach (ev ∘ u) _)]
    refine (Rk.triangle ..).trans (add_le_add_left ((Rk.iSup_le_sum ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun z _ => each z).trans ?_)) _)
    rw [← ENNReal.ofReal_nsmul]; exact ENNReal.ofReal_le_ofReal (by simp; nlinarith)
  obtain ⟨γ, eq⟩ := exists_move_on TestsBoundedBy.odd (B i).finite_toSet.countable
  have spare (s : F) : TestsBoundedBy.spare g⁻¹ • ev (g • s) = ev s := (move_smul (g := g⁻¹) _ (by generalize g⁻¹ = k; simp) _).symm.trans
    (congrArg _ (inv_smul_smul ..))
  obtain ⟨k, a, b⟩ := Apart.exists_glue (x := fun z : Z => ev (g • z.1)) (y := fun b : B i => b.1) (g := TestsBoundedBy.spare g⁻¹) (h := γ)
    ((lies_pi.2 fun z => lies_move TestsBoundedBy.even (off.apply z)).apart (lies_pi.2 fun b => lies.apply ⟨i, b⟩) (disjoint_image_left.2 disjoint_compl_left))
    (Lies.apart (lies_pi.2 fun z => by rw [Pi.smul_apply, spare]; exact (lies_move _ (Nominal.lies _)).mono (image_subset_range ..))
      (lies_pi.2 fun b => by rw [Pi.smul_apply, ← eq b b.2]; exact (lies_move _ (Nominal.lies _)).mono (image_subset_range ..)) disjoint_halves)
  obtain ⟨-, w', n, final⟩ := close.copy k
  refine ⟨B i, w', (B i).finite_toSet, n, ?_, ENNReal.toReal_le_of_le_ofReal pos' ((Rk.mono ?_ (by simp)).trans final)⟩
  · have := (ENNReal.toReal_mono (ne_top (f i) le_rfl) ((few i).trans (Rk.mono_left (le mem i)))).trans bound
    rw [ENNReal.toReal_mul, Rk.map_left, ← Rk.self_inf, ← Nat.cast_succ, ENNReal.toReal_natCast, Nat.cast_succ, ← le_div_iff₀' (by positivity)] at this
    rw [← mul_div_assoc, mul_add_one, add_div]
    exact (ENNReal.toReal_le_add (Rk.triangle _ (X i) _) (ne_top ((fin i).image od) le_rfl) (ne_top ((fin i).image od) inf_le_left)).trans (add_le_add this (dense i))
  · rw [times_span, tens_eq, image_image2]
    refine Submodule.span_mono (image2_congr fun z m s n => ?_).le
    rw [smul_mul']; exact (congrArg₂ (· * ·) ((congrFun a ⟨z, m⟩).trans (spare z)) ((congrFun b ⟨s, n⟩).trans (eq s n).symm)).symm

end FormsAsCovers.Blur.True
