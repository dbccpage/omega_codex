import Gln.GaussianModel.SteinbergForms.Local.RationalLines.NormalTubes
import Gln.GaussianModel.SteinbergForms.Local.TubeComparison

noncomputable section
namespace SteinbergForms.Local
open SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Matrix Function
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf SteinbergForms.Leaf.Roots
variable [SteinbergRankThree.Datum] {S α : Type} {n k : ℕ} {o : Fin n} {r R : ℝ} {h : Matrix (Fin n) (Fin n) ℚ_[ℓ]}

def polySet (k : ℕ) (y : Roots ℂ_[ℓ]) (r s : ℝ) : Set (Roots ℂ_[ℓ]) := {x | ‖poly k y x‖ ≤ (ℓ : ℝ) ^ (-(s / r))}

theorem mem_polySet {y x s} : x ∈ polySet k y r s ↔ ‖poly k y x‖ ≤ (ℓ : ℝ) ^ (-(s / r)) := .rfl

theorem Off.alike {Y : Set S} {d} (t : Off Y d) (p : 0 < r) :
    ∀ᶠ C in atTop, ∀ K, ∀ᶠ k in atTop, ∀ y ∈ Y, Alike C K (polySet k (d y) r) fun s => {x ∈ legSet (d y) r s | ‖x‖ ≤ ‖d y‖} := by
  obtain ⟨⟨c, q, l⟩, R, R1, b⟩ := And.intro t.le_norm t.bdd
  obtain ⟨k, L⟩ := ((tendsto_pow_pow inv_p_pos.le inv_p_lt).eventually_le_const q).exists
  have e := sub_pos.2 inv_p_lt
  filter_upwards [eventually_tiny p q, eventually_shift p (c ^ ℓ)⁻¹] with C A B K
  rw [← map_add_atTop_eq_nat k, eventually_map]
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (Real.rpow_lt_one (le_max_right R 0) (by simpa) e)).eventually_le_const
    (p_rpow_pos (-((K + C) / r)))] with j J y m
  have H {s u v} (i : s ∈ Icc 0 K) (z : 0 ≤ u) (a : ‖d y‖ ^ ℓ * u ≤ max v (((ℓ : ℝ)⁻¹ ^ (d y).size) ^ j)) (o : v ≤ (ℓ : ℝ) ^ (-((s + C) / r))) : u ≤ (ℓ : ℝ) ^ (-(s / r)) := by
    grw [← B, le_inv_mul_iff₀ (by positivity), l y m, a]
    refine max_le o (le_trans ?_ (J.trans (p_rpow_le.2 (by grw [i.2]))))
    rw [inv_rpow_size (t.ne m)]; gcongr; exact le_max_of_le_left (b y m)
  replace L := L.trans (l y m)
  rw [add_comm j]
  refine ⟨fun s i x I => ?_, fun s i x I => H i (norm_nonneg _) (poly_near_leg (t.ne m) L j I.2).1 I.1⟩
  have : ‖x‖ ≤ ‖d y‖ := (le_max_left ..).trans <| (max_poly (k := k + j) ((pow_le_pow_of_le_one inv_p_pos.le inv_p_lt.le
    (Nat.pow_le_pow_right p_prime.pos (by simp))).trans L) x).ge.trans (max_le (by grw [mem_polySet.1 I, A s i.1, l y m]) le_rfl)
  exact ⟨H i (by simp) (poly_near_leg (t.ne m) L j this).2 I, this⟩

namespace Mesh
variable (M : Mesh o h)

def line (k : ℕ) (r : ℝ) (y : Roots Cl) : ℝ → Set (Pt (Fin n)) := M.tube (diagRoots o y) fun i => if i = o then polySet k (M.q o • up y) r else rootSet (M.q i) 1

theorem mem_tube {y W s x} : x ∈ M.tube (diagRoots o y) (fun i => if i = o then W else rootSet (M.q i) 1) s ↔
    ∃ w, x o - (h *ᵥ M.v w) o • up y ∈ W s ∧ ∀ i ≠ o, ‖(x i - (h *ᵥ M.v w) i • unity : Roots ℂ_[ℓ]) (M.q i)⁻¹ - 1‖ ≤ (ℓ : ℝ) ^ (-s) :=
  exists_congr fun w => (and_forall_ne o).symm.trans (by simp +contextual [diagRoots, rootSet])

theorem shift_tube {y C K W W'} (a : Shift C K W W') (p : 0 ≤ C) : Shift C K (M.tube (diagRoots o y) fun i => if i = o then W else rootSet (M.q i) 1)
    (M.tube (diagRoots o y) fun i => if i = o then W' else rootSet (M.q i) 1) := fun s m _ i =>
  M.mem_tube.2 ((M.mem_tube.1 i).imp fun _ i => ⟨a s m i.1, fun j e => (i.2 j e).trans (p_rpow_le.2 (by linarith))⟩)

theorem alike_tube [NeZero n] {Y : Set (Roots Cl)} (t : Off Y up) (z : h.det ≠ 0) (p : 0 < r) : ∀ᶠ C in atTop, ∀ K, ∀ᶠ k in atTop, ∀ y ∈ Y,
    Alike C K (M.line k (r * ‖M.q o / h.det‖) y) (Local.tube ((Shtuka.diag o y).translate h) r) := by
  have zq := M.q_ne o
  have q : 0 < r * ‖M.q o / h.det‖ := mul_pos p (norm_pos_iff.2 (div_ne_zero zq z))
  have N := t.isNormal (o := o) z zq p
  have N' := M.isNormal (Y := Y) (d := diagRoots o) (G := fun y => legSets o (r * ‖M.q o / h.det‖) (M.q o • up y))
    (W := fun y i => if i = o then fun s => {x ∈ legSet (M.q o • up y) (r * ‖M.q o / h.det‖) s | ‖x‖ ≤ ‖M.q o • up y‖} else rootSet (M.q i) 1) fun i => by
      by_cases e : i = o <;> simp only [e, legSets, diagRoots, ite_true, ite_false]
      exacts [t.axis zq q, axis_root (M.q_ne i) one_pos]
  obtain ⟨D, a, b, d⟩ := (Eventually.and (N'.finer N) (Eventually.and (N.finer N') (eventually_ge_atTop 0))).exists
  rw [← map_add_atTop_eq D, eventually_map]
  filter_upwards [(t.smul zq).alike q, eventually_ge_atTop 0] with C H c K
  filter_upwards [H (K + D)] with k H y m
  exact Alike.trans ⟨M.shift_tube (H y m).1 c, M.shift_tube (H y m).2 c⟩ ⟨fun s i => a y m s i.1, fun s i => b y m s i.1⟩ c d

theorem q_le (I : ∀ v, ‖v‖ ≤ 1 → ‖h *ᵥ v‖ ≤ 1) (i) : ‖M.q i‖ ≤ 1 :=
  let ⟨v, l, e⟩ := (M.single i (M.q i)).2 le_rfl; by simpa [e, Pi.norm_single] using I v l

theorem alike_far (I : ∀ v, ‖v‖ ≤ 1 → ‖h *ᵥ v‖ ≤ 1) {u : ℚ_[ℓ]} {b : GL (Fin n) ℚ_[ℓ]} (e : b.1 = Matrix.diagonal (update 1 o u) * h) (kp : Keeps o b.1) {i : ℕ}
    (N : ‖M.q o * u‖ = (ℓ : ℝ)⁻¹ ^ i) (p : 0 < r) (big : 1 ≤ r * ℓ ^ i) : ∀ᶠ C in atTop, ∀ k ≥ i, ∀ (y : Roots Cl) K,
    ‖y ((ℓ : ℚ_[ℓ])⁻¹ ^ k) - (u • unity : Roots Cl) ((ℓ : ℚ_[ℓ])⁻¹ ^ k)‖ ≤ (ℓ : ℝ) ^ (-((K + C) / (r * ℓ ^ i))) → Alike C K (M.line k r y) (farTube b.1 o (r * ℓ ^ i)) := by
  have z : M.q o * u ≠ 0 := norm_pos_iff.1 (N ▸ pow_pos inv_p_pos _)
  have zu := right_ne_zero_of_mul z
  have P := one_pos.trans_le big
  have A := M.isNormal (Y := (univ : Set Unit)) (d := fun _ => diagRoots o (u • unity)) (G := fun _ => farSets o (r * ℓ ^ i))
    (W := fun _ j => if j = o then rootSet (M.q o * u) (r * ℓ ^ i) else rootSet (M.q j) 1) fun j => by
      by_cases e : j = o <;> simp only [e, farSets, diagRoots, ite_true, ite_false, map_smul, up_unity]
      swap; · exact axis_root (M.q_ne j) one_pos
      have X := axis_root (Y := (univ : Set Unit)) z P
      have E (x : Roots ℂ_[ℓ]) (δ) : (∃ c : ℚ_[ℓ], ‖c‖ ≤ ‖M.q o‖ ∧ ‖x - c • u • unity‖ ≤ δ) ↔ ∃ c : ℚ_[ℓ], ‖c‖ ≤ ‖M.q o * u‖ ∧ ‖x - c • unity‖ ≤ δ :=
        (Equiv.mulRight₀ u zu).exists_congr fun c => by simp [zu, mul_smul]
      exact ⟨by simp [logSet], by simpa only [E] using X.le, by simpa only [E] using X.ge⟩
  have E : normal b.1 (fun _ => unity) = normal h (diagRoots o (u • unity)) := by
    have this (v j) : (b.1 *ᵥ v) j • (unity : Roots ℂ_[ℓ]) = (h *ᵥ v) j • diagRoots o (u • unity) j := by
      rw [e, ← mulVec_mulVec, mulVec_diagonal]; by_cases e : j = o <;> simp [diagRoots, e, smul_smul, mul_comm]
    unfold normal; simp only [this]
  have B := isNormal_far (univ : Set Unit) kp big
  replace B : IsNormal (univ : Set Unit) h (fun _ => diagRoots o (u • unity)) (fun _ => farSets o (r * ℓ ^ i)) fun _ => farTube b.1 o (r * ℓ ^ i) := ⟨E ▸ B.le, E ▸ B.ge⟩
  filter_upwards [A.finer B, B.finer A, eventually_ge_atTop 0] with C a b c k l y K H
  replace H : ‖(up y - u • unity : Roots ℂ_[ℓ]) ((ℓ : ℚ_[ℓ])⁻¹ ^ k) - 1‖ ≤ (ℓ : ℝ) ^ (-((K + C) / (r * ℓ ^ i))) := by
    rwa [norm_sub_apply, ← up_unity (K := Cl), ← map_smul, up_apply, up_apply, ← map_sub, norm_toC]
  have H' {c : ℚ_[ℓ]} (l : ‖c‖ ≤ 1) := (apply_le (up y - u • unity) (a := c * (ℓ : ℚ_[ℓ])⁻¹ ^ k) (by grw [norm_mul, l, one_mul])).trans H
  simp only [← Roots.smul_apply, smul_sub] at H'
  have key (s) (L : s ≤ K + C) : M.line k r y s = M.tube (diagRoots o (u • unity)) (fun j => if j = o then rootSet (M.q o * u) (r * ℓ ^ i) else rootSet (M.q j) 1) s := by
    ext x; simp only [line, mem_tube]
    refine exists_congr fun w => and_congr_left' ?_
    have := poly_near_graph (x := x o - (h *ᵥ M.v w) o • up y) (x' := x o - (h *ᵥ M.v w) o • u • unity) (y := M.q o • up y)
      (δ := (ℓ : ℝ) ^ (-((K + C) / (r * ℓ ^ i)))) N l
      (by rw [sub_sub_sub_cancel_left, norm_sub_apply, norm_sub_rev, ← norm_sub_apply]; exact H' ((norm_le_pi_norm _ o).trans (I _ (M.v_le w))))
      (by rw [mul_smul]; exact H' (M.q_le I o))
    have Q : (ℓ : ℝ) ^ (-(s / r)) = ((ℓ : ℝ) ^ (-(s / (r * ℓ ^ i)))) ^ ℓ ^ i := by
      rw [← Real.rpow_mul_natCast p_pos.le]; congr 1; have := p_pos; push_cast; field_simp
    have O : ((ℓ : ℝ) ^ (-((K + C) / (r * ℓ ^ i)))) ^ ℓ ^ i ≤ (ℓ : ℝ) ^ (-(s / r)) := Q ▸ pow_le_pow_left₀ (p_rpow_pos _).le (p_rpow_le.2 (by grw [L])) _
    replace this := congr($this ≤ (ℓ : ℝ) ^ (-(s / r)))
    simp only [max_le_iff, O, and_true] at this
    rw [mem_polySet, this, Q, pow_le_pow_iff_left₀ (norm_nonneg _) (p_rpow_pos _).le (NeZero.ne _), mem_rootSet, map_smul, up_unity]
  exact ⟨fun s m => key (s + C) (by linarith [m.2]) ▸ a () trivial s m.1, fun s m => key s (by linarith [m.2]) ▸ b () trivial s m.1⟩

theorem antitone_line (p : 0 < r) (y) : Antitone (M.line k r y) := fun _ _ l _ i => M.mem_tube.2 <| (M.mem_tube.1 i).imp fun _ i =>
  ⟨(mem_polySet.1 i.1).trans (by simpa [div_le_div_iff_of_pos_right p]), fun j e => (i.2 j e).trans (by simpa)⟩

theorem periodic_line : ∀ᶠ j in atTop, ∀ y s, Periodic j (M.line k r y s) := by
  filter_upwards [eventually_level ((ℓ : ℚ_[ℓ])⁻¹ ^ k), eventually_all.2 fun i => eventually_level (M.q i)⁻¹] with j a b y s x m z e
  simpa only [line, mem_tube, mem_polySet, poly, Roots.sub_apply, apply_eq_of_coordAt e a, apply_eq_of_coordAt e (b _)] using m

theorem isCut_line (I : ∀ v, ‖v‖ ≤ 1 → ‖h *ᵥ v‖ ≤ 1) (p : 0 < r) (R1 : R < 1) : ∀ᶠ C in atTop, ∀ k (Y : Set (Roots Cl)) (u : α → Roots Cl → Cl), Saturated Y u →
    (∀ y ∈ Y, ‖y‖ ≤ R) → (fun y => up y ((ℓ : ℚ_[ℓ])⁻¹ ^ k)) ∈ limits (ring u) Y → IsCut Y u (M.line k r) C := by
  classical
  let g (w i) (x : Pt (Fin n)) : ℂ_[ℓ] := (x i - (h *ᵥ M.v w) i • unity : Roots ℂ_[ℓ]) (M.q i)⁻¹ - 1
  have g1 (w i x) : ‖g w i x‖ ≤ 1 := (norm_apply_sub_one_lt ..).le
  have lg {w i x} (l : ‖g w i x‖ < (ℓ : ℝ)⁻¹) : ‖(M.q i)⁻¹ • log (x i)‖ = ‖g w i x‖ := by simpa [_root_.norm_smul, -Roots.sub_apply] using norm_log_eq l
  have : Nonempty (Fin n) := ⟨o⟩
  choose! sp ne sep using M.sep
  have far {w w' x} (e : w ≠ w') {i} (l : ‖M.q i‖ < ‖(h *ᵥ M.v w) i - (h *ᵥ M.v w') i‖) (a : ‖g w i x‖ < (ℓ : ℝ)⁻¹) : (ℓ : ℝ)⁻¹ ≤ ‖g w' i x‖ := not_lt.1 fun b => by
    have := (sub_le (le_max_left ..) (le_max_right ..)).trans_lt (max_lt b a)
    rw [sub_sub_sub_cancel_right, ← norm_sub_apply, sub_sub_sub_cancel_left, ← sub_smul] at this
    have := (norm_log_eq this).symm
    simp only [map_smul, log_unity, smul_zero, norm_zero, mul_zero, norm_eq_zero, sub_eq_zero, Roots.smul_apply, unity_eq_one] at this
    rw [norm_mul, norm_inv, mul_inv_le_iff₀ (norm_pos_iff.2 (M.q_ne i))] at this; linarith
  obtain ⟨D, hD⟩ := exists_nat_ge r⁻¹
  let m := Fintype.card M.W + 1
  let χ (w x) := (∏ w' ∈ Finset.univ.erase w, g w' (sp w w') x) ^ D
  have ip := inv_p_pos
  have χ1 (w x) : ‖χ w x‖ ≤ 1 := by grw [norm_pow, norm_prod, prod_le_pow (by simp) fun _ _ => g1 .., one_pow, one_pow]
  have χ0 {w x} (l : ∀ i ≠ o, ‖g w i x‖ < (ℓ : ℝ)⁻¹) : ((ℓ : ℝ)⁻¹ ^ (m - 2)) ^ D ≤ ‖χ w x‖ := by
    rw [norm_pow, norm_prod, show m - 2 = (Finset.univ.erase w).card by simp [m], ← Finset.prod_const]
    gcongr with w' i; have e := (Finset.ne_of_mem_erase i).symm; exact far e (sep w w' e) (l _ (ne w w' e))
  have one {t : Finset M.W} {w} (i : w ∈ t) (f : M.W → Fin n) (x) : ‖∏ w ∈ t, g w (f w) x‖ ≤ ‖g w (f w) x‖ := by
    grw [← t.mul_prod_erase _ i, norm_mul, norm_prod, prod_le_pow (by simp) fun _ _ => g1 .., one_pow, mul_one]
  obtain ⟨Q, ⟨q1, Q1⟩, ⟨q2, -⟩, q3, -⟩ := (Eventually.and (Ioo_mem_nhdsLT R1) (Eventually.and (Ioo_mem_nhdsLT inv_p_lt) (Ioo_mem_nhdsLT (unity : Roots ℂ_[ℓ]).norm_lt_one))).exists
  filter_upwards [eventually_ge_atTop 1, eventually_shift p (((ℓ : ℝ)⁻¹ ^ (m - 2)) ^ D * (ℓ : ℝ)⁻¹)⁻¹, eventually_forall_ge_atTop.2
    ((tendsto_rpow_neg.eventually_lt_const ip).and (tendsto_rpow_neg.eventually_lt_const (pow_pos ip m)))] with C C1 sh sm k Y u sat bd an
  let P (w) (z : Roots Cl × Pt (Fin n)) := poly k (M.q o • up z.1) (z.2 o - (h *ᵥ M.v w) o • up z.1)
  have V (w i) : ‖(h *ᵥ M.v w) i‖ ≤ 1 := (norm_le_pi_norm _ i).trans (I _ (M.v_le w))
  have ga {T} (l : T < 1) (w i) : (fun z => g w i z.2) ∈ limits (mixed _ u) (balls _ Y T) :=
    limits.sub (limits.apply (family_sub (family_snd l i) (.const _)) _) (limits.const 1)
  refine ⟨fun i z => if i = o then ‖∑ w, χ w z.2 * P w z‖ else ‖(M.q i)⁻¹ • log (z.2 i)‖, fun i => if i = o then r⁻¹ else 1, M.W → {i // i ≠ o}, inferInstance,
    fun f z => ‖(∏ w, g w (f w) z.2) * ((ℓ : ℂ_[ℓ]) ^ m)⁻¹‖, fun i => ?_, fun f T l => isAbs_norm (limits.mul (limits.prod fun _ _ => ga l ..) (limits.const _)),
    Q, Q1, fun y my s l x => ?_⟩
  · by_cases e : i = o <;> simp only [e, ite_true, ite_false]
    swap; · exact ⟨fun T l => isAbs_norm (by simpa using limits.log ((family_snd (u := u) (Y := Y) l i).smul (M.q i)⁻¹)), one_pos⟩
    refine ⟨fun T l => isAbs_norm (limits.sum fun w _ => limits.mul (pow_mem (limits.prod fun _ _ => ga l ..) D) (limits.prod fun a _ => limits.sub ?_ (limits.const 1))), by positivity⟩
    simp only [smul_smul, sub_sub, ← add_smul]; simp only [sub_eq_add_neg, ← neg_smul, Roots.add_apply, Roots.smul_apply]
    refine limits.mul (limits.apply (family_snd l o) _) ((sat.fst _ T).limit (family_of_levels (x := up) R1 (by simpa) an ?_))
    grw [norm_mul, norm_neg, add_le (V w o) (by grw [norm_mul, nat_le, M.q_le I, one_mul])]; simp
  have φ (f : M.W → Fin n) : ‖(∏ w, g w (f w) x) * ((ℓ : ℂ_[ℓ]) ^ m)⁻¹‖ = ‖∏ w, g w (f w) x‖ / (ℓ : ℝ)⁻¹ ^ m := by rw [norm_mul, norm_inv, norm_pow, norm_p]; rfl
  obtain ⟨s1, s2⟩ := sm s l
  have key {w} (G : ∀ i ≠ o, ‖g w i x‖ ≤ (ℓ : ℝ) ^ (-s)) : (∀ f : M.W → {i // i ≠ o}, ‖(∏ w, g w (f w) x) * ((ℓ : ℂ_[ℓ]) ^ m)⁻¹‖ < 1) ∧
      ‖∑ w, χ w x * P w (y, x) - χ w x * P w (y, x)‖ ≤ (ℓ : ℝ) ^ (-(s / r)) := by
    refine ⟨fun f => ?_, ?_⟩
    · rw [φ, div_lt_one (by positivity)]; exact ((one (Finset.mem_univ w) _ x).trans (G _ (f w).2)).trans_lt s2
    rw [← Finset.sum_erase_eq_sub (Finset.mem_univ w)]
    refine sum_le (p_rpow_pos _).le fun v i => ?_
    have e := Finset.ne_of_mem_erase i
    grw [norm_mul, poly_le_one, mul_one, norm_pow, one (w := w) (by simpa using e.symm), G _ (ne v w e), ← Real.rpow_mul_natCast p_pos.le, p_rpow_le, div_eq_mul_inv]
    nlinarith
  refine ⟨fun i => ?_, fun F E => ?_⟩
  · obtain ⟨w, a, G⟩ := M.mem_tube.1 (M.antitone_line p y (show s ≤ s + C by linarith) i)
    refine ⟨fun f => ((key G).1 f).le, fun i => ?_⟩
    by_cases e : i = o <;> simp only [e, ite_true, ite_false, one_mul, inv_mul_eq_div]
    · simpa using add_le (key G).2 (y := χ w x * P w (y, x)) (by grw [norm_mul, χ1, one_mul]; exact a)
    · exact (lg ((G i e).trans_lt s1)).trans_le (G i e)
  obtain ⟨w, G⟩ : ∃ w, ∀ i ≠ o, ‖g w i x‖ < (ℓ : ℝ)⁻¹ := by
    by_contra! H
    choose f a b using H
    refine (F fun w => ⟨f w, a w⟩).not_gt ?_
    dsimp only; rw [φ, one_lt_div (by positivity), norm_prod]
    exact lt_of_lt_of_le (b := ∏ _ : M.W, (ℓ : ℝ)⁻¹) (by rw [Finset.prod_const]; exact pow_lt_pow_right_of_lt_one₀ ip inv_p_lt (Nat.lt_succ_self _)) (by gcongr; exact b _)
  have G' (i) (e : i ≠ o) : ‖g w i x‖ ≤ (ℓ : ℝ) ^ (-s) := by simpa [e, lg (G i e)] using E i
  have A : ‖P w (y, x)‖ ≤ (ℓ : ℝ)⁻¹ * (ℓ : ℝ) ^ (-((s - C) / r)) := by
    have := sub_le (x := ∑ w, χ w x * P w (y, x)) (by simpa [inv_mul_eq_div] using E o) (key G').2
    grw [sub_sub_cancel, norm_mul, ← χ0 G] at this
    grw [← sh, sub_add_cancel, ← this]; apply le_of_eq; have := p_pos; field_simp
  refine ⟨M.mem_tube.2 ⟨w, A.trans (mul_le_of_le_one_left (p_rpow_pos _).le inv_p_lt.le), fun i e => (G' i e).trans (p_rpow_le.2 (by linarith))⟩,
    (pi_norm_le_iff_of_nonempty _).2 fun i => ?_, (key G').1⟩
  have yq : ‖up y‖ ≤ Q := by grw [norm_up, bd y my, q1]
  obtain rfl | e := eq_or_ne i o
  · simpa using add_le (norm_le_of_poly q2.le ((smul_le (M.q_le I i) _).trans yq) (A.trans ((mul_le_of_le_one_right ip.le
      (Real.rpow_le_one_of_one_le_of_nonpos one_lt_p.le (neg_nonpos.2 (div_nonneg (by linarith) p.le)))).trans q2.le))) ((smul_le (V w i) _).trans yq)
  · simpa using add_le ((le_of_apply_le (C1.trans l) ((apply_le _ (by simpa using (one_le_inv₀ (norm_pos_iff.2 (M.q_ne i))).2 (M.q_le I i))).trans (G' i e))).trans q2.le)
      ((smul_le (V w i) _).trans q3.le)

end Mesh
end SteinbergForms.Local
