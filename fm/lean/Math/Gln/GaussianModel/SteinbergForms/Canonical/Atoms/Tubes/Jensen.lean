import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.Tubes.Regions
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Potential.Polydisc

namespace SteinbergForms.Canonical.Graph
open SteinbergRankThree.Datum (ℓ)
open Leaf Leaf.Roots Leaf.Curve Filter Topology Set
open Leaf.Potential (Modulus Centres gap_le)
open SteinbergForms.Atom (SubIn)
open Filling.Cells (apart)
open scoped NNReal MatrixGroups

variable [SteinbergRankThree.Datum] {m r : ℕ} {I O : Type} {𝒰 : Ultrafilter I} {out : I → O} {c : ℝ≥0} {D : I → Set (Roots ℂ_[ℓ])} {𝒜 : Set (Set (Pt (m + 1)))}

theorem prod_gap {ι : Type} {A : Finset ι} {c : ι → Curve} {z : Pt (m + 1)} {j : Fin 2 × Fin m} (a) {b : ℕ} {t : ℝ} (ne : z.form j.1 ((1 : Potential.Axes m) j.1 0) ≠ 0)
    (card : A.card = b + 1) (grid : (∀ k, (z.side j.1).leg (c k) ≤ pw t) ∧ Pairwise fun k l => (z.side j.1).leg (c k - c l) = pw t) :
    letI g := ∏ k ∈ A, ‖Potential.gap 1 j (a + c k) z‖₊
    (∀ s ≤ t, g ≤ pw (s * (b + 1)) → ‖Potential.gap 1 j a z‖₊ ≤ pw s) ∧ (∀ d, g ≤ pw (d + t * b) → ∃ k ∈ A, ‖Potential.gap 1 j (a + c k) z‖₊ ≤ pw d) ∧
      (‖Potential.gap 1 j a z‖₊ ≤ pw t → g ≤ pw (t * (b + 1))) := by
  classical
  obtain ⟨u, mem, min⟩ := A.exists_min_image (fun t => ‖Potential.gap 1 j (a + c t) z‖₊) (Finset.card_pos.1 (by simp [card]))
  refine ⟨fun s o l => (gap_le ne (le_of_pow_le_pow_left₀ b.succ_ne_zero zero_le (by
    simpa [card, negPower_pow] using (Finset.pow_card_le_prod _ _ _ min).trans l))).2 (by simpa using (grid.1 _).trans (negPower_anti o)),
    fun d l => ⟨u, mem, le_of_mul_le_mul_right (le_trans ?_ (l.trans (pw_add ..).le)) (negPower_pos _)⟩,
    fun h => (Finset.prod_le_pow_card _ _ _ fun t _ => (gap_le ne h).2 (by simpa using grid.1 t)).trans (by simp [card, negPower_pow])⟩
  rw [← A.mul_prod_erase _ mem]; gcongr
  refine le_trans (by simp [mem, card, negPower_pow]) (Finset.pow_card_le_prod _ _ (pw t) fun t k => ?_)
  simpa [grid.2 (Finset.ne_of_mem_erase k)] using (gap_le ne (min t (Finset.mem_of_mem_erase k))).1 le_rfl

theorem modulus_congr {W : Set (Pt (m + 1))} {ρ τ} (h : Modulus W ρ) (e : ∀ z ∈ W, τ z = ρ z) : Modulus W τ :=
  h.imp fun _ => .imp_right fun h z i => (h z i).trans (e z i).symm

namespace Centre
variable (C : Centre m r 𝒰 out c D)

def core (i : I) (t : ℝ) : Set (Pt (m + 1)) := {z ∈ C.ball i t | Close r (C.A • z)}

theorem jensen (charts : ∀ B, Leaf.Bounded B → 𝒜 ∈ Potential.fine B) {f : Bool → I → Pt (m + 1) → ℝ} {ρ : O → ℝ} (pos : ∀ o, 0 < ρ o) {L η : ℝ} (e : 0 < η)
    (sub : ∀ k, ∀ ε > 0, ∀ᶠ i in 𝒰, SubIn 𝒜 (C.core i (2 / 5)) ε (f k i)) (top : ∀ k, ∀ᶠ i in 𝒰, BddAbove (f k i '' C.core i (2 / 5)))
    (low : ∀ᶠ i in 𝒰, ∀ x ∈ C.core i (2 / 5), ∃ k, ∀ z ∈ C.core i (2 / 5), ∀ γ : SL(m + 1, ℚ_[ℓ]), apart (γ • C.A • x) (C.A • z) ≤ ρ (out i) → f k i z ≤ L) :
    ∃ k, ∀ᶠ i in 𝒰, ∀ z ∈ C.core i (7 / 10), f k i z ≤ L + η := by
  classical
  obtain ⟨⟨Λ, Λ1, H⟩, B, bd, inB⟩ := And.intro (exists_gap (r := r) (𝒰 := 𝒰) (out := out) (D := D) m C.pos) C.bounded
  obtain ⟨⟨a, H⟩, M, M0, two⟩ := And.intro (H C 1) (Atom.exists_two (charts B bd))
  obtain ⟨ε, e, lt⟩ := exists_pos_mul_lt e (M + 1)
  let h (i k z) := ((C.A • z : Pt (m + 1)).side k).leg (scaled (C.u i) k (C.A • z) 0 0)
  have facts : ∀ᶠ i in 𝒰, ∀ z ∈ C.ball i (2 / 5), C.A • z ∈ home m c ∧ ∀ k, pw 1 < h i k z := uniformly fun _ h =>
    (C.mem_baseRegion (C.of_ball h)).and (eventually_all.2 fun k => ((C.of_ball h).corner (C.of_ball h).1 k).eventually_const_lt (powNeg_lt_one_iff.2 one_pos))
  have strict : ∀ᶠ i in 𝒰, ∀ z, (z ∈ C.ball i (2 / 5) ∧ ∀ j, ‖Potential.gap 1 j ((a i).1 j) (C.A • z)‖₊ ≤ pw 2⁻¹) → z ∈ C.ball i (9 / 20) := uniformly fun _ k =>
    have h := k.mono fun _ => And.left
    C.mem_ball (t := 2⁻¹) (h.mono fun _ h => ⟨h.1, h.2.1⟩) (C.central.like (C.of_ball h) (by norm_num) (.inl fun p q =>
      (H _ (by norm_num) _ (C.of_ball h) (C.base_near h) (p, q)).1 (.of_le (k.mono fun _ k => k.2 _))))
  have inner : ∀ᶠ i in 𝒰, ∀ z ∈ C.ball i (7 / 10), ∀ j, ‖Potential.gap 1 j ((a i).1 j) (C.A • z)‖₊ ≤ pw (3 / 5) := uniformly fun _ h => eventually_all.2 fun j =>
    (H _ (by norm_num) _ (C.of_ball h) (C.base_near h) j).2 (C.central.cross_like (C.of_ball h) (C.like h) (by norm_num) _ _ _) _ (by norm_num)
  choose δ δ0 _ contact using fun o => Potential.eventually_contact (leafBounded_region (m := m) C.pos) affine_one_region Λ (preimage_mem_comap (Metric.closedBall_mem_nhds _ (pos o)))
  rw [← Ultrafilter.eventually_exists_iff]
  filter_upwards [inB, facts, strict, inner, C.log_ball, C.tiny δ0, low, eventually_all.2 top, eventually_all.2 (sub · ε e)] with i inB facts strict inner small tiny low top sub
  obtain ⟨d, dδ⟩ := exists_nat_negPower_le (δ0 (out i))
  obtain ⟨b, big⟩ : ∃ b : ℕ, ∀ k, ∀ z ∈ C.core i (2 / 5), f k i z ≤ L + ε / (d + 1) / 10 * b := (eventually_all.2 fun k => (top k).elim fun T top =>
    ((tendsto_natCast_atTop_atTop.const_mul_atTop (show 0 < ε / (d + 1) / 10 by positivity)).eventually_ge_atTop (T - L)).mono fun _ l z i => by linarith [top ⟨z, i, rfl⟩]).exists
  obtain ⟨n, n0, box⟩ := ((eventually_gt_atTop 0).and (Filling.Irreducible.exists_box (Fin 2 × Fin m) (b + 1) one_half_pos)).exists
  obtain ⟨x, bound, grid⟩ := Atom.exists_steps (3 / 5) n0
  push_cast at grid
  have colour (u : _ → Fin n) : ∃ k, ∀ z ∈ C.core i (2 / 5), (∀ j, ‖Potential.gap 1 j ((a i).1 j + x (u j)) (C.A • z)‖₊ ≤ δ (out i)) → f k i z ≤ L := by
    by_cases ne : ∃ z ∈ C.core i (2 / 5), ∀ j, ‖Potential.gap 1 j ((a i).1 j + x (u j)) (C.A • z)‖₊ ≤ δ (out i); swap; · exact ⟨true, fun z a b => (ne ⟨z, a, b⟩).elim⟩
    obtain ⟨y, hy, gy⟩ := ne
    refine (low y hy).imp fun k l z hz gz => ?_
    obtain ⟨γ, -, o⟩ := contact (out i) _ (facts y hy.1).1 _ (facts z hz.1).1 (by simpa [Shtuka.base_smul] using nn_sub_le (tiny _ hz.1.2.1) (tiny _ hy.1.2.1)) _
      fun j => ⟨fun ρ => Valuation.map_add_le _ ((a i).2 j ρ) ((bound ..).trans ((negPower_le_one.2 (by positivity)).trans Λ1)), gy j, gz j⟩
    exact l z hz γ (mem_closedBall_zero_iff.1 o)
  choose κ low using colour
  obtain ⟨k, many⟩ := Fintype.exists_le_card_fiber_of_nsmul_le_card κ (b := 1 / 2 * (Fintype.card (Fin 2 × Fin m → Fin n) : ℝ)) (by simp)
  obtain ⟨S, card, box⟩ := box _ many
  let g (j z) := ∏ t ∈ S j, ‖Potential.gap 1 j ((a i).1 j + x t) (C.A • z)‖₊
  have G {z} (h : z ∈ C.core i (2 / 5)) (j) := prod_gap (j := j) ((a i).1 j) (affine_one_region.ne (facts z h.1).1 _) (card j)
    (grid _ (Shtuka.side_ne ((leafBounded_region C.pos).log_ne (facts z h.1).1) _))
  have corner (k) : Global (h i k) := by simpa using (global_pair (C.u i) k 0 1 0).smul C.det
  have inside : {z ∈ C.core i (2 / 5) | ∀ j, g j z ≤ pw (2⁻¹ * (b + 1))} ⊆ B := fun z h => inB z h.1.1.1 h.1.1.2.1
  have R := region (A := C.A) (r := r) (g := g) (s := 2⁻¹ * (b + 1)) (t := 2 / 5) (d := 1) (C.disc i) (C.global_dist i) corner (fun W bW above j => by
    simpa only [Finset.prod_fn] using Finset.prod_induction (s := S j) (fun t z => ‖Potential.gap 1 j ((a i).1 j + x t) (C.A • z)‖₊) (Modulus W) (fun _ _ => .mul)
      ⟨1, .const 1, by simp⟩ fun t _ => modulus_congr (((global_pair (C.u i) j.1 j.2.succ 1 ((a i).1 j + x t)).smul C.det bW).div (corner _ bW) (above j.1)) fun z i => by
        simpa using gap_eq ((bounded_smul bW C.det).log_ne ⟨z, i, rfl⟩) ((above j.1).pos i).ne' _) (bd.subset inside)
    (fun z => by push_cast; exact ⟨fun h => ⟨h.1.2, h.1.1.2.2, ((facts z h.1.1).2 · |>.le), h.1.1.2.1, h.2⟩, fun ⟨a, b, _, c, d⟩ => ⟨⟨⟨a.isNearStandardTorsion_of_close C.big, c, b⟩, a⟩, d⟩⟩)
    fun z h => ⟨small z (C.ball_anti (by norm_num) h.1.1), fun p =>
      ((strict z ⟨h.1.1, fun j => (G h.1 j).1 _ (by norm_num) (h.2 j)⟩).2.2 p).trans_lt (powNeg_lt_powNeg_iff.2 (by norm_num))⟩
  refine ⟨k, fun z hz => ?_⟩
  have mem : z ∈ C.core i (2 / 5) := ⟨C.ball_anti (by norm_num) hz.1, hz.2⟩
  have mid (j) := (G mem j).2.2 (inner z hz.1 j)
  have b0 := b.cast_nonneg (α := ℝ); have d0 := d.cast_nonneg (α := ℝ)
  have p : 0 < ε / (d + 1) := by positivity
  have eq : ε / (d + 1) * (d + 1) = ε := by field_simp
  refine (two (t := d + 8 / 5 + 3 / 5 * b) (L := L) R inside ⟨mem, fun j => (mid j).trans (negPower_anti (by linarith))⟩ mid (by push_cast; linarith) (by push_cast; linarith) e p.le
    ((sub k).subset (sep_subset ..)) (fun z h => by push_cast; linarith [big k z h.1]) fun z h => Or.rec (fun ⟨k, e⟩ => (((facts z h.1.1).2 k).ne' (by simpa using e)).elim)
      fun l => ?_).trans (by push_cast; linarith)
  push_cast at l
  choose u hu l using fun j => (G h.1 j).2.1 _ (l j)
  exact (Finset.mem_filter.1 (box u hu)).2 ▸ low u z h.1 fun j => (l j).trans ((negPower_anti (by linarith)).trans dδ)

end Centre
end SteinbergForms.Canonical.Graph
