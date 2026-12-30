import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Connectedness.VertexLine

noncomputable section
namespace SteinbergForms.Canonical.Graph
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology
open Filling hiding pw
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Leaf (Roots Shtuka pw pw_add negPower_anti)
open Leaf.Roots (log)
open Cover.Points (Placed level At OfLabels tendsto_coords)
open scoped NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {n j l r s m c : ℕ} [n.AtLeastTwo] {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I} {K : Lin} [Tensor K] [ValuedField K]
  {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O} {y : O → Roots Cl} {Y : Filled Γ V out y} {U : OpenSubgroup SL(n, ℚ_[ℓ])}

theorem Circle.dist {y : I → Roots Cl} {M} (h : Circle 𝒰 y M) (l : M ∈ Set.Icc (m + 1 : ℝ) (m + 2)) : ∀ᶠ i in 𝒰, ‖log (y i)‖₊ ∈ Set.Icc (pw (m + 4)) (pw m) :=
  (h.bounds l).mono fun _ h => ⟨h.2, by have := (Roots.nnnorm_log_le _).trans h.1; rwa [LinearMap.map_sub, Roots.log_unity, sub_zero] at this⟩

theorem Circle.size {M} (h : Circle 𝒰 (fun i => (fold n j).det • y (out i)) M) (l : M ∈ Set.Icc (m + 1 : ℝ) (m + 2)) (big : 2 < m) : Y.toric.size 1 = (ℓ ^ j : ℕ) :=
  tendsto_nhds_unique Y.size_one (tendsto_const_nhds.congr' ((h.bounds l).mono fun i h => by
    have := size_of_near (y := Roots.up ((fold n j).det • y (out i))) (by
      rw [← Roots.up_unity (K := Cl), ← map_sub, Roots.height_up]; exact h.1.trans_lt (base_mem.1.trans_lt' (by simpa)))
    rwa [Roots.size_up, Roots.size_smul, det_step, inv_mul_eq_one₀ (NeZero.ne _)] at this))

theorem IsNearGraph.log_entry (h : IsNearGraph (ℓ ^ j) r s Y (fold n j) U) (dist : ∀ᶠ i in 𝒰, ‖log ((fold n j).det • y (out i))‖₊ ∈ Set.Icc (pw (m + 4)) (pw m)) :
    ∀ᶠ x in Y.large, ∀ {ρ}, Sits Y.toFibre ρ x → (∀ k, 0 < ρ k) → Cornered Y 0 x ∧ ∀ᶠ i in 𝒰, ∀ γ : SL(n, ℚ_[ℓ]), Close r (fold n j • γ • (Y.pt x i).2) →
      ‖(fold n j • γ • (Y.pt x i).2).log 0 1‖₊ ∈ Set.Icc (pw (m + 4 + (ρ 0 + 1))) (pw (m + (ρ 0 - 1))) := by
  filter_upwards [ord_sits, tendsto_coords Y, eventually_corner (k := 0)] with x o T corner ρ sits pos
  have co : Cornered Y 0 x := fun k => by simp +contextual [o sits, pos, (pos k).le]
  have t := T.2 0 1; rw [o sits, ite_eq_right (by simp [Nat.AtLeastTwo.ne_one]), max_eq_left (pos 0).le] at t
  refine ⟨co, ?_⟩
  filter_upwards [dist, h.fit, h.off T.1, corner.2 co, t.eventually_mem (Icc_mem_nhds (Leaf.powNeg_lt_powNeg_iff.2 (lt_add_one _)) (Leaf.powNeg_lt_powNeg_iff.2 (sub_one_lt _)))] with i d F off c t γ cl
  have det : ‖(fold n j * γ.1).det‖ = (ℓ ^ j : ℕ) := by rw [Matrix.det_mul, γ.2, mul_one, h.det]
  rw [show fold n j • γ • (Y.pt x i).2 = (fold n j * γ.1) • (Y.pt x i).2 from (mul_smul ..).symm] at cl ⊢
  have e := (congrArg (‖log ·‖₊) (show ((fold n j * γ.1) • (Y.pt x i).2).base = _ by rw [Shtuka.base_smul, Matrix.det_mul, γ.2, mul_one])).trans off.2
  have := F.corner cl e (c.smul det off.1)
  rw [norm_log, ((c.smul det off.1).eq_one (nnnorm_pos.1 (pos_of_gt (e ▸ F.lt)))).1, mul_one] at this
  rw [norm_log, this, ← (coords_smul det off.1 _).1, pw_add, pw_add m (_ - _)]; exact ⟨mul_le_mul' d.1 t.1, mul_le_mul' d.2 t.2⟩

theorem IsNearGraph.exists_coordinate [T2Space G] (h : IsNearGraph (ℓ ^ j) r s Y (fold n j) U) (dist : ∀ᶠ i in 𝒰, ‖log ((fold n j).det • y (out i))‖₊ ∈ Set.Icc (pw (m + 4)) (pw m))
    (lo : m ≤ n * l + n) (hi : n * l ≤ m) (big : c + 7 ≤ n * l) {B : Set (G × SL(n, ℚ_[ℓ]))} (inv : ∀ γ ∈ Γ, ∀ w ∈ B, γ * w ∈ B) {Z : Set G} {v}
    (o : IsOpen Z) (cZ : IsCompact (closure Z)) (free : ∀ γ ∈ Γ, ∀ g ∈ closure Z, γ.1 * g ∈ closure Z → v⁻¹ * γ.2 * v ∈ U → γ = 1)
    (loss : letI P z := Close r (fold n j • z) ∧ ∃ g ∈ closure Z, ∃ u : SL(n, ℚ_[ℓ]), Placed {j} (u • turned l z) ∧ (g, v * turn n l * u⁻¹) ∈ B
      ∀ z z' : Shtuka Cl n, P z → P z' → pw c * (gap (fold n j • z) 0 1 - gap (fold n j • z') 0 1).height ≤ pw (n * l)) {θ : ℝ} (pθ : 0 < θ) :
    ∃ w, ∃ e ∈ Y.forms (.std n w), ∀ᶠ x in Y.large, ∀ {t C : ℝ}, 0 < C → 2 * C ≤ s → Sits Y.toFibre ![t, (ℓ ^ j : ℕ) * C] x → (-C ≤ t → Deep 0 (e x)) ∧
      (t = n * l + 1 → ∀ w ∈ B, At Y {j} (Y.toric.move (1, turn n l) x) w → Deep (θ * (n * l)) (e x)) ∧
        (t = 1 → ∀ w, Spot r Y (fold n j) x w → w ∈ tile Γ U Z v → ball (θ * (n + c + 10)) ≤ (e x).lattice) := by
  obtain ⟨k, ek⟩ := Nat.exists_eq_add_of_le (show c + 3 ≤ n * l by omega)
  rify at lo hi big ek
  have pc := c.cast_nonneg (α := ℝ); have pn := n.cast_nonneg (α := ℝ)
  let P (z : Shtuka Cl n) := Close r (fold n j • z) ∧ ∃ g ∈ closure Z, ∃ u : SL(n, ℚ_[ℓ]), Placed {j} (u • turned l z) ∧ (g, v * turn n l * u⁻¹) ∈ B
  obtain ⟨x₀, tiny, tight⟩ : ∃ x₀, ‖log x₀‖₊ ≤ pw (m + n * l) ∧ ∀ z, P z → ‖(fold n j • z).log 0 1‖₊ ≤ pw (m + n * l) → Tight k (gap (fold n j • z) 0 1 - x₀) := by
    by_cases H : ∃ z, P z ∧ ‖(fold n j • z).log 0 1‖₊ ≤ pw (m + n * l); swap; · exact ⟨0, by simp, fun z a b => (H ⟨z, a, b⟩).elim⟩
    obtain ⟨z, a, b⟩ := H
    exact ⟨gap (fold n j • z) 0 1, by rwa [log_gap], fun w p _ => .of_height (le_of_mul_le_mul_left ((loss w z p a).trans (by
      rw [← pw_add, Leaf.negPower_le_negPower]; push_cast; linarith)) (Leaf.negPower_pos c))⟩
  let ξ (z : Shtuka Cl n) := (gap (fold n j • v⁻¹ • z) 0 1 - x₀) ((ℓ : ℚ_[ℓ])⁻¹ ^ k) - 1
  obtain ⟨_, an⟩ : ξ ∈ Leaf.analytic .univ := by
    convert sub_mem (mul_mem (add_mem (analytic_gap (r := k) (fold n j * v⁻¹.1) .univ (0, 1)) (one_mem _)) (algebraMap_mem _ (x₀ ((ℓ : ℚ_[ℓ])⁻¹ ^ k))⁻¹)) (one_mem _) using 1
    funext z; simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, Pi.one_apply, sub_add_cancel, mul_smul, ξ, Roots.sub_apply]; rfl
  obtain ⟨N, large⟩ := exists_nat_gt (n * l + (n + c + 10) : ℝ)
  obtain ⟨e, int, H⟩ := h.exists_piece 0 (N := N) pθ (Nat.cast_pos.1 (large.trans' (by positivity))) an (fun _ => (Roots.norm_apply_sub_one_lt ..).le) o cZ free
  have wide : θ * N ≤ θ * N * (s * (ℓ ^ j : ℕ)) := le_mul_of_one_le_right (by positivity) (mod_cast Nat.mul_pos h.pos (NeZero.pos _))
  refine ⟨(2 * (θ * N)) • ![((ℓ ^ j : ℕ) : ℝ), 1], e, by rw [map_smul]; convert int.mem using 3; simp [Divisor.std_apply, Divisor.term], ?_⟩
  filter_upwards [H, h.log_entry dist, ord_sits] with x H L ord t C pC le sits
  have pq : (0 : ℝ) < (ℓ ^ j : ℕ) := Nat.cast_pos.2 (NeZero.pos _)
  replace L (p : 0 < t) := L sits (Fin.forall_fin_two.2 ⟨p, mul_pos pq pC⟩)
  simp only [weight_term, ord sits, ite_true, Matrix.cons_val, max_eq_right (neg_nonpos.2 (mul_pos pq pC).le), max_eq_left (mul_pos pq pC).le] at H L
  generalize ((ℓ ^ j : ℕ) : ℝ) = q at H pq wide
  have least (l : -C ≤ t) (i : Fin n) : 2 * (θ * N) * (q * max (-t) 0 + 0) ≤ 2 * (θ * N) * (q * (if i = 0 then max (-t) 0 else max t 0) + if i = 0 then 0 else q * C) := by
    split; · rfl
    gcongr _ * ?_; grw [max_le (neg_le.1 l) pC.le, ← le_max_right t 0]; simp
  refine ⟨fun l => mul_zero θ ▸ H.2.1 0 (by grw [max_le (neg_le.1 l) pC.le, ← le]; exact le_of_eq (by ring)) (least l) fun _ _ _ _ _ =>
    .of_forall fun _ => Leaf.negPower_zero ▸ (Roots.norm_apply_sub_one_lt ..).le, fun e w mem lab => ?_, fun e => ?_⟩ <;> subst e <;> obtain ⟨co, L⟩ := L (by positivity)
  · refine H.2.1 _ (by rw [max_eq_right (by linarith)]; grw [← wide]; simp [pθ]; linarith) (least (by linarith)) fun γ i g z spot => ?_
    obtain rfl := tendsto_nhds_unique spot.leaf (by simpa [Y.pt_move] using lab.leaf)
    filter_upwards [L, spot.close, lab.placed] with a L cl pl
    replace L := (L _ cl).2
    simp only [mul_inv_rev, inv_inv, mul_smul, add_sub_cancel_right] at L cl
    have := (tight _ ⟨cl, _, z, w.2⁻¹ * γ.2⁻¹ * v * turn n l, by
      simpa [Y.pt_move, turned, mul_smul, show ∀ (u : SL(n, ℚ_[ℓ])) (z : Shtuka Cl n) b, (u • z).translate b = u • z.translate b from fun _ _ _ => Shtuka.translate_smul ..] using pl,
        by simpa [mul_assoc] using! inv γ i w mem⟩ L).log_eq
    refine le_of_mul_le_mul_left (this.ge.trans (le_trans ?_ ((negPower_anti (show k + n * l ≤ (m + n * l : ℝ) by linarith)).trans (pw_add ..).le))) (Leaf.negPower_pos k)
    rw [LinearMap.map_sub, log_gap]; exact Leaf.norm_sub_le' L tiny
  refine H.2.2 _ (by grw [← wide]; gcongr; linarith) co fun γ i g z spot => ?_
  filter_upwards [L, spot.close] with a L cl
  replace L := (L _ cl).1
  simp only [mul_inv_rev, inv_inv, mul_smul] at L
  refine le_of_not_ge fun small => ?_
  have := (Tight.log_eq (small.trans (negPower_anti (by linarith)))).trans_le (mul_le_mul' le_rfl small)
  rw [LinearMap.map_sub, log_gap, ← pw_add] at this
  replace := (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le_max this tiny)
  rw [sub_add_cancel] at this
  obtain z | z := le_max_iff.1 (L.trans this) <;> linarith [Leaf.negPower_le_negPower.1 z]

end SteinbergForms.Canonical.Graph
