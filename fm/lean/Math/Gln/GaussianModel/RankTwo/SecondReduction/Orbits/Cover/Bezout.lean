import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Cover.BezoutForWindows
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Cover.Torsion

noncomputable section
namespace RankTwoForms.Points.Far.Chart
open GaussianFoundations Maass Lattices Planes Filter Topology Finset RankTwoForms.Integers.Orbits
open GaussianFoundations.Motives (Qbar)
open Angle (Jordan tile node jordan_tile jordan_univ volume_tile)
open MeasureTheory (volume)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} [Sheaves L] [Places L] {F : Far W} [F.Principal] [Countable F.I] {α 𝔸 : Type} [Zero 𝔸]
  {ε M M' c σ : ℝ} {v : ℕ} {A : F.Pt → F.K.Sub Unit} {g : G} {P : F.Chart} {B : Bounds} {𝒜 : Leaf.Polys τ F.K.Res} {o : 𝔸 → F.I → Qbar}
  (e : P.Agrees 𝒜) (O : F.Origins o)

theorem bezout_of_windows {x : Row α P.low} {w D} {J : Adele → F.K.Res.Sub (Fin v)} {f : Adele → ℝ} (off : ∀ z, On P.low.sitesᶜ (A z))
    (col : ∀ θ, P.Collision w D (onLeaf A g w θ) x) (p : 0 < ε) (t : Thin ε D) (m : mass D + 2 * M ≤ M')
    (h : ∀ V ∈ Set.Icc (v : ℝ) (v + mass D), P.RankLe A g V M' (σ * V + c) ε) (s : ∀ θ, P.Stable (J θ)) (cont : Continuous f)
    (k : ∀ θ ∈ Adele.cell 1, ∀ b < f θ, ∃ a ∈ Set.Icc 0 (mass D),
      b + σ * a + exc (x.window _ (onLeaf A g w θ) D (a + 1) v) (J θ) ≤ x.count (onLeaf A g w θ) D a) :
    (P.cover e O).Bezout (fun θ a => ValuedField.red (onLeaf A g o θ a)) J M (σ * v + c - ∫ θ in Adele.cell 1, f θ) := fun turn η q => by
  have q' : 0 < η / 3 := by positivity
  filter_upwards [P.eventually_forall_bound off v.cast_nonneg q' h, (tendsto_sum_steps cont).eventually_const_le (sub_lt_self _ q'), eventually_gt_atTop 0] with d h sum pos
  filter_upwards [Ioo_mem_nhdsGT p] with δ δ' S n mass'
  have k (r : ℕ) : ∃ a ∈ Set.Icc 0 (mass D), r < d → f (node d r) - η / 3 + σ * a + exc (x.window _ (onLeaf A g w (node d r)) D (a + 1) v) (J (node d r)) ≤
      x.count (onLeaf A g w (node d r)) D a := by
    by_cases l : r < d
    · simpa only [l, true_imp_iff] using k (node d r) (Angle.node_mem d r) _ (sub_lt_self _ q')
    · exact ⟨0, ⟨le_rfl, mass_nonneg t.nonneg⟩, fun k => (l k).elim⟩
  choose a i k using k
  let plan : P.ArcOrbitConfiguration α 𝔸 ε M' d A g := ⟨fun _ => x, fun _ => w, fun _ => D, o, S, turn, δ, fun _ => col _, fun _ => t, O.int,
    fun a m => O.zero ▸ O.apart (ne_of_mem_of_not_mem m n), ⟨δ'.1.le, δ'.2.le⟩, fun _ => by linarith⟩
  have key := plan.windows off (v := v) (fun r => (i r).1) (fun r => (i r).2.trans (plan.le r)) (h _ (by simpa using sum_steps_mem i))
  have step := (excess_inf_inf_le_sum_excess (range d) (fun r => (P.arc 0 (tile d r) v (Fin v) ⊔ x.window _ (onLeaf A g w (node d r)) D (a r + 1) v) ⊓ P.outer _ δ d A g o S turn r)
    fun r => (P.arc 0 (tile d r) v (Fin v) ⊔ J (node d r)) ⊓ P.outer _ δ d A g o S turn r).trans <|
    sum_le_sum (g := fun r : ℕ => exc (x.window _ (onLeaf A g w (node d r)) D (a r + 1) v) (J (node d r)) / d) fun r m => (excess_inf_right_le ..).trans <| by
      have u := (s (node d r)).excess_top_sup_arc_eq_count_div v.cast_nonneg (by simp) (mem_range.1 m)
      have w := (((col (node d r)).stable_window (κ := Fin v) (add_nonneg (i r).1 zero_le_one) v.cast_nonneg (by simp)).sup (s (node d r))).excess_top_sup_arc_eq_count_div v.cast_nonneg (by simp) (mem_range.1 m)
      simp only [Acts.count, P.low.res.deep_eq_bot (κ := Fin v) (a := v) (by simp), sup_bot_eq, excess_of_ge₂ le_top] at u w
      rw [exc, exc, ← sup_sup_distrib_left, sup_comm, sup_comm (P.arc ..)]; exact le_of_eq (by linear_combination u - w)
  have := sum_le_sum fun r m => div_le_div_of_nonneg_right (k r (mem_range.1 m)) d.cast_nonneg
  simp only [add_div, sub_div, sum_add_distrib, sum_sub_distrib, mul_div_assoc, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
    mul_div_cancel₀ _ (show (d : ℝ) ≠ 0 by positivity)] at this
  simp only [cover_arc, O.zero, max_eq_left δ'.1.le, max_eq_left (Nat.cast_nonneg (α := ℝ) v)]
  refine ((excess_triangle₄ ..).trans (add_le_add (le_sub_iff_add_le.2 key) step)).trans ?_
  dsimp only [plan]; linarith

variable (h : P.System A B) {x : Row ℕ P.low} (pt : ∀ k i, x.pt k i = k * intEmb (F.p i.1).gen / P.c i.1)
include h pt

theorem bezout_torsion {D} (p : 0 < ε) (t : Thin ε D) (m : mass D + 2 * M ≤ M') (k : ∀ V ∈ Set.Icc (v : ℝ) (v + mass D), P.RankLe A g V M' (rank A g * V + c) ε) :
    (P.cover e O).Bezout (fun θ a => ValuedField.red (onLeaf A g o θ a)) (v := v) (fun _ => ⊤) M
      (rank A g * v + c - ∫ θ in Adele.cell 1, x.torsion (fun k => A (F.fixed (g * slide θ) k)) D (rank A g)) :=
  bezout_of_windows e O (system_off h) (fun _ => collision_fixed h pt t.nonneg _) p t m k (fun _ _ _ => by simp) ((circle h pt g).continuous_torsion t.nonneg)
    fun θ _ _ l => by simpa only [excess_eq_zero₂.2 le_top, add_zero] using! (collision_fixed h pt t.nonneg (g * slide θ)).exists_count (rank_nonneg h g) l

theorem stable_fixed (g) (v : ℕ) : P.Stable (x.jets (Fin v) (fun k => A (F.fixed g k)) v) :=
  stable_jets (collision_fixed h pt le_rfl g) (σ := rank A g) (by simpa using (circle h pt g).hasJets 0) v.cast_nonneg (by simp)

theorem pure_jets (g) (v : ℕ) : ∀ T ∈ (P.cover e O).ring v, ∀ y ∈ x.jets (Fin v) (fun k => A (F.fixed g k)) v, T y ∈ x.jets (Fin v) (fun k => A (F.fixed g k)) v :=
  fun _ ⟨_, t, e⟩ _ m => e ▸ Lin.Map.mem_preimage.1 (stable_fixed h pt g v t m)

theorem bezout_jets (g) (v : ℕ) (M) : (P.cover e O).Bezout (fun θ a => ValuedField.red (onLeaf A g o θ a))
    (fun θ => x.jets (Fin v) (fun k => A (F.fixed (g * slide θ) k)) v) M (rank A g * v + B.b) := fun turn η p => by
  have c := circle h pt g
  have q : 0 < η / 5 := by positivity
  obtain ⟨N, near, two⟩ := ((eventually_fineOrdersLargeMass_iff.1 (c.uniform (κ := Fin v) v.cast_nonneg (by simp) q Adele.cellSize)).and (eventually_ge_atTop 2)).exists
  have := fine_neBot (α := ℕ) (zero_le_two.trans two)
  obtain ⟨ω, w, small⟩ := exists_pos_mul_lt q N
  have fit := Row.eventually_forall_ball (l := 𝓝[>] 0) (P := fun ε θ => ∀ D, Thin ε D → mass D = N → totalRankDeviation (fun k => A (F.fixed (g * slide θ) k)) D (rank A g) ≤ 2 * (η / 5))
    (fun θ => ((eventually_totalRankDeviation (M := N) c.mem (c.tendsto_rk θ) q).prod_mk (c.eventually_near θ w)).mono fun _ ⟨e, n⟩ D t m => by
      linarith [e D t m.le, m ▸ totalRankDeviation_le_add (σ := rank A g) t.nonneg fun k _ => n k]) Adele.cellSize
  have r := B.order_pos (max (N + 2 * M) (v + N)) q
  obtain ⟨D, near', fit', t, rfl⟩ := (near.and ((eventually_fine.2 (fit.mono fun _ f D t m θ i => f θ i D t m)).and (fine_thin r))).exists
  have := bezout_of_windows e O (M := M) (σ := rank A g) (c := B.b + η / 5) (f := fun _ => -3 * (η / 5)) (g := g) (system_off h) (fun _ => collision_fixed h pt t.nonneg _) r t
    (le_max_left ..) (fun V m => add_assoc (_ * V) .. ▸ h.rankLe g q ⟨v.cast_nonneg.trans m.1, m.2.trans (le_max_right ..)⟩) (fun θ => stable_fixed h pt (g * slide θ) v) continuous_const
    (fun θ i b l => ⟨mass D / 2 - 1, ⟨by linarith, by linarith⟩, by
      have z := t.nonneg
      replace i := mem_closedBall_zero_iff.1 (cell_subset_ball i)
      have total : rank A g * mass D - 2 * (η / 5) ≤ x.count (fun k => A (F.fixed (g * slide θ) k)) D (mass D) := by
        grw [← fit' θ i, x.count_of_mass_le (c.on θ) z le_rfl, mass, totalRankDeviation, mul_sum, ← sum_sub_distrib]
        exact sum_le_sum fun k _ => by nlinarith [Real.sub_le_dist (rk (A (F.fixed (g * slide θ) k))) (1 - rank A g), (t k).1]
      have := (x.isIdeal_fibre (c.on θ) z).chord (a := 0) (b := mass D / 2 - 1) (s := mass D) le_rfl (by linarith) (by linarith)
      rw [sub_add_cancel]
      suffices rank A g * (mass D / 2 - 1) - 2 * (η / 5) ≤ x.count (fun k => A (F.fixed (g * slide θ) k)) D (mass D / 2 - 1) from
        (add_le_add le_rfl ((excess_le_dist₂ ..).trans (near' θ i))).trans (le_trans (by linarith) this)
      simp only [Row.count, Acts.count_zero] at this total ⊢
      exact le_of_mul_le_mul_left (a := mass D) (by nlinarith) (by linarith)⟩) turn _ q
  exact this.mono fun _ h => h.mono fun _ h s a b => (h s a b).trans_eq (by simp; ring)

end RankTwoForms.Points.Far.Chart
