import Gln.GaussianModel.SteinbergForms.Local.ChartDefs
import Gln.GaussianModel.SteinbergForms.Local.TubeComparison

noncomputable section
namespace SteinbergForms.Local
open SteinbergRankThree SteinbergRankThree.Half Filter Topology Set
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf hiding Tame
open SteinbergForms.Leaf.Roots
variable [SteinbergRankThree.Datum] {n : ℕ} {I : Type} {l : Filter I}

variable (l) in
def asymptoticPairs : Subalgebra ℂ_[ℓ] (Bool × I → ℂ_[ℓ]) where
  carrier := {f | (∃ M, ∀ s, ‖f s‖ ≤ M) ∧ Tendsto (fun i => f (true, i) - f (false, i)) l (𝓝 0)}
  algebraMap_mem' c := ⟨⟨‖c‖, fun _ => le_rfl⟩, by simp [tendsto_const_nhds]⟩
  add_mem' := fun ⟨⟨_, a⟩, h⟩ ⟨⟨_, b⟩, k⟩ => ⟨⟨_, fun s => norm_add_le_of_le (a s) (b s)⟩, by simpa [add_sub_add_comm] using h.add k⟩
  mul_mem' := fun ⟨⟨_, a⟩, h⟩ ⟨⟨_, b⟩, k⟩ => ⟨⟨_, fun s => norm_mul_le_of_le (a s) (b s)⟩, by
    convert (h.zero_mul_isBoundedUnder_le (isBoundedUnder_of ⟨_, fun i => b (true, i)⟩)).add (k.zero_mul_isBoundedUnder_le (isBoundedUnder_of ⟨_, fun i => a (false, i)⟩)) using 2
    exacts [by simp only [Pi.mul_apply]; ring, by simp]⟩

theorem isMap_id_univ : IsMap (asymptoticPairs l) (asymptoticPairs l) univ univ id := ⟨mapsTo_id _, fun _ m => let ⟨_, b⟩ := m.1; limits.of_mem m fun s _ => b s⟩

theorem IsAbs.eventually_max_eq_of_asymptoticPairs {ρ} (h : IsAbs (asymptoticPairs l) univ ρ) {ε} (p : 0 < ε) : ∀ᶠ i in l, max (ρ (true, i)) ε = max (ρ (false, i)) ε := by
  obtain ⟨g, m, e⟩ := h.exists_mem p
  filter_upwards [(tendsto_norm_zero.comp m.2).eventually_le_const p] with i k
  rw [← e _ trivial, ← e _ trivial, max_of_near k]

variable [NeZero n]

theorem Tame.shift {Y : Set (Shtuka Cl n)} (h : Tame Y) {r} (p : 0 < r) :
    ∀ᶠ C in atTop, ∀ D, ∃ δ > 0, ∀ z ∈ Y, ∀ y ∈ Y, ‖z.entry - y.entry‖ ≤ δ → Shift C D (tube z r) (tube y r) := by
  obtain ⟨ε, N, e0, e1⟩ := (h.near.and (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨⟨R, R1, b⟩, c, c0, lo⟩ := And.intro h.bdd h.le_base
  filter_upwards [h.close p e0, eventually_ge_atTop 0] with C cl C0 D
  let I := (Bool → Y) × {x : Pt (Fin n) // ‖x‖ ≤ max ε R}
  let l : Filter I := comap (fun i => (i.1 true).1.entry - (i.1 false).1.entry) (𝓝 0)
  let z (s : Bool × I) := (s.2.1 s.1).1
  have Z (s) : z s ∈ Y := (s.2.1 s.1).2
  have F (i j) : Family (asymptoticPairs l) univ fun s => up ((z s).entry i j) := by
    refine ⟨⟨R, R1, fun s _ => by grw [norm_up, entry_le, b _ (Z s)]⟩, fun a _ o => ⟨fun s => up ((z s).entry i j) a, ⟨⟨1, by simp⟩, ?_⟩, by simp [o.le]⟩⟩
    refine tendsto_zero_iff_norm_tendsto_zero.2 (((tendsto_value Cl a).comp (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_comap : Tendsto _ l _) i) j)).congr fun _ => ?_)
    simp only [Function.comp, Pi.sub_apply, norm_sub_apply, up_apply, ← map_sub, norm_toC, z]
  have X (i) : Family (asymptoticPairs l) univ fun s => s.2.2.1 i := ⟨⟨_, max_lt e1 R1, fun s _ => (norm_le_pi_norm _ i).trans s.2.2.2⟩,
    fun a _ o => ⟨fun s => s.2.2.1 i a, ⟨⟨1, by simp⟩, by simp [tendsto_const_nhds]⟩, by simp [o.le]⟩⟩
  have FB : Family (asymptoticPairs l) univ fun s => (z s).base := by simpa using Shtuka.family_base (A := asymptoticPairs l) (Y := univ) (z := fun s => (z s).up) (by simpa using F)
  obtain ⟨g, m, e⟩ := (isAbs_family FB).exists_mem (half_pos c0)
  replace e (s) := (max_eq_max.1 (e s trivial)).resolve_right fun k => by linarith [k.2, lo _ (Z s)]
  have gi (s) : ‖(g s)⁻¹‖ ≤ c⁻¹ := by rw [norm_inv, e]; exact inv_anti₀ c0 (lo _ (Z s))
  have inv : g⁻¹ ∈ asymptoticPairs l := ⟨⟨_, gi⟩, (m.2.zero_mul_isBoundedUnder_le (isBoundedUnder_of ⟨_, fun i =>
    (norm_neg _).trans_le (norm_mul_le_of_le (gi (true, i)) (gi (false, i)))⟩)).congr fun i => by
      have this (s) : g s ≠ 0 := norm_pos_iff.1 (e s ▸ c0.trans_le (lo _ (Z s)))
      simp only [Pi.inv_apply]; field_simp [this]; ring⟩
  have A (j) := (isAbs_leg (f := fun s => cofactorNumerator (z s) s.2.2 j) FB c0 (fun s _ => lo _ (Z s)) (isMap_id_univ.mem _ inv) (by simp [e]) isMap_id_univ
    (sum_mem_families fun i => mul_mem_families (adjugate_mem_families F j i) (fn_mem (X i)))).eventually_max_eq_of_asymptoticPairs (p_rpow_pos (-(D / r)))
  have B (i i' j) := (isAbs_norm (A := asymptoticPairs l) (Y := univ) (f := fun s => wedge (z s) s.2.2 i i' j) (by
    simpa only [log_up, wedge, Shtuka.log] using limits.sub (limits.mul (limits.log (F i j)) (limits.log (X i'))) (limits.mul (limits.log (F i' j)) (limits.log (X i))))).eventually_max_eq_of_asymptoticPairs (p_rpow_pos (-D))
  obtain ⟨δ, d, H⟩ := (Metric.nhds_basis_closedBall.comap _).eventually_iff.1 ((eventually_all.2 A).and (eventually_all.2 fun i => eventually_all.2 fun i' => eventually_all.2 (B i i')))
  refine ⟨_, lt_min d e0, fun u mu v mv k s ⟨s0, sD⟩ x i => ?_⟩
  rw [le_min_iff] at k
  obtain ⟨w, w1, o⟩ := cl u mu x (antitone_tube _ p (by linarith) i)
  obtain ⟨A, B⟩ := @H (fun t => bif t then ⟨u, mu⟩ else ⟨v, mv⟩, ⟨x, by
    simpa only [sub_add_cancel] using add_le (le_max_of_le_left o) (le_max_of_le_right ((norm_columnCombination_le u w1).trans (b u mu)))⟩) (mem_closedBall_zero_iff.2 k.1)
  replace i := (antitone_tube _ p (show s ≤ s + C by linarith) i).2
  refine ⟨N v mv x ⟨w, w1, ?_⟩, fun a a' j => (le_max_left ..).trans ((B a a' j).ge.trans (max_le (i.1 ..) (by simpa))),
    fun j => (le_max_left ..).trans ((A j).ge.trans (max_le (i.2 j) (p_rpow_le.2 (by grw [sD]))))⟩
  rw [← sub_add_sub_cancel x (columnSpanMap u w)]
  refine add_le o ((pi_norm_le_iff_of_nonempty _).2 fun a => ?_)
  simp only [Pi.sub_apply, columnCombination_apply, ← Finset.sum_sub_distrib, ← smul_sub, ← up.map_sub]
  exact sum_le e0.le fun j _ => (smul_le ((norm_le_pi_norm w j).trans w1) _).trans ((norm_up _).trans_le ((norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ a).trans k.2)))

end SteinbergForms.Local
