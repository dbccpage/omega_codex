import Gln.GaussianModel.FormsAsCovers.NearClass.ProductWithLine.Defs

namespace FormsAsCovers.Tests
open Grand Grand.Variety GaussianFoundations.Laurent QuaternionForms Filter Topology Sec
variable {K P P' E E' : Type} [OpField K] {d d' : ℕ} [AddCommGroup E] [Module ℚ E] [AddCommGroup E'] [Module ℚ E'] {X : Variety K E d}

theorem Sec.exists_const_fraction {Q N s} {n : ℕ} (p : 0 ≤ N) (l : 2 ^ n * Rk (X.Γ N) ((X.Γ (Q + N)).comap (X.act s)) < Rk (X.Γ N) ⊥) :
    ∃ (σ : X.Limˣ) (c : UltraPower K late), σ.1 ∈ X.𝒜 N ∧ ‖c‖ ≤ (2 ^ n)⁻¹ ∧ s * (σ - emb _ _ c) ∈ X.𝒜 (Q + N) := by
  obtain ⟨b, q, m, e, r, z⟩ := exists_greatest (fun _ : Unit => ![-s, 1]) ![N, Q + N] 0
  obtain ⟨c, k, u⟩ := exists_isUnit_add (UltraPower K late) (b 0)
  have small : ‖q‖ ≤ (2 ^ n)⁻¹ := le_of_not_ge fun big => l.not_ge <| by
    obtain ⟨c, -, r, e⟩ := exists_half X N n
    grw [← e, reach_const_le (r ▸ big), reach, Rk.map_bot, ← Rk.self_inf _ (.comap (X.act s) _)]
    gcongr 2 ^ n * Rk _ ?_
    exact fun ξ m => z ![ξ, s • ξ] (Fin.forall_fin_two.2 m) (by simp)
  have : s * b 0 = b 1 := by simpa [neg_add_eq_zero] using e ()
  exact ⟨u.unit, c, add_mem (m 0) (X.𝒜_mono p (X.const_mem c)), by linarith, by simpa [this] using m 1⟩

theorem Sec.map_emb_const {Y : Pads K E'} {e} (f : X.Hom Y e) (c : UltraPower K late) : UltraPower.map late f.hom (emb _ _ c) = emb _ Y.Lim c := by
  obtain ⟨c, rfl⟩ := UltraPower.mk_surjective late c
  simp [emb_mk, f.const]

variable {T : Tower K d P} {T' : Tower K d' P'} {π : P' → P} (h : T.Hom T' π)

theorem Tower.IsNarrow.maps_of_fraction {N D Q} (thin : T.IsNarrow N) (q : T.Near D Q) {J : ℕ → ℕ} (top : Tendsto J late atTop) {s : T.Ring}
    (f : ∀ n, ∃ (σ : (T.X n).Limˣ) (c : UltraPower K late), σ.1 ∈ (T.X n).𝒜 (N n) ∧ ‖c‖ ≤ (2 ^ J n)⁻¹ ∧ s n * (σ - emb _ _ c) ∈ (T.X n).𝒜 (Q n + N n)) : T.Maps Q s := by
  choose σ c mσ small mb using f
  have b := maps_small (T := T) (t := fun n => emb _ _ (c n)) top (fun n R => by
    obtain ⟨f, -, k, e⟩ := exists_half (T.X n) R (J n)
    exact (mul_le_mul_right (reach_const_le (q := emb _ _ f) (by rw [norm_map, k]; exact small n)) _).trans e.le) (-s) Q
  have := ((thin.maps q mb).sub b).mul (thin.inv mσ) T.zero
  rw [add_zero] at this
  refine (congrArg (T.Maps Q) (funext fun n => ?_)).mp this
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.neg_apply]
  rw [neg_mul, sub_neg_eq_add, ← mul_add, sub_add_cancel, Units.mul_inv_cancel_right]

theorem Tower.Hom.ring_apply (s n) : h.ring s n = UltraPower.map late (h.map n).hom (s n) := rfl

theorem Tower.Hom.mem_sec {D s} (m : s ∈ T.sec D) : h.ring s ∈ T'.sec (D ∘ π) := by
  obtain rfl | ⟨U, Q, q, le, m⟩ := m
  · exact .inl (map_zero _)
  refine .inr ⟨_, _, h.near q, fun _ => le _, ?_⟩
  obtain ⟨H, N, anti, good, lim⟩ := h.narrow
  obtain ⟨J, top, f⟩ := exists_slow (F := fun n j => ∃ (σ : (T.X n).Limˣ) (c : UltraPower K late), σ.1 ∈ (T.X n).𝒜 (N j n) ∧ ‖c‖ ≤ (2 ^ j)⁻¹ ∧
      s n * (σ - emb _ _ c) ∈ (T.X n).𝒜 (Q n + N j n)) (fun n => ⟨1, 1, one_mem_𝒜 ((good 0).2.1 n), by simp⟩) fun j => by
    filter_upwards [(ENNReal.Tendsto.const_mul (a := 2 ^ j) (m (good j).1).comap (by simp)).eventually_lt
      (ENNReal.tendsto_ofReal (T.tendsto (good j).1)) (by simpa using (good j).2.2)] with n k
    exact exists_const_fraction ((good j).2.1 n) (by rwa [Rk_Γ])
  have thin : T'.IsNarrow fun n G => N (J n) n (G.comp (h.f n)) := fun U R r => ENNReal.tendsto_nhds_zero.2 fun ε p => by
    obtain ⟨j, l⟩ := ((ENNReal.tendsto_ofReal ((lim _ _ r).sub_const (T'.vol U))).eventually_lt_const (u := ε) (by simpa)).exists
    filter_upwards [top.eventually_ge_atTop j,
      (tendsto_Rk (T'.add (h.near (good j).1) r) r fun n _ => le_add_of_nonneg_left ((good j).2.1 n _)).eventually_le_const l] with n k l
    exact le_trans (Rk.mono_left ((T'.X n).Γ_mono fun G => (add_comm ..).trans_le (add_le_add (anti k n _) le_rfl))) l
  refine thin.maps_of_fraction (h.near q) top fun n => ?_
  obtain ⟨σ, c, a, small, b⟩ := f n
  replace b := (h.map n).mem b
  rw [map_mul, map_sub, map_emb_const] at b
  obtain ⟨τ, e⟩ := σ.isUnit.map (UltraPower.map late (h.map n).hom)
  refine ⟨τ, c, ?_⟩
  rw [e, ring_apply]; exact ⟨(h.map n).mem a, small, b⟩

end FormsAsCovers.Tests
