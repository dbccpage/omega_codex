import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.ToricVolumes
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.FiniteRows
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.Toric
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Dimension.Projection
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Main

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal
open Grand.Volume (vol)
open Grand.Toric (points seg)
variable {K F E σ : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] [Module ℚ E] [Fintype σ] {D d : ℕ} {P Q : Val E → ℝ}

theorem vol_add_smul_le (Y : Numbers E D) (pos : 0 < D) (p : IsPolytope P) (q : IsPolytope Q) {δ : ℚ} (z : 0 ≤ δ) (l : δ ≤ 1) : vol Y (P + (δ : ℝ) • Q) ≤ vol Y P + δ * vol Y (P + Q) := by
  have e (t : ℝ) : Y.num ((Chow.of P + t • Chow.of Q) ^ D) = ∑ i ∈ .range (D + 1), t ^ (D - i) * (D.choose i * Y.num (Chow.of P ^ i * Chow.of Q ^ (D - i))) := by
    simp only [add_pow, map_sum, smul_pow, mul_smul_comm, ← nsmul_eq_mul', map_nsmul, map_smul]
    exact Finset.sum_congr rfl fun _ _ => by simp only [nsmul_eq_mul, smul_eq_mul]; ring
  have one := e 1
  have n (i) (h : i ≤ D) := mul_nonneg (D.choose i).cast_nonneg (Powers.num_pow_mul_pow_nonneg Y p q (i := i) (j := D - i) (by omega))
  simp only [one_smul, one_pow, one_mul] at one
  simp only [vol, ← mul_div_assoc, ← add_div]; gcongr
  rw [Chow.of_add p.toric (q.ratCast_smul z).toric, Chow.of_add p.toric q.toric, Chow.of_ratCast_smul q.toric, e, one, Finset.sum_range_succ, Finset.sum_range_succ, mul_add, Finset.mul_sum,
    add_comm (Y.num _)]
  refine add_le_add (le_add_of_le_of_nonneg (Finset.sum_le_sum fun i m => ?_) (mul_nonneg (mod_cast z) (n _ le_rfl))) (by simp)
  rw [Finset.mem_range] at m
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (mod_cast z) (mod_cast l) (by omega)) (n i m.le)

theorem Tower.IsToric.exists_cube [NeZero d] [Nonempty σ] {X : Tower K F late σ d} {Y : Numbers E D} {H : Polar σ d Y} {x} (h : X.IsToric H x) (dim : D = d * Fintype.card σ) :
    ∃ ψ v, Long.HasCube X x ψ v := by
  subst dim
  have pos := mul_pos (NeZero.pos d) (Fintype.card_pos (α := σ))
  have one : Pos (1 : σ → ℚ) := fun _ => one_pos
  have body (n) (e : ℚ) : H.body n (fun _ => e) = (e : ℝ) • H.body n 1 := by rw [← H.body_smul]; congr; simp [funext_iff]
  obtain ⟨k, big⟩ := ((H.tendsto one).eventually_const_lt (mul_pos H.v_pos (one.monomial d))).exists
  obtain ⟨ψ, mem, big⟩ := Long.exists_edges Y pos (H.isPolytope one.le k) big
  have p := Lower.isPolytope_cube ψ
  have z := Lower.cube_nonneg ψ
  obtain ⟨N, N0, le⟩ : ∃ N > (0 : ℚ), Lower.cube ψ ≤ (N : ℝ) • H.body k 1 := ⟨_, Nat.cast_pos.2 pos,
    (Finset.sum_le_card_nsmul _ _ (H.body k 1) fun j _ G => max_le (mem j G) (H.body_nonneg one.le k G)).trans_eq (by rw [Rat.cast_natCast, Nat.cast_smul_eq_nsmul, Finset.card_fin])⟩
  have cast (j : ℕ) : j • ∑ i, seg (ψ i) = ((j : ℚ) : ℝ) • Lower.cube ψ := by rw [Rat.cast_natCast, Nat.cast_smul_eq_nsmul]; rfl
  refine ⟨ψ, _, h.scalar, big, fun {e} e0 => ⟨e, e0, (h.origin (a := fun _ => e) fun _ => e0.le).imp fun c m i q l => m k _ fun G => ?narrow⟩, fun {ε} e0 => ?_, fun {j e u} e0 u0 l => ?_⟩
  case narrow => rw [body]; exact (Val.map_rat ..).trans_le ((mul_le_mul_of_nonneg_left (mem i G) (mod_cast l.1)).trans (mul_le_mul_of_nonneg_right (Rat.cast_le.2 l.2) (H.body_nonneg one.le k G)))
  · have wide : Pos fun _ : σ => N + 1 := fun _ => by positivity
    obtain ⟨δ, δ0, l⟩ := exists_pos_mul_lt e0 (H.v * monomial d (fun _ : σ => N + 1) + 1)
    obtain ⟨q, q0, lt⟩ := exists_pos_rat_lt (lt_min δ0 one_pos)
    refine ⟨q, q0, fun j j0 S sub f => ?_⟩
    lift S to Finset E using f
    refine h.upper (p.ratCast_smul j.cast_nonneg) (cast j ▸ sub) (fun _ => by positivity) ?_
    filter_upwards [eventually_ge_atTop k, (H.tendsto wide).eventually_le_const (lt_add_one _)] with n kn bound
    have b := H.isPolytope one.le n
    replace bound := (Lower.vol_mono Y (p.add b) (H.isPolytope wide.le n) (by
      rw [body, Rat.cast_add, add_smul, Rat.cast_one, one_smul]; exact add_le_add (le.trans (smul_le_smul_of_nonneg_left (H.body_mono one.le kn) (by positivity))) le_rfl)).trans bound
    rw [body, Rat.cast_mul, mul_smul, ← smul_add, Powers.Vol.vol_smul Y (p.add (b.ratCast_smul q0.le)), mul_comm, Rat.cast_natCast]; gcongr
    have := mul_pos H.v_pos (wide.monomial d)
    grw [vol_add_smul_le Y pos p b q0.le (mod_cast (lt.trans_le (min_le_right ..)).le), bound, lt, min_le_left]; linarith
  obtain ⟨m, lt⟩ := pow_unbounded_of_one_lt (j * N / e) one_lt_two
  have c0 : (0 : ℚ) ≤ j / 2 ^ m := by positivity
  have z' := smul_nonneg (Rat.cast_nonneg (K := ℝ) |>.2 c0) z
  obtain ⟨C, f, eq⟩ := exists_tiles (p.ratCast_smul c0) z' m
  rw [smul_smul, ← Rat.cast_mul, mul_div_cancel₀ _ (by positivity)] at eq
  refine ⟨C, by rw [cast, ← eq]; exact subset_add_left C fun G => (map_zero G).trans_le (z' G), f, fun c => ?_⟩
  lift C to Finset E using f
  refine h.lower (n := k) (p.ratCast_smul j.cast_nonneg) (eq.ge.trans (add_subset_add_left fun φ i => show Toric.lin φ ≤ H.body k _ from le_trans (b := (((j : ℚ) / 2 ^ m : ℚ) : ℝ) • Lower.cube ψ) i ?_)) (fun _ => e0) u0
    (by rwa [Powers.Vol.vol_smul Y p, Rat.cast_natCast, mul_comm])
  refine (smul_le_smul_of_nonneg_left le (Rat.cast_nonneg.2 c0)).trans ?_
  rw [body, smul_smul, ← Rat.cast_mul]
  exact smul_le_smul_of_nonneg_right (Rat.cast_le.2 (by rw [div_lt_iff₀ e0] at lt; rw [div_mul_eq_mul_div, div_le_iff₀' (by positivity)]; exact lt.le)) (H.body_nonneg one.le k)

end FormsAsCovers.Blur.True
