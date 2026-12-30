import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Lines.DenseResidues
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Lines.SchwarzForRows

noncomputable section

namespace FormsAsCovers.Blur.Thick.Lines
open Grand GaussianFoundations.Galois Maass Filter Topology Finset 𝔸 FormsAsCovers.Blur.Gauss
open GaussianFoundations hiding Spot
open Far hiding res
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Integers (constants)
open GaussianFoundations.Laurent (Op)
open scoped BigOperators

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {σ : Type} [Fintype σ] [DecidableEq σ] {β : Set (GL (Fin n) 𝔸)} {γ : GL (Fin n) 𝔸} {C δ : ℝ}
  (two : 2 ≤ frank n) (card : Fintype.card σ + 1 = frank n) (𝓖 : Setting L n) (lin : γ ∈ linearGL n) (det : absDet γ = 1) (C0 : 0 < C) (pos : 0 < δ)
include two card lin det C0 pos

set_option maxHeartbeats 800000 in
theorem exists_schwarz (le : δ ≤ 1 / 20) : ∃ c > 0, ∀ (θ : Pos), ∀ R > 0, ∀ (ι : Type) [Fintype ι] (row : ι → Op (Sht (matrices L) n)), 1 ∈ Set.range row →
    Sized 𝓖 c (θ * R ^ n) (.range row) → ∀ f, Sht.HasValues (Op.null fun _ : Unit => row) f → ∃ T : Set Site, T.Countable ∧ ∀ᶠ b in batchFilter L σ β γ C R,
      ∀ K : L.Sub Unit, On Tᶜ K → ∀ X, 𝔼 ω, (b.v.depth θ).miss (b.value f ω ⊔ K.pow ι) X ≤
        C * 𝔼 ω, (b.v.depth θ).miss (b.read f ω ⊔ K.pow ι) X + (3 + C * (1 + 61 * Fintype.card σ)) * δ * Gauss.corank₃ K := by
  obtain ⟨c, c0, h⟩ := exists_obeys two 𝓖 lin det pos le
  refine ⟨c, c0, fun θ R R0 ι _ row one sized f v => ?_⟩
  have t0 := θ.2
  obtain ⟨e, gap, h⟩ := h _ (by positivity) ι row one sized
  have rank := (Gauss.corank_eq_exc_top _).trans (excess_null_eq_one row one)
  obtain ⟨g, ⟨T, count, ν, ν1, U, mem, obeys⟩, eq⟩ := (h.and (eventually_countable_forall.2 fun x : ℕ × ℕ × (Fin n → Qbar) =>
    e.eventually_gap (constants L).incl (modelOn L γ x.1 x.2.1 x.2.2) (frob L (Real.log x.2.1) (f ⟨γ * shrink n x.1, x.2.2⟩)))).exists
  obtain ⟨T', count', on⟩ := exists_sites σ β γ C R v
  refine ⟨_, count.union count', ?_⟩
  have near := (v.tendsto e).eventually_le_const gap
  filter_upwards [on, eventually_error_le pos, eventually_generic card mem, eventually_left card (near.and (eventually_rk v pos)), eventually_lift card near,
    tendsto_ratio.eventually_ge_atTop (((2 * R) ^ n + 4 * ν / δ ^ 4) / δ),
    eventually_stages.2 (stages_side (P := (· ∈ Nat.cast '' _)) (mem_of_superset obeys (Set.subset_preimage_image (Nat.cast : ℕ → ℝ) _)))]
    with b on error generic left lift room ⟨k, obeys, side⟩ K off X
  have p0 := b.S.p.2.pos; have := b.S.one_le; have := b.v.ε.depth_pos
  replace obeys := obeys ((b.S.p : ℕ) ^ b.v.level) (by positivity)
  have : Nonempty b.S.grid.P := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero fun z => b.S.many.not_gt (by
    rw [z, Nat.cast_zero, mul_zero]; exact pow_pos (lt_of_lt_of_le (by positivity) b.S.side.1) _))
  have pt (x : σ → Qbar) : b.S.Y.point x = ⟨γ * shrink n k, chart b.S.Y.dir x⟩ := by rw [Gauss.Cycle.point, b.S.lattice, side]
  let Z (x : σ → Qbar) := e.eval (constants L).incl (modelOn L γ k ((b.S.p : ℕ) ^ b.v.level) (chart b.S.Y.dir x)) g
  replace eq (x) : dist (Z x) (frob L b.scale (f (b.S.Y.point x))) = e.gap (constants L).incl ((b.S.Y.point x).model (matrices L)) (f (b.S.Y.point x)) := by
    rw [pt, show b.scale = Real.log ((b.S.p : ℕ) ^ b.v.level : ℕ) by simp [Batch.scale, b.S.scale_left]]
    have := eq (k, (b.S.p : ℕ) ^ b.v.level, chart b.S.Y.dir x)
    dsimp only [modelOn] at this; rw [v.gap_frob, dist_comm] at this; exact this
  have oZ (x) : On (T ∪ T') (Z x) := On.inl (obeys _).1
  replace on (x) : On (T ∪ T') (frob L b.scale (f (b.S.Y.point x))) := On.inr (on x)
  have top (ω) : (b.v.depth θ).miss (b.value f ω ⊔ K.pow ι) X ≤ Gauss.corank₃ K * (1 + δ) := by
    have o : On (T ∪ T') (b.value f ω) := on _
    have : -δ ≤ rk (b.value f ω) - _ := neg_le_of_abs_le ((left ω).2 _)
    generalize T ∪ T' = S at o off
    grw [Depth.miss_le, Gauss.corank_sup_pow (by sites), show 1 - rk K = Gauss.corank₃ K by simp [Gauss.corank₃]]
    exact mul_le_mul_of_nonneg_left (by rw [Gauss.corank₃] at rank ⊢; linarith) (Gauss.corank_nonneg₃ K)
  obtain z | q0 := (Gauss.corank_nonneg₃ K).eq_or_lt'
  · rw [z, mul_zero, add_zero]
    exact (expect_le univ_nonempty fun ω _ => top ω).trans (by rw [z, zero_mul]; exact mul_nonneg C0.le (expect_nonneg fun _ _ => Depth.miss_nonneg _))
  replace room : b.S.M + 4 * (ν * b.S.X ^ n) / δ ^ 4 ≤ δ * (b.S.p : ℕ) := by
    rw [div_le_div_iff₀ pos (by positivity)] at room
    grw [b.S.side.2, mul_comm δ, ← room]; exact le_of_eq (by ring)
  have key := sum_defect_le (W := matrices L) (Z := (Z · ⊔ K.pow ι)) (d := b.v.depth θ) (ε := b.v.ε) (N := ν * b.S.X ^ n)
    (D := δ ^ 3 * (θ * R ^ n * b.S.X ^ n * ((b.S.p : ℕ) ^ b.v.level : ℕ))) (relax b.Λ error) (fun x i J (d : σ → Qbar) => by
      have line (a : σ → Qbar) (c : Qbar) : chart b.S.Y.dir (a + c • d) = chart b.S.Y.dir a + c • ∑ j : σ, d j • b.S.Y.dir (some j) := by
        simp only [chart, Pi.add_apply, Pi.smul_apply, add_smul, smul_assoc, sum_add_distrib, ← smul_sum, add_assoc]
      simp only [Z, line, ← side]
      exact (obeys _).2 _ (by rw [side, ← b.S.lattice]; exact sum_mem fun _ _ => Submodule.smul_mem _ _ (b.S.Y.mem _)) (pt _ ▸ generic x i J) K
        (On.mono off (Set.compl_subset_compl.2 Set.subset_union_left)) q0 _) q0
    ⟨by positivity, one_le_mul_of_one_le_of_one_le ν1 (one_le_pow₀ b.S.one_le), pos, le, by
      dsimp only [Spot.depth, Spot.unit]; grw [← b.S.side.1]; exact le_of_eq (by push_cast; ring), room.trans (mul_le_of_le_one_left (by positivity) (by linarith))⟩ X
    (le_of_add_le_of_nonneg_left room (by positivity)) b.S.grid.simple
  replace key := key.trans (mul_le_mul_of_nonneg_right b.S.many (add_nonneg (expect_mem fun _ => expect_mem fun _ => Depth.defect_mem _ q0 ..).1 (by positivity)))
  rw [mul_right_comm, ← div_le_iff₀ (mod_cast Fintype.card_pos), ← Fintype.expect_eq_sum_div_card, ← expect_product', ← expect_product'] at key
  have first (ω : b.Dir) : (b.v.depth θ).miss (b.value f ω ⊔ K.pow ι) X / Gauss.corank₃ K - 3 * δ ≤ (b.v.depth θ).defect (Gauss.corank₃ K) (Z (b.S.left b.v b.Λ ω.1 ω.2) ⊔ K.pow ι) X := by
    refine le_min ?_ (by linarith [(div_le_iff₀' q0).2 (top ω)])
    grw [miss_move _ off (U := b.value f ω) (on _) (oZ (b.S.left b.v b.Λ ω.1 ω.2)), show dist (b.value f ω) _ ≤ δ from ((dist_comm ..).trans (eq _)).trans_le (left ω).1,
      add_div, mul_div_cancel_left₀ _ q0.ne']
    linarith
  have second (ω : b.Res) : (b.v.depth θ).defect (Gauss.corank₃ K) (Z (b.v.ε.point (b.Λ.lift ω.1 ω.2) 0) ⊔ K.pow ι) X ≤ (b.v.depth θ).miss (b.read f ω ⊔ K.pow ι) X / Gauss.corank₃ K + δ := by
    rw [show b.v.ε.point (b.Λ.lift ω.1 ω.2) 0 = (b.Λ.lift ω.1 ω.2 · : σ → Qbar) by ext; simp [Root.point]]
    grw [Depth.defect, min_le_left, miss_move _ off (V := b.read f ω) (oZ _) (on _), show dist (Z _) (b.read f ω) ≤ δ from (eq _).trans_le (lift ω), add_div, mul_div_cancel_left₀ _ q0.ne']
  replace key := ((expect_le_expect (s := univ) fun ω _ => first ω).trans key).trans
    (mul_le_mul_of_nonneg_left (add_le_add (expect_le_expect (s := univ) fun ω _ => second ω) le_rfl) C0.le)
  simp only [expect_sub_distrib, expect_add_distrib, Fintype.expect_const, ← expect_div] at key
  field_simp at key; linarith

theorem exists_estimate :
    ∃ c > 0, ∀ (θ : Pos), ∀ R > 0, ∀ (ι : Type) [Fintype ι] (row : ι → Op (Sht (matrices L) n)) (N), ∀ Λ > 0, 1 ∈ Set.range row → Sized 𝓖 c (θ * R ^ n) (.range row) →
      Dense.legFunctions _ n N → (∀ X, Dense.legFunctions _ n X → exc N X ≤ Λ → 1 - c ≤ exc X (Op.null fun _ : Unit => row)) →
      ∀ f f', Sht.HasValues (Op.null fun _ : Unit => row) f → Sht.HasValues N f' → ∃ T : Set Site, T.Countable ∧ ∀ᶠ b in batchFilter L σ β γ C R, ∀ K : L.Sub Unit, On Tᶜ K → ∀ X ω₀,
        𝔼 ω, (b.v.depth θ).miss (b.value f ω ⊔ K.pow ι) X ≤
          δ * Gauss.corank₃ K + exc ((b.v.depth θ).red (b.value f' ω₀)) (((b.v.depth θ).red K).pow ι ⊔ (b.v.depth θ).red X) / (c * Λ) := by
  obtain ⟨η, z, le, small⟩ := ((eventually_le_nhds (show (0 : ℝ) < 1 / 20 by simp)).and
    (((continuous_const_mul (3 + C * (10 + 61 * Fintype.card σ))).tendsto' 0 0 (mul_zero _)).eventually_le_const pos)).exists_gt
  obtain ⟨c, c0, h⟩ := exists_schwarz (β := β) two card 𝓖 lin det C0 z le
  refine ⟨min (min c η) (η / C), by positivity, fun θ R R0 ι _ row N Λ p one sized m many f f' v v' => ?_⟩
  obtain ⟨T, count, h⟩ := h θ R R0 ι row one (Powers.Smallness.TinySet.mono (by simp) sized) f v
  obtain ⟨T', count', k⟩ := exists_dense (β := β) (C := C) (R := R) card lin m ((Gauss.corank_eq_exc_top _).trans (excess_null_eq_one row one)) p z
    (fun X a b => (sub_le_sub_left (by simp) 1).trans (many X a b)) v v' θ
  refine ⟨_, count.union count', (h.and k).mono fun b ⟨h, k⟩ K off X ω => ?_⟩
  have := Gauss.corank_nonneg₃ K
  have := exc_nonneg ((b.v.depth θ).red (b.value f' ω)) (((b.v.depth θ).red K).pow ι ⊔ (b.v.depth θ).red X)
  grw [h K (On.mono off (Set.compl_subset_compl.2 Set.subset_union_left)), k K (On.mono off (Set.compl_subset_compl.2 Set.subset_union_right)) X ω, ← small, min_le_right _ (η / C)]
  exact le_of_eq (by field_simp; ring)

end FormsAsCovers.Blur.Thick.Lines
