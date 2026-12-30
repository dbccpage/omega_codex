import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.ChangeOfColour
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Lemmas
import Gln.Motives.AbelianVarieties.Shtukas.Chart.BetaFlags
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Shtuka
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Scaling Filter Topology Real TensorProduct

namespace Laws
variable {I : Index} {R O M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M] {W : HeightedPlaceSystem} [HeightAverageLaws] [StateTheory] [HasCore W]
  {V : I → GalRep R O} {tr : O →ₗ[R] R} {n t p j : I → ℕ} {s s' q Δ H : I → ℝ} {Y : I → W.Boxes R M} {ε : ℝ}

omit [StateTheory] in
theorem near_horizontal (h : Horizon W V p n) (hV : Small V tr) (hs : ∀ i, 0 < s i) (hY : W.LowLattice Y s) (hn : I.Modulus n)
    (ht : t ≤ n) (pos : ∀ i, 0 < q i) (hq : I.HasSize q 0) {z : ∀ i, W.Flag (Res R M (n i))}
    (close : ∀ ε > 0, ∀ᶠ i in I.𝒰, dist (Y i (n i) (t i)) (z i) ≤ ε * √(I.U i)) (hε : 0 < ε) :
    ∀ᶠ i in I.𝒰, ∀ σ, σ ∈ (V i).G →
      dist (W.move (twist M (V i) (n i) σ).toEquiv (horizontal W (h.w i) (hmarks W (V i) (h.g i) (z i)) (s i * q i) σ))
        (tensor W V s Y i (n i) (t i)) ≤ ε * √(I.U i) := by
  have := hV.free; have := hV.finite; have := hV.nontrivial
  have r0 : (0 : ℝ) < Module.finrank R O := Nat.cast_pos.2 hV.rank_pos
  have hs₁ (i) := mul_pos (hs i) (pos i)
  have low : W.LowLattice Y fun i => s i * q i := ⟨hY.toIsLattice, fun n t hn ht => (hY.low n t hn ht).mono (.of_forall hs₁)
    (hq.inv₀.sizeLE.congr (.of_forall fun i => (div_mul_cancel_left₀ (hs i).ne' _).symm))⟩
  refine I.uniform_on fun σ hσ => ?_
  have e := (h.same hs₁ low ht hσ).trans ((HasCore.core hV hs hY).scale (fun i => s i * q i)
    (hq.congr (.of_forall fun i => (mul_div_cancel_left₀ _ (hs i).ne').symm)) n t hn ht)
  filter_upwards [dist_of_same e (ε / 2) (by positivity), close (ε / 2 / Module.finrank R O) (by positivity)] with i e close
  have loc (y : W.Flag (Res R M (n i))) : AlgebraicPrime.LocConst (hmarks W (V i) (h.g i) y) :=
    (locConst_of_sees (h.sees i)).map fun g => ((Module.finrank R O : ℝ) • GalRep.mark W ((V i).ρ g) y)
  have := dist_horizontal W (w := h.w i) (ε := ε / 2 * √(I.U i)) (hs₁ i) (loc (Y i (n i) (t i))) (loc (z i)) (fun v => by
    rw [hmarks, hmarks, dist_dil r0.le, GalRep.dist_mark ((V i).isUnit (h.mem i v))]
    exact (mul_le_mul_of_nonneg_left close r0.le).trans_eq (by field_simp)) (σ i)
  rw [← W.dist_move (twist M (V i) (n i) (σ i)).toEquiv] at this
  exact (dist_triangle_left _ _ _).trans ((add_le_add this e).trans_eq (by ring))

omit [HasCore W] in
theorem bdd_of_same [Module.Finite R O] (φ : W.Fibre I) {T T' : I → W.Boxes R (O ⊗[R] M)} {σ : I → GalQ}
    (l : (W.generic I).IsLattice T) (l' : (W.generic I).IsLattice T') (hσ : ∀ᶠ i in I.𝒰, σ i ∈ (V i).G)
    (h : ∀ n t : I → ℕ, I.Modulus n → t ≤ n →
      φ.Same (fun i => W.move (twist M (V i) (n i) (σ i)).toEquiv (T' i (n i) (t i))) fun i => T i (n i) (t i)) :
    φ.Bdd T' T (fun i => ((V i).conj (σ i)).rTensor M) 0 ∧ φ.Bdd T T' (fun i => ((V i).conj (σ i)⁻¹).rTensor M) 0 := by
  have f := W.generic_finer φ
  have st (n t hn ht) := f.state (l.box n t hn ht).toState
  have st' (n t hn ht) := f.state (l'.box n t hn ht).toState
  constructor <;> intro n t t' hn ht ht' le
  · refine ((f.bdd (bdd_id l) n t t' hn ht ht' le).comp
      (((st' n t hn ht).mor_move fun i => twist M (V i) (n i) (σ i)).congr (.refl _) (h n t hn ht))
      (st' n t hn ht) (st n t hn ht) (st n t' hn ht')).of_eq ?_
    filter_upwards [hσ] with i hσ
    exact AddMonoidHom.ext fun x => by simp [twist_apply _ _ _ hσ]
  · refine ((f.bdd (bdd_id l') n t t' hn ht ht' le).comp
      (((st' n t hn ht).move_mor fun i => twist M (V i) (n i) (σ i)).congr (h n t hn ht) (.refl _))
      (st n t hn ht) (st' n t hn ht) (st' n t' hn ht')).of_eq ?_
    filter_upwards [hσ] with i hσ
    exact AddMonoidHom.ext fun x => by simp [twist_symm_apply _ _ _ hσ]

variable (W) in
def horizontalShiftError (V : GalRep R O) (Y : W.Boxes R M) (s s' Δ : ℝ) (j n t : ℕ) (ω : W.Place) : ℝ :=
  dist ((W.red ω Δ).flag (W.move (twist M V n (W.frob ω ^ j)).toEquiv (V.tensor W s' Y n t)))
    ((W.red ω Δ).flag (V.tensor W s Y n t))

def up (p j : I → ℕ) (s : I → ℝ) (i : I) : ℝ := max (p i : ℝ) 1 ^ j i * s i

theorem up_pos (hs : ∀ i, 0 < s i) (i : I) : 0 < up p j s i := mul_pos (by positivity) (hs i)

theorem up_eq {i : I} (h : (p i).Prime) : up p j s i = (p i : ℝ) ^ j i * s i := by
  rw [up, max_eq_left (Nat.one_le_cast.2 h.pos)]

theorem shifts_of_eventually_slip_le (hV : Small V tr) (hs : ∀ i, 0 < s i) (hY : W.LowLattice Y s) (hp : Good V p) {ω : I → W.Place}
    (hc : ∀ᶠ i in I.𝒰, W.char (ω i) = p i) (deg : DegOne W V ω)
    (h : ∀ n t : I → ℕ, I.Modulus n → t ≤ n → ∀ ε > 0, ∀ᶠ i in I.𝒰,
      horizontalShiftError W (V i) (Y i) (s i) (up p j s i) (Δ i) (j i) (n i) (t i) (ω i) ≤ ε * √(I.U i)) : Shifts W V s Y ω j Δ := by
  have := hV.finite
  have low : W.LowLattice Y (up p j s) := ⟨hY.toIsLattice, fun n t hn ht => (hY.low n t hn ht).mono (.of_forall (up_pos hs))
    ((Index.SizeLE.const 1).of_le (.of_forall fun i => by
      rw [abs_of_pos (div_pos (hs i) (up_pos hs i)), div_le_one (up_pos hs i)]
      exact le_mul_of_one_le_left (hs i).le (one_le_pow₀ (le_max_right _ _))))⟩
  obtain ⟨a, b⟩ := bdd_of_same (V := V) (σ := fun i => W.frob (ω i) ^ j i) (W.fibre I ω Δ)
    (HasCore.core hV hs hY).low.toIsLattice (HasCore.core hV (up_pos hs) low).low.toIsLattice
    (deg.mono fun i h => pow_mem h _) fun n t hn ht => HeightedPlaceSystem.SameAt.same (h n t hn ht)
  have e : Equal (W.fibre I ω Δ) (tensor W V (up p j s) Y) (tensor W V (fun i => (W.char (ω i) : ℝ) ^ j i * s i) Y) :=
    fun n t _ _ => .of_eq (by filter_upwards [hc, hp.prime] with i a b; simp only [tensor, a, up_eq b])
  exact ⟨e.congr (.refl _) a, (Equal.refl _).congr e b⟩

variable [Chebotarev] [hW : W.HasScaling]

theorem horizontalShiftError_le (j : I → ℕ) (hV : Small V tr) (hs : ∀ i, 0 < s i) (hY : W.LowLattice Y s) (hp : Good V p)
    (hΔ : I.Negligible (Δ / s)) (hn : I.Modulus n) (ht : t ≤ n) (hH : W.HeightLE (fun i => Y i (n i) (t i)) H) (le : H ≤ s)
    (hε : 0 < ε) : ∀ᶠ i in I.𝒰, ∃ E, W.above (p i) E ≤ .ofReal (I.U i ^ 3)⁻¹ ∧ (H i = 0 → E = ∅) ∧
      ∀ ω ∉ E, W.char ω = p i → W.frob ω ∈ (V i).G →
        horizontalShiftError W (V i) (Y i) (s i) (up p j s i) (Δ i) (j i) (n i) (t i) ω ≤ ε * √(I.U i) := by
  have := hV.free; have := hV.finite; have := hV.nontrivial
  obtain ⟨κ, law⟩ := hW.laws
  obtain ⟨h⟩ := nonempty_horizon (W := W) hV hp hn
  obtain ⟨d, hd⟩ := hV.degree
  obtain ⟨z, close, cap, hz⟩ := exists_capped (hY.box n t hn ht).tame hH
  have low : W.LowLattice Y (up p j s) := ⟨hY.toIsLattice, fun n t hn ht => (hY.low n t hn ht).mono (.of_forall (up_pos hs))
    ((Index.SizeLE.const 1).of_le (.of_forall fun i => by
      rw [abs_of_pos (div_pos (hs i) (up_pos hs i)), div_le_one (up_pos hs i)]
      exact le_mul_of_one_le_left (hs i).le (one_le_pow₀ (le_max_right _ _))))⟩
  have r1 : (1 : ℝ) ≤ Module.finrank R O := Nat.one_le_cast.2 hV.rank_pos
  obtain ⟨C, hC, big⟩ : ∃ C : I → ℝ, I.Negligible C ∧
      ∀ i, h.C i ≤ C i ∧ I.U i ^ 3 ≤ C i ∧ 4 * (Module.finrank R O * I.U i) ^ 2 * d ≤ C i :=
    ⟨_, h.size.sizeLE.max ((Index.Poly.unit.pow 3).negligible.max (((Index.Poly.const 4).mul
      (((Index.Poly.const (Module.finrank R O)).mul .unit).pow 2)).mul (.const d)).negligible), fun i => by simp⟩
  have C1 (i) : 1 ≤ C i := (one_le_pow₀ (I.one_le i)).trans (big i).2.1
  have pos (i) : 0 < (1 + |Δ i / s i|) * C i ^ κ := by have := C1 i; positivity
  have hq : I.HasSize (fun i => (1 + |Δ i / s i|) * C i ^ κ) 0 :=
    (Index.Negligible.hasSize ((Index.SizeLE.const 1).add hΔ.abs) (.of_forall fun i => by simp)).mul₀
      ((hC.hasSize (.of_forall C1)).pow₀ κ)
  have e3 : 0 < ε / 3 := by positivity
  filter_upwards [near_horizontal h hV hs hY hn ht pos hq close e3, near_horizontal h hV (up_pos hs) low hn ht pos hq close e3,
    eventually_le_sqrt (I := I) 1 e3, h.marks, hd, hz, hp.prime] with i n₁ n₂ one marks hd hz prime
  have U := I.one_le i
  have C0 := C1 i
  have s0 := hs i
  have B1 : 1 ≤ Module.finrank R O * I.U i := one_le_mul_of_one_le_of_one_le r1 U
  have B0 := one_pos.trans_le B1
  have sees : (h.K i).Sees (hmarks W (V i) (h.g i) (z i)) := fun g hg v => by rw [hmarks, hmarks, h.sees i g hg]
  have cp (v) : hmarks W (V i) (h.g i) (z i) v ∈ Set.Icc (GaussianFoundations.Flag.const (-(Module.finrank R O * I.U i))) (GaussianFoundations.Flag.const (Module.finrank R O * I.U i)) := by
    rw [hmarks, ← FiniteCoverTheory.Flags.InCap.clip_eq_self_of_mem_Icc (cap i), GalRep.mark_clip_comm ((V i).isUnit (h.mem i v)), ← mul_neg]
    exact FiniteCoverTheory.Flags.InCap.dil (clip_mem_Icc_const _ (by linarith)) (by positivity)
  have room : s i + |Δ i| ≤ 2 * (Module.finrank R O * I.U i) * (s i * ((1 + |Δ i / s i|) * C i ^ κ)) / C i ^ κ := by
    refine (le_mul_of_one_le_left (a := 2 * (Module.finrank R O * I.U i)) (by positivity) (by linarith)).trans_eq ?_
    rw [abs_div, abs_of_pos s0]; field_simp
  obtain ⟨E, -, small, empty, k⟩ := exists_dist_horizontal_frob_le_one law B0 (mul_pos s0 (pos i)) sees cp
    (marks (H := (2 * (Module.finrank R O * I.U i))⁻¹ * (Module.finrank R O * (H i * √(I.U i)))) (big i).1
      (fun g hg v => congrArg _ (sees g hg v)) (fun v => inCap_aff B0 (cp v)) fun v => height_aff W B0 <| by
        rw [hmarks, W.height_dil, ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul' le_rfl ((W.height_along _ _).trans hz))
    (by
      refine le_trans ?_ ((le_add_of_nonneg_right (abs_nonneg _)).trans room)
      have : √(I.U i) ≤ 2 * I.U i := by nlinarith [I.sq_sqrt i, I.one_le_sqrt i]
      rw [inv_mul_le_iff₀ (by positivity)]
      calc _ ≤ Module.finrank R O * (s i * (2 * I.U i)) := by gcongr; exact le i
        _ = _ := by ring)
  refine ⟨E, small.trans (ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) (big i).2.1)), fun e => empty (by simp [e]),
    fun ω hω hc deg => ?_⟩
  obtain ⟨σ, hσ, l⟩ := k ω hω hc (j i) (Δ i) (by linarith [le_abs_self (Δ i)]) _ (V i).isOpen_G
    (le_trans (by gcongr) (big i).2.2)
  have hF := pow_mem deg (j i)
  have hτ := mul_mem (inv_mem hF) hσ
  replace n₁ := n₁ σ hσ
  replace n₂ := n₂ _ hτ
  have tw : (twist M (V i) (n i) ((W.frob ω ^ j i)⁻¹ * σ)).toEquiv.trans (twist M (V i) (n i) (W.frob ω ^ j i)).toEquiv =
      (twist M (V i) (n i) σ).toEquiv := Equiv.ext fun x => by
    change twist M (V i) (n i) _ (twist M (V i) (n i) _ x) = twist M (V i) (n i) σ x
    rw [twist_apply _ _ _ hF, twist_apply _ _ _ hτ, twist_apply _ _ _ hσ, resConj_resConj _ _ _ hF hτ, mul_inv_cancel_left]
  rw [← W.dist_move (twist M (V i) (n i) (W.frob ω ^ j i)).toEquiv, W.move_move, tw] at n₂
  rw [← mul_assoc ((p i : ℝ) ^ j i), ← up_eq prime, ← (W.R ω (Δ i)).dist_move (twist M (V i) (n i) σ).toEquiv,
    ← System.Hom.flag_move, ← System.Hom.flag_move, dist_comm] at l
  replace n₁ := ((W.red ω (Δ i)).dist_flag_le _ _).trans n₁
  replace n₂ := ((W.red ω (Δ i)).dist_flag_le _ _).trans n₂
  rw [dist_comm] at n₂
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add n₂ (l.trans one)) n₁).trans_eq (by ring))

theorem shifts (j : I → ℕ) (hV : Small V tr) (hs : ∀ i, 0 < s i) (hY : W.LowLattice Y s) (hp : Good V p)
    (hΔ : I.Negligible (Δ / s)) : HoldsAtPlacesOverPrimeSequence W V p fun ω => Shifts W V s Y ω j Δ := by
  have := nonempty_place W
  have key (c : ℕ) : ∀ᶠ ω in I.nearly fun i => W.above (p i), ∀ᶠ i in I.𝒰, ∀ x : ℕ × ℕ, x.1 ≤ ⌊c * I.U i⌋₊ ∧ x.2 ≤ x.1 →
      W.frob (ω i) ∈ (V i).G → horizontalShiftError W (V i) (Y i) (s i) (up p j s i) (Δ i) (j i) x.1 x.2 (ω i) ≤ (c + 1 : ℝ)⁻¹ * √(I.U i) := by
    let P (i : I) (x : ℕ × ℕ) (ω : W.Place) : Prop :=
      W.frob ω ∈ (V i).G → horizontalShiftError W (V i) (Y i) (s i) (up p j s i) (Δ i) (j i) x.1 x.2 ω ≤ (c + 1 : ℝ)⁻¹ * √(I.U i)
    have fl (i) : (⌊c * I.U i⌋₊ : ℝ) ≤ c * I.U i := Nat.floor_le (mul_nonneg c.cast_nonneg (I.U_nonneg i))
    have un : ∀ᶠ i in I.𝒰, ∀ x : ℕ × ℕ, x.1 ≤ ⌊c * I.U i⌋₊ ∧ x.2 ≤ x.1 → W.above (p i) {ω | ¬ P i x ω} ≤ .ofReal (I.U i ^ 3)⁻¹ := by
      refine I.uniform_mem (fun i => ⟨0, by simp⟩) fun x hx => ?_
      have hn : I.Modulus fun i => (x i).1 := ⟨c, .of_forall fun i => (Nat.cast_le.2 (hx i).1).trans (fl i)⟩
      have ht : (fun i => (x i).2) ≤ fun i => (x i).1 := fun i => (hx i).2
      filter_upwards [horizontalShiftError_le j hV hs hY hp hΔ hn ht (hY.low _ _ hn ht).light.heightLE le_rfl (ε := (c + 1 : ℝ)⁻¹)
        (by positivity)] with i ⟨E, le, _, h⟩ using (above_le_of h).trans le
    refine nearly_of_le (P := fun i ω => ∀ x : ℕ × ℕ, x.1 ≤ ⌊c * I.U i⌋₊ ∧ x.2 ≤ x.1 → P i x ω) ((c + 1) ^ 2) ?_
    filter_upwards [un] with i un
    have U := I.one_le i
    replace fl := fl i
    generalize ⌊c * I.U i⌋₊ = N at un fl
    let T := {x ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1) | x.1 ≤ N ∧ x.2 ≤ x.1}
    have card : (T.card : ℝ) ≤ ((c + 1) * I.U i) ^ 2 :=
      calc _ ≤ ((N + 1 : ℝ)) ^ 2 := by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp [sq])
        _ ≤ _ := by gcongr; linarith
    calc _ ≤ W.above (p i) (⋃ x ∈ T, {ω | ¬ P i x ω}) := measure_mono fun ω h => by
          obtain ⟨x, a, b⟩ := not_forall₂.1 h
          exact Set.mem_biUnion (x := x) (by simp [T]; omega) b
      _ ≤ T.card • ENNReal.ofReal (I.U i ^ 3)⁻¹ :=
          (measure_biUnion_finset_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun x h => un x (Finset.mem_filter.1 h).2)
      _ ≤ _ := by
          rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul]
          exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right card (by positivity)).trans_eq (by field_simp))
  filter_upwards [eventually_countable_forall.2 key, nearly_char_eq W p] with ω h hc deg
  refine shifts_of_eventually_slip_le hV hs hY hp hc deg fun n t ⟨C, hn⟩ ht ε hε => ?_
  obtain ⟨c, le⟩ := exists_nat_ge (max C ε⁻¹)
  rw [max_le_iff] at le
  filter_upwards [h c, hn, deg] with i h hn deg
  refine (h (n i, t i) ⟨Nat.le_floor (hn.trans (mul_le_mul_of_nonneg_right le.1 (I.U_nonneg i))), ht i⟩ deg).trans ?_
  exact mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ hε (by linarith)) (sqrt_nonneg _)

theorem shifts_neutral (j : I → ℕ) (hV : Small V tr) (hs : ∀ i, 0 < s i) (hY : W.LowLattice Y s)
    (h0 : ∀ i n t, t ≤ n → W.height (Y i n t) = 0) {ω : I → W.Place} (hω : GoodPlace W V ω) (hΔ : I.Negligible (Δ / s)) :
    Shifts W V s Y ω j Δ := by
  refine shifts_of_eventually_slip_le hV hs hY hω.toGood (.of_forall fun _ => rfl) hω.degOne fun n t hn ht ε hε => ?_
  filter_upwards [horizontalShiftError_le (H := 0) j hV hs hY hω.toGood hΔ hn ht ⟨_, .refl _, .of_forall fun i => by simp [h0 i _ _ (ht i)]⟩
    (fun i => (hs i).le) hε, hω.degOne] with i ⟨E, _, e, h⟩ deg using h _ (by simp [e rfl]) rfl deg

end Laws

instance hasHorizon (W : HeightedPlaceSystem) [W.HasScaling] [HeightAverageLaws] [StateTheory] [Chebotarev] [HasCore W] : HasHorizon W :=
  have neutral (R : Type) [CommRing R] [Adic R] (n t : ℕ) (_ : t ≤ n) : W.height (W.β R n t) = 0 :=
    W.height_chart _ (Chart.isChart_digits R n t)
  have low {I : Index} (R : Type) [CommRing R] [Adic R] (s : I → ℝ) : W.LowLattice (fun _ => W.β R) s :=
    ⟨Fibre.isLattice_β R, fun _ _ _ h => .of_neutral (.of_forall fun i => neutral R _ _ (h i))⟩
  { horizon := Laws.nonempty_horizon
    continuous {I R O M _ _ _ _ _ _ _ _ V tr s Y n t} hV hs hY hn ht ε hε := by
      have := hV.finite
      obtain ⟨δ, hδ, h⟩ := I.overspill_zero (P := fun i m =>
          dist ((V i).tensor W (m * s i) (Y i) (n i) (t i)) (tensor W V s Y i (n i) (t i)) ≤ ε * √(I.U i)) fun m hm =>
        Laws.dist_of_same ((HasCore.core hV hs hY).scale (fun i => m i * s i)
          (hm.congr (.of_forall fun i => (mul_div_cancel_right₀ _ (hs i).ne').symm)) n t hn ht) ε hε
      refine ⟨δ, hδ, h.mono fun i h u hu => ?_⟩
      have := h (exp (u - log (s i))) (exp_pos _) (by rwa [log_exp])
      rwa [exp_sub, exp_log (hs i), div_mul_cancel₀ _ (hs i).ne'] at this
    z_continuous {I R O _ _ _ _ V tr n t} hV hn ht ε hε := by
      have := hV.finite
      obtain ⟨δ, hδ, h⟩ := I.overspill (a := 0) (w := fun _ (x : ℝ × ℝ) => exp |x.1 - x.2|) (P := fun i x =>
          dist ((V i).tensor W (exp x.1) (W.β R) (n i) (t i)) ((V i).tensor W (exp x.2) (W.β R) (n i) (t i)) ≤ ε * √(I.U i))
        fun x hx => by
          refine Laws.dist_of_same ((HasCore.core hV (fun i => exp_pos (x i).2) (low R _)).scale (fun i => exp (x i).1)
            (.of_bounds (hx.of_le (.of_forall fun i => ?_)) fun b hb => ?_) n t hn ht) ε hε
          · simpa [← exp_sub] using le_abs_self ((x i).1 - (x i).2)
          · filter_upwards [hx (-b) (by linarith)] with i h
            rw [abs_exp, exp_le_exp] at h
            rw [Pi.div_apply, ← exp_sub, exp_le_exp]
            linarith [neg_le_of_abs_le h]
      refine ⟨δ, hδ, h.mono fun i h u u' hu => ?_⟩
      exact (W.dist_move _ _ _).trans_le (h (u, u') (by simpa using hu))
    shifts j := Laws.shifts j
    frob {I R O _ _ _ _ V tr s Δ ω} j hV hs hω hΔ := by
      have := hV.finite
      have h := Laws.shifts_neutral j hV hs (low R s) (fun _ => neutral R) hω hΔ
      exact ⟨bdd_Z_Z.2 h.1, bdd_Z_Z.2 h.2⟩ }

end ShtukaTheory.Shtuka
