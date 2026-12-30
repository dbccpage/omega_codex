import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.CovectorsDetermineBox
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.GaloisLevels
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AlmostAllPlaces
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Shtuka
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter TensorProduct Module Real

variable {I : Index} {R O M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup M] [Module R M]
  {W : HeightedPlaceSystem} {V : I → GalRep R O} {tr : O →ₗ[R] R} {Δ H : I → ℝ}

theorem RampLaws.index_le (hV : Small V tr) (n : ℕ) : ∃ K : ℕ, 0 < K ∧ ∀ᶠ i in I.𝒰, ((V i).ker n).index ≤ K := by
  have := hV.free
  have := hV.finite
  obtain ⟨C, h⟩ := hV.degree
  exact ⟨_, Nat.succ_pos _, h.mono fun i h => (((V i).index_ker_le n).trans (Nat.mul_le_mul_left _ h)).trans (Nat.le_succ _)⟩

variable [HeightAverageLaws]

theorem spans_of_primes {P : (I → W.Place) → Prop} (hV : Small V tr) (e : ℕ) (v : Fin (finrank R O) → I → AlgebraicPrime)
    (pos : ∀ᶠ i in I.𝒰, 0 < Δ i) (fr : ∀ᶠ i in I.𝒰, (V i).IsFrame e fun j => (v j i).frob)
    (good : ∀ j, Good V fun i => (v j i).p)
    (h : ∀ j, HoldsAtPlacesOverPrimeSequence W V (fun i => (v j i).p) fun ω => ∀ σ, Anchored W V (v j) σ ω → P ω) :
    Spans W V Δ (fun i => Δ i / I.U i ^ 4) P := by
  obtain ⟨K, -, hK⟩ := RampLaws.index_le hV (e + 1)
  refine ⟨e, _, fr, fun j => ⟨fun i => W.above (v j i).p, by simpa [I.U_ne_zero] using W.load_above _ pos, ?_⟩⟩
  choose g hg using fun i => (v j i).exists_smul_base
  let u (i : I) : Spot := ⟨(v j i).p, g i⟩
  have o : ∀ᶠ i in I.𝒰, IsOpen ((V i).ker (e + 1) : Set GalQ) := .of_forall fun i => (V i).isOpen_ker _
  have := W.neBot_anchored (v := u) o (good j).prime
  have le := W.nearly_anchored_le_above hK u
  refine (Eventually.frequently ?_).filter_mono le
  filter_upwards [W.nearly_anchored o u, le (h j)] with ω a h
  have pri : ∀ᶠ i in I.𝒰, W.pri (ω i) = W.mover (u i) (ω i) • v j i :=
    a.mono fun i a => (W.prime_eq_mover_smul a.1).trans (congrArg _ (hg i))
  have cls : ∀ᶠ i in I.𝒰, W.frob (ω i) ∈ (V i).cls e (v j i).frob := by
    filter_upwards [a, pri, fr, (good j).prime, (good j).notMem] with i a pri fr hp hS
    obtain ⟨-, m, eq⟩ := (V i).anchored_frob hp hS a.2.1 (fr.mem j) pri
    exact ⟨m, by rw [eq, ← (V i).frob_smul hp hS a.2.1 (fr.mem j)]; exact (V i).frob_smul_sub hp hS a.2 (fr.mem j)⟩
  exact ⟨cls, h (cls.mono fun _ => And.left) _ ⟨good j, fr.mono fun _ f => f.mem j, a.mono fun _ a => a.2.1, pri⟩⟩

variable [Chebotarev]

omit [HeightAverageLaws] in
theorem RampLaws.mass (hV : Small V tr) (e : ℕ) : ∃ c > 0, ∀ᶠ i in I.𝒰, ∀ x ≥ exp √(I.U i),
    (∀ g ∈ (V i).G, c ≤ ∫ v, (V i).raw ((V i).cls e g) x v) ∧ ∑ p ∈ Galois.window (V i).S x, log p / p ≤ 2 := by
  obtain ⟨K, pos, hK⟩ := RampLaws.index_le hV (e + 1)
  obtain ⟨C, hC, cheb⟩ := Chebotarev.window
  have one : (1 : ℝ) ≤ K := mod_cast pos
  have small : (K : ℝ)⁻¹ / 4 ≤ 1 := by linarith [inv_le_one_of_one_le₀ one]
  have poly : I.Poly fun i => (C * K * (1 + Galois.logSum (V i).S) / ((K : ℝ)⁻¹ / 4)) ^ 12 :=
    (((Index.Poly.const _).mul ((Index.Poly.const _).add hV.ramified)).mul (.const _)).pow 12
  refine ⟨(K : ℝ)⁻¹ / 4, by positivity, ?_⟩
  filter_upwards [hK, poly.le_exp_sqrt] with i hK poly x hx
  have := Galois.logSum_nonneg (V i).S
  have key (A) (inv) := abs_le.1 <| cheb _ (V i).S A _ x ((V i).isOpen_ker (e + 1)) ((V i).unram_ker _) inv (by positivity) small
    (le_trans (by gcongr) (((le_abs_self _).trans poly).trans hx))
  refine ⟨fun g hg => ?_, ?_⟩
  · have h := (key _ ((V i).stable_cls e g).right).1
    rw [(V i).haar_cls hg, ← ((V i).stable_cls e g).integral_raw_eq_sum_frobShare] at h
    have : (K : ℝ)⁻¹ ≤ (((V i).ker (e + 1)).index : ℝ)⁻¹ :=
      inv_anti₀ (mod_cast Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) (mod_cast hK)
    linarith
  · have h := (key .univ (by simp)).2
    rw [Finset.sum_congr rfl (g := fun p : ℕ => log p / p) fun p hp => by
      simp [Galois.frobShare, Measure.real, AlgebraicPrime.volume_over (.inr (Galois.mem_window.1 hp).1)], probReal_univ] at h
    linarith

theorem spans_of_window {q : ℝ → I → W.Place → Prop} (hV : Small V tr) (pos : ∀ᶠ i in I.𝒰, 0 < Δ i)
    (posH : ∀ᶠ i in I.𝒰, 0 < H i) (neg : I.Negligible (H / Δ)) (mono : ∀ ε ε' i ω, 0 < ε → ε ≤ ε' → q ε i ω → q ε' i ω)
    (h : ∀ p, Good V p → I.Negligible (fun i => p i) → HoldsAtPlacesOverPrimeSequence W V p fun ω => ∀ ε > 0, ∀ᶠ i in I.𝒰, q ε i (ω i)) :
    Spans W V Δ H fun ω => ∀ ε > 0, ∀ᶠ i in I.𝒰, q ε i (ω i) := by
  obtain ⟨e, fr⟩ := hV.frame
  obtain ⟨g, fr⟩ := fr.choice
  obtain ⟨c, hc, mass⟩ := RampLaws.mass hV e
  let x i := (|H i / Δ i| + 1) * exp √(I.U i)
  have hx (i) : exp √(I.U i) ≤ x i := le_mul_of_one_le_left (exp_nonneg _) (by simp)
  have one (i) : 1 ≤ x i := (one_le_exp (sqrt_nonneg _)).trans (hx i)
  have nx : I.Negligible x := Index.Negligible.mul (neg.abs.add (.const 1)) I.hasSize_exp_sqrt.sizeLE
  refine ⟨e, g, fr, fun j => ?_⟩
  let w i := (V i).weight ((V i).cls e (g i j)) (x i)
  have hw : ∀ᶠ i in I.𝒰, ∀ v, (w i).d v ≤ (V i).raw ((V i).cls e (g i j)) (x i) v / c ∧
      ((w i).d v ≠ 0 → v.p ∈ Galois.window (V i).S (x i) ∧ v.frob ∈ (V i).cls e (g i j)) := by
    filter_upwards [mass, fr] with i mass fr v
    have le := (mass _ (hx i)).1 _ (fr.mem j)
    rw [((V i).stable_cls e (g i j)).weight_d (hc.trans_le le)]
    exact ⟨div_le_div_of_nonneg_left ((V i).unnormalised_nonneg ..) hc le, fun h => (V i).raw_ne_zero_iff_mem_window.1 (div_ne_zero_iff.1 h).1⟩
  refine ⟨fun i => W.weighted (w i), HeightedPlaceSystem.load_weighted ?_, Eventually.frequently ?_⟩
  · have poly : I.Poly fun i => I.U i ^ 4 * (1 + I.U i) / c :=
      ((Index.Poly.unit.pow 4).mul ((Index.Poly.const 1).add .unit)).mul (.const _)
    filter_upwards [hw, pos, posH, poly.le_exp_sqrt, nx 1 one_pos] with i hw pos posH poly nx
    have := I.U_pos i
    have px : 0 < x i := one_pos.trans_le (one i)
    have lx : log (x i) ≤ I.U i := (log_le_iff_le_exp px).2 ((le_abs_self _).trans (by simpa using nx))
    refine ⟨by positivity, fun v => ?_⟩
    calc _ ≤ H i * I.U i ^ 4 * ((1 + I.U i) / x i / c) := by grw [(hw v).1, (V i).primeWeight_le (one i) v, lx]
      _ = Δ i / x i * (H i / Δ i * (I.U i ^ 4 * (1 + I.U i) / c)) := by field_simp
      _ ≤ Δ i / x i * ((|H i / Δ i| + 1) * exp √(I.U i)) := by
        gcongr
        exacts [by linarith [le_abs_self (H i / Δ i)], (le_abs_self _).trans poly]
      _ = Δ i := div_mul_cancel₀ _ px.ne'
  have all := W.nearly_weighted_of_above_pos (w := w) (S := fun i => Galois.window (V i).S (x i)) (C := 2 / c)
    (c := fun _ p => log p / p / c) (q := fun ε i ω => W.frob ω ∈ (V i).G → q ε i ω)
    (fun ε ε' i ω a b k m => mono ε ε' i ω a b (k m))
    (mass.mono fun i m => ⟨fun p _ => by positivity, by rw [← Finset.sum_div]; gcongr; exact (m _ (hx i)).2⟩)
    (hw.mono fun i hw v hv => ⟨((hw v).2 hv).1, (hw v).1.trans_eq (by rw [(V i).primeWeight_eq ((hw v).2 hv).1 ((hw v).2 hv).2])⟩)
    fun p hp => by
      have np : I.Negligible fun i => p i := (nx.const_mul 2).of_le (hp.mono fun i h => by simpa using (window_bounds h).2.2)
      refine (h p ⟨hp.mono fun _ h => (Galois.mem_window.1 h).1, hp.mono fun _ h => (Galois.mem_window.1 h).2.1, np.moderate⟩
        np).mono fun ω h ε hε => Ultrafilter.eventually_imp.2 fun d => h d ε hε
  filter_upwards [all, W.nearly_marked w] with ω all marked
  have cls : ∀ᶠ i in I.𝒰, W.frob (ω i) ∈ (V i).cls e (g i j) := by
    filter_upwards [hw, marked] with i hw marked
    obtain ⟨a, b⟩ := (hw _).2 marked
    rw [place_p, Galois.mem_window] at a
    exact (((V i).stable_cls e _).place a.1 a.2.1).1 b
  exact ⟨cls, fun ε hε => ((all ε hε).and cls).mono fun _ h => h.1 h.2.1⟩

theorem spans_same {Ω Ω' : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)]
    (y z : ∀ i, W.Place → W.Flag (Ω i)) (y' z' : ∀ i, W.Place → W.Flag (Ω' i)) (hV : Small V tr)
    (pos : ∀ᶠ i in I.𝒰, 0 < Δ i) (posH : ∀ᶠ i in I.𝒰, 0 < H i) (neg : I.Negligible (H / Δ))
    (h : ∀ p, Good V p → I.Negligible (fun i => p i) →
      HoldsAtPlacesOverPrimeSequence W V p fun ω => (W.fibre I ω Δ).Same (fun i => y i (ω i)) fun i => z i (ω i))
    (h' : ∀ p, Good V p → I.Negligible (fun i => p i) →
      HoldsAtPlacesOverPrimeSequence W V p fun ω => (W.fibre I ω Δ).Same (fun i => y' i (ω i)) fun i => z' i (ω i)) :
    Spans W V (Δ / I.U) H fun ω => (W.fibre I ω (Δ / I.U)).Same (fun i => y i (ω i)) (fun i => z i (ω i)) ∧
      (W.fibre I ω (Δ / I.U)).Same (fun i => y' i (ω i)) fun i => z' i (ω i) := by
  have lt : ∀ c > 0, ∀ᶠ i in I.𝒰, (Δ / I.U) i ≤ c * Δ i := fun c hc => by
    filter_upwards [pos, (I.tendsto_div 1).eventually_le_const hc] with i pos le
    exact le_of_eq_of_le (by simp [div_eq_inv_mul]) (mul_le_mul_of_nonneg_right le pos.le)
  let r i ω := W.red ω ((Δ / I.U) i)
  refine (spans_of_window (Δ := Δ / I.U) (q := fun ε i ω => dist ((r i ω).flag (y i ω)) ((r i ω).flag (z i ω)) ≤ ε * √(I.U i) ∧
    dist ((r i ω).flag (y' i ω)) ((r i ω).flag (z' i ω)) ≤ ε * √(I.U i)) hV (pos.mono fun i h => div_pos h (I.U_pos i)) posH
    ((neg.mul I.hasSize_U.sizeLE).cast (fun i => by simp [div_div_eq_mul_div, div_mul_eq_mul_div]) le_rfl)
    (fun ε ε' i ω _ le h => ⟨h.1.trans (by gcongr), h.2.trans (by gcongr)⟩) fun p g n => ?_).mono fun ω h =>
    ⟨HeightedPlaceSystem.SameAt.same fun ε hε => (h ε hε).mono fun _ => And.left, HeightedPlaceSystem.SameAt.same fun ε hε => (h ε hε).mono fun _ => And.right⟩
  exact ((h p g n).and (h' p g n)).mono fun ω h d ε hε =>
    (HeightedPlaceSystem.sameAt_of_same (h.1 d) lt ε hε).and (HeightedPlaceSystem.sameAt_of_same (h.2 d) lt ε hε)

variable [StateTheory] [Nakayama] [Free R M] [Module.Finite R M] {n t : I → ℕ} {c : ℝ} {y : ∀ i, W.Flag (Res R M (n i))}
  {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, W.Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
  {Z : ∀ i, W.Flag (Res R (O ⊗[R] M) (n i))} {f : ∀ i, X i →+ Res R (O ⊗[R] M) (n i)}

variable (W V tr) in
def Covectors (Y : ∀ i, W.Flag (X i)) (y : ∀ i, W.Flag (Res R M (n i))) (f : ∀ i, X i →+ Res R (O ⊗[R] M) (n i))
    (Δ : I → ℝ) : Prop :=
  ∀ p, Good V p → I.Negligible (fun i => p i) → HoldsAtPlacesOverPrimeSequence W V p fun ω =>
    (W.fibre I ω Δ).Mor Y (fun i => ((finrank R O : ℝ) • y i)) fun i => (covector M W V tr n ω i).comp (f i)

omit [StateTheory] [Nakayama] [Free R M] [Chebotarev] in
theorem Covectors.mono [∀ i, Finite (X i)] {Δ' : I → ℝ} (h : Covectors W V tr Y y f Δ) (le : ∀ᶠ i in I.𝒰, Δ' i ≤ Δ i) :
    Covectors W V tr Y y f Δ' :=
  fun p g n => (h p g n).mono fun ω h d => (W.fibre_finer ω 1 zero_le_one (by simpa using le)).mor (h d)

omit [StateTheory] [Nakayama] [Free R M] in
theorem Covectors.spans [∀ i, Finite (X i)] (h : Covectors W V tr Z y (fun _ => .id _) Δ) (h' : Covectors W V tr Y y f Δ)
    (hV : Small V tr) (pos : ∀ᶠ i in I.𝒰, 0 < Δ i) (posH : ∀ᶠ i in I.𝒰, 0 < H i) (neg : I.Negligible (H / Δ)) :
    Spans W V (Δ / I.U) H fun ω =>
      (W.fibre I ω (Δ / I.U)).Mor Z (fun i => ((finrank R O : ℝ) • y i)) (covector M W V tr n ω) ∧
      (W.fibre I ω (Δ / I.U)).Mor Y (fun i => ((finrank R O : ℝ) • y i)) fun i => (covector M W V tr n ω i).comp (f i) :=
  have := hV.finite
  spans_same (fun i ω => W.move (shear (covector M W V tr n (fun _ => ω) i)) (W.oplus (Z i) ((finrank R O : ℝ) • y i)))
    (fun i _ => W.oplus (Z i) ((finrank R O : ℝ) • y i))
    (fun i ω => W.move (shear ((covector M W V tr n (fun _ => ω) i).comp (f i))) (W.oplus (Y i) ((finrank R O : ℝ) • y i)))
    (fun i _ => W.oplus (Y i) ((finrank R O : ℝ) • y i)) hV pos posH neg h h'

theorem rk_id_le_of_covectors (hV : Small V tr) (hn : I.Modulus n) (ht : t ≤ n) (pos : ∀ᶠ i in I.𝒰, 0 < Δ i)
    (posH : ∀ᶠ i in I.𝒰, 0 < H i) (neg : I.Negligible (H / Δ)) (hZ : (W.generic I).State Z) (lZ : W.Light Z H)
    (hy : (W.generic I).Box y fun i => (Res.down R M (n i) (t i)).ker) (ly : W.Light y H)
    (h : Covectors W V tr Z y (fun _ => .id _) Δ) :
    (W.generic I).rk Z (fun _ => .id _) ≤ (W.generic I).rk Z fun i => Res.down R (O ⊗[R] M) (n i) (t i) :=
  have := hV.finite
  Spans.rk_id_le hV hn ht (Nat.cast_nonneg _) hZ lZ hy ly ((h.spans h hV pos posH neg).mono fun _ => And.left)

theorem mor_of_covectors (hV : Small V tr) (hn : I.Modulus n) (ht : t ≤ n) (pos : ∀ᶠ i in I.𝒰, 0 < Δ i)
    (posH : ∀ᶠ i in I.𝒰, 0 < H i) (neg : I.Negligible (H / Δ)) (hY : (W.generic I).Box Y D) (lY : W.Light Y H)
    (hZ : (W.generic I).Box Z fun i => (Res.down R (O ⊗[R] M) (n i) (t i)).ker) (lZ : W.Light Z H)
    (hy : (W.generic I).Box y fun i => (Res.down R M (n i) (t i)).ker) (ly : W.Light y H)
    (h : Covectors W V tr Z y (fun _ => .id _) Δ) (h' : Covectors W V tr Y y f Δ) : (W.generic I).Mor Y Z f :=
  have := hY.finite
  Spans.mor hV hn ht (Nat.cast_nonneg _) hY lY hZ lZ hy ly (h.spans h' hV pos posH neg)

omit [Chebotarev] in
theorem mor_of_primes {s : I → ℝ} (hV : Small V tr) (hn : I.Modulus n) (ht : t ≤ n) (e : ℕ)
    (v : Fin (finrank R O) → I → AlgebraicPrime) (hs : ∀ i, 0 < s i) (std : I.HasSize (Δ / s) 0)
    (hY : (W.generic I).Box Y D) (lY : W.Low Y s)
    (hZ : (W.generic I).Box Z fun i => (Res.down R (O ⊗[R] M) (n i) (t i)).ker) (lZ : W.Low Z s)
    (hy : (W.generic I).Box y fun i => (Res.down R M (n i) (t i)).ker) (ly : W.Low y s)
    (fr : ∀ᶠ i in I.𝒰, (V i).IsFrame e fun j => (v j i).frob) (good : ∀ j, Good V fun i => (v j i).p)
    (neg : ∀ j, I.Negligible fun i => (v j i).p) (h : Covectors W V tr Z y (fun _ => .id _) Δ)
    (h' : ∀ j, HoldsAtPlacesOverPrimeSequence W V (fun i => (v j i).p) fun ω => ∀ σ, Anchored W V (v j) σ ω →
      (W.fibre I ω Δ).Mor Y y fun i => (covector M W V tr n ω i).comp (f i)) : (W.generic I).Mor Y Z f := by
  have := hV.finite
  have := hY.finite
  have pos : ∀ᶠ i in I.𝒰, 0 < Δ i := std.pos.mono fun i h => (div_pos_iff_of_pos_right (hs i)).1 h
  have pos' : ∀ᶠ i in I.𝒰, 0 < Δ i / I.U i ^ 4 := pos.mono fun i h => div_pos h (pow_pos (I.U_pos i) 4)
  have small : I.Negligible fun i => s i / (Δ i / I.U i ^ 4) :=
    (std.inv₀.mul₀ (I.hasSize_U.pow₀ 4)).sizeLE.cast (fun i => by simp [div_div_eq_mul_div, div_mul_eq_mul_div]) le_rfl
  exact Spans.mor hV hn ht (Nat.cast_nonneg (finrank R O)) hY (lY.mono pos' small).light hZ (lZ.mono pos' small).light hy
    (ly.mono pos' small).light <| spans_of_primes hV e v pos fr good fun j =>
      ((h _ (good j) (neg j)).and (h' j)).mono fun ω h d σ a => ⟨h.1 d, by
        have fin := W.generic_finer (W.fibre I ω Δ)
        have sy := fin.state hy.toState
        have m := sy.mor_smul zero_le_one (Nat.one_le_cast.2 j.pos)
        simp only [GaussianFoundations.Flag.one_smul] at m
        exact (m.comp (h.2 d σ a) (fin.state hY.toState) sy (sy.smul (Nat.cast_nonneg _))).ext fun _ _ => rfl⟩

end ShtukaTheory.Shtuka
