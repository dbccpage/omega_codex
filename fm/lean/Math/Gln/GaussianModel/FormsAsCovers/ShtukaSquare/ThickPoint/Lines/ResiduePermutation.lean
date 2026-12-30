import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Lines.GenericResidue
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Lines.GenericPoints

noncomputable section

namespace FormsAsCovers.Blur.Thick.Lines
open Grand Grand.Mirror GaussianFoundations.Galois Maass Filter Topology Finset 𝔸 FormsAsCovers.Blur.Gauss Matrix
open GaussianFoundations hiding Spot
open Far hiding res
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Integers (constants)
open scoped BigOperators

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {ι σ : Type} [Finite ι] [Fintype σ] [DecidableEq σ] {β : Set (GL (Fin n) 𝔸)} {γ h : GL (Fin n) 𝔸} {C R ε η : ℝ}
  {p : Nat.Primes} {𝕜 : Residue (matrices L) p} {M : Matrix (Fin n) (Fin n) ℤ} {A B : (Sht (matrices L) n).Sub ι} {f f' : FarPoint n → L.Sub ι}

open Classical in
def disagreementProportion (M : Matrix (Fin n) (Fin n) ℤ) (Y : Cycle n 𝕜 σ) (τ : Equiv.Perm (σ → ZMod p)) : ℝ := 𝔼 a, if Turns M (Y.centre a) (Y.centre (τ a)) then 0 else 1

theorem permutation_defect_one (Y : Cycle n 𝕜 σ) : disagreementProportion 1 Y 1 = 0 := expect_eq_zero fun _ _ => ite_eq_left ⟨rfl, rfl, 1, one_ne_zero, by simp⟩

theorem mimics_one (g : GL (Fin n) 𝔸) : Mimics 1 1 g := ⟨one_mem _, 1, 1, one_ne_zero, by simp, by simp⟩

theorem exists_mimics (lin : γ ∈ linearGL n) (δ) : ∃ M : Matrix (Fin n) (Fin n) ℤ, M.det ≠ 0 ∧ ∀ X, Mimics M (γ * resGL n (RamanujanBound.Cusp.global δ) * γ⁻¹) (γ * shrink n X) := by
  obtain ⟨c, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun x : Fin n × Fin n => (restrictScalarsRat₂ n δ).1 x.1 x.2
  choose M e using h
  have ne : (c.1 : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero c)
  have eq : (Matrix.of fun i j => M (i, j)).map (Int.cast : ℤ → ℚ) = (c.1 : ℚ) • (restrictScalarsRat₂ n δ).1 := by ext i j; simpa using e (i, j)
  refine ⟨_, fun z => ?_, fun X => ⟨mul_mem (mul_mem lin (restrictScalarsGL_mem ..)) (inv_mem lin), _, _, ne, eq, ?_⟩⟩
  · have := congrArg Matrix.det eq
    rw [← Int.cast_det, z, det_smul, Int.cast_zero] at this
    exact mul_ne_zero (pow_ne_zero _ ne) (GeneralLinearGroup.det_ne_zero _) this.symm
  · simp only [restrictScalarsGL_global, mul_assoc, Gauss.shrink_comm]; group

theorem exists_permutation_defect_le_inv_prime (card : Fintype.card σ + 1 = frank n) (Y : Cycle n 𝕜 σ) (m : Mimics M h Y.g) (unit : (M.det : ZMod p) ≠ 0) : ∃ τ, disagreementProportion M Y τ ≤ 1 / (p : ℕ) := by
  classical
  let I := Fintype.linearCombination (ZMod p) Y.red
  have inj : Function.Injective I := Y.indep.fintypeLinearCombination_injective
  choose G e using fun j => (Submodule.mem_span_range_iff_exists_fun _).1 ((Y.span_eq card).ge ⟨_, m.mem Y.stable (Y.mem j), has_vecMul (Y.has j)⟩)
  have comm (x) : I (x ᵥ* Matrix.of G) = I x ᵥ* M.map (↑) := by
    rw [vecMul_eq_sum, map_sum, Fintype.linearCombination_apply _ Y.red x, sum_vecMul]
    exact sum_congr rfl fun j _ => by rw [map_smul, smul_vecMul, ← e]; rfl
  have one : Function.Injective (· ᵥ* Matrix.of G) := fun x y e => inj (vecMul_injective_of_isUnit (A := M.map (Int.cast : ℤ → ZMod p))
    ((isUnit_iff_isUnit_det _).2 (Ne.isUnit (by rwa [← Int.cast_det]))) (by simpa only [comm] using congrArg I e))
  let c (a : σ → ZMod p) := (fun j : Option σ => j.elim 1 a) ᵥ* Matrix.of G
  have ch (a) : chart Y.red a = I fun j => j.elim 1 a := by simp [I, chart, Fintype.linearCombination_apply]
  have norm {x : Option σ → ZMod p} (ne : x none ≠ 0) : x = x none • fun j : Option σ => j.elim 1 fun j => x j / x none := by ext (_ | _) <;> simp [mul_div_cancel₀, ne]
  obtain ⟨τ, eq⟩ := Equiv.Perm.exists_extending_pair (Subtype.val : {a // c a none ≠ 0} → _) (fun a (j : σ) => c a j / c a none) Subtype.val_injective fun a b e => by
    have : c b none • c a = c a none • c b := by nth_rw 1 [norm a.2]; nth_rw 2 [norm b.2]; rw [smul_comm]; exact congrArg (fun x => c a none • c b none • fun j : Option σ => j.elim 1 x) e
    have k := congrFun (one ((smul_vecMul ..).trans (this.trans (smul_vecMul ..).symm)))
    exact Subtype.ext (funext fun j => mul_left_cancel₀ b.2 (by have x := k none; have y := k j; simp at x y; rw [y, x]))
  let φ : (σ → ZMod p) →ᵃ[ZMod p] ZMod p := .const _ _ (G none none) + (Fintype.linearCombination (ZMod p) fun j : σ => G j none).toAffineMap
  have val (a) : φ a = c a none := by simp [φ, c, vecMul, dotProduct, Fintype.linearCombination_apply]
  obtain ⟨a, ne⟩ : ∃ a, φ a ≠ 0 := by
    by_contra! z
    obtain ⟨x, e⟩ := Finite.surjective_of_injective one 1
    have z₀ : G none none = 0 := by simpa [φ] using z 0
    have z₁ (j : σ) : G j none = 0 := by simpa [φ, z₀] using z (Pi.single j 1)
    simpa [vecMul, dotProduct, z₀, z₁] using congrFun e none
  refine ⟨τ, le_trans (expect_le_expect fun a _ => ?_) (ZMod.card p ▸ expect_zero_le ne)⟩
  by_cases z : φ a = 0
  · rw [ite_eq_left z]; split <;> simp
  rw [ite_eq_right z, ite_eq_left]; rw [val] at z
  refine ⟨.trans (b := Y.g) rfl rfl, .trans (b := Y.scale) rfl rfl, _, z, ?_⟩
  change chart Y.red a ᵥ* _ = _ • chart Y.red (τ a)
  rw [eq ⟨a, z⟩, ch, ch, ← comm, ← map_smul, ← norm z]

def liftCentre (Y : Cycle n 𝕜 σ) (Λ : Lifts p σ η) (ω : (σ → ZMod p) × Λ.H) : Centre n 𝕜 :=
  { integral := Y.integral, red := chart Y.red ω.1, scale := Y.scale, pos := Y.pos
    toFarPoint := Y.point (Λ.lift ω.1 ω.2 ·)
    linear := ⟨Y.stable, add_mem (Y.mem _) (sum_mem fun _ _ => Submodule.smul_mem _ _ (Y.mem _))⟩
    int i := by simpa only [Gauss.Cycle.point, chart, Pi.add_apply, Finset.sum_apply] using! (Y.int _ i).add (.sum _ fun j _ => (isIntegral_intCast _).mul (Y.int _ i))
    has i := by
      simp only [Gauss.Cycle.point, chart, Pi.add_apply, Finset.sum_apply]
      refine has_add (Y.has _ i) (has_sum fun j => has_mul ?_ (Y.has _ i))
      convert has_int 𝕜 (Λ.lift ω.1 ω.2 j); simp [Lifts.lift] }

theorem meets_lift {Y : Cycle n 𝕜 σ} {Λ : Lifts p σ η} {d a} (i) (h : (Y.centre a).Meets d) : (liftCentre Y Λ (a, i)).Meets d :=
  ⟨@id ((p, Y.g) ∈ d.S) h.far, @id (Set.InjOn (res p (integerLift (chart Y.red a))) (address Y.g ⁻¹' d.K)) h.inj,
    @id (d.t.test.value 𝕜.neutral (𝕜.farModel Y.g (integerLift (chart Y.red a)) Y.scale) ≤ _) h.le⟩

theorem Turns.lift {Y : Cycle n 𝕜 σ} {Λ : Lifts p σ η} {a b} (i) (h : Turns M (Y.centre a) (Y.centre b)) : Turns M (liftCentre Y Λ (a, i)) (liftCentre Y Λ (b, i)) :=
  ⟨.trans (b := Y.g) rfl rfl, .trans (b := Y.scale) rfl rfl, @id (∃ u : ZMod p, u ≠ 0 ∧ chart Y.red a ᵥ* M.map (↑) = u • chart Y.red b) h.red⟩

abbrev Batch.Res (b : Batch L σ β γ C R) : Type := (σ → ZMod b.S.p) × b.Λ.H
def Batch.read (b : Batch L σ β γ C R) (f : FarPoint n → L.Sub ι) (ω : b.Res) : L.Sub ι := frob L b.scale (f (b.S.Y.point (b.Λ.lift ω.1 ω.2 ·)))

theorem eventually_lift (card : Fintype.card σ + 1 = frank n) {P : FarPoint n → Prop} (h : ∀ᶠ x in generic (matrices L) n, P x) :
    ∀ᶠ b in batchFilter L σ β γ C R, ∀ ω : b.Res, P (b.S.Y.point (b.Λ.lift ω.1 ω.2 ·)) :=
  (eventually_generic card h).mono fun _ h ω => by convert h ω.1 ω.2 ∅; simp [Root.point]

theorem eventually_rk (v : Sht.HasValues A f) (z : 0 < ε) : ∀ᶠ x in generic (matrices L) n, ∀ t, |rk (frob L t (f x)) - rk A| ≤ ε := by
  have : Tendsto (rk <| f ·) (generic (matrices L) n) (𝓝 (rk A)) := GenericPoint.tendsto_of_forall fun x => by
    rw [← x.emb.toEmb.rk_eq A, show x.emb.toEmb A = _ from v.emb_eq x]; exact tendsto_rk_ultralimit ..
  exact (Metric.tendsto_nhds.1 this _ z).mono fun x l t => le_of_eq_of_le (congrArg (|· - rk A|) ((frob L t).toPPoint.rk_eq (v.mem x))) l.le

set_option maxHeartbeats 800000 in
theorem eventually_turn (card : Fintype.card σ + 1 = frank n) (v : Sht.HasValues A f) (v' : Sht.HasValues B f') (M h θ) (z : 0 < ε) : ∀ᶠ b in batchFilter L σ β γ C R,
    Mimics M h b.S.Y.g → ∀ τ : Equiv.Perm (σ → ZMod b.S.p),
      𝔼 ω : b.Res, |exc ((b.v.depth θ).red (b.read f ω)) ((b.v.depth θ).red (b.read f' (τ ω.1, ω.2))) - exc A (Sht.act _ h B)| ≤ ε + Nat.card ι * disagreementProportion M b.S.Y τ := by
  classical
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt z (3 + 2 * Nat.card ι)
  obtain ⟨d, key⟩ := exists_turns v v' M h q
  have count : ∀ᶠ b in batchFilter L σ β γ C R, ∀ ω ω', dist (b.v.count θ (b.read f ω) (b.read f' ω')) (rk (code f (liftCentre b.S.Y b.Λ ω) ⊓ code f' (liftCentre b.S.Y b.Λ ω'))) < η :=
    eventually_batches <| .of_forall fun S _ Λ => .of_forall fun h => eventually_all.2 fun ω : _ × Λ.H => eventually_all.2 fun ω' : _ × Λ.H =>
      Metric.tendsto_nhds.1 (computes_residuePlaces S (fun k => frob L ((S.p : ℕ) ^ k * S.Y.scale).log (f (liftCentre S.Y (shift Λ h) ω).1))
        (fun k => frob L ((S.p : ℕ) ^ k * S.Y.scale).log (f' (liftCentre S.Y (shift Λ h) ω').1)) θ) _ q
  filter_upwards [count, eventually_lift card (eventually_rk v q), eventually_stages.2 ((stages_fails d).eventually_le_const q)] with b count rank few m τ
  refine (expect_le_expect (g := fun ω => 3 * η + Nat.card ι * (fails d (b.S.Y.centre ω.1) + fails d (b.S.Y.centre (τ ω.1)) +
    if Turns M (b.S.Y.centre ω.1) (b.S.Y.centre (τ ω.1)) then 0 else 1)) fun ω _ => ?_).trans ?_
  · by_cases k : (b.S.Y.centre ω.1).Meets d ∧ (b.S.Y.centre (τ ω.1)).Meets d ∧ Turns M (b.S.Y.centre ω.1) (b.S.Y.centre (τ ω.1))
    · have x := key (liftCentre b.S.Y b.Λ ω) (liftCentre b.S.Y b.Λ (τ ω.1, ω.2)) (meets_lift ω.2 k.1) (meets_lift ω.2 k.2.1) m (k.2.2.lift ω.2)
      have y := (count ω (τ ω.1, ω.2)).le; have r : |rk (b.read f ω) - rk A| ≤ η := rank ω b.scale
      simp only [fails, k, ite_true, excess_eq_rank_sub_rank_inf₂, Spec.rk_eq, Spot.count, Real.dist_eq, abs_le] at x y r ⊢
      constructor <;> linarith
    have top {K : Lin} [Ranked K] (X Y : K.Sub ι) : exc X Y ≤ Nat.card ι := (sub_le_self _ (rk_nonneg _)).trans (rk_le_card _)
    exact (abs_sub_le_of_nonneg_of_le (exc_nonneg ..) (top ..) (exc_nonneg ..) (top ..)).trans
      (le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_right (by positivity) (by clear * - k; unfold fails; split_ifs with x y z; exact (k ⟨x, y, z⟩).elim; all_goals norm_num)))
  have flat (g : (σ → ZMod b.S.p) → ℝ) : 𝔼 ω : b.Res, g ω.1 = 𝔼 a, g a := by rw [← univ_product_univ, expect_product]; simp only [Fintype.expect_const]
  have e : _ = disagreementProportion M b.S.Y τ := flat fun a => if Turns M (b.S.Y.centre a) (b.S.Y.centre (τ a)) then 0 else 1
  simp only [Fintype.expect_const, expect_add_distrib, ← mul_expect]
  grw [e, flat (fails d <| b.S.Y.centre ·), flat (fails d <| b.S.Y.centre <| τ ·), Fintype.expect_equiv τ (fails d <| b.S.Y.centre <| τ ·) (fails d <| b.S.Y.centre ·) fun _ => rfl, few]
  linarith

theorem eventually_const (card : Fintype.card σ + 1 = frank n) (_ : γ ∈ linearGL n) (m : Dense.legFunctions _ n A) (v : Sht.HasValues A f) (p : 0 < ε) :
    ∀ᶠ b in batchFilter L σ β γ C R, ∀ ω ω', dist (b.value f ω) (b.value f ω') ≤ ε :=
  let ⟨_, s, h⟩ := exists_constant m v p
  (eventually_left card s).mono fun b k ω ω' => (dist_frob (v.mem _) (v.mem _) _).trans (h _ (k ω) _ (k ω') (.trans (b := b.S.Y.g) rfl rfl))

theorem eventually_read (card : Fintype.card σ + 1 = frank n) (m : Dense.legFunctions _ n A) (v : Sht.HasValues A f) (p : 0 < ε) :
    ∀ᶠ b in batchFilter L σ β γ C R, ∀ ω ω', dist (b.read f ω) (b.value f ω') ≤ ε :=
  let ⟨_, s, h⟩ := exists_constant m v p
  ((eventually_lift card s).and (eventually_left card s)).mono fun b k ω ω' => (dist_frob (v.mem _) (v.mem _) _).trans (h _ (k.1 ω) _ (k.2 ω') (.trans (b := b.S.Y.g) rfl rfl))

theorem eventually_exact (card : Fintype.card σ + 1 = frank n) (_ : γ ∈ linearGL n) (m : Dense.legFunctions _ n A) (m' : Dense.legFunctions _ n B) (v : Sht.HasValues A f)
    (v' : Sht.HasValues B f') (θ) (p : 0 < ε) :
    ∀ᶠ b in batchFilter L σ β γ C R, ∀ ω, |exc ((b.v.depth θ).red (b.value f ω)) ((b.v.depth θ).red (b.value f' ω)) - exc A B| ≤ ε := by
  have q : 0 < ε / 3 := by positivity
  filter_upwards [eventually_turn card v v' 1 1 θ q, eventually_read card m v q, eventually_read card m' v' q] with b h x y ω
  obtain ⟨a, -, l⟩ := exists_le_of_expect_le univ_nonempty (h (mimics_one _) 1)
  rw [permutation_defect_one, Sht.act_one, mul_zero, add_zero] at l
  have move {X X' Y Y' : L.Sub ι} (x : dist X X' ≤ ε / 3) (y : dist Y Y' ≤ ε / 3) :
      exc ((b.v.depth θ).red X) ((b.v.depth θ).red Y) ≤ ε / 3 + (exc ((b.v.depth θ).red X') ((b.v.depth θ).red Y') + ε / 3) :=
    (excess_triangle₄ ..).trans (add_le_add ((Spec.excess_spec_le ..).trans ((excess_le_dist₂ ..).trans x)) ((excess_triangle₄ ..).trans
      (add_le_add le_rfl ((Spec.excess_spec_le ..).trans ((excess_le_dist₂ ..).trans ((dist_comm ..).trans_le y))))))
  have u := move (x a ω) (y a ω); have w := move ((dist_comm ..).trans_le (x a ω)) ((dist_comm ..).trans_le (y a ω))
  simp only [abs_le, Equiv.Perm.one_apply] at l ⊢; constructor <;> linarith

end FormsAsCovers.Blur.Thick.Lines
