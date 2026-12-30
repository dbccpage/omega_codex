import Gln.Reciprocity.FontaineMazur.Local.Infinity.Windows.Barycentres
import Gln.Reciprocity.FontaineMazur.Local.Infinity.Poles.Frobenius
import Gln.Reciprocity.FontaineMazur.Local.Fibres.SharpCells.MarkingValues
import Gln.Reciprocity.FontaineMazur.Traces.Galois.BoundedConductor

open Filter Topology CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Window FontaineMazurTheory.Registers
open Real (exp log)
open FontaineMazurTheory.Local.Infinity.Poles (Ball)
open FontaineMazurTheory.Local.Lattice (levels)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Local.Infinity.Legs

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ} {V : FieldDepths P ℚ} {X : FiltrationCone ℚ}
  (W : ReceivesPaths X G V) {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

open FontaineMazurTheory.Traces.Galois NumberField

variable (G) in
theorem isMarkValue_lowInfoSubWhole_for_noise {n : ℕ} {M : ℝ} (le : 2 * tailConstant ^ 2 * (n + 1) ≤ M) (b : ℝ) :
    IsMarkValue b M (Point.filt (negFirstVariableNoise G (Ball n) Ω)) := by
  have sq := Real.sq_sqrt (Nat.cast_add_one_pos n).le
  have one := one_le_tailConstant
  have mark := (hasTails_neg G (A := Ball n) (L := √(n + 1)) (by positivity) (by
    rw [sq, Nat.card_zmod, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    nlinarith [Real.log_two_lt_d9, n.cast_nonneg (α := ℝ)])).isMarkValue (M' := M) (by positivity) (by rwa [mul_pow, sq, ← mul_assoc]) b
  have eq : Point.filt (negFirstVariableNoise G (Ball n) Ω) = Point.read (G.points.neg (Ball n)) (Placement.std (Ball n × Ω) 0).fst := by
    rw [← Point.read_std]
    exact (Point.sum_read ..).trans (by rw [Point.zero_read, coneAdd_zero])
  rw [eq]
  exact Poles.isMarkValue_filt mark (G.perm _)

section Cyclotomic
variable (L : Type) [Field L] [CharZero L] [IsGalois ℚ L]

def rootLevel (j : ℕ) : Level L where
  toSubgroup := (characterMod (normCharacter L 2) j).ker
  isOpen' := isOpen_ker_characterMod j (continuous_normCharacter L 2)

theorem rootLevel_le {i j : ℕ} (le : i ≤ j) : (rootLevel L j).toSubgroup ≤ (rootLevel L i).toSubgroup :=
  fun g (h : PadicInt.toZModPow j (normCharacter L 2 g) = 1) => show PadicInt.toZModPow i (normCharacter L 2 g) = 1 by
    rw [← PadicInt.zmod_cast_comp_toZModPow i j le, RingHom.comp_apply, h, map_one]

variable [IsAlgClosed L]

theorem unramifiedFrom_rootLevel (j : ℕ) : UnramifiedFrom 3 (restrict L (rootLevel L j).Fixed).ker :=
  (unramifiedFrom_normCharacter (ℓ := 2)).mono le_rfl ((ker_le_ker_characterMod _ j).trans (rootLevel L j).ker_res.ge)

theorem logRootDiscr_rootLevel_le (j : ℕ) : logRootDiscr (rootLevel L j).Fixed ≤ j + 3 := by
  obtain ⟨ne, le⟩ := index_ker_le_card (characterMod (normCharacter L 2) j)
  rw [← show (restrict L (rootLevel L j).Fixed).ker = (characterMod (normCharacter L 2) j).ker from (rootLevel L j).ker_res] at ne le
  rw [Nat.card_zmod] at le
  refine ((unramifiedFrom_rootLevel L j).logRootDiscr_le ne (wildDvd_index _)).trans
    ((Scale.log_natCast_mono (n := 2 ^ (j + 3)) (by rw [pow_add, mul_comm]; exact Nat.mul_le_mul le (by decide))).trans ?_)
  rw [Nat.cast_pow, Real.log_pow]
  push_cast
  exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])

theorem not_isConj_of_mem_rootLevel : ∀ c ∈ (rootLevel L 2).toSubgroup, ∀ e : L →+* ℂ, ¬ComplexEmbedding.IsConj e c := fun c mem e conj => by
  obtain ⟨i, sq⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : L) two_pos
  have one : PadicInt.toZModPow 2 (normCharacter L 2 c⁻¹) = 1 := inv_mem mem
  simp only [normCharacter, MonoidHom.comp_apply, MonoidHom.inv_apply, map_inv, inv_inv, Units.coeHom_apply] at one
  have fixed : c i = i := (cyclotomicCharacter.spec 2 (n := 2) (MulSemiringAction.toRingAut Gal(L/ℚ) L c) i
    (by linear_combination (i ^ 2 - 1) * sq)).trans (by rw [one]; exact pow_one i)
  obtain ⟨x, real⟩ := Complex.conj_eq_iff_real.1 ((conj.eq i).symm.trans (congrArg e fixed))
  have : x ^ 2 = -1 := Complex.ofReal_injective (by simpa [real] using congrArg e sq)
  linarith [sq_nonneg x]

end Cyclotomic

theorem eventually_hasShells {K L : Type} [Group K] [TowerGroup K] [Field L] [CharZero L] [IsGalois ℚ L] [IsAlgClosed L] {T : Tower K L G}
    {𝒱 : Set T.Place} (band : Poles.IsBoundedBelowRealPlaces T 𝒱) : ∀ᶠ c in atTop, HasShells G T.primes (T.depth 𝒱) c := by
  have hH : IsOpen ((rootLevel L 2).toSubgroup : Set Gal(L/ℚ)) := (rootLevel L 2).isOpen
  obtain ⟨c₀, c80, same⟩ := band.disagreement_bary_le_one hH (not_isConj_of_mem_rootLevel L)
  obtain ⟨A, same, A2, tail⟩ := ((eventually_forall_ge_atTop.2 same).and ((eventually_ge_atTop 2).and
    (eventually_ge_atTop (2 * tailConstant ^ 2)))).exists
  obtain ⟨κ, κ0, density⟩ := Poles.exists_strip_density T hH
  obtain ⟨M, density, small⟩ := (density.and ((tendsto_inv_atTop_zero.pow 3).eventually_le_const
    (show (0 : ℝ) ^ 3 < κ / 2 by simpa using κ0))).exists
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (80 * log M), eventually_ge_atTop (c₀ * (log A + 1)),
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually_le_const (half_pos κ0)] with c c1 cM cA cκ b
  choose I _ C v fine strip using fun y => Poles.exists_isStrip T b y hH (rootLevel L 0)
  have place (y k) := (strip y).place ((fine y).mem k)
  have ne {y} (le : c ≤ y) (k) : T.prime (v y k) ≠ 2 := fun eq => by
    have := (place y k).2.2.1.1
    rw [eq, Nat.cast_ofNat] at this
    linarith [Real.log_two_lt_d9]
  refine ⟨fun y le => ⟨I y, (C y).depth, fun k => T.prime (v y k), (C y).apart, ?_, fun k => (place y k).1,
    fun k => (place y k).1.odd_of_ne_two (ne le k), fun k => ?_, (fine y).pos,
    fun k => (fine y).depth_le (place y k).1 fun w h => ((strip y).place h).2.2.2.trans (Real.exp_le_exp.2 (by linarith))⟩,
    fun {n j N} nj act y y' h h' far far' => ?_⟩
  · rw [(strip y).total hH, sub_eq_add_neg, Real.exp_add, ← le_div_iff₀' (Real.exp_pos _)]
    linarith [abs_le.1 (density y (cM.trans le) b)]
  · exact abs_le.2 ⟨by linarith [(place y k).2.2.1.1], by linarith [(place y k).2.2.1.2]⟩
  have j0 := j.cast_nonneg (α := ℝ)
  have size : c₀ * log (A * (j + 3)) ≤ c * log (j + 3) := by
    have one := one_le_log_add_three j
    have := Real.log_nonneg (show 1 ≤ A by linarith)
    rw [Real.log_mul (by positivity) (by positivity)]
    linear_combination log (j + 3) * cA + c₀ * log A * one
  let ρ := act.comp (characterMod (normCharacter L 2) j).toHomUnits
  have data {y} (le : c ≤ y) (k w) (mem : (C y).fn k w ≠ 0) : ρ (T.gal (T.sheet w)) = act (oddUnit j (T.prime (v y k))) := by
    have prime := ((strip y).place mem).1
    have ne := ne le k
    rw [← (fine y).prime_eq mem] at ne ⊢
    refine congrArg act (Units.ext ?_)
    rw [coe_oddUnit (prime.odd_of_ne_two ne)]
    simp [characterMod, normCharacter_of_isFrobenius prime ne (T.isFrobenius w prime)]
  refine (Points.Pairing.gap_le_localDistance ..).trans (le_trans ?_ c1)
  refine same (A * (j + 3)) (by nlinarith) (N := rootLevel L (j + 2)) (rootLevel_le L (Nat.le_add_left ..))
    ((logRootDiscr_rootLevel_le L _).trans (by push_cast; nlinarith)) (fun p mem => ?_) (act := ρ) (fun a _ b _ => map_mul ρ a b)
    (fun a mem => (congrArg act (Units.ext (u := (characterMod (normCharacter L 2) j).toHomUnits a) (v := 1)
      (rootLevel_le L (Nat.le_add_right j 2) mem))).trans act.map_one)
    (isMarkValue_lowInfoSubWhole_for_noise G (by gcongr; norm_num) b) (size.trans far) (size.trans far') (strip y) (strip y') (data h) (data h') b le_rfl
  have : (p : ℝ) < 3 := mod_cast (unramifiedFrom_rootLevel L _).lt_of_mem_ramified mem
  nlinarith

theorem hasWindowTests_depth {K L : Type} [Group K] [TowerGroup K] [Field L] [CharZero L] [IsGalois ℚ L] [IsAlgClosed L] {T : Tower K L G}
    (primes : P = T.primes) {𝒱 : Set T.Place} (band : Poles.IsBoundedBelowRealPlaces T 𝒱) : HasWindowTests W (T.depth 𝒱) := by
  subst primes
  obtain ⟨c, h, pos⟩ := ((eventually_hasShells band).and (eventually_gt_atTop 0)).exists
  exact h.hasWindowTests_of_hasShells W pos

end FontaineMazurTheory.Local.Infinity.Legs
