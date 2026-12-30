import Gln.Reciprocity.FontaineMazur.Windows.Laws
import Gln.Reciprocity.FontaineMazur.Marks.Windows.Galois
import Gln.Reciprocity.FontaineMazur.Marks.Places

open Filter Topology NumberField IsDedekindDomain Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Window

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ α β : Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ} {V : FieldDepths P F}

open LatticeBox Module FontaineMazurTheory.Primes

variable {a b : κ → DigitProfile} {lo s : ℝ} {p : ℕ} {𝔭 : HeightOneSpectrum (𝓞 F)}

def twist (φ : Frobenius κ p) (j : ℕ) (a : κ → DigitProfile) (k : κ) : DigitProfile := dilate (j * log p) (a ((φ.c ^ j) k))

omit [Fintype κ] [DecidableEq κ] in
@[simp] theorem twist_zero (φ : Frobenius κ p) : twist φ 0 a = a := by funext k; simp [twist]

omit [DecidableEq κ] in
theorem weightedDigits_singleton (φ : Frobenius κ p) (pos : 0 < lo) (inside : ∀ k, (a k).IsSupportedIn 1 lo (p * lo)) (i : ℕ) :
    φ.weightedDigits pos {i} (a · 0) = twist φ i a := funext fun k => profile_ext fun j μ => by
  have hp := φ.pow_pos i
  rw [twist, dilate_apply, ← Real.log_pow, Real.exp_log hp]
  by_cases mem : μ ∈ period p lo i
  · rw [Frobenius.weightedDigits_apply_of_mem mem]
    cases j <;> simp [(inside _).apply_eq_zero_of_le]
  refine Eq.trans (b := 0) (not_not.1 fun ne => ?_) (Eq.symm (not_not.1 fun ne => mem ?_))
  · obtain ⟨i', h, lt⟩ := Frobenius.exists_mem_period ne
    exact mem (Multiset.mem_singleton.1 (Multiset.count_pos.1 lt.pos) ▸ h)
  · obtain ⟨-, h1, h2⟩ := inside _ ne
    exact ⟨(lt_div_iff₀' hp).1 h1, by linarith [(div_le_iff₀ hp).1 h2]⟩

omit [DecidableEq κ] in
theorem weightedDigits_dilate (φ : Frobenius κ p) (pos : 0 < lo) (inside : ∀ k, (a k).IsSupportedIn 1 lo (p * lo))
    (t : ℝ≥0) (u : ℝ) (i : ℕ) : φ.weightedDigits (mul_pos pos (Real.exp_pos u)) {i} (t • fun k => dilate u (a k) 0) =
      t • fun k => dilate u (twist φ i a k) := by
  rw [map_smul, weightedDigits_singleton φ _ fun k => mul_assoc (p : ℝ) .. ▸ isSupportedIn_dilate u (inside k)]
  exact congrArg _ (funext fun k => by simp [twist, add_comm])

omit [Fintype κ] [DecidableEq κ] in
theorem dilate_small (pos : 0 < lo) (hs : 0 ≤ s) (low : ∀ k, ∀ μ > 0, s * a k 0 μ ≤ μ) (u : ℝ) (k : κ) (μ : ℝ)
    (lt : μ > lo * exp u) : ((((s * exp u).toNNReal • fun k => dilate u (a k) 0) k) μ : ℝ) ≤ μ := by
  show (s * exp u).toNNReal * (a k 0 (μ / exp u) : ℝ) ≤ μ
  rw [Real.coe_toNNReal _ (by positivity), mul_right_comm, ← le_div_iff₀ (Real.exp_pos u)]
  exact low k _ (pos.trans ((lt_div_iff₀ (Real.exp_pos u)).2 lt))

omit [Registers G] in
theorem pairing_smul_sum (hs : 0 ≤ s) (S : Finset (HeightOneSpectrum (𝓞 F))) (y x : RealFiltration G.Sub) :
    pairing (s • ∑ 𝔭 ∈ S, V 𝔭) y x = ∑ 𝔭 ∈ S, pairing (s • V 𝔭) y x := by
  rw [Finset.smul_sum, pairing_sum_depth (fun 𝔭 _ => smul_nonneg hs (V.nonneg 𝔭))
    fun 𝔭 _ 𝔮 _ ne => Depth.smul_inf_smul_eq_zero (V.disjoint ne) hs hs]

omit [Registers G] in
theorem congruentMod_prime (hs : 0 ≤ s) (good : p ∉ ramified F) {x y : RealFiltration G.Sub}
    (h : ∀ 𝔭, 𝔭.residueChar = p → CongruentMod (s • V 𝔭) x y) : CongruentMod (s • P p) x y := fun z => by
  rw [← V.sum_primesAbove good, pairing_smul_sum hs, pairing_smul_sum hs]
  exact Finset.sum_congr rfl fun 𝔭 mem => h 𝔭 (by simpa using mem) z

@[simp] theorem notMem_ramified_rat : p ∉ ramified ℚ := by simp [ramified]

namespace ReceivesPaths

variable (W : ReceivesPaths X G V) (pos : 0 < lo) (hs : 0 ≤ s) (low : ∀ k, ∀ μ > 0, s * a k 0 μ ≤ μ)
include pos hs

section Frame
variable {R : Type} [CommRing R] {C : SplittingHoms F R κ} {ω : Basis κ ℤ R} {φ : Frobenius κ 𝔭.point.p}
  (h : (Windows.frame X C ω 𝔭).IsFrobenius φ) (inside : ∀ k, (a k).IsSupportedIn 1 lo (𝔭.point.p * lo)) {Y T : SampleSpace → R}
include inside

omit hs in
theorem _root_.FontaineMazurTheory.Window.alwaysFull_period (hY : UniformMod ω 𝔭.point.p Y) : AlwaysFull X a (C.hom ∘ Y) :=
  alwaysFull_hom C (n := 1) (ω := ω) (Z := fun _ => ()) 𝔭.point.prime.out pos (by simp) inside (by simpa using hY)

include h

theorem pairing_window_eq (inside' : ∀ k, (b k).IsSupportedIn 1 lo (𝔭.point.p * lo)) (hY : UniformMod ω 𝔭.point.p Y) :
    pairing (s • V 𝔭) (W.window a (C.hom ∘ Y)) (W.window b (C.hom ∘ Y)) =
      size (s • V 𝔭) * ⟪W.window a (C.hom ∘ Y), W.window b (C.hom ∘ Y)⟫ := by
  have ha := (alwaysFull_period (X := X) (C := C) pos inside hY).isTame
  have hb := (alwaysFull_period (X := X) (C := C) pos inside' hY).isTame
  refine tendsto_nhds_unique (W.tendsto_pairing ha hb 𝔭 hs) (((W.tendsto_inner ha hb).const_mul _).congr fun u => ?_)
  have hu := mul_pos pos (Real.exp_pos u)
  have kept : (Windows.frame X C ω 𝔭).PreservesInner (C.digitPoint X (φ.weightedDigits hu {0} ((1 : ℝ≥0) • fun k => dilate u (a k) 0)) Y)
      (C.digitPoint X (φ.weightedDigits hu {0} ((s * exp u).toNNReal • fun k => dilate u (b k) 0)) Y) :=
    (h.isCentral_weightedDigits _ {0} _).preservesInner (Z := fun _ => ()) (by simpa using hY) (φ.eqOneOnSupport_weightedDigits _ le_rfl _)
  rw [weightedDigits_dilate φ pos inside, weightedDigits_dilate φ pos inside', one_smul, SplittingHoms.digitPoint_smul, twist_zero, twist_zero] at kept
  rw [conePairing, ← localPairingAt_pair, show (X.localPairingAt 𝔭).pair (path X a _ u) (_ • path X b _ u) = ⟪path X a _ u, _ • path X b _ u⟫ from
    ((LocalPairing.pair_le_inner_red ..).trans kept).antisymm (LocalPairing.inner_le_pairing ..),
    EuclideanCone.inner_smul_right, Real.coe_toNNReal _ (by positivity), size_smul, V.size_eq]
  field_simp

include low

theorem congruentMod_add_smul (hY : UniformMod ω 𝔭.point.p Y) (hT : IsLocal T) :
    CongruentMod (s • V 𝔭) (W.window a (C.hom ∘ Y)) (W.window a (C.hom ∘ (Y + 𝔭.point.p • T))) := by
  refine W.congruentMod (alwaysFull_period pos inside hY).isTame (alwaysFull_period pos inside (hY.add_smul_self hT)).isTame hs fun u z => ?_
  have := h.samePairing_add_smul (mul_pos pos (Real.exp_pos u)) (M := {0}) (V := Y)
    (Frobenius.weightedDigits_le (dilate_small pos hs low u)) (by simpa using hY) hT
  simp only [weightedDigits_dilate φ pos inside, SplittingHoms.digitPoint_smul, twist_zero, Multiset.card_singleton, pow_one] at this
  simp only [conePairing, ← localPairingAt_pair]
  exact congrArg _ (this z)

theorem congruentMod_twist (hY : UniformMod ω (𝔭.point.p ^ 2) Y) (j : ℕ) :
    CongruentMod (s • V 𝔭) (W.window a (C.hom ∘ Y)) (W.window (twist φ j a) (C.hom ∘ Y)) := by
  have hY' := hY.mono (dvd_pow_self _ two_ne_zero) .rfl
  refine W.congruentMod (alwaysFull_period pos inside hY').isTame
    ((alwaysFull_period pos (fun k => inside ((φ.c ^ j) k)) hY').dilate _).isTame hs fun u z => ?_
  have := h.samePairing_weightedDigits (mul_pos pos (Real.exp_pos u)) (K := {0}) (K' := {j}) (M := {0, j}) (by simp) (by simp) hY rfl
    (dilate_small pos hs low u)
  simp only [weightedDigits_dilate φ pos inside, SplittingHoms.digitPoint_smul, twist_zero] at this
  simp only [conePairing, ← localPairingAt_pair]
  exact congrArg _ (this z)

end Frame

variable {Y Y' : SampleSpace → κ → ℤ} (good : p ∉ ramified F) (hY : UniformMod (Pi.basisFun ℤ κ) p Y)
include good hY

include low in
theorem congruentMod_of_modEq (inside : ∀ k, (a k).IsSupportedIn 1 lo (p * lo)) (hY' : IsLocal Y') (eq : ∀ o k, Y o k ≡ Y' o k [ZMOD p]) :
    CongruentMod (s • P p) (W.window a fun o k => Y o k) (W.window a fun o k => Y' o k) := by
  refine congruentMod_prime (V := V) hs good ?_
  rintro 𝔭 rfl
  have := W.congruentMod_add_smul pos hs low (isFrobenius_intCoordinates 𝔭.point) inside hY
    ((hY'.sub hY.isLocal).comp fun v k => v k / 𝔭.residueChar)
  convert this using 2
  · rfl
  ext o k : 2
  exact congrArg Int.cast (show Y' o k = Y o k + 𝔭.residueChar * ((Y' o k - Y o k) / 𝔭.residueChar) by
    rw [Int.mul_ediv_cancel' (eq o k).dvd, add_sub_cancel])

theorem congruentMod_info (hp : p.Prime) (le : s ≤ lo) :
    CongruentMod (s • P p) (W.window (fun _ => .window 1 lo (p * lo)) fun o k => Y o k) (info _ fun o k => (Y o k : ZMod p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have eq (E) := W.window_val (κ := κ) (n := 1) (E := E) hp pos
  rw [pow_one, pow_one] at eq
  rw [← eq (fun o k => Y o k) hY.uniform]
  simpa only [Int.cast_natCast] using W.congruentMod_of_modEq (Y' := fun o k => (Y o k : ZMod p).val) pos hs
    (fun k μ h => by rw [DigitProfile.window_apply]; split_ifs with mem <;> simp <;> grind) good hY
    (fun _ => DigitProfile.isSupportedIn_window 1 lo (p * lo)) (hY.isLocal.comp fun v k => ((v k : ZMod p).val : ℤ))
    fun o k => by simp [← ZMod.intCast_eq_intCast_iff]

end ReceivesPaths

end FontaineMazurTheory.Window
