import Gln.Motives.AbelianVarieties.Shtukas.Scaling.PeriodValues
import Gln.Motives.AbelianVarieties.Shtukas.Galois.Frobenius
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Scaling
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Real Finset
open scoped ENNReal BigOperators
set_option linter.unusedSectionVars false

section Flags
variable {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {Z : GaussianFoundations.Flag L} {a b : ℝ}

theorem d1_dil_le (ha : 0 ≤ a) (Y Z : GaussianFoundations.Flag L) : dist₁ ((a : ℝ) • Y) ((a : ℝ) • Z) ≤ a * dist₁ Y Z := by
  have m := dil_mono (L := L) a
  rw [d1_eq_sub, d1_eq_sub, mul_sub, ← GaussianFoundations.Flag.mean_smul _ ha, ← GaussianFoundations.Flag.mean_smul _ ha]
  exact sub_le_sub (len_mono (m.le_map_sup _ _)) (len_mono (m.map_inf_le _ _))

theorem neg_one_le_len (one : GaussianFoundations.rk (⊤ : L) = 1) (h : Z ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)) : -1 ≤ GaussianFoundations.Flag.mean Z := by
  linarith [prim_of_one_le one h le_rfl, prim_le_self h 1]

theorem d1_dil_self (one : GaussianFoundations.rk (⊤ : L) = 1) (h : Z ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)) (ha : 0 ≤ a) (hb : 0 ≤ b) : dist₁ ((a : ℝ) • Z) ((b : ℝ) • Z) ≤ |a - b| := by
  wlog l : a ≤ b generalizing a b
  · rw [d1_comm, abs_sub_comm]; exact this hb ha (le_of_not_ge l)
  have : ((b : ℝ) • Z) ≤ ((a : ℝ) • Z) := by
    rcases ha.eq_or_lt with rfl | ha
    · simpa using dil_mono b h.2
    refine GaussianFoundations.Flag.le_def.2 fun t => ?_
    rw [GaussianFoundations.Flag.smul_apply _ ha, GaussianFoundations.Flag.smul_apply _ (ha.trans_le l)]
    rcases le_or_gt t 0 with t0 | t0
    · exact GaussianFoundations.Flag.antitone Z ((div_le_div_iff₀ ha (ha.trans_le l)).2 (by nlinarith))
    · simp [FiniteCoverTheory.Flags.InCap.cut_bot h (div_pos t0 (ha.trans_le l))]
  rw [d1_of_ge this, GaussianFoundations.Flag.mean_smul _ ha, GaussianFoundations.Flag.mean_smul _ hb, abs_of_nonpos (by linarith)]
  nlinarith [neg_one_le_len one h]

theorem cap_dil {x y : ℝ} (h : Z ∈ Set.Icc (GaussianFoundations.Flag.const x) (GaussianFoundations.Flag.const y)) (ha : 0 ≤ a) : ((a : ℝ) • Z) ∈ Set.Icc (GaussianFoundations.Flag.const (a * x)) (GaussianFoundations.Flag.const (a * y)) :=
  FiniteCoverTheory.Flags.InCap.dil h ha

end Flags

section Simple
variable {α β γ : Type*} [Zero α] [Zero γ] {f : AlgebraicPrime → α} {g : AlgebraicPrime → β}

theorem simple_left (hf : AlgebraicPrime.Simple f) (hg : AlgebraicPrime.LocConst g) (φ : α → β → γ) (z : ∀ b, φ 0 b = 0) :
    AlgebraicPrime.Simple fun v => φ (f v) (g v) := ⟨hf.loc.map₂ hg φ, hf.supp.imp fun _ h v n => by simp [h v n, z]⟩

theorem simple_map (hf : AlgebraicPrime.Simple f) (φ : α → γ) (z : φ 0 = 0) : AlgebraicPrime.Simple fun v => φ (f v) :=
  simple_left hf hf.loc (fun a _ => φ a) fun _ => z

theorem simple_both [Zero β] (hf : AlgebraicPrime.Simple f) (hg : AlgebraicPrime.Simple g) (φ : α → β → γ) (z : φ 0 0 = 0) :
    AlgebraicPrime.Simple fun v => φ (f v) (g v) := by
  obtain ⟨S, h⟩ := hf.supp
  obtain ⟨S', h'⟩ := hg.supp
  exact ⟨hf.loc.map₂ hg.loc φ, S ∪ S', fun v n => by simp [h v (notMem_union.1 n).1, h' v (notMem_union.1 n).2, z]⟩

theorem simple_over (A : Finset ℕ) (φ : ℕ → ℝ) : AlgebraicPrime.Simple fun v => if v.p ∈ A then φ v.p else 0 :=
  ⟨AlgebraicPrime.locConst_p fun p => if p ∈ A then φ p else 0, A, fun _ n => by simp [n]⟩

theorem integral_over {A : Finset ℕ} (hA : ∀ q ∈ A, q.Prime) (φ : ℕ → ℝ) :
    ∫ v : AlgebraicPrime, (if v.p ∈ A then φ v.p else 0) = ∑ q ∈ A, φ q := by
  rw [(simple_over A φ).loc.integral_eq_sum (fun q h => .inr (hA q h)) fun _ n => by simp [n]]
  exact sum_congr rfl fun q h => by simp [AlgebraicPrime.base_p (.inr (hA q h)), h]

end Simple

variable {W : HeightedPlaceSystem} {Ω : Type} [Finite Ω] [Nonempty Ω] {C C' : AlgebraicPrime → W.Flag Ω} {d d' : AlgebraicPrime → ℝ} {s s' Δ Δ' : ℝ} {ω : W.Place}

@[simp] theorem place_underlyingPrime_p_eq_char (ω : W.Place) : (W.pri ω).p = W.char ω := AlgebraicPrime.base_p (W.char_spec ω)

theorem isFrob_place (h : (W.char ω).Prime) : (W.pri ω).IsFrob (W.frob ω) :=
  (AlgebraicPrime.isFrob_frob (by rwa [AlgebraicPrime.base_p (.inr h)])).conj _

theorem dist1_hn_le (h : AlgebraicPrime.Simple C) (h' : AlgebraicPrime.Simple C') : dist₁ (W.hn C) (W.hn C') ≤ ∫ v, dist₁ (C v) (C' v) := by
  have s := simple_both h h' (· ⊔ ·) (by simp)
  have i := simple_both h h' (· ⊓ ·) (by simp)
  simp only [d1_eq_sub]
  rw [integral_sub (simple_map s GaussianFoundations.Flag.mean GaussianFoundations.Flag.mean_zero).integrable (simple_map i GaussianFoundations.Flag.mean GaussianFoundations.Flag.mean_zero).integrable, ← W.length_harderNarasimhan s, ← W.length_harderNarasimhan i]
  exact sub_le_sub (len_mono (sup_le (W.harderNarasimhan_mono h s fun _ => le_sup_left) (W.harderNarasimhan_mono h' s fun _ => le_sup_right)))
    (len_mono (le_inf (W.harderNarasimhan_mono i h fun _ => inf_le_left) (W.harderNarasimhan_mono i h' fun _ => inf_le_right)))

theorem hn_zero : W.hn (fun _ => (0 : W.Flag Ω)) = 0 := by
  have ch : IsChart fun _ : Unit => (⊥ : Setoid Ω) :=
    ⟨fun x y h => Quotient.exact (congrFun h ()), fun f => ⟨(f ()).out, funext fun _ => Quotient.out_eq _⟩⟩
  have z : W.chart (fun _ : Unit => (⊥ : Setoid Ω)) 0 = 0 := by
    obtain ⟨ev, l, -, c⟩ := W.events ch
    have : IsProbabilityMeasure (gauss fun _ : Unit => (⊥ : Setoid Ω)) := by unfold gauss; infer_instance
    refine GaussianFoundations.Flag.ext fun t => ?_
    rw [c, GaussianFoundations.Flag.zero_apply]
    split_ifs with h
    · exact (len_eq_total (L := W.L Ω)).1 (by simp [h, l _ .univ, W.total_eq])
    · exact (GaussianFoundations.rk_eq_zero (α := W.L Ω)).1 (by simp [h, l _ .empty])
  have := W.harderNarasimhan_chart (c := fun _ => 0) ch ⟨AlgebraicPrime.locConst_const _, ∅, fun _ _ => rfl⟩
  simp only [Pi.zero_apply, integral_zero, z] at this
  exact this.trans z

theorem hn_const_eq_const_integral (h : AlgebraicPrime.Simple d) : W.hn (fun v => (GaussianFoundations.Flag.const (d v) : W.Flag Ω)) = GaussianFoundations.Flag.const (∫ v, d v) := by
  have := W.harderNarasimhan_shift (C := fun _ => (0 : W.Flag Ω)) ⟨AlgebraicPrime.locConst_const _, ∅, fun _ _ => rfl⟩ h
  rw [hn_zero] at this
  exact (congrArg W.hn (funext fun v => const_eq_shift _)).trans (this.trans (shift_origin _))

structure Marked (W : HeightedPlaceSystem) (d : AlgebraicPrime → ℝ) (C : AlgebraicPrime → W.Flag Ω) : Prop where
  nonneg (v) : 0 ≤ d v
  simple : AlgebraicPrime.Simple d
  total : ∫ v, d v = 1
  loc : AlgebraicPrime.LocConst C

namespace Marked
variable (m : Marked W d C)
include m

theorem marks (s : ℝ) : AlgebraicPrime.Simple fun v => ((s * d v : ℝ) • C v) := simple_left m.simple m.loc (fun a => @HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul (s * a)) (by simp)

theorem len_mean (hs : 0 < s) : GaussianFoundations.Flag.mean (mean W d s C) = ∫ v, d v * GaussianFoundations.Flag.mean (C v) := by
  rw [mean, GaussianFoundations.Flag.mean_smul _ (by positivity), W.length_harderNarasimhan (m.marks s), ← integral_const_mul]
  congr 1; ext v
  rw [GaussianFoundations.Flag.mean_smul _ (mul_nonneg hs.le (m.nonneg v))]; field_simp

theorem d1_marks (m' : Marked W d C') (hs : 0 < s) : dist₁ (mean W d s C) (mean W d s C') ≤ ∫ v, d v * dist₁ (C v) (C' v) := by
  refine (d1_dil_le (by positivity) ..).trans ((inv_mul_le_iff₀ hs).2 ((dist1_hn_le (m.marks s) (m'.marks s)).trans ?_))
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall fun _ => d1_nonneg _ _)
    ((simple_left m.simple (m.loc.map₂ m'.loc dist₁) (· * ·) zero_mul).integrable.const_mul s)
    (.of_forall fun v => (d1_dil_le (mul_nonneg hs.le (m.nonneg v)) ..).trans_eq (mul_assoc ..))

variable (cap : ∀ v, (C v ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)))
include cap

theorem cap_mean (hs : 0 < s) : mean W d s C ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0) := by
  have c (v) := cap_dil (cap v) (mul_nonneg hs.le (m.nonneg v))
  have k (x : ℝ) := simple_map m.simple (s * · * x) (by simp)
  have a := W.harderNarasimhan_mono (simple_map (k _) GaussianFoundations.Flag.const GaussianFoundations.Flag.const_zero) (m.marks s) fun v => (c v).1
  have b := W.harderNarasimhan_mono (m.marks s) (simple_map (k _) GaussianFoundations.Flag.const GaussianFoundations.Flag.const_zero) fun v => (c v).2
  rw [hn_const_eq_const_integral (k _), integral_mul_const, integral_const_mul, m.total] at a b
  simpa [hs.ne', mean] using cap_dil ⟨a, b⟩ (inv_pos.2 hs).le

theorem d1_mean (m' : Marked W d' C) (hs : 0 < s) (hs' : 0 < s') :
    dist₁ (mean W d s C) (mean W d' s' C) ≤ (∫ v, |d v - d' v|) + 2 * |s' / s - 1| := by
  have one := W.total_eq Ω
  have b := d1_dil_self one (m'.cap_mean cap hs') (div_pos hs' hs).le zero_le_one
  have i := (simple_both m.simple m'.simple (|· - ·|) (by simp)).integrable
  have j := m'.simple.integrable.const_mul |s' / s - 1|
  have a : dist₁ (mean W d s C) ((s' / s : ℝ) • mean W d' s' C) ≤ ∫ v, |d v - d' v| + |s' / s - 1| * d' v := by
    rw [mean, mean, GaussianFoundations.Flag.smul_smul _ (by positivity) (by positivity), show s' / s * s'⁻¹ = s⁻¹ by field_simp]
    refine (d1_dil_le (by positivity) ..).trans ((inv_mul_le_iff₀ hs).2 ((dist1_hn_le (m.marks s) (m'.marks s')).trans ?_))
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ => d1_nonneg _ _) ((i.add j).const_mul s) (.of_forall fun v =>
      (d1_dil_self one (cap v) (mul_nonneg hs.le (m.nonneg v)) (mul_nonneg hs'.le (m'.nonneg v))).trans ?_)
    rw [show s * d v - s' * d' v = s * (d v - d' v - (s' / s - 1) * d' v) by field_simp; ring, abs_mul, abs_of_pos hs]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans_eq ?_) hs.le
    rw [abs_mul, abs_of_nonneg (m'.nonneg v)]
  rw [integral_add i j, integral_const_mul, m'.total] at a
  rw [GaussianFoundations.Flag.one_smul] at b
  linarith [d1_triangle (mean W d s C) ((s' / s : ℝ) • mean W d' s' C) (mean W d' s' C)]

end Marked

theorem distOneAt_nonneg (y z : W.Flag Ω) : 0 ≤ distOneAt W ω Δ y z := d1_nonneg _ _

theorem distOneAt_le (y z : W.Flag Ω) : distOneAt W ω Δ y z ≤ dist₁ y z := by
  rw [distOneAt, System.Hom.flag_eq_map, System.Hom.flag_eq_map]; exact dist1_map_le ((W.red ω Δ).grade Ω) _ _

theorem distOneAt_near (y z y' z' : W.Flag Ω) : distOneAt W ω Δ y z ≤ distOneAt W ω Δ y' z' + (dist₁ y y' + dist₁ z z') := by
  have a := distOneAt_le (ω := ω) (Δ := Δ) y y'
  have b := distOneAt_le (ω := ω) (Δ := Δ) z' z
  rw [d1_comm] at b
  unfold distOneAt at *
  linarith [d1_triangle ((W.red ω Δ).flag y) ((W.red ω Δ).flag y') ((W.red ω Δ).flag z),
    d1_triangle ((W.red ω Δ).flag y') ((W.red ω Δ).flag z') ((W.red ω Δ).flag z)]

theorem distOneAt_mono (le : Δ' ≤ Δ) (y z : W.Flag Ω) : distOneAt W ω Δ' y z ≤ distOneAt W ω Δ y z := by
  rw [distOneAt, distOneAt, ← integral_dist_cut, ← integral_dist_cut]
  refine integral_mono (integrable_dist_cut _ _) (integrable_dist_cut _ _) fun t => ?_
  have e (Δ) (u) : dist (step ((W.red ω Δ).flag y) u) (step ((W.red ω Δ).flag z) u) =
      GaussianFoundations.rk (step y u) + GaussianFoundations.rk (step z u) - 2 * W.meet ω Δ (step y u) (step z u) := by
    have g := (W.red ω Δ).grade Ω
    simp -failIfUnchanged only [System.Hom.flag_eq_map, step_push g, GaussianFoundations.dist_eq_excess_add_excess, d1_eq, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, gap_eq, g.rk_eq, Preworld.meet]
    rw [System.Hom.coe_subFlagMap₂, inf_comm]; ring
  rw [← neg_neg t]
  refine (e _ _).le.trans (le_trans ?_ (e _ _).ge)
  linarith [W.antitone_meet ω (step y (-t)) (step z (-t)) le]

variable {G : Type} [Group G] [Fintype G] {r : GalQ →* G} {A : Finset ℕ} {cost ε t h β H : ℝ} {p : Nat.Primes}

structure Colouring (r : GalQ →* G) : Prop where
  onto : Function.Surjective r
  isOpen : IsOpen (r.ker : Set GalQ)

def Coloured (r : GalQ →* G) {α : Type*} (g : GalQ → α) : Prop := ∀ ⦃σ τ⦄, r σ = r τ → g σ = g τ

namespace Colouring
variable (c : Colouring r) {g : GalQ → ℝ}

def lift : G → GalQ := Function.surjInv c.onto

@[simp] theorem r_lift (x : G) : r (c.lift x) = x := Function.surjInv_eq _ _

include c

theorem continuous (hg : Coloured r g) : Continuous g :=
  IsLocallyConstant.continuous <| (IsLocallyConstant.iff_exists_open _).2 fun σ =>
    ⟨(σ⁻¹ * ·) ⁻¹' r.ker, c.isOpen.preimage (by fun_prop), by simp, fun τ h => (hg (by simpa [inv_mul_eq_one] using h)).symm⟩

theorem integrable (hg : Coloured r g) : Integrable g haar :=
  (c.continuous hg).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integral (hg : Coloured r g) : ∫ σ, g σ ∂haar = 𝔼 x, g (c.lift x) := by
  have e (σ : GalQ) : ∑ x, g (c.lift x * σ) = ∑ x, g (c.lift x) :=
    Fintype.sum_equiv (.mulRight (r σ)) _ _ fun x => hg (by simp)
  have := integral_finsetSum (μ := haar) univ (f := fun x σ => g (c.lift x * σ))
    fun x _ => c.integrable fun σ τ h => hg (by simp [h])
  simp only [e, integral_mul_left_eq_self, integral_const, sum_const, probReal_univ, one_smul] at this
  rw [expect_eq_sum_div_card, this]; simp

theorem expect {g : ℕ → GalQ → ℝ} (hg : ∀ k, Coloured r (g k)) :
    𝔼 e ∈ bandGroupPairs G p ε, g e.1 (c.lift e.2) = 𝔼 k ∈ range (bands p ε), ∫ σ, g k σ ∂haar := by
  simp only [bandGroupPairs, expect_product, c.integral (hg _)]

theorem integral_le_add {g' : GalQ → ℝ} (hg : Coloured r g) (hg' : Coloured r g') {x : ℝ} (h : ∀ σ, g σ ≤ g' σ + x) :
    ∫ σ, g σ ∂haar ≤ ∫ σ, g' σ ∂haar + x := by
  rw [c.integral hg, c.integral hg', ← sub_le_iff_le_add', ← expect_sub_distrib]
  exact expect_le univ_nonempty fun _ _ => sub_le_iff_le_add'.2 (h _)

theorem locConst {α : Sort*} {f : AlgebraicPrime → α} (h : ∀ g, r g = 1 → ∀ v, f (g • v) = f v) : AlgebraicPrime.LocConst f := ⟨⟨r.ker, c.isOpen⟩, h⟩

end Colouring

namespace Stage
variable {S : Stage W Ω r A cost} {N : S.V}

theorem obeys (f : Fine A cost p ε) {q : Nat.Primes} (f' : Fine A cost q ε) (th : Thick ε h) {A₀ : Finset ℕ} (sub : A₀ ⊆ A)
    (logs : ∀ q ∈ A₀, q.Prime ∧ ε * log q ≤ 1) (e : ℕ × G)
    (m : Marked W d C) (cap : ∀ v, (C v ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0))) (height : ∀ v, W.height (C v) ≤ .ofReal H) {b : AlgebraicPrime → ℝ}
    (hb : AlgebraicPrime.Simple b) (hβ : 2 * ε + ∫ v, b v ≤ β)
    (loc : ∀ ω Δ u, 0 < Δ → u < 1 → Δ ≤ (d (W.pri ω) * u - b (W.pri ω)) * exp (probe q ε t h e).lo →
      W.char ω ∈ A₀ ∧ W.char ω ≠ p ∧
      S.sp ω Δ N ≤ S.sp ω Δ (cond S.right ⊤ (S.ker (probe q ε t h e)) (step (C (W.pri ω)) u))) :
    S.Obeys N p ε (probe q ε t h e) (mean W d (exp (probe q ε t h e).lo) C) β := by
  intro w w0 w1 N₁ le
  have ok := f'.ok (t := t) th e
  set B := probe q ε t h e
  have ν0 := exp_pos B.lo
  set ν := exp B.lo
  have hb' := simple_map hb (ν * ·) (mul_zero _)
  have ex (v) : d v = 0 ∨ 0 < ν * d v := (m.nonneg v).eq_or_lt.imp Eq.symm (mul_pos ν0)
  have ℓ : B.hi - B.lo = mesh q ε := by simp [B, probe]
  obtain ⟨N', l, l', bound⟩ := S.upper (N := N₁) (C := fun v => GaussianFoundations.Flag.shift ((ν * d v : ℝ) • C v) (ν * b v)) f.mem ok
    (by linarith [f'.mesh_pos]) ((f.h_mul' th f.log).trans w0) w1 f.pos (le.trans inf_le_right)
    (simple_both (m.marks ν) hb' GaussianFoundations.Flag.shift (by simp)) (fun v => (FiniteCoverTheory.Flags.InCap.capped (cap_dil (cap v) (mul_nonneg ν0.le (m.nonneg v)))).shift _)
    (fun v x y xy => by
      rcases ex v with z | pos
      · obtain ⟨t, ht⟩ := exists_between xy
        refine ⟨t, ht, ?_⟩
        rw [z, mul_zero, GaussianFoundations.Flag.zero_smul, GaussianFoundations.Flag.shift_apply, GaussianFoundations.Flag.zero_apply]
        split_ifs
        exacts [ne_of_eq_of_ne (W.ht_top Ω) (by simp), ne_of_eq_of_ne (W.ht_bot Ω) (by simp)]
      obtain ⟨t, ⟨l, r⟩, ht⟩ := exists_cut_ht (height v) (div_pos (sub_pos.2 xy) pos) ((x - ν * b v) / (ν * d v))
      rw [div_lt_iff₀ pos] at l
      rw [← add_div, lt_div_iff₀ pos] at r
      refine ⟨t * (ν * d v) + ν * b v, ⟨by linarith, by linarith⟩, ?_⟩
      rw [GaussianFoundations.Flag.shift_apply, GaussianFoundations.Flag.smul_apply _ pos, add_sub_cancel_right, mul_div_cancel_right₀ _ pos.ne']
      exact ne_top_of_le_ne_top (by simp) ht)
    (fun ω Δ hΔ => by
      obtain ⟨u, hu, eq⟩ : ∃ u, (u < 1 → Δ ≤ (d (W.pri ω) * u - b (W.pri ω)) * ν) ∧
          step (GaussianFoundations.Flag.shift ((ν * d (W.pri ω) : ℝ) • C (W.pri ω)) (ν * b (W.pri ω))) Δ = step (C (W.pri ω)) u := by
        generalize W.pri ω = v
        simp only [step, GaussianFoundations.Flag.shift_apply]
        rcases ex v with z | pos
        · rw [z, mul_zero, GaussianFoundations.Flag.zero_smul, GaussianFoundations.Flag.zero_apply]
          split_ifs with h
          exacts [⟨1, by simp, (FiniteCoverTheory.Flags.InCap.cut_top (cap v) le_rfl).symm⟩, ⟨-1, fun _ => by linarith, (FiniteCoverTheory.Flags.InCap.cut_bot (cap v) (by simp)).symm⟩]
        have := right_ne_zero_of_mul pos.ne'
        exact ⟨(Δ + ν * b v) / (ν * d v), fun _ => le_of_eq (by field_simp; ring), by rw [GaussianFoundations.Flag.smul_apply _ pos]; congr 1; ring⟩
      change _ ≤ S.sp ω Δ (S.val p w B (step _ Δ))
      rw [eq]
      have mono := (S.sp ω Δ).monotone
      rcases le_or_gt 1 u with big | small
      · exact mono (le_sup_of_le_right (by simpa [step_top (cap _) big] using le.trans inf_le_right))
      obtain ⟨mem, ne, h⟩ := loc ω Δ u hΔ small (hu small)
      generalize step (C (W.pri ω)) u = X at h
      have F := S.left_fil f.mem (f.pos.le.trans w0) w1
      have k := S.left_ker ok
      refine (le_inf (mono (le.trans inf_le_right)) ((mono (le.trans inf_le_left)).trans h)).trans (GaussianFoundations.eq_of_le_of_rk_le ?_ ?_).ge
      · exact le_inf (mono (sup_le inf_le_right inf_le_left)) (mono (sup_le_sup inf_le_left (inf_le_inf_right _ le_top)))
      have top := S.unit (q := ⟨_, (logs _ mem).1⟩) (ω := ω) f.mem (sub mem) (fun e => ne (congrArg Subtype.val e).symm) rfl ok hΔ
        ((f.h_mul' th (logs _ mem).2).trans w0) w1
      have a := FiniteCoverTheory.Flags.rk_monotone ((le_top (a := S.sp ω Δ ⊤)).trans (top.ge.trans
        (sup_le_sup_left (mono (le_cond (φ := S.right) (T := ⊤) (X := X))) _)))
      have v := GaussianFoundations.rk_sup_add_inf (S.sp ω Δ (S.fil p w)) (S.sp ω Δ (cond S.right ⊤ (S.ker B) X))
      have k1 := S.len_ker f.mem ok (((f'.mass_le th e).trans w0).trans w1) le_rfl
      rw [S.fil_one f.mem, inf_top_eq] at k1
      simp only [S.rk_sp_of_pos hΔ, val, (S.slot S.left_top k le_top).len_cond, (S.slot F (S.left_inf k F) inf_le_right).len_cond,
        GaussianFoundations.excess_of_ge₂ le_top, GaussianFoundations.excess_of_ge₂ inf_le_right, len_top, S.total_eq, k1, S.len_fil f.mem (f.pos.le.trans w0) w1,
        S.len_ker f.mem ok ((f'.mass_le th e).trans w0) w1] at a v ⊢
      linarith)
  refine ⟨N', l, l'.trans (cond_mono le_rfl ?_), bound.trans ?_⟩
  · rw [W.harderNarasimhan_shift (m.marks ν) hb', GaussianFoundations.Flag.shift_apply, step, mean, GaussianFoundations.Flag.smul_apply _ (inv_pos.2 ν0), integral_const_mul, div_inv_eq_mul]
    exact GaussianFoundations.Flag.antitone _ (by nlinarith)
  · rw [ℓ]
    gcongr _ + ENNReal.ofReal (_ * ?_)
    · have := f'.mesh_pos; have := f.h_pos th
      rw [mass_testElement]; positivity
    · exact f'.slopes th f.log

structure Family (S : Stage W Ω r A cost) (N : S.V) (p : Nat.Primes) (ε t β : ℝ) (Z : ℝ → GalQ → W.Flag Ω) : Prop where
  sees (u) : Coloured r (Z u)
  cap : ∀ u ≥ 0, ∀ σ, (Z u σ ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0))
  mean : ∀ u ≥ 0, ∫ σ, GaussianFoundations.Flag.mean (Z u σ) ∂haar ≤ GaussianFoundations.rk N - 1
  obeys {h : ℝ} : Thick ε h → ∀ k < bands p ε, ∀ σ, S.Obeys N p ε (probe p ε t h (k, r σ)) (Z (k * mesh p ε) σ) β

namespace Family
variable {Z Z' : ℝ → GalQ → W.Flag Ω} (z : S.Family N p ε t β Z) (c : Colouring r) (f : Fine A cost p ε)
include z f

theorem obeys' (th : Thick ε h) : ∀ e ∈ bandGroupPairs G p ε, S.Obeys N p ε (probe p ε t h e) (Z (e.1 * mesh p ε) (c.lift e.2)) β :=
  fun e he => by simpa using z.obeys th e.1 (by simpa [bandGroupPairs] using he) (c.lift e.2)

theorem cap' (k : ℕ) (σ) : Z (k * mesh p ε) σ ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0) := z.cap _ (mul_nonneg k.cast_nonneg f.mesh_pos.le) σ

theorem mean' : 𝔼 e ∈ bandGroupPairs G p ε, GaussianFoundations.Flag.mean (Z (e.1 * mesh p ε) (c.lift e.2)) ≤ GaussianFoundations.rk N - 1 := by
  rw [c.expect (g := fun k σ => GaussianFoundations.Flag.mean (Z (k * mesh p ε) σ)) fun k σ τ h => congrArg GaussianFoundations.Flag.mean (z.sees _ h)]
  exact expect_le ⟨0, mem_range.2 f.bands_pos⟩ fun k _ => z.mean _ (mul_nonneg k.cast_nonneg f.mesh_pos.le)

include c in
theorem scale {j : ℕ} (z' : S.Family N p ε (t + j * logPrime p) β Z') (hω : W.char ω = p) (β0 : 0 ≤ β)
    (ti : S.Tight ω (ε ^ 7 * exp t) p ε 1 N) (hN : S.ht N ≤ .ofReal (ε ^ 11 * exp t)) (le : Δ ≤ ε ^ 7 * exp t) {η x : ℝ}
    (η0 : 0 < η) (η1 : η ≤ 1 / 2) (near : ∀ u, 0 ≤ u → u ≤ η → ∀ σ, dist₁ (Z 0 σ) (Z u σ) ≤ x ∧ dist₁ (Z' 0 σ) (Z' u σ) ≤ x) :
    ∫ σ, distOneAt W ω Δ (Z 0 σ) (Z' 0 ((W.frob ω ^ j)⁻¹ * σ)) ∂haar ≤ 2 * x + (2 * β + 98 * ε) * logPrime p / η := by
  have := f.pos; have := logPrime_pos p
  have hΔ : 0 < ε ^ 7 * exp t := by positivity
  have up : exp t ≤ exp (t + j * logPrime p) := exp_le_exp.2 (le_add_of_nonneg_right (by positivity))
  have g := (W.red ω (ε ^ 7 * exp t)).grade Ω
  have cp {Y : W.Flag Ω} (h : Y ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)) :
      (W.red ω (ε ^ 7 * exp t)).flag Y ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0) := by
    rw [System.Hom.flag_eq_map]; exact cap_push g h
  have col (Δ u) : Coloured r fun σ => distOneAt W ω Δ (Z u σ) (Z' u ((W.frob ω ^ j)⁻¹ * σ)) := fun σ τ h =>
    congrArg₂ _ (z.sees u h) (z'.sees u (by simp [h]))
  have turn (φ : ℕ × G → ℝ) : 𝔼 e ∈ bandGroupPairs G p ε, φ (e.1, r (W.frob ω) ^ j * e.2) = 𝔼 e ∈ bandGroupPairs G p ε, φ e :=
    expect_equiv (.prodCongr (.refl _) (.mulLeft (r (W.frob ω) ^ j))) (by simp [bandGroupPairs]) fun _ _ => rfl
  have a := ((ti.under f f.thick hΔ hN (z.obeys' c f f.thick)).cross f hω hΔ le_rfl (isFrob_place (hω ▸ p.2)) j).close f f.thin
    (ti.under f f.thin hΔ (hN.trans (by gcongr)) (z'.obeys' c f f.thin)) hω hΔ (by gcongr) β0
    (fun _ => cp (z.cap' f ..)) (fun _ => cp (z'.cap' f ..))
    (by simp only [System.Hom.flag_eq_map, g.mean, S.rk_sp_of_pos hΔ]
        exact (turn fun e => GaussianFoundations.Flag.mean (Z (e.1 * mesh p ε) (c.lift e.2))).trans_le (z.mean' c f))
    (by simpa only [System.Hom.flag_eq_map, g.mean, S.rk_sp_of_pos hΔ] using z'.mean' c f)
  rw [GaussianFoundations.excess_self₃, zero_add] at a
  rw [← sub_le_iff_le_add', le_div_iff₀ η0]
  refine f.point (g := fun u => ∫ σ, distOneAt W ω (ε ^ 7 * exp t) (Z u σ) (Z' u ((W.frob ω ^ j)⁻¹ * σ)) ∂haar) η0
    (η1.trans (half_le_logPrime p)) (fun _ => integral_nonneg fun _ => distOneAt_nonneg _ _) (fun u u0 u1 => ?_) (le_of_eq_of_le ?_ a)
  · refine sub_le_iff_le_add.2 (c.integral_le_add (col _ _) (col _ _) fun σ => (distOneAt_mono le _ _).trans ?_)
    grw [distOneAt_near _ _ (Z u σ) (Z' u ((W.frob ω ^ j)⁻¹ * σ)), (near u u0 u1 _).1, (near u u0 u1 _).2, two_mul]
  · rw [← c.expect fun k => col _ (k * mesh p ε), ← turn]
    exact expect_congr rfl fun e _ => congrArg (distOneAt W ω _ _) (z'.sees _ (by simp))

end Family
end Stage

theorem eventually_precision (c : ℝ) (k : ℕ) : ∀ᶠ κ : ℕ in Filter.atTop, ∀ M : ℝ, 2 ≤ M →
    ∃ (η : ℝ) (m : ℕ), 0 < η ∧ m * η = 1 ∧ c * (η * M) ≤ 1 ∧ 1 ≤ η ^ k * M ^ κ := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|c| + 2) one_lt_two
  filter_upwards [Filter.eventually_ge_atTop ((n + 1) * k)] with κ hκ M hM
  have M0 : 0 < M := by linarith
  have pos : (0 : ℝ) < (⌊|c| * M⌋₊ + 1 : ℕ) := by positivity
  refine ⟨_, ⌊|c| * M⌋₊ + 1, inv_pos.2 pos, mul_inv_cancel₀ pos.ne', ?_, ?_⟩
  · rw [mul_left_comm, inv_mul_le_one₀ pos]
    push_cast
    nlinarith [Nat.lt_floor_add_one (|c| * M), le_abs_self c]
  · rw [inv_pow, one_le_inv_mul₀ (by positivity)]
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) hκ)
    rw [pow_mul, pow_succ]
    gcongr
    push_cast
    nlinarith [Nat.floor_le (show 0 ≤ |c| * M by positivity), pow_le_pow_left₀ zero_le_two hM n]

end ShtukaTheory.Scaling
