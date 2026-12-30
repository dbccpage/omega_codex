import Gln.Reciprocity.FontaineMazur.Windows.Laws
import Gln.Reciprocity.FontaineMazur.Windows.InfinitelyDivisible

open Filter Topology NumberField IsDedekindDomain Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Window

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ α β : Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ} {V : FieldDepths P F}

theorem law_coneAdd_of_independent {Z : SampleSpace → α} {Z' : SampleSpace → β} (h : Independent Z Z') {x y : RealFiltration G.Sub}
    [IsCentered x] [IsCentered y] (hx : DependsOnVar x Z) (hy : DependsOnVar y Z') : (x ∔ y).law = x.law.conv y.law := by
  obtain ⟨g, left, right⟩ := G.exists_smul_eq_inl_inr h
  rw [← (G.perm g).law_filt, Ground.perm_filt, group_smul_coneAdd, left x (Registers.onSites x) hx, right y (Registers.onSites y) hy]
  exact G.tensor.law_sum x y

theorem moment_info {E : SampleSpace → α} (hE : Uniform E) : ∃ C C' : ℝ, ∀ t,
    moment (info (RealFiltration G.Sub) E) t ≠ 0 ∧ moment (info (RealFiltration G.Sub) E) t ≤ exp (C * t ^ 2 + C') := by
  obtain ⟨g, I, eq⟩ := hE.exists_ker_eq_ker_smul
  rw [info_eq_smul eq, info_pattern, Registers.entropyCone_point, Registers.smul_point]
  generalize g • PartitionProfile.block 1 I = z
  refine ⟨2 ^ 19 * ‖Registers.point (G := G) z‖ ^ 2, 18, fun t => ?_⟩
  have prob (x : RealFiltration G.Sub) := x.isProbabilityMeasure_law G.dim_eq
  obtain ⟨s, hs, e⟩ : ∃ s : ℝ, |s| ≤ 1 / 2 ∧ s * (2 * |t|) = t := (abs_choice t).elim
    (fun h => ⟨1 / 2, by norm_num, by linarith⟩) fun h => ⟨-1 / 2, by norm_num, by linarith⟩
  have := moment_of_tails hs (Registers.tail_le (G := G) ((2 * ‖t‖₊) • z))
  simp only [Registers.point_smul, moment_smul, EuclideanCone.norm_smul, NNReal.coe_mul, NNReal.coe_ofNat, coe_nnnorm, Real.norm_eq_abs, e] at this
  have absorb {c : ℝ} (h : 0 ≤ c) : 1 + 16 * exp c ≤ exp (c + 16) := by
    grw [Real.exp_add, ← Real.add_one_le_exp 16]; linarith [Real.one_le_exp h]
  exact ⟨this.1, this.2.trans ((absorb (by positivity)).trans_eq (congrArg exp (by simp only [mul_pow, sq_abs]; ring)))⟩

variable {a b : κ → DigitProfile} {U U' : SampleSpace → κ → 𝓞 F}

theorem AlwaysFull.exists_fresh (h : AlwaysFull X a U) {Z : SampleSpace → α} (hZ : IsLocal Z) : ∃ T, AlwaysFull X a T ∧ Independent T Z :=
  let ⟨g, _, fresh⟩ := h.isLocal.independent_unit.exists_fixing_smul_left hZ
  ⟨_, h.perm g, fresh.of_pair_right⟩

namespace ReceivesPaths

variable (W : ReceivesPaths X G V)

theorem law_window (h : AlwaysFull X a U) (h' : AlwaysFull X a U') : (W.window a U).law = (W.window a U').law := by
  obtain ⟨T, hT, fresh⟩ := h.exists_fresh (h.isLocal.prodMk h'.isLocal)
  have key {U} (h : AlwaysFull X a U) (indep : Independent T U) : (W.window a U).law = (W.window a T).law := by
    rw [← law_eq_of_coneAdd_eq (W.window_add_coneAdd_window h hT indep.symm le_rfl), add_comm,
      law_eq_of_coneAdd_eq (W.window_add_coneAdd_window hT h indep le_rfl)]
  rw [key h fresh.of_pair_left, key h' fresh.of_pair_right]

theorem law_window_add (h : AlwaysFull X (a + b) U) (zero : profileInner a b = 0) :
    (W.window (a + b) U).law = (W.window a U).law.conv (W.window b U).law := by
  have ha : AlwaysFull X a U := h.of_le fun _ _ _ => le_self_add
  have hb : AlwaysFull X b U := h.of_le fun _ _ _ => le_add_self
  obtain ⟨T, hT, fresh⟩ := hb.exists_fresh h.isLocal
  have same := ha.sumElim hb fun u => (HasFullNorm.inner_digitPoint (a := fun k => dilate u (a k)) (b := fun k => dilate u (b k))
    (h.full u)).trans_le (by rw [profileInner_dilate ha.oneDigit, zero])
  have apart := ha.sumElim_of_independent hT fresh.symm
  have := W.isCentered_window ha
  have := W.isCentered_window hT
  rw [W.window_add h, ← W.window_sumElim same, W.law_window same apart, W.window_sumElim apart,
    law_coneAdd_of_independent fresh.symm (W.dependsOnVar_window ha) (W.dependsOnVar_window hT), W.law_window hT hb]

theorem isGaussian_interval {lo hi : ℝ} (pos : 0 < lo) (le : lo ≤ hi) {U : SampleSpace → Unit → 𝓞 F}
    (h : AlwaysFull X (fun _ => .window 1 lo hi) U) : (W.window (fun _ => .window 1 lo hi) U).IsGaussian := by
  obtain ⟨A, rfl⟩ : ∃ A, exp A = lo := ⟨_, Real.exp_log pos⟩
  obtain ⟨w, rfl⟩ : ∃ w, exp w = hi := ⟨_, Real.exp_log (pos.trans_le le)⟩
  obtain ⟨n, lt⟩ := pow_unbounded_of_one_lt (exp w / exp A) one_lt_two
  obtain ⟨B, hB⟩ : ∃ B, exp B = (2 : ℕ) ^ n * exp A := ⟨_, Real.exp_log (by positivity)⟩
  have wB : w ≤ B := Real.exp_le_exp.1 (hB ▸ (div_le_iff₀ pos).1 lt.le)
  obtain ⟨E, hE, -⟩ := h.isLocal.exists_uniform_independent (Unit → ZMod (2 ^ n))
  have full {u v} (h1 : A ≤ u) (h2 : v ≤ B) := alwaysFull_val (X := X) Nat.prime_two pos
    (fun _ => (DigitProfile.isSupportedIn_window 1 (exp u) (exp v)).mono le_rfl (Real.exp_le_exp.2 h1) (hB ▸ Real.exp_le_exp.2 h2)) hE
  obtain ⟨C, C', tails⟩ := moment_info (G := G) hE
  rw [← W.window_val Nat.prime_two pos hE, ← hB] at tails
  refine RealFiltration.isGaussian_of_law_eq ((W.law_window h (full le_rfl wB)).trans (isGaussian_of_divisible G.dim_eq
    (x := fun u v => W.window (fun _ => .window 1 (exp u) (exp v)) fun o k => (E o k).val)
    (fun u v h1 h2 h3 => ⟨W.mean_window (full h1 h3), ?_⟩) (fun u v w h1 h2 h3 h4 => ?_) tails (Real.exp_le_exp.1 le) wB))
  · rw [W.norm_window_sq (full h1 h3)]
    simp [profileInner, logInner_window_self (Real.exp_pos u) (Real.exp_le_exp.2 h2), ← Real.exp_sub]
  have := full h1 h4
  simp only [← window_add_adjacent (Real.exp_le_exp.2 h2) (Real.exp_le_exp.2 h3)] at this ⊢
  refine W.law_window_add (a := fun _ => _) (b := fun _ => _) this
    (Finset.sum_eq_zero fun _ _ => MeasureTheory.integral_eq_zero_of_ae (.of_forall fun x => ?_))
  simp only [DigitProfile.window_apply, Pi.zero_apply, mul_eq_zero, NNReal.coe_eq_zero]
  clear * -
  grind

theorem isGaussian_window (h : AlwaysFull X a U) : (W.window a U).IsGaussian := by
  obtain ⟨lo, pos, n, inside⟩ := exists_isSupportedIn h.oneDigit
  obtain ⟨T, full⟩ : ∃ T, ∀ {a : κ → DigitProfile}, (∀ k, (a k).IsSupportedIn 1 lo (2 ^ n * lo)) → AlwaysFull X a T :=
    ⟨_, fun inside => alwaysFull_val Nat.prime_two pos inside (uniform_uniformVariable _)⟩
  suffices (W.window a T).IsGaussian from RealFiltration.isGaussian_of_law_eq ((W.law_window h (full inside)).trans this)
  refine profile_induction (P := fun a => (W.window a T).IsGaussian) pos ?_ (fun k l h t h1 h2 h3 => ?_)
    (fun a b inside zero ha hb => ?_) (fun a b inside _ lim hb => ?_) inside
  · rw [W.window_zero]; exact RealFiltration.isGaussian_zero G.dim_eq
  · have own := full fun _ => (DigitProfile.isSupportedIn_window 1 l h).mono le_rfl h1 h3
    rw [W.window_smul (own.of_le fun j => by by_cases e : j = k <;> simp [e]), window, path_single own.isLocal]
    exact (W.isGaussian_interval (pos.trans_le h1) h2 (own.comp (e := fun _ : Unit => k) fun _ _ _ => rfl)).smul t
  · exact RealFiltration.isGaussian_of_law_eq ((W.law_window_add (full inside) zero).trans
      ((G.tensor.law_sum ..).symm.trans (G.tensor.isGaussian_sum ha hb)))
  refine RealFiltration.isClosed_isGaussian.mem_of_tendsto (tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => Real.le_sqrt_of_sq_le ?_) (Real.sqrt_zero ▸ lim.sqrt))) (.of_forall hb)
  exact W.dist_window_sq_le ((full (inside n)).of_le fun _ _ _ => le_add_self) ((full (inside n)).of_le fun _ _ _ => le_self_add)

def windowCone (a : κ → DigitProfile) (U : SampleSpace → κ → 𝓞 F) : Set (RealFiltration G.Sub) :=
  {x | ∃ (b : κ → DigitProfile) (t : ℝ≥0), b ≤ t • a ∧ W.window b U = x}

variable (h : AlwaysFull X a U)
include h

theorem isSubcone_windowCone : IsSubcone (W.windowCone a U) where
  zero_mem := ⟨0, 0, by simp, W.window_zero⟩
  smul_mem s := by
    rintro _ ⟨b, t, le, rfl⟩
    exact ⟨_, s * t, mul_smul s t a ▸ smul_le_smul_of_nonneg_left le zero_le, W.window_smul (h.of_le_smul le) s⟩
  coneAdd_mem := by
    rintro _ ⟨b, t, le, rfl⟩ _ ⟨b', t', le', rfl⟩
    have := (add_le_add le le').trans (add_smul t t' a).ge
    exact ⟨_, _, this, W.window_add (h.of_le_smul this)⟩

theorem isFlat_windowCone : IsFlat (W.windowCone a U) := by
  refine ⟨(W.isSubcone_windowCone h).zero_mem, fun x y hx hy => (W.isSubcone_windowCone h).coneAdd_mem x hx y hy, ?_⟩
  have inner {b c} {s t : ℝ≥0} (hb : b ≤ s • a) (hc : c ≤ t • a) : ⟪W.window b U, W.window c U⟫ = profileInner b c :=
    W.inner_window (h.of_le_smul ((add_le_add hb hc).trans (add_smul s t a).ge)) (fun _ _ _ => le_self_add) fun _ _ _ => le_add_self
  rintro _ ⟨b, r, hb, rfl⟩ _ ⟨c, s, hc, rfl⟩ _ ⟨d, t, hd, rfl⟩
  have sum := (add_le_add hc hd).trans (add_smul s t a).ge
  rw [← W.window_add (h.of_le_smul sum), inner hb sum, inner hb hc, inner hb hd,
    profileInner_add_right fun k => ((h.of_le_smul hb).oneDigit k).isCompactlySupported]

theorem isGaussian_of_mem : ∀ x ∈ W.windowCone a U, x.IsGaussian := by
  rintro _ ⟨b, t, le, rfl⟩
  exact W.isGaussian_window (h.of_le_smul le)

theorem jointlyGaussian_window {c : κ → DigitProfile} {s t : ℝ≥0} (hb : b ≤ s • a) (hc : c ≤ t • a) :
    (W.window b U).JointlyGaussian (W.window c U) :=
  RealFiltration.jointlyGaussian_of_mem (W.isSubcone_windowCone h) (W.isGaussian_of_mem h) ⟨b, s, hb, rfl⟩ ⟨c, t, hc, rfl⟩

end ReceivesPaths

end FontaineMazurTheory.Window
