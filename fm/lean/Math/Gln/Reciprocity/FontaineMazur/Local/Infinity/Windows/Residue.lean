import Gln.Reciprocity.FontaineMazur.Local.Infinity.Windows.WindowLaws
import Gln.Reciprocity.FontaineMazur.Windows.Congruence

open Filter Topology CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Window FontaineMazurTheory.Registers
open Real (exp log)
open FontaineMazurTheory.Local.Infinity.Poles (Ball)
open FontaineMazurTheory.Local.Lattice (levels)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Local.Infinity.Legs

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ} {V : FieldDepths P ℚ} {X : FiltrationCone ℚ}
  (W : ReceivesPaths X G V) {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

variable {a l e : ℝ} {f : Ω → ℤ} {c p n : ℕ} {d : Λ}

def Shifts (c p : ℕ) (f : Ω → ℤ) : Prop :=
  ∃ (σ : ℕ → Equiv.Perm Ω) (s : Finset ℤ), s.card ≤ c ∧ ∀ y < p, ∀ x, f (σ y x) - (f x + y) ∈ s

theorem shifts_value (n p : ℕ) : Shifts (p / 2 ^ n + 2) p (value n) := by
  refine ⟨fun y => .addRight (y : Ball n), (Finset.range (p / 2 ^ n + 2)).image fun j => -((2 ^ n * j : ℕ) : ℤ),
    Finset.card_image_le.trans (by simp), fun y lt x => Finset.mem_image.2 ⟨(x.val + y) / 2 ^ n, Finset.mem_range.2 ?_, ?_⟩⟩
  · exact Nat.lt_succ_of_le ((Nat.div_le_div_right (add_le_add x.val_lt.le lt.le)).trans_eq (Nat.add_div_left _ (by positivity)))
  · simp only [value, Equiv.coe_addRight, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
    have := Nat.mod_add_div (x.val + y) (2 ^ n)
    omega

theorem shifts_spaced (n N R p : ℕ) : Shifts (p / 2 ^ n + 2) p (spaced n N R) := by
  obtain ⟨σ, s, card, mem⟩ := shifts_value n p
  refine ⟨fun y => (σ y).prodCongr (.refl _), s, card, fun y lt x => ?_⟩
  convert mem y lt x.1 using 1
  simp only [spaced, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply]
  ring

theorem shifts_digits {N : ℕ} (lt : p < 2 ^ (n + N)) : Shifts 2 p (spaced n N (2 ^ n)) := by
  obtain ⟨e, eq⟩ := exists_digits (n := n) (N := N) rfl
  obtain ⟨σ, s, card, mem⟩ := shifts_value (n + N) p
  exact ⟨fun y => e.symm.permCongr (σ y), s, by simpa [Nat.div_eq_of_lt lt] using card, fun y lt x => by
    simpa [← eq] using mem y lt (e x)⟩

namespace WindowLaws

section Exact
variable (prime : p.Prime) (τ : Ω ≃ Ω' × ZMod p) (residue : ∀ x, (τ x).2 = f x)
include prime residue

theorem uniformMod (Q : Placement Ω) : LatticeBox.UniformMod (Pi.basisFun ℤ Unit) p fun o _ => f (Q.get o) := by
  have := NeZero.mk prime.ne_zero
  have u : Discrete.Uniform (LatticeBox.coordMod (Pi.basisFun ℤ Unit) p ∘ fun o _ => f (Q.get o)) := by
    convert ((Q.map τ).snd.map (Equiv.funUnique Unit _).symm).uniform using 1
    ext o
    simp [residue, LatticeBox.coordMod]
  exact ⟨Q.uniform.isLocal.comp fun x (_ : Unit) => f x, u, u.isLocal.independent_unit⟩

theorem wide_of_residue (nonneg : 0 ≤ l) (period : l ≤ log p) : Wide X l f :=
  ⟨nonneg, alwaysFull_intCast (n := 1) prime (Real.exp_pos 0) (by simp)
    (fun _ => isSupportedIn_interval (Nat.cast_pos.2 prime.pos) period 0) ((pow_one p).symm ▸ uniformMod prime τ residue _)⟩

theorem pair_congr (nonneg : 0 ≤ l) (period : l ≤ log p) (pos : 0 < d) (depth : d ≤ exp a • P p) {f' : Ω → ℤ}
    (residue' : ∀ x, (τ x).2 = f' x) (u : G.points.Point Ω) :
    (G.pairingAt d).pair u (legs W a l f) = (G.pairingAt d).pair u (legs W a l f') := by
  have std := (Placement.std Ω 0).uniform
  rw [G.pairingAt_pair pos, G.pairingAt_pair pos, filt_legs W ((wide_of_residue prime τ residue nonneg period).alwaysFull a std),
    filt_legs W ((wide_of_residue prime τ residue' nonneg period).alwaysFull a std)]
  refine congrArg (· / _) ((W.congruentMod_of_modEq (Real.exp_pos a) (Real.exp_pos a).le (fun _ μ hμ => ?_) notMem_ramified_rat
    (uniformMod prime τ residue _) (fun _ => isSupportedIn_interval (Nat.cast_pos.2 prime.pos) period a)
    (uniformMod prime τ residue' _).isLocal
    fun o _ => (ZMod.intCast_eq_intCast_iff ..).1 ((residue _).symm.trans (residue' _))).mono pos.le depth _)
  rw [interval, ModP.DigitProfile.window_apply]
  split_ifs with h
  exacts [by simpa using h.2.1.le, by simpa using hμ.le]

end Exact

theorem le_inner_infoSubWhole_legs_for_noise (h : Wide X l f) (a : ℝ) {α β : Type} {Z : Ω → α} (hZ : IsUniform Z) {carry : Ω → β} {s : Finset β}
    (mem : ∀ x, carry x ∈ s) (known : ∀ x x', carry x = carry x' → Z x = Z x' → f x = f x') :
    -(2 * √(log s.card) * √l) ≤ ⟪G.points.noise Z, legs W a l f⟫ := by
  have := Fintype.ofFinite Ω
  have Q := Placement.std Ω 0
  have near := (Point.dist_info_le (G := G) (Z := fun x => (Z x, f x)) (Z' := Z) carry fun x x' e => by simpa using known x x' e).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Finset.entropy_le_log_card Finset.univ_nonempty fun x _ => mem x)) zero_le_two)
  have whole : ⟪G.points.whole Ω, legs W a l f⟫ ≤ ⟪Point.info G fun x => (Z x, f x), legs W a l f⟫ := by
    rw [← Point.inner_read _ _ Q, ← Point.inner_read _ _ Q, whole_read, Point.info_read, h.read_legs,
      ← Q.uniform.condProj_info (Z' := (fun x => (Z x, f x)) ∘ Q.get) fun _ _ e => congrArg (fun x => (Z x, f x)) e]
    exact ModP.DependsOnVar.inner_le_inner_condProj ((W.dependsOnVar_window (h.alwaysFull a Q.uniform)).mono
      fun _ _ e => by simp only [(Prod.mk.inj e).2]) _
  have move := le_of_abs_le (G.points.innerPairing.abs_pair_sub_le_left (Point.info G fun x => (Z x, f x)) (Point.info G Z) (legs W a l f))
  rw [Points.innerPairing_pair, Points.innerPairing_pair, ← Real.sqrt_sq (EuclideanCone.norm_nonneg (legs W a l f)), h.norm_sq] at move
  rw [G.points.noise_inner_infoSubWhole_left, Witt.points_info hZ, ← G.points.whole_inner]
  linear_combination whole + move + √l * near

theorem noise_neg_le_pair_legs_of_sub_mem (h : Wide X l f) (prime : p.Prime) (shifts : Shifts c p f) (pos : 0 < d) (depth : d ≤ exp a • P p)
    (period : l ≤ log p) (hc : log c ≤ e) {α : Type} {Z : Ω → α} (hZ : IsUniform Z) {s : Finset (ZMod p)} (hs : log s.card ≤ e)
    (few : ∀ x x', Z x = Z x' → (f x - f x' : ZMod p) ∈ s) :
    -((4 * ‖G.points.noise Z‖ + 3 * √l) * √e) ≤ (G.pairingAt d).pair (G.points.noise Z) (legs W a l f) := by
  have := NeZero.mk prime.ne_zero
  obtain ⟨σ, t, card, mem⟩ := shifts
  have ht := (Scale.log_natCast_mono card).trans hc
  have e0 := (Real.log_natCast_nonneg c).trans hc
  obtain ⟨F, τ, residue, carry⟩ : ∃ (F : Ω × ZMod p → ℤ) (τ : Ω × ZMod p ≃ Ω × ZMod p), (∀ z, (τ z).2 = F z) ∧ ∀ z, f z.1 - F z ∈ t :=
    ⟨fun z => f ((σ z.2.val).symm z.1) + z.2.val,
      (Equiv.prodCongrLeft fun y : ZMod p => (σ y.val).symm).trans (.prodCongrRight fun x => .addLeft (f x : ZMod p)),
      fun ⟨x, y⟩ => by simp, fun z => by simpa only [Equiv.apply_symm_apply] using mem _ z.2.val_lt ((σ z.2.val).symm z.1)⟩
  have residue' (z) : (τ z).2 = (((F z : ZMod p).val : ℤ) : ZMod p) := by simp [residue]
  have one : IsUniform fun y : ZMod p => y := isUniform_of_injective fun _ _ => id
  have h1 := (show Wide X l fun z : Ω × ZMod p => f z.1 by simpa using h.add_right (0 : ZMod p → ℤ)).dist_le W
    (wide_of_residue prime τ residue h.nonneg period) a carry
  have h2 := le_inner_infoSubWhole_legs_for_noise W (wide_of_residue prime τ residue' h.nonneg period) a (Z := fun z => (Z z.1, z.2)) (hZ.prodMap one)
    (fun z => Finset.mk_mem_product (carry z) (few z.1 (Function.invFun Z (Z z.1)) (Function.invFun_eq ⟨_, rfl⟩).symm))
    fun z z' same known => by
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj same
      replace e₁ := congrArg (Int.cast (R := ZMod p)) e₁
      rw [(Prod.mk.inj known).1] at e₂
      push_cast at e₁
      rw [show (F z : ZMod p) = F z' by linear_combination e₂ - e₁]
  rw [G.points.noise_infoSubWhole_prodMap hZ one, G.points.noise_infoSubWhole_of_injective (Z := fun y : ZMod p => y) fun _ _ => id] at h2
  replace h2 := h2.trans ((G.pairingAt d).inner_le_pair ..)
  rw [← pair_congr W prime τ residue h.nonneg period pos depth residue'] at h2
  have h3 := neg_le_of_abs_le (((G.pairingAt d).abs_pair_sub_le_right (G.points.sum (G.points.noise Z) 0) ..).trans
    (mul_le_mul_of_nonneg_left h1 (EuclideanCone.norm_nonneg _)))
  rw [← h.sum_zero, Points.Pairing.pair_sum, Points.Pairing.pair_zero, G.points.norm_sum_zero] at h3
  have h4 : √(log (t ×ˢ s).card) ≤ 3 / 2 * √e := Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [mul_pow, Real.sq_sqrt e0, Finset.card_product]; linarith [Scale.log_natCast_mul_le t.card s.card]⟩
  linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) (EuclideanCone.norm_nonneg (G.points.noise Z)),
    mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg l)]

end WindowLaws

theorem Wide.noise_neg_le_pair_legs (h : Wide X l f) (prime : p.Prime) (shifts : Shifts c p f) (pos : 0 < d) (depth : d ≤ exp (a + e) • P p)
    (period : l ≤ log p + e) (hc : log c ≤ e) {α : Type} {Z : Ω → α} (hZ : IsUniform Z) {s : Finset (ZMod p)} (hs : log s.card ≤ e)
    (few : ∀ x x', Z x = Z x' → (f x - f x' : ZMod p) ∈ s) :
    -((5 * ‖G.points.noise Z‖ + 3 * √l) * √e) ≤ (G.pairingAt d).pair (G.points.noise Z) (legs W a l f) := by
  have e0 := (Real.log_natCast_nonneg c).trans hc
  have n0 := EuclideanCone.norm_nonneg (G.points.noise Z)
  obtain short | long := le_total l e
  · refine (neg_le_neg (mul_le_mul ?_ (Real.le_sqrt_of_sq_le ((h.norm_sq W a).trans_le short)) (EuclideanCone.norm_nonneg _)
      (by positivity))).trans ((G.pairingAt d).neg_le_pair ..)
    linarith [Real.sqrt_nonneg l]
  have h' := h.mono (sub_nonneg.2 long) (by linarith)
  have h1 := WindowLaws.noise_neg_le_pair_legs_of_sub_mem W h' prime shifts pos depth (by linarith) hc hZ hs few
  have h2 : dist (legs W (a + e) (l - e) f) (legs W a l f) ≤ √e :=
    Real.le_sqrt_of_sq_le ((h'.dist_sq_le W h _ _).trans (by simp [abs_of_nonneg e0]))
  linarith [le_of_abs_le (((G.pairingAt d).abs_pair_sub_le_right (G.points.noise Z) ..).trans (mul_le_mul_of_nonneg_left h2 n0)),
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (sub_le_self l e0)) (Real.sqrt_nonneg e)]

theorem noise_small_pair_infoSubWhole_legs {I : Type} {S : Scale I} {A α : I → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] {a l : I → ℝ}
    {c p : I → ℕ} {d : I → Λ} {f : ∀ i, A i → ℤ} (h : ∀ i, Wide X (l i) (f i)) (bounded : S.Bounded l) (prime : ∀ i, (p i).Prime)
    (shifts : ∀ i, Shifts (c i) (p i) (f i)) (hc : S.Small fun i => log (c i)) (pos : ∀ i, 0 < d i)
    (depth : ∃ e, S.Small e ∧ ∀ i, d i ≤ exp (a i + e i) • P (p i)) (period : S.Small fun i => l i - log (p i))
    {Z : ∀ i, A i → α i} (hZ : ∀ i, IsUniform (Z i)) (norm : S.Bounded fun i => ‖G.points.noise (Z i)‖ ^ 2)
    {s : ∀ i, Finset (ZMod (p i))} (hs : S.Small fun i => log (s i).card)
    (few : ∀ i x x', Z i x = Z i x' → (f i x - f i x' : ZMod (p i)) ∈ s i) :
    S.Small fun i => -(G.pairingAt (d i)).pair (G.points.noise (Z i)) (legs W (a i) (l i) (f i)) := by
  obtain ⟨e₀, small, depth⟩ := depth
  obtain ⟨e, he, -, le⟩ := ((small.max period).max (hc.max hs)).exists_nonneg
  refine (((he.short_sqrt.mul norm).const_mul 5).add ((he.short_sqrt.mul_sqrt bounded).const_mul 3)).mono fun i => ?_
  simp only [max_le_iff] at le
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := le i
  linarith [(h i).noise_neg_le_pair_legs W (a := a i) (prime i) (shifts i) (pos i)
    ((depth i).trans (smul_le_smul_of_nonneg_right (by gcongr) (P.nonneg _))) (sub_le_iff_le_add'.1 h2) h3 (hZ i) h4 (few i)]

end FontaineMazurTheory.Local.Infinity.Legs
