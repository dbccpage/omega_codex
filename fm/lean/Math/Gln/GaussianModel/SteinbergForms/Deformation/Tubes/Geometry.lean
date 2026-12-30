import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.Pencil
import Gln.GaussianModel.SteinbergForms.HalfSpace.Building.Chamber
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.Polydiscs

noncomputable section

namespace SteinbergForms.Deform.Tube

open SteinbergRankThree.Half SteinbergRankThree.Half.Coef Filter Topology Abelian Pair Matrix
open Fintype (card)
open scoped NNReal

variable [Datum] {ι : Type} [Fintype ι] [DecidableEq ι] {k j J R : ℕ} {g h a : LocalGL₂} {z z' : Hs₂} {𝕜 : Coef} {w : ι → ℝ} {κ : ℝ}

theorem inv_pow_mul_height_lt' {P : Type} [Leaf P] {z : P} (r : z ∈ region P R) : (ℓ : ℝ≥0)⁻¹ ^ (R + 1) * height z < 1 := by
  grw [mem_region_iff_height.1 r, pow_succ', inv_pow, inv_mul_cancel_right₀ (pow_pos ell_pos _).ne']; exact inv_lt_one_of_one_lt₀ one_lt_ell

theorem nnnorm_form_eq {z : Hs m} (r : z ∈ region _ R) {b c} (h : ‖c - z.form b‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ (R + 1) * ‖b‖₊) : ‖c‖₊ = ‖z.form b‖₊ := by
  obtain rfl | n := eq_or_ne b 0
  · simpa using h
  have : ‖c - z.form b‖₊ < ‖z.form b‖₊ := by
    grw [h, z.le_height_mul_form b, ← mul_assoc]; exact mul_lt_of_lt_one_left (by simpa) (inv_pow_mul_height_lt' r)
  simpa [this.le] using IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm this.ne

theorem spread_of_disc (r : z ∈ region _ R) (d : z' ∈ disc z ((ℓ : ℝ≥0)⁻¹ ^ (R + 1))) (j) : Lam.spread (z' j) (z j) = 1 :=
  Lam.spread_eq_one.2 fun a => nnnorm_form_eq (mem_region_pi.1 r j) <| by
    simp only [Hs.form_apply, ← Finset.sum_sub_distrib, ← smul_sub, mul_comm _ ‖a‖₊]
    exact IsUltrametricDist.nnnorm_sum_le_of_forall_le fun i _ => (nnnorm_smul ..).trans_le <|
      mul_le_mul' (nnnorm_le_pi_nnnorm ..) (Fin.lastCases (by simp) (fun i => d ⟨j, i⟩) i)

theorem _root_.SteinbergForms.Deform.IsFrame.move (f : IsFrame R h) (γ : Γ) : IsFrame R (unitMat γ.1 * h) := fun i => by
  rw [Pi.mul_apply, ← Γ.toGL_toSL, Units.val_mul, det_mul, show (Γ.toSL γ i).toGL.1.det = 1 from (Γ.toSL γ i).2, one_mul]; exact f i

theorem eventually_weights (w : ι → ℝ) (p : 0 < κ) : ∀ᶠ J : ℕ in atTop, ∀ i, w i ≤ κ * J :=
  eventually_all.2 fun _ => (tendsto_natCast_atTop_atTop.const_mul_atTop p).eventually_ge_atTop _

instance : Nonempty (Tub 𝕜 ι) := ⟨⊥, 0⟩

namespace Setting

variable (S : Setting ι)

def base (z : Hs₂) : Coef := S.tubes.field ⊔ (eventually_has z).exists.choose

theorem has (l : S.base z ≤ 𝕜) : 𝕜.Has z := fun v => (sup_le_iff.1 l).2 ((eventually_has z).exists.choose_spec v)

def IsCanon (k : ℕ) (h : LocalGL₂) (z : Hs₂) (τ : Tub (S.base z) ι) : Prop := Describes τ (S.set k h z) (S.coords k h z) k ∧ 0 < τ.degree

@[irreducible] def canon (k : ℕ) (h : LocalGL₂) (z : Hs₂) : Tub (S.base z) ι := Classical.epsilon (S.IsCanon k h z)

def levelTube (𝕜 : Coef) (k : ℕ) (h : LocalGL₂) (z : Hs₂) : Tub 𝕜 ι := (S.canon k h z).lift 𝕜

def deg (k : ℕ) (h : LocalGL₂) (z : Hs₂) : ℝ := (S.canon k h z).degree / (S.q ^ k) ^ card ι

def Ready (k : ℕ) (h : LocalGL₂) : Prop := ∀ z ∈ region Hs₂ S.R, S.IsCanon k h z (S.canon k h z)

def Fits (w : ι → ℝ) : Prop := ∀ i j, S.block i = S.block j → w j = w i

theorem eventually_ready (f : IsFrame S.R h) : ∀ᶠ k in atTop, S.Ready k h := by
  obtain ⟨δ, -, H⟩ := S.exists_pencil
  filter_upwards [H h f] with k ⟨D, _, H⟩ z m
  obtain ⟨L, p, s⟩ := H z m
  replace s := s z ⟨m, by simp⟩
  have d := s.describes le_sup_left (S.has le_rfl)
  rw [canon]
  exact Classical.epsilon_spec (p := S.IsCanon k h z) ⟨_, d, d.tube.degree_pos
    (d.points.ge ⟨S.tubes.zero_mem .., by simp [ev_at_zero, Equations.eqn, S.tubes.const_zero, S.tubes.slope_zero]⟩) (by simp [Pencil.T, p])⟩

variable {S}

namespace Ready

variable (r : S.Ready k h) (m : z ∈ region Hs₂ S.R) (l : S.base z ≤ 𝕜)

include r m l

theorem describes : Describes (S.levelTube 𝕜 k h z) (S.set k h z) (S.coords k h z) k := (r z m).1.lift l

theorem degree : (S.levelTube 𝕜 k h z).degree = (S.canon k h z).degree := ((r z m).1.tube.extend_field l).2

theorem same {τ : Tub 𝕜 ι} (d : Describes τ (S.set k h z) (S.coords k h z) k) (p : 0 ≤ κ) (b : ∀ i, w i ≤ κ * k) : (S.levelTube 𝕜 k h z).Same τ w κ :=
  (r.describes m l).same_of_near d p b fun i => ⟨k, b i, by simp⟩

end Ready

variable (S)

theorem eventually_deg_le (f : IsFrame S.R h) : ∀ᶠ k in atTop, ∃ B, ∀ z ∈ region Hs₂ S.R, S.deg k h z ≤ B := by
  obtain ⟨δ, -, H⟩ := S.exists_pencil
  filter_upwards [H h f, S.eventually_ready f, eventually_weights (1 : ι → ℝ) one_pos] with k ⟨D, pos, H⟩ r b
  refine ⟨D ^ card ι / (S.q ^ k) ^ card ι, fun z m => div_le_div_of_nonneg_right ?_ (by positivity)⟩
  obtain ⟨L, p, s⟩ := H z m
  have d := (s z ⟨m, by simp⟩).describes le_sup_left (S.has le_rfl)
  have (b : ι) (v) : L.u (L.y b v) ∈ polys ι (S.base z) D := polys_of_le le_sup_left (p b v).1
  rw [← r.degree m le_rfl, (r.same m le_rfl d zero_le_one b).degree fun _ => one_pos]
  exact d.tube.degree_le pos fun b => smul_mem_polys (inv_mem (pow_mem (natCast_mem ..) _))
    (add_mem (this b _) (sum_mem fun v _ => smul_mem_polys (mul_mem (pow_mem (natCast_mem ..) _) (S.has le_rfl v)) (this b _)))

def Carried (w : ι → ℝ) (κ : ℝ) (ψ : Germ ι ι Cl) (g h : LocalGL₂) (j k : ℕ) : Prop := S.Ready k h ∧ S.Ready (k + j) g ∧
  ∀ z ∈ region Hs₂ S.R, ∀ 𝕜 ≥ S.base z, ∀ {r} {e : Fin r → MvPowerSeries ι Cl}, IsBasis 𝕜 ψ e → ((S.levelTube 𝕜 k h z).pull 𝕜 ψ.pull).Same (S.levelTube 𝕜 (k + j) g z) w κ

theorem carried (r : S.Ready k h) (r' : S.Ready (k + j) g) (l : J ≤ k) (p : 0 ≤ κ) (b : ∀ i, w i ≤ κ * J) {ψ} {A : GL ι Cl} (a : Block S.tubes.field w A.1)
    (a' : Block S.tubes.field w A⁻¹.1) (c : ∀ z ∈ region Hs₂ S.R, S.tubes.Carries ψ A g h z S.R j k ((ℓ : ℝ≥0)⁻¹ ^ (S.P + J))) : S.Carried w κ ψ g h j k := by
  refine ⟨r, r', fun z m 𝕜 le _ e B => ?_⟩
  have up {A} (a : Block S.tubes.field w A) : Block 𝕜 w A := ⟨fun _ _ => int_mono (le_sup_left.trans le) (a.int _ _), a.zero⟩
  have d := ((r.describes m le).mono l).pull B
  have d' := (r'.describes m le).mono (le_add_right l)
  have t := (c z m).tube (ρ := fun _ => (ℓ : ℝ≥0)⁻¹ ^ S.P) fun _ => ⟨small_anti le_self_add, S.le⟩
  rw [show {x | ‖x‖₊ < 1 ∧ ψ.ev x ∈ S.set k h z} = S.set (k + j) g z from Set.ext fun x => ⟨fun m => (t x m.1).1 m.2, fun m => ⟨d'.lt_one m, (t x (d'.lt_one m)).2 m⟩⟩] at d
  refine (d'.same_of_unit d p b (up a) (up a') A.inv_mul fun x n i => ?_).symm
  have int : ψ.IsInt := ⟨𝕜, B.germ⟩
  have := ((c z m).eqn i).ev_le (d'.lt_one n).le
  rw [ev_sub (int.pull_mem (S.eqn_analytic ..)) (sum_mem fun _ _ => Subalgebra.smul_mem _ (S.eqn_analytic ..) _) (d'.lt_one n), int.ev_pull (S.eqn_analytic ..) (d'.lt_one n),
    ← mix, ev_mix (S.eqn_analytic _ _ _) (d'.lt_one n), pow_add, ← nnnorm_div_le] at this
  convert this using 2; simp only [coords, mul_sub, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

theorem eventually_iterate (w : ι → ℝ) (f : IsFrame S.R h) (p : 0 < κ) : ∀ᶠ k in atTop, ∀ j, S.Carried w κ (S.φ.iterate j) h h j k := by
  obtain ⟨J, b⟩ := (eventually_weights w p).exists
  filter_upwards [S.tubes.carries_iterate _ h f _ (pow_pos (inv_pos.2 ell_pos) (S.P + J)), eventually_forall_ge_atTop.2 (S.eventually_ready f), eventually_ge_atTop J] with k c r l j
  exact S.carried (A := 1) (r k le_rfl) (r _ le_self_add) l p.le b .one .one (c j)

theorem eventually_lifts (W : S.Fits w) (f : IsFrame S.R h) (p : 0 < κ) (γ j) : ∀ᶠ k in atTop, ∀ ψ, S.Lifts γ j ψ → S.Carried w κ ψ (unitMat γ.1 * h) h j k := by
  obtain ⟨J, b⟩ := (eventually_weights w p).exists
  obtain ⟨A, int, one, c⟩ := S.tubes.carries γ j
  have z (i j) (n : S.block i ≠ S.block j) : A.1 i j = 0 := (one i j (by grind)).trans (one_apply_ne (by grind))
  have z' (i j) (n : S.block i ≠ S.block j) : A⁻¹.1 i j = 0 := by
    have : Commute A.1 (diagonal fun c => if S.block c = S.block j then 1 else 0) := by
      ext b c; by_cases e : S.block b = S.block c <;> simp [e, z]
    simpa [n, -coe_units_inv] using congr($this.units_inv_left.eq i j)
  filter_upwards [c _ h f _ (pow_pos (inv_pos.2 ell_pos) (S.P + J)), S.eventually_ready f, (tendsto_add_atTop_nat j).eventually (S.eventually_ready (f.move γ)),
    eventually_ge_atTop J] with k c r r' l ψ L
  exact S.carried r r' l p.le b ⟨fun i j => (int i j).1, fun i j n => z i j (mt (W i j) n)⟩ ⟨fun i j => (int i j).2, fun i j n => z' i j (mt (W i j) n)⟩ (c ψ L)

def Mild (C : ℕ) (a : GL (Fin n) ℚ_[ℓ]) (z : Hs m) : Prop :=
  (∃ t : ℚ_[ℓ], ‖t‖₊ = 1 ∧ a.1 = t • 1) ∨ ∃ K, (∀ j k, ‖a.1 j k‖₊ ≤ K ∧ ‖a⁻¹.1 j k‖₊ ≤ K) ∧ K * height z ≤ ℓ ^ C ∧ K * height (a • z) ≤ ℓ ^ C

theorem Mild.inv {C a} {z : Hs m} (h : Mild C a z) : Mild C a⁻¹ (a • z) :=
  h.imp (fun ⟨t, o, e⟩ => ⟨t⁻¹, by simpa, Units.inv_eq_of_mul_eq_one_right (by simp [e, smul_smul, show t ≠ 0 by rintro rfl; simp at o])⟩)
    fun ⟨K, a, b, c⟩ => ⟨K, fun j k => (a j k).symm, c, by rwa [inv_smul_smul]⟩

theorem change_mem {C : Fin 2 → ℕ} (c : ∀ i, Mild (C i) (a i) (z i)) (l : S.base z ≤ 𝕜) (i j) : (ℓ : Cl) ^ (S.block i).elim 0 C * S.tubes.change a z i j ∈ 𝕜.int := by
  obtain e | ⟨b, e⟩ := (S.block i).eq_none_or_eq_some
  · simpa [S.tubes.change_scalar a z i j (t := 1) (by simp [e]), e] using SteinbergRankThree.Entries.one (S := 𝕜.int) i j
  obtain ⟨t, o, s⟩ | ⟨K, p, q, -⟩ := c b
  · rw [S.tubes.change_scalar a z i j (t := t) (by simpa [e]), e, Algebra.smul_def]
    exact mul_mem (pow_mem (natCast_mem ..) _) (mul_mem ⟨𝕜.algebraMap_mem _, by rw [nnnorm_algebraMap']; fin_cases b <;> simp [o]⟩ (SteinbergRankThree.Entries.one i j))
  refine ⟨mul_mem (pow_mem (natCast_mem ..) _) (S.tubes.change_mem _ _ _ _ (S.has l)), ?_⟩
  simpa [e] using inv_mul_le_one_of_le₀ ((S.tubes.change_le a z i j e p).trans q) zero_le

theorem eventually_frame {C : Fin 2 → ℕ} (W : S.Fits w) (f : IsFrame S.R h) (f' : IsFrame S.R (h * a)) (m : z ∈ region Hs₂ S.R) (m' : a • z ∈ region Hs₂ S.R)
    (c : ∀ i, Mild (C i) (a i) (z i)) (p : 0 < κ) : ∀ᶠ k in atTop, ∀ 𝕜, S.base z ≤ 𝕜 → S.base (a • z) ≤ 𝕜 → ∃ T T',
      (S.levelTube 𝕜 k h (a • z)).Shrinks T w (fun i => 2 * (S.block i).elim 0 C) ∧ (S.levelTube 𝕜 k (h * a) z).Shrinks T' w (fun i => 2 * (S.block i).elim 0 C) ∧
      (Pair.join (S.levelTube 𝕜 k h (a • z)).E T).Same (.join (S.levelTube 𝕜 k (h * a) z).E T') w κ := by
  obtain ⟨J, b⟩ := (eventually_weights w p).exists
  obtain ⟨d, le⟩ := Finite.exists_le fun i => 2 * (S.block i).elim 0 C
  filter_upwards [S.eventually_ready f, S.eventually_ready f', eventually_ge_atTop (J + d)] with k r r' n 𝕜 l l'
  refine ((r.describes m' l').mono n).frame ((r'.describes m l).mono n) le
    ⟨S.tubes.change_inv a z, fun i j => ⟨S.change_mem c l i j, S.change_mem (a := a⁻¹) (fun i => (c i).inv) l' i j⟩, fun i j =>
      (em (S.block i = S.block j)).imp (fun e => ⟨W i j e, by rw [e]⟩) fun n => ⟨S.tubes.change_eq_zero _ _ _ _ n, S.tubes.change_eq_zero _ _ _ _ n⟩⟩ p.le b
    (fun x l => funext fun i => ?_) fun x p q => by simp only [mem_set, p, q, mul_smul]
  rw [coords, S.tubes.eqn_mul, ← mix, ev_mix (S.eqn_analytic _ _ _) l]; simp only [coords, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

theorem exists_slow : ∃ C : ℕ, ∀ h, IsFrame S.R h → ∀ z ∈ region Hs₂ S.R, ∀ z' ∈ region Hs₂ S.R, ∀ J : Fin 2 → ℕ,
    (∀ v, ‖coord z' v - coord z v‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ (C + J v.1)) → ∀ w : ι → ℝ, ∀ κ > 0, (∀ i, ∀ j ∈ S.block i, w i ≤ κ * J j) →
      ∀ᶠ k in atTop, ∀ 𝕜, S.base z ≤ 𝕜 → S.base z' ≤ 𝕜 → (S.levelTube 𝕜 k h z).Same (S.levelTube 𝕜 k h z') w κ := by
  obtain ⟨δ, -, H⟩ := S.tubes.locally
  obtain ⟨B, H⟩ := H S.R
  obtain ⟨C, big, le⟩ := ((eventually_ge_atTop (S.R + 1)).and (eventually_mul_le B (pow_pos (inv_pos.2 ell_pos) S.P))).exists
  refine ⟨C, fun h f z m z' m' J d w κ p W => ?_⟩
  filter_upwards [H h f, S.eventually_ready f, eventually_weights w p] with k ⟨M, _, H⟩ r b 𝕜 l l'
  have A {z z' x} (m : z ∈ region Hs₂ S.R) (m' : z' ∈ region Hs₂ S.R) (d : ∀ v, ‖coord z' v - coord z v‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ (C + J v.1)) (n : x ∈ S.set k h z) :
      x ∈ S.set k h z' ∧ ∀ i, ‖S.coords k h z' x i - S.coords k h z x i‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ (S.block i).elim k J := by
    obtain ⟨c, c₁, u, -, -, bound, s⟩ := H z m
    have a := (S.mem_set_of_selects (s z m (by simp)) c₁).1 n
    refine (and_iff_right_of_imp fun e => (S.mem_set_of_selects (s z' m' fun j => ?_) c₁).2 ⟨a.1, fun i => nnnorm_le_of_sub ((e i).trans (small_anti (Nat.zero_le _))) (a.2 i)⟩).2 fun i => ?_
    · exact (spread_of_disc m (fun v => (d v).trans (small_anti (le_add_right big))) j).trans_le le_self_add
    simp only [coords, ← mul_sub, nnnorm_div_le, S.ev_eqn (S.tubes.lt_one _ _ _ n.1), add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← sub_mul]
    refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun v _ => ?_
    by_cases e : S.block i = some v.1
    · grw [nnnorm_mul, d, (bound x a.1 i).2, e, pow_add, mul_right_comm, le]; rfl
    · simp [S.tubes.slope_eq_zero _ _ _ _ e]
  have e : S.set k h z' = S.set k h z := Set.ext fun _ => ⟨fun n => (A m' m (fun v => near_symm (d v)) n).1, fun n => (A m m' d n).1⟩
  exact (r.describes m l).same_of_near (e ▸ r.describes m' l') p.le b fun i =>
    ⟨_, by cases e : S.block i; exacts [b i, W i _ e], fun x n => (A m m' d n).2 i⟩

end Setting

end SteinbergForms.Deform.Tube
