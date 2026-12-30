import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.Main
import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.ThomDivisors

noncomputable section
namespace FormsAsCovers.Near.Copy
open Grand Filter Topology NumberField Infinity Real
open Grand.Limit hiding Tame
open FormsAsCovers.Graph (Pair IsDivisor)
open FormsAsCovers.Tests.Flat (IsUnits)
open FormsAsCovers.Tube (view)
open Patch (Complexify InPatch Represents rho)
open Polar (pol)
open scoped Matrix Matrix.Norms.Operator

variable {n k : ℕ} (K : Complexify n k)

def toComplex : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Fin k → Fin k → ℂ :=
  ⟨⟨fun h i j => K.e (h *ᵥ K.e.symm (Pi.single j 1)) i, fun _ _ => by ext; simp [Matrix.add_mulVec]⟩, fun _ _ => by ext; simp [Matrix.smul_mulVec]⟩

theorem toComplex_mulVec {h} (c : Commute K.J h) (v) : Matrix.of (toComplex K h) *ᵥ v = K.e (h *ᵥ K.e.symm v) := by
  have turn v : K.e (h *ᵥ K.J *ᵥ v) = Complex.I • K.e (h *ᵥ v) := by rw [← K.e_J, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, c.eq]
  rw [show K.e.symm v = ∑ a, ((v a).re • K.e.symm (Pi.single a 1) + (v a).im • K.J *ᵥ K.e.symm (Pi.single a 1)) from
    K.e.injective (by ext a; simp [Finset.sum_add_distrib, Pi.single_apply])]
  ext i
  simp only [Matrix.mulVec_sum, Matrix.mulVec_add, Matrix.mulVec_smul, map_sum, map_add, map_smul, turn, Finset.sum_apply]
  show ∑ a, toComplex K h i a * v a = _
  exact Finset.sum_congr rfl fun a _ => by simp [toComplex]; linear_combination -K.e (h *ᵥ K.e.symm (Pi.single a 1)) i * (v a).re_add_im

theorem exists_logs : ∃ C, ∀ {c : Chain n} {b : BlurredBall n n} {x}, c.IsSmoothedChain b → Represents K b.toBallForms x →
    |log (len x.2.2) - log √b.q.trace| ≤ C ∧ |log (len x.2.1) - log √b.q'.trace| ≤ C := by
  obtain ⟨L, pL, hL⟩ := (((EuclideanSpace.equiv (Fin k) ℂ).symm.toContinuousLinearMap.restrictScalars ℝ).comp K.euc.toContinuousLinearMap).bound
  obtain ⟨A, pA, comp⟩ := Patch.exists_comparable K
  obtain ⟨M, big⟩ := (eventually_all.2 fun i => eventually_ge_atTop (n * ‖K.e.symm (Pi.single i 1)‖)).exists
  refine ⟨|log L| + |log A| + |log ((k + 1) * exp M)|, fun {c b x} hb h => ?_⟩
  have tr : b.q'.trace = ‖K.euc.symm x.2.1‖ ^ 2 + ‖K.euc.symm (Complex.I • x.2.1)‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => .trans (by simp) ((h.blur (Pi.single i 1)).trans (by simp; rfl))
  have ρ := Patch.rho_pos hb
  have q := sqrt_pos.2 (Patch.trace_pos hb)
  have q' := pos_of_mul_pos_right ρ q.le
  have right : len x.2.1 ≤ L * √b.q'.trace := by
    grw [← le_sqrt_of_sq_le (x := ‖K.euc.symm x.2.1‖) (tr ▸ le_add_of_nonneg_right (sq_nonneg _)), ← hL]; simp [len_eq_norm]
  have left : len x.2.2 ≤ (k + 1) * exp M * √b.q.trace := by
    grw [Unit.len_le_norm, mul_assoc]; gcongr
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (div_le_iff₀ q).1 (le_exp_of_log_le ?_)
    have : log (√(b.quad _) / _) ≤ _ := (Deep.log_quad_le b.q_nonneg _).trans (big i)
    simpa [h.quad] using this
  have up (v : Vec k) : ‖v‖ ≤ len v := (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).2 (entry_le_len v)
  have both := (comp (c := c) h).2.2.trans (mul_le_mul_of_nonneg_left (mul_le_mul (up _) (up _) (norm_nonneg _) (sqrt_nonneg _)) pA.le)
  have pos := pos_of_mul_pos_right (ρ.trans_le both) pA.le
  have p : 0 < len x.2.1 := pos_of_mul_pos_right pos (sqrt_nonneg _)
  have α := pos_of_mul_pos_left pos p.le
  replace left := log_le_log α left; replace right := log_le_log p right; replace both := log_le_log ρ both
  rw [log_mul (by positivity) (by positivity)] at left right
  rw [rho, log_mul q.ne' q'.ne', log_mul pA.ne' pos.ne', log_mul α.ne' p.ne'] at both
  have a (x : ℝ) := And.intro (le_abs_self (log x)) (abs_nonneg (log x))
  simp only [abs_le]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [a L, a A, a ((k + 1) * exp M)]

variable {j N : ℕ} {P : Type} [Divisors P] [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] {pr : P → Pair n} {i : 𝓞 (Fld n)}

omit [NeZero n] in
open FormsAsCovers.Tube Tests.Global in
theorem commute_frame (hi : i * i = -1) (rot : K.rot = Graph.GraphBandOrders.acting n i) {x} (m : x ∈ frames n) : Commute K.J x.1.1 := by
  have := (Commute.map (mem_linearGL.1 m (.mk0 (i : Fld n) (by simp; rintro rfl; simp at hi))) reframe.symm).units_val
  rw [isInt_mult (a := i) rfl, show reframe.symm (Tests.Global.Frame.toGL x) = adelic x from reframe.symm_apply_apply _] at this
  exact Matrix.ext fun i j => by simpa [Matrix.mul_apply, Prod.fst_sum, adelic_apply, Complexify.J, rot, Graph.GraphBandOrders.acting] using congr(($this.eq i j).1).symm

theorem Many.divisor_of {u : Unimodular n → P → ℝ} (d : ∀ h, DominatedSizeLE (u h) ((2 * h.size) ^ j)) : IsDivisor fun q : Many n P j => u q.1 q.2 := by
  choose a H b c using d
  exact ⟨fun q => H q.1 q.2, ⟨⟨2 * 2 ^ j, fun q => ((b q.1).add (a q.1) q.2).trans_eq (by ring)⟩, fun h => (c h).1⟩,
    ⟨2 * 2 ^ j, fun q => ((b q.1).sub (a q.1) q.2).trans_eq (by ring)⟩, fun h => (c h).2⟩

variable (pr N) in
structure Sees (ε : ℝ) (h : Unimodular n) (p : P) (b : BlurredBall n n) (x : Point k) : Prop where
  patch : InPatch (view (Many.pair (j := 0) pr (h, p)).chain 1) ε b
  cells : Patch.HasCells b N fun i => 𝔸.finite (Tube.diag (Pi.single i 1))
  label : Represents K b.toBallForms x

variable [NeZero k] (hi : i * i = -1) (rot : K.rot = Graph.GraphBandOrders.acting n i) (U : IsUnits fun p => (pr p).chain)
include hi rot U

theorem exists_slots : ∃ N₀, ∃ ε > 0, ∀ N > N₀, ∀ s, ∀ᶠ j in atTop, ∃ u : Many n P j → ℝ, IsDivisor u ∧ ∀ h p b x, Sees K N pr ε h p b x →
    u (h, p) = (pr p).chain.z * slot s (Polar.move (.of (toComplex K h.1.1.1)) 1 x) ∧
      |slot s (Polar.move (.of (toComplex K h.1.1.1)) 1 x) - s.elim (fun s => log (len (cond s x.2.1 x.2.2))) 0| ≤ (2 * h.size) ^ j := by
  obtain ⟨ρ, L, N₀, polar⟩ := exists_polarises k 2
  obtain ⟨A, -, comp⟩ := Patch.exists_comparable K
  obtain ⟨ε, pε, patch⟩ := (((continuous_const_mul A).tendsto' 0 0 (mul_zero A)).eventually (Patch.eventually_leafPatch (k := k) polar.pos)).exists_gt
  obtain ⟨j, V⟩ := (Many.isUnits U).exists
  refine ⟨N₀, ε, pε, fun N big s => ?_⟩
  have : NeZero N := ⟨by omega⟩
  have ez {j} (q : Many n P j) : (view (q.pair pr).chain 1).z = (pr q.2).chain.z := Tube.view_z.trans (Chain.smul_z ..)
  let T := {t : _ × _ × _ × _ // Sees K N pr ε t.1 t.2.1 t.2.2.1 t.2.2.2}
  let S : Sample (Unimodular n) P T := ⟨fun p => (pr p).chain.z, (2 * ·.size), (·.1.1), (·.1.2.1), fun h => by linarith [h.one_le], fun _ => Chain.z_nonneg _,
    (convex_z U).isDivisor, fun t => t.2.patch.1.z_pos.trans_eq (ez _)⟩
  have mem (t : T) := patch _ ((comp t.2.label).2.1 ε t.2.patch) (t.2.label.tame t.2.patch.1)
  obtain ⟨B, pB, bound⟩ := (toComplex K).toContinuousLinearMap.bound
  have entries {g : Unimodular n → Matrix _ _ ℝ} (le : ∀ h, ‖g h‖ ≤ h.size) : S.Entries fun t => .of (toComplex K (g t.1.1)) := fun a b => by
    have up h : ‖toComplex K (g h) a b‖ ≤ B * (2 * h.size) := ((norm_le_pi_norm _ b).trans (norm_le_pi_norm (toComplex K (g h)) a)).trans
      ((bound _).trans (by gcongr; linarith [le h, h.one_le]))
    have x : S.Slow ((fun h => (toComplex K (g h) a b).re) ∘ S.h) := S.slow_of (pol fun R => B * R) fun _ => (Complex.abs_re_le_norm _).trans (up _)
    have y : S.Slow ((fun h => (toComplex K (g h) a b).im) ∘ S.h) := S.slow_of (pol fun R => B * R) fun _ => (Complex.abs_im_le_norm _).trans (up _)
    exact ⟨⟨x.has, x⟩, y.has, y⟩
  obtain ⟨has, slow⟩ := S.has_slots polar big.le (fun t => (mem t).1) (fun dom => by
    obtain ⟨_, a, x⟩ := (Patch.HasUnits.mk V.1 V.2).leafConvex (fun i => Tube.finite_diag_mem (Pi.single i 1)) K dom.1
    obtain ⟨_, b, y⟩ := (Patch.HasUnits.mk V.1 V.2).leafConvex (fun i => Tube.finite_diag_mem (Pi.single i 1)) K dom.2
    obtain ⟨M, pM, d⟩ := ((eventually_ge_atTop 0).and (eventually_domLE ((a.isDivisor.sub b.isDivisor).const_mul 2⁻¹))).exists
    refine S.has_of (pol fun R => M * R ^ j) fun h => ⟨_, (Many.domLE d h).mono (by have := h.one_le; dsimp only [S]; gcongr; linarith), ?_⟩
    rintro t rfl
    dsimp only [S]
    rw [x (t.1.1, t.1.2.1) _ (mem t).1 ⟨_, t.2.patch.1, t.2.label, t.2.cells⟩, y (t.1.1, t.1.2.1) _ (mem t).1 ⟨_, t.2.patch.1, t.2.label, t.2.cells⟩, ez (j := j) (t.1.1, t.1.2.1)]; ring)
    (fun t => (mem t).2.trans' (by norm_num)) (entries (g := (·.1.1.1.1)) fun _ => le_max_left ..) (entries (g := (·.1.1.1⁻¹.1)) fun _ => le_max_right ..)
    (fun t => Matrix.ext_of_mulVec_single fun _ => by
      rw [← Matrix.mulVec_mulVec, toComplex_mulVec K (commute_frame K hi rot t.1.1.1.2), toComplex_mulVec K (commute_frame K hi rot t.1.1.1.2).units_inv_right,
        K.e.symm_apply_apply, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.one_mulVec, K.e.apply_symm_apply]) s
  filter_upwards [has, slow] with j has slow
  choose u d e using has
  exact ⟨_, Many.divisor_of d, fun h p b x sees => ⟨e h ⟨(h, p, b, x), sees⟩ rfl, slow ⟨(h, p, b, x), sees⟩⟩⟩

omit [NeZero k] rot in
theorem exists_thom {K : Complexify n (frank n)} (rot : K.rot = Graph.GraphBandOrders.acting n i) :
    ∃ N₀, ∃ r > 0, ∀ N > N₀, ∀ᶠ j in atTop, ∀ ε ≤ r, ∀ {d W D δ t l} (T : Tubes j N d pr W D ε δ t l), ∃ u : Thom.Slot (frank n) → (whole (Many n P j)).Div,
      (∀ s h p b x, Sees K N pr ε h p b x → (u s).1 (h, p) = (pr p).chain.z * slot s (Polar.move (.of (toComplex K h.1.1.1)) 1 x)) ∧
      (∃ c, ∀ q : Many n P j, max |T.data.ξ q - (u (.inl false)).1 q| |T.data.η q - (u (.inl true)).1 q| ≤ c * (q.1.size ^ j * (pr q.2).chain.z)) ∧
      IsThom (whole _) (frank n) (fun q : Many n P j => q.1.size ^ j * (pr q.2).chain.z) (u (.inl false)) (u (.inl true))
        (Thom.thomPoly (Thom.slots fun s => MvPolynomial.X (u s).1)) := by
  have : NeZero (frank n) := ⟨(fieldRank_pos n).ne'⟩
  obtain ⟨N₀, r, pos, slots⟩ := exists_slots K hi rot U
  obtain ⟨A, logs⟩ := exists_logs K
  refine ⟨N₀, r, pos, fun N big => (eventually_all.2 (slots N big)).mono fun j slots ε le d W D δ t l T => ?_⟩
  choose V dV eV using slots
  obtain ⟨B, infinite⟩ := T.data.infinite
  let v (s : Thom.Slot (frank n)) : Many n P j → ℝ := s.elim (cond · T.data.η T.data.ξ) 0
  have dv s : IsDivisor (v s) := isWhole.div.1 (by obtain (_ | _) | _ := s; exacts [T.data.tube.edge.left.div, T.data.tube.edge.right.div, zero_mem _])
  suffices ∀ s, ∃ u : (whole (Many n P j)).Div, (∀ q : Many n P j, |v s q - u.1 q| ≤ (2 ^ j + |A + B|) * (q.1.size ^ j * (pr q.2).chain.z)) ∧
      ∀ h p b x, Sees K N pr ε h p b x → u.1 (h, p) = (pr p).chain.z * slot s (Polar.move (.of (toComplex K h.1.1.1)) 1 x) by
    choose u close eq using this
    exact ⟨u, eq, ⟨_, fun q => max_le (close (.inl false) q) (close (.inl true) q)⟩,
      Thom.isThom_thomPoly u fun s => ⟨2 ^ j + |A + B|, fun q => by simpa [v] using close (.inr s) q⟩⟩
  refine fun s => ⟨⟨_, isWhole.div.2 ((dv s).add (isDivisor_clip ((Many.convex (n := n) (convex_z U) le_rfl).isDivisor.const_mul (2 ^ j + |A + B|)) ((dV s).sub (dv s))))⟩,
    fun q => ?_, fun h p b x sees => ?_⟩
  · have := q.1.one_le; have := (pr q.2).chain.z_nonneg
    simp only [sub_add_cancel_left, abs_neg]; exact abs_clip_le (by positivity)
  obtain ⟨eq, slow⟩ := eV s h p b x ⟨sees.1.mono le, sees.2, sees.3⟩
  have z := (pr p).chain.z_nonneg
  have near : |(pr p).chain.z * s.elim (fun s => log (len (cond s x.2.1 x.2.2))) 0 - v s (h, p)| ≤ |A + B| * (pr p).chain.z := by
    have key {a b c : ℝ} (x : |a - b| ≤ A) (y : |c - (pr p).chain.z * b| ≤ B * (pr p).chain.z) : |(pr p).chain.z * a - c| ≤ |A + B| * (pr p).chain.z := by
      grw [abs_sub_le _ ((pr p).chain.z * b), abs_sub_comm _ c, y, ← mul_sub, abs_mul, x, abs_of_nonneg z, ← le_abs_self (A + B)]; linarith
    replace infinite := infinite (h, p) b sees.1
    rw [show (Many.pair (j := j) pr (h, p)).chain.z = (pr p).chain.z from Chain.smul_z ..] at infinite
    obtain (_ | _) | _ := s
    exacts [key (logs sees.1.1 sees.3).1 infinite.1, key (logs sees.1.1 sees.3).2 infinite.2,
      show |_ * (0 : ℝ) - 0| ≤ _ by simp; positivity]
  have : |V s (h, p) - v s (h, p)| ≤ (2 ^ j + |A + B|) * (h.size ^ j * (pr p).chain.z) := by
    grw [eq, abs_sub_le, near, ← mul_sub, abs_mul, slow, abs_of_nonneg z, mul_pow]
    nlinarith [one_le_pow₀ (n := j) h.one_le, mul_nonneg (abs_nonneg (A + B)) z]
  simp only [clip]
  rw [min_eq_left (abs_le.1 this).2, max_eq_right (abs_le.1 this).1, add_sub_cancel, eq]

end FormsAsCovers.Near.Copy
