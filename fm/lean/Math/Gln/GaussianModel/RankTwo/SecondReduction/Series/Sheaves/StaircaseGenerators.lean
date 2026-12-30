import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.BoundedKernel
import Gln.GaussianModel.RankTwo.Square.Interpolation.Congruences
import Gln.GaussianModel.RankTwo.Square.FarImages.ReducedExcess
import Gln.GaussianModel.RankTwo.Square.Kernels.SharpLiouville

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations hiding red
open GaussianFoundations.Galois GaussianFoundations.Crossings Maass Lin.Sub Filter Topology MeasureTheory Real ValuedField Square
open GaussianFoundations.Graphs hiding excMod

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {φ ψ : Posn → ℝ} {C : ℝ → L.Sub Unit}
  {δ θ ℓ h R M s t u : ℝ} {ξ : Posn}

theorem le_excTo_step {S : Set Site} {U K J C C' : L.Sub Unit} (k : On Sᶜ K) (j : On Sᶜ J) (c : On S C) (c' : On S C') (l : U ≤ C) (m : C ≤ C') (v θ) :
    excessUpToDepth U J v θ + (rk C' - rk C) * excessUpToDepth K J v θ ≤ excessUpToDepth (U ⊔ K ⊓ C') J v θ := by
  have a : Clean C' (C ⊔ J) v := by
    have a : Clean C' J v := by simpa using (Interpolation.clean_pow j c' v).symm
    have b := excessAtDepth_le C' J C' (C ⊔ J) v 0
    simp only [Clean, exc, ← sup_assoc, sup_eq_left.2 m, sup_idem, sup_right_idem] at *; linarith
  have b : Clean C (K ⊓ C') v := by
    have a : Clean C K v := by simpa using (Interpolation.clean_pow k c v).symm
    have b := excessAtDepth_le C K C (K ⊓ C') v 0
    rw [excess_eq_zero₂.2 le_rfl, excess_eq_zero₂.2 inf_le_left] at b
    have := excess_inf_right_le C K C'; rw [inf_eq_left.2 m] at this; rw [Clean] at a ⊢; linarith
  have e := Far.excTo_layer v k j (by simpa using c') (by simpa using c) m θ
  have x := a.symm.excTo_cut (C ⊔ K ⊓ C') θ
  simp only [pow_unit, sup_inf_assoc_of_le _ m, inf_right_idem] at e x
  grw [← e, x, b.excTo_sup, excTo_of_le (le_sup_left : C ≤ _), zero_add, ← excTo_add_le (le_sup_left : U ≤ U ⊔ K ⊓ C') J, add_comm]
  gcongr; simp

theorem le_excTo_strip {u : Posn} [Q.Crossings] (F : Q.Factor) (g : Gentle R M ψ) {x : PrimePlace L} (q : 0 < Q.unit x) (p : 0 ≤ h) (m : mass ψ + h ≤ F.width)
    (big : R + |u.1| + 1 < log (x.1 : ℕ)) (e : ∀ σ : Posn, u.1 < σ.1 → σ.1 < u.1 + 1 → exp σ.1 * ψ σ = s) (t : 0 ≤ θ) :
    (θ - Q.unit x * s) * h ≤ F.width * excessUpToDepth (F.K ψ) (F.K (strip (u + x.1.frob) 1 h)) x.2 θ := by
  have l : 0 ≤ log (x.1 : ℕ) := log_natCast_nonneg _
  have k (n : ℤ) (o : n ≠ 1) (σ) : ψ σ = 0 ∨ strip (u + x.1.frob) 1 h (σ + n • x.1.frob) = 0 := by
    by_contra! z
    have := abs_le.1 (g.near z.1); have := le_abs_self u.1; have := neg_abs_le u.1; have := mem_of_strip z.2
    simp only [Prod.fst_add, Prod.smul_fst, RayPrime.frob_fst, zsmul_eq_mul, sideOf_one] at this
    obtain o | o : (n : ℝ) ≤ 0 ∨ (2 : ℝ) ≤ n := by norm_cast; omega
    all_goals nlinarith
  have r := profile_strip (ξ := u + x.1.frob) (ℓ := 1) p
  have := Square.Crossings.length F (χ := 0) q .zero g.profile r ⟨h, Set.forall_mem_range.2 (strip_le p)⟩
    (funext fun σ => by obtain z | z := k 0 (by simp) σ; exacts [by simpa [z] using r.nonneg σ, by simp at z; simp [z, g.nonneg]])
    (by simpa [mass_add g.profile r, mass_strip]) le_rfl t
  have c : cross x.1.frob ψ (strip (u + x.1.frob) 1 h) = mass (strip u 1 (s * h)) := integral_congr_ae <| .of_forall fun σ => by
    rw [← shift_strip]; simp only [shift_apply, add_sub_cancel_right, strip_apply, Prod.fst_add, RayPrime.frob_fst, sideOf_one, min_eq_left (le_add_of_nonneg_right l)]
    split_ifs with z; exacts [by rw [e σ z.1 z.2.1], mul_zero _]
  rw [tsum_eq_single 1 fun n o => integral_eq_zero_of_ae (.of_forall fun σ => by obtain z | z := k n o σ <;> simp [z])] at this
  simp [c, mass_strip] at this; linarith

theorem HugePrime.lat_le_testSubspace_sup_ball {u : Posn} [Q.Crossings] {W : AllFields τ L} (Φ : HugePrime Q W) (F : Q.Factor) (g : Profile ψ) (p : 0 ≤ h) (t : 0 < θ)
    (e : ∀ σ ∈ boxAt (ξ + u) ℓ, Φ.unit * exp σ.1 * h + θ ≤ Φ.depth ψ σ) : lat (Φ.old (F.K ψ)) ≤ sub (Φ.probe F (strip ξ ℓ h) u) ⊔ ball θ := by
  have q := Φ.unit_pos
  have := Φ.hasLim (IsFn₂.K F (profile_strip (ξ := ξ) (ℓ := ℓ) p)).toIsFn u
  have k := Φ.tendsto_reductionRankModulo (fun _ => F.K ψ) (fun i => F.K (shift (u + (Φ.p i).frob) (strip ξ ℓ h))) (div_pos t q)
  rw [mul_div_cancel₀ _ q.ne'] at k
  refine (excMod_eq_zero t).1 (tendsto_nhds_unique_of_eventuallyEq k tendsto_const_nhds (Φ.eventually_unit.mono fun i o => div_eq_zero_iff.2 (.inl ?_)))
  simpa using Square.Crossings.vanishes F (χ := 0) (τ := θ / Φ.unit) 1 o .zero g (profile_strip (ξ := ξ + (u + (Φ.p i).frob)) (ℓ := ℓ) p) le_rfl <|
    .of_forall fun σ z => by
      have m := mem_boxAt_of_strip z
      rw [strip_of_mem m]
      simp only [one_smul, Prod.fst_add, RayPrime.frob_fst, min_eq_left (le_add_of_nonneg_right (log_natCast_nonneg _)), exp_neg, ← add_assoc, add_mem_boxAt] at m ⊢
      have := e σ m; rw [depth] at this; field_simp; linarith

variable (F : Q.Factor)

variable (φ C δ) in
def stair : ℕ → L.Sub Unit
  | 0 => ⊥
  | i + 1 => stair i ⊔ F.K ((i * δ) • φ) ⊓ C (i * δ)

variable (d : 0 ≤ δ)
include d

theorem stair_mem {P : Class L} (k : ∀ s : ℝ, 0 ≤ s → P (F.K (s • φ))) (c : ∀ s, P (C s)) : ∀ i, P (stair φ C δ F i)
  | 0 => P.bot
  | i + 1 => P.sup (stair_mem k c i) (P.inf (k _ (by positivity)) (c _))

theorem stair_le (m : Monotone C) : ∀ i, stair φ C δ F i ≤ C (i * δ - δ)
  | 0 => bot_le
  | i + 1 => sup_le ((stair_le m i).trans (m (by gcongr; simp))) (inf_le_of_right_le (m (by simp [add_mul])))

theorem stair_le_sup (m : Monotone C) (p : Profile φ) (l : 0 ≤ t) : ∀ i, stair φ C δ F i ≤ C t ⊔ F.K (t • φ)
  | 0 => bot_le
  | i + 1 => sup_le (stair_le_sup m p l i) <| (le_total (i * δ) t).elim (fun k => inf_le_of_right_le (le_sup_of_le_left (m k))) fun k =>
    inf_le_of_left_le (le_sup_of_le_right (F.K_anti (p.smul l) (p.smul (l.trans k)) fun σ => mul_le_mul_of_nonneg_right k (p.nonneg σ)))

theorem slopesGe_stair (g : Q.Tame φ) (c : ∀ s, Neutral (C s) ∧ On F.sitesᶜ (C s)) (k : ∀ s, 0 ≤ s → s ≤ t → SlopesGe 0 ⊥ (F.K (s • φ)) u) (i : ℕ)
    (l : i * δ - δ ≤ t) : SlopesGe 0 ⊥ (stair φ C δ F i) u := by
  have b (s : ℝ) (p : 0 ≤ s) := F.bundle_K (g.smul p)
  induction i with
  | zero => exact SlopesGe.self 0 (⊥ : L.Sub Unit) u
  | succ i h =>
    have p : 0 ≤ i * δ := by positivity
    push_cast at l
    simpa [stair] using (h (by linarith)).sup (slopesGe_inf_neutral (k _ p (by linarith)) (b _ p) (c (i * δ)).1 (F.indep_K (c _).2 _).symm)
      ⟨Bdl.bot, stair_mem F d b (fun s => (c s).1.1) i, bot_le⟩ ⟨Bdl.bot, Bdl.inf (b _ p) (c (i * δ)).1.1, bot_le⟩

theorem le_excTo_stair {J : L.Sub Unit} {k a : ℝ} {v} (m : Monotone C) (c : ∀ s, On F.sitesᶜ (C s)) (z : C (-δ) = ⊥) (j : On F.sites J) (p : 0 ≤ k)
    (q : 0 ≤ a) (H : ∀ s, 0 ≤ s → s ≤ t → θ - a * s ≤ k * excessUpToDepth (F.K (s • φ)) J v θ) (i : ℕ) (e : i * δ - δ = s) (l : s ≤ t) :
    (θ - a * s) * rk (C s) + a * ∫ r in 0..s - δ, rk (C r) ≤ k * excessUpToDepth (stair φ C δ F i) J v θ := by
  have r : Monotone fun s => rk (C s) := fun _ _ l => rk_mono (m l)
  induction i generalizing s with
  | zero =>
    obtain rfl : -δ = s := by simpa using e
    have := intervalIntegral.integral_nonneg (μ := volume) (show -δ - δ ≤ 0 by linarith) fun r _ => rk_nonneg (C r)
    rw [intervalIntegral.integral_symm, z, stair, excTo_of_le bot_le, rk_bot]; nlinarith
  | succ i h =>
    obtain rfl : i * δ = s := by push_cast at e; linarith
    replace h := h rfl (by linarith)
    have x := intervalIntegral.integral_mono_on (μ := volume) (sub_le_self (i * δ - δ) d) r.intervalIntegrable intervalIntegrable_const fun _ h => r h.2
    rw [← intervalIntegral.integral_interval_sub_left (a := 0) r.intervalIntegrable r.intervalIntegrable, intervalIntegral.integral_const, smul_eq_mul] at x
    grw [stair, ← le_excTo_step (S := F.sitesᶜ) (by simp) (by simpa) (c _) (c _) (stair_le F d m i) (m (sub_le_self _ d))]
    nlinarith [mul_le_mul_of_nonneg_left (H _ (by positivity) l) (sub_nonneg.2 (r (sub_le_self (i * δ) d))), mul_le_mul_of_nonneg_left x q]

end RankTwoForms.Integers
