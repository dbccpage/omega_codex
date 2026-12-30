import Gln.GaussianModel.Varieties.Pascal.Places
import Gln.GaussianModel.Varieties.Transfer.MatrixAction

noncomputable section

namespace GaussianVarieties.Ground
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Laurent Filter Topology GaussianCohomology Setting Pascal
open RankTwoForms.Planes (Width)

variable [Ground] {α β Λ : Type} [Fintype α] [Fintype β] [Fintype Λ] [DecidableEq Λ]

@[irreducible] def germs : Germs F R := germsOf

@[irreducible] def gal : Z →* Qbar ≃+* Qbar := .mk' (galOf · |>.toRingEquiv) fun _ _ => by rw [map_mul]; rfl

theorem gal_eq (z) : gal z = (galOf z).toRingEquiv := by rw [gal]; rfl

theorem germs_const : germs.const = const := by rw [germs]

theorem tendsto_scale : Tendsto τ.N τ.𝒰 (.map germs.n germs.filter) := by
  rw [germs]; exact (tendsto_map.comp tendsto_map : Tendsto ((max · 1) ∘ τ.N) τ.𝒰 _).congr fun i => max_eq_left (τ.N_pos i)

theorem isLocallyConstant_gal (x : Qbar) : IsLocallyConstant fun z => gal z x := (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
  obtain ⟨n, h⟩ := (eventually_conj_eq (x, 0)).exists
  filter_upwards [((continuous_galOf.mul_const (galOf z)⁻¹).tendsto' z 1 (by simp)).eventually (eventually_res n)] with w e
  simpa [conj, gal_eq] using h (galOf w) (galOf z) (by simpa [mul_inv_eq_one] using e)

theorem gal_flow (t) : gal (t, 1) = 1 := by rw [gal_eq, galOf_flow]; rfl

instance : germs.HasLine := by rw [germs]; exact hasLine_germsOf

theorem movesLine (z : Z) : germs.MovesLine (gal z) (modulus z) (actOp z) := by rw [germs, gal_eq]; exact movesLine_germsOf z

theorem mrank_legs (A : Matrix α β (Λ × Qbar × ℝ ⊕ F)) {b : ℝ} (pos : 0 < b) {n} (P : Legs n) (r : ∀ k : Λ, (Width.N τ).Ratio (n · k) b)
    (off : ∀ p q y, A p q = .inr y → Lies P.frame.sitesᶜ y) : mrank (A.map (Sum.elim P.jet toOps)) = germs.lineRank b A := by
  obtain ⟨J, _, s, A, rfl⟩ := exists_finite A
  have := relRank_legs A s (SitedFieldEmbedding.id L).toPoint (fun _ _ _ _ _ _ _ => rfl) (toMap <| toOps ·) P (fun _ => Real.log b) (by rwa [Real.exp_log pos])
    fun p q c e => by rw [graph_toOps, ← lies_iff]; exact off p q c (by simp [e])
  simp only [graph_toOps] at this; rw [germs, lineRank_eq A s id pos, mrank_eq_relRank]
  refine .trans (congrArg relRank (funext₂ fun p q => ?_)) this
  simp only [Matrix.map_apply]; cases A p q <;> rfl

theorem tendsto_rank (A : Matrix α β (Λ × Qbar × ℝ ⊕ ℤ)) : ∃ r : ℝ,
    Tendsto (fun w : ℕ => ((Matrix.comp _ _ _ _ _ (A.map (Sum.elim (Line.jet fun _ => w) Int.cast))).rank / w ^ Fintype.card Λ : ℝ)) atTop (𝓝 r) := by
  obtain ⟨J, _, s, A, rfl⟩ := exists_finite A
  have k : Neutral (rest A fun k : ℤ => graphIn (k : R)) := solutions_mem fun p q => by cases A p q; exacts [Class.top _, graphIn_mem (N := constants L) _]
  have := ((tendsto_finiteLine matrices (fun a => name (s a.2.1).1) (fun _ => 0) (markOf s ·.2) (Neutral.map (f := reader A) k)).comp tendsto_natCast_atTop_atTop).const_sub
    (Fintype.card α - rk (rest A (fun k : ℤ => graphIn (k : R)) ⊓ Lin.Sub.ker (reader A)))
  simp only [Function.comp_def, Real.exp_zero, one_mul, Nat.ceil_natCast] at this
  refine ⟨_, this.congr' ((eventually_gt_atTop 0).mono fun w pos => (mrank_stage A s Int.cast pos).symm.trans ?_)⟩
  beta_reduce; rw [← Transfer.mrank_scalar (algebraMap Qbar R)]; congr 2; ext p q
  simp only [Matrix.of_apply, Matrix.map_apply, Matrix.comp_apply]; cases A p.1 q.1 <;> simp [Matrix.intCast_apply, apply_ite (algebraMap Qbar R), map_intCast (algebraMap Qbar R)]

def good : Filter (L.Place × Z) := sSup {l | IsGood germs gal l}

theorem isGood : IsGood germs gal good where
  fixes := eventually_sSup.2 fun _ h => h.fixes
  one_le := eventually_sSup.2 fun _ h => h.one_le
  acts n := eventually_sSup.2 fun _ h => h.acts n
  vanishes n := eventually_sSup.2 fun _ h => h.vanishes n
  lossless a b _ m := mem_sSup.2 fun _ h => h.lossless a b m
  lines A u _ _ b e := eventually_sSup.2 fun _ h => h.lines A u b e

theorem le_good {l} (h : IsGood germsOf (galOf ·) l) : l ≤ good := le_sSup (by rwa [Set.mem_ofPred, germs, funext gal_eq])

theorem exists_frobenius : ∀ᶠ x in likely Θ.primes, ∃ z, modulus z = x.1 ∧ Fixes z x.2 := eventually_period.mono fun x h => by
  obtain ⟨g, e⟩ := galExt.conjugate_point ((SitedFieldEmbedding.id L).toPartialFieldEmb _) (flow (Real.log x.1)) (point x.2) (point x.2) h
  refine ⟨(.ofAdd (Real.log x.1), g), Real.exp_log (prime_pos _), fun _ _ B m => ?_⟩
  simpa [act_apply, ← galExt.mul_apply _ _ m, galExt.one_apply m] using e (galExt.mem g⁻¹ m)

theorem tendsto_frobenius : Tendsto (fun x : (PrimePlace L × Z) × ℕ => (x.1.1.2, x.1.2 ^ x.2)) (frobenius ×ˢ ⊤) good := le_good isGood_frobenius

theorem congruent_frobenius (s : Finset Qbar) : ∀ᶠ x in frobenius, ∃ O : Subring Qbar, ActsAt x.1.2 O ∧
    ∀ a ∈ s, ∀ j : ℕ, gal (x.2 ^ j) a ∈ O ∧ ∃ c ∈ O, gal (x.2 ^ j) a ^ (x.1.1 : ℕ) ^ j = a + (x.1.1 : ℕ) * c := by
  simp only [gal_eq]
  exact (eventually_part s (Q := fun _ _ O v => ActsAt v O) fun _ _ _ h => h.ae_value.mono fun _ h p => actsAt_of (h p)).mono fun _ ⟨_, h⟩ => h

theorem exists_giant {P : L.Place × Z → Prop} (h : ∀ᶠ x in good, P x) : ∃ v t, IsLargePrimePlace v t ∧ t < 1 ∧ (∀ d ≠ 0, ActsAt v (away d)) ∧ P (v, 1) := by
  obtain ⟨I, f, _, v, calm, giant⟩ := exists_lossless_remote_places
  obtain ⟨i, h⟩ := (eventually_map.1 (h.filter_mono (le_good (isGood_of_lossless_remote calm giant)))).exists
  obtain ⟨remote, a, pos, k⟩ := giant i
  obtain ⟨t, m, k⟩ := k.exists_ratio remote
  exact ⟨v i, t, ⟨pos.trans_le m.1, fun δ p => by simpa [primeIntervalProduct] using (vanishesAt_iff admissible_primeIntervalProduct).2 (k δ p)⟩, by linarith [m.2], fun _ _ => remote.actsAt _, h⟩

end GaussianVarieties.Ground
