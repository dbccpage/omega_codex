import Gln.PadicHodgeTheory.DeRham.Global.ArtinMeasureLemmas
import Gln.Reciprocity.FontaineMazur.WittVectors.Fields

noncomputable section

open NumberField Filter Function FontaineMazurTheory FontaineMazurTheory.Local FontaineMazurTheory.Local.Periods FontaineMazurTheory.Fine FontaineMazurTheory.Witt FontaineMazurTheory.Traces
open Real (exp log)

namespace GlobalDeRham.Mass

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

theorem mem_ball_of_dvd {O : Type} [CommRing O] (θ : O →+* PadicAlgClosureIntegers₄ ℓ) {x : O} {m : ℕ} {κ : ℝ} (d : (ℓ : O) ∣ x ^ ℓ ^ m)
    (le : κ ≤ 1 / (ℓ ^ m : ℕ)) : x ∈ (ball ℓ κ).comap θ := by
  have h : θ x ^ ℓ ^ m ∈ ball ℓ 1 := by
    rw [ball_one, Ideal.mem_span_singleton]
    simpa only [map_natCast, map_pow] using map_dvd θ d
  exact ball_anti le ((FontaineMazurTheory.Witt.pow_mem_ball (pow_ne_zero m hℓ.out.ne_zero)).1 h)

theorem mem_openBall_of_dvd {O : Type} [CommRing O] (θ : O →+* PadicAlgClosureIntegers₄ ℓ) {x : O} {m : ℕ} (d : (ℓ : O) ∣ x ^ ℓ ^ m) :
    x ∈ (openBall ℓ).comap θ := by
  have pos : (0 : ℝ) < (ℓ ^ m : ℕ) := Nat.cast_pos.2 (pow_pos hℓ.out.pos m)
  exact ball_le_openBall (one_div_pos.2 pos) (mem_ball_of_dvd θ d le_rfl)

theorem teichmuller_sub_vanishes {O : Type} [CommRing O] {J : Ideal O} {a b : O} (h : a - b ∈ J) (k : ℕ) :
    Vanishes k J (WittVector.teichmuller ℓ a - WittVector.teichmuller ℓ b) :=
  vanishes_of_mem (sub_mem_inside.2 fun i _ => by cases i <;> simp [h])

abbrev graph {O : Type} [CommRing O] {k : ℕ} {P : Points} (W : Stacks (Fin k → O) (ℓ ^ k) P) (a : O) :
    P.Point (Fin 2 → ZMod (ℓ ^ k)) := W.solutionGroupPoint (graphRow (entries k (WittVector.teichmuller ℓ a)))

variable (ℓ) in
abbrev test (P : Points) (k : ℕ) : P.Point ((Fin 2 → ZMod (ℓ ^ k)) × (Fin 2 → ZMod (ℓ ^ k))) :=
  P.noise fun a : (Fin 2 → ZMod (ℓ ^ k)) × (Fin 2 → ZMod (ℓ ^ k)) => a.2 - a.1

section
variable {I : Type} {S : Scale I} {P : I → Points} {β : ∀ i, (P i).Pairing} [∀ i, (β i).IsLocal] {k : I → ℕ}
  [S.Moderate fun i => ZMod (ℓ ^ k i)] {O : I → Type} [∀ i, CommRing (O i)]
  {W : ∀ i, ℝ → Stacks (Fin (k i) → O i) (ℓ ^ k i) (P i)} {𝔩 : ∀ i, Ideal (O i)} {J : ∀ i, ℝ → Ideal (O i)} {u₀ u u' : I → ℝ}
  {a b s q : ∀ i, O i}

theorem small_source (h : ∀ i, AtPlace (W i) (β i) (𝔩 i) (J i) (u₀ i)) (le : u₀ ≤ u) (ha : ∀ i, a i ∈ 𝔩 i) (hb : ∀ i, b i ∈ 𝔩 i)
    (near : ∀ i, a i - b i ∈ J i (exp (u₀ i - u i))) : S.Small fun i => log (Nat.card (ZMod (ℓ ^ k i))) -
      (β i).pair (test ℓ (P i) (k i)) ((P i).sum (graph (W i (u i)) (a i)) (graph (W i (u i)) (b i))) := by
  refine Scale.small_of_elements β fun E => ?_
  have ha' (i) : WittVector.teichmuller ℓ (a i) ∈ admissible ℓ (k i) (𝔩 i) := admissible_of_mem (teichmuller_mem_inside (ha i))
  have hb' (i) : WittVector.teichmuller ℓ (b i) ∈ admissible ℓ (k i) (𝔩 i) := admissible_of_mem (teichmuller_mem_inside (hb i))
  have same := act_congr (u := u) E h ha' hb' le fun i => teichmuller_sub_vanishes (near i) _
  have eq : (E.group fun i => graph (W i (u i)) (a i)) = E.group fun i => graph (W i (u i)) (b i) :=
    AddSubgroup.ext fun x => ((acts S u h ha').mem_iff E).trans
      (((congrArg (fun f => f (E.proj 0 x) = E.proj 1 x) (congrArg DFunLike.coe same)).to_iff).trans ((acts S u h hb').mem_iff E).symm)
  have dim := E.dim_group_inf_group (fun i => graph (W i (u i)) (a i)) fun i => graph (W i (u i)) (b i)
  rw [eq, inf_idem] at dim
  have full := dim_graphRow E (fun i => W i (u i)) fun i => entries (k i) (WittVector.teichmuller ℓ (b i))
  exact (E.value_sub _ _).trans_le (sub_nonpos.2 (full.symm.trans dim).le)

theorem small_target (h : ∀ i, AtPlace (W i) (β i) (𝔩 i) (J i) (u₀ i)) (le : u₀ ≤ u') (ha : ∀ i, a i ∈ 𝔩 i) (hb : ∀ i, b i ∈ 𝔩 i)
    (eq : ∀ i, s i = a i * q i) (near : ∀ i, b i ∈ J i (exp (u₀ i - u' i)))
    (loss : S.Small fun i => (W i (u i)).loss (β i) 1 (entries (k i) (WittVector.teichmuller ℓ (s i)))) :
    S.Small fun i => (β i).pair (test ℓ (P i) (k i)) ((P i).sum (graph (W i (u i)) (a i)) (graph (W i (u' i)) (b i))) := by
  refine Scale.small_of_elements β fun E => ?_
  have hs (i) : s i ∈ 𝔩 i := eq i ▸ (𝔩 i).mul_mem_right _ (ha i)
  have ha' (i) : WittVector.teichmuller ℓ (a i) ∈ admissible ℓ (k i) (𝔩 i) := admissible_of_mem (teichmuller_mem_inside (ha i))
  have hb' (i) : WittVector.teichmuller ℓ (b i) ∈ admissible ℓ (k i) (𝔩 i) := admissible_of_mem (teichmuller_mem_inside (hb i))
  have hs' (i) : WittVector.teichmuller ℓ (s i) ∈ admissible ℓ (k i) (𝔩 i) := admissible_of_mem (teichmuller_mem_inside (hs i))
  have hq' (i) : WittVector.teichmuller ℓ (s i * q i) ∈ admissible ℓ (k i) (𝔩 i) :=
    admissible_of_mem (teichmuller_mem_inside ((𝔩 i).mul_mem_right _ (hs i)))
  have bij := act_bijective_of_loss (u := u) E h hs' loss
  have prod : (fun i => WittVector.teichmuller ℓ (s i) * WittVector.teichmuller ℓ (s i)) =
      fun i => WittVector.teichmuller ℓ (s i * q i) * WittVector.teichmuller ℓ (a i) := funext fun i => by
    rw [← map_mul, ← map_mul, mul_assoc, mul_comm (q i), ← eq]
  have inj (x) (zero : act E W u (fun i => WittVector.teichmuller ℓ (a i)) x = 0) : x = 0 := by
    have h₁ := act_mul (u := u) E h hs' hs' x
    have h₂ := act_mul (u := u) E h hq' ha' x
    have h₃ := h₁.symm.trans ((congrArg (fun c => act E W u c x) prod).trans h₂)
    rw [zero, map_zero] at h₃
    exact (injective_iff_map_eq_zero _).1 bij.1 _ ((injective_iff_map_eq_zero _).1 bij.1 _ h₃)
  have dim := E.dim_group_inf_group (fun i => graph (W i (u i)) (a i)) fun i => graph (W i (u' i)) (b i)
  refine dim.symm.trans_le ((E.dim_nonpos_iff _).2 ((AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_))
  have h₁ := ((acts S u h ha').mem_iff E).1 hx.1
  have h₂ := ((acts S u' h hb').mem_iff E).1 hx.2
  have one : E.proj 1 x = 0 := h₂.symm.trans (act_eq_zero (b := fun i => WittVector.teichmuller ℓ (b i)) E h le
    (fun i => vanishes_of_mem (teichmuller_mem_inside (near i))) _)
  have zero : E.proj 0 x = 0 := inj _ (h₁.trans one)
  exact E.tuple_ext (by simp [Fin.forall_fin_two, zero, one])

variable (S P k) in
theorem small_test (C : ℝ) : S.Small fun i => C * ‖test ℓ (P i) (k i)‖ :=
  (S.short_const C).mul (g := fun i => ‖test ℓ (P i) (k i)‖) <|
    (Scale.Moderate.bounded (S := S) (A := fun i => (Fin 2 → ZMod (ℓ ^ k i)) × (Fin 2 → ZMod (ℓ ^ k i)))).mono fun i =>
      ((P i).norm_noise_sq (isUniform_addMonoidHom (AddMonoidHom.snd (Fin 2 → ZMod (ℓ ^ k i)) _ - AddMonoidHom.fst _ _))).trans_le
        (sub_le_self _ (logRange_nonneg _))

end

theorem no_step {P : ℕ → Points} {β : ∀ i, ℝ → (P i).Pairing} [∀ i δ, (β i δ).IsLocal] {k n : ℕ → ℕ} {O : ℕ → Type}
    [∀ i, CommRing (O i)] {W : ∀ i, ℝ → Stacks (Fin (k i) → O i) (ℓ ^ k i) (P i)} {θ : ∀ i, O i →+* PadicAlgClosureIntegers₄ ℓ}
    (h : ∀ i, OnBand (W i) (β i) (θ i)) (top : Tendsto k atTop atTop) (one : ∀ i, 1 ≤ k i) {C : ℕ}
    (big : ∀ i, (k i : ℝ) ^ (C + 2) * ℓ ≤ ℓ ^ k i) {l : ℕ → ℝ} {z₁ z₂ z₃ s : ∀ i, O i}
    (h₁ : ∀ i, z₁ i ^ ℓ ^ (n i + 2 * k i) = 1) (h₂ : ∀ i, z₂ i ^ ℓ ^ (n i + 2 * k i) = 1) (h₃ : ∀ i, z₃ i ^ ℓ ^ (n i + 2 * k i) = 1)
    (near : ∀ i, z₁ i ^ ℓ ^ (2 * k i) = z₂ i ^ ℓ ^ (2 * k i)) (root : ∀ i, s i ^ ℓ ^ (n i + 2 * k i - 1) = ℓ)
    (dvd : ∀ i, z₃ i - 1 ∣ s i)
    (step : ∀ i, (β i (exp (l i) * (ℓ ^ (n i + 2 * k i) * (ℓ : ℝ)⁻¹ ^ (2 * k i)))).pair (test ℓ (P i) (k i))
        ((P i).sum (graph (W i (l i + (n i + 2 * k i : ℕ) * log ℓ)) (z₁ i - 1)) (graph (W i (l i + (n i + 2 * k i : ℕ) * log ℓ)) (z₂ i - 1))) ≤
      (β i (exp (l i) * ((ℓ : ℝ)⁻¹ ^ n i / k i ^ C))).pair (test ℓ (P i) (k i))
        ((P i).sum (graph (W i (l i)) (z₃ i - 1)) (graph (W i (l i + (n i + 2 * k i : ℕ) * log ℓ)) (z₂ i - 1))) +
        C * ‖test ℓ (P i) (k i)‖) : False := by
  have l0 := hℓ.out.pos
  have l0' : (0 : ℝ) < ℓ := Nat.cast_pos.2 l0
  have k0 (i) : (0 : ℝ) < k i := Nat.cast_pos.2 (one i)
  let S : Scale ℕ := .littleO atTop (fun i => (k i : ℝ)) (fun i => (k0 i).le) (tendsto_natCast_atTop_atTop.comp top)
  have : S.Moderate fun i => ZMod (ℓ ^ k i) := ⟨fun i => inferInstance, Scale.bounded_of_le (log ℓ) fun i => by
    rw [Nat.card_zmod, Nat.cast_pow, Real.log_pow]
    exact (mul_comm _ _).le⟩
  have d {i m} {z : O i} (hz : z ^ ℓ ^ m = 1) : (ℓ : O i) ∣ (z - 1) ^ ℓ ^ m := dvd_sub_pow hℓ.out (hz.trans (one_pow _).symm)
  have pos (i) : 0 < exp (l i) * ((ℓ : ℝ)⁻¹ ^ n i / k i ^ C) := by have := k0 i; positivity
  have pos' (i) : 0 < exp (l i) * (ℓ ^ (n i + 2 * k i) * (ℓ : ℝ)⁻¹ ^ (2 * k i)) := by positivity
  choose q hq using dvd
  have source := small_source (S := S) (u := fun i => l i + (n i + 2 * k i : ℕ) * log ℓ) (a := fun i => z₁ i - 1)
    (b := fun i => z₂ i - 1) (fun i => (h i).atPlace (pos' i)) (fun i => le_of_exp_le l0 (source_le l0 (l i)))
    (fun i => mem_openBall_of_dvd _ (d (h₁ i))) (fun i => mem_openBall_of_dvd _ (d (h₂ i)))
    fun i => mem_ball_of_dvd _ (by rw [sub_sub_sub_cancel_right]; exact dvd_sub_pow hℓ.out (near i)) (source_le l0 (l i))
  have target := small_target (S := S) (u := l) (u' := fun i => l i + (n i + 2 * k i : ℕ) * log ℓ) (a := fun i => z₃ i - 1)
    (b := fun i => z₂ i - 1) (fun i => (h i).atPlace (pos i)) (fun i => le_of_exp_le l0 (target_le l0 (one i) (l i)))
    (fun i => mem_openBall_of_dvd _ (d (h₃ i))) (fun i => mem_openBall_of_dvd _ (d (h₂ i))) hq
    (fun i => mem_ball_of_dvd _ (d (h₂ i)) (target_le l0 (one i) (l i)))
    ((S.small_const (2 * log ℓ)).mono fun i => ((h i).loss_le (t := (k i : ℝ)⁻¹) (root i) (pos i) (inv_pos.2 (k0 i))
      (loss_bound l0 (one i) (big i) (l i))).trans (loss_value (one i)))
  have all : S.Small fun i => log (Nat.card (ZMod (ℓ ^ k i))) :=
    (source.add (target.add (small_test (ℓ := ℓ) S P k C))).mono fun i =>
      sub_le_iff_le_add'.1 ((sub_sub_cancel _ _).trans_le (step i))
  exact not_small hℓ.out.one_lt one all

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {N : Level Ω}

omit [IsGalois ℚ Ω] in
theorem conj_teichmuller (γ : Gal(Ω/ℚ)) (a : 𝓞 Ω) : conj γ (WittVector.teichmuller ℓ a) = WittVector.teichmuller ℓ (γ • a) :=
  WittVector.map_teichmuller ..

omit [IsGalois ℚ Ω] in
theorem graphRow_fixed {a : 𝓞 Ω} {ν : Gal(Ω/ℚ)} (h : ν • a = a) (i j) :
    conj ν (graphRow (WittVector.teichmuller ℓ a) i j) = graphRow (WittVector.teichmuller ℓ a) i j := by
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · change conj ν (-WittVector.teichmuller ℓ a) = -WittVector.teichmuller ℓ a
    rw [map_neg, conj_teichmuller, h]
  · exact map_one (conj ν)

theorem graphRow_descend (k : ℕ) {a : 𝓞 Ω} (h : ∀ ν ∈ N, ν • a = a) (γ : Gal(Ω/ℚ)) {z : 𝓞 N.Fixed}
    (hz : algebraMap _ (𝓞 Ω) z = γ • a) :
    ((graphRow (WittVector.teichmuller ℓ a)).map fun b => entries k (descend N (conj γ b))) =
      graphRow (entries k (WittVector.teichmuller ℓ z)) := by
  refine Matrix.ext fun i j => funext fun t => RingOfIntegers.algebraMap.injective _ Ω ?_
  refine (entries_descend (fun ν mem => graphRow_fixed (h ν mem) i j) γ t).trans ?_
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · change γ • entries k (-WittVector.teichmuller ℓ a) t = algebraMap _ (𝓞 Ω) (-entries k (WittVector.teichmuller ℓ z) t)
    rw [map_neg, map_neg, Pi.neg_apply, entries_teichmuller, entries_teichmuller, map_pow, hz, smul_neg, smul_pow']
  · change γ • entries k (1 : WittVector ℓ (𝓞 Ω)) t = algebraMap _ (𝓞 Ω) (1 : 𝓞 N.Fixed)
    rw [map_one, map_one, Pi.one_apply, smul_one]

end GlobalDeRham.Mass
