import Gln.Reciprocity.FontaineMazur.Marks.Windows.Halving

later_mathlib

open NumberField Discrete CatZeroCone EuclideanCone Finset ParabolicBundle FiltrationCone ModP
  LatticeBox DigitProfile Function
open scoped NNReal RealInnerProductSpace
set_option maxRecDepth 8000
set_option maxHeartbeats 600000
noncomputable section
namespace FontaineMazurTheory.Windows.Part

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F} {l : ℝ≥0} {θ : ℝ} {k : ℕ} {r D : ℝ}
  {V T X Y : SampleSpace → 𝓞 F}

def rampOn (l : ℝ≥0) (θ : ℝ) : DigitProfile := column (fun _ : Unit => 1) (max (l : ℝ) (min θ (2 * l))) (2 * l) (.ramp (2 * l)) ()

theorem rampOn_apply {j μ} : (rampOn l θ j μ : ℝ) = if j = 0 ∧ θ < μ ∧ l < μ ∧ μ ≤ 2 * l then μ else 0 := by
  have := l.coe_nonneg
  simp [rampOn, column_apply, Profile.ramp, apply_ite NNReal.toReal]
  grind

theorem rampOn_le {hi : ℝ} (h : 2 * l ≤ hi) : rampOn l θ ≤ (2 * l) • window 1 l hi := by
  have := l.coe_nonneg
  refine profile_le fun j μ => ?_
  simp [rampOn_apply, window_apply, apply_ite NNReal.toReal]
  grind

theorem rampOn_le_const : rampOn l θ ≤ (2 * l) • 1 := by
  have := l.coe_nonneg
  refine profile_le fun j μ => ?_
  simp [rampOn_apply]
  grind

theorem window_le_rampOn (hl : 0 < l) : window 1 (max (l : ℝ) (min θ (2 * l))) (2 * l) ≤ l⁻¹ • rampOn l θ := by
  have pos : (0 : ℝ) < l := hl
  refine profile_le fun j μ => ?_
  change _ ≤ (l : ℝ)⁻¹ * rampOn l θ j μ
  rw [le_inv_mul_iff₀ pos, rampOn_apply]
  simp [window_apply, apply_ite NNReal.toReal]
  grind

variable (A l θ V) in
abbrev z : A := A.digitPoint (fun _ => rampOn l θ) (vec V)

variable (A l θ V) in
abbrev Full : Prop := A.HasFullNorm (fun _ => rampOn l θ) (vec V)

variable (A l θ X Y) in
abbrev FullPair : Prop := A.HasFullNorm (fun _ => rampOn l θ) (concat (vec X) (vec Y))

def len (l : ℝ≥0) (θ : ℝ) : ℝ := √(profileInner (fun _ : Unit => rampOn l θ) fun _ => rampOn l θ)

theorem len_nonneg : 0 ≤ len l θ := Real.sqrt_nonneg _

theorem len_le (hl : 0 < l) : len l θ ≤ 2 * l := by
  have sum : IsWindowSum 2 2 (window 1 l (2 * l)) := by
    simpa using isWindowSum_window Nat.prime_two (NNReal.coe_pos.2 hl) 1 1
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  grw [sum.profileInner_self_le (s := 2 * l) fun _ => rampOn_le le_rfl]
  exact mul_le_of_le_one_right (by positivity) (by simp; linarith [Real.log_two_lt_d9])

theorem norm_z (h : Full A l θ V) : ‖z A l θ V‖ = len l θ := by
  rw [len, ← h.norm_sq_eq, Real.sqrt_sq (EuclideanCone.norm_nonneg _)]

theorem local_of_full (h : Full A l θ V) : IsLocal V := h.isLocal.comp (· ())

theorem z_mul {q : 𝓞 F} (hq : q ≠ 0) (hV : IsLocal V) : z A l θ (fun o => q * V o) = z A l θ V :=
  digitPoint_smul_right (hV.comp fun x (_ : Unit) => x) hq

theorem full_mul {q : 𝓞 F} (hq : q ≠ 0) (h : Full A l θ V) : Full A l θ fun o => q * V o :=
  h.of_digitPoint_eq (h.isLocal.comp (q • ·)) (z_mul hq (local_of_full h))

theorem noise_nearHeightLE_of_independent_add (h : Full A l θ V) (indep : Independent T V)
    (le : NearHeightLE r (z A l θ (T + V)) D) : NearHeightLE r (z A l θ V) D := by
  have eq := h.condProj_digitPoint_add_coneAdd_info (V := vec T) (ϱ := 2 * l) indep
    (fun _ _ e => funext fun _ => e) (fun _ _ e => funext fun _ => e) fun _ => rampOn_le_const
  rw [z, ← eq]
  exact (le.coneAdd_smul (heightLE_info_zero T) _).condProj V

theorem exists_fullPair (hl : 0 < l) (hV : IsLocal V) (f g : 𝓞 F → 𝓞 F) :
    ∃ S T : SampleSpace → ℤ, Independent (pair S T) V ∧ (∀ o, |S o| ≤ 9) ∧ (∀ o, |T o| ≤ 9) ∧
      FullPair A l θ (fun o => S o + f (V o)) fun o => T o + g (V o) := by
  obtain ⟨N, indep, small, full⟩ := noise_exists_independent_bounded_hasFullNorm A (Unit ⊕ Unit) hV
  refine ⟨(N · (.inl ())), (N · (.inr ())), indep.mono (fun _ _ h => by simp [h]) .rfl,
    (small · _), (small · _), ?_⟩
  have := ((full l hl).of_le_smul (a := fun _ => rampOn l θ)
    fun _ => rampOn_le (by linarith [l.coe_nonneg])).add_of_independent
    (V' := concat (vec (f ∘ V)) (vec (g ∘ V)))
    (indep.mono (fun _ _ h => by simp [h]) fun _ _ h => by funext i; cases i <;> simp [h])
  unfold FullPair
  convert this using 1
  funext o i
  cases i <;> rfl

section Pencil
variable (h : FullPair A l θ X Y)

include h

theorem fullPair_shear (s : 𝓞 F) : FullPair A l θ (fun o => X o + s * Y o) Y := by
  unfold FullPair
  rw [← charted_eq]
  exact h.randomTaylorCoeffs (fun _ => (one_smul ℝ≥0 _).ge) s

theorem full_left : Full A l θ X := h.comp_of_injective Sum.inl_injective

theorem full_right : Full A l θ Y := h.comp_of_injective Sum.inr_injective

theorem z_left : A.digitPoint (Sum.elim (fun _ => rampOn l θ) 0) (concat (vec X) (vec Y)) = z A l θ X :=
  (A.digitPoint_comp .inl h.isLocal (by simp)).symm

theorem z_right : A.digitPoint (Sum.elim 0 fun _ => rampOn l θ) (concat (vec X) (vec Y)) = z A l θ Y :=
  (A.digitPoint_comp .inr h.isLocal (by simp)).symm

theorem inner_z : ⟪z A l θ X, z A l θ Y⟫ = 0 := by
  rw [← z_left h, ← z_right h, h.inner_digitPoint_of_le (by rintro (_ | _) <;> simp)
    (by rintro (_ | _) <;> simp)]
  simp [profileInner, logInner]

theorem fibre_eq {ι : Type} [Fintype ι] {node : ι → 𝓞 F} {ν : Option ι ↪ OnePoint F} {s : 𝓞 F}
    (integral : ∀ v, ν v = (v.elim .infty (node ·) : OnePoint (𝓞 F)).map (algebraMap _ F))
    (off : ↑(s : F) ∉ Set.range ν) :
    harderNarasimhanFibre ν (·.elim (z A l θ Y) fun v => z A l θ fun o => X o + node v * Y o) (s : F) =
      z A l θ Y ∔ (Fintype.card ι : ℝ≥0) • z A l θ fun o => X o + s * Y o := by
  let P := linearPolynomialCoords Unit
  let a : Unit ⊕ Unit → DigitProfile := Sum.elim (fun _ => rampOn l θ) 0
  let C : Unit ⊕ Unit → DigitProfile := Sum.elim 0 fun _ => rampOn l θ
  have a_le : a ≤ fun _ => rampOn l θ := by rintro (_ | _) <;> simp [a]
  have fullC : A.HasFullNorm C (concat (vec X) (vec Y)) := h.of_le (by rintro (_ | _) <;> simp [C])
  have point (t : 𝓞 F) : A.digitPoint a (P.randomTaylorCoeffs (concat (vec X) (vec Y)) t) =
      z A l θ fun o => X o + t * Y o := by rw [← z_left (fullPair_shear h t), ← charted_eq]
  have lower (i) : P.lower i = .inl () := by obtain ⟨_, i⟩ := i; obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _; rfl
  have upper (i) : P.upper i = .inr () := by obtain ⟨_, i⟩ := i; obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _; rfl
  have interlaced : P.IsInterlaced a := by
    refine ⟨fun i => ?_, fun i j μ pos => ?_⟩ <;> rw [lower, upper]
    · refine ⟨by simp [a], profile_le fun j μ => ?_⟩
      simp [a, rampOn_apply, -NNReal.coe_le_coe]
    · simp [a, rampOn_apply]
      grind
  have saturated : P.IsSaturatedBy a C := by
    convert P.isSaturatedBy_flagProfile (ω := fun _ => rampOn l θ) (h.of_le a_le).isCompactlySupported
      (fun _ => rfl) (fun _ => rfl) ?_
    · funext x
      rcases x with _ | _
      · exact (show ((0 : ℕ) : ℝ≥0) • rampOn l θ = 0 by simp).symm
      · exact (show ((1 : ℕ) : ℝ≥0) • rampOn l θ = rampOn l θ by simp).symm
    · rintro (_ | _) j μ ne
      · have : (rampOn l θ j μ : ℝ) ≠ 0 := mod_cast ne
        rw [rampOn_apply] at *
        grind
      · exact absurd rfl ne
  have := harderNarasimhanFibre_eq_coneAdd (s := s) h.isLocal
    (fun t => h.randomTaylorCoeffs (P := P) (fun x => (a_le x).trans (one_smul ℝ≥0 _).ge) t) interlaced saturated
    fullC.isCompactlySupported (ω := z A l θ Y) (z_right h ▸ fullC.absorbsTranslation)
    (by rw [point, inner_z (fullPair_shear h s)]; exact profileInner_nonneg ..) integral off
  simpa only [point] using this

end Pencil

section Integers
variable (hl : 0 < l) (hk : 1000 ≤ k) {N : SampleSpace → ℤ} (small : ∀ o, |N o| + 9 ≤ k)
  (full : Full A l θ fun o => N o)
include hl hk small full

theorem interval_height {t : ℝ} (ht : t ∈ Set.Icc (max (l : ℝ) (min θ (2 * l))) (2 * l)) :
    NearHeightLE (1 / k + 1 / k) (A.digitPoint (fun _ => window 1 t (2 * l)) (vec fun o => N o))
      (2 * l * k ^ 97 + 2 * l * k ^ 97) := by
  have pos : (0 : ℝ) < l := hl
  obtain ⟨lo, hi⟩ := ht
  have := (le_max_left ..).trans lo
  obtain ⟨T, indep, small_T, noise⟩ := noise_exists_independent_bounded_hasFullNorm A Unit full.isLocal
  let w (lo hi : ℝ) : Unit → DigitProfile := fun _ => window 1 lo hi
  set X := vec fun o => (N o : 𝓞 F)
  let U : SampleSpace → Unit → 𝓞 F := fun o i => T o i
  replace indep : Independent U X := indep.mono (fun _ _ h => by simp [U, h]) .rfl
  have union : A.HasFullNorm (w (2 * l / 3) (3 * t)) U :=
    (noise (2 * l / 3) (by positivity)).of_le fun _ => window_mono le_rfl (by linarith)
  have both : A.HasFullNorm (w (2 * l / 3) (3 * t) + w t (2 * l)) (X + U) :=
    (add_comm U X ▸ union.add_of_independent indep).of_le_smul (c := 2) fun _ => by
      rw [two_smul]
      exact add_le_add le_rfl (window_mono (by linarith) (by linarith))
  have periods : w (2 * l / 3) (3 * t) + w t (2 * l) = w (2 * l / 3) (3 * (2 * l / 3)) + w t (3 * t) := by
    rw [mul_div_cancel₀ _ three_ne_zero]
    exact funext fun _ => window_add_window (by linarith) hi (by linarith)
  have own : A.HasFullNorm (w t (2 * l)) X :=
    full.of_le_smul fun _ => (window_mono lo le_rfl).trans (window_le_rampOn hl)
  intro Λ
  refine (own.lipschitzHeight_le_of_cut union both
    (fun _ => window_eq_add_inf (by linarith) (by linarith)) indep.symm).trans ?_
  rw [periods] at both ⊢
  have period {s : ℝ} (hs : 0 < s) (le : s ≤ 2 * l) (h : A.HasFullNorm (w s (3 * s)) (X + U)) :
      NearHeightLE (1 / k) (A.digitPoint (w s (3 * s)) (X + U)) (2 * l * k ^ 97) := by
    lift s to ℝ≥0 using hs.le
    have eq : X + U = (SplittingHoms.intCoordinates F Unit).hom ∘ fun o i => N o + T o i := by
      funext o i
      exact (Int.cast_add ..).symm
    rw [eq] at h ⊢
    refine (period_height hs hk (fun o i => ?_) h).mono le_rfl (by gcongr)
    exact (abs_add_le (N o) (T o i)).trans (by linarith [small o, small_T o i])
  rw [both.digitPoint_add]
  exact (period (by positivity) (by linarith) (both.of_le (by simp [w]))).coneAdd
    (period (by linarith) hi (both.of_le (by simp [w]))) Λ

theorem int_height : NearHeightLE (4 * l / k) (z A l θ fun o => N o) (8 * l ^ 2 * k ^ 97) := by
  intro Λ
  have pos : (0 : ℝ) < l := hl
  let a := column (fun _ : Unit => 1) (max (l : ℝ) (min θ (2 * l))) (2 * l)
  let X := vec fun o => (N o : 𝓞 F)
  let p (γ) := lipschitzHeight Λ 0 (A.digitPoint (a γ) X)
  have whole (γ) : A.HasFullNorm (a γ) X := (full.of_le_smul fun _ => window_le_rampOn hl).of_le_smul
    (exists_le_smul_window (isSupportedIn_column fun _ => le_rfl)).choose_spec
  have add (γ δ) : p (γ + δ) ≤ p γ + p δ := by
    have sum : A.HasFullNorm (a γ + a δ) X := map_add a .. ▸ whole _
    simpa only [p, map_add, sum.digitPoint_add] using lipschitzHeight_coneAdd_le
  have smul (c : ℝ≥0) (γ) : p (c • γ) = c * p γ := by
    simp only [p, map_smul, digitPoint_smul, lipschitzHeight_smul]
  have bounded (δ) (le : δ ≤ 1) := calc p δ
    _ ≤ Λ * ‖A.digitPoint (a δ) X‖ := by
        simpa [lipschitzHeight_zero, norm_def] using
          lipschitzHeight_le_add_dist (A := A) (Λ := Λ) (T := 0) (y := 0)
    _ ≤ Λ * √(profileInner (a 1) (a 1)) := by
        grw [A.norm_digitPoint_le (whole δ).isCompactlySupported,
          profileInner_mono (whole 1).isCompactlySupported (column_mono le) (column_mono le)]
  let γ : Profile := l⁻¹ • Profile.ramp (2 * l)
  have value (μ) : (γ μ : ℝ) = (l : ℝ)⁻¹ * min (max μ 0) (2 * l) := rfl
  have level (t : ℝ≥0) : p (.indicator 1 {μ | t < γ μ} (measurableSet_lt measurable_const
      (Profile.measurable _))) ≤ (2 * l * k ^ 97 + 2 * l * k ^ 97) + Λ * (1 / k + 1 / k) := by
    have mem : max (max (l : ℝ) (min θ (2 * l))) (min (l * t) (2 * l)) ∈ Set.Icc (max (l : ℝ) (min θ (2 * l))) (2 * l) := by grind
    refine .trans_eq' (interval_height hl hk small full mem Λ)
      (congrArg (lipschitzHeight Λ 0 <| A.digitPoint · X) ?_)
    ext _ d μ
    have above : t < γ μ ↔ l * t < min (max μ 0) (2 * l) := by
      rw [← NNReal.coe_lt_coe, value, lt_inv_mul_iff₀ pos]
    have nonneg := mul_nonneg l.coe_nonneg t.coe_nonneg
    simp [a, column_apply, window_apply, Set.indicator_apply, above]
    grind only
  have le := Profile.le_mul_of_superlevelSet add smul bounded (C := 2) (γ := γ)
    (fun μ => by rw [← NNReal.coe_le_coe, value, inv_mul_le_iff₀ pos]; simp [mul_comm]) level
  rw [smul, NNReal.coe_inv, inv_mul_le_iff₀ pos] at le
  exact le.trans_eq (by push_cast; ring)

end Integers

variable (A) in
theorem small_height {δ : Type} (w : δ → 𝓞 F) (s : Finset δ) : ∃ (c : ℝ≥0) (C : ℕ), ∀ k ≥ 1, ∀ l > 0, ∀ θ,
    ∀ V, (∀ o, V o ∈ smallCombinations w s k) → Full A l θ V → NearHeightLE (l / k) (z A l θ V) (c * l ^ 2 * k ^ C) := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨8 * 1000 ^ 97, 97, fun k hk l hl θ V mem full => ?_⟩
    choose N _ le _ eq using mem
    obtain rfl : V = fun o => (N o : 𝓞 F) := funext (by simpa using eq)
    refine (int_height hl (k := 1000 * k) (by omega) (fun o => by have := le o; omega) full).mono ?_
      (le_of_eq (by push_cast; ring))
    push_cast
    field_simp
    norm_num
  | insert j s notMem ih =>
    obtain ⟨c, C, ih⟩ := ih
    obtain ⟨b, b_eq⟩ : ∃ b : ℝ≥0, b = house (w j : F) := ⟨.mk _ (house_nonneg _), rfl⟩
    refine ⟨2 * c * 50 ^ C + 7800 * (4 + b), 2 * C + 4, fun k hk l hl θ V mem full => ?_⟩
    have hk' : (1 : ℝ) ≤ k := mod_cast hk
    have hk'' : (1 : ℤ) ≤ k := mod_cast hk
    choose! n e n_le e_le eq using fun x (hx : x ∈ smallCombinations w (insert j s) k) => hx
    obtain ⟨S, T, indep, S_le, T_le, both⟩ := exists_fullPair (A := A) hl (local_of_full full)
      (fun x => n x + ∑ i ∈ s, e x i * w i) fun x => e x j
    set X := fun o => (S o : 𝓞 F) + (n (V o) + ∑ i ∈ s, e (V o) i * w i)
    set Y := fun o => (T o : 𝓞 F) + e (V o) j
    have Y_le (o) : |T o + e (V o) j| ≤ 10 * k := by
      linarith [abs_add_le (T o) (e (V o) j), T_le o, e_le _ (mem o) j]
    let p (v : Option (Fin (4 * k))) : A := v.elim (z A l θ Y) fun v => z A l θ fun o => X o + (v : ℕ) * Y o
    have data (v) : NearHeightLE (l / (4 * k)) (p v) (c * l ^ 2 * (50 ^ C * k ^ (2 * C + 4))) := by
      suffices NearHeightLE (l / (50 * k ^ 2 : ℕ)) (p v) (c * l ^ 2 * (50 * k ^ 2 : ℕ) ^ C) from
        this.mono (by gcongr; push_cast; nlinarith) (by push_cast [mul_pow, ← pow_mul]; gcongr; omega)
      rcases v with _ | v
      · exact ih _ (by nlinarith) l hl θ _ (fun o => ⟨_, 0, (Y_le o).trans (by push_cast; nlinarith),
          fun _ => by simp, by simp [Y]⟩) (full_right both)
      refine ih _ (by nlinarith) l hl θ _ (fun o => ⟨S o + n (V o) + (v : ℕ) * (T o + e (V o) j), e (V o), ?_,
        fun i => (e_le _ (mem o) i).trans (by push_cast; nlinarith), by simp [X, Y]; ring⟩)
        (full_left (fullPair_shear both _))
      grw [abs_add_le, abs_add_le, abs_mul, Y_le, S_le, n_le _ (mem o), Nat.abs_cast, v.2.le]
      push_cast
      nlinarith
    refine noise_nearHeightLE_of_independent_add (T := fun o => S o + w j * T o) full
      (indep.mono (by simp +contextual [FactorsThrough]) .rfl) ?_
    rw [show (fun o => S o + w j * T o) + V = fun o => X o + w j * Y o from funext fun o => by
      have := eq _ (mem o)
      rw [sum_insert notMem] at this
      simp only [X, Y, Pi.add_apply]
      linear_combination this]
    have nonneg : (0 : ℝ) ≤ c * l ^ 2 * (50 ^ C * k ^ (2 * C + 4)) := by positivity
    by_cases off : ((w j : F) : OnePoint F) ∈ Set.range (natMarkedPoints F (4 * k))
    · obtain ⟨_ | v, same⟩ := off
      · cases same
      have : w j = (v : ℕ) := RingOfIntegers.coe_injective (by simpa using (Option.some.inj same).symm)
      rw [this]
      refine (data (some v)).mono (by gcongr; linarith) ?_
      push_cast
      nlinarith [show (0 : ℝ) ≤ (4 + b) * l ^ 2 * k ^ (2 * C + 4) by positivity]
    intro Λ
    have integral (v : Option (Fin (4 * k))) : natMarkedPoints F (4 * k) v =
        (v.elim .infty (fun v => ((v : ℕ) : 𝓞 F)) : OnePoint (𝓞 F)).map (algebraMap _ F) := by
      cases v <;> rfl
    have one_le : (1 : ℝ) ≤ (4 + b) * k := by nlinarith [b.coe_nonneg]
    have law := lipschitzHeight_harderNarasimhanFibre_le (A := A) integral off (N := (4 + b) * k) one_le (by
      rintro (_ | _ | v)
      · change house (w j : F) ≤ (4 + b) * k
        nlinarith [b.coe_nonneg]
      · change house ((0 : 𝓞 F) : F) ≤ (4 + b) * k
        exact le_trans (by simp [house]) one_le
      · change house (((v : ℕ) : 𝓞 F) : F) ≤ (4 + b) * k
        have : ((v : ℕ) : ℝ) ≤ 4 * k := mod_cast v.2.le
        rw [show house (((v : ℕ) : 𝓞 F) : F) = (v : ℕ) by simp [house]]
        nlinarith [b.coe_nonneg]) p Λ
    have norms (v) : ‖p v‖ = len l θ :=
      v.rec (norm_z (full_right both)) fun _ => norm_z (full_left (fullPair_shear both _))
    rw [fibre_eq both integral off] at law
    set x := z A l θ fun o => X o + w j * Y o
    have near := lipschitzHeight_le_add_dist (Λ := Λ) (T := 0)
      (x := (Fintype.card (Fin (4 * k)) : ℝ≥0) • x) (y := z A l θ Y ∔ (Fintype.card (Fin (4 * k)) : ℝ≥0) • x)
    have := len_nonneg (l := l) (θ := θ)
    grw [law, dist_comm, dist_coneAdd_self, norm_z (full_right both), lipschitzHeight_smul,
      sum_le_sum fun v _ => data v Λ, Real.log_le_self (by positivity)] at near
    simp only [norms, sum_const, card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul] at near
    push_cast at near ⊢
    refine le_of_mul_le_mul_left (near.trans ?_) (by positivity)
    have sq : (4 * (k : ℝ) + 1 + 1) ^ 2 + 3 ≤ 39 * k ^ 2 := by nlinarith
    have pow : (k : ℝ) ^ 4 ≤ k ^ (2 * C + 4) := pow_le_pow_right₀ hk' (by omega)
    calc _ ≤ 8 * k * (c * l ^ 2 * (50 ^ C * k ^ (2 * C + 4)) + Λ * (l / (4 * k))) +
          4 * (39 * k ^ 2) * (2 * ((4 + b) * k)) * (5 * k * (2 * l)) ^ 2 + Λ * (2 * l : ℝ) := by
          gcongr <;> linarith [len_le (θ := θ) hl]
      _ = 4 * k * (2 * c * 50 ^ C * l ^ 2 * k ^ (2 * C + 4) + 7800 * (4 + b) * l ^ 2 * k ^ 4 + Λ * (l / k)) := by
          field
      _ ≤ _ := by grw [pow]; exact le_of_eq (by ring)

end FontaineMazurTheory.Windows.Part
