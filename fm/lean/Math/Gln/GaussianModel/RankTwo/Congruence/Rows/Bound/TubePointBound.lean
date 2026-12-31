import Gln.GaussianModel.RankTwo.Congruence.Rows.ExponentIncrease
import Gln.GaussianModel.RankTwo.Congruence.Rows.MarkedPoints.LengthContinuity

noncomputable section
namespace RankTwoForms.Congruence.Rows.Bound
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Lattices Filter Topology Finset

variable {K : Lin} [Tensor K] [ValuedField K] {Q : Type} {p : RayPrime} {n : ℕ} {𝒱 : Ultrafilter Q} {A I : G × Q → K.Sub Unit} {R : Fld → K.Sub Unit}
  {N : K.Sub Unit} {M L : K.Mod Unit} {S T : Set Site} {U : Finset G} {r v ϱ D w η t e ε : ℝ} {g : G}

def moveInner (J : Inner p 𝒱 I S R t e ε U) (σ : Equiv.Perm Site) (h : ∀ z, perm σ (I z) = I z) :
    Inner p 𝒱 I (σ '' S) (fun a => perm σ (R a)) t e ε U :=
  { J with
    lattice := ValuedField.move σ J.lattice
    Y := ValuedField.move σ J.Y
    lies := Lies.image J.lies σ
    lattice_le := by simpa using J.lattice_le
    le_lattice := by simpa using J.le_lattice
    le := by simpa using J.le
    value := fun g m => by simpa using congrArg (ValuedField.move σ ·) (J.value g m)
    vanishes := fun g m => le_of_eq_of_le (Weight.congr _ fun q => by rw [← len_move σ J.Y]; simp [h]) (J.vanishes g m)
    spans := fun g m => le_of_eq_of_le (by rw [← len_move σ J.lattice]; simp) (J.spans g m) }

theorem tendsto_len (𝒱 : Ultrafilter Q) (B : Q → K.Sub Unit) (M L : K.Mod Unit) (w : M ≲ L := by within) :
    Tendsto (fun q => len M (L ⊔ sub (B q))) 𝒱 (𝓝 (ultrafilterLimitMean 𝒱 fun q => len M (L ⊔ sub (B q)))) :=
  tendsto_ultrafilterLimitMean 𝒱 _ (.of_mem fun _ => ⟨len_nonneg _ _, len_mono_right M le_sup_left w⟩)

theorem len_twist_sup (a : K.Sub Unit) (b : M ≲ ball 0) (h : 0 ≤ t) : len M (twist t M ⊔ sub a) = t * exc (span M) a := by
  simpa [len_sup_of_le, fibreRank_sup_sub M a] using len_twist_eq_fibreRank (M ⊔ sub a) h

theorem bdd_gain' (Z : Witness M A I η) (e : ℝ) (a i : Q → K.Sub Unit) : Bdd fun q => Z.gain e (a q) (i q) := by
  simp only [Z.gain_eq]
  exact .sum _ fun l => .div_const (.of_mem fun _ => ⟨len_nonneg _ _, len_mono_right _ le_sup_left ⟨e, le_sup_right⟩⟩) _

theorem gain_mem (Z : Witness M A I η) (b : M ≲ lat N) (he : 0 < e) (g : G) :
    (ultrafilterLimitMean 𝒱 fun q => Z.gain e (A (g, q)) (I (g, q))) ∈
      Set.Icc 0 (Z.length * ((ultrafilterLimitMean 𝒱 fun q => exc N (A (g, q))) * ultrafilterLimitMean 𝒱 fun q => exc ⊤ (I (g, q)))) := by
  have z q : 0 ≤ Z.gain e (A (g, q)) (I (g, q)) := sum_nonneg fun _ _ => div_nonneg (len_nonneg _ _) he.le
  have le q : Z.gain e (A (g, q)) (I (g, q)) ≤ Z.length * (exc N (A (g, q)) * exc ⊤ (I (g, q))) := by
    rw [Z.gain_eq]
    refine (sum_le_card_nsmul _ _ (exc N (A (g, q)) * exc ⊤ (I (g, q))) fun l _ => (div_le_iff₀ he).2 ?_).trans (by simp)
    have zl := Z.le l
    have := len_mul_values (X := ball 0) (Y := twist e (ball 0)) (Z.lies l) (Z.on_kernel l (g, q)) (by simp) (by simp)
      (On.image (Z.on_block (g, q)) (Z.copy l)) (by within) (by within)
    rw [len_twist_sup _ .rfl he.le] at this
    simp only [mul_twist, mul_ball_eq, twist_zero, span_ball] at this
    refine (len_mono_right (Z.Z l) (sup_le_sup_right le_sup_right _)).trans ?_
    grw [this, Z.span_le, b.span_le]
    · apply le_of_eq; simp [excess_of_ge₂ le_top]; ring
    all_goals exact mul_nonneg he.le (exc_nonneg _ _)
  have t := tendsto_ultrafilterLimitMean 𝒱 _ (Bdd.of_le z le)
  exact ⟨ge_of_tendsto' t z, le_of_tendsto_of_tendsto' t (((tendsto_ultrafilterLimitMean 𝒱 _).mul (tendsto_ultrafilterLimitMean 𝒱 _)).const_mul _) le⟩

variable (𝒱 A R) in
def expo (c : ℝ) (M L : K.Mod Unit) (g : G) : ℝ := tubeLen 𝒱 (fun z => A z ⊔ R (slope g)) M L g / c

@[simp] theorem expo_self_eq_zero (c : ℝ) : expo 𝒱 A R c M M g = 0 := by simp [expo, tubeLen, len_of_le]

theorem exponent_twist₂ (b : M ≲ lat N) (b' : lat N ≲ M) (m : Lies Tᶜ M) (a : ∀ z, On Tᶜ (A z)) (o : ∀ x, On T (R x)) (rank : ∀ x, rk (R x) = 1 - ϱ)
    (hϱ : 0 < ϱ) (ht : 0 ≤ t) : expo 𝒱 A R (r * ϱ) M (twist t M) g = t * (ultrafilterLimitMean 𝒱 fun q => exc N (A (g, q))) / r := by
  have sp : span M = N := by simpa using b.span_le.antisymm b'.span_le
  have ex x : exc ⊤ (R x) = ϱ := by simp [excess_of_ge₂ le_top, rank]
  have e q := len_mul_values (X := ball 0) (Y := twist t (ball 0)) m (a (g, q)) (by simp) (by simp) (o (slope g)) (by within) (by within)
  rw [len_twist_sup _ .rfl ht] at e
  simp only [mul_twist, mul_ball_eq, twist_zero, span_ball, sp, ex] at e
  simp only [expo, tubeLen, e, Weight.mul_const]
  field_simp

variable (p n 𝒱 N A I R T r v ϱ D w η t) in
structure Gains (M L₀ : K.Mod Unit) (γ : G → ℝ) : Prop where
  mem : L₀ ∈ Set.Icc (twist (3 * η) M) M
  small (g : G) : (ultrafilterLimitMean 𝒱 fun q => exc N (A (g, q))) ≤ 2 * r → expo 𝒱 A R (r * ϱ) M L₀ g ∈ Set.Icc 0 (6 * η)
  rise {U : Finset G} (J : Inner p 𝒱 I T R t (D / n) (η * (D / n) * v * ϱ) U) : ∃ L ∈ Set.Icc (twist (3 * η) M) M,
    ∀ g, (ultrafilterLimitMean 𝒱 fun q => exc N (A (g, q))) ≤ 2 * r →
      (g ∈ J.inside → expo 𝒱 A R (r * ϱ) M L₀ g + γ g / n ≤ expo 𝒱 A R (r * ϱ) M L g + 2 * w * η / n) ∧
      (g ∈ J.outside → expo 𝒱 A R (r * ϱ) M L g ≤ expo 𝒱 A R (r * ϱ) M L₀ g + 2 * w * η / n)

theorem gains_zero (h : 0 ≤ η) (k : 0 ≤ w) : Gains p n 𝒱 A I R N T r v ϱ D w η t M M 0 :=
  have m : M ∈ Set.Icc (twist (3 * η) M) M := ⟨twist_le _ (by positivity), le_rfl⟩
  ⟨m, by simp [h], fun _ => ⟨M, m, by simp [show 0 ≤ 2 * w * η / n by positivity]⟩⟩

theorem Gains.mono {γ γ' : G → ℝ} (h : Gains p n 𝒱 A I R N T r v ϱ D w η t M L γ) (l : ∀ g, γ' g ≤ γ g) : Gains p n 𝒱 A I R N T r v ϱ D w η t M L γ' :=
  ⟨h.mem, h.small, fun J => (h.rise J).imp fun _ k => ⟨k.1, fun g a => ⟨fun b => by grw [l g]; exact (k.2 g a).1 b, (k.2 g a).2⟩⟩⟩

theorem exists_gains (Z : Witness M A I η) (b : M ≲ lat N) (b' : lat N ≲ M) (s : S.Countable) (c : T.Countable) (d : Disjoint S T) (m : Lies S M)
    (a : ∀ z, On S (A z)) (i : ∀ z, On Tᶜ (I z)) (o : ∀ x, On T (R x)) (rank : ∀ x, rk (R x) = 1 - ϱ) (hr : 0 < r) (hv : 0 < v) (hϱ : 0 < ϱ)
    (hD : 0 < D) (hn : 0 < n) (he : D / n ≤ η) (ht : t ∈ Set.Icc 0 η) (width : Z.length ≤ w / (D * v)) :
    ∃ L₀, Gains p n 𝒱 A I R N T r v ϱ D w η t (twist (-η) M) L₀ fun g => D / r * ultrafilterLimitMean 𝒱 fun q => Z.gain (D / n) (A (g, q)) (I (g, q)) := by
  have e0 : 0 < D / n := by positivity
  have η0 := e0.trans_le he
  obtain ⟨Λ, -, lies, ge, le, rise⟩ := Z.exists_rise (by within) s c d m
  specialize le η0.le
  have sp : span M = N := by simpa using b.span_le.antisymm b'.span_le
  have ex x : exc ⊤ (R x) = ϱ := by simp [excess_of_ge₂ le_top, rank]
  have low : twist (3 * η) (twist (-η) M) ≤ twist (D / n) (twist t Λ) := by simp only [twist_twist]; exact twist_le_twist (by linarith [ht.2]) ge
  have low' := low.trans (twist_le _ e0.le)
  refine ⟨twist t Λ, ⟨low', (twist_le _ ht.1).trans le⟩, fun g k => ⟨div_nonneg (tubeLen_mem 𝒱 _ g).1 (by positivity), ?_⟩, fun {U} J => ?_⟩
  · trans expo 𝒱 A R (r * ϱ) (twist (-η) M) (twist (3 * η) (twist (-η) M)) g
    · exact div_le_div_of_nonneg_right (le_of_tendsto_of_tendsto' (tendsto_len 𝒱 _ _ _) (tendsto_len 𝒱 _ _ _)
        fun q => len_mono_right _ (sup_le_sup_right low' _)) (by positivity)
    grw [exponent_twist₂ (N := N) (by within) (by within) (by sites) (by sites) o rank hϱ (by positivity), k]
    apply le_of_eq; field_simp; ring
  have jl := J.lies
  have j₁ := J.lattice_le
  have j₂ := J.le_lattice
  obtain ⟨L, h⟩ := rise (D / n) J.lattice J.Y e0 jl j₁.within J.le
  have up : Λ * J.lattice ≤ twist (-η) M := (mul_le_mul_of_apart le_rfl j₁).trans (by simpa)
  have down : twist t Λ ≤ Λ * J.lattice := by simpa using mul_le_mul_of_apart (le_refl Λ) j₂
  have l₁ := h.le
  have l₂ := h.ge
  refine ⟨L, ⟨low.trans ((twist_le_twist_iff.2 down).trans l₂), l₁.trans up⟩, fun g k => ?_⟩
  have split (u : g ∈ U) : expo 𝒱 A R (r * ϱ) (twist (-η) M) L g =
      expo 𝒱 A R (r * ϱ) (twist (-η) M) (twist t Λ) g + expo 𝒱 A R (r * ϱ) (Λ * J.lattice) L g := by
    simp only [expo, tubeLen, ← add_div, ← Weight.map_add]
    refine congrArg (· / _) (Weight.congr _ fun q => ?_)
    have := o (slope g)
    have absorb : sub (span Λ ⊓ R (slope g)) ≤ sub (A (g, q) ⊔ R (slope g)) := sub.mono (inf_le_right.trans le_sup_right)
    have e := congrArg (Λ * · ⊔ sub (A (g, q) ⊔ R (slope g))) (J.value g u)
    simp only [mul_sup_eq (I := Λ) (J := J.lattice) (J' := sub (R (slope g))), mul_sup_eq (I := Λ) (J := ball t) (J' := sub (R (slope g))),
      mul_sub_eq, mul_ball_eq, sup_assoc, sup_eq_right.2 absorb] at e
    rw [len_eq_of_le_left up _, ← sup_assoc, sup_eq_left.2 l₁, e]
  have error : Z.length * ((ultrafilterLimitMean 𝒱 fun q => exc N (A (g, q))) * (η * (D / n) * v * ϱ)) / (r * ϱ) ≤ 2 * w * η / n := by
    grw [k, width]; apply le_of_eq; field_simp
  have t₁ := tendsto_len 𝒱 (fun q => A (g, q) ⊔ R (slope g)) (Λ * J.lattice) L
  have t₂ := tendsto_ultrafilterLimitMean 𝒱 fun q => exc N (A (g, q))
  have r0 := ge_of_tendsto' t₂ fun _ => exc_nonneg _ _
  refine ⟨fun u => ?_, fun u => ?_⟩
  · have top : span J.lattice = ⊤ := by simpa using span.mono j₂
    have := le_of_tendsto_of_tendsto' (((tendsto_ultrafilterLimitMean 𝒱 (fun q => Z.gain (D / n) (A (g, q)) (I (g, q))) (bdd_gain' Z _ _ _)).const_mul (D / n)).mul_const ϱ)
      (t₁.add ((t₂.mul (tendsto_len 𝒱 (fun q => I (g, q) ⊔ R (slope g)) J.Y (twist (D / n) J.lattice) (by within [J.le]))).const_mul (Z.length : ℝ)))
      fun q => by simpa only [top, ex, sp] using h.inner (a (g, q)) (Z.on_kernel · _) (Z.on_block (g, q)) (i _) (o (slope g))
    have van := J.vanishes g u
    unfold tubeLen at van
    grw [van] at this
    grw [split (J.inside_subset u), ← error, add_assoc, add_le_add_iff_left, expo, ← add_div, tubeLen, ← this]
    apply le_of_eq; field_simp
  · grw [split (J.outside_subset u), ← error, add_le_add_iff_left, ← J.spans g u]
    exact div_le_div_of_nonneg_right (le_of_tendsto_of_tendsto' t₁ ((t₂.mul_const _).const_mul _)
      fun q => sp ▸ h.outer (a (g, q)) (Z.on_kernel · _) (o (slope g))) (by positivity)

end RankTwoForms.Congruence.Rows.Bound
