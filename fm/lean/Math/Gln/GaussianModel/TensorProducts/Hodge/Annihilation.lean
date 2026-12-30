import Gln.GaussianModel.TensorProducts.Hodge.Product
import Gln.GaussianModel.TensorProducts.Cycles.Tube.ExactCut
import Gln.GaussianModel.TensorProducts.Cycles.PoincareSeries
import Gln.GaussianModel.TensorProducts.CuspForms.Main

noncomputable section
namespace GaussianTensorProducts.Hodge
open Grand Grand.𝔸 Grand.Limit Real Filter Theory
open scoped ContDiff

variable {I P ι : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R B α : ι → ℝ} {𝒯 𝒮 : Theory R P} {m : ℕ} {c : P → Chain m} {x E : ι → P → ℝ}

def killer (R B : ι → ℝ) (c : P → Chain m) (x : ι → P → ℝ) : Bool → ι → P → ℝ
  | false => x
  | true => fun i p => after (c p) (x i p) (big (R i) * scale m (B i))

theorem width_clear (b : Bounded R B) : Width R fun i => big (R i) * scale m (B i) :=
  .mul (.of_one_le Bounded.self.big fun _ => one_le_big _) (.of_one_le (bounded_scale b) fun _ => one_le_scale)

variable [NeZero m]

theorem probes_bell_of_bounded (b : Bounded R B) : 𝒯.Probes (fun _ => c) (Cycle.width m R B) fun i => bell m (big (R i) * scale m (B i)) := (width_clear b).isBoundedTestFamily_bell fun i => by
  have r := one_le_big (R i); have two := two_le_big (B i)
  have l : 2 ≤ (m + 2) * big (R i) * big (B i) := by grw [← r, ← two]; linarith [m.cast_nonneg (α := ℝ)]
  have : big (R i) ^ 2 * (2 * ((m + 1) ^ 2 * big (B i))) ≤ big (R i) ^ 2 * (big (B i) * ((m + 2) ^ 2 * big (B i))) := by gcongr; simp
  refine le_trans ?_ (pow_le_pow_right₀ (one_le_two.trans l) (show 3 ≤ _ by omega))
  have cube {u : ℝ} (l : 2 ≤ u) : u ^ 2 + 1 ≤ u ^ 3 := by nlinarith [sq_nonneg u]
  unfold scale; linarith [cube l]

theorem good_killer (h : 𝒯.Ends (fun _ => c) B α x E) : ∀ b, 𝒯.Good (killer R B c x b)
  | false => h.isCut.good
  | true => (((Actual.unit (fun i => h.isCut.chains.unit i _) ((width_clear h.bounded).size h.isCut.chains)).good.sub
    (h.isCut.good_before (probes_bell_of_bounded h.bounded))).const_mul ((width_clear h.bounded).inv.pow m)).congr fun _ _ _ => by rw [inv_pow]; rfl

theorem null_killer (h : 𝒯.StaysAtBoundedLattice (fun _ => c) B α x E) (bα : Bounded R fun i => exp |α i|) {w w' : ι → P → ℂ} (l : 𝒯.Label E w)
    (e : ∀ i, ∀ p ∈ 𝒯.good i, w i p = 0 ∧ w' i p = 0 ∨ ∃ σ, |σ - α i| ≤ 1 / 3 ∧ Reaches (B i) (c p) σ ∧ w' i p = exp σ * w i p) :
    𝒯.Null fun i => dv (killer R B c x true i) * test m (w i) (x i) (E i) + dv (x i) * test m (w' i) (x i) (E i) := by
  have W := width_clear (m := m) h.bounded
  obtain ⟨_, -, lasts⟩ := h.lasts
  obtain ⟨Q, bQ, size⟩ := l.bounded
  have gx := h.isCut.good; have sE := h.slim
  have a := (h.isCut.null_before (θ := fun i p => (c p).mass 1 (x i p - E i p) (bell m (big (R i) * scale m (B i)))) (probes_bell_of_bounded h.bounded) (.const 1) .zero sE
    fun i p mem pos => ⟨_, sub_lt_self _ pos, by simp, by simp, fun t lt v k ne => by
      rw [level_bell (W.pos i), one_smul]
      exact (lasts i p mem pos).choose_spec.2.2.le lt ⟨v, k, rfl, by_contra fun o => by simp [bell_apply (W.pos i), o] at ne⟩⟩).2
  have faint : 𝒯.Faint fun i p => ((c p).mass 1 (x i p - E i p) (bell m (big (R i) * scale m (B i))) : ℂ) * w i p - ((big (R i) * scale m (B i)) ^ m : ℝ) * w' i p := by
    refine ⟨_, (((((W.bounded.pow m).mul (bα.mul (.const (exp 1)))).mul_negligible ((negligible_bell fun _ => le_rfl).mul_bounded
      (bounded_crowd (n := m) (bounded_scale (n := m) h.bounded) ((Bounded.const 2).mul W.inv)))).mul_bounded bQ)).abs, fun i p mem => ?_⟩
    obtain z | ⟨σ, near, s, e⟩ := e i p mem
    · simp only [z, mul_zero, sub_self, norm_zero, abs_nonneg]
    obtain ⟨e₁, e₂⟩ := h.eq i p mem σ near s
    have := W.pos i; have := scale_pos (n := m) (B := B i); have := (norm_nonneg _).trans (size i p mem (e₂ ▸ s.dwell_pos))
    have : 0 ≤ crowd m (scale m (B i))⁻¹ (2 * (big (R i) * scale m (B i))⁻¹) := by unfold crowd; positivity
    beta_reduce
    rw [e, ← mul_assoc, ← sub_mul, norm_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, norm_eq_abs, abs_sub_comm, e₁, e₂]
    grw [s.mass s.start_mem (W.pos i), size i p mem (e₂ ▸ s.dwell_pos), mul_div_cancel_right₀ _ scale_pos.ne', ← exp_add, show σ ≤ |α i| + 1 by clear * - near; grind]
    exact le_abs_self _
  have b : 𝒯.Null fun i => cut (E i) * (lab (w i) * dv (killer R B c x true i) + lab (w' i) * dv (x i)) := by
    refine (((((Null.unit (fun i => h.isCut.chains.unit i _) (W.size h.isCut.chains)).mul l.tame).sub (a.mul l.tame)).sub
      ((Null.faint faint).mul ((Tame.cut sE).mul (.dv gx)))).smul (W.inv.pow m).ofReal).congr fun i => ?_
    have : algebraMap ℂ (Loc P) (((big (R i) * scale m (B i)) ^ m)⁻¹ : ℝ) * algebraMap ℂ _ ((big (R i) * scale m (B i)) ^ m : ℝ) = 1 := by
      rw [← map_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_pos (W.pos i) m).ne']; simp
    simp only [killer, after, divisor_const_mul, divisor_sub₂, label_sub₂, label_mul₃, label_const₂, Algebra.smul_def, inv_pow]
    linear_combination (cut (E i) * lab (w' i) * dv (x i)) * this - algebraMap ℂ (Loc P) (((big (R i) * scale m (B i)) ^ m)⁻¹ : ℝ) * lab (w i) *
      (dv (fun p => (c p).before 1 (x i p) (bell m (big (R i) * scale m (B i)))) -
        lab (fun p => (c p).mass 1 (x i p - E i p) (bell m (big (R i) * scale m (B i)))) * dv (x i)) * cut_mul_self (E i)
  have same (w : ι → P → ℂ) := Null.null_dvc_sub_dvc (𝒯 := 𝒯) (w := fun i p => w i p * E i p) (w' := fun i p => w i p * max (E i p) 0) fun i p m => by
    rw [max_eq_left (sE.nonneg i p m)]
  have y := (Tame.dv gx).sub (.dv sE.good)
  refine ((b.mul ((Tame.dv gx).theta y m)).add ((((b.integ sE).add ((same w).mul (.dv (good_killer h.ends true)))).add ((same w').mul (.dv gx))).mul
    ((Tame.dv gx).rest y m))).congr fun i => ?_
  simp only [mul_add, ← mul_assoc, map_add, integral_mul_divisor _ _ ((Step.cut _).mul (.lab _)), integral_cut_mul_label, test]; ring

variable {F : ∀ k, GL (Fin (n k)) 𝔸 → ℂ} {ρ : ℝ} {N q : ℕ} {β : ∀ k, GaussianFoundations.Ideles.Place ℚ → Fin (n k) → ℂ}

structure Killed (𝒯 : Theory R P) (F : ∀ k, GL (Fin (n k)) 𝔸 → ℂ) (ρ : ℝ) (B α : ι → ℝ) (k : I) (x E : ι → P → ℝ) : Prop where
  weighs : 𝒯.Weighs (fun _ => chain k) B α x E fun i => cuspWeight (F k) (factorCutoff ρ) (R i) (α i)
  kills (b) : 𝒯.Null fun i => cut (fun p => strip ρ (α i) p / 2) * (dv (killer R B (chain k) x b i) * test (n k) (cuspLabel F ρ (R i) (α i) k) (x i) (E i))

theorem Killed.le {k} (h : Killed 𝒯 F ρ B α k x E) (l : 𝒯.TheoryLe 𝒮) : Killed 𝒮 F ρ B α k x E := ⟨weighs_le h.weighs l, fun b => (h.kills b).le l⟩

theorem centred (r : 0 < ρ) (r' : ρ ≤ 1 / 10) : 𝒯.Centred α fun i p => strip ρ (α i) p / 2 := fun _ _ _ pos =>
  (exists_of_strip r (by linarith) (div_ne_zero_iff.1 pos.ne').1).imp fun _ h => ⟨by linarith [h.1], h.2.1⟩

def goodPrimes (N q C : ℕ) (r : ℝ) : Set ℕ := {p | ¬p ∣ 6 * N ∧ (p = q ∨ big r ^ C < p)}

theorem exists_killed {k : I} (v : IsVector N (β k) (F k)) (r : 0 < ρ) (r' : ρ ≤ 1 / 10) (prime : q.Prime) (out : ¬q ∣ N) : ∀ᶠ C in atTop,
    ∀ {ι : Type} {R α : ι → ℝ}, (Bounded R fun i => exp |α i|) → ∀ᶠ B in wide R, ∀ᶠ Q in wide R, ∀ {𝒯 : Theory R P} {y},
      (∀ i, 𝒯.good i ⊆ placesOver (goodPrimes N q C (R i))) → 𝒯.Ready (fun _ => chain k) Q y → (𝒯.Slim fun i => strip ρ (α i)) →
        ∃ x E, Killed 𝒯 F ρ B α k x E ∧ 𝒯.Slim fun i p => y i p - x i p := by
  have := Factors.neZero P k
  have r8 : ρ ≤ 1 / 8 := by linarith
  have smooth : ContDiff ℝ ∞ fun σ => (exp σ : ℝ) * factorCutoff ρ σ := (Complex.ofRealCLM.contDiff.comp contDiff_exp).mul contDiff_factorCutoff
  have short (σ) (h : (exp σ : ℝ) * factorCutoff ρ σ ≠ 0) := factorCutoff_short r r8 σ (right_ne_zero_of_mul h)
  obtain ⟨C₁, e₁⟩ := v.expands contDiff_factorCutoff (factorCutoff_short r r8) prime out
  obtain ⟨C₂, e₂⟩ := v.expands smooth short prime out
  filter_upwards [eventually_ge_atTop C₁, eventually_ge_atTop C₂] with C l₁ l₂ ι R α bα
  have w₁ {S} := weights (S := S) v contDiff_factorCutoff (factorCutoff_short r r8) bα
  have w₂ {S} := weights (S := S) v smooth short bα
  filter_upwards [wide_height (w₁ (S := ⊤) (by simp)), wide_height (w₂ (S := ⊤) (by simp)), wide_bounded] with B h₁ h₂ bB
  let S (i) := {d : ℕ | ¬q ∣ d ∧ d ≤ big (R i) ^ C}
  filter_upwards [exists_staysAtBoundedLattice_of_ready (P := P) (n k) bB, (e₁ (S := S) bα fun _ _ a b => ⟨a, b.trans (big_pow_le _ l₁)⟩).kills (P := P) bB,
    (e₂ (S := S) bα fun _ _ a b => ⟨a, b.trans (big_pow_le _ l₂)⟩).kills (P := P) bB] with Q snug k₁ k₂ 𝒯 y g ready slim
  have mem := mem_levels (fun i => (g i).trans (over_mono fun _ => And.left)) v.level_ne k
  have sub (i) : S i ⊆ 𝒯.levels (fun _ => chain k) i := fun d ⟨a, b⟩ =>
    have ne : d ≠ 0 := fun e => a (e ▸ dvd_zero q)
    ⟨ne, fun p m => (chain_fibreAt ..).trans <| fibreWeight_eq_zero <| over_mono (fun _ h => h.2.elim (· ▸ a) fun l =>
      Nat.not_dvd_of_pos_of_lt ne.bot_lt (mod_cast b.trans_lt l)) (g i m)⟩
  obtain ⟨u, E, su, s⟩ := snug 𝒯 _ y α ready
  have gap : 𝒯.Slim fun i p => y i p - (y i p - u i p) := by simpa
  have W₁ : 𝒯.Weighs _ _ _ _ _ _ := ⟨s.ends, w₁ mem, h₁⟩
  refine ⟨_, E, ⟨W₁, Bool.forall_bool.2 ⟨k₁ 𝒯 y _ E _ ready W₁ gap.vertical (under r r8 slim) (centred r r') sub, ?_⟩⟩, gap⟩
  have a := k₂ 𝒯 y _ E _ ready ⟨s.ends, w₂ mem, h₂⟩ gap.vertical (under r r8 slim) (centred r r') sub
  have b := null_killer s bα W₁.label (w' := fun i p => (exp (α i) : ℝ) * weight (cuspWeight (F k) (fun σ => (exp σ : ℝ) * factorCutoff ρ σ) (R i) (α i)) (chain k p))
    fun i p m => by
      obtain ⟨_, pos⟩ := s.isCut.sharp.pos i p m
      by_cases ex : ∃ g, At (chain k p) g ∧ cuspWeight (F k) (factorCutoff ρ) (R i) (α i) g ≠ 0
      swap
      · exact .inl ⟨by_contra (ex ∘ exists_of_weight_ne_zero), mul_eq_zero_of_right _ <| by_contra fun ne =>
          ex ((exists_of_weight_ne_zero ne).imp fun _ => .imp_right (by simp [cuspWeight]))⟩
      obtain ⟨g, a, ne⟩ := ex
      have near : |position g - α i| ≤ 1 / 3 := by linarith [(w₁ mem).short ne]
      refine .inr ⟨_, near, (h₁ i).reaches pos a ne, ?_⟩
      have ex : ∃ h, At (chain k p) h ∧ position h = position g := ⟨g, a, rfl⟩
      rw [weight_eq pos (fun h => by linarith [(w₂ mem).short h]) (a.dwell_pos pos).ne' near,
        weight_eq pos (fun h => by linarith [(w₁ mem).short h]) (a.dwell_pos pos).ne' near]
      simp [valueAt, ex, cuspWeight, ex.choose_spec.2, ← mul_assoc, ← Complex.exp_add]
  refine ((b.mul (.cut (under r r8 slim).slim)).sub (a.smul (Width.exp bα fun _ => le_rfl).bounded.ofReal)).congr fun i => ?_
  simp only [test_const_mul, Algebra.smul_def]; ring

end GaussianTensorProducts.Hodge
