import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Basic
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.PolynomialOperators
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Defs

noncomputable section
namespace RankTwoForms.Integers.Orbits
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Polynomial Topology Finset
open GaussianFoundations.Motives (Qbar)
open Maass.Reduction.ValuationRanks.Valuations (HasValue)

variable {τ : Scale} {Q Q' : Width τ} {R : (τ → Qbar) → Prop} {κ κ' μ ν ν' α : Type} [Finite κ] [Finite κ'] [Finite μ] [Finite ν] [Finite ν']
  [PolyClosed R] [Q.Linear] [Q'.Linear] {T : τ → Qbar[X] → Qbar[X]}

variable (Q R) in
theorem isMonic_blocks (j : ℕ) : IsMonic R Q (fun i => X ^ (j * Q i)) (j * 1) := .X_pow (Q.ratio_mul j Q.ratio_self)

section
variable {L : Lin} [Ranked L] (𝒜 : Acts Q R L) (𝒜' : Acts Q' R L) (σ : L.Map μ Unit)

theorem sum_blocks {n : ℕ} (e : ∀ i, Nat.card μ * Q i = Q' i) (e' : ∀ i, Nat.card κ * Q i = n * Q' i) (x) :
    ∑ j ∈ range n, 𝒜.times μ κ (fun i => X ^ (j * Q' i)) (𝒜.oper κ μ (fun i p => p /ₘ X ^ (j * Q' i)) x) = x := by
  have q := isMonic_blocks Q' R
  have o j := (IsOper.mul (q j).poly).comp ((IsOper.cut Q').comp (q j).quo)
  simp only [fun j => 𝒜.oper_oper_cut (κ := κ) (κ' := μ) (κ'' := κ) (.mul (q j).poly) (q j).quo x, e]
  rw [← Lin.Map.sum_apply, ← 𝒜.oper_sum fun j _ => o j, 𝒜.oper_congr_cut (S := fun _ p => p) (.sum fun j _ => o j) (.of_forall fun i p _ => ?_), Acts.oper_id]; rfl
  have t j : X ^ (j * Q' i) * (p /ₘ X ^ (j * Q' i) %ₘ X ^ Q' i) = p %ₘ X ^ ((j + 1) * Q' i) - p %ₘ X ^ (j * Q' i) := by
    ext k
    have := congrArg (coeff · k) (modByMonic_add_div p (X ^ (j * Q' i)))
    simp only [coeff_add, coeff_sub, coeff_X_pow_mul', coeff_modByMonic_X_pow, add_one_mul] at this ⊢; grind
  simp only [t]; rw [sum_range_sub fun j => p %ₘ X ^ (j * Q' i), e']; simp [cut_cut_eq]

def Match (x : κ → L.M) (x' : κ' → L.M) : Prop := ∀ ⦃T⦄, IsOper R T → σ (𝒜.oper κ μ T x) = 𝒜'.oper κ' Unit T x'

variable (κ κ') in
def extension : L.Map κ κ' :=
  ∑ j ∈ range (Nat.card κ'), (𝒜'.times Unit κ' fun i => X ^ (j * Q' i)).comp (σ.comp (𝒜.oper κ μ fun i p => p /ₘ X ^ (j * Q' i)))

variable {𝒜 𝒜' σ} {x : κ → L.M} {x' : κ' → L.M}

omit [Ranked L] in
theorem Match.oper (h : Match 𝒜 𝒜' σ x x') (e : ∀ i, Nat.card ν * Q i = Nat.card ν' * Q' i) (o : IsOper R T) :
    Match 𝒜 𝒜' σ (𝒜.oper κ ν T x) (𝒜'.oper κ' ν' T x') := fun S s => by
  rw [𝒜.oper_oper_cut s o, 𝒜'.oper_oper_cut s o, h (s.comp ((IsOper.cut _).comp o))]; simp only [e]

omit [Q.Linear] in
theorem Match.eq (h : Match 𝒜 𝒜' σ x x') : extension κ κ' 𝒜 𝒜' σ x = x' := by
  simpa [extension, h (isMonic_blocks Q' R _).quo] using sum_blocks (μ := Unit) (Q' := Q') 𝒜' (by simp) (fun _ => rfl) x'

theorem match_extension (h : ∀ y, Match 𝒜 𝒜' σ y (σ y)) (e : ∀ i, Nat.card μ * Q i = Q' i) (e' : ∀ i, Nat.card κ * Q i = Nat.card κ' * Q' i) (x) :
    Match 𝒜 𝒜' σ x (extension κ κ' 𝒜 𝒜' σ x) := fun T o => by
  nth_rw 1 [← sum_blocks 𝒜 e e' x]
  simp only [extension, Lin.Map.sum_apply, map_sum]
  exact sum_congr rfl fun j _ => (h _).oper e' (.mul (isMonic_blocks Q' R j).poly) o

end

theorem hasValue_sum {L L' : Lin} [Ranked L] [Ranked L'] (φ : Spec L L') {f : ℕ → L.Map κ κ'} {g : ℕ → L'.Map κ κ'} (n) (h : ∀ j, HasValue φ (f j) (g j)) :
    HasValue φ (∑ j ∈ range n, f j) (∑ j ∈ range n, g j) := by
  induction n with
  | zero => simpa using HasValue.ofMat (x := φ) (0 : Mat κ κ')
  | succ n k => simpa only [sum_range_succ] using k.add (h n)

theorem mass_smul (c : ℝ) (D : α →₀ ℝ) : mass (c • D) = c * mass D := by rw [mass_eq_sum Finsupp.support_smul, mass, mul_sum]; rfl

theorem tendsto_smul_largeMassFilter {c : ℝ} (p : 0 < c) : Tendsto (c • ·) (heavy α) (heavy α) := fun _ h =>
  eventually_fineOrdersLargeMass_iff.2 <| ((tendsto_id.const_mul_atTop p).eventually (eventually_fineOrdersLargeMass_iff.1 h)).mono fun M h => eventually_fine.2 <| by
    obtain ⟨ε, h, z⟩ := ((eventually_fine.1 h).and self_mem_nhdsWithin).exists
    filter_upwards [Ioc_mem_nhdsGT (div_pos z p)] with δ l D t e
    exact h _ (fun k => ⟨mul_nonneg p.le (t k).1, (le_div_iff₀' p).1 ((t k).2.trans l.2)⟩) (e ▸ mass_smul c D)

variable {K : Lin} [Tensor K] [ValuedField K] {𝒜 : Ordinary Q R K} {𝒜' : Ordinary Q' R K} {x : Row α 𝒜} {x' : Row α 𝒜'} {A : α → K.Sub Unit}
  {σ : K.Map μ Unit} {ρ : K.Res.Map μ Unit} (pt : x.pt = x'.pt) (e : ∀ i, Nat.card μ * Q i = Q' i) (r : ValuedField.red σ.graph = ρ.graph)
  (h : ∀ y, Match 𝒜.toActs 𝒜'.toActs σ y (σ y)) (h' : ∀ y, Match 𝒜.res 𝒜'.res ρ y (ρ y)) (s : ∀ k, ∀ y ∈ (A k).pow μ, σ y ∈ (A k).pow Unit)
include pt e r h h' s

theorem Row.image_window_le {D a} (o : ∀ k, On 𝒜.sitesᶜ (A k)) (o' : ∀ k, On 𝒜'.sitesᶜ (A k)) (z : 0 ≤ D) (ha : 0 ≤ a) :
    ρ.image (x.window μ A ((Nat.card μ : ℝ) • D) (Nat.card μ * a) (Nat.card μ)) ≤ x'.window Unit A D a 1 := by
  have len (t : ℝ) : Q.len (Nat.card μ * t) = Q'.len t := funext fun i => by simp only [Width.len, ← e]; push_cast; ring_nf
  have c i : Nat.card (Fin ⌈mass D⌉₊ × μ) * Q i = Nat.card (Fin ⌈mass D⌉₊) * Q' i := by rw [Nat.card_prod, mul_assoc, e]
  rw [x.window_eq (κ := Fin ⌈mass D⌉₊ × μ) (smul_nonneg (Nat.cast_nonneg _) z) (by rw [mass_smul, Nat.card_prod, Nat.cast_mul, mul_comm]; gcongr; exact le_card_ceil _)
    o (by positivity) (by positivity) le_rfl, Lin.Map.image_le_iff]
  intro y w
  obtain ⟨g, hg, d, hd, sum⟩ := Lin.Sub.mem_sup.1 (Lin.Map.mem_preimage.1 w)
  refine Lin.Map.mem_preimage.2 (Lin.Map.mem_preimage.2 (Lin.Sub.mem_sup.2 ⟨extension _ _ 𝒜.res 𝒜'.res ρ g, Lin.Map.mem_preimage.1 <|
    red_le_preimage (f := extension _ _ 𝒜.toActs 𝒜'.toActs σ) ?_ (fun y m => Lin.Map.mem_preimage.2 (x'.mem_relations.2 fun k l => ?_)) hg, _, ?_, add_sub_cancel ..⟩))
  · exact hasValue_sum (ValuedField.red (K := K)).toSpec _ fun j =>
      .comp (𝒜'.red_oper (.mul (isMonic_blocks Q' R j).poly)) (.comp r (𝒜.red_oper (isMonic_blocks Q' R j).quo))
  · have n : Nat.card μ ≠ 0 := fun z => have ⟨i⟩ := τ.𝒰.neBot.nonempty; (Q'.pos i).ne (by rw [← e, z, zero_mul])
    have := x.mem_relations.1 m k (by simpa [n] using l)
    rw [show x.root k (((Nat.card μ : ℝ) • D) k) = x'.root k (D k) by unfold Row.root; simp [len, pt]] at this
    rw [Acts.rem, ← ((match_extension h e c y).oper c (x'.isMonic_root k (z k)).rem).eq, extension, Lin.Map.sum_apply]
    simp only [Lin.Map.comp_apply]
    exact sum_mem fun j _ => 𝒜'.oper_mem (.mul (isMonic_blocks Q' R j).poly) (𝒜'.stable (o' k))
      (s k _ (𝒜.oper_mem (isMonic_blocks Q' R j).quo (𝒜.stable (o k)) this))
  · have q := IsOper.jet (R := R) .zero (Q'.len (a + 1))
    rw [Acts.mem_deep, eq_sub_of_add_eq' sum, map_sub, sub_eq_zero, ← mul_add_one, Acts.cut, Acts.jet, Acts.raise, len, len] at hd
    rw [Acts.mem_deep, map_sub, sub_eq_zero, Acts.cut, Acts.jet, Acts.raise, ← (((h' y).oper c (.mul (.X_pow (Q'.short_len a)))).oper c q).eq,
      ← ((match_extension h' e c g).oper c q).eq, hd]

theorem Row.HasJets.image_le [Infinite α] {t t'} (j : x.HasJets A t) (j' : x'.HasJets A t') : ρ.image (x.jets μ A (Nat.card μ)) ≤ x'.jets Unit A 1 := by
  have n : Nat.card μ ≠ 0 := fun z => have ⟨i⟩ := τ.𝒰.neBot.nonempty; (Q'.pos i).ne (by rw [← e, z, zero_mul])
  refine le_of_tendsto_of_tendsto ((ρ.continuous_image.tendsto _).comp ((j.tendsto (Nat.cast_nonneg _) le_rfl).comp
    (tendsto_smul_largeMassFilter (c := Nat.card μ) (by positivity)))) (j'.tendsto zero_le_one (by simp)) ?_
  filter_upwards [Row.eventually_le_half_mass α 0] with D ⟨z, _, l⟩
  simpa only [Function.comp, mass_smul, mul_div_assoc] using Row.image_window_le pt e r h h' s j.on j'.on z l

end RankTwoForms.Integers.Orbits
