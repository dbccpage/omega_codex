import Gln.GaussianModel.RankTwo.Automorphic.HeckeCharacters.PoissonSummation
import Gln.GaussianModel.Foundations.Hecke.Characters

noncomputable section
namespace Automorphic.Abelian
open Finset Filter Topology GaussianFoundations.HeckeCharacters₂ Module Classical
variable {κ ι E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CommGroup G] {K : Set E} {M : ℝ}

theorem exists_ne_one {g : G} (h : g ≠ 1) : ∃ θ : G →* Circle, θ g ≠ 1 := by
  obtain ⟨p, P, d⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 h)
  have := Fact.mk P
  obtain ⟨θ, e⟩ := GaussianFoundations.HeckeCharacters₂.exists_extend (zpowersHom G g) (zpowersHom Circle (ZMod.toCircle (1 : ZMod p))) fun n m => by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 ((Int.natCast_dvd_natCast.2 d).trans (orderOf_dvd_iff_zpow_eq_one.2 m))
    simp_all [← AddChar.map_zsmul_eq_zpow]
  exact ⟨θ, fun z => one_ne_zero (ZMod.injective_toCircle (N := p) (by simpa [z] using (e (.ofAdd 1)).symm))⟩

theorem norm_sum_subgroup (H : Subgroup G) {s : Finset ι} {g : ι → G} {β : ι → ℂ}
    (h : ∀ θ : G →* Circle, (∀ x ∈ H, θ x = 1) → ‖∑ i ∈ s, β i * θ (g i)‖ ≤ M) : ‖∑ i ∈ s with g i ∈ H, β i‖ ≤ M := by
  induction s using Finset.strongInduction with | H s ih
  by_cases! a : ∀ i ∈ s, g i ∈ H
  · simpa [filter_true_of_mem a] using h 1
  obtain ⟨j, m, n⟩ := a
  obtain ⟨η, n, o⟩ : ∃ η : G →* Circle, η (g j) ≠ 1 ∧ ∀ x ∈ H, η x = 1 := (exists_ne_one (mt (QuotientGroup.eq_one_iff _).1 n)).elim fun η n =>
    ⟨η.comp (QuotientGroup.mk' H), n, fun x m => by simp [(QuotientGroup.eq_one_iff _).2 m]⟩
  have k (n : ℕ) (θ : G →* Circle) (t : ∀ x ∈ H, θ x = 1) : ‖∑ i ∈ s, β i * θ (g i) * ((1 + η (g i)) / 2) ^ n‖ ≤ M := by
    induction n generalizing θ with
    | zero => simpa using h θ t
    | succ n k =>
      refine le_trans (le_of_eq ?_) ((div_le_iff₀ two_pos).2 ((norm_add_le_of_le (k θ t) (k (θ * η) (by simp +contextual [t, o]))).trans (mul_two M).ge))
      rw [← Complex.norm_two, ← norm_div, ← sum_add_distrib, sum_div]; congr! 2; simp; ring
  refine le_of_eq_of_le (by rw [filter_filter]; congr! 3; grind) (ih {i ∈ s | η (g i) = 1} (filter_ssubset.2 ⟨j, m, n⟩) fun θ t => ?_)
  rw [sum_filter]
  refine le_of_tendsto' (x := atTop) (tendsto_finsetSum _ fun i _ => ?_).norm (k · θ t)
  split_ifs with e; simp [e]
  have := (not_sameRay_iff_norm_add_lt (x := (1 : ℂ)) (y := η (g i))).1 fun r => e (Circle.ext (r.eq_of_norm_eq (by simp)).symm)
  simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (1 + η (g i) : ℂ) / 2) (by simp at this ⊢; linarith)).const_mul (β i * θ (g i))

theorem exists_lattice [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ] :
    ∃ (κ : Type) (_ : Fintype κ) (e : (κ → ℝ) ≃L[ℝ] E), ∀ z ∈ Λ, ∃ n, z = e (pt n) := by
  let b := Free.chooseBasis ℤ Λ
  have s : Submodule.span ℤ (.range (Λ.subtype ∘ b)) = Λ := by rw [Set.range_comp, Submodule.span_image, b.span_eq]; simp
  have i : LinearIndependent ℝ (Λ.subtype ∘ b) := linearIndependent_iff_card_eq_finrank_span.2
    ((Real.finrank_eq_int_finrank_of_discrete (by rwa [s])).trans (finrank_span_eq_card (b.linearIndependent.map' _ Λ.ker_subtype))).symm
  let c := Basis.extend i.linearIndepOn_id
  have := FiniteDimensional.fintypeBasisIndex c
  refine ⟨_, this, c.equivFunL.symm, fun z m => ?_⟩
  choose n e using (c.mem_span_iff_repr_mem ℤ z).1 (Submodule.span_mono ((i.linearIndepOn_id.subset_extend _).trans (Basis.range_extend _).ge) (s.ge m))
  exact ⟨n, c.equivFunL.eq_symm_apply.2 (funext e).symm⟩

theorem exists_abs_le_one_exp_eq (z : Circle) : ∃ t : ℝ, |t| ≤ 1 ∧ ec t = z := ⟨Complex.arg z / (2 * Real.pi),
  by grw [abs_div, Complex.abs_arg_le_pi, abs_of_pos Real.two_pi_pos]; field_simp; simp,
  by rw [ec, mul_div_cancel₀ _ Real.two_pi_pos.ne', ← Circle.coe_exp, Circle.exp_arg]⟩

theorem exists_pt {x y : κ → ℝ} (h : ∀ j, ec (x j) = ec (y j)) : ∃ n, x = y + pt n := by
  choose n e using fun j => (additiveCharacter_eq_one (x := x j + -y j)).1 (by rw [additiveCharacter_add₂, h, ← additiveCharacter_add₂]; simp)
  exact ⟨n, funext (by simp [pt, ← e])⟩

theorem exists_frequency [Fintype κ] (ρ : AddChar (κ → ℤ) Circle) : ∃ τ : κ → ℝ, ‖τ‖ ≤ 1 ∧ ∀ n, ρ n = ec (τ ⬝ᵥ pt n) := by
  choose τ l e using fun j => exists_abs_le_one_exp_eq (ρ (Pi.single j 1))
  refine ⟨τ, (pi_norm_le_iff_of_nonneg zero_le_one).2 l, fun n => ?_⟩
  induction n using Pi.single_induction with
  | zero => simp [dotProduct, pt]
  | add m n a b => simp [ρ.map_add_eq_mul, a, b, dotProduct, pt, mul_add, sum_add_distrib, additiveCharacter_add₂]
  | single j m =>
    conv_lhs => rw [show Pi.single j m = m • (Pi.single j 1 : κ → ℤ) by rw [← Pi.single_smul]; simp, ρ.map_zsmul_eq_zpow]
    simp [← e, dotProduct, pt, Pi.single_apply, ec, ← Complex.exp_int_mul]; ring_nf

structure Related (Λ : Set E) (R : G → E → Prop) : Prop where
  one : R 1 0
  div {g h z w} : R g z → R h w → R (g / h) (z - w)
  mem {z} : R 1 z → z ∈ Λ

def Related.subgroup {Λ} {R : G → E → Prop} (h : Related Λ R) : Subgroup (G × Multiplicative E) :=
  .ofDiv {x | R x.1 x.2.toAdd} ⟨1, h.one⟩ fun _ a _ b => by rw [← div_eq_mul_inv]; exact h.div a b

theorem Related.exists_log {Λ} {R : G → E → Prop} (h : Related Λ R) {e : (κ → ℝ) ≃L[ℝ] E} (sub : ∀ z ∈ Λ, ∃ n, z = e (pt n)) :
    ∃ l : G → κ → ℝ, (∀ g g', ∃ n, l g + l g' = l (g * g') + pt n) ∧ ∀ {g z}, R g z → ∃ n, z = e (l g + pt n) := by
  choose k eq using fun j => GaussianFoundations.HeckeCharacters₂.exists_extend ((MonoidHom.fst ..).comp h.subgroup.subtype)
    (.mk' (fun x => Circle.exp (2 * Real.pi * e.symm x.1.2.toAdd j)) (by simp [mul_add])) <| by
      rintro ⟨⟨g, z⟩, m⟩ (rfl : g = 1)
      obtain ⟨n, i⟩ := sub z.toAdd (h.mem m)
      simp [i, pt, mul_comm (2 * Real.pi), Circle.exp_eq_one]
  choose l _ lift using fun g j => exists_abs_le_one_exp_eq (k j g)
  exact ⟨l, fun _ _ => exists_pt (by simp [additiveCharacter_add₂, lift]), fun {g z} r =>
    (exists_pt fun j => ((lift g j).trans (congrArg Subtype.val (eq j ⟨(g, .ofAdd z), r⟩))).symm).imp fun _ => e.symm_apply_eq.1⟩

def Expansion (Λ : Set E) (Φ : E → ℂ) (A : ℕ) (C : ℝ) : Prop := ∀ {G ι : Type} [CommGroup G] {R : G → E → Prop}, Related Λ R →
  ∀ (s : Finset ι) (g : ι → G) (p : ι → E) (β : ι → ℂ) {M : ℝ}, (∀ (k : G →* Circle) (ξ : E →L[ℝ] ℝ), (∀ g z, R g z → k g = ec (ξ z)) →
    ‖∑ i ∈ s, β i * k (g i) * ec (ξ (p i))‖ ≤ M * (1 + ‖ξ‖) ^ A) → ‖∑ i ∈ s, β i * ∑' z, if R (g i) z then Φ (p i + z) else 0‖ ≤ C * M

theorem finite_pt [Fintype κ] (e : (κ → ℝ) ≃L[ℝ] E) (k : IsCompact K) (p x) : {n | p + e (x + pt n) ∈ K}.Finite :=
  ((IsClosedEmbedding.piMap fun _ => Int.isClosedEmbedding_coe_real).isCompact_preimage
    (((Homeomorph.addLeft x).trans (e.toHomeomorph.trans (.addLeft p))).isCompact_preimage.2 k)).finite_of_discrete

variable [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology Λ]

theorem Related.finite {R : G → E → Prop} (h : Related (Λ : Set E) R) (k : IsCompact K) (g p) : {z | R g z ∧ p + z ∈ K}.Finite := by
  obtain ⟨κ, _, e, sub⟩ := exists_lattice Λ
  obtain ⟨l, -, log⟩ := h.exists_log sub
  exact ((finite_pt e k p (l g)).image fun n => e (l g + pt n)).subset fun z m => (log m.1).imp fun n (i : z = _) => ⟨by subst i; exact m.2, i.symm⟩

variable (Λ) in
theorem exists_expansion (k : IsCompact K) (A : ℕ) : ∃ N C, ∀ {B Φ}, Test K N B Φ → Expansion (Λ : Set E) Φ A (C * B) := by
  obtain ⟨κ, _, e, sub⟩ := exists_lattice Λ
  obtain ⟨N, C, co⟩ := exists_coefficients e k A
  obtain ⟨ξ, dot⟩ : ∃ ξ : (κ → ℝ) →L[ℝ] E →L[ℝ] ℝ, ∀ y z, ξ y z = y ⬝ᵥ e.symm z :=
    ⟨((dotProductBilin ℝ ℝ).compl₂ e.symm.toLinearMap).toContinuousBilinearMap, fun _ _ => rfl⟩
  refine ⟨N, C * (1 + ‖ξ‖) ^ A, fun {B Φ} t G ι _ R r s g p β M h => ?_⟩
  obtain ⟨l, add, log⟩ := r.exists_log sub
  have pos : 0 ≤ M := by simpa using (norm_nonneg _).trans (h 1 0 (by simp))
  let Z (i) := (finite_pt e k (p i) (l (g i))).toFinset
  have sum (i) (c : _ → ℂ) : ∑' n, c n * Φ (p i + e (l (g i) + pt n)) = ∑ n ∈ Z i, c n * Φ (p i + e (l (g i) + pt n)) :=
    tsum_eq_sum fun n m => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport fun a => m ((Set.Finite.mem_toFinset _).2 (t.support a)))
  refine le_of_eq_of_le (congrArg _ ?_) (norm_sum_subgroup r.subgroup (s := s.sigma Z) (g := fun x => (g x.1, .ofAdd (e (l (g x.1) + pt x.2))))
    (β := fun x => β x.1 * Φ (p x.1 + e (l (g x.1) + pt x.2))) fun θ triv => ?_)
  · rw [sum_filter, sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    rw [← (e.injective.comp ((add_right_injective (l (g i))).comp pt_injective)).tsum_eq fun z m => (log (ite_ne_right_iff.1 m).1).imp fun _ => .symm]
    simp only [Function.comp, ← boole_mul _ (Φ _), sum, mul_sum]
    simp; rfl
  obtain ⟨τ, one, freq⟩ := exists_frequency ⟨fun n => θ (1, .ofAdd (e (pt n))), by simp [show pt (0 : κ → ℤ) = 0 by ext; simp [pt], Prod.mk_one_one],
    fun m n => by simp [← map_mul, show pt (m + n) = pt m + pt n by ext; simp [pt]]⟩
  have shift (g x n) : (θ (g, .ofAdd (e (x + pt n))) : ℂ) = θ (g, .ofAdd (e x)) * ec (τ ⬝ᵥ pt n) := by
    rw [← freq, AddChar.coe_mk, ← Circle.coe_mul, ← map_mul]; simp
  have key (m) : ‖∑ i ∈ s, β i * θ (g i, .ofAdd (e (l (g i)))) * ec ((pt m - τ) ⬝ᵥ e.symm (p i + e (l (g i))))‖ ≤ M * (1 + ‖ξ (pt m - τ)‖) ^ A := by
    let η (g x) := θ (g, .ofAdd (e x)) * Circle.exp (2 * Real.pi * (pt m - τ) ⬝ᵥ x)
    have coe (g x) : (η g x : ℂ) = θ (g, .ofAdd (e x)) * ec ((pt m - τ) ⬝ᵥ x) := rfl
    have per (g x n) : η g (x + pt n) = η g x := Circle.ext <| by
      rw [coe, coe, shift, dotProduct_add, additiveCharacter_add₂, mul_mul_mul_comm, ← additiveCharacter_add₂, (additiveCharacter_eq_one (x := _ + _)).2 ⟨m ⬝ᵥ n, by rw [sub_dotProduct]; simp [dotProduct, pt]⟩, mul_one]
    convert h (.mk' (fun g => η g (l g)) fun g g' => ?_) (ξ (pt m - τ)) fun g z a => ?_ using 3
    · simp only [MonoidHom.mk'_apply, coe, dot, map_add, dotProduct_add, additiveCharacter_add₂, e.symm_apply_apply]; ring
    · obtain ⟨n, i⟩ := add g g'
      rw [← per _ _ n, ← i, mul_mul_mul_comm, ← map_mul]; simp only [η, dotProduct_add]; simp [mul_add]
    obtain ⟨n, rfl⟩ := log a
    rw [MonoidHom.mk'_apply, ← per _ _ n, coe, triv _ a, dot, e.symm_apply_apply]; simp
  obtain ⟨c, ⟨S, le, total⟩, expand⟩ := co t τ one
  refine le_of_eq_of_le (congrArg _ ?_) (((hasSum_sum (s := s) fun i _ => (expand (p i + e (l (g i)))).mul_left
    (β i * θ (g i, .ofAdd (e (l (g i)))))).norm_le_of_bounded (total.mul_right (M * (1 + ‖ξ‖) ^ A)) fun m => ?_).trans (by grw [le]; linarith))
  · simp only [sum_sigma, shift, add_assoc, ← map_add e, sum, mul_sum]; congr! 2; ring
  simp only [mul_left_comm _ (c m), ← mul_sum]
  grw [norm_mul, key, show 1 + ‖ξ (pt m - τ)‖ ≤ (1 + ‖ξ‖) * (1 + ‖pt m - τ‖) by linarith [ξ.le_opNorm (pt m - τ), norm_nonneg ξ, norm_nonneg (pt m - τ)], mul_pow]
  linarith

end Automorphic.Abelian
