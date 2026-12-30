import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.ThetaHeightStatements
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.MasserMatrixLemma.Main
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.Properties.Basic

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.PeriodTheorem
open ShtukaTheory.Abelian ShtukaTheory.Abelian.Curves Matrix
open SiegelFamily (Frame Frames Pts)
open scoped BigOperators

namespace Masser

theorem average {G R : Type} [Group G] [Ring R] (ρ : G →* R) (H : Subgroup G) (hH : H.index ≠ 0) (b n : ℕ) (u w₀ : R)
    (hu : ∀ s, ∃ w, ρ s * u - u * ρ s = n • w) (h₀ : ∀ s ∈ H, Commute (ρ s) (b • u + n • w₀)) :
    ∃ w, ∀ s, Commute (ρ s) ((H.index * b) • u + n • w) := by
  have := Subgroup.fintypeOfIndexNeZero hH
  choose w hw using hu
  have inv (s) : ρ s * ρ s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  obtain ⟨f, hf⟩ : ∃ f : G ⧸ H → R, ∀ s : G, f s = ρ s * (b • u + n • w₀) * ρ s⁻¹ := by
    refine ⟨fun q => ρ q.out * (b • u + n • w₀) * ρ q.out⁻¹, fun s => ?_⟩
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H s
    beta_reduce
    rw [e, _root_.mul_inv_rev, map_mul, map_mul, mul_assoc (ρ s), (h₀ h h.2).eq, ← mul_assoc, ← mul_assoc, mul_assoc _ (ρ h), inv,
      mul_one]
  have e (q : G ⧸ H) : ∃ y, f q = b • u + n • y := by
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨b • (w s * ρ s⁻¹) + ρ s * w₀ * ρ s⁻¹, ?_⟩
    rw [hf, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, eq_add_of_sub_eq' (hw s), add_mul,
      mul_assoc u, inv, mul_one, smul_mul_assoc, smul_add, smul_add, smul_comm b n, add_assoc]
  choose y hy using e
  refine ⟨∑ q, y q, fun t => ?_⟩
  have sum : (H.index * b) • u + n • ∑ q, y q = ∑ q, f q := by
    rw [Finset.sum_congr rfl fun q _ => hy q, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Finset.smul_sum,
      mul_smul, Subgroup.index, Nat.card_eq_fintype_card]
  rw [sum, Commute, SemiconjBy, Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv (MulAction.toPerm t) _ _ fun q => ?_
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective q
  change _ = f ((t * s : G) : G ⧸ H) * _
  rw [hf, hf, mul_assoc _ _ (ρ t), ← map_mul, _root_.mul_inv_rev, inv_mul_cancel_right, map_mul]
  simp only [mul_assoc]

variable {ℓ : ℕ} [Fact ℓ.Prime] {g d : ℕ} {X : Family ℓ g}

theorem isLim (B : Basic' X) (Φ : Frames X d) {x : Fin X.m → Qbar} (hx : X.IsPointOfBase x) (e : Qbar →+* ℂ) {s : GalQ} (hs : s ∘ x = x)
    {σ : Aut} (h : ∀ a, σ (e a) = e (s a)) {β : Mx g ℤ_[ℓ]} (hβ : β * X.betti x e = 1) :
    IsLim (Φ.fr ⟨_, hx.map e⟩) σ (β * X.gal s x * X.betti x e) := by
  intro m u hu
  have tor (a : HomologyBasisIndex g → ℤ) : Same (e ∘ X.torsion x ((X.betti x e).map (↑) *ᵥ fun i => a i / ℓ ^ m))
      ((Φ.fr ⟨_, hx.map e⟩).θ (fr (Φ.fr ⟨_, hx.map e⟩).Ω (ℓ ^ m) a)) := by
    rw [fr, Φ.period, Nat.cast_pow]
    exact (B.betti_torsion e a m hx).trans (Φ.theta ⟨_, hx.map e⟩ _)
  have near (a : HomologyBasisIndex g → ℤ) : ‖((X.gal s x * X.betti x e).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) *ᵥ fun l => a l / ℓ ^ m) -
      (X.betti x e * intMat ℤ_[ℓ] u).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) *ᵥ fun l => a l / ℓ ^ m‖ ≤ 1 := by
    rw [coe_mul, coe_mul, ← mulVec_mulVec, ← mulVec_mulVec,
      show (intMat ℤ_[ℓ] u).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) = intMat ℚ_[ℓ] u from rfl, intMat_mulVec_div]
    have k₁ := (B.gal_torsion s ((X.betti x e).map (↑) *ᵥ fun l => a l / ℓ ^ m) hx).map e
    have k₂ := (tor a).map (σ : ℂ →+* ℂ)
    rw [hs] at k₁
    rw [show ∀ P : Fin (X.n + 1) → Qbar, (σ : ℂ →+* ℂ) ∘ e ∘ P = e ∘ s ∘ P from fun P => funext fun l => h _] at k₂
    exact (B.same_torsion hx).1 (.of_map e (k₁.symm.trans (k₂.trans (Same.trans (hu a) (tor (u *ᵥ a)).symm))))
  have key (i k) : ∃ c, (X.gal s x * X.betti x e) i k - (X.betti x e * intMat ℤ_[ℓ] u) i k = c * ℓ ^ m := by
    have := norm_sub_le_of_torsion i k (near (Pi.single k 1))
    rw [inv_pow, ← zpow_natCast, ← _root_.zpow_neg, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton'] at this
    exact this.imp fun _ => .symm
  choose c hc using key
  have : X.gal s x * X.betti x e = X.betti x e * intMat ℤ_[ℓ] u + ℓ ^ m • of c := by
    ext i k
    rw [Matrix.add_apply, Matrix.smul_apply, of_apply, nsmul_eq_mul, Nat.cast_pow, mul_comm, ← hc, add_sub_cancel]
  exact ⟨β * of c, by rw [mul_assoc, this, mul_add, ← mul_assoc, hβ, one_mul, mul_smul_comm]⟩

theorem long (h : X.HasCurves) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : IntermediateField ℚ Qbar) [FiniteDimensional ℚ K] (x : Fin X.m → Qbar)
    (e : Qbar →+* ℂ), X.IsPointOfBase x → (∀ i, x i ∈ K) → Long (X.period (e ∘ x)) (Module.finrank ℚ K * (C * height x)) := by
  obtain ⟨C, hC⟩ := masser h
  refine ⟨|C|, abs_nonneg _, fun K _ x e hx mem => ?_⟩
  have : NumberField K := {}
  have one := one_le_height x
  refine ⟨by positivity, fun a ha => ?_⟩
  let y : Fin X.m → K := fun i => ⟨x i, mem i⟩
  have same : height y = height x := by
    rw [height, height]
    congr 1
    exact Finset.sum_congr rfl fun i _ => (absLogHeight_map (.id ℚ K) _).trans (absLogHeight_map K.val (y i)).symm
  have k := hC K y (fun _ => a) ((Family.on_map_iff (algebraMap K Qbar)).1 hx) fun _ => ha
  have pos : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.2 Module.finrank_pos
  rw [same, Fintype.expect_eq_sum_div_card, NumberField.Embeddings.card, div_le_iff₀' pos] at k
  refine (Finset.single_le_sum (f := fun e : K →+* ℂ => (‖X.period (e ∘ y) fun i => a i‖ ^ 2)⁻¹) (fun _ _ => by positivity)
    (Finset.mem_univ (e.comp (algebraMap K Qbar)))).trans (k.trans ?_)
  gcongr
  exact le_abs_self _

theorem bound (c : ℕ) (C₁ C₂ : ℝ) (h₂ : 0 ≤ C₂) : ∃ C : ℕ, ∀ (i b : ℕ) (n h : ℝ), 1 ≤ n → 1 ≤ h → i ≤ c →
    (b : ℝ) ≤ (n + C₁ * h + n * (C₂ * h) + 2) ^ c → ((i * b : ℕ) : ℝ) ≤ C * (n * h) ^ C := by
  obtain ⟨D, hD⟩ := exists_nat_ge (|C₁| + C₂ + 3)
  refine ⟨c * D ^ c + c, fun i b n h hn hh hi hb => ?_⟩
  have one : 1 ≤ n * h := one_le_mul_of_one_le_of_one_le hn hh
  have k₁ : n ≤ n * h := le_mul_of_one_le_right (by linarith) hh
  have k₂ : |C₁| * h ≤ |C₁| * (n * h) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hn) (abs_nonneg _)
  have k₃ : C₁ * h ≤ |C₁| * h := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have k₄ : -C₁ * h ≤ |C₁| * h := mul_le_mul_of_nonneg_right (neg_le_abs _) (by linarith)
  have k₅ := mul_le_mul_of_nonneg_right hD (zero_le_one.trans one)
  have k₆ : 0 ≤ C₂ * (n * h) := by positivity
  have k : |n + C₁ * h + n * (C₂ * h) + 2| ≤ D * (n * h) := abs_le.2 ⟨by linarith, by linarith⟩
  have l : (b : ℝ) ≤ D ^ c * (n * h) ^ c := by
    rw [← mul_pow]
    exact hb.trans ((le_abs_self _).trans ((abs_pow _ _).trans_le (pow_le_pow_left₀ (abs_nonneg _) k c)))
  push_cast
  calc (i : ℝ) * b ≤ c * (D ^ c * (n * h) ^ c) := by gcongr
    _ = c * D ^ c * (n * h) ^ c := by ring
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_right c.cast_nonneg) (pow_le_pow_right₀ one (Nat.le_add_left _ _)) (by positivity)
      (by positivity)

end Masser

open Masser in
theorem masserOf (hT : HTorus) (hO : MemberDefinedOverCoordinateField) (hE : NumberFieldFixingAutomorphisms) (hF : HFamily) (hS : SiegelFamily.SFrames) : HMasser := by
  intro W hW g hg
  obtain ⟨B, hC⟩ := hW g hg
  obtain ⟨Φ, ov⟩ : ∃ Φ : Frames (W.family g) 3, ∀ (z : Pts (W.family g)) (k : Fld), (∀ i, z.1 i ∈ k) → Over k (Φ.fr z) := by
    obtain ⟨Φ, ⟨L⟩⟩ := hS 2 g 3 _ _ _ (W.D g) (by norm_num) W.sign
    exact ⟨Φ, hO 2 g 3 _ _ _ _ Φ (W.versal g) L⟩
  generalize W.family g = X at *
  obtain ⟨c, hc⟩ := hT g 3
  obtain ⟨C₁, h₁⟩ := hF 2 g X hC fun z hz => Φ.period ⟨z, hz⟩ ▸ (Φ.fr ⟨z, hz⟩).principal
  obtain ⟨C₂, p₂, h₂⟩ := long hC
  obtain ⟨C, hb⟩ := bound c C₁ C₂ p₂
  refine ⟨C, fun K _ x hx mem => ?_⟩
  have : NumberField K := {}
  have : IsAlgClosure K Qbar := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  let e : Qbar →+* ℂ := (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ)
  obtain ⟨-, ⟨k, fin, rank, hk⟩, ext⟩ := hE K Qbar e
  obtain ⟨k', b, le, fin', rank', pos, small, three⟩ := hc _ k (Φ.fr ⟨_, hx.map e⟩) _ fin
    (ov _ k fun i => (hk _).2 ⟨⟨x i, mem i⟩, rfl⟩) (by rw [Φ.period]; exact h₂ K x e hx mem)
  obtain ⟨lift, H, index, hH⟩ := ext k' fin' fun a => le ((hk _).2 ⟨a, rfl⟩)
  choose s hs using lift
  have n : 0 < Module.finrank ℚ K := Module.finrank_pos
  have ne : H.index ≠ 0 := left_ne_zero_of_mul (index.trans_ne Module.finrank_pos.ne')
  rw [rank] at rank' small
  refine ⟨H.index * b, Nat.mul_pos (Nat.pos_of_ne_zero ne) pos, hb _ _ _ _ (Nat.one_le_cast.2 n) (one_le_height x)
    (Nat.le_of_mul_le_mul_right (index.trans_le rank') n) (small _ (by rw [Φ.period]; exact h₁ x e hx)), fun j u hu => ?_⟩
  have fix (t : Gal(Qbar/K)) : (t.restrictScalars ℚ : GalQ) ∘ x = x := funext fun i => t.commutes ⟨x i, mem i⟩
  let ρ : Gal(Qbar/K) →* Mx g ℤ_[2] :=
    { toFun t := X.gal (t.restrictScalars ℚ) x
      map_one' := B.gal_one hx
      map_mul' t t' := (B.gal_mul hx (t.restrictScalars ℚ) (t'.restrictScalars ℚ)).trans (by rw [fix]) }
  have hu' (t) : ∃ w, ρ t * u - u * ρ t = 2 ^ j • w := hu _ fun a => t.commutes a
  obtain ⟨⟨γ, β, r, l⟩, hγ : γ = _⟩ := B.isUnit_betti hx e
  have r' (y : Mx g ℤ_[2]) : γ * (β * y) = y := by rw [← mul_assoc, r, one_mul]
  obtain ⟨w₀, h₀⟩ := (three 2 (fun σ => β * ρ (s σ.1 σ.2) * γ) fun σ => by
    subst hγ
    exact isLim B Φ hx e (fix _) (hs σ.1 σ.2) l).near j (β * u * γ) <| by
      rintro _ ⟨σ, rfl⟩
      obtain ⟨w, hw⟩ := hu' (s σ.1 σ.2)
      refine ⟨β * w * γ, ?_⟩
      rw [← smul_mul_assoc, ← mul_smul_comm, ← hw]
      simp only [mul_sub, sub_mul, mul_assoc, r']
  obtain ⟨w, hw⟩ := average ρ H ne b (2 ^ j) u (γ * w₀ * β) hu' fun t ht => by
    obtain ⟨σ, f, hσ⟩ := (hH t).1 ht
    obtain rfl : t = s σ f := AlgEquiv.ext fun a => e.injective ((hσ a).symm.trans (hs σ f a))
    have := congrArg (γ * · * β) (h₀ _ ⟨⟨σ, f⟩, rfl⟩).eq
    simpa only [Commute, SemiconjBy, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, r', r, mul_one] using this
  exact ⟨w, fun σ m => hw (K.fixingSubgroupEquiv ⟨σ, m⟩)⟩

end AbelianMotives.ClassicalResults₂.PeriodTheorem
