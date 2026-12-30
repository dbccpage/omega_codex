import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.ValuationRing
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.HolomorphicMapLinear

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
open ShtukaTheory.Abelian Matrix

namespace SmallHeightCanonicalLift

theorem ht_same {ι : Type} {x y : ι → ℂ} {b : ℝ} (h : Same x y) (hy : HasProjectiveHeightLe y b) : HasProjectiveHeightLe x b := by
  obtain ⟨-, c, rfl⟩ := h
  obtain ⟨k, hk, c', w, h1, h2⟩ := hy
  exact ⟨k, hk, c * c', w, fun i => by rw [Pi.smul_apply, h1, smul_eq_mul, mul_assoc], h2⟩

theorem ht_nonneg {ι : Type} [Finite ι] {x : ι → ℂ} {b : ℝ} (h : HasProjectiveHeightLe x b) : 0 ≤ b := by
  obtain ⟨k, hk, c', w, -, h2⟩ := h
  have h0 : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  exact nonneg_of_mul_nonneg_right ((Height.logHeight_nonneg w).trans h2) h0

def fixed (p : ℕ) (v : AbsoluteValue Qbar ℝ) (hv : IsNonarchimedean v) : Subring Qbar where
  carrier := {a | a ∈ VersalFamily.AlgebraicValuationRing.ring v hv ∧ ∀ σ, IsFrob v p σ → σ a = a}
  mul_mem' ha hb := ⟨mul_mem ha.1 hb.1, fun σ h => by rw [map_mul, ha.2 σ h, hb.2 σ h]⟩
  one_mem' := ⟨one_mem _, fun σ _ => map_one σ⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun σ h => by rw [map_add, ha.2 σ h, hb.2 σ h]⟩
  zero_mem' := ⟨zero_mem _, fun σ _ => map_zero σ⟩
  neg_mem' ha := ⟨neg_mem ha.1, fun σ h => by rw [map_neg, ha.2 σ h]⟩

variable {p : ℕ} {v : AbsoluteValue Qbar ℝ} {hv : IsNonarchimedean v}

theorem mem_fixed {a : Qbar} : a ∈ fixed p v hv ↔ v a ≤ 1 ∧ ∀ σ, IsFrob v p σ → σ a = a := Iff.rfl

theorem dvd_of_le (a b : fixed p v hv) (h : v b ≤ v a) : ∃ c, a * c = b := by
  by_cases ha : (a : Qbar) = 0
  · rw [ha, map_zero] at h
    exact ⟨0, Subtype.ext (by simpa using (v.eq_zero.1 (le_antisymm h (v.nonneg _))).symm)⟩
  · refine ⟨⟨b / a, mem_fixed.2 ⟨?_, fun σ hσ => ?_⟩⟩, Subtype.ext (mul_div_cancel₀ _ ha)⟩
    · rw [map_div₀]
      exact div_le_one_of_le₀ h (v.nonneg _)
    · rw [map_div₀, a.2.2 σ hσ, b.2.2 σ hσ]

instance : ValuationRing (fixed p v hv) where
  cond' a b := by
    rcases le_total (v b) (v a) with h | h
    · exact (dvd_of_le a b h).imp fun _ => Or.inl
    · exact (dvd_of_le b a h).imp fun _ => Or.inr

theorem on_iff {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} (X : Family ℓ g) (e : Qbar →+* ℂ) (x : Fin X.m → Qbar) : X.IsPointOfBase (e ∘ x) ↔ X.IsPointOfBase x := by
  refine forall₂_congr fun f _ => ?_
  rw [← map_eq_zero_iff e e.injective]
  exact Eq.congr_left (DFunLike.congr_fun (MvPolynomial.comp_aeval x e.toRatAlgHom) f).symm

theorem exists_rat {g : ℕ} {f : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ} (hf : IsUnit f) (a : HomologyBasisIndex g → ℚ) :
    ∃ a' : HomologyBasisIndex g → ℚ, (intMat ℝ f *ᵥ fun i => (a' i : ℝ)) = fun i => (a i : ℝ) := by
  obtain ⟨a', ha⟩ := mulVec_surjective_iff_isUnit.2 (hf.map (Int.castRingHom ℚ).mapMatrix) a
  refine ⟨a', funext fun i => ?_⟩
  rw [← ha]
  simp [mulVec, dotProduct]

end SmallHeightCanonicalLift

open SmallHeightCanonicalLift in
theorem lImprove (hS : LSmall) (hM : LMoved) : LImprove := by
  intro ℓ _ g d X Φ T ⟨CB, hB⟩ hF ⟨M, hR⟩ hE
  obtain ⟨CS, hS⟩ := hS g d M
  have hd : 0 < d := lt_of_lt_of_le two_pos Φ.two
  refine ⟨|CB| * (|CS| + 1), fun p v x e b hv hp hx hi hσ hb => ?_⟩
  let z : SiegelFamily.Pts X := ⟨e ∘ x, (on_iff X e x).2 hx⟩
  have A : At (d := d) p v x e z := ⟨hv, hp, rfl, hi, hσ⟩
  obtain ⟨y, P, hy, hP, ⟨i₀, hP1⟩, hPi, hPσ⟩ := hF p v x e z A
  obtain ⟨Γ, hΓi, hΓd, hΓσ, hΓ⟩ := hR p v x e z P A ⟨i₀, hP1⟩ hPi hPσ
  let S := fixed p v hv.ultra
  let xS : Fin X.m → S := fun i => ⟨x i, mem_fixed.2 ⟨hi i, fun σ h => congrFun (hσ σ h) i⟩⟩
  let PS : Fin (X.n + 1) → S := fun i => ⟨P i, mem_fixed.2 ⟨hPi i, fun σ h => congrFun (hPσ σ h) i⟩⟩
  let ΓS : Matrix (Fin (X.n + 1)) (Fin (X.n + 1)) S :=
    Matrix.of fun i j => ⟨Γ i j, mem_fixed.2 ⟨hΓi i j, fun σ h => congrFun (congrFun (hΓσ σ h) i) j⟩⟩
  have hdet : ((ΓS.det : S) : Qbar) = Γ.det := S.subtype.map_det ΓS
  have hu : IsUnit ΓS := by
    obtain ⟨c, hc⟩ := dvd_of_le ΓS.det 1 (by rw [hdet, hΓd]; exact (map_one v).le)
    exact (isUnit_iff_isUnit_det _).2 (IsUnit.of_mul_eq_one c hc)
  obtain ⟨G, hG⟩ := hu
  let γ : Matrix (Fin (X.n + 1)) (Fin (X.n + 1)) S := (G⁻¹).1
  have hγ : IsUnit γ := (G⁻¹).isUnit
  have hγΓ : γ * ΓS = 1 := hG ▸ G.inv_mul
  obtain ⟨x', z', k, hz', hJ, hm⟩ := T.move S (e.comp S.subtype) xS z y PS γ (e.injective.comp Subtype.val_injective) rfl
    ⟨i₀, by rw [show PS i₀ = 1 from Subtype.ext hP1]; exact isUnit_one⟩ hP hγ
  have hz'' : z'.1 = e ∘ fun i => (x' i : Qbar) := hz'
  obtain ⟨u, hu, hg⟩ := hE x (fun i => x' i) e z z' y P (γ.map S.subtype) rfl hz'' hP (hγ.map S.subtype.mapMatrix) hm
  have hx' (σ) (h : IsFrob v p σ) : σ ∘ (fun i => (x' i : Qbar)) = fun i => (x' i : Qbar) := funext fun i => (x' i).2.2 σ h
  refine ⟨fun i => x' i, u, (on_iff X e _).1 (hz'' ▸ z'.2), fun i => (x' i).2.1, hu,
    fun σ h => ⟨hx' σ h, hg σ (hσ σ h) (hx' σ h) (hPσ σ h) (Matrix.ext fun i j => (γ i j).2.2 σ h)⟩, ?_⟩
  have hb' : CanonicalThetaHeightLE (Φ.fr z).Ω b := by rw [Φ.period]; exact hb
  have h1 : γ.map (e.comp S.subtype) * Γ.map e = 1 := by
    have := congrArg (e.comp S.subtype).mapMatrix hγΓ
    rwa [map_mul, map_one] at this
  have h2 := hS _ (Φ.fr z) y (e ∘ P) (Γ.map e) _ b hd Φ.card hy hP hb' h1 hΓ
  obtain ⟨L, f, hf, hL, hw⟩ := hM _ _ _ _ _ y _ hd (hγ.map (e.comp S.subtype).mapMatrix) hm
  have h3 := hB _ e z' k (CS * (b + 1)) hz'' hJ fun a => by
    obtain ⟨a', ha⟩ := exists_rat hf a
    have h4 := hw (rat (Φ.fr z).Ω a')
    rw [rat, hL, ha] at h4
    exact ht_same (SiegelFamily.Lift.same_symm h4) (h2 a')
  have h0 : 0 ≤ b := by
    obtain ⟨_, _, -, -, -, h⟩ := hb
    exact ht_nonneg (h 0 (fun _ => ()) fun _ => 0)
  have h5 := ht_nonneg (h2 0)
  refine h3.trans ((mul_le_mul_of_nonneg_right (le_abs_self CB) (by linarith)).trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self CS) (by linarith : 0 ≤ b + 1)]

end AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
