import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LinearPaths.DiagonalBlocks
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.ArithmeticModules
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Reciprocity.RegularWeight.GaloisCohomology.GreenbergWiles.KummerAtFrobenius
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.SignTwistRealPlace
open FramedDeformation.LinearPaths FramedDeformation.GaloisGroupInclusions

def sgn (u : ℤˣ) : Multiplicative (ZMod 2) := if u = -1 then Multiplicative.ofAdd 1 else 1

theorem sgn_mul (a b : ℤˣ) : sgn (a * b) = sgn a * sgn b := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;> decide

theorem sgn_of_ne {u : ℤˣ} (h : u ≠ -1) : sgn u = 1 := if_neg h

theorem sgn_neg : (Multiplicative.toAdd (sgn (-1))).val = 1 := by decide

def galAdjoinInvolution (M : Fld) (c : G) (hn : ∀ h ∈ Gal M, c * h * c⁻¹ ∈ Gal M) (hcc : c * c = 1) : Subgroup G where
  carrier := {g | g ∈ Gal M ∨ c * g ∈ Gal M}
  mul_mem' := by
    rintro a b (ha | ha) (hb | hb)
    · exact Or.inl (mul_mem ha hb)
    · refine Or.inr ?_
      have e : c * (a * b) = (c * a * c⁻¹) * (c * b) := by group
      rw [e]; exact mul_mem (hn a ha) hb
    · refine Or.inr ?_
      rw [← mul_assoc]; exact mul_mem ha hb
    · refine Or.inl ?_
      have e : a * b = (c * (c * a) * c⁻¹) * (c * b) := by
        calc a * b = (c * c) * (a * b) := by rw [hcc, one_mul]
          _ = _ := by group
      rw [e]; exact mul_mem (hn _ ha) hb
  one_mem' := Or.inl (one_mem _)
  inv_mem' := by
    rintro a (ha | ha)
    · exact Or.inl (inv_mem ha)
    · refine Or.inr ?_
      have e : c * a⁻¹ = c * (c * a)⁻¹ * c⁻¹ := by
        calc c * a⁻¹ = c * a⁻¹ * (c * c)⁻¹ := by rw [hcc, inv_one, mul_one]
          _ = _ := by group
      rw [e]; exact hn _ (inv_mem ha)

theorem mem_galAdjoinInvolution {M : Fld} {c : G} {hn : ∀ h ∈ Gal M, c * h * c⁻¹ ∈ Gal M} {hcc : c * c = 1} {g : G} :
    g ∈ galAdjoinInvolution M c hn hcc ↔ g ∈ Gal M ∨ c * g ∈ Gal M := Iff.rfl

theorem inv_comm {Γ : Type} [Group Γ] (a γ : Γ) (ha : a * a = 1) (hγ : γ * γ = 1)
    (hu : (a * γ⁻¹) ^ 2 = 1) : a * (γ * a⁻¹) = (γ * a⁻¹) * a := by
  have hγi : γ⁻¹ = γ := inv_eq_of_mul_eq_one_right hγ
  have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  rw [hγi, pow_two] at hu
  rw [hai]
  have h1 : a * γ * a = γ⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← hu]; group)
  rw [hγi] at h1
  calc a * (γ * a) = a * γ * a := by group
    _ = γ := h1
    _ = γ * a * a := by rw [mul_assoc, ha, mul_one]

def EmbeddingsAgreeOn (F : Fld) (φ φ' : Qb →+* ℂ) : Prop := ∀ x ∈ F, φ' x = φ x

end FramedDeformation.SignTwistRealPlace
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.SignTwistStep
open FramedDeformation.LinearPaths FramedDeformation.GaloisGroupInclusions FramedDeformation.SignTwistRealPlace

theorem step (hS : Sign) (hC : Cores) (hT : Tower) (hE : FramedDeformation.LpTwSt.ComplexEmbeddingsConjugate) {L M : Fld} {Γ₁ Γ₀ : Type}
    [Group Γ₁] [Group Γ₀] {π : Γ₁ →* Γ₀} {σ : G → Γ₀} {𝓘 : Set Γ₁} {ψ : G → Γ₁}
    (he : Emb 2 L M π σ 𝓘) (hv : ∀ v ∈ π.ker, v ^ 2 = 1) (hc : ∀ v ∈ π.ker, ∀ w ∈ π.ker, v * w = w * v)
    (hψ : IsSmoothHomOn (Gal (kp L)) ψ) (hl : ∀ g ∈ Gal (kp L), π (ψ g) = σ g) (φ : Qb →+* ℂ) :
    ∃ ψ' : G → Γ₁, IsSmoothHomOn (Gal (kp L)) ψ' ∧ (∀ g ∈ Gal (kp L), π (ψ' g) = σ g) ∧
      (∀ φ' c', ConjBy φ' c' → ¬ EmbeddingsAgreeOn (kp L) φ φ' → ψ c' ∈ 𝓘 → ψ' c' ∈ 𝓘) ∧
      ∀ φ' c', ConjBy φ' c' → EmbeddingsAgreeOn (kp L) φ φ' → ψ' c' ∈ 𝓘 := by
  have := he.fin
  have hF := (hT.2.2.2.2.1 L he.fd).1
  obtain ⟨c, hcφ⟩ := hE φ ((starRingEnd ℂ).comp φ)
  have hcb : ConjBy φ c := fun x => (hcφ x).symm
  obtain ⟨hcF, hcc⟩ := conj_sq hT he.fd ⟨φ, hcb⟩
  obtain ⟨γ, hγI, hγπ⟩ := he.inv c ⟨φ, hcb⟩
  have hψc : ψ c * ψ c = 1 := by rw [← hψ.1 c hcF c hcF, hcc, hom_one hψ.1]
  have hν : γ * (ψ c)⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hγπ, hl c hcF, mul_inv_cancel]
  have hu : ψ c * γ⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hγπ, hl c hcF, mul_inv_cancel]
  have hνc : ψ c * (γ * (ψ c)⁻¹) = (γ * (ψ c)⁻¹) * ψ c :=
    inv_comm _ _ hψc (he.sq γ hγI) (hv _ hu)
  have hn : ∀ h ∈ Gal M, c * h * c⁻¹ ∈ Gal M := fun h hh => he.gal.2 c hcF h hh
  have hcg : ∀ g, c * (c * g) = g := fun g => by rw [← mul_assoc, hcc, one_mul]
  have hHF : galAdjoinInvolution M c hn hcc ≤ Gal (kp L) := by
    rintro g (hg | hg)
    · exact gal_le_gal_realSubfield_of_embeddingProblem he hg
    · rw [← hcg g]; exact mul_mem hcF (gal_le_gal_realSubfield_of_embeddingProblem he hg)
  obtain ⟨K, hKf, hFK, hKH⟩ := hT.2.2.2.2.2 (kp L) (galAdjoinInvolution M c hn hcc) M he.fdM hHF
    (fun g hg => Or.inl hg.2) hF
  have hK : ∀ g, g ∈ Gal K ↔ g ∈ Gal M ∨ c * g ∈ Gal M := fun g => by rw [hKH]; exact mem_galAdjoinInvolution
  have hcK : c ∈ Gal K := (hK c).2 (Or.inr (by rw [hcc]; exact one_mem _))
  have hKF : Gal K ≤ Gal (kp L) := by rw [hKH]; exact hHF
  have hcom : ∀ g ∈ Gal K, ψ g * (γ * (ψ c)⁻¹) = (γ * (ψ c)⁻¹) * ψ g := fun g hg => by
    rcases (hK g).1 hg with hg | hg
    · have : ψ g ∈ π.ker := by
        rw [MonoidHom.mem_ker, hl g (gal_le_gal_realSubfield_of_embeddingProblem he hg)]
        exact (he.ker g (gal_le_gal_realSubfield_of_embeddingProblem he hg)).2 hg
      exact hc _ this _ hν
    · have h1 : ψ (c * g) ∈ π.ker := by
        rw [MonoidHom.mem_ker, hl _ (gal_le_gal_realSubfield_of_embeddingProblem he hg)]
        exact (he.ker _ (gal_le_gal_realSubfield_of_embeddingProblem he hg)).2 hg
      have e : ψ g = ψ c * ψ (c * g) := by
        rw [← hψ.1 c hcF _ (gal_le_gal_realSubfield_of_embeddingProblem he hg), hcg]
      rw [e, mul_assoc, hc _ h1 _ hν, ← mul_assoc, hνc, mul_assoc]
  obtain ⟨χ₀, hχ₀, hχs⟩ := hS K φ c hKf hcb hcK
  have hχ : IsSmoothHomOn (Gal K) (fun g => sgn (χ₀ g)) := by
    refine ⟨fun a ha b hb => by simp only [hχ₀.1 a ha b hb, sgn_mul], ?_⟩
    obtain ⟨N, hN, h⟩ := hχ₀.2
    exact ⟨N, hN, fun g hg hgN => by simp only [h g hg hgN]; exact sgn_of_ne (by decide)⟩
  have hKF1 : ∀ φ' c', ConjBy φ' c' → c' ∈ Gal K → ¬ (∀ x ∈ K, φ' x = φ x) → sgn (χ₀ c') = 1 :=
    fun φ' c' h hK' hn' => sgn_of_ne fun e => hn' ((hχs φ' c' h hK').1 e)
  obtain ⟨x, hx, hxψ, -, hcl⟩ := hC 2 (kp L) K Γ₁ π.ker ψ (fun g => sgn (χ₀ g)) (γ * (ψ c)⁻¹)
    he.prime hKf hFK π.normal_ker hv hc hψ hχ hν hcom
  have hlift : ∀ g ∈ Gal (kp L), π (x g * ψ g) = σ g := fun g hg => by
    rw [map_mul, (MonoidHom.mem_ker).1 (hx g hg), one_mul, hl g hg]
  refine ⟨fun g => x g * ψ g, hxψ, hlift, ?_, ?_⟩
  · intro φ' c' h hns hψ'
    obtain ⟨hcF', hcc'⟩ := conj_sq hT he.fd ⟨φ', h⟩
    obtain ⟨w, -, e⟩ := (hcl c' hcF' hcc').1 fun t ht h2 => hKF1 (cmp φ' t) _ (conjBy_conj h t) h2
      fun hall => hns fun y hy => by
        have := hall y (hFK hy)
        rwa [cmp_apply, (gal_iff _ t).1 ht y hy] at this
    show x c' * ψ c' ∈ 𝓘
    rw [e]; exact he.cj _ hψ' w
  · have hc0 : x c * ψ c ∈ 𝓘 := by
      obtain ⟨w, -, e⟩ := (hcl c hcF hcc).2 hcK fun t ht htK h2 =>
        hKF1 (cmp φ t) _ (conjBy_conj hcb t) h2 fun hall =>
          htK ((gal_iff K t).2 fun y hy => φ.injective (hall y hy))
      have hχc : sgn (χ₀ c) = sgn (-1) := by rw [(hχs φ c hcb hcK).2 fun _ _ => rfl]
      rw [e]
      simp only [hχc, sgn_neg, pow_one, inv_mul_cancel_right]
      exact he.cj _ hγI w
    intro φ' c' h hs
    obtain ⟨t, ht⟩ := hE φ φ'
    have htF : t ∈ Gal (kp L) :=
      (gal_iff _ t).2 fun y hy => φ.injective ((ht y).symm.trans (hs y hy))
    have hc' : c' = t⁻¹ * c * t := by
      ext y
      have e1 : t (c' y) = c (t y) := φ.injective (by rw [← ht, h y, ht, hcb])
      simp only [AlgEquiv.mul_apply, ← e1]
      exact (t.symm_apply_apply _).symm
    show x c' * ψ c' ∈ 𝓘
    have e := hom_conj hxψ.1 htF hcF
    rw [hc', e]
    have := he.cj _ hc0 (x t * ψ t)⁻¹
    rwa [inv_inv] at this

end FramedDeformation.SignTwistStep
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.SignTwistInduction
open FramedDeformation.LinearPaths FramedDeformation.GaloisGroupInclusions FramedDeformation.SignTwistRealPlace

theorem signTw_of (hS : Sign) (hC : Cores) (hT : Tower) (hE : FramedDeformation.LpTwSt.ComplexEmbeddingsConjugate) : FramedDeformation.LpTwSt.SignTw := by
  intro L M Γ₁ Γ₀ _ _ π σ 𝓘 ψ he hv hc hψ hl
  have hF := (hT.2.2.2.2.1 L he.fd).1
  have : NumberField (kp L) := { to_charZero := inferInstance, to_finiteDimensional := hF }
  let res : (Qb →+* ℂ) → (kp L →+* ℂ) := fun φ => φ.comp (algebraMap (kp L) Qb)
  have key : ∀ S : Finset (kp L →+* ℂ), ∃ ψ' : G → Γ₁, IsSmoothHomOn (Gal (kp L)) ψ' ∧
      (∀ g ∈ Gal (kp L), π (ψ' g) = σ g) ∧ ∀ φ c, ConjBy φ c → res φ ∈ S → ψ' c ∈ 𝓘 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨ψ, hψ, hl, fun _ _ _ h => by simp at h⟩
    | insert s S _ ih =>
      obtain ⟨ψ₁, h1, h2, h3⟩ := ih
      by_cases hex : ∃ φ, res φ = s
      · obtain ⟨φ, rfl⟩ := hex
        obtain ⟨ψ', h1', h2', hold, hnew⟩ := FramedDeformation.SignTwistStep.step hS hC hT hE he hv hc h1 h2 φ
        refine ⟨ψ', h1', h2', fun φ' c' h hm => ?_⟩
        by_cases hsp : EmbeddingsAgreeOn (kp L) φ φ'
        · exact hnew φ' c' h hsp
        · rcases Finset.mem_insert.1 hm with e | e
          · exact absurd (fun x hx => RingHom.congr_fun e ⟨x, hx⟩) hsp
          · exact hold φ' c' h hsp (h3 φ' c' h e)
      · refine ⟨ψ₁, h1, h2, fun φ' c' h hm => ?_⟩
        rcases Finset.mem_insert.1 hm with e | e
        · exact absurd ⟨φ', e⟩ hex
        · exact h3 φ' c' h e
  obtain ⟨ψ', h1, h2, h3⟩ := key Finset.univ
  exact ⟨ψ', h1, h2, fun c ⟨φ, hφ⟩ => h3 φ c hφ (Finset.mem_univ _)⟩

end FramedDeformation.SignTwistInduction
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.TwistSurjectivity
open FramedDeformation.LinearPaths FramedDeformation.GaloisGroupInclusions

def imK {Γ₁ Γ₀ : Type} [Group Γ₁] [Group Γ₀] (π : Γ₁ →* Γ₀) (H : Subgroup G) (f : G → Γ₁)
    (hf : IsHom H f) : Subgroup Γ₁ where
  carrier := {v | v ∈ π.ker ∧ ∃ g ∈ H, f g = v}
  mul_mem' := by
    rintro a b ⟨ha, g, hg, rfl⟩ ⟨hb, h, hh, rfl⟩
    exact ⟨mul_mem ha hb, g * h, mul_mem hg hh, hf g hg h hh⟩
  one_mem' := ⟨one_mem _, 1, one_mem _, hom_one hf⟩
  inv_mem' := by
    rintro a ⟨ha, g, hg, rfl⟩
    exact ⟨inv_mem ha, g⁻¹, inv_mem hg, hom_inv hf hg⟩

theorem onto_of {Γ₁ Γ₀ : Type} [Group Γ₁] [Group Γ₀] (π : Γ₁ →* Γ₀) (σ : G → Γ₀) (H : Subgroup G)
    (f : G → Γ₁) (hf : IsHom H f) (hl : ∀ g ∈ H, π (f g) = σ g) (ho : ∀ γ, ∃ g ∈ H, σ g = γ)
    (hc : ∀ v ∈ π.ker, ∀ w ∈ π.ker, v * w = w * v)
    (hmin : ∀ W : Subgroup Γ₁, W.Normal → W ≤ π.ker → W = ⊥ ∨ W = π.ker)
    (g₀ : G) (hg₀ : g₀ ∈ H) (hk : f g₀ ∈ π.ker) (hne : f g₀ ≠ 1) : ∀ γ, ∃ g ∈ H, f g = γ := by
  have hn : (imK π H f hf).Normal := by
    refine ⟨fun n hn δ => ?_⟩
    obtain ⟨hnk, h, hh, rfl⟩ := hn
    obtain ⟨g, hg, hσ⟩ := ho (π δ)
    have hv : (f g)⁻¹ * δ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hl g hg, hσ, inv_mul_cancel]
    have e : δ * f h * δ⁻¹ = f g * f h * (f g)⁻¹ := by
      have := hc _ hv _ hnk
      calc δ * f h * δ⁻¹ = f g * (((f g)⁻¹ * δ) * f h) * δ⁻¹ := by group
        _ = f g * (f h * ((f g)⁻¹ * δ)) * δ⁻¹ := by rw [this]
        _ = f g * f h * (f g)⁻¹ := by group
    rw [e]
    refine ⟨π.normal_ker.conj_mem _ hnk _, g * h * g⁻¹, mul_mem (mul_mem hg hh) (inv_mem hg), ?_⟩
    rw [hf _ (mul_mem hg hh) _ (inv_mem hg), hf _ hg _ hh, hom_inv hf hg]
  have hW : imK π H f hf = π.ker := by
    rcases hmin _ hn (fun v hv => hv.1) with h | h
    · exfalso
      have : f g₀ ∈ imK π H f hf := ⟨hk, g₀, hg₀, rfl⟩
      rw [h, Subgroup.mem_bot] at this
      exact hne this
    · exact h
  intro γ
  obtain ⟨g, hg, hσ⟩ := ho (π γ)
  have hv : (f g)⁻¹ * γ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hl g hg, hσ, inv_mul_cancel]
  rw [← hW] at hv
  obtain ⟨-, h, hh, e⟩ := hv
  refine ⟨g * h, mul_mem hg hh, ?_⟩
  rw [hf g hg h hh, e]; group

theorem pow_ne_one {Γ : Type} [Group Γ] {p : ℕ} (hp : p.Prime) {ν : Γ} (h1 : ν ^ p = 1) (hν : ν ≠ 1)
    (a : ZMod p) (ha : a ≠ 0) : ν ^ a.val ≠ 1 := by
  have := Fact.mk hp
  intro h
  have ho : orderOf ν = p :=
    (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one h1)).resolve_left
      fun e => hν (orderOf_eq_one_iff.1 e)
  have hd := orderOf_dvd_of_pow_eq_one h
  rw [ho] at hd
  have hz : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt a)
  exact ha ((ZMod.val_eq_zero a).1 hz)

theorem twOnto_of (hR : ExistsSeparatingCharacter) (hC : Cores) (hT : Tower) : TwOnto := by
  intro p L M Γ₁ Γ₀ _ _ π σ 𝓘 ψ he hv hc hmin hψ hl hI
  have := he.fin
  by_cases hV : ∃ ν ∈ π.ker, ν ≠ 1
  · obtain ⟨ν, hν, hν1⟩ := hV
    obtain ⟨N, hN, hψN⟩ := hψ.2
    obtain ⟨χ, τ, hχ, hτM, hτN, hχτ, hconj⟩ := hR p (kp L) M N he.prime he.fdM he.gal
      ((cyc_le p (4 * p) ⟨4, by ring⟩).trans he.mu) hN
    have hcom : ∀ g ∈ Gal M, ψ g * ν = ν * ψ g := fun g hg => by
      have : ψ g ∈ π.ker := by
        rw [MonoidHom.mem_ker, hl g (gal_le_gal_realSubfield_of_embeddingProblem he hg)]
        exact (he.ker g (gal_le_gal_realSubfield_of_embeddingProblem he hg)).2 hg
      exact hc _ this _ hν
    obtain ⟨x, hx, hxψ, hxc, hcl⟩ := hC p (kp L) M Γ₁ π.ker ψ χ ν he.prime he.fdM (kp_le_of_emb he)
      π.normal_ker hv hc hψ hχ hν hcom
    have hlift : ∀ g ∈ Gal (kp L), π (x g * ψ g) = σ g := fun g hg => by
      rw [map_mul, (MonoidHom.mem_ker).1 (hx g hg), one_mul, hl g hg]
    have h4 : AutomorphyLiftingStatement.cyc 4 ≤ M := (cyc_le 4 (4 * p) ⟨p, rfl⟩).trans he.mu
    refine ⟨fun g => x g * ψ g, hxψ, hlift, fun c hc' => ?_, ?_⟩
    · obtain ⟨hcF, hcc⟩ := conj_sq hT he.fd hc'
      obtain ⟨φ, hφ⟩ := hc'
      obtain ⟨w, -, e⟩ := (hcl c hcF hcc).1 fun t _ h => absurd h (not_gal_of_conj (conjBy_conj hφ t) h4)
      show x c * ψ c ∈ 𝓘
      rw [e]
      exact he.cj _ (hI c ⟨φ, hφ⟩) w
    · have hτF := gal_le_gal_realSubfield_of_embeddingProblem he hτM
      have hk : (Multiplicative.toAdd (χ τ)) ≠ 0 := fun h => hχτ (by
        rw [← ofAdd_toAdd (χ τ), h, ofAdd_zero])
      have hxτ : x τ = ν ^ (Multiplicative.toAdd (χ τ)).val := hxc τ hτM
        (fun t ht => by simpa using he.gal.2 t⁻¹ (inv_mem ht) τ hτM) hconj
      have hfτ : x τ * ψ τ = ν ^ (Multiplicative.toAdd (χ τ)).val := by
        rw [hψN τ hτF hτN, mul_one, hxτ]
      refine onto_of π σ (Gal (kp L)) (fun g => x g * ψ g) hxψ.1 hlift he.onto hc hmin τ hτF ?_ ?_
      · show x τ * ψ τ ∈ π.ker
        rw [hfτ]; exact pow_mem hν _
      · show x τ * ψ τ ≠ 1
        rw [hfτ]; exact pow_ne_one he.prime (hv ν hν) hν1 _ hk
  · push Not at hV
    refine ⟨ψ, hψ, hl, hI, fun γ => ?_⟩
    obtain ⟨g, hg, hσ⟩ := he.onto (π γ)
    refine ⟨g, hg, ?_⟩
    have : (ψ g)⁻¹ * γ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hl g hg, hσ, inv_mul_cancel]
    have e := hV _ this
    calc ψ g = ψ g * ((ψ g)⁻¹ * γ) := by rw [e, mul_one]
      _ = γ := by group

end FramedDeformation.TwistSurjectivity
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

theorem FramedDeformation.LpTwSt.signTw_holds (hS : FramedDeformation.LinearPaths.Sign) (hC : FramedDeformation.LinearPaths.Cores) (hT : FramedDeformation.LinearPaths.Tower)
    (hE : FramedDeformation.LpTwSt.ComplexEmbeddingsConjugate) : FramedDeformation.LpTwSt.SignTw :=
  FramedDeformation.SignTwistInduction.signTw_of hS hC hT hE

theorem FramedDeformation.LinearPaths.twOnto_holds (hR : FramedDeformation.LinearPaths.ExistsSeparatingCharacter) (hC : FramedDeformation.LinearPaths.Cores) (hT : FramedDeformation.LinearPaths.Tower) : FramedDeformation.LinearPaths.TwOnto :=
  FramedDeformation.TwistSurjectivity.twOnto_of hR hC hT

end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.LpHiA

lemma pow_mod_eq {M : Type} [Monoid M] {γ : M} {d : ℕ} (hd : γ ^ d = 1) (m : ℕ) :
    γ ^ (m % d) = γ ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m d]
  rw [pow_add, pow_mul, hd, one_pow, mul_one]

lemma pow_val_add {M : Type} [Monoid M] {γ : M} {d : ℕ} [NeZero d] (hd : γ ^ d = 1)
    (a b : ZMod d) : γ ^ (a + b).val = γ ^ a.val * γ ^ b.val := by
  rw [ZMod.val_add, pow_mod_eq hd, pow_add]

lemma hom_one {M : Type} [Group M] {H : Subgroup G} {f : G → M} (hf : IsHom H f) : f 1 = 1 := by
  have := hf 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)

lemma hom_pow {M : Type} [Group M] {H : Subgroup G} {f : G → M} (hf : IsHom H f) {x : G}
    (hx : x ∈ H) : ∀ n : ℕ, f (x ^ n) = f x ^ n
  | 0 => by simp [hom_one hf]
  | n + 1 => by rw [pow_succ, hf _ (pow_mem hx n) _ hx, hom_pow hf hx n, pow_succ]

lemma hom_decomp {M : Type} [Group M] {K : Fld} {P : Ideal Zb} {N : Fld} {f : G → M}
    (hf : IsHom (loc K P) f) (hI : ∀ g ∈ Ine P ⊓ Gal K, f g = 1)
    (hN : ∀ g ∈ loc K P, g ∈ Gal N → f g = 1) {φ σ u : G} (hφ : φ ∈ loc K P)
    (hσ : σ ∈ Ine P ⊓ Gal K) (hu : u ∈ loc K P) (huN : u ∈ Gal N) (a : ℕ) :
    f (σ * φ ^ a * u) = f φ ^ a := by
  have hσl : σ ∈ loc K P := LocalLiftingRing.B.mem_loc_of_mem_inertia hσ
  rw [hf _ (mul_mem hσl (pow_mem hφ a)) _ hu, hf _ hσl _ (pow_mem hφ a), hI σ hσ,
    hN u hu huN, hom_pow hf hφ a, one_mul, mul_one]

theorem locLift : FramedDeformation.LinearPaths.LocLift := by
  intro K P Γ' Γ _ _ _ π ψ hK hP hπ hψ hIne
  have := CharactersWithLocalConditions.nf K
  have := hP
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob K P
  obtain ⟨γ, hγ⟩ := hπ (ψ φ)
  have hd : 0 < orderOf γ := orderOf_pos γ
  obtain ⟨ξ, hξh, hξs, hξφ, hξI⟩ := (LocalLiftingRing.unr K P φ hK hP hφ).2 (orderOf γ) hd
  have hγd : γ ^ orderOf γ = 1 := pow_orderOf_eq_one γ
  have : NeZero (orderOf γ) := ⟨hd.ne'⟩
  refine ⟨fun g => γ ^ (Multiplicative.toAdd (ξ g)).val, ⟨?_, ?_⟩, ?_⟩
  · intro a ha b hb
    simp only
    rw [hξh a ha b hb, toAdd_mul, pow_val_add hγd]
  · obtain ⟨N, hN, hN'⟩ := hξs
    refine ⟨N, hN, fun g hg hgN => ?_⟩
    simp only [hN' g hg hgN, toAdd_one, ZMod.val_zero, pow_zero]
  · intro g hg
    obtain ⟨N₁, hN₁, hψN⟩ := hψ.2
    obtain ⟨N₂, hN₂, hξN⟩ := hξs
    obtain ⟨a, σ, u, hσ, hu, huN, rfl⟩ :=
      LocalLiftingRing.B.exists_eq_inertia_mul_pow_mul hK hP hφ (N₁ ⊔ N₂) (AutomorphyLiftingStatement.fd_sup hN₁ hN₂) g hg
    have hφl := LocalLiftingRing.B.frob_loc hK hP hφ
    have e1 := hom_decomp hψ.1 hIne (fun g hg h => hψN g hg (Gal_sup_le_left h)) hφl hσ hu huN a
    have e2 := hom_decomp hξh hξI (fun g hg h => hξN g hg (Gal_sup_le_right h)) hφl hσ hu huN a
    simp only
    rw [e1, e2, hξφ, ← ofAdd_nsmul, toAdd_ofAdd, nsmul_one, ZMod.val_natCast, pow_mod_eq hγd,
      map_pow, hγ]

end FramedDeformation.LpHiA
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.LpHiB
variable (N : Fld)

def res (g : G) : N →ₐ[ℚ] Qb := (g : Qb →ₐ[ℚ] Qb).comp N.val

lemma res_mul (g x : G) : res N (g * x) = (g : Qb →ₐ[ℚ] Qb).comp (res N x) := by
  ext z; rfl

lemma res_apply (g : G) (z : N) : res N g z = g z := rfl

lemma mem_gal_of_res {x y : G} (h : res N x = res N y) : x⁻¹ * y ∈ Gal N := by
  show x⁻¹ * y ∈ N.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  have e : x z = y z := DFunLike.congr_fun h ⟨z, hz⟩
  rw [AlgEquiv.mul_apply, ← e, ← AlgEquiv.mul_apply, inv_mul_cancel]
  rfl

theorem smoothHilbert90₂ : FramedDeformation.LinearPaths.SmoothHilbert90 := by
  intro H β hβ0 hβc hβs
  obtain ⟨N, hN, hN1⟩ := hβs
  have key : ∀ x ∈ H, ∀ y ∈ H, res N x = res N y → β x = β y := by
    intro x hx y hy h
    have hm := mem_gal_of_res N h
    have hxy : x⁻¹ * y ∈ H := H.mul_mem (H.inv_mem hx) hy
    have e := hβc x hx _ hxy
    rw [hN1 _ hxy hm, map_one, mul_one, mul_inv_cancel_left] at e
    exact e.symm
  let S : Set (N →ₐ[ℚ] Qb) := {s | ∃ g ∈ H, res N g = s}
  have hfin : S.Finite := Set.toFinite S
  let T := hfin.toFinset
  let rep : (N →ₐ[ℚ] Qb) → G := fun s => if h : ∃ g ∈ H, res N g = s then h.choose else 1
  have hrep : ∀ s ∈ T, rep s ∈ H ∧ res N (rep s) = s := by
    intro s hs
    have h : ∃ g ∈ H, res N g = s := hfin.mem_toFinset.1 hs
    simp only [rep, dif_pos h]
    exact h.choose_spec
  have hresT : ∀ g ∈ H, res N g ∈ T := fun g hg => hfin.mem_toFinset.2 ⟨g, hg, rfl⟩
  let F : N → Qb := fun y => ∑ s ∈ T, β (rep s) * s y
  obtain ⟨y, hy⟩ : ∃ y, F y ≠ 0 := by
    by_contra hc
    simp only [not_exists, ne_eq, not_not] at hc
    have li := LinearIndependent.comp (linearIndependent_monoidHom N Qb)
        (fun f : N →ₐ[ℚ] Qb => (f : N →* Qb))
        (fun x y h => by ext z; exact DFunLike.congr_fun h z)
    have h0 := linearIndependent_iff'.1 li T (fun s => β (rep s)) (by
      funext z; simpa [Finset.sum_apply] using hc z)
    have h1 := hrep _ (hresT 1 H.one_mem)
    exact hβ0 _ h1.1 (h0 _ (hresT 1 H.one_mem))
  have hF : ∀ g ∈ H, g (F y) = (β g)⁻¹ * F y := by
    intro g hg
    simp only [F, map_sum, map_mul, Finset.mul_sum]
    refine Finset.sum_bij (fun s _ => res N (g * rep s)) ?_ ?_ ?_ ?_
    · intro s hs
      exact hresT _ (H.mul_mem hg (hrep s hs).1)
    · intro s hs t ht h
      rw [res_mul, res_mul, (hrep s hs).2, (hrep t ht).2] at h
      ext z
      exact g.injective (DFunLike.congr_fun h z)
    · intro t ht
      have hm0 := H.mul_mem (H.inv_mem hg) (hrep t ht).1
      refine ⟨res N (g⁻¹ * rep t), hresT _ hm0, ?_⟩
      have hm := hrep _ (hresT _ hm0)
      rw [res_mul, hm.2, res_mul, (hrep t ht).2]
      ext z
      show g (g⁻¹ (t z)) = t z
      rw [← AlgEquiv.mul_apply, mul_inv_cancel]
      rfl
    · intro s hs
      have hs' := hrep s hs
      have hm := H.mul_mem hg hs'.1
      have h2 := hrep _ (hresT _ hm)
      rw [key _ h2.1 _ hm h2.2, hβc g hg _ hs'.1]
      have e : res N (g * rep s) y = g (s y) := by
        rw [← DFunLike.congr_fun hs'.2 y]; rfl
      rw [e, mul_assoc (β g), inv_mul_cancel_left₀ (hβ0 g hg)]
  refine ⟨(F y)⁻¹, inv_ne_zero hy, fun g hg => ?_⟩
  rw [map_inv₀, hF g hg, mul_inv, inv_inv]

end FramedDeformation.LpHiB
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation NumberField

noncomputable section
namespace FramedDeformation.LpHiC

lemma fix_of_mem {K : Fld} {g : G} (hg : g ∈ Gal K) (x : K) : g (x : Qb) = x :=
  (IntermediateField.mem_fixingSubgroup_iff K g).1 hg x x.2

lemma real_of_conj {K : Fld} {φ : Qb →+* ℂ} {c : G} (hc : FramedDeformation.LinearPaths.ConjBy φ c) (hcK : c ∈ Gal K) :
    ComplexEmbedding.IsReal (φ.comp (algebraMap K Qb)) := by
  rw [ComplexEmbedding.isReal_iff]
  ext x
  rw [ComplexEmbedding.conjugate_coe_eq]
  change (starRingEnd ℂ) (φ (x : Qb)) = φ (x : Qb)
  rw [← hc, fix_of_mem hcK x]

def sgnChi (β : Qb) (g : G) : ℤˣ := if g β = β then 1 else -1

lemma chi_hom {K : Fld} {β : Qb} (hβ : β ≠ 0) (hK : ∀ g ∈ Gal K, g (β ^ 2) = β ^ 2) :
    IsHom (Gal K) (sgnChi β) := by
  intro g hg g' hg'
  have ne : -β ≠ β := fun e => hβ (by linear_combination -e / 2)
  have h1 := PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas.pm (hK g hg)
  have h2 := PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas.pm (hK g' hg')
  simp only [sgnChi, AlgEquiv.mul_apply]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2, map_neg, ne]

lemma smooth_signCharacter {H : Subgroup G} (β : Qb) : Sm H (sgnChi β) := by
  have hi : IsIntegral ℚ β := Algebra.IsIntegral.isIntegral β
  refine ⟨IntermediateField.adjoin ℚ {β}, IntermediateField.adjoin.finiteDimensional hi,
    fun g _ hg => ?_⟩
  have : g β = β := (IntermediateField.mem_fixingSubgroup_iff _ g).1 hg β
    (IntermediateField.subset_adjoin ℚ {β} (Set.mem_singleton β))
  simp [sgnChi, this]

theorem sign : FramedDeformation.LinearPaths.Sign := by
  intro K φ c hK hc hcK
  haveI := CharactersWithLocalConditions.nf K
  set φK := φ.comp (algebraMap K Qb) with hφK
  have hre := real_of_conj hc hcK
  let W₀ : {w : InfinitePlace K // w.IsReal} :=
    ⟨InfinitePlace.mk φK, InfinitePlace.isReal_mk_iff.2 hre⟩
  obtain ⟨u, hu1, hu2⟩ := PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas.exists_unit_neg_at_one_real_place W₀
  let s : {w : InfinitePlace K // w.IsReal} → ℝ := fun W => InfinitePlace.embedding_of_isReal W.2 (u : K)
  obtain ⟨β, hβ2⟩ := IsAlgClosed.exists_pow_nat_eq ((u : K) : Qb) two_pos
  have hβ : β ≠ 0 := by
    rintro rfl
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hβ2
    exact u.ne_zero (Subtype.ext hβ2.symm)
  have hfix : ∀ g ∈ Gal K, g (β ^ 2) = β ^ 2 := fun g hg => by rw [hβ2, fix_of_mem hg]
  refine ⟨sgnChi β, ⟨chi_hom hβ hfix, smooth_signCharacter β⟩, fun φ' c' hc' hc'K => ?_⟩
  set ψ := φ'.comp (algebraMap K Qb) with hψdef
  have hψ := real_of_conj hc' hc'K
  have hw : (InfinitePlace.mk ψ).IsReal := InfinitePlace.isReal_mk_iff.2 hψ
  let W : {w : InfinitePlace K // w.IsReal} := ⟨InfinitePlace.mk ψ, hw⟩
  have hs : ((s W : ℝ) : ℂ) = φ' β ^ 2 := by
    rw [← map_pow, hβ2]
    change ((InfinitePlace.embedding_of_isReal hw (u : K) : ℝ) : ℂ) = ψ (u : K)
    rw [InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_mk_eq_of_isReal hψ]
  have hz : φ' β ≠ 0 := (map_ne_zero φ').2 hβ
  have hsq := PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas.sq_real hz hs.symm
  have hfx : c' β = β ↔ (starRingEnd ℂ) (φ' β) = φ' β := by
    constructor
    · intro e; rw [← hc', e]
    · intro e; apply φ'.injective; rw [hc', e]
  have hchi : sgnChi β c' = -1 ↔ ¬ 0 < s W := by
    rw [← hsq, ← hfx]
    by_cases e : c' β = β <;> simp [sgnChi, e]
  rw [hchi]
  constructor
  · intro hn
    have hWW : W = W₀ := by
      by_contra hne
      exact hn (hu2 W hne)
    have hm : InfinitePlace.mk ψ = InfinitePlace.mk φK := congrArg Subtype.val hWW
    rcases InfinitePlace.mk_eq_iff.1 hm with e | e
    · intro x hx
      exact DFunLike.congr_fun e ⟨x, hx⟩
    · rw [ComplexEmbedding.isReal_iff.1 hψ] at e
      intro x hx
      exact DFunLike.congr_fun e ⟨x, hx⟩
  · intro hall
    have e : ψ = φK := by
      ext x
      exact hall x x.2
    have hWW : W = W₀ := Subtype.ext (by simp only [W, W₀, e])
    rw [hWW]
    exact not_lt.2 hu1.le

end FramedDeformation.LpHiC
end
end
section

open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.LpHiSt

def Place : Prop := ∀ (p : ℕ) (M N : Fld), p.Prime → FiniteDimensional ℚ M → FiniteDimensional ℚ N →
  ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∉ P ∧ Dec P ≤ Gal M ⊓ Gal N
def UniformiserUnitAtConjugates : Prop := ∀ (M : Fld) (P : Ideal Zb), FiniteDimensional ℚ M → P.IsMaximal → Dec P ≤ Gal M →
  ∃ a : 𝓞 M, a ∈ P.under (𝓞 M) ∧ a ∉ (P.under (𝓞 M)) ^ 2 ∧
    ∀ t : G, t ∉ Gal M → algebraMap (𝓞 M) Zb a ∉ t • P
def Ram : Prop := ∀ (p : ℕ) (M : Fld) (P : Ideal Zb) (a : 𝓞 M) (α : Qb), p.Prime →
  FiniteDimensional ℚ M → P.IsMaximal → a ∈ P.under (𝓞 M) → a ∉ (P.under (𝓞 M)) ^ 2 →
  α ^ p = ((a : M) : Qb) → ∃ τ ∈ Ine P ⊓ Gal M, τ α ≠ α
def Chi : Prop := ∀ (p : ℕ) (M : Fld) (α : Qb), p.Prime → AutomorphyLiftingStatement.cyc p ≤ M → α ≠ 0 →
  (∀ g ∈ Gal M, g (α ^ p) = α ^ p) → ∃ χ : G → Multiplicative (ZMod p),
    FramedDeformation.LinearPaths.IsSmoothHomOn (Gal M) χ ∧ ∀ g ∈ Gal M, (χ g = 1 ↔ g α = α)

theorem existsSeparatingCharacter_of (hPl : Place) (hE : UniformiserUnitAtConjugates) (hR : Ram) (hC : Chi) : FramedDeformation.LinearPaths.ExistsSeparatingCharacter := by
  intro p F M N hp hM hGal hcyc hN
  obtain ⟨P, hPm, hpP, hDec⟩ := hPl p M N hp hM hN
  obtain ⟨a, ha1, ha2, ha3⟩ := hE M P hM hPm (fun g hg => (hDec hg).1)
  have ha0 : a ≠ 0 := by rintro rfl; exact ha2 (Ideal.zero_mem _)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq ((a : M) : Qb) hp.pos
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero] at hα
    apply ha0
    have h1 : ((a : M) : Qb) = 0 := hα.symm
    have h2 : (a : M) = 0 := by exact_mod_cast h1
    exact_mod_cast h2
  have hfix : ∀ g ∈ Gal M, g (α ^ p) = α ^ p := fun g hg => by
    rw [hα]; exact (mem_Gal.1 hg) _ (a : M).2
  obtain ⟨χ, hχ, hχ1⟩ := hC p M α hp hcyc hα0 hfix
  obtain ⟨τ, ⟨hτI, hτM⟩, hτα⟩ := hR p M P a α hp hM hPm ha1 ha2 hα
  refine ⟨χ, τ, hχ, hτM, (hDec (Ine_le_Dec P hτI)).2, fun h => hτα ((hχ1 τ hτM).1 h),
    fun t ht htM => ?_⟩
  have hgM : t⁻¹ * τ * t ∈ Gal M := by
    have := hGal.2 t⁻¹ (inv_mem ht) τ hτM
    rwa [inv_inv] at this
  have hgI : t⁻¹ * τ * t ∈ Ine (t⁻¹ • P) := by
    rw [mem_Ine_smul, inv_inv]
    simpa [mul_assoc] using hτI
  refine (hχ1 _ hgM).2 ?_
  have hai : IsIntegral ℤ (α ^ p) := by
    rw [hα]; exact (NumberField.RingOfIntegers.isIntegral_coe a).map (IntermediateField.val M).toRingHom.toIntAlgHom
  let y : Zb := ⟨α, IsIntegral.of_pow hp.pos hai⟩
  have hyp : y ^ p = algebraMap (𝓞 M) Zb a := Subtype.ext (by simp only [y]; exact hα)
  haveI : (t⁻¹ • P).IsPrime := (WeilDeligneTheory.smul_max hPm t⁻¹).isPrime
  have hr : (p : Zb) ∉ t⁻¹ • P := by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
    have e : t • (p : Zb) = p := map_natCast (MulSemiringAction.toRingHom G Zb t) p
    rw [e]; exact hpP
  have hy : y ∉ t⁻¹ • P := by
    intro h
    have := Ideal.pow_mem_of_mem _ h p hp.pos
    rw [hyp] at this
    exact ha3 t⁻¹ (fun h' => htM (by simpa using inv_mem h')) this
  have hfixy : (t⁻¹ * τ * t) • (algebraMap (𝓞 M) Zb a) = algebraMap (𝓞 M) Zb a :=
    NumberField.RingOfIntegers.ext (by rw [coe_smul]; exact (mem_Gal.1 hgM) ((a : M) : Qb) (a : M).2)
  have h1 : ((t⁻¹ * τ * t) • y) ^ p = y ^ p := by
    rw [← smul_pow', hyp, hfixy]
  have := kummer_eq hr hy h1 (mem_Ine.1 hgI y)
  exact (coe_smul _ _).symm.trans (congrArg Subtype.val this)

end FramedDeformation.LpHiSt
end
end
section

open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.LpHiE

theorem uniformiser : FramedDeformation.LpHiSt.UniformiserUnitAtConjugates := by
  intro M P hM hP hDec
  haveI := CharactersWithLocalConditions.nf M
  haveI := hP
  have nfld : ¬ IsField (𝓞 M) := NumberField.RingOfIntegers.not_isField M
  have hne : ∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q ≠ ⊥ := fun Q hQ =>
    Ring.ne_bot_of_isMaximal_of_not_isField hQ nfld
  have hwmax : (P.under (𝓞 M)).IsMaximal := CharactersWithLocalConditions.under_max M P
  have hother : ∀ t : G, t ∉ Gal M → (t • P).under (𝓞 M) ≠ P.under (𝓞 M) := by
    intro t ht h
    haveI : (t • P).IsPrime := (WeilDeligneTheory.smul_max hP t).isPrime
    obtain ⟨m, hm, e⟩ := CharactersWithLocalConditions.trans_primes M P (t • P) h.symm
    apply ht
    have hd : m⁻¹ * t ∈ Dec P := by
      show (m⁻¹ * t) • P = P
      rw [mul_smul, e, inv_smul_smul]
    have := mul_mem hm (hDec hd)
    rwa [mul_inv_cancel_left] at this
  have hmaxT : ∀ t : G, ((t • P).under (𝓞 M)).IsMaximal := fun t => by
    haveI : (t • P).IsMaximal := WeilDeligneTheory.smul_max hP t
    exact CharactersWithLocalConditions.under_max M (t • P)
  have hT : {Q : Ideal (𝓞 M) | ∃ t : G, Q = (t • P).under (𝓞 M)}.Finite := by
    refine (Algebra.QuasiFinite.finite_primesOver (P.under ℤ) (S := 𝓞 M)).subset ?_
    rintro Q ⟨t, rfl⟩
    refine ⟨(hmaxT t).isPrime, ⟨?_⟩⟩
    rw [Ideal.under_under]
    ext n
    simp [Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  set s := hT.toFinset with hs
  have hws : P.under (𝓞 M) ∈ s := hT.mem_toFinset.2 ⟨1, by rw [one_smul]⟩
  have hlt : P.under (𝓞 M) ^ 2 < P.under (𝓞 M) := by
    have := Ideal.pow_succ_lt_pow (hne _ hwmax) 1
    rwa [pow_one] at this
  obtain ⟨π, hπ1, hπ2⟩ := SetLike.exists_of_lt hlt
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := s) id
    (fun Q => if Q = P.under (𝓞 M) then 2 else 1)
    (fun Q hQ => by
      obtain ⟨t, rfl⟩ := hT.mem_toFinset.1 hQ
      exact Ideal.prime_of_isPrime (hne _ (hmaxT t)) (hmaxT t).isPrime)
    (fun Q _ R _ h => h) (fun Q => if Q.1 = P.under (𝓞 M) then π else 1)
  have hyw := hy _ hws
  simp only [id, if_true] at hyw
  refine ⟨y, ?_, ?_, fun t ht h => ?_⟩
  · have : y = (y - π) + π := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.pow_le_self two_ne_zero hyw) hπ1
  · intro h
    apply hπ2
    have : π = y - (y - π) := by ring
    rw [this]
    exact Ideal.sub_mem _ h hyw
  · have hQs : (t • P).under (𝓞 M) ∈ s := hT.mem_toFinset.2 ⟨t, rfl⟩
    have hyQ := hy _ hQs
    simp only [id, if_neg (hother t ht), pow_one] at hyQ
    have hmem : y ∈ (t • P).under (𝓞 M) := h
    have : (1 : 𝓞 M) ∈ (t • P).under (𝓞 M) := by
      have e : (1 : 𝓞 M) = y - (y - 1) := by ring
      rw [e]; exact Ideal.sub_mem _ hmem hyQ
    exact (hmaxT t).ne_top ((Ideal.eq_top_iff_one _).2 this)

end FramedDeformation.LpHiE
end
end
section

open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.LpHiR

lemma gen_eq {R : Type} [CommRing R] [IsDedekindDomain R] {w : Ideal R} (hw : w.IsMaximal)
    (hw0 : w ≠ ⊥) {a : R} (ha1 : a ∈ w) (ha2 : a ∉ w ^ 2) : w = Ideal.span {a} ⊔ w ^ 2 := by
  have hprime : Prime w := Ideal.prime_of_isPrime hw0 hw.isPrime
  have hdvd : (Ideal.span {a} ⊔ w ^ 2) ∣ w ^ 2 := Ideal.dvd_iff_le.2 le_sup_right
  obtain ⟨i, hi, hassoc⟩ := (dvd_prime_pow hprime 2).1 hdvd
  rw [associated_iff_eq] at hassoc
  have hle : Ideal.span {a} ⊔ w ^ 2 ≤ w :=
    sup_le ((Ideal.span_singleton_le_iff_mem _).2 ha1) (Ideal.pow_le_self two_ne_zero)
  interval_cases i
  · exfalso
    rw [hassoc, pow_zero, Ideal.one_eq_top, top_le_iff] at hle
    exact hw.ne_top hle
  · rw [hassoc, pow_one]
  · exfalso
    apply ha2
    rw [← hassoc]
    exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self a)

theorem ramInert : FramedDeformation.LpHiSt.Ram := by
  intro p M P a α hp hM hP ha1 ha2 hα
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  haveI := CharactersWithLocalConditions.nf M
  haveI := hP
  let A : Fld := IntermediateField.adjoin ℚ {α}
  have hAi : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  have hAf : FiniteDimensional ℚ A := IntermediateField.adjoin.finiteDimensional hAi
  have : FiniteDimensional ℚ ↥(M ⊔ A) := AutomorphyLiftingStatement.fd_sup hM hAf
  let N' := IntermediateField.extendScalars (le_sup_left : M ≤ M ⊔ A)
  have : FiniteDimensional ℚ N' := (inferInstance : FiniteDimensional ℚ (M ⊔ A : Fld))
  have : NumberField N' := NumberField.mk
  have eN : GaloisFixingSubgroupOfAlgebra N' = Gal (M ⊔ A) := galoisFixingSubgroupOfAlgebra_eq_gal (M ⊔ A)
  have hle : Ine P ⊓ GaloisFixingSubgroupOfAlgebra M ≤ GaloisFixingSubgroupOfAlgebra N' := by
    rw [galoisFixingSubgroupOfAlgebra_eq_gal, eN]
    intro g hg
    rw [mem_Gal_sup]
    exact ⟨hg.2, mem_Gal_adjoin.2 (hcon g hg)⟩
  have he := (dict M N' P).1.2 hle
  set Q := P.under (𝓞 N') with hQ
  have hQmax : Q.IsMaximal := Ideal.IsMaximal.under (𝓞 N') P
  have hw : Q.under (𝓞 M) = P.under (𝓞 M) := Ideal.under_under P
  have hwmax : (P.under (𝓞 M)).IsMaximal := CharactersWithLocalConditions.under_max M P
  have hw0 : P.under (𝓞 M) ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField hwmax (NumberField.RingOfIntegers.not_isField M)
  have he' : (Q.under (𝓞 M)).ramificationIdx' Q = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx (Q.under (𝓞 M)) Q (by rw [hw]; exact hw0)]
    exact he
  have hmapQ : (Q.under (𝓞 M)).map (algebraMap (𝓞 M) (𝓞 N')) ≤ Q := Ideal.map_comap_le
  apply (Ideal.ramificationIdx'_ne_one_iff hmapQ).2 ?_ he'
  have hαN : α ∈ N' := (le_sup_right : A ≤ M ⊔ A) (IntermediateField.mem_adjoin_simple_self ℚ α)
  have hαi : IsIntegral ℤ α := by
    refine IsIntegral.of_pow hp.pos ?_
    rw [hα]
    exact (NumberField.RingOfIntegers.isIntegral_coe a).map (IntermediateField.val M).toRingHom.toIntAlgHom
  have hint : IsIntegral ℤ (⟨α, hαN⟩ : N') :=
    (isIntegral_algHom_iff (IntermediateField.val N').toRingHom.toIntAlgHom Subtype.val_injective).1 hαi
  let β : 𝓞 N' := ⟨⟨α, hαN⟩, hint⟩
  have hβp : β ^ p = algebraMap (𝓞 M) (𝓞 N') a :=
    NumberField.RingOfIntegers.ext (Subtype.ext hα)
  have haQ : a ∈ Q.under (𝓞 M) := hw ▸ ha1
  have hβQ : β ∈ Q := by
    apply hQmax.isPrime.mem_of_pow_mem p
    rw [hβp]
    exact haQ
  have hβ2 : algebraMap (𝓞 M) (𝓞 N') a ∈ Q ^ 2 := by
    rw [← hβp]
    exact Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow hβQ p)
  rw [hw] at hmapQ ⊢
  rw [gen_eq hwmax hw0 ha1 ha2, Ideal.map_sup, Ideal.map_pow, Ideal.map_span, Set.image_singleton]
  refine sup_le ?_ (Ideal.pow_right_mono hmapQ 2)
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact hβ2

end FramedDeformation.LpHiR
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing FramedDeformation.CosetRepresentativeConj FramedDeformation.GaschutzTwist

noncomputable section
namespace FramedDeformation.GaschutzProof

variable {H L : Subgroup G} {Γ₁ Γ₀ : Type} [Group Γ₁] [Group Γ₀]

variable (H L) in
def lt (π : Γ₁ →* Γ₀) (hs : Function.Surjective π) (σ : G → Γ₀) (q : ↥H ⧸ L.subgroupOf H) : Γ₁ :=
  if rep H L q = 1 then 1 else Classical.choose (hs (σ (rep H L q)))

lemma lt_pi {π : Γ₁ →* Γ₀} {hs : Function.Surjective π} {σ : G → Γ₀} (h1 : σ 1 = 1)
    (q : ↥H ⧸ L.subgroupOf H) : π (lt H L π hs σ q) = σ (rep H L q) := by
  unfold lt
  by_cases h : rep H L q = 1
  · rw [if_pos h, h, h1, map_one]
  · rw [if_neg h]; exact Classical.choose_spec (hs _)

variable (H L) in
def sl (π : Γ₁ →* Γ₀) (hs : Function.Surjective π) (σ : G → Γ₀) (ψ : G → Γ₁) (g : G) : Γ₁ :=
  if hg : g ∈ H then lt H L π hs σ (QuotientGroup.mk ⟨g, hg⟩) *
    ψ ((rep H L (QuotientGroup.mk ⟨g, hg⟩))⁻¹ * g) else 1

variable {π : Γ₁ →* Γ₀} {hs : Function.Surjective π} {σ : G → Γ₀} {ψ : G → Γ₁}

lemma sl_mem {x : G} (hx : x ∈ H) : sl H L π hs σ ψ x = lt H L π hs σ (QuotientGroup.mk ⟨x, hx⟩) *
    ψ ((rep H L (QuotientGroup.mk ⟨x, hx⟩))⁻¹ * x) := by
  unfold sl; rw [dif_pos hx]

lemma sl_right (hLH : L ≤ H) (hψ : IsHom L ψ) {x u : G} (hx : x ∈ H) (hu : u ∈ L) :
    sl H L π hs σ ψ (x * u) = sl H L π hs σ ψ x * ψ u := by
  have hxu : x * u ∈ H := H.mul_mem hx (hLH hu)
  have e : (QuotientGroup.mk ⟨x * u, hxu⟩ : ↥H ⧸ L.subgroupOf H) = QuotientGroup.mk ⟨x, hx⟩ := by
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    simpa [mul_assoc] using L.inv_mem hu
  rw [sl_mem hxu, sl_mem hx, e, ← mul_assoc _ x u,
    hψ ((rep H L (QuotientGroup.mk ⟨x, hx⟩))⁻¹ * x) (rep_inv_mul _) u hu, mul_assoc]

lemma sl_pi (hLH : L ≤ H) (hσ : IsHom H σ) (hπ : ∀ g ∈ L, π (ψ g) = σ g) {x : G} (hx : x ∈ H) :
    π (sl H L π hs σ ψ x) = σ x := by
  have h1 : σ 1 = 1 := hσ.one
  have hr := rep_inv_mul (L := L) (⟨x, hx⟩ : H)
  rw [sl_mem hx, map_mul, lt_pi h1, hπ _ hr, ← hσ _ (rep_mem _) _ (hLH hr)]
  simp

lemma sl_L {x : G} (hLH : L ≤ H) (hx : x ∈ L) : sl H L π hs σ ψ x = ψ x := by
  have e := rep_of_mem (H := H) (⟨x, hLH hx⟩ : H) hx
  rw [sl_mem (hLH hx)]
  unfold lt
  rw [if_pos e, e]; simp

lemma factorSet_section_mem_ker (hLH : L ≤ H) (hσ : IsHom H σ) (hπ : ∀ g ∈ L, π (ψ g) = σ g) {g h : G} (hg : g ∈ H)
    (hh : h ∈ H) : fc (sl H L π hs σ ψ) g h ∈ π.ker := by
  rw [MonoidHom.mem_ker]
  unfold fc
  rw [map_mul, map_mul, map_inv, sl_pi hLH hσ hπ hg, sl_pi hLH hσ hπ hh,
    sl_pi hLH hσ hπ (H.mul_mem hg hh), hσ _ hg _ hh]
  group

lemma card_eq (H L : Subgroup G) [Fintype (↥H ⧸ L.subgroupOf H)] :
    L.relIndex H = Fintype.card (↥H ⧸ L.subgroupOf H) := by
  rw [Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card]

theorem gasch : FramedDeformation.LinearPaths.GaschutzLift := by
  intro p F K Γ₁ Γ₀ _ _ _ π σ ψ hp hK hFK hnd hsurj hpow hcomm hσ hψ hπψ
  have hLH : Gal K ≤ Gal F := Gal_anti hFK
  have hne : (Gal K).relIndex (Gal F) ≠ 0 := fun h => hnd (h ▸ dvd_zero p)
  have : (Gal K).IsFiniteRelIndex (Gal F) := ⟨hne⟩
  haveI := Fintype.ofFinite (↥(Gal F) ⧸ (Gal K).subgroupOf (Gal F))
  have : IsMulCommutative π.ker := ⟨⟨fun a b => Subtype.ext (hcomm _ a.2 _ b.2)⟩⟩
  have hcop : Nat.Coprime (Fintype.card (↥(Gal F) ⧸ (Gal K).subgroupOf (Gal F))) p := by
    rw [← card_eq]; exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd)
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.one_lt
  set s := sl (Gal F) (Gal K) π hsurj σ ψ with hs_def
  have hsr : ∀ x ∈ Gal F, ∀ u ∈ Gal K, s (x * u) = s x * ψ u :=
    fun x hx u hu => sl_right hLH hψ.1 hx hu
  have hf : ∀ g ∈ Gal F, ∀ h ∈ Gal F, fc s g h ∈ π.ker :=
    fun g hg h hh => factorSet_section_mem_ker hLH hσ.1 hπψ hg hh
  obtain ⟨Nψ, hNψ, hψ1⟩ := hψ.2
  obtain ⟨N, hN, hNn, hNK, hNψ'⟩ := WeilDeligneTheory.exists_normal_gal_le_gal hK hNψ
  refine ⟨tw (Gal F) (Gal K) π.ker m s, ⟨tw_hom (MonoidHom.normal_ker π) hsr hf hpow hm, N, hN,
    fun g hg hgN => ?_⟩, fun g hg => ?_⟩
  · have hgK : g ∈ Gal K := hNK hgN
    have hsg : s g = 1 := by rw [hs_def, sl_L hLH hgK]; exact hψ1 g hgK (hNψ' hgN)
    have hfv : ∀ k ∈ Gal F, fv π.ker s g k = 1 := by
      intro k hk
      have hu : k⁻¹ * g * k ∈ Gal N := by simpa using hNn.conj_mem g hgN k⁻¹
      have e1 : g * k = k * (k⁻¹ * g * k) := by group
      have hc : fc s g k = 1 := by
        unfold fc
        rw [e1, hsr k hk _ (hNK hu), hψ1 _ (hNK hu) (hNψ' hu), hsg]; group
      exact Subtype.ext (by rw [coe_factorSetIn (hf g hg k hk), hc]; rfl)
    unfold tw av
    rw [Finset.prod_eq_one (fun q _ => hfv _ (rep_mem q)), hsg]; simp
  · unfold tw
    rw [map_mul, (MonoidHom.mem_ker).1 (SetLike.coe_mem _), one_mul]
    exact sl_pi hLH hσ.1 hπψ hg

end FramedDeformation.GaschutzProof
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing FramedDeformation.CosetRepresentativeConj FramedDeformation.CorestrictionProduct FramedDeformation.CorestrictionFixedTerms

noncomputable section
namespace FramedDeformation.CorestrictionProof

lemma normalConj_one {Γ : Type} [Group Γ] {V : Subgroup Γ} (hN : V.Normal) (v : V) : cj hN 1 v = v := by
  ext; simp [coe_normalConj]

lemma wl1 {Γ : Type} [Group Γ] (y w : Γ) (hy : y * y = 1) :
    y * w * y⁻¹ * w⁻¹ * y = y * w * y⁻¹ * y * (y * w * y⁻¹)⁻¹ := by
  have hi : y⁻¹ = y := inv_eq_of_mul_eq_one_right hy
  have hyy : ∀ X, y * (y * X) = X := fun X => by rw [← mul_assoc, hy, one_mul]
  simp only [mul_inv_rev, hi, mul_assoc, hyy]

lemma wl2 {Γ : Type} [Group Γ] (y w n : Γ) (hy : y * y = 1) (hny : n * y = y * n)
    (hnw : n * w = w * n) :
    n * (y * w * y⁻¹) * w⁻¹ * y = y * w * y⁻¹ * (n * y) * (y * w * y⁻¹)⁻¹ := by
  have hi : y⁻¹ = y := inv_eq_of_mul_eq_one_right hy
  have hyy : ∀ X, y * (y * X) = X := fun X => by rw [← mul_assoc, hy, one_mul]
  have hyn : ∀ X, y * (n * X) = n * (y * X) := fun X => by rw [← mul_assoc, ← hny, mul_assoc]
  have hwn : ∀ X, w * (n * X) = n * (w * X) := fun X => by rw [← mul_assoc, ← hnw, mul_assoc]
  simp only [mul_inv_rev, hi, mul_assoc, hyy, hyn, hwn]

theorem cores : FramedDeformation.LinearPaths.Cores := by
  intro p F K Γ₁ _ _ V ψ χ ν hp hK hFK hVn hpow hcomm hψ hχ hν hνc
  have hLH : Gal K ≤ Gal F := Gal_anti hFK
  have := WeilDeligneTheory.gal_fi hK
  have : (Gal K).IsFiniteRelIndex (Gal F) := Subgroup.isFiniteRelIndex_of_finiteIndex
  haveI := Fintype.ofFinite (↥(Gal F) ⧸ (Gal K).subgroupOf (Gal F))
  have : IsMulCommutative V := ⟨⟨fun a b => Subtype.ext (hcomm _ a.2 _ b.2)⟩⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let nu : V := ⟨ν, hν⟩
  have hnu : nu ^ p = 1 := Subtype.ext (by simpa using hpow ν hν)
  have hνK : ∀ a ∈ Gal K, ψ a * (nu : Γ₁) = nu * ψ a := hνc
  let X : G → V := fun g => if hg : g ∈ Gal F then xv (Gal F) (Gal K) hVn ψ χ nu ⟨g, hg⟩ else 1
  have hX : ∀ (g : G) (hg : g ∈ Gal F), X g = xv (Gal F) (Gal K) hVn ψ χ nu ⟨g, hg⟩ :=
    fun g hg => dif_pos hg
  have hψ1 : ψ 1 = 1 := hψ.1.one
  refine ⟨fun g => (X g : Γ₁), fun g _ => (X g).2, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a ha b hb
    show ((X (a * b) : V) : Γ₁) * ψ (a * b) = (X a : Γ₁) * ψ a * ((X b : Γ₁) * ψ b)
    rw [hX a ha, hX b hb, hX _ ((Gal F).mul_mem ha hb)]
    have e : (⟨a * b, (Gal F).mul_mem ha hb⟩ : Gal F) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [e, xv_mul_eq_mul_cj hLH hψ.1 hχ.1 hnu hνK, Subgroup.coe_mul, coe_normalConj, hψ.1 a ha b hb]
    group
  · obtain ⟨Nψ, hNψ, hψN⟩ := hψ.2
    obtain ⟨Nχ, hNχ, hχN⟩ := hχ.2
    obtain ⟨N1, hN1, -, hN1K, hN1ψ⟩ := WeilDeligneTheory.exists_normal_gal_le_gal hK hNψ
    obtain ⟨N, hN, hNn, hNN1, hNχ'⟩ := WeilDeligneTheory.exists_normal_gal_le_gal hN1 hNχ
    refine ⟨N, hN, fun g hg hgN => ?_⟩
    show ((X g : V) : Γ₁) * ψ g = 1
    rw [hψN g hg (hN1ψ (hNN1 hgN)), mul_one, hX g hg]
    have : xv (Gal F) (Gal K) hVn ψ χ nu ⟨g, hg⟩ = 1 := by
      unfold xv
      refine Finset.prod_eq_one fun q _ => ?_
      have hu : (rep (Gal F) (Gal K) q)⁻¹ * (g * rep (Gal F) (Gal K) q) ∈ Gal N := by
        have := hNn.conj_mem g hgN (rep (Gal F) (Gal K) q)⁻¹
        simpa [mul_assoc] using this
      have hL := hN1K (hNN1 hu)
      rw [term_fixed _ _ (smul_fix ⟨g, hg⟩ q hL)]
      rw [show ((⟨g, hg⟩ : Gal F) : G) = g from rfl, hχN _ hL (hNχ' hu), zmodPow_one, map_one]
    rw [this]; rfl
  · intro g hgK hconj hχt
    have hg : g ∈ Gal F := hLH hgK
    show ((X g : V) : Γ₁) = ν ^ (Multiplicative.toAdd (χ g)).val
    rw [hX g hg]
    have hfix : ∀ q, (⟨g, hg⟩ : Gal F) • q = q := fun q => smul_fix _ q (by
      have := hconj _ (rep_mem q); rwa [mul_assoc] at this)
    have : xv (Gal F) (Gal K) hVn ψ χ nu ⟨g, hg⟩ = np nu (χ g) := by
      unfold xv
      rw [Finset.prod_eq_single (QuotientGroup.mk 1)]
      · rw [term_fixed _ _ (hfix _), rep_one, hψ1, normalConj_one]; simp
      · intro q _ hq
        have hr : rep (Gal F) (Gal K) q ∉ Gal K := fun h => hq (rep_L q h)
        rw [term_fixed _ _ (hfix _), show ((⟨g, hg⟩ : Gal F) : G) = g from rfl, ← mul_assoc,
          hχt _ (rep_mem q) hr, zmodPow_one, map_one]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [this]; rfl
  · intro c hc hcc
    let cH : Gal F := ⟨c, hc⟩
    let _ : LinearOrder (↥(Gal F) ⧸ (Gal K).subgroupOf (Gal F)) :=
      LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
    have hcc' : (cH : G) * cH = 1 := hcc
    have hτ : ∀ q : ↥(Gal F) ⧸ (Gal K).subgroupOf (Gal F), cH • cH • q = q := fun q => by
      rw [smul_smul, show cH * cH = 1 from Subtype.ext hcc, one_smul]
    have key := pair_prod (fun q => cH • q) hτ (term (Gal F) (Gal K) hVn ψ χ nu cH) (cj hVn (ψ c))
      (fun q _ => term_inv hLH hψ.1 hχ.1 hnu hνK cH hcc' q)
    have hy : ψ c * ψ c = 1 := by rw [← hψ.1 c hc c hc, hcc, hψ1]
    set W := ∏ q, if q < cH • q then (term (Gal F) (Gal K) hVn ψ χ nu cH (cH • q))⁻¹ else 1
    have hXc : X c = (∏ q, if cH • q = q then term (Gal F) (Gal K) hVn ψ χ nu cH q else 1) *
        cj hVn (ψ c) W * W⁻¹ := by rw [hX c hc]; convert key; rfl
    refine ⟨fun h2 => ?_, fun hcK h3 => ?_⟩
    · have hF : (∏ q, if cH • q = q then term (Gal F) (Gal K) hVn ψ χ nu cH q else 1) = 1 := by
        refine Finset.prod_eq_one fun q _ => ?_
        split_ifs with hf
        · have u := rep_act (L := Gal K) cH q
          rw [hf] at u
          rw [term_fixed _ _ hf, show ((cH : Gal F) : G) = c from rfl, ← mul_assoc,
            h2 _ (rep_mem q) (by rwa [mul_assoc]), zmodPow_one, map_one]
        · rfl
      refine ⟨(cj hVn (ψ c) W : Γ₁), (cj hVn (ψ c) W).2, ?_⟩
      show ((X c : V) : Γ₁) * ψ c = _
      rw [hXc, hF, one_mul]
      simp only [Subgroup.coe_mul, coe_normalConj, InvMemClass.coe_inv]
      exact wl1 _ _ hy
    · have hbaseCosetFixed : cH • (QuotientGroup.mk 1 : ↥(Gal F) ⧸ (Gal K).subgroupOf (Gal F)) =
          QuotientGroup.mk 1 := smul_fix _ _ (by rw [rep_one]; simpa using hcK)
      have hF : (∏ q, if cH • q = q then term (Gal F) (Gal K) hVn ψ χ nu cH q else 1) =
          np nu (χ c) := by
        rw [Finset.prod_eq_single (QuotientGroup.mk 1)]
        · rw [if_pos hbaseCosetFixed, term_fixed _ _ hbaseCosetFixed, rep_one, hψ1, normalConj_one]; simp [cH]
        · intro q _ hq
          split_ifs with hf
          · have hr : rep (Gal F) (Gal K) q ∉ Gal K := fun h => hq (rep_L q h)
            have u := rep_act (L := Gal K) cH q
            rw [hf] at u
            rw [term_fixed _ _ hf, show ((cH : Gal F) : G) = c from rfl, ← mul_assoc,
              h3 _ (rep_mem q) hr (by rwa [mul_assoc]), zmodPow_one, map_one]
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      refine ⟨(cj hVn (ψ c) W : Γ₁), (cj hVn (ψ c) W).2, ?_⟩
      show ((X c : V) : Γ₁) * ψ c = _
      have e : ((np nu (χ c) : V) : Γ₁) = ν ^ (Multiplicative.toAdd (χ c)).val := by
        unfold np; rw [SubmonoidClass.coe_pow]
      have hny : (np nu (χ c) : Γ₁) * ψ c = ψ c * (np nu (χ c) : Γ₁) := by
        rw [e]; exact ((Commute.pow_right (hνc c hcK) _).eq).symm
      have hnw : (np nu (χ c) : Γ₁) * (W : Γ₁) = W * (np nu (χ c) : Γ₁) :=
        hcomm _ (np nu (χ c)).2 _ W.2
      have := wl2 (ψ c) (W : Γ₁) (np nu (χ c) : Γ₁) hy hny hnw
      rw [hXc, hF]
      simp only [Subgroup.coe_mul, coe_normalConj, InvMemClass.coe_inv]
      rw [e] at this ⊢
      exact this

end FramedDeformation.CorestrictionProof
end
end
section

namespace FramedDeformation.LinearPaths

theorem gasch_holds : FramedDeformation.LinearPaths.GaschutzLift := FramedDeformation.GaschutzProof.gasch

theorem cores_holds : FramedDeformation.LinearPaths.Cores := FramedDeformation.CorestrictionProof.cores

end FramedDeformation.LinearPaths

end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.WeakSolutionStatements
open FramedDeformation.LinearPaths

def Adm (L M L' : Fld) : Prop := FieldTower₃ L L' ∧ Fd L' ∧ LinearlyDisjointFromGalois (kp L) (kp L') M

def IsFieldOfSubgroup {Γ₀ : Type} [Group Γ₀] (σ : G → Γ₀) (P : Subgroup Γ₀) (L' K : Fld) : Prop :=
  FiniteDimensional ℚ K ∧ kp L' ≤ K ∧ ∀ g, g ∈ Gal K ↔ g ∈ Gal (kp L') ∧ σ g ∈ P

def PreimageFieldExists : Prop := Tower → ∀ (p : ℕ) (L M : Fld) (Γ₁ Γ₀ : Type) [Group Γ₁] [Group Γ₀] (π : Γ₁ →* Γ₀)
  (σ : G → Γ₀) (𝓘 : Set Γ₁) (P : Subgroup Γ₀) (L' : Fld), Emb p L M π σ 𝓘 → Adm L M L' →
  ∃ K, IsFieldOfSubgroup σ P L' K
def PreimageFieldIndexCoprime : Prop := Tower → ∀ (p : ℕ) (L M : Fld) (Γ₁ Γ₀ : Type) [Group Γ₁] [Group Γ₀] (π : Γ₁ →* Γ₀)
  (σ : G → Γ₀) (𝓘 : Set Γ₁) (P : Sylow p Γ₀) (L' K : Fld), Emb p L M π σ 𝓘 → Adm L M L' →
  IsFieldOfSubgroup σ (P : Subgroup Γ₀) L' K → ¬ p ∣ (Gal K).relIndex (Gal (kp L'))
def PreimageFieldContainsRootsOfUnity : Prop := Tower → ∀ (p : ℕ) (L M : Fld) (Γ₁ Γ₀ : Type) [Group Γ₁] [Group Γ₀] (π : Γ₁ →* Γ₀)
  (σ : G → Γ₀) (𝓘 : Set Γ₁) (P : Subgroup Γ₀) (L' K : Fld), Emb p L M π σ 𝓘 → IsPGroup p P →
  Adm L M L' → IsFieldOfSubgroup σ P L' K → AutomorphyLiftingStatement.cyc p ≤ K
def PreimageFieldNoRealPlaceOfOdd : Prop := Tower → ∀ (p : ℕ) (L M : Fld) (Γ₁ Γ₀ : Type) [Group Γ₁] [Group Γ₀] (π : Γ₁ →* Γ₀)
  (σ : G → Γ₀) (𝓘 : Set Γ₁) (P : Subgroup Γ₀) (L' K : Fld), Emb p L M π σ 𝓘 → IsPGroup p P →
  p ≠ 2 → Adm L M L' → IsFieldOfSubgroup σ P L' K → ∀ c, GreenbergWilesCohomology.Conj c → c ∉ Gal K
def LiftsLocallyAfterTower : Prop := Tower → LocLift → ∀ (p : ℕ) (L M : Fld) (Γ₁ Γ₀ : Type) [Group Γ₁] [Group Γ₀]
  (π : Γ₁ →* Γ₀) (σ : G → Γ₀) (𝓘 : Set Γ₁) (P : Subgroup Γ₀) (L₁ K₁ : Fld) (Γ' Γ : Type) [Group Γ']
  [Group Γ] [Finite Γ'] (π' : Γ' →* Γ) (ψ : G → Γ), Emb p L M π σ 𝓘 → Adm L M L₁ → IsFieldOfSubgroup σ P L₁ K₁ →
  Function.Surjective π' → IsSmoothHomOn (Gal K₁) ψ →
  ∃ L₂, Adm L M L₂ ∧ FieldTower₃ L₁ L₂ ∧ ∀ K₂, IsFieldOfSubgroup σ P L₂ K₂ → ∀ Q : Ideal Zb, Q.IsMaximal →
    ∃ ψ' : G → Γ', IsSmoothHomOn (AutomorphyLiftingStatement.loc K₂ Q) ψ' ∧ ∀ g ∈ AutomorphyLiftingStatement.loc K₂ Q, π' (ψ' g) = ψ g
def EmbConjP : Prop := ∀ (K : Fld) (φ φ' : Qb →+* ℂ) (c c' : G), ConjBy φ c → ConjBy φ' c' →
  (∀ x ∈ K, φ' x = φ x) → ∃ t ∈ Gal K, c' = t⁻¹ * c * t
def SignFixP : Prop := Sign → ∀ (K : Fld) (Γ' : Type) [Group Γ'] (z : Γ') (ψ : G → Γ') (𝓘' : Set Γ'),
  FiniteDimensional ℚ K → z * z = 1 → z ∈ Subgroup.center Γ' → IsSmoothHomOn (Gal K) ψ →
  (∀ γ ∈ 𝓘', ∀ δ, δ * γ * δ⁻¹ ∈ 𝓘') → (∀ c, GreenbergWilesCohomology.Conj c → c ∈ Gal K → ψ c ∈ 𝓘' ∨ ψ c * z ∈ 𝓘') →
  ∃ ψ' : G → Γ', IsSmoothHomOn (Gal K) ψ' ∧ (∀ g ∈ Gal K, ψ' g = ψ g ∨ ψ' g = ψ g * z) ∧
    ∀ c, GreenbergWilesCohomology.Conj c → c ∈ Gal K → ψ' c ∈ 𝓘'
def CentralStepOrderP : Prop := Tower → LocLift → CSplit → Sign → ∀ (p : ℕ) (L M : Fld) (Γ₁ Γ₀ : Type) [Group Γ₁]
  [Group Γ₀] (π : Γ₁ →* Γ₀) (σ : G → Γ₀) (𝓘 : Set Γ₁) (P : Subgroup Γ₀) (L₁ K₁ : Fld) (Γ' : Type)
  [Group Γ'] [Finite Γ'] (Z : Subgroup Γ') [Z.Normal] (𝓘' : Set Γ') (ψ : G → Γ' ⧸ Z),
  Emb p L M π σ 𝓘 → IsPGroup p P → IsPGroup p Γ' → Z ≤ Subgroup.center Γ' → Nat.card Z = p →
  (∀ γ ∈ 𝓘', γ * γ = 1) → (∀ γ ∈ 𝓘', ∀ δ, δ * γ * δ⁻¹ ∈ 𝓘') → Adm L M L₁ → IsFieldOfSubgroup σ P L₁ K₁ →
  IsSmoothHomOn (Gal K₁) ψ → (∀ c, GreenbergWilesCohomology.Conj c → c ∈ Gal K₁ → ∃ γ ∈ 𝓘', (γ : Γ' ⧸ Z) = ψ c) →
  ∃ (L₂ K₂ : Fld) (ψ' : G → Γ'), Adm L M L₂ ∧ FieldTower₃ L₁ L₂ ∧ IsFieldOfSubgroup σ P L₂ K₂ ∧ Gal K₂ ≤ Gal K₁ ∧
    IsSmoothHomOn (Gal K₂) ψ' ∧ (∀ g ∈ Gal K₂, (ψ' g : Γ' ⧸ Z) = ψ g) ∧ ∀ c, GreenbergWilesCohomology.Conj c → c ∈ Gal K₂ → ψ' c ∈ 𝓘'
def PGroupKernelInduction : Prop := Tower → LocLift → CSplit → Sign → ∀ (p : ℕ) (L M : Fld) (Γ₁ Γ₀ : Type) [Group Γ₁]
  [Group Γ₀] (π : Γ₁ →* Γ₀) (σ : G → Γ₀) (𝓘 : Set Γ₁) (P : Subgroup Γ₀) (L₁ K₁ : Fld) (Γ' Γ : Type)
  [Group Γ'] [Group Γ] [Finite Γ'] (π' : Γ' →* Γ) (𝓘' : Set Γ') (ψ : G → Γ),
  Emb p L M π σ 𝓘 → IsPGroup p P → IsPGroup p Γ' → Function.Surjective π' →
  (∀ γ ∈ 𝓘', γ * γ = 1) → (∀ γ ∈ 𝓘', ∀ δ, δ * γ * δ⁻¹ ∈ 𝓘') → Adm L M L₁ → IsFieldOfSubgroup σ P L₁ K₁ →
  IsSmoothHomOn (Gal K₁) ψ → (∀ c, GreenbergWilesCohomology.Conj c → c ∈ Gal K₁ → ∃ γ ∈ 𝓘', π' γ = ψ c) →
  ∃ (L₂ K₂ : Fld) (ψ' : G → Γ'), Adm L M L₂ ∧ FieldTower₃ L₁ L₂ ∧ IsFieldOfSubgroup σ P L₂ K₂ ∧ Gal K₂ ≤ Gal K₁ ∧
    IsSmoothHomOn (Gal K₂) ψ' ∧ (∀ g ∈ Gal K₂, π' (ψ' g) = ψ g) ∧ ∀ c, GreenbergWilesCohomology.Conj c → c ∈ Gal K₂ → ψ' c ∈ 𝓘'

theorem adm_refl (L M : Fld) (hL : Fd L) : Adm L M L :=
  ⟨Relation.ReflTransGen.refl, hL, fun g _ => ⟨g, ‹_›, by rw [inv_mul_cancel]; exact one_mem _⟩⟩

def codRestrictOrOne₃ {Γ₀ : Type} [Group Γ₀] (σ : G → Γ₀) (P : Subgroup Γ₀) (g : G) : P :=
  if h : σ g ∈ P then ⟨σ g, h⟩ else 1

theorem liftOverSylowField_of_pGroupKernelInduction (hK : PreimageFieldExists) (hI : PreimageFieldIndexCoprime) (hInd : PGroupKernelInduction) (h1 : CSplit) (h2 : LocLift) (h3 : Sign)
    (h4 : Tower) : LiftOverSylowField := by
  intro p L M Γ₁ Γ₀ _ _ π σ 𝓘 hE
  have := hE.fin
  have : Finite Γ₀ := Finite.of_surjective π hE.surj
  have : Fact p.Prime := ⟨hE.prime⟩
  obtain ⟨P⟩ : Nonempty (Sylow p Γ₀) := inferInstance
  have hA := adm_refl L M hE.fd
  obtain ⟨K₀, hK₀⟩ := hK h4 p L M Γ₁ Γ₀ π σ 𝓘 P L hE hA
  have hK₀P : ∀ g ∈ Gal K₀, σ g ∈ (P : Subgroup Γ₀) := fun g hg => ((hK₀.2.2 g).1 hg).2
  have hK₀L : ∀ g ∈ Gal K₀, g ∈ Gal (kp L) := fun g hg => ((hK₀.2.2 g).1 hg).1
  have hσ1 : ∀ g ∈ Gal (kp L), g ∈ Gal M → σ g = 1 := fun g hg hm => (hE.ker g hg).2 hm
  let π' := π.subgroupComap (P : Subgroup Γ₀)
  have hπ' : Function.Surjective π' := π.subgroupComap_surjective_of_surjective _ hE.surj
  have hpg : IsPGroup p ((P : Subgroup Γ₀).comap π) :=
    IsPGroup.comap_of_ker_isPGroup P.isPGroup' π hE.kerIsPGroup
  let 𝓘' : Set ((P : Subgroup Γ₀).comap π) := {γ | (γ : Γ₁) ∈ 𝓘}
  have hψ : IsSmoothHomOn (Gal K₀) (codRestrictOrOne₃ σ P) := by
    refine ⟨fun a ha b hb => ?_, ⟨M, hE.fdM, fun g hg hm => ?_⟩⟩
    · have := hE.hom a (hK₀L a ha) b (hK₀L b hb)
      have hab : a * b ∈ Gal K₀ := mul_mem ha hb
      simp only [codRestrictOrOne₃, dif_pos (hK₀P _ hab), dif_pos (hK₀P _ ha), dif_pos (hK₀P _ hb)]
      exact Subtype.ext this
    · have h := hσ1 g (hK₀L g hg) hm
      simp only [codRestrictOrOne₃, dif_pos (hK₀P _ hg)]
      exact Subtype.ext h
  obtain ⟨L₂, K₂, ψ', hA₂, -, hK₂, hle, hS, hlift, -⟩ := hInd h4 h2 h1 h3 p L M Γ₁ Γ₀ π σ 𝓘 P L K₀ _ _ π'
    𝓘' (codRestrictOrOne₃ σ P) hE P.isPGroup' hpg hπ' (fun γ hγ => Subtype.ext (hE.sq _ hγ))
    (fun γ hγ δ => hE.cj _ hγ _) hA hK₀ hψ (by
      intro c hc hcK
      obtain ⟨γ, hγ, hπγ⟩ := hE.inv c hc
      have hmem : π γ ∈ (P : Subgroup Γ₀) := hπγ ▸ hK₀P c hcK
      refine ⟨⟨γ, hmem⟩, hγ, Subtype.ext ?_⟩
      simp only [codRestrictOrOne₃, dif_pos (hK₀P _ hcK)]
      exact hπγ)
  refine ⟨L₂, K₂, fun g => (ψ' g : Γ₁), hA₂.1, hA₂.2.1, hA₂.2.2, hK₂.1, hK₂.2.1,
    hI h4 p L M Γ₁ Γ₀ π σ 𝓘 P L₂ K₂ hE hA₂ hK₂, ⟨fun a ha b hb => ?_, ?_⟩, fun g hg => ?_⟩
  · simp only [hS.1 a ha b hb, Subgroup.coe_mul]
  · obtain ⟨N, hN, hN1⟩ := hS.2
    exact ⟨N, hN, fun g hg hgN => by simp only [hN1 g hg hgN, OneMemClass.coe_one]⟩
  · have h := congrArg Subtype.val (hlift g hg)
    have hgP : σ g ∈ (P : Subgroup Γ₀) := hK₀P g (hle hg)
    simp only [codRestrictOrOne₃, dif_pos hgP] at h
    exact h

end FramedDeformation.WeakSolutionStatements
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.AuxiliaryFieldIndex
open FramedDeformation.LinearPaths FramedDeformation.WeakSolutionStatements

theorem gal_realSubfield_anti_of_tower (h4 : Tower) {L L' : Fld} (h1 : Fd L) (h2 : Fd L') (hT : FieldTower₃ L L') :
    Gal (kp L') ≤ Gal (kp L) :=
  IntermediateField.fixingSubgroup_le (h4.2.2.2.1 L L' h1 h2 (h4.2.2.1 L L' hT)).1

section
variable {p : ℕ} {L M : Fld} {Γ₁ Γ₀ : Type} [Group Γ₁] [Group Γ₀] {π : Γ₁ →* Γ₀} {σ : G → Γ₀}
  {𝓘 : Set Γ₁}

theorem sig_one (hE : Emb p L M π σ 𝓘) : σ 1 = 1 := (hE.ker 1 (one_mem _)).2 (one_mem _)

theorem sig_inv (hE : Emb p L M π σ 𝓘) {g : G} (hg : g ∈ Gal (kp L)) : σ g⁻¹ = (σ g)⁻¹ := by
  have h := hE.hom g hg g⁻¹ (inv_mem hg)
  rw [mul_inv_cancel, sig_one hE] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

def tau (h4 : Tower) (hE : Emb p L M π σ 𝓘) {L' : Fld} (hA : Adm L M L') : Gal (kp L') →* Γ₀ where
  toFun g := σ g
  map_one' := sig_one hE
  map_mul' a b := hE.hom a (gal_realSubfield_anti_of_tower h4 hE.fd hA.2.1 hA.1 a.2) b (gal_realSubfield_anti_of_tower h4 hE.fd hA.2.1 hA.1 b.2)

theorem tau_surj (h4 : Tower) (hE : Emb p L M π σ 𝓘) {L' : Fld} (hA : Adm L M L') :
    Function.Surjective (tau h4 hE hA) := by
  intro γ
  obtain ⟨g, hg, rfl⟩ := hE.onto γ
  obtain ⟨h, hh, hhg⟩ := hA.2.2 g hg
  have hhL := gal_realSubfield_anti_of_tower h4 hE.fd hA.2.1 hA.1 hh
  refine ⟨⟨h, hh⟩, ?_⟩
  show σ h = σ g
  have e1 : σ (h⁻¹ * g) = 1 := (hE.ker _ (mul_mem (inv_mem hhL) hg)).2 hhg
  have e2 := hE.hom h hhL (h⁻¹ * g) (mul_mem (inv_mem hhL) hg)
  rw [mul_inv_cancel_left, e1, mul_one] at e2
  exact e2.symm
end

theorem kEx_holds : PreimageFieldExists := by
  intro h4 p L M Γ₁ Γ₀ _ _ π σ 𝓘 P L' hE hA
  have hsub := gal_realSubfield_anti_of_tower h4 hE.fd hA.2.1 hA.1
  let H : Subgroup G :=
    { carrier := {g | g ∈ Gal (kp L') ∧ σ g ∈ P}
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
        rw [hE.hom a (hsub ha.1) b (hsub hb.1)]; exact mul_mem ha.2 hb.2⟩
      one_mem' := ⟨one_mem _, by rw [sig_one hE]; exact one_mem _⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by rw [sig_inv hE (hsub ha.1)]; exact inv_mem ha.2⟩ }
  obtain ⟨K, hKf, hKle, hKeq⟩ := h4.2.2.2.2.2 (kp L') H M hE.fdM (fun g hg => hg.1)
    (fun g hg => ⟨hg.1, by rw [(hE.ker g (hsub hg.1)).2 hg.2]; exact one_mem _⟩)
    (h4.2.2.2.2.1 L' hA.2.1).1
  exact ⟨K, hKf, hKle, fun g => by rw [hKeq]; rfl⟩

theorem kIdx_holds : PreimageFieldIndexCoprime := by
  intro h4 p L M Γ₁ Γ₀ _ _ π σ 𝓘 P L' K hE hA hK
  have := hE.fin
  have : Finite Γ₀ := Finite.of_surjective π hE.surj
  have : Fact p.Prime := ⟨hE.prime⟩
  have e : (Gal K).subgroupOf (Gal (kp L')) = (P : Subgroup Γ₀).comap (tau h4 hE hA) := by
    ext x
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_comap, hK.2.2]
    exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
  rw [Subgroup.relIndex, e, Subgroup.index_comap_of_surjective _ (tau_surj h4 hE hA)]
  exact P.not_dvd_index

theorem kOdd_holds : PreimageFieldNoRealPlaceOfOdd := by
  intro h4 p L M Γ₁ Γ₀ _ _ π σ 𝓘 P L' K hE hP hp2 hA hK c hc hcK
  have hcK' := (hK.2.2 c).1 hcK
  obtain ⟨hcL, hcc⟩ := (h4.2.2.2.2.1 L hE.fd).2 c hc
  have hcM : c ∉ Gal M := fun h => hE.fd.1.cx c hc (IntermediateField.fixingSubgroup_le hE.le h)
  have hne : σ c ≠ 1 := fun h => hcM ((hE.ker c hcL).1 h)
  have hsq : σ c ^ 2 = 1 := by
    rw [pow_two, ← hE.hom c hcL c hcL, hcc, sig_one hE]
  have ho : orderOf (σ c) = 2 := orderOf_eq_prime hsq hne
  obtain ⟨k, hk⟩ := hP ⟨σ c, hcK'.2⟩
  have hk' : σ c ^ p ^ k = 1 := congrArg Subtype.val hk
  have hd : 2 ∣ p ^ k := ho ▸ orderOf_dvd_of_pow_eq_one hk'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hE.prime).1
    (Nat.prime_two.dvd_of_dvd_pow hd)).symm

end FramedDeformation.AuxiliaryFieldIndex
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.AuxiliaryFieldCyclic
open FramedDeformation.LinearPaths FramedDeformation.WeakSolutionStatements FramedDeformation.AuxiliaryFieldIndex

theorem cyc_mono (p : ℕ) : AutomorphyLiftingStatement.cyc p ≤ AutomorphyLiftingStatement.cyc (4 * p) :=
  IntermediateField.adjoin.mono _ _ _ (fun z hz => by
    simp only [Set.mem_ofPred_eq] at hz ⊢
    rw [mul_comm, pow_mul, hz, one_pow])

theorem fix_root {p : ℕ} [NeZero p] (hp : p.Prime) (g : G) (m : ℤ)
    (hm : ∀ t : rootsOfUnity p Qb, g.toRingEquiv ((t : Qbˣ) : Qb) = (((t ^ m : rootsOfUnity p Qb) : Qbˣ) : Qb))
    (k : ℕ) (t : rootsOfUnity p Qb) (hfix : (g ^ p ^ k) ((t : Qbˣ) : Qb) = (t : Qbˣ)) :
    g ((t : Qbˣ) : Qb) = (t : Qbˣ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hit : ∀ (n : ℕ) (s : rootsOfUnity p Qb),
      (g ^ n) ((s : Qbˣ) : Qb) = (((s ^ (m ^ n) : rootsOfUnity p Qb) : Qbˣ) : Qb) := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      rw [pow_succ', AlgEquiv.mul_apply, ih s]
      have h := hm (s ^ m ^ n)
      rw [AlgEquiv.coe_ringEquiv] at h
      rw [h, ← zpow_mul, ← pow_succ]
  have hu : t ^ (p : ℤ) = 1 := by
    rw [zpow_natCast]
    exact Subtype.ext (by simpa using (mem_rootsOfUnity _ _).1 t.2)
  have hd : (p : ℤ) ∣ m ^ p ^ k - m := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by
    push_cast
    rw [ZMod.pow_card_pow, sub_self])
  obtain ⟨q, hq⟩ := hd
  have e : t ^ (m ^ p ^ k) = t ^ m := by
    rw [show m ^ p ^ k = m + p * q by omega, zpow_add, zpow_mul, hu, one_zpow, mul_one]
  have h1 := hit (p ^ k) t
  rw [e] at h1
  have h2 := hm t
  rw [AlgEquiv.coe_ringEquiv] at h2
  rw [h2, ← h1, hfix]

theorem kCyc_holds : PreimageFieldContainsRootsOfUnity := by
  intro h4 p L M Γ₁ Γ₀ _ _ π σ 𝓘 P L' K hE hP hA hK
  have hp := hE.prime
  have : NeZero p := ⟨hp.ne_zero⟩
  have hsub := gal_realSubfield_anti_of_tower h4 hE.fd hA.2.1 hA.1
  have hMc : Gal M ≤ Gal (AutomorphyLiftingStatement.cyc p) :=
    IntermediateField.fixingSubgroup_le (le_trans (cyc_mono p) hE.mu)
  rw [AutomorphyLiftingStatement.cyc, IntermediateField.adjoin_le_iff]
  intro z hz
  have hz' : z ^ p = 1 := hz
  show z ∈ K
  rw [← InfiniteGalois.fixedField_fixingSubgroup K, IntermediateField.mem_fixedField_iff]
  intro g hg
  have hgK := (hK.2.2 g).1 hg
  obtain ⟨k, hk⟩ := hP ⟨σ g, hgK.2⟩
  have hgL := hsub hgK.1
  have hpow : ∀ n : ℕ, σ (g ^ n) = σ g ^ n := by
    intro n
    induction n with
    | zero => simp [sig_one hE]
    | succ n ih => rw [pow_succ, pow_succ, hE.hom _ (pow_mem hgL n) _ hgL, ih]
  have hgM : g ^ p ^ k ∈ Gal M :=
    (hE.ker _ (pow_mem hgL _)).1 (by rw [hpow]; exact congrArg Subtype.val hk)
  have hfix : (g ^ p ^ k) z = z := (IntermediateField.mem_fixingSubgroup_iff _ _).1 (hMc hgM) z
    (IntermediateField.subset_adjoin _ _ hz)
  have hz0 : z ≠ 0 := fun h => by
    rw [h, zero_pow hp.ne_zero] at hz'
    exact zero_ne_one hz'
  let u : rootsOfUnity p Qb := ⟨Units.mk0 z hz0, (mem_rootsOfUnity _ _).2 (Units.ext (by simpa using hz'))⟩
  obtain ⟨m, hm⟩ := rootsOfUnity.integer_power_of_ringEquiv (L := Qb) p g.toRingEquiv
  exact fix_root hp g m hm k u hfix

end FramedDeformation.AuxiliaryFieldCyclic
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.LocalEmbeddingSolution
open FramedDeformation.LinearPaths FramedDeformation.WeakSolutionStatements FramedDeformation.AuxiliaryFieldIndex

theorem isSmoothHomOn_of_le {Γ : Type} [Group Γ] {H H' : Subgroup G} {f : G → Γ} (h : IsSmoothHomOn H f) (hle : H' ≤ H) :
    IsSmoothHomOn H' f :=
  ⟨fun a ha b hb => h.1 a (hle ha) b (hle hb),
    let ⟨N, hN, hN1⟩ := h.2; ⟨N, hN, fun g hg hgN => hN1 g (hle hg) hgN⟩⟩

theorem loc_holds : LiftsLocallyAfterTower := by
  intro h4 h2 p L M Γ₁ Γ₀ _ _ π σ 𝓘 P L₁ K₁ Γ' Γ _ _ _ π' ψ hE hA hK₁ hsurj hψ
  obtain ⟨N, hN, hN1⟩ := hψ.2
  obtain ⟨B, hB⟩ := h4.2.1 N hN
  have hsub := gal_realSubfield_anti_of_tower h4 hE.fd hA.2.1 hA.1
  have : FiniteDimensional ℚ M := hE.fdM
  have : FiniteDimensional ℚ (kp L₁) := (h4.2.2.2.2.1 L₁ hA.2.1).1
  have hX : FiniteDimensional ℚ (M ⊔ kp L₁ : Fld) := inferInstance
  have hGX : Gal (M ⊔ kp L₁) = Gal M ⊓ Gal (kp L₁) := IntermediateField.fixingSubgroup_sup
  have hGal : GalOver (kp L₁) (M ⊔ kp L₁) := ⟨le_sup_right, fun g hg h hh => by
    rw [hGX] at hh ⊢
    have hh2 := Subgroup.mem_inf.1 hh
    exact Subgroup.mem_inf.2 ⟨hE.gal.2 g (hsub hg) h hh2.1,
      Subgroup.mul_mem _ (Subgroup.mul_mem _ hg hh2.2) (Subgroup.inv_mem _ hg)⟩⟩
  obtain ⟨L₂, hT, hFd, hDisj, hloc⟩ := h4.1 L₁ (M ⊔ kp L₁) N B hA.2.1 hX hGal hN
  have hsub₂ := gal_realSubfield_anti_of_tower h4 hA.2.1 hFd hT
  refine ⟨L₂, ⟨hA.1.trans hT, hFd, fun g hg => ?_⟩, hT, fun K₂ hK₂ Q hQ => ?_⟩
  · obtain ⟨h, hh, hhg⟩ := hA.2.2 g hg
    obtain ⟨h', hh', hh'h⟩ := hDisj h hh
    have hM : h'⁻¹ * h ∈ Gal M := IntermediateField.fixingSubgroup_le le_sup_left hh'h
    refine ⟨h', hh', ?_⟩
    have e : h'⁻¹ * g = h'⁻¹ * h * (h⁻¹ * g) := by group
    rw [e]; exact mul_mem hM hhg
  · have hle : Gal K₂ ≤ Gal K₁ := fun g hg => by
      have h := (hK₂.2.2 g).1 hg
      exact (hK₁.2.2 g).2 ⟨hsub₂ h.1, h.2⟩
    have hlocK : AutomorphyLiftingStatement.loc K₂ Q ≤ Gal K₂ := inf_le_right
    by_cases hoff : Off B Q
    · exact h2 K₂ Q Γ' Γ π' ψ hK₂.1 hQ hsurj (isSmoothHomOn_of_le hψ (hlocK.trans hle))
        (fun g hg => hN1 g (hle hg.2) (hB Q hQ hoff hg.1))
    · refine ⟨fun _ => 1, ⟨fun _ _ _ _ => (mul_one 1).symm, ⟨N, hN, fun _ _ _ => rfl⟩⟩, fun g hg => ?_⟩
      have hg' : g ∈ AutomorphyLiftingStatement.loc (kp L₂) Q := ⟨hg.1, ((hK₂.2.2 g).1 hg.2).1⟩
      rw [map_one, hN1 g (hle hg.2) (hloc Q hQ hoff hg').2]

end FramedDeformation.LocalEmbeddingSolution
end
end
