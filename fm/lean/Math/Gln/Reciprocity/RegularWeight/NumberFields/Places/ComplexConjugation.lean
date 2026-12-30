import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.AttachedGaloisRepresentations
import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.GaloisModel
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.CuspFormDefs
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.ParametricShiftingStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionPoints.CharacterTwist
section
open CharactersWithLocalConditions NumberField
noncomputable section
namespace WeightedShifting
namespace ComplexConjugationNormalizes

theorem mem_gal_iff {k : Fld} {g : G} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x := by
  unfold Gal
  rw [IntermediateField.mem_fixingSubgroup_iff]

theorem complexConj_mul_self₆ {c : G} (h : AutomorphicRepresentationsGL.IsCx c) : c * c = 1 := by
  obtain ⟨φ, h⟩ := h
  exact AlgEquiv.ext fun x => φ.injective (by simp [h])

theorem complexConj_inv_eq_self₂ {c : G} (h : AutomorphicRepresentationsGL.IsCx c) : c⁻¹ = c := (eq_inv_of_mul_eq_one_left (complexConj_mul_self₆ h)).symm

theorem complexConj_apply_mem_cmField (L : Fld) [NumberField L] [IsCMField L] {c : G} (h : AutomorphicRepresentationsGL.IsCx c) {x : Qb} (hx : x ∈ L) :
    c x ∈ L := by
  obtain ⟨φ, hφ⟩ := h
  let ψ : L →+* ℂ := φ.comp (algebraMap L Qb)
  have e : c x = ((IsCMField.complexConj L ⟨x, hx⟩ : L) : Qb) := by
    apply φ.injective
    rw [hφ]
    have := IsCMField.complexEmbedding_complexConj L ψ ⟨x, hx⟩
    change (starRingEnd ℂ) (ψ ⟨x, hx⟩) = ψ _
    exact this.symm
  rw [e]; exact SetLike.coe_mem _

theorem conj_mem (L : Fld) [NumberField L] [IsCMField L] {c g : G} (h : AutomorphicRepresentationsGL.IsCx c) (hg : g ∈ Gal L) :
    c * g * c ∈ Gal L := by
  rw [mem_gal_iff] at hg ⊢
  intro x hx
  have h1 : g (c x) = c x := hg _ (complexConj_apply_mem_cmField L h hx)
  have h2 : c (c x) = x := by
    have := congrArg (fun f : G => f x) (complexConj_mul_self₆ h); simpa using this
  simp only [AlgEquiv.mul_apply, h1, h2]

end ComplexConjugationNormalizes
end WeightedShifting
end
end
section
open CharactersWithLocalConditions NumberField
noncomputable section
namespace WeightedShifting
namespace ConjugationOpenSubgroup
variable {Mg : Type} [CommGroup Mg]

theorem th_one {L : Fld} {θ : G → Mg} (hθ : ∀ g ∈ Gal L, ∀ h ∈ Gal L, θ (g * h) = θ g * θ h) : θ 1 = 1 := by
  have := hθ 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)

theorem th_inv {L : Fld} {θ : G → Mg} (hθ : ∀ g ∈ Gal L, ∀ h ∈ Gal L, θ (g * h) = θ g * θ h) {g : G}
    (hg : g ∈ Gal L) : θ g⁻¹ = (θ g)⁻¹ := by
  have := hθ g hg g⁻¹ (inv_mem hg)
  rw [mul_inv_cancel, th_one hθ] at this
  exact (eq_inv_of_mul_eq_one_right this.symm)

def hS (L : Fld) [NumberField L] [IsCMField L] (c : G) (hc : AutomorphicRepresentationsGL.IsCx c) (θ : G → Mg)
    (hθ : ∀ g ∈ Gal L, ∀ h ∈ Gal L, θ (g * h) = θ g * θ h) : Subgroup G where
  carrier := {g | g ∈ Gal L ∧ θ g = 1 ∧ θ (c * g * c) = 1}
  one_mem' := ⟨one_mem _, th_one hθ, by rw [mul_one, ComplexConjugationNormalizes.complexConj_mul_self₆ hc, th_one hθ]⟩
  mul_mem' := by
    rintro a b ⟨ha, ha1, ha2⟩ ⟨hb, hb1, hb2⟩
    refine ⟨mul_mem ha hb, by rw [hθ a ha b hb, ha1, hb1, one_mul], ?_⟩
    have e : c * (a * b) * c = (c * a * c) * (c * b * c) := by
      rw [show (c * a * c) * (c * b * c) = c * a * (c * c) * b * c by group, ComplexConjugationNormalizes.complexConj_mul_self₆ hc]; group
    rw [e, hθ _ (ComplexConjugationNormalizes.conj_mem L hc ha) _ (ComplexConjugationNormalizes.conj_mem L hc hb), ha2, hb2, one_mul]
  inv_mem' := by
    rintro a ⟨ha, ha1, ha2⟩
    refine ⟨inv_mem ha, by rw [th_inv hθ ha, ha1, inv_one], ?_⟩
    have e : c * a⁻¹ * c = (c * a * c)⁻¹ := by
      rw [mul_inv_rev, mul_inv_rev, ComplexConjugationNormalizes.complexConj_inv_eq_self₂ hc, mul_assoc]
    rw [e, th_inv hθ (ComplexConjugationNormalizes.conj_mem L hc ha), ha2, inv_one]

theorem hS_open (L : Fld) [NumberField L] [IsCMField L] (c : G) (hc : AutomorphicRepresentationsGL.IsCx c) (θ : G → Mg)
    (hθ : ∀ g ∈ Gal L, ∀ h ∈ Gal L, θ (g * h) = θ g * θ h) (K' : Fld) (fK : FiniteDimensional ℚ K')
    (hK : ∀ g ∈ Gal L ⊓ Gal K', θ g = 1) : IsOpen (hS L c hc θ hθ : Set G) := by
  let U : Set G := ((Gal L ⊓ Gal K' : Subgroup G) : Set G)
  have oU : IsOpen U := by
    have o1 : IsOpen ((Gal L : Subgroup G) : Set G) := IntermediateField.fixingSubgroup_isOpen L
    have o2 : IsOpen ((Gal K' : Subgroup G) : Set G) := IntermediateField.fixingSubgroup_isOpen K'
    exact o1.inter o2
  have cont : Continuous fun g : G => c * g * c := (continuous_const.mul continuous_id).mul continuous_const
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_nhds_iff.2 ⟨U ∩ (fun g => c * g * c) ⁻¹' U, ?_,
    oU.inter (oU.preimage cont), ?_⟩)
  · rintro g ⟨hg, hg'⟩
    exact ⟨hg.1, hK g hg, hK _ hg'⟩
  · refine ⟨one_mem (Gal L ⊓ Gal K'), ?_⟩
    show c * 1 * c ∈ Gal L ⊓ Gal K'
    rw [mul_one, ComplexConjugationNormalizes.complexConj_mul_self₆ hc]; exact one_mem _

theorem exK (L : Fld) [NumberField L] [IsCMField L] (c : G) (hc : AutomorphicRepresentationsGL.IsCx c) (θ : G → Mg)
    (hθ : ∀ g ∈ Gal L, ∀ h ∈ Gal L, θ (g * h) = θ g * θ h)
    (hK' : ∃ K' : Fld, FiniteDimensional ℚ K' ∧ ∀ g ∈ Gal L ⊓ Gal K', θ g = 1) :
    ∃ K : Fld, FiniteDimensional ℚ K ∧ (∀ g ∈ Gal L, ∀ g' ∈ Gal L, g * g' * g⁻¹ * g'⁻¹ ∈ Gal K) ∧
      ∀ g ∈ Gal L ⊓ Gal K, θ g = 1 ∧ θ (c * g * c) = 1 := by
  obtain ⟨K', fK, hK⟩ := hK'
  have op := hS_open L c hc θ hθ K' fK hK
  let H : ClosedSubgroup G := ⟨hS L c hc θ hθ, Subgroup.isClosed_of_isOpen _ op⟩
  have fix : (IntermediateField.fixedField H.1).fixingSubgroup = hS L c hc θ hθ :=
    InfiniteGalois.fixingSubgroup_fixedField H
  have gal : Gal (IntermediateField.fixedField H.1) = hS L c hc θ hθ := fix
  refine ⟨IntermediateField.fixedField H.1, ?_, ?_, ?_⟩
  · apply (InfiniteGalois.isOpen_iff_finite _).1
    rw [fix]; exact op
  · intro g hg g' hg'
    rw [gal]
    have mem : ∀ x ∈ Gal L, ∀ y ∈ Gal L, θ (x * y * x⁻¹ * y⁻¹) = 1 := fun x hx y hy => by
      rw [hθ _ (mul_mem (mul_mem hx hy) (inv_mem hx)) _ (inv_mem hy), hθ _ (mul_mem hx hy) _ (inv_mem hx),
        hθ _ hx _ hy, th_inv hθ hx, th_inv hθ hy, mul_right_comm (θ x), mul_inv_cancel, one_mul, mul_inv_cancel]
    refine ⟨mul_mem (mul_mem (mul_mem hg hg') (inv_mem hg)) (inv_mem hg'), mem g hg g' hg', ?_⟩
    have e : c * (g * g' * g⁻¹ * g'⁻¹) * c =
        (c * g * c) * (c * g' * c) * (c * g * c)⁻¹ * (c * g' * c)⁻¹ := by
      simp only [mul_inv_rev, ComplexConjugationNormalizes.complexConj_inv_eq_self₂ hc]
      have := ComplexConjugationNormalizes.complexConj_mul_self₆ hc
      simp only [mul_assoc]
      simp only [← mul_assoc c c, this, one_mul]
    rw [e]
    exact mem _ (ComplexConjugationNormalizes.conj_mem L hc hg) _ (ComplexConjugationNormalizes.conj_mem L hc hg')
  · rintro g ⟨-, hg⟩
    rw [gal] at hg
    exact ⟨hg.2.1, hg.2.2⟩

end ConjugationOpenSubgroup
end WeightedShifting
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing
noncomputable section
namespace WeightedShifting
namespace IntegerRingResidueNorm
variable {l : ℕ} [Fact l.Prime]

theorem mem_Ol_iff_norm_le_one₄ (x : Ql l) : x ∈ Ol l ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe]; rfl

theorem norm_le (r : Ol l) : ‖(r : Ql l)‖ ≤ 1 := (mem_Ol_iff_norm_le_one₄ _).1 r.2

theorem isUnit_iff (r : Ol l) : IsUnit r ↔ ‖(r : Ql l)‖ = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 := norm_le (u : Ol l)
    have h2 := norm_le ((u⁻¹ : (Ol l)ˣ) : Ol l)
    have e : ((u : Ol l) : Ql l) * (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = 1 := by
      have := congrArg (fun x : Ol l => (x : Ql l)) u.mul_inv
      simp only [OneMemClass.coe_one] at this
      exact this
    have e2 := congrArg norm e
    rw [norm_mul, norm_one] at e2
    nlinarith [norm_nonneg ((u : Ol l) : Ql l), norm_nonneg (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l)]
  · intro h
    have h0 : (r : Ql l) ≠ 0 := by intro e; rw [e, norm_zero] at h; exact zero_ne_one h
    have hi : (r : Ql l)⁻¹ ∈ Ol l := (mem_Ol_iff_norm_le_one₄ _).2 (by rw [norm_inv, h, inv_one])
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩

theorem res_eq_zero_iff (r : Ol l) : residue (Ol l) r = 0 ↔ ‖(r : Ql l)‖ < 1 := by
  rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, isUnit_iff]
  exact ⟨fun h => lt_of_le_of_ne (norm_le r) h, fun h => ne_of_lt h⟩

theorem norm_nat_one {n : ℕ} (hn : l.Coprime n) : ‖(n : Ql l)‖ = 1 := by
  have : ((n : ℚ_[l]) : Ql l) = (n : Ql l) := map_natCast _ n
  rw [← this, PadicAlgCl.norm_extends]
  exact Padic.norm_natCast_eq_one_iff.2 hn

end IntegerRingResidueNorm
end WeightedShifting
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing Finset
noncomputable section
namespace WeightedShifting
namespace CloseRootsOfUnity
variable {l : ℕ} [Fact l.Prime]

theorem norm_geom_le (w : Ql l) (hw : ‖w‖ = 1) (k : ℕ) : ‖∑ i ∈ range k, w ^ i‖ ≤ 1 :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
    rw [norm_pow, hw, one_pow]

theorem norm_pow_sub_le (w : Ql l) (hw : ‖w‖ = 1) (k : ℕ) : ‖w ^ k - 1‖ ≤ ‖w - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  have := norm_geom_le w hw k
  nlinarith [norm_nonneg (w - 1), norm_nonneg (∑ i ∈ range k, w ^ i)]

theorem eq_one_of_close {n : ℕ} (hn : 0 < n) (hn1 : ‖(n : Ql l)‖ = 1) (w : Ql l) (hw : w ^ n = 1)
    (hc : ‖w - 1‖ < 1) : w = 1 := by
  by_contra hne
  have w1 : ‖w‖ = 1 := by
    have := congrArg norm hw
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) hn.ne').1 this
  have hs : ∑ i ∈ range n, w ^ i = 0 := by
    have := geom_sum_mul w n
    rw [hw, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)
  have e : ∑ i ∈ range n, (w ^ i - 1) = -(n : Ql l) := by
    rw [sum_sub_distrib, hs]; simp
  have le : ‖∑ i ∈ range n, (w ^ i - 1)‖ ≤ ‖w - 1‖ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => norm_pow_sub_le w w1 i
  rw [e, norm_neg, hn1] at le
  linarith

theorem roots_fam {l₂ : ℕ} (hp : l₂.Prime) (hl : l₂ ≠ l) : ∃ f : Fin l₂ → (Ol l)ˣ,
    (∀ k, f k ^ l₂ = 1) ∧ Function.Injective (fun k => residue (Ol l) (f k : Ol l)) := by
  have : NeZero ((l₂ : ℕ) : Ql l) := ⟨by exact_mod_cast hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Ql l) l₂
  have w1 : ‖ζ‖ = 1 := by
    have := congrArg norm hζ.pow_eq_one
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hp.ne_zero).1 this
  have hm : ζ ∈ Ol l := (IntegerRingResidueNorm.mem_Ol_iff_norm_le_one₄ ζ).2 w1.le
  let u : (Ol l)ˣ := ((IntegerRingResidueNorm.isUnit_iff ⟨ζ, hm⟩).2 w1).unit
  have hu : ∀ k : ℕ, (((u ^ k : (Ol l)ˣ) : Ol l) : Ql l) = ζ ^ k := fun k => by
    simp [u]
  have n1 : ‖(l₂ : Ql l)‖ = 1 := IntegerRingResidueNorm.norm_nat_one
    ((Nat.coprime_primes (Fact.out : l.Prime) hp).2 (Ne.symm hl))
  refine ⟨fun k => u ^ (k : ℕ), fun k => ?_, fun a b hab => ?_⟩
  · apply Units.ext; apply Subtype.ext
    rw [← pow_mul, hu, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]; rfl
  · simp only at hab
    have h0 : residue (Ol l) ((u ^ (a : ℕ) : (Ol l)ˣ) - (u ^ (b : ℕ) : (Ol l)ˣ) : Ol l) = 0 := by
      rw [map_sub, hab, sub_self]
    rw [IntegerRingResidueNorm.res_eq_zero_iff] at h0
    push_cast at h0
    have hu1 := hu 1
    simp only [pow_one] at hu1
    rw [hu1] at h0
    have zb : ζ ^ (b : ℕ) ≠ 0 := pow_ne_zero _ (by rintro rfl; simp at w1)
    have nb : ‖ζ ^ (b : ℕ)‖ = 1 := by rw [norm_pow, w1, one_pow]
    have e := eq_one_of_close hp.pos n1 (ζ ^ (a : ℕ) * (ζ ^ (b : ℕ))⁻¹) (by
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm (a : ℕ), mul_comm (b : ℕ), pow_mul, pow_mul,
        hζ.pow_eq_one, one_pow, one_pow, inv_one, mul_one]) (by
      rw [show ζ ^ (a : ℕ) * (ζ ^ (b : ℕ))⁻¹ - 1 = (ζ ^ (a : ℕ) - ζ ^ (b : ℕ)) * (ζ ^ (b : ℕ))⁻¹ by
        field_simp, norm_mul, norm_inv, nb, inv_one, mul_one]; exact h0)
    have e2 : ζ ^ (a : ℕ) = ζ ^ (b : ℕ) := by
      have := congrArg (· * ζ ^ (b : ℕ)) e
      simpa [zb] using this
    exact Fin.ext (hζ.pow_inj a.2 b.2 e2)

end CloseRootsOfUnity
end WeightedShifting
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing Finset Polynomial
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ResidueEigenvalueRoots
variable {l m : ℕ} [Fact l.Prime]

theorem red_eq_one (M : Matrix (Fin m) (Fin m) (Ol l))
    (h : ∀ i j, ‖(M.map (algebraMap (Ol l) (Ql l)) - 1) i j‖ < 1) : M.map (residue (Ol l)) = 1 := by
  ext i j
  have hij := h i j
  have e : residue (Ol l) (M i j - (1 : Matrix (Fin m) (Fin m) (Ol l)) i j) = 0 := by
    rw [IntegerRingResidueNorm.res_eq_zero_iff]
    convert hij using 2
    rw [Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [map_sub, sub_eq_zero] at e
  rw [Matrix.map_apply, e, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem eig_res (M : Matrix (Fin m) (Fin m) (Ol l)) (α : Ql l)
    (hα : (M.map (algebraMap (Ol l) (Ql l))).charpoly.IsRoot α) :
    ∃ a : Ol l, (a : Ql l) = α ∧ residue (Ol l) a ∈ (M.map (residue (Ol l))).charpoly.roots := by
  rw [Matrix.charpoly_map] at hα
  have hi : IsIntegral (Ol l) α := ⟨M.charpoly, M.charpoly_monic, by
    rw [eval₂_eq_eval_map]; exact hα⟩
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  refine ⟨a, rfl, ?_⟩
  have h0 : M.charpoly.eval a = 0 := by
    apply Subtype.val_injective
    have := hα.eq_zero
    rw [eval_map, eval₂_at_apply] at this
    exact this
  rw [Matrix.charpoly_map, mem_roots (M.charpoly_monic.map _).ne_zero, IsRoot.def, eval_map,
    eval₂_at_apply, h0, map_zero]

theorem card_charpoly_roots_toFinset_le (M : Matrix (Fin m) (Fin m) (kl l)) : M.charpoly.roots.toFinset.card ≤ m := by
  refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem choose_z {l₂ : ℕ} (hp : l₂.Prime) (hl : l₂ ≠ l) (hm : m ^ 2 < l₂)
    (M₁ M₂ : Matrix (Fin m) (Fin m) (kl l)) (u : kl l) : ∃ z : (Ol l)ˣ, z ^ l₂ = 1 ∧
      ∀ a ∈ M₁.charpoly.roots, ∀ b ∈ M₂.charpoly.roots, a * b * u ≠ residue (Ol l) (z : Ol l) := by
  obtain ⟨f, hf, inj⟩ := CloseRootsOfUnity.roots_fam (l := l) hp hl
  let W := (M₁.charpoly.roots.toFinset ×ˢ M₂.charpoly.roots.toFinset).image (fun p => p.1 * p.2 * u)
  let T := (univ : Finset (Fin l₂)).image (fun k => residue (Ol l) (f k : Ol l))
  have hW : W.card < T.card := by
    rw [Finset.card_image_of_injective _ inj, card_univ, Fintype.card_fin]
    refine lt_of_le_of_lt (card_image_le.trans ?_) hm
    rw [card_product, sq]
    exact Nat.mul_le_mul (card_charpoly_roots_toFinset_le M₁) (card_charpoly_roots_toFinset_le M₂)
  obtain ⟨e, he, hnot⟩ := exists_mem_notMem_of_card_lt_card hW
  obtain ⟨k, -, rfl⟩ := mem_image.1 he
  refine ⟨f k, hf k, fun a ha b hb hab => hnot (mem_image.2 ⟨(a, b), ?_, hab⟩)⟩
  exact mem_product.2 ⟨Multiset.mem_toFinset.2 ha, Multiset.mem_toFinset.2 hb⟩

end ResidueEigenvalueRoots
end WeightedShifting
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing NumberField
noncomputable section
namespace WeightedShifting
namespace ResidueSeparationNorm
variable {l m : ℕ} [Fact l.Prime]

theorem mem_gal_kp_of_isCx (L : Fld) {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) : c ∈ Gal (PolarisedDeformation.kp L) := by
  rw [ComplexConjugationNormalizes.mem_gal_iff]
  intro x hx
  exact (IntermediateField.mem_fixedField_iff _ _).1 hx.2 c (Subgroup.subset_closure hc)

theorem gal_le {L M : Fld} (h : L ≤ M) {g : G} (hg : g ∈ Gal M) : g ∈ Gal L := by
  rw [ComplexConjugationNormalizes.mem_gal_iff] at hg ⊢
  exact fun x hx => hg x (h hx)

theorem fin_step (a b : Ol l) (z u₀ : (Ol l)ˣ)
    (hne : residue (Ol l) a * residue (Ol l) b * residue (Ol l) (u₀ : Ol l) ≠ residue (Ol l) (z : Ol l)) :
    ‖(a : Ql l) * (b : Ql l) * (((z⁻¹ * u₀ : (Ol l)ˣ) : Ol l) : Ql l) - 1‖ = 1 := by
  have e : (a : Ql l) * (b : Ql l) * (((z⁻¹ * u₀ : (Ol l)ˣ) : Ol l) : Ql l) - 1 =
      ((a * b * ((z⁻¹ * u₀ : (Ol l)ˣ) : Ol l) - 1 : Ol l) : Ql l) := by push_cast; rfl
  rw [e]
  refine le_antisymm (IntegerRingResidueNorm.norm_le _) (not_lt.1 fun hlt => hne ?_)
  rw [← IntegerRingResidueNorm.res_eq_zero_iff, map_sub, map_one, sub_eq_zero, map_mul, map_mul, Units.val_mul, map_mul] at hlt
  have hz : residue (Ol l) (z : Ol l) * residue (Ol l) ((z⁻¹ : (Ol l)ˣ) : Ol l) = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  linear_combination residue (Ol l) (z : Ol l) * hlt -
    residue (Ol l) a * residue (Ol l) b * residue (Ol l) (u₀ : Ol l) * hz

end ResidueSeparationNorm
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open NormFunctor (LvJ)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace GenericValueCongruence
def val {L : Fld} [NumberField L] [IsCMField L] {l m : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π' : AutomorphicRepresentationsGL.Cusp L (Fin m))
    (A B' : ℕ) (cv : Pl L → (Ol l)ˣ) (ℓ : ℕ) : Ql l :=
  thS ι π' 0 ∅ (genAll l m 0 A B' ∅ Fin.elim0 cv ℓ)
def Indep : Prop := ∀ (m A B' : ℕ) (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ)
  (π' : AutomorphicRepresentationsGL.Cusp L (Fin m)) (cv : Pl L → (Ol l)ˣ) (ℓ q : ℕ) (S' : Finset (Pl L)) (w : Fin q → Pl L), ℓ.Prime →
  (∀ v ∈ S', (ℓ : 𝓞 L) ∉ v.asIdeal) → thS ι π' q S' (genAll l m q A B' S' w cv ℓ) = val ι π' A B' cv ℓ
def Good {L : Fld} [NumberField L] (l l₂ : ℕ) (S : Finset (Pl L)) (q₂ : Pl L) (ℓ₀ : ℕ) : Prop :=
  ℓ₀.Prime ∧ MiddleDegreeVanishing.SplitsCompletelyIn L ℓ₀ ∧ ¬ ℓ₀ ∣ l * l₂ ∧ ∀ v ∈ insert q₂ S, (ℓ₀ : 𝓞 L) ∉ v.asIdeal
def Hyp (m A : ℕ) (iw : Prop) (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime]
  (ι : Ql l ≃+* ℂ) (wt : (L →+* ℂ) → Fin m → ℤ) (J : LvJ L m) (S : Finset (Pl L)) (E₀ : Fld) (R' : Rep m (Ol l))
  (π' : AutomorphicRepresentationsGL.Cusp L (Fin m)) (cv : Pl L → (Ol l)ˣ) (θ : G → (Ol l)ˣ) (q₂ : Pl L) (l₂ : ℕ) : Prop :=
  InitialGaloisDatum ι iw A wt J S E₀ R' π' ∧ 0 < l₂ ∧
  (∀ w, cv w ^ l₂ = 1) ∧ (∀ w P φ, w ≠ q₂ → TameTaylorWilesSystems.Ov w P → IsFrob L P φ → cv w = θ φ⁻¹) ∧
  (∀ g ∈ Gal L, ∀ h ∈ Gal L, θ (g * h) = θ g * θ h) ∧ (∃ K' : Fld, FiniteDimensional ℚ K' ∧ ∀ g ∈ Gal L ⊓ Gal K', θ g = 1)
def ExistsPrimeNonzeroGenericValue : Prop := ∀ (m A B' : ℕ) (iw : Prop) (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime]
  (ι : Ql l ≃+* ℂ) (wt : (L →+* ℂ) → Fin m → ℤ) (J : LvJ L m) (S : Finset (Pl L)) (E₀ : Fld) (R' : Rep m (Ol l))
  (π' : AutomorphicRepresentationsGL.Cusp L (Fin m)) (cv : Pl L → (Ol l)ˣ) (θ : G → (Ol l)ˣ) (q₂ : Pl L) (l₂ : ℕ),
  Hyp m A iw L l ι wt J S E₀ R' π' cv θ q₂ l₂ → ∃ ℓ₀, Good l l₂ S q₂ ℓ₀ ∧ val ι π' A B' cv ℓ₀ ≠ 0
def Cong : Prop := ∀ (m A B' : ℕ) (iw : Prop) (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime]
  (ι : Ql l ≃+* ℂ) (wt : (L →+* ℂ) → Fin m → ℤ) (J : LvJ L m) (S : Finset (Pl L)) (E₀ : Fld) (R' : Rep m (Ol l))
  (π' : AutomorphicRepresentationsGL.Cusp L (Fin m)) (cv : Pl L → (Ol l)ˣ) (θ : G → (Ol l)ˣ) (q₂ : Pl L) (l₂ : ℕ),
  Hyp m A iw L l ι wt J S E₀ R' π' cv θ q₂ l₂ → ∀ ℓ₀, Good l l₂ S q₂ ℓ₀ → ∀ (k : ℕ) (bad : Finset ℕ),
  ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∉ bad ∧ MiddleDegreeVanishing.SplitsCompletelyIn L ℓ ∧ ((l : ℤ) ^ k ∣ (ℓ : ℤ) - ℓ₀) ∧
    ‖val ι π' A B' cv ℓ - val ι π' A B' cv ℓ₀‖ ≤ ‖(l : Ql l)‖ ^ k
end GenericValueCongruence
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace GenericValueIndependence
open TwistedSatakeEvaluation GenericElementFinitePlaces GenericResultantEquality
variable {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {m : ℕ}
def fa (ι : Ql l ≃+* ℂ) (π' : AutomorphicRepresentationsGL.Cusp L (Fin m)) : Pl L → ℕ → Bool → Ql l := fun w i b =>
  if h : cP w ≠ w ∧ i ≤ m then thP l ι m ∅ π' (X (⟨w, Finset.notMem_empty w, h.1⟩, ⟨i, Nat.lt_succ_of_le h.2⟩, b)) else 0
def fb (ι : Ql l ≃+* ℂ) (π' : AutomorphicRepresentationsGL.Cusp L (Fin m)) (cv : Pl L → (Ol l)ˣ) : Pl L → ℕ → Bool → Ql l := fun w i b =>
  algebraMap (Ol l) (Ql l) ((cv w ^ (if b then ((i : ℕ) : ℤ) else -((i : ℕ) : ℤ)) : (Ol l)ˣ) : Ol l) * fa ι π' w i b

theorem thP_X (ι : Ql l ≃+* ℂ) (π' : AutomorphicRepresentationsGL.Cusp L (Fin m)) (S' : Finset (Pl L)) (x : IxG m S') :
    thP l ι m S' π' (X x) = fa ι π' x.1.1 x.2.1 x.2.2 := by
  obtain ⟨⟨w, hw1, hw2⟩, i, b⟩ := x
  simp only [fa]
  rw [dif_pos ⟨hw2, Nat.lt_succ_iff.1 i.2⟩]
  simp [thP]

theorem thS_comp_rename_inl (ι : Ql l ≃+* ℂ) (π' : AutomorphicRepresentationsGL.Cusp L (Fin m)) (q : ℕ) (S' : Finset (Pl L)) :
    (thS ι π' q S').comp (rename Sum.inl) = evG m S' (fa ι π') := by
  apply MvPolynomial.algHom_ext; intro x
  simp only [AlgHom.comp_apply, rename_X, thS, aeval_X, Sum.elim_inl, evG]
  exact thP_X ι π' S' x

theorem thS_comp_heckeOperatorScaling (ι : Ql l ≃+* ℂ) (π' : AutomorphicRepresentationsGL.Cusp L (Fin m)) (cv : Pl L → (Ol l)ˣ) (q : ℕ) (S' : Finset (Pl L))
    (w : Fin q → Pl L) : (thS ι π' q S').comp ((heckeOperatorScaling l m q S' w cv).comp (rename Sum.inl)) = evG m S' (fb ι π' cv) := by
  apply MvPolynomial.algHom_ext; intro x
  simp only [AlgHom.comp_apply, rename_X, heckeOperatorScaling, thS, aeval_X, Sum.elim_inl, evG, map_mul, aeval_C, fb]
  rw [thP_X ι π' S' x]

theorem thS_generic_element_eq (ι : Ql l ≃+* ℂ) (π' : AutomorphicRepresentationsGL.Cusp L (Fin m)) (A B' : ℕ) (cv : Pl L → (Ol l)ˣ) (ℓ q : ℕ)
    (S' : Finset (Pl L)) (w : Fin q → Pl L) :
    thS ι π' q S' (genAll l m q A B' S' w cv ℓ) =
      ∏ j ∈ (Finset.Icc (-((B' + A + 3 * m + 1 : ℕ) : ℤ)) (B' + A + 3 * m + 1 : ℕ)).filter (OkJ m A (B' + A + 3 * m + 1)),
        (evG m S' (fa ι π') (twistedSatakeGeneric l m S' j ℓ * twistedBlockResultant l m S' j ℓ) *
          evG m S' (fb ι π' cv) (twistedSatakeGeneric l m S' j ℓ * twistedBlockResultant l m S' j ℓ)) := by
  unfold genAll
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_mul]
  congr 1
  · exact AlgHom.congr_fun (thS_comp_rename_inl ι π' q S') _
  · exact AlgHom.congr_fun (thS_comp_heckeOperatorScaling ι π' cv q S' w) _

theorem indep_holds : GenericValueCongruence.Indep := by
  intro m A B' L _ _ l _ ι π' cv ℓ q S' w hℓ hS
  unfold GenericValueCongruence.val
  rw [thS_generic_element_eq, thS_generic_element_eq]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [gr_eq S' (fa ι π') j ℓ hℓ hS, gr_eq S' (fb ι π' cv) j ℓ hℓ hS]
end GenericValueIndependence
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace AuxiliaryPrimeNonDivisibility
theorem norm_prime_lt_one_Ql (l : ℕ) [Fact l.Prime] : ‖(l : Ql l)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[l] _), PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one

theorem norm_keep {l : ℕ} [Fact l.Prime] (x y : Ql l) (N c : ℕ) (hN : ‖(l : Ql l)‖ ^ N < ‖y‖) (hc : N ≤ c)
    (h : ‖x - y‖ ≤ ‖(l : Ql l)‖ ^ (c + 1)) : ‖(l : Ql l)‖ ^ c ≤ ‖x‖ := by
  have h1 : ‖(l : Ql l)‖ ^ (c + 1) ≤ ‖(l : Ql l)‖ ^ N :=
    pow_le_pow_of_le_one (norm_nonneg _) (norm_prime_lt_one_Ql l).le (by omega)
  have hlt : ‖x - y‖ < ‖y‖ := lt_of_le_of_lt (h.trans h1) hN
  have hy : ‖y‖ ≤ ‖x‖ := by
    have := IsUltrametricDist.norm_add_le_max x (y - x)
    rw [add_sub_cancel, norm_sub_rev] at this
    rcases le_max_iff.1 this with h2 | h2
    · exact h2
    · exact absurd h2 (not_le.2 hlt)
  exact (pow_le_pow_of_le_one (norm_nonneg _) (norm_prime_lt_one_Ql l).le hc).trans (hN.le.trans hy)

theorem not_pow_dvd_pow_sub_one_of_congr (l ℓ ℓ₀ c m k : ℕ) (hl : 2 ≤ l) (h₀ : 2 ≤ ℓ₀) (hc : ℓ₀ ^ (2 * m) ≤ c) (hk : 0 < k) (hkm : k ≤ m)
    (hd : (l : ℤ) ^ (c + 1) ∣ (ℓ : ℤ) - ℓ₀) (hℓ : 1 ≤ ℓ) : ¬ l ^ (c + 1) ∣ ℓ ^ (2 * k) - 1 := by
  intro h
  have h1 : (l : ℤ) ^ (c + 1) ∣ (ℓ : ℤ) ^ (2 * k) - 1 := by
    have := Int.natCast_dvd_natCast.2 h
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hℓ)] at this
    push_cast at this
    exact this
  have h2 : (l : ℤ) ^ (c + 1) ∣ (ℓ : ℤ) ^ (2 * k) - (ℓ₀ : ℤ) ^ (2 * k) := dvd_trans hd (sub_dvd_pow_sub_pow _ _ _)
  have h3 : (l : ℤ) ^ (c + 1) ∣ (ℓ₀ : ℤ) ^ (2 * k) - 1 := by
    have := dvd_sub h1 h2
    rwa [show (ℓ : ℤ) ^ (2 * k) - 1 - ((ℓ : ℤ) ^ (2 * k) - (ℓ₀ : ℤ) ^ (2 * k)) = (ℓ₀ : ℤ) ^ (2 * k) - 1 by ring] at this
  have h4 : 2 ≤ ℓ₀ ^ (2 * k) := le_trans h₀ (Nat.le_self_pow (by omega) _)
  have h5 : ℓ₀ ^ (2 * k) ≤ ℓ₀ ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
  have h6 : c + 1 < l ^ (c + 1) := Nat.lt_pow_self (by omega)
  have hpos : (0 : ℤ) < (ℓ₀ : ℤ) ^ (2 * k) - 1 := by
    have : ((2 : ℕ) : ℤ) ≤ ((ℓ₀ ^ (2 * k) : ℕ) : ℤ) := Int.ofNat_le.2 h4
    push_cast at this; linarith
  have hle := Int.le_of_dvd hpos h3
  have : ((ℓ₀ ^ (2 * k) : ℕ) : ℤ) < ((l ^ (c + 1) : ℕ) : ℤ) := Int.ofNat_lt.2 (by omega)
  push_cast at this
  linarith
end AuxiliaryPrimeNonDivisibility

open GenericValueCongruence AuxiliaryPrimeNonDivisibility in
theorem genBd_of (hI : Indep) (hN : ExistsPrimeNonzeroGenericValue) (hC : Cong) : GenBd := by
  intro m A B' iw L _ _ l _ ι wt J S E₀ R' π' cv θ q₂ l₂ hS hl₂ hcv hfr hmul hK
  have H : Hyp m A iw L l ι wt J S E₀ R' π' cv θ q₂ l₂ := ⟨hS, hl₂, hcv, hfr, hmul, hK⟩
  obtain ⟨ℓ₀, hg, hne⟩ := hN m A B' iw L l ι wt J S E₀ R' π' cv θ q₂ l₂ H
  obtain ⟨N, hN'⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hne) (norm_prime_lt_one_Ql l)
  refine ⟨N + ℓ₀ ^ (2 * m), fun bad => ?_⟩
  obtain ⟨ℓ, hp, hb, hsp, hd, hcl⟩ :=
    hC m A B' iw L l ι wt J S E₀ R' π' cv θ q₂ l₂ H ℓ₀ hg (N + ℓ₀ ^ (2 * m) + 1) bad
  refine ⟨ℓ, hp, hb, hsp, fun k hk hkm => not_pow_dvd_pow_sub_one_of_congr l ℓ ℓ₀ _ m k (Fact.out : l.Prime).two_le hg.1.two_le
    (by omega) hk hkm hd hp.one_lt.le, fun q S' w hS' => ?_⟩
  rw [hI m A B' L l ι π' cv ℓ q S' w hp hS']
  exact norm_keep _ _ N _ hN' (by omega) hcl
end WeightedShifting
end
end
section
namespace WeightedShifting
namespace GenericElementBound
theorem genBd_of_nonzero_value_of_congruence (hN : GenericValueCongruence.ExistsPrimeNonzeroGenericValue) (hC : GenericValueCongruence.Cong) : GenBd :=
  genBd_of GenericValueIndependence.indep_holds hN hC
end GenericElementBound
end WeightedShifting
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing NumberField
noncomputable section
namespace WeightedShifting
namespace ConjugationSeparatingElement

theorem part2 (L : Fld) [NumberField L] [IsCMField L] (l m l₂ : ℕ) [Fact l.Prime] (R' : Rep m (Ol l)) (M : Fld)
    (c h : G) (θ : G → (Ol l)ˣ) (hc : AutomorphicRepresentationsGL.IsCx c) (hGal : CharactersWithLocalConditions.GalOver (PolarisedDeformation.kp L) M) (hLM : L ≤ M)
    (hR : IsRep (Gal L) R') (hM : ∀ g ∈ Gal M, ∀ i j, ‖((AutomorphyLiftingStatement.gen R' g).val - 1) i j‖ < 1)
    (hh : h ∈ FramedDeformation.CyclotomicTowerGroup l L) (hp : l₂.Prime) (hm : m ^ 2 < l₂) (hl : l₂ ≠ l)
    (hθ : ∀ g ∈ Gal L, ∀ h ∈ Gal L, θ (g * h) = θ g * θ h)
    (hz : ∀ z₁ z₂ : (Ol l)ˣ, z₁ ^ l₂ = 1 → z₂ ^ l₂ = 1 → ∃ g ∈ Gal M ⊓ FramedDeformation.CyclotomicTowerGroup l L, θ g = z₁ ∧ θ (c * g * c⁻¹) = z₂) :
    ∃ h' ∈ FramedDeformation.CyclotomicTowerGroup l L, h⁻¹ * h' ∈ Gal M ∧ ∀ g ∈ Gal L, h'⁻¹ * g ∈ Gal M → θ (h'⁻¹ * g) = 1 →
      θ (c * (h'⁻¹ * g) * c) = 1 → SepAt R' θ c g := by
  have hL : ∀ {g}, g ∈ Gal M → g ∈ Gal L := fun hg => ResidueSeparationNorm.gal_le hLM hg
  have hcM : ∀ {g}, g ∈ Gal M → c * g * c ∈ Gal M := fun hg => by
    have := hGal.2 c (ResidueSeparationNorm.mem_gal_kp_of_isCx L hc) _ hg
    rwa [ComplexConjugationNormalizes.complexConj_inv_eq_self₂ hc] at this
  have hhL : h ∈ Gal L := by unfold FramedDeformation.CyclotomicTowerGroup at hh; exact (Subgroup.mem_inf.1 hh).1
  have hred : ∀ s ∈ Gal M, (R' s).val.map (residue (Ol l)) = 1 := fun s hs =>
    ResidueEigenvalueRoots.red_eq_one _ (hM s hs)
  have hmul : ∀ s ∈ Gal M, ∀ k ∈ Gal L, (R' (s * k)).val.map (residue (Ol l)) = (R' k).val.map (residue (Ol l)) := by
    intro s hs k hk
    rw [hR.1 s (hL hs) k hk, Units.val_mul, Matrix.map_mul, hred s hs, one_mul]
  obtain ⟨z, hz1, hzW⟩ := ResidueEigenvalueRoots.choose_z hp hl hm ((R' h⁻¹).val.map (residue (Ol l)))
    ((R' (c * h⁻¹ * c)).val.map (residue (Ol l))) (residue (Ol l) ((θ h⁻¹ * θ (c * h⁻¹ * c) : (Ol l)ˣ) : Ol l))
  obtain ⟨y, hy, hy1, hy2⟩ := hz z 1 hz1 (one_pow _)
  have hyM := (Subgroup.mem_inf.1 hy).1
  have hyH := (Subgroup.mem_inf.1 hy).2
  rw [ComplexConjugationNormalizes.complexConj_inv_eq_self₂ hc] at hy2
  refine ⟨h * y, mul_mem hh hyH, by rw [inv_mul_cancel_left]; exact hyM, ?_⟩
  intro g hg hx hx1 hx2 α β hα hβ
  have hxL := hL hx
  have hyL := hL hyM
  have gx : g = h * y * ((h * y)⁻¹ * g) := by rw [mul_inv_cancel_left]
  have hs : ((h * y)⁻¹ * g)⁻¹ * y⁻¹ ∈ Gal M := mul_mem (inv_mem hx) (inv_mem hyM)
  have e1 : g⁻¹ = (((h * y)⁻¹ * g)⁻¹ * y⁻¹) * h⁻¹ := by
    conv_lhs => rw [gx]
    group
  have e2 : c * g⁻¹ * c = (c * (((h * y)⁻¹ * g)⁻¹ * y⁻¹) * c) * (c * h⁻¹ * c) := by
    rw [e1, show (c * (((h * y)⁻¹ * g)⁻¹ * y⁻¹) * c) * (c * h⁻¹ * c) =
      c * (((h * y)⁻¹ * g)⁻¹ * y⁻¹) * (c * c) * h⁻¹ * c by group, ComplexConjugationNormalizes.complexConj_mul_self₆ hc, mul_one]
    group
  obtain ⟨a, rfl, ha⟩ := ResidueEigenvalueRoots.eig_res (R' g⁻¹).val α hα
  obtain ⟨b, rfl, hb⟩ := ResidueEigenvalueRoots.eig_res (R' (c * g⁻¹ * c)).val β hβ
  rw [e1, hmul _ hs _ (inv_mem hhL)] at ha
  rw [e2, hmul _ (hcM hs) _ (ComplexConjugationNormalizes.conj_mem L hc (inv_mem hhL))] at hb
  have t1 : θ g⁻¹ = z⁻¹ * θ h⁻¹ := by
    rw [e1, hθ _ (hL hs) _ (inv_mem hhL), hθ _ (inv_mem hxL) _ (inv_mem hyL),
      ConjugationOpenSubgroup.th_inv hθ hxL, ConjugationOpenSubgroup.th_inv hθ hyL, hx1, hy1, inv_one, one_mul]
  have t2 : θ (c * g⁻¹ * c) = θ (c * h⁻¹ * c) := by
    have e3 : c * (((h * y)⁻¹ * g)⁻¹ * y⁻¹) * c = (c * ((h * y)⁻¹ * g) * c)⁻¹ * (c * y * c)⁻¹ := by
      rw [show (c * ((h * y)⁻¹ * g) * c)⁻¹ * (c * y * c)⁻¹ =
        c⁻¹ * ((h * y)⁻¹ * g)⁻¹ * (c⁻¹ * c⁻¹) * y⁻¹ * c⁻¹ by group, ComplexConjugationNormalizes.complexConj_inv_eq_self₂ hc, ComplexConjugationNormalizes.complexConj_mul_self₆ hc, mul_one]
      group
    have m1 := ComplexConjugationNormalizes.conj_mem L hc hxL
    have m2 := ComplexConjugationNormalizes.conj_mem L hc hyL
    rw [e2, hθ _ (hL (hcM hs)) _ (ComplexConjugationNormalizes.conj_mem L hc (inv_mem hhL)), e3,
      hθ _ (inv_mem m1) _ (inv_mem m2), ConjugationOpenSubgroup.th_inv hθ m1, ConjugationOpenSubgroup.th_inv hθ m2, hx2, hy2,
      inv_one, one_mul, one_mul]
  have ht : θ g⁻¹ * θ (c * g⁻¹ * c) = z⁻¹ * (θ h⁻¹ * θ (c * h⁻¹ * c)) := by
    rw [t1, t2, mul_assoc]
  rw [ht]
  exact ResidueSeparationNorm.fin_step a b z _ (hzW _ ha _ hb)

end ConjugationSeparatingElement

theorem sepTh_holds : SepTh := by
  intro L _ _ l m l₂ _ R' M c h θ hc _ hGal hLM hR hM hh hp hm hl hθ _ hK' hz
  exact ⟨ConjugationOpenSubgroup.exK L c hc θ hθ hK', ConjugationSeparatingElement.part2 L l m l₂ R' M c h θ hc hGal hLM hR hM hh hp hm hl hθ hz⟩

end WeightedShifting

end
end
