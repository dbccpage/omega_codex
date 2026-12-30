import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.OpenSubgroups
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.InnerNormalCore
open PolarisedDeformation DworkFamily DworkFamily.R

section core
variable {L : Fld} {S : Sg (kp L)}

def ConstantFieldGaloisPreimage (L : Fld) (S : Sg (kp L)) : Subgroup (FunctionFieldGaloisGroup (kp L)) := (Gal L).comap S.σ

theorem core_mem (hC : CM (kp L) L) {U : Subgroup (FunctionFieldGaloisGroup (kp L))}
    (hn : ∀ g h, S.σ g ∈ Gal L → h ∈ U → g * h * g⁻¹ ∈ U) {h : FunctionFieldGaloisGroup (kp L)} (hh : h ∈ U)
    (hs : ∀ b, S.σ b ∉ Gal L → ∃ s, S.σ s ∉ Gal L ∧ s * h * s⁻¹ ∈ U) : h ∈ U.normalCore := by
  show ∀ b : FunctionFieldGaloisGroup (kp L), b * h * b⁻¹ ∈ U
  intro b
  by_cases hb : S.σ b ∈ Gal L
  · exact hn b h hb hh
  · obtain ⟨s, hs1, hs2⟩ := hs b hb
    have hi : S.σ s⁻¹ ∉ Gal L := by
      rw [map_inv]; exact fun e => hs1 (by simpa using inv_mem e)
    have hc : S.σ (b * s⁻¹) ∈ Gal L := by
      rw [map_mul]; exact hC.two _ (S.mem b) _ (S.mem s⁻¹) hb hi
    have e : b * h * b⁻¹ = (b * s⁻¹) * (s * h * s⁻¹) * (b * s⁻¹)⁻¹ := by group
    rw [e]
    exact hn _ _ hc hs2

theorem conj_fix (s h : FunctionFieldGaloisGroup (kp L)) (z : Kb) (e : h.1 (s⁻¹.1 z) = s⁻¹.1 z) : (s * h * s⁻¹).1 z = z := by
  show s.1 (h.1 (s⁻¹.1 z)) = z
  rw [e]
  show (s * s⁻¹).1 z = z
  rw [mul_inv_cancel]
  rfl

theorem opn_normalCore (hC : CM (kp L) L) {U : Subgroup (FunctionFieldGaloisGroup (kp L))}
    (hn : ∀ g h, S.σ g ∈ Gal L → h ∈ U → g * h * g⁻¹ ∈ U) (ho : IsOpenGaloisSubgroup U) : IsOpenGaloisSubgroup U.normalCore := by
  obtain ⟨T, hT⟩ := ho
  by_cases hx : ∃ s : FunctionFieldGaloisGroup (kp L), S.σ s ∉ Gal L
  · obtain ⟨s, hs⟩ := hx
    refine ⟨T ∪ T.image (fun z => s⁻¹.1 z), fun h hh => core_mem hC hn (hT h fun z hz => hh z (by simp [hz]))
      fun _ _ => ⟨s, hs, hT _ fun z hz => conj_fix s h z (hh _ (by simp [hz]))⟩⟩
  · simp only [not_exists, not_not] at hx
    exact ⟨T, fun h hh => core_mem hC hn (hT h hh) fun b hb => absurd (hx b) hb⟩

end core

section lvl
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

def qk (l : ℕ) [Fact l.Prime] (n k : ℕ) :
    GL (Fin n) (Ol l) →* GL (Fin n) (Ol l ⧸ Ideal.span {((l : Ol l) ^ k)}) :=
  Units.map (RingHom.mapMatrix (Ideal.Quotient.mk (Ideal.span {((l : Ol l) ^ k)}))).toMonoidHom

theorem reductionModPow_eq_iff_dvd {k : ℕ} {A B : GL (Fin n) (Ol l)} :
    qk l n k A = qk l n k B ↔ ∀ a b, (l : Ol l) ^ k ∣ A.val a b - B.val a b := by
  rw [Units.ext_iff]
  constructor
  · intro e a b
    have := congrFun (congrFun e a) b
    simp only [qk, Units.coe_map, MonoidHom.coe_coe, RingHom.mapMatrix_apply, Matrix.map_apply] at this
    exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 this)
  · intro e
    ext a b
    simp only [qk, Units.coe_map, MonoidHom.coe_coe, RingHom.mapMatrix_apply, Matrix.map_apply]
    exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (e a b))

theorem prime_pow_ne_zero₄ (k : ℕ) : ((l : Ql l)) ^ k ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)

theorem dvd_of_norm {k : ℕ} {x : Ol l} (h : ‖(x : Ql l)‖ < ‖((l : Ql l)) ^ k‖) : (l : Ol l) ^ k ∣ x := by
  have h0 := prime_pow_ne_zero₄ (l := l) k
  have hy : (x : Ql l) / (l : Ql l) ^ k ∈ Ol l := mem_padicClosureIntegers_iff_norm_le_one₂.2 (by
    rw [norm_div]; exact (div_le_one (norm_pos_iff.2 h0)).2 h.le)
  refine ⟨⟨_, hy⟩, Subtype.ext ?_⟩
  push_cast
  rw [mul_div_cancel₀ _ h0]

theorem exists_finite_field_trivial_mod_pow {H : Subgroup G} {R : Rep n (Ol l)} (h : IsRep H R) (k : ℕ) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ H, g ∈ Gal N → qk l n k (R g) = 1 := by
  obtain ⟨U, hU, hb⟩ := IsRep.near h (norm_pos_iff.2 (prime_pow_ne_zero₄ (l := l) k))
  obtain ⟨N, fN, sN⟩ := nhds_Gal hU
  refine ⟨N, fN, fun g hg hN => ?_⟩
  rw [← map_one (qk l n k), reductionModPow_eq_iff_dvd]
  intro i j
  apply dvd_of_norm
  have v : ((((R g).val - 1) i j : Ol l) : Ql l) = ((gen R g).val - 1) i j := by
    simp only [gen, Matrix.sub_apply, Matrix.one_apply]
    split_ifs <;> simp
  have := hb g (sN hN) hg i j
  rw [← v] at this
  simpa [Matrix.sub_apply] using this

end lvl
end DeRhamReciprocity.MonodromyResidualImage.InnerNormalCore
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.KernelConjugationFiniteness
open PolarisedDeformation DworkFamily DworkFamily.R DeRhamReciprocity.MonodromyResidualImage.InnerNormalCore

section
variable {L : Fld} {S : Sg (kp L)} {n : ℕ} {K : Type} [Field K]

def InnerKernelSubgroup (A : PolarisedRepWithAdjoint S L n K) : Subgroup (FunctionFieldGaloisGroup (kp L)) where
  carrier := {h | S.σ h ∈ Gal L ∧ A.ρ h = 1}
  one_mem' := ⟨by rw [map_one]; exact one_mem _, DworkFamily.R.L.rho_one A⟩
  mul_mem' := by
    rintro a b ⟨a1, a2⟩ ⟨b1, b2⟩
    exact ⟨by rw [map_mul]; exact mul_mem a1 b1, by rw [A.mul a b a1 b1, a2, b2, one_mul]⟩
  inv_mem' := by
    rintro a ⟨a1, a2⟩
    have i1 : S.σ a⁻¹ ∈ Gal L := by rw [map_inv]; exact inv_mem a1
    refine ⟨i1, ?_⟩
    have := A.mul a⁻¹ a i1 a1
    rwa [inv_mul_cancel, a2, mul_one, DworkFamily.R.L.rho_one, eq_comm] at this

theorem conj_mem_innerKernelSubgroup (A : PolarisedRepWithAdjoint S L n K) (g h : FunctionFieldGaloisGroup (kp L)) (hg : S.σ g ∈ Gal L) (hh : h ∈ InnerKernelSubgroup A) : g * h * g⁻¹ ∈ InnerKernelSubgroup A := by
  obtain ⟨h1, h2⟩ := hh
  have gi : S.σ g⁻¹ ∈ Gal L := by rw [map_inv]; exact inv_mem hg
  have m1 : S.σ (g * h) ∈ Gal L := by rw [map_mul]; exact mul_mem hg h1
  refine ⟨by rw [map_mul]; exact mul_mem m1 gi, ?_⟩
  rw [A.mul _ _ m1 gi, A.mul _ _ hg h1, h2, mul_one, ← A.mul _ _ hg gi, mul_inv_cancel, DworkFamily.R.L.rho_one]

theorem opn_Kr_of_isTransportedFamily {q N : ℕ} [Fact q.Prime] {A : PolarisedRepWithAdjoint S L n (kl q)} {c : Qb} {R : Qb → Qb → Rep n (Ol q)}
    {om : G →* (kl q)ˣ} (hA : IsTransportedFamily A N c R om) : IsOpenGaloisSubgroup (InnerKernelSubgroup A) := by
  obtain ⟨T, hT⟩ := hA.opn
  exact ⟨T, fun h hh => ⟨(hT h hh).1, (hT h hh).2.1⟩⟩

theorem exists_finite_field_trivial_on_stabiliser {q N : ℕ} [Fact q.Prime] {A : PolarisedRepWithAdjoint S L n (kl q)} {c : Qb} {R : Qb → Qb → Rep n (Ol q)}
    {om : G →* (kl q)ˣ} (hA : IsTransportedFamily A N c R om) (hfd : FiniteDimensional ℚ L) (a : Qb) (pl : MoretBaillyTheory.PlaceOverPoint₂ a)
    (ha : a ^ N ≠ c) (haL : a ∈ L) :
    ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ g, MemPlaceDecompositionGroup pl g → S.σ g ∈ Gal L → S.σ g ∈ Gal M → A.ρ g = 1 := by
  obtain ⟨-, ⟨M, fM, hM⟩, X, hX⟩ := hA.spc a pl L ha hfd le_rfl haL
  exact ⟨M, fM, fun g hg h1 h2 => by rw [hX g hg h1, hM _ h1 h2, mul_one, mul_inv_cancel]⟩

def GaloisSubgroupPreimage (S : Sg (kp L)) (Y : Fld) : Subgroup (FunctionFieldGaloisGroup (kp L)) := (Gal Y).comap S.σ

theorem opn_KY_of_finiteDimensional (Y : Fld) (hY : FiniteDimensional ℚ Y) : IsOpenGaloisSubgroup (GaloisSubgroupPreimage S Y) := by
  obtain ⟨U, hU⟩ := DworkFamily.R.L.exists_finset_fixing_mem_gal Y hY
  refine ⟨U.image kc, fun h hh => Subgroup.mem_comap.2 (hU _ fun x hx => ?_)⟩
  have := hh _ (Finset.mem_image_of_mem kc hx)
  rw [S.act] at this
  exact DworkFamily.R.L.constEmbedding_inj this

theorem galoisSubgroupPreimage_normal (Y : Fld) (hG : GalOver ⊥ Y) : (GaloisSubgroupPreimage S Y).Normal := by
  refine ⟨fun h hh g => Subgroup.mem_comap.2 ?_⟩
  rw [map_mul, map_mul, map_inv]
  refine hG.2 _ (mem_Gal.2 fun x hx => ?_) _ hh
  obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact AlgEquiv.commutes _ r

theorem openSubgroup_inf {A B : Subgroup (FunctionFieldGaloisGroup (kp L))} (ha : IsOpenGaloisSubgroup A) (hb : IsOpenGaloisSubgroup B) : IsOpenGaloisSubgroup (A ⊓ B) := by
  obtain ⟨T, hT⟩ := ha
  obtain ⟨T', hT'⟩ := hb
  exact ⟨T ∪ T', fun h hh => ⟨hT h fun z hz => hh z (by simp [hz]), hT' h fun z hz => hh z (by simp [hz])⟩⟩

theorem st_mul {a : Qb} {pl : MoretBaillyTheory.PlaceOverPoint₂ a} {x y : FunctionFieldGaloisGroup (kp L)} (hx : MemPlaceDecompositionGroup pl x) (hy : MemPlaceDecompositionGroup pl y) : MemPlaceDecompositionGroup pl (x * y) :=
  fun z => (hx (y.1 z)).trans (hy z)

theorem st_inv {a : Qb} {pl : MoretBaillyTheory.PlaceOverPoint₂ a} {x : FunctionFieldGaloisGroup (kp L)} (hx : MemPlaceDecompositionGroup pl x) : MemPlaceDecompositionGroup pl x⁻¹ := by
  intro z
  have e : x.1 (x⁻¹.1 z) = z := by
    show (x * x⁻¹).1 z = z
    rw [mul_inv_cancel]; rfl
  have := hx (x⁻¹.1 z)
  rw [e] at this
  exact this.symm

end

theorem conjW (M : Fld) (hM : FiniteDimensional ℚ M) (τ : G) :
    ∃ T : Finset Qb, (∀ g : G, (∀ x ∈ T, g x = x) → g ∈ Gal M ∧ τ * g * τ⁻¹ ∈ Gal M) := by
  obtain ⟨T, hT⟩ := DworkFamily.R.L.exists_finset_fixing_mem_gal M hM
  refine ⟨T ∪ T.image (fun x => τ⁻¹ x), fun g hg => ⟨hT g fun x hx => hg x (by simp [hx]), hT _ fun x hx => ?_⟩⟩
  have e : g (τ⁻¹ x) = τ⁻¹ x := hg _ (by simp [hx])
  show τ (g (τ⁻¹ x)) = x
  rw [e]
  exact AlgEquiv.apply_symm_apply τ x

theorem exists_finiteDimensional_fixing_finset (T : Finset Qb) (Y : Fld) (hY : FiniteDimensional ℚ Y) :
    ∃ W : Fld, FiniteDimensional ℚ W ∧ Y ≤ W ∧ ∀ g ∈ Gal W, ∀ x ∈ T, g x = x := by
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (T : Set Qb)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨IntermediateField.adjoin ℚ (T : Set Qb) ⊔ Y, IntermediateField.finiteDimensional_sup _ _,
    le_sup_right, fun g hg x hx => mem_Gal.1 hg x ?_⟩
  exact le_sup_left (a := IntermediateField.adjoin ℚ (T : Set Qb)) (IntermediateField.subset_adjoin ℚ _ hx)

end DeRhamReciprocity.MonodromyResidualImage.KernelConjugationFiniteness
end
end
