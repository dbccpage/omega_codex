import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.GL4Generation
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.Defs
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.SchemeCriteria
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.StandardFlag
section
set_option linter.unusedSectionVars false
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace UnitaryVanishing
namespace FlagAdaptedIwasawa
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC

section gen
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem flag_equiv (S₁ S₂ T₁ T₂ : Submodule K V) (hS : S₁ ≤ S₂) (hT : T₁ ≤ T₂)
    (h1 : Module.finrank K S₁ = Module.finrank K T₁) (h2 : Module.finrank K S₂ = Module.finrank K T₂) :
    ∃ e : V ≃ₗ[K] V, S₁.map e.toLinearMap = T₁ ∧ S₂.map e.toLinearMap = T₂ := by
  obtain ⟨e₂, he₂⟩ := exists_equiv' S₂ T₂ h2
  let U : Submodule K V := T₁.map e₂.symm.toLinearMap
  have hU : U ≤ S₂ := by
    rintro _ ⟨y, hy, rfl⟩
    have hy2 : y ∈ S₂.map e₂.toLinearMap := he₂ ▸ hT hy
    obtain ⟨z, hz, rfl⟩ := hy2
    simpa using hz
  have fU : Module.finrank K U = Module.finrank K T₁ := LinearEquiv.finrank_map_eq _ _
  have f1 : Module.finrank K (S₁.comap S₂.subtype) = Module.finrank K S₁ :=
    (Submodule.comapSubtypeEquivOfLe hS).finrank_eq
  have f2 : Module.finrank K (U.comap S₂.subtype) = Module.finrank K U :=
    (Submodule.comapSubtypeEquivOfLe hU).finrank_eq
  obtain ⟨g, hg⟩ := exists_equiv' (S₁.comap S₂.subtype) (U.comap S₂.subtype) (by rw [f1, f2, fU, h1])
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl S₂
  let P := Submodule.prodEquivOfIsCompl S₂ C hC
  let f : V ≃ₗ[K] V := P.symm.trans ((g.prodCongr (LinearEquiv.refl K C)).trans P)
  have hf : ∀ x : S₂, f x = (g x : V) := fun x => by
    simp only [f, LinearEquiv.trans_apply, P, Submodule.prodEquivOfIsCompl_symm_apply_left]
    simp [Submodule.coe_prodEquivOfIsCompl']
  have le1 : S₁.map f.toLinearMap ≤ U := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : (⟨x, hS hx⟩ : S₂) ∈ S₁.comap S₂.subtype := hx
    have := hg ▸ Submodule.mem_map_of_mem (f := g.toLinearMap) hx'
    have e := hf ⟨x, hS hx⟩
    simp only [LinearEquiv.coe_coe] at this ⊢
    rw [e]
    exact this
  have le2 : S₂.map f.toLinearMap ≤ S₂ := by
    rintro _ ⟨x, hx, rfl⟩
    have e := hf ⟨x, hx⟩
    simp only [LinearEquiv.coe_coe]
    rw [e]
    exact (g ⟨x, hx⟩).2
  have eq1 : S₁.map f.toLinearMap = U :=
    Submodule.eq_of_le_of_finrank_eq le1 (by rw [LinearEquiv.finrank_map_eq, fU, h1])
  have eq2 : S₂.map f.toLinearMap = S₂ :=
    Submodule.eq_of_le_of_finrank_eq le2 (by rw [LinearEquiv.finrank_map_eq])
  refine ⟨f.trans e₂, ?_, ?_⟩
  · rw [LinearEquiv.coe_trans, Submodule.map_comp, eq1]
    simp only [U, ← Submodule.map_comp, ← LinearEquiv.coe_trans, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
      Submodule.map_id]
  · rw [LinearEquiv.coe_trans, Submodule.map_comp, eq2, he₂]
end gen

variable [IwahoriModel.Rank] {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}

theorem iwasawa_decomposition_flag (e : (Fin n → Ew E w) ≃ₗ[Ew E w] (Fin n → Ew E w)) :
    ∃ k ∈ KOs w n, ∀ d ≤ n, ∀ x, x ∈ (FirstCoordsSubspace (Ew E w) n d).map e.toLinearMap ↔ (k⁻¹).val *ᵥ x ∈ FirstCoordsSubspace (Ew E w) n d := by
  have hu : IsUnit (LinearMap.toMatrix' e.toLinearMap).det := by
    rw [LinearMap.det_toMatrix']; exact LinearEquiv.isUnit_det' e
  let h : GLw w n := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hu.ne_zero
  obtain ⟨k, hk, H⟩ := SymplecticTransfer.exists_upper h⁻¹ n
  have hk' : k ∈ KOs w n := by rw [LocalHeckeLift.kos_eq]; exact hk
  refine ⟨k, hk', fun d hd => ?_⟩
  have hsub : ∀ x ∈ FirstCoordsSubspace (Ew E w) n d, k.val *ᵥ x ∈ (FirstCoordsSubspace (Ew E w) n d).map e.toLinearMap := fun x hx => by
    have e1 : k.val = h.val * (h⁻¹ * k).val := by rw [← Units.val_mul, mul_inv_cancel_left]
    rw [e1, ← Matrix.mulVec_mulVec]
    have hT := IwahoriModel.AdelicLattices.AdaptedLatticeKernels.upper_Wd (T := (h⁻¹ * k).val) (fun i j hij => H i j hij (by omega)) hx
    show LinearMap.toMatrix' e.toLinearMap *ᵥ _ ∈ _
    rw [LinearMap.toMatrix'_mulVec]
    exact Submodule.mem_map_of_mem hT
  have hinj : Function.Injective k.val.mulVecLin := fun a b hab => by
    have := congrArg ((k⁻¹).val *ᵥ ·) hab
    simpa [Matrix.mulVec_mulVec] using this
  have heq : (FirstCoordsSubspace (Ew E w) n d).map k.val.mulVecLin = (FirstCoordsSubspace (Ew E w) n d).map e.toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩; exact hsub x hx
    · rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq, LinearEquiv.finrank_map_eq]
  intro x
  constructor
  · intro hx
    rw [← heq] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa [Matrix.mulVec_mulVec] using hy
  · intro hx
    rw [← heq]
    exact ⟨_, hx, by simp [Matrix.mulVec_mulVec]⟩

end FlagAdaptedIwasawa
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
section
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] {M : Type}
  [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M] {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g}
  {c : Cl.Pic X.X.A} {ι : Type}
structure Cyc (Φ : Fam L t X c ι) (v : ι) : Type 1 where
  h : ℕ
  Y : ℕ → AbelianSchemeWithAction O (TrivSqZeroExt κ M) g
  ρ : ∀ b, Hom (Y b).X (Y ((b + 1) % h)).X
  F : ∀ b, Frm Φ.E (Y b)
  quasiIsogenyStep : ∀ b < h, IsLinearQuasiInvertible (ρ b)
  hz : ∀ b < h, CyclicProductLinearAlgebra.cyclicMatrixProduct (fun b => ((F b).mat (F ((b + 1) % h)) (Φ.w v) (ρ b)).map (fsT κ M)) h b h = 0
  hk : ∀ b < h, Module.finrank κ
    (LinearMap.ker (((F b).mat (F ((b + 1) % h)) (Φ.w v) (ρ b)).map (fsT κ M)).mulVecLin) ≤ 1
  K : Finset ℕ
  hK : ∀ b < h, b ∉ K → ∀ z, ((F b).mat (F ((b + 1) % h)) (Φ.w v) (ρ b)).map (fsT κ M) *ᵥ z = 0 → z = 0
  card : K.card ≤ Rank.r
  covX : ∃ b < h, Y b = X
  covY : ∀ a ∈ Φ.J v, ∃ b < h, Y b = ((Φ.C v).y a).Y
  back : ∀ b < h, Y b = X ∨ ∃ a ∈ Φ.J v, Y b = ((Φ.C v).y a).Y
abbrev Cyc.d {Φ : Fam L t X c ι} {v : ι} (C : Cyc Φ v) (b : ℕ) : Matrix (Fin Rank.r) (Fin Rank.r) κ :=
  ((C.F b).mat (C.F ((b + 1) % C.h)) (Φ.w v) (C.ρ b)).map (fsT κ M)
def Cyc.Mul {Φ : Fam L t X c ι} {v : ι} (C : Cyc Φ v) (b : ℕ) : Prop :=
  ∀ (D : SquareZeroDeformation L (C.Y b)) (D' : SquareZeroDeformation L (C.Y ((b + 1) % C.h))) (ρ₀ : Hom D.X₀.X D'.X₀.X) (ρ₀' : Hom D.X₀'.X D'.X₀'.X)
    (F₀ : Frm (Φ.E.map (fsT κ M)) D.X₀) (G : Frm (Φ.E.map (fsT κ M)) D.X₀') (G' : Frm (Φ.E.map (fsT κ M)) D'.X₀')
    (x : Fin Rank.r → κ), Hom.m ρ₀ ≫ D'.e₀ = D.e₀ ≫ Hom.m (C.ρ b) → D.τ₀.Map D'.τ₀ ρ₀ ρ₀' →
    G.mat G' (Φ.w v) ρ₀' *ᵥ x = 0 → G.mat F₀ (Φ.w v) D.τ₀.V *ᵥ x = 0 → x = 0
end
def CycEx : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (M : Type) [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M] [Module.Finite κ M], (L.l : κ) = 0 →
  ∀ (t : ℕ) (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (c : Cl.Pic X.X.A) (ι : Type) (Φ : Fam L t X c ι) (v : ι), ¬ L.l ∣ t →
  Nonempty (Cyc Φ v) ∧ ∀ (i : ℕ) (I : Finset ℕ), (letI := (fsT κ M).toAlgebra; (Φ.C v).WdP κ i I) →
    ∃ (C : Cyc Φ v) (b₀ : ℕ), b₀ < C.h ∧ b₀ ∈ C.K ∧ C.Y b₀ = ((Φ.C v).y i).Y ∧ ∀ b ∈ C.K, b < C.h → b ≠ b₀ → C.Mul b
end UnitaryVanishing
namespace UnitaryVanishing
open CyclicChainProduct CyclicProductLinearAlgebra
def CovZ : Prop := ∀ (κ : Type) [Field κ] (M : Type) [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
  (r h p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p] (d A : ℕ → Matrix (Fin r) (Fin r) κ) (b₀ : ℕ)
  (B : Matrix (Fin r) (Fin r) (TrivSqZeroExt κ M)), b₀ < h →
  (∀ b < h, d b * A b = A ((b + 1) % h) * (d b).map (frobenius κ p)) → (∀ b < h, cyclicMatrixProduct d h b h = 0) →
  (∀ b < h, b ≠ b₀ → ∀ x, (d b).map (frobenius κ p) *ᵥ x = 0 → A b *ᵥ x = 0 → x = 0) →
  Module.finrank κ (LinearMap.ker (d b₀).mulVecLin) ≤ 1 → B.map TrivSqZeroExt.fst = A b₀ → B.det = 0 →
  Module.finrank κ (LinearMap.ker (A b₀).mulVecLin) = 1 ∧
  ∃ ρ : Fin r → κ, (∀ z, d b₀ *ᵥ z = 0 → ρ ⬝ᵥ z = 0 → z = 0) ∧
    ∀ z, A b₀ *ᵥ z = 0 → covectorApply ρ (fun k => ∑ i, z i • (B k i).snd) = 0
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryVanishing
namespace DoubleCosetRepresentatives₃
open scoped Classical

variable {G A : Type} [Group G] [AddCommGroup A]

theorem doubleCosetOperator_eq_sum_representatives₂ {O : Type} [Fintype O] (H₁ H₂ : Subgroup G) (g : G) (r : O → G)
    (hr : ∀ o, ∃ k ∈ H₁, ((r o : G) : G ⧸ H₂) = ((k * g : G) : G ⧸ H₂))
    (hinj : ∀ o o', (r o)⁻¹ * r o' ∈ H₂ → o = o')
    (hsurj : ∀ k ∈ H₁, ∃ o, (r o)⁻¹ * (k * g) ∈ H₂) (f : G → A) (hf : IsRightInvariantUnder H₂ f) (x : G) :
    doubleCosetOperator₄ H₁ H₂ g f x = ∑ o, f (x * r o) := by
  have hb : Set.BijOn (fun o => ((r o : G) : G ⧸ H₂)) Set.univ (MulAction.orbit H₁ (g : G ⧸ H₂)) := by
    refine ⟨fun o _ => ?_, fun o _ o' _ e => hinj o o' (QuotientGroup.eq.1 e), fun c hc => ?_⟩
    · obtain ⟨k, hk, e⟩ := hr o
      exact ⟨⟨k, hk⟩, by show ((k * g : G) : G ⧸ H₂) = ((r o : G) : G ⧸ H₂); rw [e]⟩
    · obtain ⟨⟨k, hk⟩, rfl⟩ := hc
      obtain ⟨o, ho⟩ := hsurj k hk
      refine ⟨o, trivial, ?_⟩
      show ((r o : G) : G ⧸ H₂) = ((k * g : G) : G ⧸ H₂)
      exact QuotientGroup.eq.2 ho
  unfold doubleCosetOperator₄
  rw [← finsum_mem_eq_of_bijOn _ hb (fun _ _ => rfl), finsum_mem_univ, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun o _ => ?_
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul H₂ (r o)
  rw [hk, ← mul_assoc, hf _ _ k.2]

theorem rInv_doubleCosetOperator₂ (H₁ H₂ : Subgroup G) (g : G) (f : G → A) (hf : IsRightInvariantUnder H₂ f) : IsRightInvariantUnder H₁ (doubleCosetOperator₄ H₁ H₂ g f) := by
  intro x k hk
  let κ : H₁ := ⟨k, hk⟩
  have hb : Set.BijOn (fun c : G ⧸ H₂ => κ • c) (MulAction.orbit H₁ (g : G ⧸ H₂))
      (MulAction.orbit H₁ (g : G ⧸ H₂)) := by
    refine ⟨fun c hc => ?_, fun c _ c' _ e => smul_left_cancel κ e, fun c hc => ?_⟩
    · obtain ⟨m, rfl⟩ := hc
      exact ⟨κ * m, mul_smul _ _ _⟩
    · obtain ⟨m, rfl⟩ := hc
      exact ⟨κ⁻¹ • m • (g : G ⧸ H₂), ⟨κ⁻¹ * m, mul_smul _ _ _⟩, smul_inv_smul _ _⟩
  unfold doubleCosetOperator₄
  refine (finsum_mem_eq_of_bijOn _ hb fun c _ => ?_)
  have e : κ • c = ((k * c.out : G) : G ⧸ H₂) := by
    conv_lhs => rw [← QuotientGroup.out_eq' c]
    rfl
  show f (x * k * c.out) = f (x * (κ • c).out)
  rw [e]
  · obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul H₂ (k * c.out)
    rw [hm, ← mul_assoc, hf _ _ m.2, mul_assoc]

structure Reps (P I : Subgroup G) {O : Type} (r : O → G) : Prop where
  mem : ∀ o, r o ∈ P
  inj : ∀ o o', (r o)⁻¹ * r o' ∈ I → o = o'
  surj : ∀ p ∈ P, ∃ o, (r o)⁻¹ * p ∈ I

theorem out_mem {K I : Subgroup G} (hIK : I ≤ K) {c : G ⧸ I} (hc : c ∈ MulAction.orbit K ((1 : G) : G ⧸ I)) :
    c.out ∈ K := by
  obtain ⟨⟨k, hk⟩, rfl⟩ := hc
  show (((k * 1 : G) : G ⧸ I)).out ∈ K
  rw [mul_one]
  obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul I k
  rw [hm]; exact K.mul_mem hk (hIK m.2)

theorem mem_orb {K I : Subgroup G} {g : G} (hg : g ∈ K) : ((g : G) : G ⧸ I) ∈ MulAction.orbit K ((1 : G) : G ⧸ I) :=
  ⟨⟨g, hg⟩, by show ((g * 1 : G) : G ⧸ I) = _; rw [mul_one]⟩

theorem blk {K P I : Subgroup G} {O : Type} [Fintype O] {r : O → G} (hIP : I ≤ P) (hPK : P ≤ K)
    (hr : Reps P I r) (hfin : (MulAction.orbit K ((1 : G) : G ⧸ I)).Finite) (h : G → A) (hh : IsRightInvariantUnder I h) (x : G)
    (c : G ⧸ I) (hc : c ∈ hfin.toFinset) :
    ∑ o, h (x * c.out * r o) = ∑ d ∈ hfin.toFinset.filter (fun d => c.out⁻¹ * d.out ∈ P), h (x * d.out) := by
  rw [Set.Finite.mem_toFinset] at hc
  have hcK := out_mem (hIP.trans hPK) hc
  refine Finset.sum_bij (fun o _ => ((c.out * r o : G) : G ⧸ I)) (fun o _ => ?_) (fun o _ o' _ e => ?_)
    (fun d hd => ?_) (fun o _ => ?_)
  · obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul I (c.out * r o)
    rw [Finset.mem_filter, Set.Finite.mem_toFinset, hm]
    refine ⟨mem_orb (K.mul_mem hcK (hPK (hr.mem o))), ?_⟩
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]; exact P.mul_mem (hr.mem o) (hIP m.2)
  · refine hr.inj o o' ?_
    have := QuotientGroup.eq.1 e
    simpa [mul_assoc] using this
  · rw [Finset.mem_filter] at hd
    obtain ⟨o, ho⟩ := hr.surj _ hd.2
    refine ⟨o, Finset.mem_univ _, ?_⟩
    show ((c.out * r o : G) : G ⧸ I) = d
    conv_rhs => rw [← QuotientGroup.out_eq' d]
    exact QuotientGroup.eq.2 (by simpa [mul_assoc] using ho)
  · obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul I (c.out * r o)
    show h (x * c.out * r o) = h (x * (((c.out * r o : G) : G ⧸ I)).out)
    rw [hm, ← mul_assoc, hh _ _ m.2, mul_assoc]

theorem dbl {K P I : Subgroup G} {O : Type} [Fintype O] {r : O → G} (hIP : I ≤ P) (hPK : P ≤ K)
    (hr : Reps P I r) (hfin : (MulAction.orbit K ((1 : G) : G ⧸ I)).Finite) (h : G → A) (hh : IsRightInvariantUnder I h) (x : G) :
    doubleCosetOperator₄ K I 1 (fun y => ∑ o, h (y * r o)) x = Fintype.card O • doubleCosetOperator₄ K I 1 h x := by
  unfold doubleCosetOperator₄
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.smul_sum]
  set T := hfin.toFinset
  have hcnt : ∀ d ∈ T, (T.filter (fun c : G ⧸ I => c.out⁻¹ * d.out ∈ P)).card = Fintype.card O := by
    intro d hd
    have e := blk hIP hPK hr hfin (fun _ => (1 : ℤ)) (fun _ _ _ => rfl) 1 d hd
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at e
    have e2 : T.filter (fun c : G ⧸ I => c.out⁻¹ * d.out ∈ P) = T.filter (fun c : G ⧸ I => d.out⁻¹ * c.out ∈ P) :=
      Finset.filter_congr fun c _ => ⟨fun h => by simpa using P.inv_mem h, fun h => by simpa using P.inv_mem h⟩
    rw [e2]; exact_mod_cast e.symm
  calc ∑ c ∈ T, ∑ o, h (x * c.out * r o)
      = ∑ c ∈ T, ∑ d ∈ T, if c.out⁻¹ * d.out ∈ P then h (x * d.out) else 0 := by
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [blk hIP hPK hr hfin h hh x c hc, Finset.sum_filter]
    _ = ∑ d ∈ T, ∑ c ∈ T, if c.out⁻¹ * d.out ∈ P then h (x * d.out) else 0 := Finset.sum_comm
    _ = ∑ d ∈ T, Fintype.card O • h (x * d.out) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [← Finset.sum_filter, Finset.sum_const, hcnt d hd]

end DoubleCosetRepresentatives₃
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryVanishing
namespace UOperatorUnits

section
variable {R : Type} [Ring R]

theorem unit_step (l : ℕ) (hl : IsUnit (l : R)) (a b c s : R)
    (hq : s * s + s = (l : R) * s + l) (hcs : c * s = s * c) (hca : c * a = a * c)
    (hd : b * s * b + b * b = (l : R) * (b * b) + (l : R) * (a * c * s))
    (hb : IsUnit b) : IsUnit c := by
  have hs2 : s * (s + 1 - l) = l := by
    rw [mul_sub, mul_add, mul_one, ← (Nat.cast_commute l s).eq, hq]; abel
  have hcm : Commute s (s + 1 - l) := by
    show s * (s + 1 - l) = (s + 1 - l) * s
    rw [mul_sub, mul_add, mul_one, sub_mul, add_mul, one_mul, (Nat.cast_commute l s).eq]
  have hs : IsUnit (s + 1 - l) := (hcm.isUnit_mul_iff.mp (by rw [hs2]; exact hl)).2
  have key : b * (s + 1 - l) * b = ((l : R) * a * s) * c := by
    have e1 : b * (s + 1 - l) * b = b * s * b + b * b - (l : R) * (b * b) := by
      rw [mul_sub, mul_add, mul_one, sub_mul, add_mul, ← (Nat.cast_commute l b).eq, mul_assoc (l : R) b b]
    rw [e1, hd]
    have : a * c * s = a * s * c := by rw [mul_assoc, hcs, ← mul_assoc]
    rw [this]; noncomm_ring
  have hu : IsUnit (((l : R) * a * s) * c) := key ▸ (hb.mul hs).mul hb
  have hco : Commute ((l : R) * a * s) c := by
    refine Commute.mul_left (Commute.mul_left ?_ ?_) ?_
    · exact Nat.cast_commute l c
    · exact hca.symm
    · exact hcs.symm
  exact (hco.isUnit_mul_iff.mp hu).2

theorem units_all (h l : ℕ) (hl : IsUnit (l : R)) (U S : ℕ → R) (h0 : U 0 = 1) (h1 : IsUnit (U 1))
    (hq : ∀ i, 1 ≤ i → i < h → S i * S i + S i = (l : R) * S i + l)
    (hcs : ∀ i j, 1 ≤ i → i < h → j ≤ h → j ≠ i → S i * U j = U j * S i)
    (hcomm : ∀ j j', j ≤ h → j' ≤ h → U j * U j' = U j' * U j)
    (hd : ∀ i, 1 ≤ i → i < h → U i * S i * U i + U i * U i =
      (l : R) * (U i * U i) + (l : R) * (U (i - 1) * U (i + 1) * S i)) :
    ∀ k, k ≤ h → IsUnit (U k) := by
  have main : ∀ k, k + 1 ≤ h → IsUnit (U k) ∧ IsUnit (U (k + 1)) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨h0 ▸ isUnit_one, h1⟩
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      refine ⟨ih'.2, ?_⟩
      have hd' := hd (k + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hd'
      exact unit_step l hl (U k) (U (k + 1)) (U (k + 1 + 1)) (S (k + 1)) (hq _ (by omega) (by omega))
        (hcs _ _ (by omega) (by omega) (by omega) (by omega)).symm (hcomm _ _ (by omega) (by omega)) hd' ih'.2
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [h0]; exact isUnit_one
  · have := main (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk0] at this
    exact this.2
end

end UOperatorUnits
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryVanishing
namespace EsymmInUVariables
open IwahoriModel (Rank)
variable [Rank]

def uVar (j : ℕ) : MvPolynomial (Fin (2 * Rank.r + 1)) ℤ := if hj : j ≤ 2 * Rank.r then .X ⟨j, by omega⟩ else 1

theorem uVar_val_eq_X (j : Fin (2 * Rank.r + 1)) : uVar j.val = .X j := by
  simp [uVar, Nat.le_of_lt_succ j.isLt]

section
variable {V : Type} [AddCommGroup V] (ρ : MvPolynomial (Fin (2 * Rank.r + 1)) ℤ →+* Module.End ℤ V)
  (hunit : ∀ j, IsUnit (ρ (uVar j)))

def sigSet : Set (Module.End ℤ V) :=
  Set.range (fun k => ρ (uVar k)) ∪ Set.range (fun k => ((hunit k).unit⁻¹ : (Module.End ℤ V)ˣ).val)

theorem sig_comm : ∀ x ∈ sigSet ρ hunit, ∀ y ∈ sigSet ρ hunit, x * y = y * x := by
  have base : ∀ k k', Commute (ρ (uVar k)) (ρ (uVar k')) := fun k k' => (Commute.all (uVar k) (uVar k')).map ρ
  rintro x (⟨k, rfl⟩ | ⟨k, rfl⟩) y (⟨k', rfl⟩ | ⟨k', rfl⟩)
  · exact (base k k').eq
  · exact (Commute.units_inv_right (u := (hunit k').unit) (base k k')).eq
  · exact (Commute.units_inv_left (u := (hunit k).unit) (base k k')).eq
  · exact (Commute.units_inv_left (u := (hunit k).unit)
      (Commute.units_inv_right (u := (hunit k').unit) (base k k'))).eq

abbrev kRing : Type := Subring.closure (sigSet ρ hunit)

instance commRing_kRing : CommRing (kRing ρ hunit) := Subring.closureCommRingOfComm (fun a_ ha_ b_ hb_ _ => ((sig_comm ρ hunit)) a_ ha_ b_ hb_)

def generatorImageInKRing (k : ℕ) : kRing ρ hunit := ⟨ρ (uVar k), Subring.subset_closure (Or.inl ⟨k, rfl⟩)⟩
def vInv (k : ℕ) : kRing ρ hunit :=
  ⟨((hunit k).unit⁻¹ : (Module.End ℤ V)ˣ).val, Subring.subset_closure (Or.inr ⟨k, rfl⟩)⟩

theorem generatorImageInKRing_mul_vInv (k : ℕ) : generatorImageInKRing ρ hunit k * vInv ρ hunit k = 1 :=
  Subtype.ext (IsUnit.mul_val_inv (hunit k))

abbrev kRingToEnd : kRing ρ hunit →+* Module.End ℤ V := (Subring.closure (sigSet ρ hunit)).subtype

def alphaB (l b : ℕ) : kRing ρ hunit := (l : kRing ρ hunit) ^ b * vInv ρ hunit b * generatorImageInKRing ρ hunit (b + 1)

def evalInKRing : MvPolynomial (Fin (2 * Rank.r + 1)) ℤ →+* kRing ρ hunit :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) (fun b => generatorImageInKRing ρ hunit b.val)

theorem ρ_eq : ρ = (kRingToEnd ρ hunit).comp (evalInKRing ρ hunit) := by
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun b => ?_)
  · simp
  · simp [evalInKRing, generatorImageInKRing, uVar_val_eq_X]

def esymmAlpha (l j : ℕ) : kRing ρ hunit := ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset Ixh), ∏ b ∈ I, alphaB ρ hunit l b.val

theorem map_esymmUPolynomial_eq_mul_esymmAlpha (l j : ℕ) : ρ (esymmUPolynomial l j) = ρ (∏ b : Ixh, .X b.castSucc) * kRingToEnd ρ hunit (esymmAlpha ρ hunit l j) := by
  rw [RingHom.congr_fun (ρ_eq ρ hunit) (esymmUPolynomial l j), RingHom.congr_fun (ρ_eq ρ hunit) (∏ b : Ixh, .X b.castSucc),
    RingHom.comp_apply, RingHom.comp_apply, ← map_mul]; congr 1
  simp only [esymmUPolynomial, esymmAlpha, map_sum, map_prod, map_mul, map_pow, map_natCast, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hρX : ∀ b : Fin (2 * Rank.r + 1), evalInKRing ρ hunit (.X b) = generatorImageInKRing ρ hunit b.val := fun b => by simp [evalInKRing]
  simp only [hρX, Fin.val_succ, Fin.val_castSucc]
  rw [← Finset.prod_mul_prod_compl I (fun b : Ixh => generatorImageInKRing ρ hunit b.val)]
  simp only [alphaB, Finset.prod_mul_distrib]
  have h1 : (∏ b ∈ I, generatorImageInKRing ρ hunit b.val) * ∏ b ∈ I, vInv ρ hunit b.val = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun b _ => generatorImageInKRing_mul_vInv ρ hunit _
  linear_combination -(∏ b ∈ Iᶜ, generatorImageInKRing ρ hunit b.val) * (∏ b ∈ I, (l : kRing ρ hunit) ^ b.val) *
    (∏ b ∈ I, generatorImageInKRing ρ hunit (b.val + 1)) * h1
end

end EsymmInUVariables
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryVanishing
namespace SubsetCosumPowerSum

def subsetCosumPowSum (l h j : ℕ) : ℕ := ∑ I ∈ Finset.powersetCard j (Finset.range h), l ^ (∑ b ∈ I, (h - 1 - b))

theorem subsetCosumPowSum_zero (l h : ℕ) : subsetCosumPowSum l h 0 = 1 := by simp [subsetCosumPowSum]

theorem subsetCosumPowSum_succ_succ (l h j : ℕ) : subsetCosumPowSum l (h + 1) (j + 1) = l ^ (j + 1) * subsetCosumPowSum l h (j + 1) + l ^ j * subsetCosumPowSum l h j := by
  unfold subsetCosumPowSum
  rw [Finset.range_add_one, Finset.powersetCard_succ_insert (by simp), Finset.sum_union]
  · congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun I hI => ?_
      obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp hI
      rw [← pow_add]; congr 1
      have : ∀ b ∈ I, h + 1 - 1 - b = (h - 1 - b) + 1 := fun b hb => by
        have := Finset.mem_range.mp (hs hb); omega
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]; simp [hc, add_comm]
    · rw [Finset.sum_image, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun I hI => ?_
        obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp hI
        have hn : h ∉ I := fun h' => by simpa using hs h'
        rw [Finset.sum_insert hn, ← pow_add]; congr 1
        have : ∀ b ∈ I, h + 1 - 1 - b = (h - 1 - b) + 1 := fun b hb => by
          have := Finset.mem_range.mp (hs hb); omega
        rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]; simp [hc, add_comm]
      · intro I hI J hJ e
        have hI' : h ∉ I := fun h' => by simpa using (Finset.mem_powersetCard.mp hI).1 h'
        have hJ' : h ∉ J := fun h' => by simpa using (Finset.mem_powersetCard.mp hJ).1 h'
        rw [← Finset.erase_insert hI', ← Finset.erase_insert hJ']; exact congrArg (·.erase h) e
  · rw [Finset.disjoint_left]; intro I hI hI'
    obtain ⟨J, -, rfl⟩ := Finset.mem_image.mp hI'
    simpa using (Finset.mem_powersetCard.mp hI).1 (Finset.mem_insert_self h J)

theorem subsetCosumPowSum_eq_zero_of_lt (l h j : ℕ) (hj : h < j) : subsetCosumPowSum l h j = 0 := by
  unfold subsetCosumPowSum; rw [Finset.powersetCard_eq_empty.mpr (by simpa using hj)]; rfl

theorem fullFlagCount_succ (l m : ℕ) : fullFlagCount l (m + 1) = fullFlagCount l m * ∑ k ∈ Finset.range (m + 1), l ^ k := by
  simp [fullFlagCount, Finset.prod_range_succ]

theorem subsetCosumPowSum_mul_flg_mul_flg (l h j : ℕ) (hj : j ≤ h) :
    subsetCosumPowSum l h j * fullFlagCount l j * fullFlagCount l (h - j) = l ^ (j * (j - 1) / 2) * fullFlagCount l h := by
  induction h generalizing j with
  | zero => obtain rfl : j = 0 := by omega
            simp [subsetCosumPowSum_zero, fullFlagCount]
  | succ h ih =>
    rcases j with _ | j
    · simp [subsetCosumPowSum_zero, fullFlagCount]
    · rw [subsetCosumPowSum_succ_succ, Nat.triangle_succ, fullFlagCount_succ l j]
      have e2 := ih j (by omega)
      have hbr : ∑ k ∈ Finset.range (h + 1), l ^ k =
          ∑ k ∈ Finset.range (j + 1), l ^ k + l ^ (j + 1) * ∑ k ∈ Finset.range (h - j), l ^ k := by
        rw [show h + 1 = (j + 1) + (h - j) by omega, Finset.sum_range_add, Finset.mul_sum]
        simp [pow_add]
      rw [fullFlagCount_succ l h, hbr]
      rcases Nat.lt_or_ge h (j + 1) with hlt | hge
      · have hh : j = h := by omega
        subst hh
        have hz : subsetCosumPowSum l j (j + 1) = 0 := subsetCosumPowSum_eq_zero_of_lt l j (j + 1) (by omega)
        have f0 : fullFlagCount l 0 = 1 := by simp [fullFlagCount]
        simp only [hz, Nat.sub_self, f0, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, zero_add,
          mul_one] at e2 ⊢
        rw [show l ^ j * subsetCosumPowSum l j j * (fullFlagCount l j * ∑ k ∈ Finset.range (j + 1), l ^ k) =
          l ^ j * (subsetCosumPowSum l j j * fullFlagCount l j) * ∑ k ∈ Finset.range (j + 1), l ^ k by ring, e2]; ring
      · have e1 := ih (j + 1) hge
        rw [show h + 1 - (j + 1) = (h - (j + 1)) + 1 by omega, fullFlagCount_succ l (h - (j + 1)),
          show h - (j + 1) + 1 = h - j by omega]
        rw [show h - j = h - (j + 1) + 1 by omega] at e2
        rw [show h - (j + 1) + 1 = h - j by omega] at e2
        calc (l ^ (j + 1) * subsetCosumPowSum l h (j + 1) + l ^ j * subsetCosumPowSum l h j) * (fullFlagCount l j * ∑ k ∈ Finset.range (j + 1), l ^ k) *
              (fullFlagCount l (h - (j + 1)) * ∑ k ∈ Finset.range (h - j), l ^ k)
            = l ^ (j + 1) * (subsetCosumPowSum l h (j + 1) * (fullFlagCount l j * ∑ k ∈ Finset.range (j + 1), l ^ k) * fullFlagCount l (h - (j + 1)))
                * ∑ k ∈ Finset.range (h - j), l ^ k
              + l ^ j * (subsetCosumPowSum l h j * fullFlagCount l j * fullFlagCount l (h - j)) * ∑ k ∈ Finset.range (j + 1), l ^ k := by
                rw [show h - j = h - (j + 1) + 1 by omega, fullFlagCount_succ l (h - (j + 1))]; ring
          _ = _ := by
                rw [← fullFlagCount_succ, e1, e2, Nat.triangle_succ]; ring
end SubsetCosumPowerSum
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryVanishing
namespace BernsteinRelationCommute

section
variable {R : Type} [Ring R]

theorem bernstein_relation_of_quadratic_relation (l : ℕ) (a a' u u' c s : R) (haa : a' * a = 1) (huu : u * u' = 1) (hcs : c * s = s * c)
    (hcu : c * u' = u' * c) (hd : u * s * u + u * u = l • (u * u) + l • (a * c * s)) :
    a' * u * s + a' * u = l • (a' * u) + l • (s * (u' * c)) := by
  have e := congrArg (fun X => a' * X * u') hd
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc] at e
  have r1 : a' * (u * s * u) * u' = a' * u * s := by
    rw [show a' * (u * s * u) * u' = a' * u * s * (u * u') by noncomm_ring, huu, mul_one]
  have r2 : a' * (u * u) * u' = a' * u := by
    rw [show a' * (u * u) * u' = a' * u * (u * u') by noncomm_ring, huu, mul_one]
  have r3 : a' * (a * c * s) * u' = s * (u' * c) := by
    rw [show a' * (a * c * s) * u' = (a' * a) * (c * s) * u' by noncomm_ring, haa, one_mul, hcs, mul_assoc, hcu]
  rwa [r1, r2, r3] at e

theorem bern (l k : ℕ) (a a' u u' c s : R) (haa : a' * a = 1) (huu : u * u' = 1) (hcs : c * s = s * c)
    (hcu : c * u' = u' * c) (hd : u * s * u + u * u = l • (u * u) + l • (a * c * s)) :
    (l ^ k • (a' * u)) * s + l ^ k • (a' * u) = l • (l ^ k • (a' * u)) + s * (l ^ (k + 1) • (u' * c)) := by
  have e := bernstein_relation_of_quadratic_relation l a a' u u' c s haa huu hcs hcu hd
  rw [smul_mul_assoc, ← smul_add, e, mul_smul_comm, smul_add, smul_smul, smul_smul, pow_succ, smul_smul, mul_comm l]

theorem bern_dual (l : ℕ) (hl : IsUnit (l : R)) (x y s : R) (hq : s * s + s = l • s + l • 1)
    (hb : x * s + x = l • x + s * y) : s * x + x = y * s + l • x := by
  have h1 : l • x = s * y * s := by
    have e := congrArg (fun X => X * s) hb
    simp only [add_mul, smul_mul_assoc] at e
    have hss : x * s * s = l • (x * s) + l • x - x * s := by
      rw [mul_assoc, show s * s = l • s + l • 1 - s by rw [← hq]; abel]
      simp only [mul_sub, mul_add, mul_smul_comm, mul_one]
    rw [hss] at e
    have : s * y * s = l • (x * s) + l • x - x * s + x * s - l • (x * s) := by rw [e]; noncomm_ring
    rw [this]; abel
  have h2 : (s + 1 - l • 1) * s = l • 1 := by
    rw [sub_mul, add_mul, one_mul, smul_mul_assoc, one_mul, hq]; abel
  have h3 : (l : R) * (y * s) = (l : R) * (s * x + x - l • x) := by
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← one_mul (y * s), ← smul_mul_assoc, ← h2]
    rw [show (s + 1 - l • 1) * s * (y * s) = (s + 1 - l • 1) * (s * y * s) by noncomm_ring, ← h1]
    rw [mul_smul_comm]; congr 1; rw [sub_mul, add_mul, one_mul, smul_mul_assoc, one_mul]
  have := hl.mul_left_cancel h3
  rw [this]; abel

theorem comm_sum (l : ℕ) (x y s : R) (hb : x * s + x = l • x + s * y) (hb' : s * x + x = y * s + l • x) :
    s * (x + y) = (x + y) * s := by
  rw [mul_add, add_mul]
  have e1 : s * x = y * s + l • x - x := by rw [← hb']; abel
  have e2 : s * y = x * s + x - l • x := by rw [hb]; abel
  rw [e1, e2]; abel

theorem comm_prod (l : ℕ) (x y s : R) (hxy : x * y = y * x) (hb : x * s + x = l • x + s * y)
    (hb' : s * x + x = y * s + l • x) : s * (x * y) = (x * y) * s := by
  have e1 : y * s = s * x + x - l • x := by rw [hb']; abel
  have e2 : x * s = l • x + s * y - x := by rw [← hb]; abel
  rw [mul_assoc x y s, e1, mul_sub, mul_add, ← mul_assoc x s x, e2]
  simp only [sub_mul, add_mul, smul_mul_assoc, mul_smul_comm]
  rw [mul_assoc s y x, ← hxy]; abel
end

end BernsteinRelationCommute
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryVanishing
namespace EsymmSwapCommute
open IwahoriModel (Rank)
open EsymmInUVariables (uVar uVar_val_eq_X kRing generatorImageInKRing vInv alphaB kRingToEnd esymmAlpha)
variable [Rank]

theorem esymm_cons {K : Type} [CommRing K] (a : K) (s : Multiset K) (n : ℕ) :
    (a ::ₘ s).esymm (n + 1) = s.esymm (n + 1) + a * s.esymm n := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
    Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]

theorem esymm_mem {K : Type} [CommRing K] (C : Subring K) (s : Multiset K) (hs : ∀ x ∈ s, x ∈ C) (n : ℕ) :
    s.esymm n ∈ C := by
  refine C.multiset_sum_mem _ fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
  exact C.multiset_prod_mem _ fun y hy => hs y (Multiset.mem_of_le (Multiset.mem_powersetCard.mp ht).1 hy)

theorem esymm_mem2 {K : Type} [CommRing K] (C : Subring K) (x y : K) (s : Multiset K) (hs : ∀ z ∈ s, z ∈ C)
    (h1 : x + y ∈ C) (h2 : x * y ∈ C) (n : ℕ) : (x ::ₘ y ::ₘ s).esymm n ∈ C := by
  rcases n with _ | n
  · simp [Multiset.esymm, C.one_mem]
  rw [esymm_cons]
  rcases n with _ | n
  · rw [esymm_cons]; simp only [Multiset.esymm, Multiset.powersetCard_zero_left, Multiset.map_singleton,
      Multiset.prod_zero, Multiset.sum_singleton, mul_one]
    have := C.add_mem (esymm_mem C s hs 1) h1
    convert this using 1
    simp only [Multiset.esymm]; ring
  · rw [esymm_cons, esymm_cons]
    have := C.add_mem (C.add_mem (esymm_mem C s hs (n + 2)) (C.mul_mem h1 (esymm_mem C s hs (n + 1))))
      (C.mul_mem h2 (esymm_mem C s hs n))
    convert this using 1; ring

section
variable {V : Type} [AddCommGroup V] (ρ : MvPolynomial (Fin (2 * Rank.r + 1)) ℤ →+* Module.End ℤ V)
  (hunit : ∀ j, IsUnit (ρ (uVar j))) (l : ℕ) (S : ℕ → Module.End ℤ V)

theorem kRingToEnd_vInv_mul_uVar (k : ℕ) : kRingToEnd ρ hunit (vInv ρ hunit k) * ρ (uVar k) = 1 := IsUnit.val_inv_mul (hunit k)
theorem uVar_mul_kRingToEnd_vInv (k : ℕ) : ρ (uVar k) * kRingToEnd ρ hunit (vInv ρ hunit k) = 1 := IsUnit.mul_val_inv (hunit k)

theorem commute_kRingToEnd_vInv (X : Module.End ℤ V) (k : ℕ) (h : X * ρ (uVar k) = ρ (uVar k) * X) :
    X * kRingToEnd ρ hunit (vInv ρ hunit k) = kRingToEnd ρ hunit (vInv ρ hunit k) * X :=
  (Commute.units_inv_right (u := (hunit k).unit) h).eq

theorem kRingToEnd_alphaB (b : ℕ) : kRingToEnd ρ hunit (alphaB ρ hunit l b) = l ^ b • (kRingToEnd ρ hunit (vInv ρ hunit b) * ρ (uVar (b + 1))) := by
  simp only [alphaB, map_mul, map_pow, map_natCast, nsmul_eq_mul, Nat.cast_pow, mul_assoc]; rfl

theorem ρcomm (k k' : ℕ) : ρ (uVar k) * ρ (uVar k') = ρ (uVar k') * ρ (uVar k) :=
  ((Commute.all (uVar k) (uVar k')).map ρ).eq

variable (hcs : ∀ i j, 1 ≤ i → i < 2 * Rank.r → j ≤ 2 * Rank.r → j ≠ i → S i * ρ (uVar j) = ρ (uVar j) * S i)
  (hd : ∀ i, 1 ≤ i → i < 2 * Rank.r → ρ (uVar i) * S i * ρ (uVar i) + ρ (uVar i) * ρ (uVar i) =
      (l : Module.End ℤ V) * (ρ (uVar i) * ρ (uVar i)) + (l : Module.End ℤ V) * (ρ (uVar (i - 1)) * ρ (uVar (i + 1)) * S i))
include hcs hd

theorem bernstein_relation_alphaB (b : ℕ) (h1 : 1 ≤ b) (h2 : b < 2 * Rank.r) :
    kRingToEnd ρ hunit (alphaB ρ hunit l (b - 1)) * S b + kRingToEnd ρ hunit (alphaB ρ hunit l (b - 1)) =
      l • kRingToEnd ρ hunit (alphaB ρ hunit l (b - 1)) + S b * kRingToEnd ρ hunit (alphaB ρ hunit l b) := by
  have hd' := hd b h1 h2
  rw [← nsmul_eq_mul, ← nsmul_eq_mul] at hd'
  have e := BernsteinRelationCommute.bern l (b - 1) _ _ _ _ _ (S b) (kRingToEnd_vInv_mul_uVar ρ hunit (b - 1)) (uVar_mul_kRingToEnd_vInv ρ hunit b)
    (hcs b (b + 1) h1 h2 (by omega) (by omega)).symm
    (commute_kRingToEnd_vInv ρ hunit _ b (ρcomm ρ (b + 1) b)) hd'
  rw [kRingToEnd_alphaB, kRingToEnd_alphaB]
  have hb : b - 1 + 1 = b := by omega
  rw [hb] at e ⊢
  exact e

theorem reflection_commute_alphaB_of_ne (i c : ℕ) (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r) (hc : c < 2 * Rank.r) (hc1 : c ≠ i - 1) (hc2 : c ≠ i) :
    S i * kRingToEnd ρ hunit (alphaB ρ hunit l c) = kRingToEnd ρ hunit (alphaB ρ hunit l c) * S i := by
  rw [kRingToEnd_alphaB]
  have a1 : Commute (S i) (kRingToEnd ρ hunit (vInv ρ hunit c)) := commute_kRingToEnd_vInv ρ hunit _ c (hcs i c h1 h2 hc.le hc2)
  have a2 : Commute (S i) (ρ (uVar (c + 1))) := hcs i (c + 1) h1 h2 (by omega) (by omega)
  exact ((a1.mul_right a2).smul_right (l ^ c)).eq

theorem reflection_mul_esymmAlpha_comm (hl : IsUnit (l : Module.End ℤ V))
    (hq : ∀ i, 1 ≤ i → i < 2 * Rank.r → S i * S i + S i = (l : Module.End ℤ V) * S i + l)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r) (j : ℕ) :
    S i * kRingToEnd ρ hunit (esymmAlpha ρ hunit l j) = kRingToEnd ρ hunit (esymmAlpha ρ hunit l j) * S i := by
  let C : Subring (kRing ρ hunit) := (Subring.centralizer ({S i} : Set (Module.End ℤ V))).comap (kRingToEnd ρ hunit)
  have memC : ∀ k, S i * kRingToEnd ρ hunit k = kRingToEnd ρ hunit k * S i → k ∈ C := fun k hk => by
    show kRingToEnd ρ hunit k ∈ Subring.centralizer _
    rw [Subring.mem_centralizer_iff]; intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact hk
  suffices h : esymmAlpha ρ hunit l j ∈ C by
    have := (Subring.mem_centralizer_iff.mp h) (S i) (Set.mem_singleton _); exact this
  let p : Ixh := ⟨i - 1, by omega⟩
  let q : Ixh := ⟨i, hi2⟩
  have hpq : q ≠ p := fun e => by have := congrArg Fin.val e; simp [p, q] at this; omega
  have hnd : (Finset.univ : Finset Ixh).val.Nodup := Finset.univ.nodup
  have hu : (Finset.univ : Finset Ixh).val = p ::ₘ q ::ₘ (((Finset.univ : Finset Ixh).val.erase p).erase q) := by
    rw [Multiset.cons_erase (Multiset.mem_erase_of_ne hpq |>.mpr (Finset.mem_univ _)),
      Multiset.cons_erase (Finset.mem_univ _)]
  have hesA : esymmAlpha ρ hunit l j = ((Finset.univ : Finset Ixh).val.map (fun b => alphaB ρ hunit l b.val)).esymm j := by
    rw [Finset.esymm_map_val]; rfl
  rw [hesA, hu, Multiset.map_cons, Multiset.map_cons]
  have hb := bernstein_relation_alphaB ρ hunit l S hcs hd i hi1 hi2
  have hq' : S i * S i + S i = l • S i + l • 1 := by rw [hq i hi1 hi2, nsmul_eq_mul, nsmul_one]
  have hb' := BernsteinRelationCommute.bern_dual l hl _ _ _ hq' hb
  refine esymm_mem2 C _ _ _ (fun z hz => ?_) (memC _ ?_) (memC _ ?_) j
  · obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hz
    have hc' := (hnd.erase p).mem_erase_iff.mp hc
    have hc'' := hnd.mem_erase_iff.mp hc'.2
    refine memC _ (reflection_commute_alphaB_of_ne ρ hunit l S hcs hd i c.val hi1 hi2 c.isLt (fun e => hc''.1 (Fin.ext e)) (fun e => hc'.1 (Fin.ext e)))
  · rw [map_add]; exact BernsteinRelationCommute.comm_sum l _ _ _ hb hb'
  · rw [map_mul]
    exact BernsteinRelationCommute.comm_prod l _ _ _ (by rw [← map_mul, ← map_mul, mul_comm]) hb hb'

theorem apply_alphaB_pred_mul_eq_smul (P : Module.End ℤ V) (hps : ∀ i, 1 ≤ i → i < 2 * Rank.r → P * S i = (l : Module.End ℤ V) * P)
    (b : ℕ) (h1 : 1 ≤ b) (h2 : b < 2 * Rank.r) (a : kRing ρ hunit)
    (ha : S b * kRingToEnd ρ hunit a = kRingToEnd ρ hunit a * S b) (v : V) (hv : S b v = l • v) :
    P (kRingToEnd ρ hunit (alphaB ρ hunit l (b - 1) * a) v) = l • P (kRingToEnd ρ hunit (alphaB ρ hunit l b * a) v) := by
  have hb := congrArg (fun X => P (X (kRingToEnd ρ hunit a v))) (bernstein_relation_alphaB ρ hunit l S hcs hd b h1 h2)
  have hsw : S b (kRingToEnd ρ hunit a v) = l • kRingToEnd ρ hunit a v := by
    rw [← Module.End.mul_apply, ha, Module.End.mul_apply, hv, map_nsmul]
  have hPS : ∀ w, P (S b w) = l • P w := fun w => by
    rw [← Module.End.mul_apply, hps b h1 h2, Module.End.mul_apply, Module.End.natCast_apply]
  simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply, map_add, map_nsmul, hsw, hPS] at hb
  simp only [map_mul, Module.End.mul_apply]
  have := add_left_cancel hb
  rw [← this]

end

end EsymmSwapCommute
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryVanishing
namespace AbstractSatakeTelescoping
open IwahoriModel (Rank)
open EsymmInUVariables (uVar uVar_val_eq_X kRing generatorImageInKRing vInv alphaB kRingToEnd esymmAlpha map_esymmUPolynomial_eq_mul_esymmAlpha generatorImageInKRing_mul_vInv)
variable [Rank]

section
variable {V : Type} [AddCommGroup V] (ρ : MvPolynomial (Fin (2 * Rank.r + 1)) ℤ →+* Module.End ℤ V)
  (hunit : ∀ j, IsUnit (ρ (uVar j))) (l : ℕ) (S : ℕ → Module.End ℤ V) (P : Module.End ℤ V)

theorem reflection_commute_esymmAlpha (hl : IsUnit (l : Module.End ℤ V))
    (hq : ∀ i, 1 ≤ i → i < 2 * Rank.r → S i * S i + S i = (l : Module.End ℤ V) * S i + l)
    (hcs : ∀ i j, 1 ≤ i → i < 2 * Rank.r → j ≤ 2 * Rank.r → j ≠ i → S i * ρ (uVar j) = ρ (uVar j) * S i)
    (hd : ∀ i, 1 ≤ i → i < 2 * Rank.r → ρ (uVar i) * S i * ρ (uVar i) + ρ (uVar i) * ρ (uVar i) =
      (l : Module.End ℤ V) * (ρ (uVar i) * ρ (uVar i)) + (l : Module.End ℤ V) * (ρ (uVar (i - 1)) * ρ (uVar (i + 1)) * S i))
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r) (j : ℕ) :
    S i * kRingToEnd ρ hunit (esymmAlpha ρ hunit l j) = kRingToEnd ρ hunit (esymmAlpha ρ hunit l j) * S i :=
  EsymmSwapCommute.reflection_mul_esymmAlpha_comm ρ hunit l S hcs hd hl hq i hi1 hi2 j

theorem prod_alpha_range_telescope (j : ℕ) : ∏ k ∈ Finset.range j, alphaB ρ hunit l k =
    (l : kRing ρ hunit) ^ (∑ k ∈ Finset.range j, k) * vInv ρ hunit 0 * generatorImageInKRing ρ hunit j := by
  induction j with
  | zero => simp [mul_comm (vInv ρ hunit 0), generatorImageInKRing_mul_vInv]
  | succ j ih =>
    rw [Finset.prod_range_succ, ih, Finset.sum_range_succ, pow_add, alphaB]
    have := generatorImageInKRing_mul_vInv ρ hunit j
    linear_combination ((l : kRing ρ hunit) ^ (∑ k ∈ Finset.range j, k) * vInv ρ hunit 0 * (l : kRing ρ hunit) ^ j *
      generatorImageInKRing ρ hunit (j + 1)) * this

theorem prod_low (j : ℕ) (hj : j ≤ 2 * Rank.r) :
    ∏ b ∈ (Finset.univ : Finset Ixh).filter (fun b => b.val < j), alphaB ρ hunit l b.val =
      ∏ k ∈ Finset.range j, alphaB ρ hunit l k := by
  rw [Finset.prod_filter, Fin.prod_univ_eq_prod_range (fun k => if k < j then alphaB ρ hunit l k else 1), ← Finset.prod_filter]
  congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega

theorem low_eq (j : ℕ) (I : Finset Ixh) (hI : I.card = j)
    (hdown : ∀ b ∈ I, ∀ c : Ixh, c.val ≤ b.val → c ∈ I) :
    I = (Finset.univ : Finset Ixh).filter (fun b => b.val < j) := by
  have hsub : I ⊆ (Finset.univ : Finset Ixh).filter (fun b => b.val < j) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have : Finset.Iic b ⊆ I := fun c hc => hdown b hb c (by have := Finset.mem_Iic.mp hc; exact this)
    have := Finset.card_le_card this
    rw [Fin.card_Iic, hI] at this; omega
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [hI]
  calc ((Finset.univ : Finset Ixh).filter (fun b => b.val < j)).card
      ≤ (Finset.range j).card := Finset.card_le_card_of_injOn (fun b => b.val)
          (fun b hb => by simpa using hb) (fun a _ b _ e => Fin.ext e)
    _ = j := Finset.card_range j

theorem sort_all (hl : IsUnit (l : Module.End ℤ V)) (h0 : ρ (uVar 0) = 1)
    (hq : ∀ i, 1 ≤ i → i < 2 * Rank.r → S i * S i + S i = (l : Module.End ℤ V) * S i + l)
    (hcs : ∀ i j, 1 ≤ i → i < 2 * Rank.r → j ≤ 2 * Rank.r → j ≠ i → S i * ρ (uVar j) = ρ (uVar j) * S i)
    (hd : ∀ i, 1 ≤ i → i < 2 * Rank.r → ρ (uVar i) * S i * ρ (uVar i) + ρ (uVar i) * ρ (uVar i) =
      (l : Module.End ℤ V) * (ρ (uVar i) * ρ (uVar i)) + (l : Module.End ℤ V) * (ρ (uVar (i - 1)) * ρ (uVar (i + 1)) * S i))
    (hps : ∀ i, 1 ≤ i → i < 2 * Rank.r → P * S i = (l : Module.End ℤ V) * P)
    (v : V) (hv : ∀ i, 1 ≤ i → i < 2 * Rank.r → S i v = l • v) (j : ℕ) (hj : j ≤ 2 * Rank.r)
    (I : Finset Ixh) (hI : I ∈ Finset.powersetCard j Finset.univ) :
    l ^ (∑ b ∈ I, b.val) • P (kRingToEnd ρ hunit (∏ b ∈ I, alphaB ρ hunit l b.val) v) = l ^ (j * (j - 1)) • P (ρ (uVar j) v) := by
  have hmain : ∀ n, ∀ I : Finset Ixh, I.card = j → ∑ b ∈ I, b.val = n →
      l ^ n • P (kRingToEnd ρ hunit (∏ b ∈ I, alphaB ρ hunit l b.val) v) = l ^ (j * (j - 1)) • P (ρ (uVar j) v) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro I hI hn
    by_cases hex : ∃ b ∈ I, 1 ≤ b.val ∧ ∀ c ∈ I, c.val + 1 ≠ b.val
    · obtain ⟨b, hb, hb1, hbc⟩ := hex
      let p : Ixh := ⟨b.val - 1, by omega⟩
      have hp : p ∉ I := fun h => hbc p h (by simp only [p]; omega)
      have hpe : p ∉ I.erase b := fun h => hp (Finset.mem_of_mem_erase h)
      have hprodI : ∏ c ∈ I, alphaB ρ hunit l c.val = alphaB ρ hunit l b.val * ∏ c ∈ I.erase b, alphaB ρ hunit l c.val :=
        (Finset.mul_prod_erase I _ hb).symm
      have hprodI' : ∏ c ∈ insert p (I.erase b), alphaB ρ hunit l c.val =
          alphaB ρ hunit l (b.val - 1) * ∏ c ∈ I.erase b, alphaB ρ hunit l c.val := Finset.prod_insert hpe
      have hsumI : ∑ c ∈ I.erase b, c.val + b.val = n := by rw [Finset.sum_erase_add _ _ hb, hn]
      have hsumI' : ∑ c ∈ insert p (I.erase b), c.val = (b.val - 1) + ∑ c ∈ I.erase b, c.val :=
        Finset.sum_insert hpe
      have hcard' : (insert p (I.erase b)).card = j := by
        rw [Finset.card_insert_of_notMem hpe, Finset.card_erase_of_mem hb, hI]
        have := Finset.card_pos.mpr ⟨b, hb⟩; omega
      have ha : S b.val * kRingToEnd ρ hunit (∏ c ∈ I.erase b, alphaB ρ hunit l c.val) =
          kRingToEnd ρ hunit (∏ c ∈ I.erase b, alphaB ρ hunit l c.val) * S b.val := by
        let C : Subring (kRing ρ hunit) := (Subring.centralizer ({S b.val} : Set (Module.End ℤ V))).comap (kRingToEnd ρ hunit)
        have hC : (∏ c ∈ I.erase b, alphaB ρ hunit l c.val) ∈ C := Subring.prod_mem _ fun c hc => by
          show kRingToEnd ρ hunit _ ∈ Subring.centralizer _
          rw [Subring.mem_centralizer_iff]; intro z hz; rw [Set.mem_singleton_iff.mp hz]
          have hc' := Finset.mem_erase.mp hc
          exact EsymmSwapCommute.reflection_commute_alphaB_of_ne ρ hunit l S hcs hd b.val c.val hb1 b.isLt c.isLt
            (fun e => hbc c hc'.2 (by omega)) (fun e => hc'.1 (Fin.ext e))
        exact (Subring.mem_centralizer_iff.mp hC) (S b.val) (Set.mem_singleton _)
      have hsw := EsymmSwapCommute.apply_alphaB_pred_mul_eq_smul ρ hunit l S hcs hd P hps b.val hb1 b.isLt _ ha v (hv b.val hb1 b.isLt)
      have := ih _ (by omega) _ hcard' hsumI'
      rw [← this, hprodI', hsw, hprodI, smul_smul, ← pow_succ]
      congr 2; omega
    · simp only [not_exists, not_and, not_forall, not_not] at hex
      have hdn : ∀ d : ℕ, ∀ b ∈ I, ∀ c : Ixh, c.val + d = b.val → c ∈ I := by
        intro d
        induction d with
        | zero => intro b hb c hc; have : c = b := Fin.ext (by omega); rwa [this]
        | succ d ih2 =>
          intro b hb c hc
          obtain ⟨c', hc', e⟩ := hex b hb (by omega)
          exact ih2 c' hc' c (by omega)
      have hlow := low_eq j I hI (fun b hb c hcb => hdn (b.val - c.val) b hb c (by omega))
      have hsl : ∑ b ∈ (Finset.univ : Finset Ixh).filter (fun b => b.val < j), b.val = ∑ k ∈ Finset.range j, k := by
        rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun k => if k < j then k else 0), ← Finset.sum_filter]
        congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hlow] at hn ⊢
      rw [prod_low ρ hunit l j hj, prod_alpha_range_telescope]
      have hv0 : kRingToEnd ρ hunit (vInv ρ hunit 0) = 1 := by
        have := EsymmSwapCommute.kRingToEnd_vInv_mul_uVar ρ hunit 0; rwa [h0, mul_one] at this
      simp only [map_mul, map_pow, map_natCast, hv0, mul_one]
      rw [← Nat.cast_pow, Module.End.mul_apply, Module.End.natCast_apply, map_nsmul, smul_smul, ← pow_add]
      have h2 := Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self j)
      rw [← hn, hsl, Finset.sum_range_id]
      show l ^ _ • P (ρ (uVar j) v) = _
      congr 2; omega
  exact hmain _ I (Finset.mem_powersetCard.mp hI).2 rfl

end

theorem sum_powersetCard_eq_subsetCosumPowSum (l h j : ℕ) : ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin h)),
    l ^ (∑ b ∈ I, (h - 1 - b.val)) = SubsetCosumPowerSum.subsetCosumPowSum l h j := by
  unfold SubsetCosumPowerSum.subsetCosumPowSum
  have e : Finset.range h = (Finset.univ : Finset (Fin h)).map Fin.valEmbedding := by
    ext x; simp only [Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨b, hb⟩ => hb ▸ b.isLt⟩
  rw [e, Finset.powersetCard_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp [Finset.sum_map]

theorem zero_lt_flg (l m : ℕ) : 0 < fullFlagCount l m :=
  Finset.prod_pos fun i _ => Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, by simp⟩

theorem satAbs {V : Type} [AddCommGroup V] (l : ℕ) (hl : l ≠ 0) (ρ : MvPolynomial (Fin (2 * Rank.r + 1)) ℤ →+* Module.End ℤ V)
    (S : ℕ → Module.End ℤ V) (P : Module.End ℤ V)
    (hnat : ∀ n : ℕ, n ≠ 0 → IsUnit (n : Module.End ℤ V))
    (hunit : ∀ j, IsUnit (ρ (uVar j))) (h0 : ρ (uVar 0) = 1)
    (hq : ∀ i, 1 ≤ i → i < 2 * Rank.r → S i * S i + S i = (l : Module.End ℤ V) * S i + l)
    (hcs : ∀ i j, 1 ≤ i → i < 2 * Rank.r → j ≤ 2 * Rank.r → j ≠ i → S i * ρ (uVar j) = ρ (uVar j) * S i)
    (hd : ∀ i, 1 ≤ i → i < 2 * Rank.r → ρ (uVar i) * S i * ρ (uVar i) + ρ (uVar i) * ρ (uVar i) =
      (l : Module.End ℤ V) * (ρ (uVar i) * ρ (uVar i)) + (l : Module.End ℤ V) * (ρ (uVar (i - 1)) * ρ (uVar (i + 1)) * S i))
    (hps : ∀ i, 1 ≤ i → i < 2 * Rank.r → P * S i = (l : Module.End ℤ V) * P)
    (hpf : ∀ w, (∀ i, 1 ≤ i → i < 2 * Rank.r → S i w = l • w) → P w = fullFlagCount l (2 * Rank.r) • w)
    (j : ℕ) (hj : j ≤ 2 * Rank.r) (v g : V) (hv : ∀ i, 1 ≤ i → i < 2 * Rank.r → S i v = l • v)
    (hg : P (ρ (uVar j) v) = (l ^ (j * (2 * Rank.r - j)) * fullFlagCount l j * fullFlagCount l (2 * Rank.r - j)) • g) :
    ρ (esymmUPolynomial l j) v = l ^ (j * (j - 1) / 2) • ρ (∏ b : Ixh, .X b.castSucc) g := by
  have hlu := hnat l hl
  have hE := map_esymmUPolynomial_eq_mul_esymmAlpha ρ hunit l j
  set F := kRingToEnd ρ hunit (esymmAlpha ρ hunit l j) v with hFdef
  have hFs : ∀ i, 1 ≤ i → i < 2 * Rank.r → S i F = l • F := fun i h1 h2 => by
    rw [hFdef, ← Module.End.mul_apply, reflection_commute_esymmAlpha ρ hunit l S hlu hq hcs hd i h1 h2 j, Module.End.mul_apply,
      hv i h1 h2, map_nsmul]
  have hPF := hpf F hFs
  have hsum : P F = ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset Ixh),
      P (kRingToEnd ρ hunit (∏ b ∈ I, alphaB ρ hunit l b.val) v) := by
    simp only [hFdef, esymmAlpha, map_sum, LinearMap.sum_apply]
  have hexp : j * (j - 1) + j * (2 * Rank.r - j) = j * (2 * Rank.r - 1) := by
    rcases j with _ | j
    · simp
    · rw [← mul_add]; congr 1; omega
  have key : (l ^ (j * (2 * Rank.r - 1)) * fullFlagCount l (2 * Rank.r)) • F =
      (l ^ (j * (2 * Rank.r - 1)) * fullFlagCount l (2 * Rank.r)) • (l ^ (j * (j - 1) / 2) • g) := by
    have : ∀ I ∈ Finset.powersetCard j (Finset.univ : Finset Ixh),
        l ^ (j * (2 * Rank.r - 1)) • P (kRingToEnd ρ hunit (∏ b ∈ I, alphaB ρ hunit l b.val) v) =
        l ^ (∑ b ∈ I, (2 * Rank.r - 1 - b.val)) • (l ^ (j * (j - 1)) • P (ρ (uVar j) v)) := by
      intro I hI
      rw [← sort_all ρ hunit l S P hlu h0 hq hcs hd hps v hv j hj I hI, smul_smul, ← pow_add,
        ← Finset.sum_add_distrib]
      congr 2
      rw [Finset.sum_congr rfl (g := fun _ => 2 * Rank.r - 1) (fun b _ => by have := b.isLt; omega)]
      simp [(Finset.mem_powersetCard.mp hI).2]
    rw [mul_smul, ← hPF, hsum, Finset.smul_sum, Finset.sum_congr rfl this, ← Finset.sum_smul, sum_powersetCard_eq_subsetCosumPowSum, hg]
    simp only [smul_smul]
    congr 1
    have hc := SubsetCosumPowerSum.subsetCosumPowSum_mul_flg_mul_flg l (2 * Rank.r) j hj
    calc SubsetCosumPowerSum.subsetCosumPowSum l (2 * Rank.r) j * (l ^ (j * (j - 1)) * (l ^ (j * (2 * Rank.r - j)) * fullFlagCount l j * fullFlagCount l (2 * Rank.r - j)))
        = (SubsetCosumPowerSum.subsetCosumPowSum l (2 * Rank.r) j * fullFlagCount l j * fullFlagCount l (2 * Rank.r - j)) * (l ^ (j * (j - 1)) * l ^ (j * (2 * Rank.r - j))) := by ring
      _ = _ := by rw [hc, ← pow_add, hexp]; ring
  have hcan : F = l ^ (j * (j - 1) / 2) • g := by
    have hn0 : l ^ (j * (2 * Rank.r - 1)) * fullFlagCount l (2 * Rank.r) ≠ 0 :=
      Nat.mul_ne_zero (pow_ne_zero _ hl) (zero_lt_flg l _).ne'
    have hinj := ((Module.End.isUnit_iff _).mp (hnat _ hn0)).1
    apply hinj; simpa only [Module.End.natCast_apply] using key
  rw [hE, Module.End.mul_apply, ← hFdef, hcan, map_nsmul]

end AbstractSatakeTelescoping
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace UnitaryVanishing
namespace ParahoricSatakeIdentity
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
open EsymmInUVariables (uVar uVar_val_eq_X)
variable [Rank]

theorem nsmul_cancel {A : Type} [AddCommGroup A] [Module ℚ A] {n : ℕ} (hn : n ≠ 0) {a b : A}
    (h : n • a = n • b) : a = b := by
  have := congrArg (fun x => (n : ℚ)⁻¹ • x) h
  simp only [← Nat.cast_smul_eq_nsmul ℚ, smul_smul] at this
  rwa [inv_mul_cancel₀ (by exact_mod_cast hn), one_smul, one_smul] at this

section
variable {E : Type} [Field E] [NumberField E] (u : AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0) (A : Type) [AddCommGroup A]

theorem parahoricSubgroup_anti {S S' : Set ℕ} (h : S' ⊆ S) : ParahoricSubgroup u l hl S ≤ ParahoricSubgroup u l hl S' :=
  inf_le_inf_left _ (biInf_mono h)

theorem dcOp_add_of_finite_orbit {G : Type} [Group G] (H₁ H₂ : Subgroup G) (g : G)
    (hfin : (MulAction.orbit H₁ (g : G ⧸ H₂)).Finite) (f f' : G → A) :
    doubleCosetOperator₄ H₁ H₂ g (f + f') = doubleCosetOperator₄ H₁ H₂ g f + doubleCosetOperator₄ H₁ H₂ g f' := by
  funext x; simp only [doubleCosetOperator₄, Pi.add_apply]; exact finsum_mem_add_distrib hfin

def mkEnd (D : (LocalGL₃ u → A) → LocalGL₃ u → A) (hadd : ∀ f f', D (f + f') = D f + D f')
    (hinv : ∀ f, IsRightInvariantUnder (IwH u l hl) f → IsRightInvariantUnder (IwH u l hl) (D f)) : Module.End ℤ (RightInvariantFunctions₄ (IwH u l hl) A) :=
  AddMonoidHom.toIntLinearMap
  { toFun := fun f => ⟨D f.1, hinv f.1 f.2⟩
    map_zero' := Subtype.ext (show D 0 = 0 by simpa using hadd 0 0)
    map_add' := fun f f' => Subtype.ext (hadd f.1 f'.1) }

theorem mkEnd_apply (D : (LocalGL₃ u → A) → LocalGL₃ u → A) (hadd : ∀ f f', D (f + f') = D f + D f')
    (hinv : ∀ f, IsRightInvariantUnder (IwH u l hl) f → IsRightInvariantUnder (IwH u l hl) (D f)) (f : RightInvariantFunctions₄ (IwH u l hl) A) :
    (mkEnd u l hl A D hadd hinv f).1 = D f.1 := rfl

theorem opS_add (hdg : DegOne u l) (hc : LevelDoubleCosetDecomposition) (i : ℕ) (f f' : LocalGL₃ u → A) : opS u l hl i (f + f') = opS u l hl i f + opS u l hl i f' :=
  dcOp_add_of_finite_orbit A _ _ _ ((hc E u l hl hdg sAll).2.1 sAll _) f f'

theorem opP_add (hdg : DegOne u l) (hc : LevelDoubleCosetDecomposition) (f f' : LocalGL₃ u → A) : opP u l hl (f + f') = opP u l hl f + opP u l hl f' :=
  dcOp_add_of_finite_orbit A _ _ _ ((hc E u l hl hdg ∅).2.1 sAll _) f f'

def sEnd (hdg : DegOne u l) (hr : IwahoriHeckeRelations) (hc : LevelDoubleCosetDecomposition) (i : ℕ) : Module.End ℤ (RightInvariantFunctions₄ (IwH u l hl) A) :=
  if hi : 1 ≤ i ∧ i < 2 * Rank.r then
    mkEnd u l hl A (opS u l hl i) (opS_add u l hl A hdg hc i) (fun f hf => (hr E u l hl hdg A f hf i hi.1 hi.2).1)
  else 0

theorem sEnd_apply (hdg : DegOne u l) (hr : IwahoriHeckeRelations) (hc : LevelDoubleCosetDecomposition) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r) (f : RightInvariantFunctions₄ (IwH u l hl) A) :
    (sEnd u l hl A hdg hr hc i f).1 = opS u l hl i f.1 := by
  simp only [sEnd, dif_pos (And.intro hi1 hi2)]; rfl

def pEnd (hdg : DegOne u l) (hn : IwahoriHeckeGenerationCounts) (hc : LevelDoubleCosetDecomposition) : Module.End ℤ (RightInvariantFunctions₄ (IwH u l hl) A) :=
  mkEnd u l hl A (opP u l hl) (opP_add u l hl A hdg hc) (fun f hf x k hk =>
    (hn E u l hl hdg A f).2.1 hf |>.1 x k (parahoricSubgroup_anti u l hl (Set.empty_subset _) hk))

theorem pEnd_apply (hdg : DegOne u l) (hn : IwahoriHeckeGenerationCounts) (hc : LevelDoubleCosetDecomposition) (f : RightInvariantFunctions₄ (IwH u l hl) A) : (pEnd u l hl A hdg hn hc f).1 = opP u l hl f.1 := rfl

end

theorem satakeActionOnSphericalVectors_of_relations (hr : IwahoriHeckeRelations) (hn : IwahoriHeckeGenerationCounts) (ho : UOneEqReflectionsMulRotation) (hc : LevelDoubleCosetDecomposition) : SatakeActionOnSphericalVectors := by
  intro E _ _ u l hl hdg A _ _ ρ hρ
  have hU : ∀ j (f : RightInvariantFunctions₄ (IwH u l hl) A), j ≤ 2 * Rank.r → (ρ (uVar j) f).1 = opU u l hl j f.1 := by
    intro j f hj; have := hρ ⟨j, by omega⟩ f; rwa [← uVar_val_eq_X] at this
  have hSa := sEnd_apply u l hl A hdg hr hc
  have hPa := pEnd_apply u l hl A hdg hn hc
  have hq : ∀ i, 1 ≤ i → i < 2 * Rank.r → sEnd u l hl A hdg hr hc i * sEnd u l hl A hdg hr hc i + sEnd u l hl A hdg hr hc i =
      (l : Module.End ℤ (RightInvariantFunctions₄ (IwH u l hl) A)) * sEnd u l hl A hdg hr hc i + l := by
    intro i h1 h2; refine LinearMap.ext fun f => Subtype.ext ?_
    have := (hr E u l hl hdg A f.1 f.2 i h1 h2).2.1
    simp only [Module.End.mul_apply, LinearMap.add_apply, Module.End.natCast_apply, Submodule.coe_add,
      Submodule.coe_smul_of_tower, hSa i h1 h2]
    exact this
  have hcs : ∀ i j, 1 ≤ i → i < 2 * Rank.r → j ≤ 2 * Rank.r → j ≠ i →
      sEnd u l hl A hdg hr hc i * ρ (uVar j) = ρ (uVar j) * sEnd u l hl A hdg hr hc i := by
    intro i j h1 h2 hj hji; refine LinearMap.ext fun f => Subtype.ext ?_
    have := (hr E u l hl hdg A f.1 f.2 i h1 h2).2.2.1 j hj hji
    simp only [Module.End.mul_apply, hSa i h1 h2, hU j _ hj]
    exact this
  have hd : ∀ i, 1 ≤ i → i < 2 * Rank.r → ρ (uVar i) * sEnd u l hl A hdg hr hc i * ρ (uVar i) + ρ (uVar i) * ρ (uVar i) =
      (l : Module.End ℤ (RightInvariantFunctions₄ (IwH u l hl) A)) * (ρ (uVar i) * ρ (uVar i)) +
        (l : Module.End ℤ (RightInvariantFunctions₄ (IwH u l hl) A)) * (ρ (uVar (i - 1)) * ρ (uVar (i + 1)) * sEnd u l hl A hdg hr hc i) := by
    intro i h1 h2; refine LinearMap.ext fun f => Subtype.ext ?_
    have := (hr E u l hl hdg A f.1 f.2 i h1 h2).2.2.2.1
    simp only [Module.End.mul_apply, LinearMap.add_apply, Module.End.natCast_apply, Submodule.coe_add,
      Submodule.coe_smul_of_tower, hSa i h1 h2, hU i _ h2.le, hU (i - 1) _ (by omega), hU (i + 1) _ (by omega)]
    exact this
  have hps : ∀ i, 1 ≤ i → i < 2 * Rank.r → pEnd u l hl A hdg hn hc * sEnd u l hl A hdg hr hc i =
      (l : Module.End ℤ (RightInvariantFunctions₄ (IwH u l hl) A)) * pEnd u l hl A hdg hn hc := by
    intro i h1 h2; refine LinearMap.ext fun f => Subtype.ext ?_
    have := (hr E u l hl hdg A f.1 f.2 i h1 h2).2.2.2.2.1
    simp only [Module.End.mul_apply, Module.End.natCast_apply, Submodule.coe_smul_of_tower, hSa i h1 h2, hPa]
    exact this
  have h0 : ρ (uVar 0) = 1 := by
    refine LinearMap.ext fun f => Subtype.ext ?_
    rw [hU 0 f (Nat.zero_le _)]; exact ((hn E u l hl hdg A f.1).2.1 f.2).2
  have hsph : ∀ w : RightInvariantFunctions₄ (IwH u l hl) A, (∀ i, 1 ≤ i → i < 2 * Rank.r → sEnd u l hl A hdg hr hc i w = l • w) →
      IsRightInvariantUnder (MxH u l hl) w.1 := by
    intro w hw
    refine (hn E u l hl hdg A w.1).1 fun i h1 h2 x k hk => ?_
    have H := (hr E u l hl hdg A w.1 w.2 i h1 h2).2.2.2.2.2.1 x k hk
    have e : opS u l hl i w.1 = l • w.1 := by rw [← hSa i h1 h2, hw i h1 h2]; rfl
    rw [e] at H; simp only [Pi.add_apply, Pi.smul_apply] at H
    apply nsmul_cancel (n := l + 1) (by omega)
    rw [succ_nsmul', succ_nsmul']; exact H
  have hpf : ∀ w : RightInvariantFunctions₄ (IwH u l hl) A, (∀ i, 1 ≤ i → i < 2 * Rank.r → sEnd u l hl A hdg hr hc i w = l • w) →
      pEnd u l hl A hdg hn hc w = fullFlagCount l (2 * Rank.r) • w := by
    intro w hw; apply Subtype.ext
    rw [hPa]; exact ((hn E u l hl hdg A w.1).2.2 (hsph w hw)).1
  have hnat : ∀ n : ℕ, n ≠ 0 → IsUnit (n : Module.End ℤ (RightInvariantFunctions₄ (IwH u l hl) A)) := by
    intro n hn0
    refine (Module.End.isUnit_iff _).mpr ⟨fun a b hab => ?_, fun w => ?_⟩
    · simp only [Module.End.natCast_apply] at hab
      exact Subtype.ext (funext fun x => nsmul_cancel hn0 (congrFun (congrArg Subtype.val hab) x))
    · refine ⟨⟨(n : ℚ)⁻¹ • w.1, fun x k hk => by simp only [Pi.smul_apply]; rw [w.2 x k hk]⟩, ?_⟩
      simp only [Module.End.natCast_apply]
      refine Subtype.ext (funext fun x => ?_)
      simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      rw [mul_inv_cancel₀ (by exact_mod_cast hn0), one_smul]
  have hu1 : IsUnit (ρ (uVar 1)) := by
    have hb := ho E u l hl hdg A
    refine (Module.End.isUnit_iff _).mpr ⟨fun a b hab => ?_, fun w => ?_⟩
    · have e := congrArg Subtype.val hab
      rw [hU 1 a (by have := Rank.pos; omega), hU 1 b (by have := Rank.pos; omega)] at e
      exact Subtype.ext (hb.injOn a.2 b.2 e)
    · obtain ⟨f, hf, e⟩ := hb.surjOn w.2
      refine ⟨⟨f, hf⟩, Subtype.ext ?_⟩
      rw [hU 1 _ (by have := Rank.pos; omega)]; exact e
  have hall := UOperatorUnits.units_all (2 * Rank.r) l (hnat l hl) (fun k => ρ (uVar k)) (sEnd u l hl A hdg hr hc) h0 hu1 hq hcs
    (fun j j' _ _ => ((Commute.all (uVar j) (uVar j')).map ρ).eq) hd
  have hunit : ∀ j, IsUnit (ρ (uVar j)) := by
    intro j
    by_cases hj : j ≤ 2 * Rank.r
    · exact hall j hj
    · simp only [uVar, dif_neg hj, map_one]; exact isUnit_one
  refine ⟨fun j => by rw [← uVar_val_eq_X]; exact hunit j, fun j hj f g hf hg => ?_⟩
  have hv : ∀ i, 1 ≤ i → i < 2 * Rank.r → sEnd u l hl A hdg hr hc i f = l • f := by
    intro i h1 h2; apply Subtype.ext
    rw [hSa i h1 h2]
    exact (hr E u l hl hdg A f.1 f.2 i h1 h2).2.2.2.2.2.2
      (fun x k hk => hf x k (parahoricSubgroup_anti u l hl (Set.empty_subset _) hk))
  have hgg : pEnd u l hl A hdg hn hc (ρ (uVar j) f) =
      (l ^ (j * (2 * Rank.r - j)) * fullFlagCount l j * fullFlagCount l (2 * Rank.r - j)) • g := by
    apply Subtype.ext
    rw [hPa, hU j f hj, Submodule.coe_smul_of_tower, hg]
    exact ((hn E u l hl hdg A f.1).2.2 hf).2 j hj |>.2
  exact AbstractSatakeTelescoping.satAbs l hl ρ _ _ hnat hunit h0 hq hcs hd hps hpf j hj f g hv hgg

end ParahoricSatakeIdentity

open IwahoriModel (Rank) in
variable [Rank] in
theorem satakeActionOnSphericalVectors_of_commute (hr : IwahoriHeckeRelations) (hn : IwahoriHeckeGenerationCounts) (ho : UOneEqReflectionsMulRotation) (hc : UOperatorsCommute) (h : LevelDoubleCosetDecomposition) : SatakeActionOnSphericalVectors :=
  ParahoricSatakeIdentity.satakeActionOnSphericalVectors_of_relations hr hn ho h
end UnitaryVanishing
end
end
