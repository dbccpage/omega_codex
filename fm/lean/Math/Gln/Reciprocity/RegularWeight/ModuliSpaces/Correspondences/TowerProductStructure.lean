import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.ComplexFibre
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.Main
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.DedekindStatement
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂ Trait IsProj)
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace IwahoriModel
open _root_.MiddleDegreeVanishing (SmoothAmbientOverTrait GenericallyEtaleCorrespondence CorrespondenceBaseChange₂ HasImagQuadraticSplitAtTwo ProdAt Reps SplitsCompletelyIn)
open IwahoriModel.VH (UUa IsLocalUnitaryEmbedding)
open IwahoriModel.SG (Dat Lev Sh NaiveModuliObject PELLocalDataAtPlace OvL ValuedInNumberField HeckePointDescription)
namespace ReductionTowerBase
section
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {L : SplitPlaceIdempotents D.O D.I}
theorem prim_mem (j u u' : D.I) (hu : u ≠ j) (hu' : u' ≠ j) (y : D.V) (n m m' : ℕ) (β : D.O) (hβ : L.IsUnitAtPlace j β)
    (h1 : L.l ^ n • y ∈ D.Λ) (h2 : (1 - L.e j) ^ n • y ∈ D.Λ)
    (h3 : (β * (1 - L.e u) ^ m * (1 - L.e u') ^ m') • y ∈ D.Λ) : y ∈ D.Λ := by
  let J : Ideal D.O := Submodule.comap (LinearMap.toSpanSingleton D.O D.V y) D.Λ
  have hJ : ∀ x : D.O, x • y ∈ D.Λ → x ∈ J := fun x h => h
  by_contra hy
  have hne : J ≠ ⊤ := fun h => hy (by
    have : (1 : D.O) ∈ J := h ▸ Submodule.mem_top
    have h' : (1 : D.O) • y ∈ D.Λ := this
    rwa [one_smul] at h')
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal J hne
  have hP := hM.isPrime
  have hl : (L.l : D.O) ∈ M := hP.mem_of_pow_mem n (hle (hJ _ (by
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]; exact h1)))
  have he : 1 - L.e j ∈ M := hP.mem_of_pow_mem n (hle (hJ _ h2))
  have key : ∀ x, x ≠ j → 1 - L.e x ∉ M := fun x hx h => by
    obtain ⟨b, hb⟩ := L.e_orth x j hx
    refine hP.one_notMem ?_
    have : (1 : D.O) = (1 - L.e x) + (L.l : D.O) * b + L.e x * (1 - L.e j) := by rw [← hb]; ring
    rw [this]
    exact M.add_mem (M.add_mem h (M.mul_mem_right _ hl)) (M.mul_mem_left _ he)
  rcases hP.mem_or_mem (hle (hJ _ h3)) with h | h
  · rcases hP.mem_or_mem h with h | h
    · obtain ⟨z, b', hb⟩ := L.split j β
      have hz : ¬ (L.l : ℤ) ∣ z := by
        rintro ⟨q, rfl⟩
        exact hβ (q * L.e j + b') (by rw [hb]; push_cast; ring)
      have hc : IsCoprime (L.l : ℤ) z := (Nat.prime_iff_prime_int.1 L.prime).irreducible.coprime_iff_not_dvd.2 hz
      obtain ⟨s, t, hst⟩ := hc
      have hzM : (z : D.O) ∈ M := by
        have : (z : D.O) = β * L.e j - (L.l : D.O) * b' + z * (1 - L.e j) := by rw [hb]; ring
        rw [this]
        exact M.add_mem (M.sub_mem (M.mul_mem_right _ h) (M.mul_mem_right _ hl)) (M.mul_mem_left _ he)
      refine hP.one_notMem ?_
      have : (1 : D.O) = s * (L.l : D.O) + t * z := by exact_mod_cast congrArg (Int.cast : ℤ → D.O) hst.symm
      rw [this]
      exact M.add_mem (M.mul_mem_left _ hl) (M.mul_mem_left _ hzM)
    · exact key u hu (hP.mem_of_pow_mem _ h)
  · exact key u' hu' (hP.mem_of_pow_mem _ h)
theorem map_inv_natCast_smul₂ {K V I : Type} [Field K] [AddCommGroup V] [Module ℚ V] (f : (I → K) →+ V) (N : ℕ) (hN : (N : K) ≠ 0)
    (a : I → K) : f ((N : K)⁻¹ • a) = (N : ℚ)⁻¹ • f a := by
  have h0 : (N : ℚ) ≠ 0 := by
    intro h
    have : N = 0 := by exact_mod_cast h
    exact hN (by rw [this, Nat.cast_zero])
  have : f a = (N : ℚ) • f ((N : K)⁻¹ • a) := by
    rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul K, smul_smul, mul_inv_cancel₀ hN, one_smul]
  rw [this, smul_smul, inv_mul_cancel₀ h0, one_smul]
variable {E : Type} [Field E] [NumberField E]
theorem l_ne {v : AutomorphyLiftingStatement.Pl E} {l : ℕ} (h : DegOne v l) : (l : DefiniteUnitaryGroup.Ew E v) ≠ 0 := fun e => by
  have h2 := h.2
  rw [e, map_zero] at h2
  exact WithZero.exp_ne_zero h2.symm
theorem zero_of_int {v : AutomorphyLiftingStatement.Pl E} {l : ℕ} (h : DegOne v l) (a : VLf v)
    (ha : ∀ n : ℕ, IsIntegralLocalVector ((((l ^ n : ℕ) : DefiniteUnitaryGroup.Ew E v))⁻¹ • a)) : a = 0 := by
  funext i
  by_contra hi
  have h0 : Valued.v (a i) ≠ 0 := (Valuation.ne_zero_iff _).2 hi
  have h1 := ha ((WithZero.log (Valued.v (a i))).natAbs + 1) i
  rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, Nat.cast_pow, map_pow, h.2, ← WithZero.exp_log h0,
    WithZero.log_exp, ← WithZero.exp_nsmul, ← WithZero.exp_neg, ← WithZero.exp_add, ← WithZero.exp_zero,
    WithZero.exp_le_exp] at h1
  simp only [nsmul_eq_mul] at h1
  push_cast at h1
  have := neg_abs_le (WithZero.log (Valued.v (a i)))
  omega
theorem off_aux {j : D.I} {v v' : AutomorphyLiftingStatement.Pl E} (W : PELLocalDataAtPlace D L j v) (hd : DegOne v' L.l) (f : VLf v' →+ D.V) (u : D.I)
    (h1 : u ≠ j) (h2 : u ≠ L.c j) (hf : ∀ a, ∃ n : ℕ, L.l ^ n • f a ∈ D.Λ ∧ (1 - L.e u) ^ n • f a ∈ D.Λ) (y : VLf v') :
    f y ∈ W.Vo := by
  obtain ⟨a, b, z, hz, hy⟩ := W.dec (f y)
  have key : ∀ y a b z, z ∈ W.Vo → f y = W.ι₁ a + W.ι₂ b + z → IsIntegralLocalVector a ∧ IsIntegralLocalVector b := fun y a b z hz hy => by
    obtain ⟨n, -, hn⟩ := hf y
    obtain ⟨n₁, p1, q1⟩ := W.pr₁ a
    obtain ⟨n₂, p2, q2⟩ := W.pr₂ b
    obtain ⟨β, b1, b2, b3⟩ := W.off z hz
    have e1 : W.ι₁ a ∈ D.Λ := by
      refine prim_mem j u (L.c j) h1 (L.c_ne j) _ n₁ n n₂ β b1 p1 q1 ?_
      have : W.ι₁ a = f y - W.ι₂ b - z := by rw [hy]; abel
      rw [this, smul_sub, smul_sub]
      refine D.Λ.sub_mem (D.Λ.sub_mem ?_ ?_) ?_
      · rw [mul_right_comm, mul_smul]; exact D.Λ.smul_mem _ hn
      · rw [mul_smul]; exact D.Λ.smul_mem _ q2
      · rw [mul_assoc, mul_comm, mul_smul]; exact D.Λ.smul_mem _ b3
    have e2 : W.ι₂ b ∈ D.Λ := by
      refine prim_mem (L.c j) u j h2 (L.c_ne j).symm _ n₂ n n₁ β b2 p2 q2 ?_
      have : W.ι₂ b = f y - W.ι₁ a - z := by rw [hy]; abel
      rw [this, smul_sub, smul_sub]
      refine D.Λ.sub_mem (D.Λ.sub_mem ?_ ?_) ?_
      · rw [mul_right_comm, mul_smul]; exact D.Λ.smul_mem _ hn
      · rw [mul_smul]; exact D.Λ.smul_mem _ q1
      · rw [mul_assoc, mul_comm, mul_smul]; exact D.Λ.smul_mem _ b3
    exact ⟨((W.mem a 0 0 W.Vo.zero_mem).1 (by simpa using e1)).1, ((W.mem 0 b 0 W.Vo.zero_mem).1 (by simpa using e2)).2.1⟩
  have hn : ∀ n : ℕ, IsIntegralLocalVector ((((L.l ^ n : ℕ) : DefiniteUnitaryGroup.Ew E v))⁻¹ • a) ∧ IsIntegralLocalVector ((((L.l ^ n : ℕ) : DefiniteUnitaryGroup.Ew E v))⁻¹ • b) := fun n => by
    have c1 : ((L.l ^ n : ℕ) : DefiniteUnitaryGroup.Ew E v) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ (l_ne W.deg)
    have c2 : ((L.l ^ n : ℕ) : DefiniteUnitaryGroup.Ew E v') ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ (l_ne hd)
    refine key ((((L.l ^ n : ℕ) : DefiniteUnitaryGroup.Ew E v'))⁻¹ • y) _ _ (((L.l ^ n : ℕ) : ℚ)⁻¹ • z) (W.Vo.smul_mem _ hz) ?_
    rw [map_inv_natCast_smul₂ f _ c2, map_inv_natCast_smul₂ W.ι₁ _ c1, map_inv_natCast_smul₂ W.ι₂ _ c1, hy, smul_add, smul_add]
  rw [hy, zero_of_int W.deg a fun n => (hn n).1, zero_of_int W.deg b fun n => (hn n).2]
  simpa using hz
theorem off_ex {j j' : D.I} {v v' : AutomorphyLiftingStatement.Pl E} (W : PELLocalDataAtPlace D L j v) (W' : PELLocalDataAtPlace D L j' v') (h1 : j' ≠ j) (h2 : j' ≠ L.c j)
    (y : VLf v') : W'.ι₁ y ∈ W.Vo ∧ W'.ι₂ y ∈ W.Vo :=
  ⟨off_aux W W'.deg _ j' h1 h2 W'.pr₁ y, off_aux W W'.deg _ (L.c j') (fun h => h2 (by rw [← h, L.cc]))
    (fun h => h1 (by rw [← L.cc j', h, L.cc])) W'.pr₂ y⟩
end
theorem gal_ex (hG : IwahoriModel.SG.GalAct) (hF : IwahoriModel.SG.LevFin) {b : TowerBaseData} {i₀ i : Lev b.D} {dm : ℕ} (X₀ : TowerLevelModel b i₀ dm)
    (X : TowerLevelModel b i dm) (π : X.S.X ⟶ X₀.S.X) (hk : HeckePointDescription X₀.S X.S 1 π) (p e : ℕ) (h₀ : IsUnit (i₀.m : b.O₀))
    (h₁ : IsUnit (i.m : b.O₀)) (le : i.K ≤ i₀.K) (nrm : ∀ a ∈ i₀.K, ∀ x ∈ i.K, a * x * a⁻¹ ∈ i.K)
    (pw : ∀ a ∈ i₀.K, a ^ p ^ e ∈ i.K) : ∃ (Δ : Type) (_ : Group Δ) (_ : Finite Δ) (σ : Δ → (X.S.X ⟶ X.S.X)),
    IsPGroup p Δ ∧ UniformisedCompactification.IsGal π σ := by
  obtain ⟨Δ, _, q, σ, hs, hker, hgal, -⟩ := hG b.k b.D i₀ i b.O₀ b.s₀ X₀.S X.S π b.inj X₀.ok X.ok h₀ h₁
    (SmoothOfRelativeDimension.smooth dm _) (SmoothOfRelativeDimension.smooth dm _) le nrm hk
  have hker' : q.ker = i.K.subgroupOf i₀.K := by
    ext a; rw [MonoidHom.mem_ker, hker, Subgroup.mem_subgroupOf]
  have hfi : q.ker.FiniteIndex := hker' ▸ hF b.k b.D i₀ i le
  have : Finite (i₀.K ⧸ q.ker) := Subgroup.finite_quotient_of_finiteIndex
  refine ⟨Δ, inferInstance, Finite.of_equiv _ (QuotientGroup.quotientKerEquivOfSurjective q hs).toEquiv, σ, fun x => ?_, hgal⟩
  obtain ⟨a, rfl⟩ := hs x
  exact ⟨e, by rw [← map_pow, hker]; exact pw a.1 a.2⟩
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem prod_ex (hD : IsogenyCorrespondence.IsogenyLatticeDictionary) (c : UnitaryPELSetting F) (g : UnitarySimilitudeGroupData₂ F) (e𝒢 : g.𝒢 ≃* GUa F) (hε : ∀ x : UUa F, (e𝒢 (g.ε x)).1 = x.1)
    (N : ℕ) (i : Lev c.D) (hK : (g.K N).map e𝒢.toMonoidHom = Kof c i) (L : SplitPlaceIdempotents c.D.O c.D.I) (a : c.D.I) (w : Pl F)
    (W : PELLocalDataAtPlace c.D L a w) (j : GL (Fin (2 * Rank.r)) (Fv F w) →* UUa F) (hj : ∀ δ, (c.eG (W.inc δ)).1 = (j δ).1)
    (hn : ¬ L.l ∣ i.n) (ht : ¬ L.l ∣ i.t) (hm : ¬ L.l ∣ i.m) (hd : IsUnit (c.sC c.D.dis)) :
    ProdAt (g.ε.comp j) (UnitarySimilitudeShimura.KOs w (2 * Rank.r)) (g.K N) := by
  obtain ⟨d1, d2, -⟩ := hD c.k c.D i L a F w W ℂ c.sC 1 hn ht hm hd le_rfl (by have := Rank.pos; omega)
  let φ : g.𝒢 ≃* c.D.G := e𝒢.trans c.eG.symm
  have hφ : ∀ δ, φ (g.ε (j δ)) = W.inc δ := fun δ =>
    (MulEquiv.symm_apply_eq _).2 (Subtype.ext ((hε _).trans (hj δ).symm))
  have hmem : ∀ x, x ∈ g.K N ↔ φ x ∈ i.K := fun x => by
    have h1 : x ∈ g.K N ↔ e𝒢 x ∈ (g.K N).map e𝒢.toMonoidHom :=
      (Subgroup.mem_map_iff_mem (f := e𝒢.toMonoidHom) e𝒢.injective).symm
    have h2 : φ x ∈ i.K ↔ c.eG (φ x) ∈ Kof c i :=
      (Subgroup.mem_map_iff_mem (f := c.eG.toMonoidHom) c.eG.injective).symm
    rw [h1, h2, hK]
    show _ ↔ c.eG (c.eG.symm _) ∈ _
    rw [MulEquiv.apply_symm_apply]
    exact Iff.rfl
  refine ⟨fun h => ?_, fun x hx => ?_⟩
  · rw [MonoidHom.comp_apply, hmem, hφ]; exact d1 h
  · obtain ⟨b, hb, hc⟩ := d2 _ ((hmem x).1 hx)
    refine ⟨b, hb, fun h => φ.injective ?_⟩
    have := (hc h).eq
    have hi : φ (g.ε (j b))⁻¹ = (W.inc b)⁻¹ := (map_inv φ _).trans (congrArg _ (hφ b))
    simp only [MonoidHom.comp_apply, map_mul, hφ]
    exact hi ▸ this
theorem comm_ex (hP : UnitaryLevelProduct) (c : UnitaryPELSetting F) (L : SplitPlaceIdempotents c.D.O c.D.I) {a a' : c.D.I} {w w' : Pl F} (W : PELLocalDataAtPlace c.D L a w)
    (W' : PELLocalDataAtPlace c.D L a' w') (j : GL (Fin (2 * Rank.r)) (Fv F w) →* UUa F) (j' : GL (Fin (2 * Rank.r)) (Fv F w') →* UUa F)
    (hj : ∀ δ, (c.eG (W.inc δ)).1 = (j δ).1) (hj' : ∀ δ, (c.eG (W'.inc δ)).1 = (j' δ).1) (l : IsLocalUnitaryEmbedding w j)
    (l' : IsLocalUnitaryEmbedding w' j') (h1 : w' ≠ w) (h2 : w' ≠ UnitaryLift.cP w) (x) (y) : Commute (W.inc x) (W'.inc y) := by
  have h := ((hP F).2.2 w w' j j' l l' h1 h2 x y).eq
  refine c.eG.injective (Subtype.ext ?_)
  have h' := congrArg Subtype.val h
  simp only [map_mul, Subgroup.coe_mul, hj, hj'] at h' ⊢
  exact h'
end ReductionTowerBase
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel
open IwahoriModel.SG (Dat Lev Sh NaiveModuliObject PELLocalDataAtPlace HeckePointDescription InfiniteLevelPoint Rel)
open _root_.UnitaryShimuraModels (IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS (Hom)
def HeckeCorrMapExists : Prop := ∀ (b : TowerBaseData) (i i' : Lev b.D) (dm : ℕ) (X : TowerLevelModel b i dm) (X' : TowerLevelModel b i' dm) (w : b.D.I) (E : Type) [Field E]
  [NumberField E] (v : AutomorphyLiftingStatement.Pl E) (lw : PELLocalDataAtPlace b.D b.L w v) (δ : b.D.G) (a : X'.S.X ⟶ X.S.X) [IsFinite a] [Etale a] (j : ℕ)
  (J' : IsogenyCorrespondence.HeckeCorrespondenceScheme X'.cx w j) (J : IsogenyCorrespondence.HeckeCorrespondenceScheme X.cx w j), 1 ≤ j → j ≤ 2 * Rank.r → i'.t = i.t → HeckePointDescription X.S X'.S δ a →
  (∀ x ∈ i'.K, δ⁻¹ * x * δ ∈ i.K) → (∀ g, Commute δ (lw.inc g)) → MovesLatticePrimeToL b δ →
  ∃ m : J'.C ⟶ J.C, m ≫ J.c₂ = J'.c₂ ≫ a ∧ m ≫ J.c₁ = J'.c₁ ≫ a ∧
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : b.O₀ →+* Ω), Function.Injective s →
      ∀ g ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j, ∀ (z : Sp Ω ⟶ J'.C) (p p' q q' : InfiniteLevelPoint b.D (s.comp b.s₀)),
      IsogenyCorrespondence.IsPt J' s (lw.inc g) z p p' → Rel δ p q → Rel δ p' q' → IsogenyCorrespondence.IsPt J s (lw.inc g) (z ≫ m) q q') ∧
    ∀ (T : Type) [CommRing T] [IsNoetherianRing T] [IsLocalRing T] (s : b.O₀ →+* T) (x : Sp T ⟶ X'.S.X) (u' : NaiveModuliObject i' T)
      (u : NaiveModuliObject i T), X'.cx.IsObjectAtPoint s x u' → X.cx.IsObjectAtPoint s (x ≫ a) u → ∃ (N : ℕ) (ψ : Hom u'.X u.X) (χ : Hom u.X u'.X), ¬ b.L.l ∣ N ∧
      IsOrderLinearHom u'.ι u.ι ψ ∧ Hom.comp χ ψ = N • Hom.id _ ∧ ∀ (z : Sp T ⟶ J'.C) (u₁' : NaiveModuliObject i' T) (φ' : Hom u'.X u₁'.X)
        (u₁ : NaiveModuliObject i T) (φ : Hom u.X u₁.X), z ≫ J'.c₂ = x → J'.Rep s z u' u₁' φ' → J.Rep s (z ≫ m) u u₁ φ →
        ∃ (ψ₁ : Hom u₁'.X u₁.X) (χ₁ : Hom u₁.X u₁'.X), IsOrderLinearHom u₁'.ι u₁.ι ψ₁ ∧ Hom.comp χ₁ ψ₁ = N • Hom.id _ ∧
          Hom.comp ψ₁ φ' = Hom.comp φ ψ
def HeckeCorrMapCartesian : Prop := ∀ (b : TowerBaseData) (i i' : Lev b.D) (dm : ℕ) (X : TowerLevelModel b i dm) (X' : TowerLevelModel b i' dm) (w : b.D.I) (E : Type) [Field E]
  [NumberField E] (v : AutomorphyLiftingStatement.Pl E) (lw : PELLocalDataAtPlace b.D b.L w v) (δ : b.D.G) (a : X'.S.X ⟶ X.S.X) [IsFinite a] [Etale a] (j : ℕ)
  (J' : IsogenyCorrespondence.HeckeCorrespondenceScheme X'.cx w j) (J : IsogenyCorrespondence.HeckeCorrespondenceScheme X.cx w j), 1 ≤ j → j ≤ 2 * Rank.r → i'.t = i.t → HeckePointDescription X.S X'.S δ a →
  (∀ x ∈ i'.K, δ⁻¹ * x * δ ∈ i.K) → (∀ g, Commute δ (lw.inc g)) → MovesLatticePrimeToL b δ →
  ∀ m : J'.C ⟶ J.C, (m ≫ J.c₂ = J'.c₂ ≫ a ∧ m ≫ J.c₁ = J'.c₁ ≫ a ∧
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : b.O₀ →+* Ω), Function.Injective s →
      ∀ g ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j, ∀ (z : Sp Ω ⟶ J'.C) (p p' q q' : InfiniteLevelPoint b.D (s.comp b.s₀)),
      IsogenyCorrespondence.IsPt J' s (lw.inc g) z p p' → Rel δ p q → Rel δ p' q' → IsogenyCorrespondence.IsPt J s (lw.inc g) (z ≫ m) q q') ∧
    ∀ (T : Type) [CommRing T] [IsNoetherianRing T] [IsLocalRing T] (s : b.O₀ →+* T) (x : Sp T ⟶ X'.S.X) (u' : NaiveModuliObject i' T)
      (u : NaiveModuliObject i T), X'.cx.IsObjectAtPoint s x u' → X.cx.IsObjectAtPoint s (x ≫ a) u → ∃ (N : ℕ) (ψ : Hom u'.X u.X) (χ : Hom u.X u'.X), ¬ b.L.l ∣ N ∧
      IsOrderLinearHom u'.ι u.ι ψ ∧ Hom.comp χ ψ = N • Hom.id _ ∧ ∀ (z : Sp T ⟶ J'.C) (u₁' : NaiveModuliObject i' T) (φ' : Hom u'.X u₁'.X)
        (u₁ : NaiveModuliObject i T) (φ : Hom u.X u₁.X), z ≫ J'.c₂ = x → J'.Rep s z u' u₁' φ' → J.Rep s (z ≫ m) u u₁ φ →
        ∃ (ψ₁ : Hom u₁'.X u₁.X) (χ₁ : Hom u₁.X u₁'.X), IsOrderLinearHom u₁'.ι u₁.ι ψ₁ ∧ Hom.comp χ₁ ψ₁ = N • Hom.id _ ∧
          Hom.comp ψ₁ φ' = Hom.comp φ ψ) →
  IsPullback m J'.c₂ J.c₂ a
theorem cjMap_of (hA : HeckeCorrMapExists) (hB : HeckeCorrMapCartesian) : HeckeCorrCompatPrimeToL := by
  intro b i i' dm X X' w E _ _ v lw δ a _ _ j J' J h1 h2 h3 h4 h5 h6 h7
  obtain ⟨m, hm⟩ := hA b i i' dm X X' w E v lw δ a j J' J h1 h2 h3 h4 h5 h6 h7
  exact ⟨m, hB b i i' dm X X' w E v lw δ a j J' J h1 h2 h3 h4 h5 h6 h7 m hm, hm.2.1, hm.2.2.1,
    fun T _ _ _ s z u' u₁' φ' u u₁ φ r' r => by
      have h : X.cx.IsObjectAtPoint s ((z ≫ J'.c₂) ≫ a) u := by rw [Category.assoc, ← hm.1, ← Category.assoc]; exact J.at₂ r
      obtain ⟨N, ψ, χ, e1, e2, e3, H⟩ := hm.2.2.2 T s _ u' u (J'.at₂ r') h
      obtain ⟨ψ₁, χ₁, f1, f2, f3⟩ := H z u₁' φ' u₁ φ rfl r' r
      exact ⟨N, ψ, ψ₁, χ, χ₁, e1, e2, f1, e3, f2, f3⟩⟩
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.GenericFibrePointLifting
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open IwahoriModel.SG (Lev HeckePointDescription InfiniteLevelPoint Rel PELLocalDataAtPlace)
open IwahoriModel.IsogenyCorrespondence.HeckeCorrLegsFinite (exists_marked_point_of_geometric_point ofP_eq_of_rel rel_ex rel_one)

theorem onto (ent : IwahoriModel.SG.Entry) (oa : IsogenyCorrespondence.ObjAt) (cp : IsogenyCorrespondence.HeckeCorrGeometricPoints) {b : TowerBaseData} {i i' : Lev b.D} {dm : ℕ} {X : TowerLevelModel b i dm}
    {X' : TowerLevelModel b i' dm} {w : b.D.I} {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E} (lw : PELLocalDataAtPlace b.D b.L w v)
    {δ : b.D.G} {a : X'.S.X ⟶ X.S.X} {j : ℕ} (J' : IsogenyCorrespondence.HeckeCorrespondenceScheme X'.cx w j) (J : IsogenyCorrespondence.HeckeCorrespondenceScheme X.cx w j) (h1 : 1 ≤ j)
    (h2 : j ≤ 2 * Rank.r) (hk : HeckePointDescription X.S X'.S δ a) (m : J'.C ⟶ J.C) (wm : m ≫ J.c₂ = J'.c₂ ≫ a)
    (hm : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : b.O₀ →+* Ω), Function.Injective s →
      ∀ g ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j, ∀ (z : Sp Ω ⟶ J'.C) (p p' q q' : InfiniteLevelPoint b.D (s.comp b.s₀)),
      IsogenyCorrespondence.IsPt J' s (lw.inc g) z p p' → Rel δ p q → Rel δ p' q' → IsogenyCorrespondence.IsPt J s (lw.inc g) (z ≫ m) q q')
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : b.O₀ →+* Ω) (hs : Function.Injective s)
    (t : Sp Ω ⟶ pullback J.c₂ a) (ht : t ≫ pullback.snd J.c₂ a ≫ X'.S.f = spm s) :
    ∃ z : Sp Ω ⟶ J'.C, z ≫ pullback.lift m J'.c₂ wm = t := by
  have hy : (t ≫ pullback.snd J.c₂ a) ≫ X'.S.f = spm s := by rw [Category.assoc]; exact ht
  have hza : (t ≫ pullback.fst J.c₂ a) ≫ J.c₂ = (t ≫ pullback.snd J.c₂ a) ≫ a := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  obtain ⟨p₀, u', hLv', hAt'⟩ := exists_marked_point_of_geometric_point (c := X'.cx) oa hs hy
  obtain ⟨p₂, hr₂⟩ := rel_ex (c := X.cx) (s := s) p₀ δ
  obtain ⟨u₂, hu₂⟩ := ent b.k b.D Ω (s.comp b.s₀) i p₂
  have hA2 : X.cx.IsObjectAtPoint s ((t ≫ pullback.snd J.c₂ a) ≫ a) u₂ := by
    have := hk.2 Ω s p₀ p₂ u' u₂ _ hs hr₂ hLv' hu₂ hAt'
    simpa [IsogenyCorrespondence.Cx.IsObjectAtPoint, Category.assoc] using this
  have hof : X.cx.IsPointOfTowerPoint s p₂ ((t ≫ pullback.fst J.c₂ a) ≫ J.c₂) := ⟨u₂, hu₂, by rw [hza]; exact hA2⟩
  obtain ⟨δ₀, h₀⟩ := IwahoriModel.ModuliPoints.InfiniteLevelPointLifts.heckeSet_nonempty (v := v) j
  obtain ⟨g, hg, p'', hI⟩ := (cp X.cx w j J E v lw Ω s h1 h2 hs δ₀ h₀).2.2.2.1 _ p₂ hof
  obtain ⟨p₁, hr₁⟩ := rel_ex (c := X'.cx) (s := s) p₀ (lw.inc g)
  have P' := cp X'.cx w j J' E v lw Ω s h1 h2 hs g hg
  obtain ⟨z', hz', -⟩ := P'.1 _ _ hr₁
  obtain ⟨q', hq'⟩ := rel_ex (c := X.cx) (s := s) p₁ δ
  have hI2 := hm Ω s hs g hg z' p₀ p₁ p₂ q' hz' hr₂ hq'
  have e1 : t ≫ pullback.fst J.c₂ a = z' ≫ m :=
    ((cp X.cx w j J E v lw Ω s h1 h2 hs g hg).2.2.2.2 g hg _ _ _ _ _ _ hI hI2).2
      ⟨1, X.cx.i.K.one_mem, rel_one _, by simp⟩
  have e2 : z' ≫ J'.c₂ = t ≫ pullback.snd J.c₂ a :=
    ofP_eq_of_rel X'.cx.i.K.one_mem (rel_one _) (P'.2.1 z' _ _ hz').1 ⟨u', hLv', hAt'⟩
  refine ⟨z', pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, pullback.lift_fst, ← e1]
  · rw [Category.assoc, pullback.lift_snd, e2]

end IwahoriModel.GenericFibrePointLifting
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.GenericFibrePointLifting
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS (Hom End)
open IwahoriModel.SG (Lev HeckePointDescription NaiveModuliObject)
open IwahoriModel.IsogenyCorrespondence.TopCorrLegsMono (exists_ring linearQuasiInvertible_of_atPlace pol_at lvl_two objectBaseChange_id rep_tr)

theorem dvdAt_of_isogeny_squares {c : IsogenyCorrespondence.Cx} {T : Type} [CommRing T] [IsNoetherianRing T] (hK : LocalIsogenyCalculus) (w : c.D.I) {u' a₁ b₁ : NaiveModuliObject c.i T}
    {i₂ : Lev c.D} {v u₁ : NaiveModuliObject i₂ T} (φ' : Hom u'.X a₁.X) (φ'' : Hom u'.X b₁.X) (φ : Hom v.X u₁.X)
    (ψ : Hom u'.X v.X) (N : ℕ) (hN : ¬ c.L.l ∣ N) (ψ₁ : Hom a₁.X u₁.X) (ψ₁' : Hom b₁.X u₁.X) (χ₁' : Hom u₁.X b₁.X)
    (g2 : Hom.comp χ₁' ψ₁' = N • Hom.id _) (f3 : Hom.comp ψ₁ φ' = Hom.comp φ ψ) (g3 : Hom.comp ψ₁' φ'' = Hom.comp φ ψ) :
    c.L.DividesAtPlace w (X := IsogenyCorrespondence.toAbelianSchemeWithAction u') (Y₁ := IsogenyCorrespondence.toAbelianSchemeWithAction a₁) (Y₂ := IsogenyCorrespondence.toAbelianSchemeWithAction b₁) φ' φ'' := by
  refine ⟨(N : c.D.O), Hom.comp χ₁' ψ₁, ((hK.dv _ _ c.L c.D.g T).1 w).2.2.2.2.2.1 N hN, ?_⟩
  have e : End.h ((IsogenyCorrespondence.toAbelianSchemeWithAction u').i (N : c.D.O)) = N • Hom.id u'.X := by
    rw [map_natCast]; exact (nsmul_one (A := End u'.X) N).symm
  rw [e, Hom.comp_nsmul_id, Hom.comp_assoc, f3, ← g3, ← Hom.comp_assoc, g2, Hom.nsmul_id_comp]

theorem pt_inj (hK : LocalIsogenyCalculus) (hO : IsogenyCorrespondence.ObjAt) {b : TowerBaseData} {i i' : Lev b.D} {dm : ℕ} {X : TowerLevelModel b i dm} {X' : TowerLevelModel b i' dm}
    {w : b.D.I} {δ : b.D.G} {a : X'.S.X ⟶ X.S.X} {j : ℕ} (J' : IsogenyCorrespondence.HeckeCorrespondenceScheme X'.cx w j) (J : IsogenyCorrespondence.HeckeCorrespondenceScheme X.cx w j)
    (hk : HeckePointDescription X.S X'.S δ a) (m : J'.C ⟶ J.C) (wm : m ≫ J.c₂ = J'.c₂ ≫ a)
    (H4 : ∀ (T : Type) [CommRing T] [IsNoetherianRing T] [IsLocalRing T] (s : b.O₀ →+* T) (x : Sp T ⟶ X'.S.X)
      (u' : NaiveModuliObject i' T) (u : NaiveModuliObject i T), X'.cx.IsObjectAtPoint s x u' → X.cx.IsObjectAtPoint s (x ≫ a) u → ∃ (N : ℕ) (ψ : Hom u'.X u.X)
      (χ : Hom u.X u'.X), ¬ b.L.l ∣ N ∧ IsOrderLinearHom u'.ι u.ι ψ ∧ Hom.comp χ ψ = N • Hom.id _ ∧ ∀ (z : Sp T ⟶ J'.C)
      (u₁' : NaiveModuliObject i' T) (φ' : Hom u'.X u₁'.X) (u₁ : NaiveModuliObject i T) (φ : Hom u.X u₁.X), z ≫ J'.c₂ = x →
      J'.Rep s z u' u₁' φ' → J.Rep s (z ≫ m) u u₁ φ → ∃ (ψ₁ : Hom u₁'.X u₁.X) (χ₁ : Hom u₁.X u₁'.X),
        IsOrderLinearHom u₁'.ι u₁.ι ψ₁ ∧ Hom.comp χ₁ ψ₁ = N • Hom.id _ ∧ Hom.comp ψ₁ φ' = Hom.comp φ ψ)
    (T : Type) [CommRing T] [IsNoetherianRing T] [IsLocalRing T] (z z' : Sp T ⟶ J'.C) (e1 : z ≫ m = z' ≫ m)
    (e2 : z ≫ J'.c₂ = z' ≫ J'.c₂) : z = z' := by
  obtain ⟨s, hs⟩ := exists_ring ((z ≫ J'.c₂) ≫ X'.S.f)
  obtain ⟨u', U'⟩ := (hO X'.cx).1 T s _ hs.symm
  have hxa : ((z ≫ J'.c₂) ≫ a) ≫ X.S.f = spm s := by rw [Category.assoc, hk.1]; exact hs.symm
  obtain ⟨u, U⟩ := (hO X.cx).1 T s _ hxa
  have a₁ : (z ≫ J'.c₁) ≫ X'.S.f = spm s := by rw [Category.assoc, J'.ov, ← Category.assoc]; exact hs.symm
  have b₁ : (z' ≫ J'.c₁) ≫ X'.S.f = spm s := by rw [Category.assoc, J'.ov, ← Category.assoc, ← e2]; exact hs.symm
  obtain ⟨p, A1⟩ := (hO X'.cx).1 T s _ a₁
  obtain ⟨q, B1⟩ := (hO X'.cx).1 T s _ b₁
  obtain ⟨φ', h⟩ := J'.ex s z u' p U' A1
  obtain ⟨φ'', h'⟩ := J'.ex s z' u' q (e2 ▸ U') B1
  have hz2 : (z ≫ m) ≫ J.c₂ = (z ≫ J'.c₂) ≫ a := by rw [Category.assoc, wm, ← Category.assoc]
  have c₁ : ((z ≫ m) ≫ J.c₁) ≫ X.S.f = spm s := by rw [Category.assoc, J.ov, ← Category.assoc, hz2]; exact hxa
  obtain ⟨u₁, V1⟩ := (hO X.cx).1 T s _ c₁
  obtain ⟨φ, hφ⟩ := J.ex s (z ≫ m) u u₁ (by rw [hz2]; exact U) V1
  have hφ' : J.Rep s (z' ≫ m) u u₁ φ := e1 ▸ hφ
  obtain ⟨N, ψ, χ, hN, -, -, H⟩ := H4 T s _ u' u U' U
  obtain ⟨ψ₁, χ₁, -, f2, f3⟩ := H z p φ' u₁ φ rfl h hφ
  obtain ⟨ψ₁', χ₁', -, g2, g3⟩ := H z' q φ'' u₁ φ e2.symm h' hφ'
  have at1 := (J'.atPlace₃ h).1
  have at2 := (J'.atPlace₃ h').1
  have eqv : X'.cx.L.Eqv w (X := IsogenyCorrespondence.toAbelianSchemeWithAction u') (Y₁ := IsogenyCorrespondence.toAbelianSchemeWithAction p) (Y₂ := IsogenyCorrespondence.toAbelianSchemeWithAction q) φ' φ'' :=
    ⟨dvdAt_of_isogeny_squares hK w φ' φ'' φ ψ N hN ψ₁ ψ₁' χ₁' g2 f3 g3, dvdAt_of_isogeny_squares hK w φ'' φ' φ ψ N hN ψ₁' ψ₁ χ₁ f2 g3 f3⟩
  obtain ⟨θ, ti, tl, tm, tc⟩ := (hK.fw _ _ X'.cx.L X'.cx.D.g T w 1 X'.cx.i.t (IsogenyCorrespondence.toAbelianSchemeWithAction u') (IsogenyCorrespondence.toAbelianSchemeWithAction p) (IsogenyCorrespondence.toAbelianSchemeWithAction q)
    (IsogenyCorrespondence.pcl u') (IsogenyCorrespondence.pcl p) (IsogenyCorrespondence.pcl q) φ' φ'' X'.cx.ht (pol_at hO A1) (pol_at hO B1)).2 at1 at2 (Or.inl eqv)
  have lvv := lvl_two tc (X'.cx.L.l ^ 1) (by rw [pow_one]; exact (J'.atPlace₃ h).2.1) (by rw [pow_one]; exact (J'.atPlace₃ h').2.1)
  obtain ⟨-, nb⟩ := (hO X'.cx).2.2.2.2.1 T s _ _ p q θ 1 A1 B1 ti tl tm lvv
  exact (J'.eq_iff h (rep_tr h' (objectBaseChange_id hO (e2 ▸ U')) nb (by rw [Category.id_comp, ← tc]; rfl))).2 rfl

end IwahoriModel.GenericFibrePointLifting
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open IwahoriModel.GenericFibrePointLifting

theorem heckeCorr_map_cartesian (hPM : IwahoriModel.SG.ProperMonoIso) (hc : IsogenyCorrespondence.HeckeCorrLegsProper) (hK : LocalIsogenyCalculus) (hO : IsogenyCorrespondence.ObjAt) (cp : IsogenyCorrespondence.HeckeCorrGeometricPoints)
    (ent : IwahoriModel.SG.Entry) : HeckeCorrMapCartesian := by
  rintro b i i' dm X X' w E _ _ v lw δ a _ _ j J' J h1 h2 - hk - - - m ⟨wm, -, hm3, hm4⟩
  have : IsProper J'.c₂ := (hc X'.cx w j J').2
  have : IsProper J.c₂ := (hc X.cx w j J).2
  have : Flat (J.c₂ ≫ X.S.f) := J.flat
  have : IsReduced J.C := J.red
  have : Smooth X.S.f := SmoothOfRelativeDimension.smooth dm X.S.f
  have : Smooth X'.S.f := SmoothOfRelativeDimension.smooth dm X'.S.f
  have : IsLocallyNoetherian J.C := LocallyOfFiniteType.isLocallyNoetherian (J.c₂ ≫ X.S.f)
  have : IsLocallyNoetherian (pullback J.c₂ a) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd J.c₂ a ≫ X'.S.f)
  have : IsReduced (pullback J.c₂ a) := isReduced_of_etale (pullback.fst J.c₂ a)
  have : IsOpenImmersion (spm (algebraMap b.O₀ (FractionRing b.O₀))) := open_frac b.O₀
  have hp : IsProper (pullback.lift m J'.c₂ wm) := lift_proper m J'.c₂ J.c₂ a wm
  have hmo : Mono (pullback.lift m J'.c₂ wm) :=
    MiddleDegreeVanishing.HeckeCorrespondence.etCount.1 _ _ _ fun T _ _ _ z z' e => pt_inj hK hO J' J hk m wm hm4 T z z'
      (by have h := congrArg (· ≫ pullback.fst J.c₂ a) e; simpa only [Category.assoc, pullback.lift_fst] using h)
      (by have h := congrArg (· ≫ pullback.snd J.c₂ a) e; simpa only [Category.assoc, pullback.lift_snd] using h)
  have : IsClosedImmersion (pullback.lift m J'.c₂ wm) := (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨hp, hmo⟩
  refine isPullback_of_proper_mono_section hPM (FractionRing b.O₀) m J'.c₂ J.c₂ a X'.S.f wm ?_ hp hmo
    (gen_sec _ _ (pts_onto (IsFractionRing.injective b.O₀ (FractionRing b.O₀)) _ _
      (onto ent hO cp lw J' J h1 h2 hk m wm hm3)))
  rw [← hk.1]
  exact flat_pullback_snd_of_etale J.c₂ a X.S.f

end IwahoriModel
end
end
