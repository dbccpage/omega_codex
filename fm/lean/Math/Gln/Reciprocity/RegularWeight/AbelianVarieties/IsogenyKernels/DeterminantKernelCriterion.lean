import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyKernels.IntegralPointLifts
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.SubgroupSchemeMap
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectDescent
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectsAtPoints
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyKernels.EtaleDualExclusion
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps
namespace DeterminantKernelPoint
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel UnitaryVanishing
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]

theorem card_eq_of_ne {G : Type} [AddCommGroup G] {l : ℕ} (hp : l.Prime) (H : AddSubgroup G) [Finite H]
    (tor : ∀ x ∈ H, ∃ k, l ^ k • x = 0) (hle : Nat.card H ≤ l) {y : G} (hy : y ∈ H) (hy0 : y ≠ 0) :
    Nat.card H = l := by
  obtain ⟨k, hk⟩ := tor y hy
  have h1 : addOrderOf y ∣ l ^ k := addOrderOf_dvd_of_nsmul_eq_zero hk
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 h1
  have hj0 : j ≠ 0 := by
    rintro rfl
    have h0 := addOrderOf_nsmul_eq_zero y
    rw [hj, pow_zero, one_smul] at h0
    exact hy0 h0
  have h2 : addOrderOf y ∣ Nat.card H := AddSubgroup.addOrderOf_dvd_natCard H hy
  have h3 : l ∣ Nat.card H := (dvd_pow_self l hj0).trans (hj ▸ h2)
  exact le_antisymm hle (Nat.le_of_dvd Nat.card_pos h3)

theorem det_iff_pt (K : LocalIsogenyCalculus) (hF : FrCalc) (hl : (L.l : κ) = 0) (E : PlaceEmbeddings L κ) {u : W} {Y Z : AbelianSchemeWithAction O κ g}
    {ψ : Hom Y.X Z.X} (hψ : IsOrderLinearHom Y.i Z.i ψ) (hd : L.HasKernelDegreeAtPlace u ψ 1) {s : κ} (hs : IsDifferentialDetAt E u ψ s) :
    s ≠ 0 ↔ ∃ y : Y.X.P κ, L.KernelAtPlace u ψ κ y ∧ y ≠ 0 := by
  obtain ⟨F, F', rfl⟩ := hs
  have hu : ∀ v, L.IsUnitAtPlace v (L.e v) := fun v => ((K.dv O W L g κ).1 v).2.1
  rw [TangentKernelRank.det_ne hl hu hF F F' u ψ hψ]
  obtain ⟨Y', ⟨τ⟩⟩ := (K.tw O W L g κ hl).1 1 Y
  have hdz := ((K.dz O W L g κ hl u Y Y' τ F.d).2.1 Z ψ hψ).1
  have FS := K.fs κ g Y.X F.d (L.KernelAtPlace u ψ) (L.l ^ 1) hd
  have hfin : Finite (KernelPointGroupAtPlace.kernelPointGroup L u ψ) := FS.2.1
  have hle : Nat.card (KernelPointGroupAtPlace.kernelPointGroup L u ψ) ≤ L.l := by
    have h := FS.2.2.1
    rw [pow_one] at h
    exact h
  have hcard : Nat.card (KernelPointGroupAtPlace.kernelPointGroup L u ψ) = L.l ↔ L.TangentKernelAt u Y F.d ψ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    have := FS.2.2.2.1 (ModuliPoints.OrdinaryEtalePointCount.isGrp_kernelAt L u ψ)
    rw [pow_one] at this
    exact this.trans ⟨fun h v hv => h v ((hdz v).1 hv), fun h v hv => h v ((hdz v).2 hv)⟩
  rw [← hcard]
  constructor
  · intro h
    by_contra hne
    simp only [not_exists, not_and, not_not] at hne
    have hb : KernelPointGroupAtPlace.kernelPointGroup L u ψ = ⊥ := (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => hne x hx
    rw [hb, AddSubgroup.card_bot] at h
    have := L.prime.one_lt
    omega
  · rintro ⟨y, hy, hy0⟩
    exact card_eq_of_ne L.prime _ (fun x hx => by obtain ⟨n, h1, -⟩ := hx.2; exact ⟨n, h1⟩) hle hy hy0

end DeterminantKernelPoint
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps
namespace DeterminantKernelPoint
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel UnitaryVanishing _root_.IwahoriModel.PlacesAboveResidueChar _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.PointsAtPlaceDichotomy
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]

theorem exists_primary_preimage {u : W} {X Y : AbelianSchemeWithAction O κ g} {f : Hom X.X Y.X} (hlin : IsOrderLinearHom X.i Y.i f) {f' : Hom Y.X X.X} {k : ℕ}
    (hk : Hom.comp f' f = L.mul X k) {y : Y.X.P κ} (hy : L.IsPrimaryPoint Y u y) :
    ∃ x, L.IsPrimaryPoint X u x ∧ Hom.app f _ x = y := by
  obtain ⟨z₀, hz⟩ := pt_surj f ⟨f', L.l ^ k, pow_pos L.prime.pos k, hk⟩ y
  obtain ⟨M, a, b⟩ := hy
  obtain ⟨a', b'⟩ := pow_annihilates_of_le L (show M ≤ M + k by omega) a b
  set n := M + k with hn
  have hf' : Hom.app f' _ y = L.l ^ k • z₀ := by
    rw [← hz, ← Hom.comp_app, hk, KernelPointGroupAtPlace.app_mul]
  have t0 : L.l ^ n • z₀ = 0 := by
    rw [hn, pow_add, mul_smul, ← hf', ← map_nsmul, a, map_zero]
  obtain ⟨c, hc⟩ := idem_dvd L u
  have p1 : L.IsPrimaryPoint X u (orderActionOnPoints X.i (L.e u ^ n) z₀) := by
    refine ⟨n, by rw [IsogenyPointLifting.orderActionOnPoints_eq_actHom, ← map_nsmul, t0, map_zero], ?_⟩
    rw [← pt_mul, show (1 - L.e u) ^ n * L.e u ^ n = c ^ n * ((L.l ^ n : ℕ) : O) by
      rw [← mul_pow, mul_comm (1 - L.e u), hc, mul_pow]; push_cast; ring]
    exact pt_kill X.i _ _ _ t0
  obtain ⟨b₁, a₁, c₁, he⟩ := exists_inverse_mod_pow_of_unitAt L (unitAt_pow L u (unitAt_idempotent L u) n) n
  have hact : orderActionOnPoints Y.i (L.e u ^ n * b₁) y = y := by
    have h1 : orderActionOnPoints Y.i ((L.l : O) ^ n * a₁) y = 0 := by
      have := pt_kill Y.i a₁ (L.l ^ n) y a'
      rwa [show a₁ * ((L.l ^ n : ℕ) : O) = (L.l : O) ^ n * a₁ by push_cast; ring] at this
    have h2 : orderActionOnPoints Y.i ((1 - L.e u) ^ n * c₁) y = 0 := by
      rw [mul_comm, pt_mul, b']; exact map_zero _
    rw [he, pt_add, pt_add, pt_one, h1, h2, add_zero, add_zero]
  refine ⟨orderActionOnPoints X.i b₁ (orderActionOnPoints X.i (L.e u ^ n) z₀), primaryAt_action_schemePoint L p1 b₁, ?_⟩
  rw [IwahoriModel.KernelSplittingProjector.app_act hlin, IwahoriModel.KernelSplittingProjector.app_act hlin, hz, ← pt_mul, mul_comm, hact]

variable {w : W} {t : ℕ} {X : AbelianSchemeWithAction O κ g} {c : Cl.Pic X.X.A} {J : Finset ℕ}

theorem differentialDet_ne_zero_iff_StE (K : LocalIsogenyCalculus) (hF : FrCalc) (hl : (L.l : κ) = 0) (E : PlaceEmbeddings L κ) (C : IsogenyChainAtPlace L w t X c J) (_ht : ¬ L.l ∣ t)
    (_hR : L.HasHeightAndDimension X) (a : ℕ) (ha : a ∈ J) (ha1 : a + 1 ∈ J) (b : O) (ρ : Hom (C.y a).Y.X (C.y (a + 1)).Y.X) (s : κ)
    (hb : L.IsUnitAtPlace w b) (hc : Hom.comp (C.y (a + 1)).f (End.h (X.i b)) = Hom.comp ρ (C.y a).f) (hs : IsDifferentialDetAt E w ρ s) :
    (s ≠ 0 ↔ C.StE κ a (a + 1)) := by
  have qa := KernelPointGroupAtPlace.chain_hasQuasiInverse K C a ha
  have q1 := KernelPointGroupAtPlace.chain_hasQuasiInverse K C (a + 1) ha1
  have qb : IsLinearQuasiInvertible (X := X) (Y := X) (End.h (X.i b)) := q_act X (ne_zero_of_unitAt L w hb)
  have qρ : IsLinearQuasiInvertible ρ := q_cancel qa (hc ▸ q_comp qb q1)
  obtain ⟨d, hd⟩ := (K.dg O W L g κ w (C.y a).Y (C.y (a + 1)).Y (C.y (a + 1)).Y ρ qρ).1
  have e1 := (K.dg O W L g κ w X (C.y a).Y (C.y (a + 1)).Y (C.y a).f qa).2.2.1 ρ a d qρ (KernelPointGroupAtPlace.chain_degree C a ha) hd
  have hb0 := (K.dg O W L g κ w X X X (End.h (X.i b)) qb).2.2.2.2.2 b hb
  have e2 := (K.dg O W L g κ w X X (C.y (a + 1)).Y (End.h (X.i b)) qb).2.2.1 (C.y (a + 1)).f 0 (a + 1) q1 hb0
    (KernelPointGroupAtPlace.chain_degree C (a + 1) ha1)
  rw [hc] at e2
  have := (K.dg O W L g κ w X (C.y (a + 1)).Y (C.y (a + 1)).Y (Hom.comp ρ (C.y a).f) (q_comp qa qρ)).2.1 _ _ e1 e2
  have hd1 : d = 1 := by omega
  subst hd1
  have l1 : IsOrderLinearHom X.i (C.y (a + 1)).Y.i (C.y (a + 1)).f := q1.1
  have kρ : ∀ x : X.X.P κ, Hom.app (C.y (a + 1)).f _ (orderActionOnPoints X.i b x) = Hom.app ρ _ (Hom.app (C.y a).f _ x) := by
    intro x
    rw [← Hom.comp_app, hc, Hom.comp_app]
  rw [det_iff_pt K hF hl E qρ.1 hd hs]
  constructor
  · rintro ⟨y, hy, hy0⟩
    obtain ⟨f', hf'⟩ := (C.typ a ha).2.qi
    obtain ⟨x, hpx, hfx⟩ := exists_primary_preimage qa.1 hf' hy.2
    refine ⟨orderActionOnPoints X.i b x, primaryAt_action_schemePoint L hpx b, ?_, ?_⟩
    · rw [kρ, hfx]; exact hy.1
    · rw [IwahoriModel.KernelSplittingProjector.app_act qa.1, hfx]
      exact fun h0 => hy0 (unit_inj L K w hb hy.2 h0)
  · rintro ⟨x, hpx, h2, h1⟩
    refine ⟨Hom.app (C.y a).f _ x, ⟨?_, primaryAt_map_of_orderLinear L qa.1 hpx⟩, h1⟩
    rw [← kρ, IwahoriModel.KernelSplittingProjector.app_act l1, h2]; exact map_zero _

end DeterminantKernelPoint
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps
namespace PrimaryLiftChainStep
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel UnitaryVanishing _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.KernelSplittingProjector
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
  {w : W} {t : ℕ} {X : AbelianSchemeWithAction O κ g} {c : Cl.Pic X.X.A} {J : Finset ℕ}

theorem lift_prim {X Y : AbelianSchemeWithAction O κ g} {f : Hom X.X Y.X} (hq : IsLinearQuasiInvertible f) {u : W} {y : Y.X.P κ} (hy : L.IsPrimaryPoint Y u y) :
    ∃ x, L.IsPrimaryPoint X u x ∧ Hom.app f _ x = y := by
  obtain ⟨ψ, N, hN, e⟩ := hq.2
  obtain ⟨M, hM, -⟩ := id hy
  obtain ⟨z, hz⟩ := PointsAtPlaceDichotomy.pt_surj f hq.2 y
  set n := N * L.l ^ M with hn
  have hn0 : 0 < n := Nat.mul_pos hN (pow_pos L.prime.pos M)
  have tz : n • z = 0 := by
    rw [hn, mul_smul, ← Hom.app_nsmul_id, ← e, Hom.comp_app, map_nsmul, hz, hM, map_zero]
  have ty : n • y = 0 := by rw [hn, mul_smul, hM, smul_zero]
  obtain ⟨c, hc⟩ := exists_proj L u hn0
  obtain ⟨e', he⟩ := hc.sq
  have tx : n • orderActionOnPoints X.i c z = 0 := by
    simp only [orderActionOnPoints]; rw [← map_nsmul, tz, map_zero]
  refine ⟨orderActionOnPoints X.i c z, (primary_iff_act_projector_eq L hc X _ tx).2 (pt_idem X.i he z tz), ?_⟩
  rw [app_act hq.1, hz]
  exact ((primary_iff_act_projector_eq L hc Y y ty).1 hy)

theorem step_C (K : LocalIsogenyCalculus) (C : IsogenyChainAtPlace L w t X c J) (a : ℕ) (ha : a ∈ J) (ha1 : a + 1 ∈ J) {b : O}
    {ρ : Hom (C.y (a + 1)).Y.X (C.y a).Y.X} (hb : L.IsUnitAtPlace (L.c w) b)
    (hc : Hom.comp (C.y a).f (End.h (X.i b)) = Hom.comp ρ (C.y (a + 1)).f) : IsLinearQuasiInvertible ρ ∧ L.HasKernelDegreeAtPlace (L.c w) ρ 1 := by
  have qa := KernelPointGroupAtPlace.chain_hasQuasiInverse K C a ha
  have q1 := KernelPointGroupAtPlace.chain_hasQuasiInverse K C (a + 1) ha1
  have qb : IsLinearQuasiInvertible (X := X) (Y := X) (End.h (X.i b)) := OrderActionQuasiInverse.q_act X (PlacesAboveResidueChar.ne_zero_of_unitAt L (L.c w) hb)
  have qρ : IsLinearQuasiInvertible ρ := OrderActionQuasiInverse.q_cancel q1 (hc ▸ OrderActionQuasiInverse.q_comp qb qa)
  obtain ⟨d, hd⟩ := (K.dg O W L g κ (L.c w) (C.y (a + 1)).Y (C.y a).Y (C.y a).Y ρ qρ).1
  have e1 := (K.dg O W L g κ (L.c w) X (C.y (a + 1)).Y (C.y a).Y (C.y (a + 1)).f q1).2.2.1 ρ _ d qρ
    (C.typ (a + 1) ha1).2.dgc hd
  have hb0 := (K.dg O W L g κ (L.c w) X X X (End.h (X.i b)) qb).2.2.2.2.2 b hb
  have e2 := (K.dg O W L g κ (L.c w) X X (C.y a).Y (End.h (X.i b)) qb).2.2.1 (C.y a).f 0 _ qa hb0
    (C.typ a ha).2.dgc
  rw [hc] at e2
  have hq := OrderActionQuasiInverse.q_comp q1 qρ
  have := (K.dg O W L g κ (L.c w) X (C.y a).Y (C.y a).Y (Hom.comp ρ (C.y (a + 1)).f) hq).2.1 _ _ e1 e2
  have h1 := (C.typ (a + 1) ha1).1
  have hd1 : d = 1 := by omega
  exact ⟨qρ, hd1 ▸ hd⟩

theorem stM_iff (K : LocalIsogenyCalculus) (C : IsogenyChainAtPlace L w t X c J) (a : ℕ) (ha : a ∈ J) (ha1 : a + 1 ∈ J) {b : O}
    {ρ : Hom (C.y (a + 1)).Y.X (C.y a).Y.X} (hb : L.IsUnitAtPlace (L.c w) b)
    (hc : Hom.comp (C.y a).f (End.h (X.i b)) = Hom.comp ρ (C.y (a + 1)).f) :
    (∃ y : (C.y (a + 1)).Y.X.P κ, L.KernelAtPlace (L.c w) ρ κ y ∧ y ≠ 0) ↔ C.StM κ a (a + 1) := by
  have q1 := KernelPointGroupAtPlace.chain_hasQuasiInverse K C (a + 1) ha1
  have la : IsOrderLinearHom X.i (C.y a).Y.i (C.y a).f := (C.typ a ha).2.lin
  constructor
  · rintro ⟨y, ⟨hy0, hyp⟩, hne⟩
    obtain ⟨x, hx, rfl⟩ := lift_prim q1 hyp
    refine ⟨orderActionOnPoints X.i b x, _root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.primaryAt_action_over_field L b hx, ?_, ?_⟩
    · show Hom.app (C.y a).f _ (Hom.app (End.h (X.i b)) _ x) = 0
      rw [← Hom.comp_app, hc, Hom.comp_app, hy0]
    · rw [app_act q1.1]
      exact fun h => hne (_root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.eq_zero_of_unitAt_of_localIsogenyCalculus L K hb hyp h)
  · rintro ⟨x, hx, h0, h1⟩
    refine ⟨Hom.app (C.y (a + 1)).f _ x, ⟨?_, PointsAtPlaceDichotomy.primaryAt_map_of_orderLinear L q1.1 hx⟩, h1⟩
    rw [← Hom.comp_app, ← hc, Hom.comp_app]
    show Hom.app (C.y a).f _ (orderActionOnPoints X.i b x) = 0
    rw [app_act la, h0]; exact map_zero _

end PrimaryLiftChainStep
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel UnitaryVanishing
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
  {w : W} {t : ℕ} {X : AbelianSchemeWithAction O κ g} {c : Cl.Pic X.X.A} {J : Finset ℕ}

theorem differentialDet_conj_ne_zero_iff_StM (K : LocalIsogenyCalculus) (hF : FrCalc) (_hA : ConjugatePlaceDvdReversal) (hl : (L.l : κ) = 0) (E : PlaceEmbeddings L κ) (C : IsogenyChainAtPlace L w t X c J)
    (_ht : ¬ L.l ∣ t) (_hR : L.HasHeightAndDimension X) (a : ℕ) (ha : a ∈ J) (ha1 : a + 1 ∈ J) (b : O)
    (ρ : Hom (C.y (a + 1)).Y.X (C.y a).Y.X) (s : κ) (hb : L.IsUnitAtPlace (L.c w) b)
    (hc : Hom.comp (C.y a).f (End.h (X.i b)) = Hom.comp ρ (C.y (a + 1)).f) (hs : IsDifferentialDetAt E (L.c w) ρ s) :
    (s ≠ 0 ↔ C.StM κ a (a + 1)) := by
  obtain ⟨qρ, hd⟩ := PrimaryLiftChainStep.step_C K C a ha ha1 hb hc
  exact (DeterminantKernelPoint.det_iff_pt K hF hl E qρ.1 hd hs).trans (PrimaryLiftChainStep.stM_iff K C a ha ha1 hb hc)

end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps
namespace KernelPointGroupAtPlace
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel UnitaryVanishing
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
  {w : W} {t : ℕ} {X : AbelianSchemeWithAction O κ g} {c : Cl.Pic X.X.A} {J : Finset ℕ}

theorem not_etale_and_multiplicative_step (K : LocalIsogenyCalculus) (hRc : RkCalc) (hA : ConjugatePlaceDvdReversal) (hl : (L.l : κ) = 0) (C : IsogenyChainAtPlace L w t X c J) (ht : ¬ L.l ∣ t)
    (hR : L.HasHeightAndDimension X) (a : ℕ) (ha : a ∈ J) (ha1 : a + 1 ∈ J) : ¬ (C.StE κ a (a + 1) ∧ C.StM κ a (a + 1)) :=
  EtaleDualStepExclusion.not_etale_and_dualEtale K hRc hA hl C ht hR a ha ha1

theorem differentialDet_ne_zero_iff_etaleStep (K : LocalIsogenyCalculus) (hF : FrCalc) (hl : (L.l : κ) = 0) (E : PlaceEmbeddings L κ) (C : IsogenyChainAtPlace L w t X c J) (ht : ¬ L.l ∣ t)
    (hR : L.HasHeightAndDimension X) (a : ℕ) (ha : a ∈ J) (ha1 : a + 1 ∈ J) (b : O) (ρ : Hom (C.y a).Y.X (C.y (a + 1)).Y.X) (s : κ)
    (hb : L.IsUnitAtPlace w b) (hc : Hom.comp (C.y (a + 1)).f (End.h (X.i b)) = Hom.comp ρ (C.y a).f) (hs : IsDifferentialDetAt E w ρ s) :
    (s ≠ 0 ↔ C.StE κ a (a + 1)) :=
  UnitaryCusps.DeterminantKernelPoint.differentialDet_ne_zero_iff_StE K hF hl E C ht hR a ha ha1 b ρ s hb hc hs

theorem differentialDet_conj_ne_zero_iff_multiplicativeStep (K : LocalIsogenyCalculus) (hF : FrCalc) (hA : ConjugatePlaceDvdReversal) (hl : (L.l : κ) = 0) (E : PlaceEmbeddings L κ) (C : IsogenyChainAtPlace L w t X c J)
    (ht : ¬ L.l ∣ t) (hR : L.HasHeightAndDimension X) (a : ℕ) (ha : a ∈ J) (ha1 : a + 1 ∈ J) (b : O)
    (ρ : Hom (C.y (a + 1)).Y.X (C.y a).Y.X) (s : κ) (hb : L.IsUnitAtPlace (L.c w) b)
    (hc : Hom.comp (C.y a).f (End.h (X.i b)) = Hom.comp ρ (C.y (a + 1)).f) (hs : IsDifferentialDetAt E (L.c w) ρ s) :
    (s ≠ 0 ↔ C.StM κ a (a + 1)) :=
  differentialDet_conj_ne_zero_iff_StM K hF hA hl E C ht hR a ha ha1 b ρ s hb hc hs

theorem pow_card_le_primaryTorsionPointCard (K : LocalIsogenyCalculus) (hl : (L.l : κ) = 0) (C : IsogenyChainAtPlace L w t X c J) (ht : ¬ L.l ∣ t) (hR : L.HasHeightAndDimension X)
    (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ J ∧ a + 1 ∈ J) (hE : ∀ a ∈ A, C.StE κ a (a + 1)) :
    L.l ^ A.card ≤ primaryTorsionPointCard L w X κ := pow_card_etaleSteps_le_torsionCard K C hR A hA hE

theorem pow_card_le_primaryTorsionPointCard_conj (K : LocalIsogenyCalculus) (hA' : ConjugatePlaceDvdReversal) (hl : (L.l : κ) = 0) (C : IsogenyChainAtPlace L w t X c J) (ht : ¬ L.l ∣ t) (hR : L.HasHeightAndDimension X)
    (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ J ∧ a + 1 ∈ J) (hE : ∀ a ∈ A, C.StM κ a (a + 1)) :
    L.l ^ A.card ≤ primaryTorsionPointCard L (L.c w) X κ := pow_card_multiplicativeSteps_le_conj_torsionCard K hA' C ht hR A hA hE

theorem eqW (K : LocalIsogenyCalculus) (hl : (L.l : κ) = 0) (C : IsogenyChainAtPlace L w t X c jA) (ht : ¬ L.l ∣ t) (hR : L.HasHeightAndDimension X) :
    primaryTorsionPointCard L w X κ = L.l ^ Nat.card {a // a < 2 * Rank.r ∧ C.StE κ a (a + 1)} := primaryTorsionPointCard_eq_pow_etaleSteps K C hR

theorem eqC (K : LocalIsogenyCalculus) (hA : ConjugatePlaceDvdReversal) (hl : (L.l : κ) = 0) (C : IsogenyChainAtPlace L w t X c jA) (ht : ¬ L.l ∣ t) (hR : L.HasHeightAndDimension X) :
    primaryTorsionPointCard L (L.c w) X κ = L.l ^ Nat.card {a // a < 2 * Rank.r ∧ C.StM κ a (a + 1)} := primaryTorsionPointCard_conj_eq_pow_multiplicativeSteps K hA hl C ht hR

end KernelPointGroupAtPlace
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace UnitaryVanishing
open IwahoriModel

theorem stepTypeClassification_of_dvdReversal (K : LocalIsogenyCalculus) (hR : RkCalc) (hF : FrCalc) (hA : ConjugatePlaceDvdReversal) : StepTypeClassification := by
  intro O _ _ _ _ _ W _ L g κ _ _ hl E w t X c J C ht hRk
  refine ⟨fun a ha ha1 => ⟨UnitaryCusps.KernelPointGroupAtPlace.not_etale_and_multiplicative_step K hR hA hl C ht hRk a ha ha1,
    fun b ρ s hb hc hs => UnitaryCusps.KernelPointGroupAtPlace.differentialDet_ne_zero_iff_etaleStep K hF hl E C ht hRk a ha ha1 b ρ s hb hc hs,
    fun b ρ s hb hc hs => UnitaryCusps.KernelPointGroupAtPlace.differentialDet_conj_ne_zero_iff_multiplicativeStep K hF hA hl E C ht hRk a ha ha1 b ρ s hb hc hs⟩,
    fun A hA' => ⟨UnitaryCusps.KernelPointGroupAtPlace.pow_card_le_primaryTorsionPointCard K hl C ht hRk A hA', UnitaryCusps.KernelPointGroupAtPlace.pow_card_le_primaryTorsionPointCard_conj K hA hl C ht hRk A hA'⟩,
    fun hJ => ?_⟩
  subst hJ
  exact ⟨UnitaryCusps.KernelPointGroupAtPlace.eqW K hl C ht hRk, UnitaryCusps.KernelPointGroupAtPlace.eqC K hA hl C ht hRk⟩

end UnitaryVanishing
end
end
