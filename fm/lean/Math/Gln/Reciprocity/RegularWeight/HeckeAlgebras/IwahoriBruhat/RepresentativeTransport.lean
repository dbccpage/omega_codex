import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriBruhat.OrbitDecomposition
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.CharacterTwist
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriBruhat.UnipotentLeftInvariance
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.BruhatDecomposition
section

open Matrix
open NormFunctor.MonomialFactorization (IwahoriPowerDiagonalSubgroup)
open TameTaylorWilesSystems.ParahoricHeckeTheory (ParahoricUnitGroup)
open IntegralDuality.UnitaryBlockComponents (thM)
open IntegralDuality.PlaceTransportTheta (thH trP)
open IntegralDuality.LeviWeylRepresentatives (IsLeftTransversalIn)
open scoped Classical

noncomputable section
namespace IntegralDuality
namespace RepresentativeTransport

theorem cosetRepresentatives_image {G G' : Type} [Group G] [Group G'] [DecidableEq G'] (f : G →* G') (hi : Function.Injective f) (hs : Function.Surjective f)
    {K K1 : Subgroup G} {K' K1' : Subgroup G'} (hK : ∀ y, f y ∈ K' ↔ y ∈ K) (hK1 : ∀ y, f y ∈ K1' ↔ y ∈ K1) {Y : Finset G}
    (hY : IsLeftTransversalIn K K1 Y) : IsLeftTransversalIn K' K1' (Y.image f) := by
  refine ⟨fun k' hk' => ?_, fun y' hy' => ?_⟩
  · obtain ⟨k, rfl⟩ := hs k'
    obtain ⟨y, ⟨hy, hyk⟩, hu⟩ := hY.1 k ((hK k).1 hk')
    refine ⟨f y, ⟨Finset.mem_image_of_mem _ hy, by rw [← map_inv, ← map_mul, hK1]; exact hyk⟩, ?_⟩
    rintro y' ⟨hy', hy'k⟩
    obtain ⟨y'', hy'', rfl⟩ := Finset.mem_image.1 hy'
    rw [← map_inv, ← map_mul, hK1] at hy'k
    rw [hu y'' ⟨hy'', hy'k⟩]
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
    exact (hK y).2 (hY.2 y hy)

section th
variable {F F' Γ : Type} [Field F] [Field F'] [LinearOrderedCommGroupWithZero Γ] {v : Valuation F Γ} {v' : Valuation F' Γ}
  {m : ℕ}

theorem thetaMatrix_eq (c : F →+* F') (y : GL (Fin m) F) :
    thM c y = (((y⁻¹ : GL (Fin m) F).val)ᵀ.submatrix Fin.revPerm Fin.revPerm).map c := by
  ext a b; simp [thM]

theorem theta_mem_parahoric {c : F →+* F'} (hc : ∀ x, v' (c x) = v x) {y : GL (Fin m) F} (hy : y ∈ ParahoricUnitGroup v fun _ => 0) :
    thH c m y ∈ ParahoricUnitGroup v' fun _ => 0 := by
  have hy' := (ParahoricUnitGroup v fun _ : Fin m => 0).inv_mem hy
  rw [TameTaylorWilesSystems.ParahoricHeckeTheory.mem_parahoricUnitGroup] at hy' ⊢
  refine ⟨⟨fun a b => ?_, fun a b h => absurd h (lt_irrefl _)⟩, ?_⟩
  · show v' (thM c y a b) ≤ 1
    simp only [thM, Matrix.of_apply, hc]
    exact hy'.1.1 _ _
  · show v' (thM c y).det = 1
    rw [thetaMatrix_eq, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hc, Matrix.det_submatrix_equiv_self, Matrix.det_transpose]
    exact hy'.2

theorem th_back' (c : F ≃+* F') (y : GL (Fin m) F) : thH (c.symm : F' →+* F) m (thH (c : F →+* F') m y) = y :=
by
  apply Units.ext
  have := IntegralDuality.BlockReindexInvolution.th_back c y (thH (c : F →+* F') m y) rfl
  show thM (c.symm : F' →+* F) (thH (c : F →+* F') m y) = y.val
  exact this.symm

theorem cosetRepresentatives_image_theta (c : F ≃+* F') (hc : ∀ x, v' (c x) = v x) {M : ℕ} {Y : Finset (GL (Fin m) F)}
    (hY : IsLeftTransversalIn (ParahoricUnitGroup v fun _ => 0) (IwahoriPowerDiagonalSubgroup v m M) Y) :
    IsLeftTransversalIn (ParahoricUnitGroup v' fun _ => 0) (IwahoriPowerDiagonalSubgroup v' m M) (Y.image (thH (c : F →+* F') m)) ∧ Set.InjOn (thH (c : F →+* F') m) Y := by
  have hc' : ∀ x, v (c.symm x) = v' x := fun x => by rw [← hc, RingEquiv.apply_symm_apply]
  have hi : Function.Injective (thH (c : F →+* F') m) := fun a b e => by
    rw [← th_back' c a, ← th_back' c b, e]
  have hs : Function.Surjective (thH (c : F →+* F') m) := fun y' => by
    refine ⟨thH (c.symm : F' →+* F) m y', ?_⟩
    have := th_back' c.symm y'
    rwa [RingEquiv.symm_symm] at this
  have hK : ∀ y, thH (c : F →+* F') m y ∈ (ParahoricUnitGroup v' fun _ => 0) ↔ y ∈ (ParahoricUnitGroup v fun _ => 0) := fun y =>
    ⟨fun h => by rw [← th_back' c y]; exact theta_mem_parahoric hc' h, theta_mem_parahoric hc⟩
  have hK1 : ∀ y, thH (c : F →+* F') m y ∈ IwahoriPowerDiagonalSubgroup v' m M ↔ y ∈ IwahoriPowerDiagonalSubgroup v m M := fun y =>
    IntegralDuality.thMem F F' Γ v v' c hc m M y (thH (c : F →+* F') m y) rfl
  exact ⟨cosetRepresentatives_image _ hi hs hK hK1 hY, hi.injOn⟩
end th

theorem cosetRepresentatives_image_placeTransport {L : CharactersWithLocalConditions.Fld} [NumberField L] {u w : AdelicSymplecticBasics.Pl L} (h : u = w) {m M : ℕ}
    {Y : Finset (GL (Fin m) (AdelicSymplecticBasics.Fv L u))} (hY : IsLeftTransversalIn (ParahoricUnitGroup Valued.v fun _ => 0) (IwahoriPowerDiagonalSubgroup Valued.v m M) Y) :
    IsLeftTransversalIn (ParahoricUnitGroup Valued.v fun _ => 0) (IwahoriPowerDiagonalSubgroup Valued.v m M) (Y.image (trP h m)) ∧ Set.InjOn (trP h m) Y := by
  subst h
  have : (trP (rfl : u = u) m) = MonoidHom.id _ := rfl
  rw [this, MonoidHom.coe_id, Finset.image_id]
  exact ⟨hY, Set.injOn_id _⟩
end RepresentativeTransport
end IntegralDuality
end
end
section

open Matrix
open NormFunctor.MonomialFactorization (IwahoriPowerDiagonalSubgroup)
open IntegralDuality.UnitaryBlockComponents (blk BlkMem UnipotentBlocksNormalised IwahoriBlockFactorisation)
open IntegralDuality.IntegralBlockUnipotent IntegralDuality.CosetSystemFibreSum IntegralDuality.IntegralBlockMatrix IntegralDuality.CosetFibreCardinality
open scoped Classical

noncomputable section
namespace IntegralDuality.LowerBlockConjugationBound
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {v : Valuation F Γ} {m M : ℕ} {π : Fˣ}

theorem valuation_conj_diagonal_lt_one (hπ : v (π : F) < 1) {a b : ℕ} (hab : a = m ∨ b = 0) (C : Matrix (Fin m) (Fin m) F)
    (hC : ∀ i j, v (C i j) < 1) (i j : Fin m) :
    v (((dgp π b : GL (Fin m) F)⁻¹.val * C * (dgp π a : GL (Fin m) F).val) i j) < 1 := by
  have x0 : v (π : F) ≠ 0 := by simp
  rw [ent]
  rcases hab with rfl | rfl
  · simp only [initialSegmentUnit, j.isLt, if_true]
    by_cases hb : i.val < b <;> simp only [hb, if_true, if_false, Units.val_inv_eq_inv_val, map_mul, map_inv₀,
      inv_one, Units.val_one, map_one, one_mul]
    · rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ x0, one_mul]; exact hC i j
    · exact lt_of_le_of_lt (mul_le_of_le_one_right' hπ.le) (hC i j)
  · simp only [initialSegmentUnit, Nat.not_lt_zero, if_false, inv_one, Units.val_one, map_mul, map_one, one_mul]
    by_cases ha : j.val < a <;> simp only [ha, if_true, if_false, Units.val_one, map_one, mul_one]
    · exact lt_of_le_of_lt (mul_le_of_le_one_right' hπ.le) (hC i j)
    · exact hC i j

theorem loc_main (hB : BlkMem) (hF : IwahoriBlockFactorisation) (hN : UnipotentBlocksNormalised) (hπ : v (π : F) < 1) (hd : ∀ x : F, v x < 1 → v x ≤ v (π : F))
    {ρ : Finset F} (hρ1 : ∀ y ∈ ρ, v y ≤ 1) (hρ2 : ∀ x : F, v x ≤ 1 → ∃ y ∈ ρ, v (x - y) < 1)
    (hρ3 : ∀ y ∈ ρ, ∀ y' ∈ ρ, v (y - y') < 1 → y = y') {a b : ℕ} (ha : a ≤ m) (hab : a = m ∨ b = 0)
    {Z : Finset (GL (Fin (2 * m)) F)} {ZA ZB : Finset (GL (Fin m) F)}
    (hZ : IsDoubleCosetSystem (IwahoriPowerDiagonalSubgroup v (2 * m) M) (blk (dgp π a, dgp π b)) Z) (hA : IsDoubleCosetSystem (IwahoriPowerDiagonalSubgroup v m M) (dgp π a) ZA)
    (hZB : IsDoubleCosetSystem (IwahoriPowerDiagonalSubgroup v m M) (dgp π b) ZB) {V : Type} [AddCommGroup V] {Φ : GL (Fin (2 * m)) F → V}
    (hJ : ∀ x, ∀ k ∈ IwahoriPowerDiagonalSubgroup v (2 * m) M, Φ (x * k) = Φ x)
    (hU : ∀ B : Matrix (Fin m) (Fin m) F, (∀ i j, v (B i j) ≤ 1) → ∀ x, Φ (reindexedUpperUnipotent B * x) = Φ x) :
    ∑ z ∈ Z, Φ z = ρ.card ^ (a * (m - b)) • ∑ p ∈ ZA, ∑ q ∈ ZB, Φ (blk (p, q)) := by
  rw [sum_fib hB hF hN (valuation_conj_diagonal_lt_one hπ hab) hZ hA hZB hJ hU, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [card_fib hB hN hπ hd hρ1 hρ2 hρ3 ha hZ hA hZB hp hq]
end IntegralDuality.LowerBlockConjugationBound
end
end
section

open IntegralDuality.CosetSystemFibreSum (IsDoubleCosetSystem isDoubleCosetSystem_eq)
open scoped Classical

noncomputable section
namespace IntegralDuality.CosetSystemSum
variable {G : Type} [Group G] {J : Subgroup G} {t : G}

theorem exists_inv_mul_mem_of_doubleCosetSystem {Z Z' : Finset G} (hZ : IsDoubleCosetSystem J t Z) (hZ' : IsDoubleCosetSystem J t Z') {z : G} (hz : z ∈ Z) :
    ∃ z' ∈ Z', z⁻¹ * z' ∈ J := by
  obtain ⟨c, hc, c', hc', rfl⟩ := hZ.1 z hz
  obtain ⟨z', ⟨hz', h⟩, -⟩ := hZ'.2 c hc
  refine ⟨z', hz', ?_⟩
  have : (c * t * c')⁻¹ * z' = c'⁻¹ * (z'⁻¹ * (c * t))⁻¹ := by group
  rw [this]; exact J.mul_mem (J.inv_mem hc') (J.inv_mem h)

theorem isDoubleCosetSystem_sum_eq {Z Z' : Finset G} (hZ : IsDoubleCosetSystem J t Z) (hZ' : IsDoubleCosetSystem J t Z') {V : Type} [AddCommMonoid V] {Φ : G → V}
    (hΦ : ∀ x, ∀ k ∈ J, Φ (x * k) = Φ x) : ∑ z ∈ Z, Φ z = ∑ z ∈ Z', Φ z := by
  have h1 : ∀ z ∈ Z, Φ z = ∑ z' ∈ Z', if z⁻¹ * z' ∈ J then Φ z' else 0 := fun z hz => by
    obtain ⟨z', hz', h⟩ := exists_inv_mul_mem_of_doubleCosetSystem hZ hZ' hz
    rw [Finset.sum_eq_single_of_mem z' hz', if_pos h]
    · have : z' = z * (z⁻¹ * z') := by group
      rw [this, hΦ _ _ h]
    · intro y hy ne
      rw [if_neg fun h' => ne (isDoubleCosetSystem_eq hZ' hz' hy (by
        have : z'⁻¹ * y = (z⁻¹ * z')⁻¹ * (z⁻¹ * y) := by group
        rw [this]; exact J.mul_mem (J.inv_mem h) h')).symm]
  have h2 : ∀ z' ∈ Z', Φ z' = ∑ z ∈ Z, if z⁻¹ * z' ∈ J then Φ z' else 0 := fun z' hz' => by
    obtain ⟨z, hz, h⟩ := exists_inv_mul_mem_of_doubleCosetSystem hZ' hZ hz'
    have h' : z⁻¹ * z' ∈ J := by
      have : z⁻¹ * z' = (z'⁻¹ * z)⁻¹ := by group
      rw [this]; exact J.inv_mem h
    rw [Finset.sum_eq_single_of_mem z hz, if_pos h']
    intro y hy ne
    rw [if_neg fun h'' => ne (isDoubleCosetSystem_eq hZ hz hy (by
      have : z⁻¹ * y = (z⁻¹ * z') * (y⁻¹ * z')⁻¹ := by group
      rw [this]; exact J.mul_mem h' (J.inv_mem h''))).symm]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl fun z' hz' => (h2 z' hz').symm]

theorem isDoubleCosetSystem_image {G' : Type} [Group G'] {J' : Subgroup G'} (φ : G →* G') (hs : Function.Surjective φ)
    (hJ : ∀ y, φ y ∈ J' ↔ y ∈ J) {Z : Finset G} (hZ : IsDoubleCosetSystem J t Z) : IsDoubleCosetSystem J' (φ t) (Z.image φ) := by
  refine ⟨fun z' hz' => ?_, fun c' hc' => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'
    obtain ⟨c, hc, d, hd, rfl⟩ := hZ.1 z hz
    exact ⟨φ c, (hJ c).2 hc, φ d, (hJ d).2 hd, by simp⟩
  · obtain ⟨c, rfl⟩ := hs c'
    obtain ⟨z, ⟨hz, h⟩, hu⟩ := hZ.2 c ((hJ c).1 hc')
    refine ⟨φ z, ⟨Finset.mem_image_of_mem _ hz, by rw [← map_inv, ← map_mul, ← map_mul, hJ]; exact h⟩, ?_⟩
    rintro y ⟨hy, hy'⟩
    obtain ⟨y, hy1, rfl⟩ := Finset.mem_image.1 hy
    rw [← map_inv, ← map_mul, ← map_mul, hJ] at hy'
    rw [hu y ⟨hy1, hy'⟩]

theorem isDoubleCosetSystem_mul_left {Z : Finset G} (hZ : IsDoubleCosetSystem J t Z) {c : G} (hc : c ∈ J) : IsDoubleCosetSystem J t (Z.image (c * ·)) := by
  refine ⟨fun z' hz' => ?_, fun d hd => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'
    obtain ⟨a, ha, b, hb, rfl⟩ := hZ.1 z hz
    exact ⟨c * a, J.mul_mem hc ha, b, hb, by simp [mul_assoc]⟩
  · obtain ⟨z, ⟨hz, h⟩, hu⟩ := hZ.2 (c⁻¹ * d) (J.mul_mem (J.inv_mem hc) hd)
    refine ⟨c * z, ⟨Finset.mem_image_of_mem _ hz, by
      have : (c * z)⁻¹ * (d * t) = z⁻¹ * (c⁻¹ * d * t) := by group
      rw [this]; exact h⟩, ?_⟩
    rintro y ⟨hy, hy'⟩
    obtain ⟨y, hy1, rfl⟩ := Finset.mem_image.1 hy
    rw [hu y ⟨hy1, by
      have : y⁻¹ * (c⁻¹ * d * t) = (c * y)⁻¹ * (d * t) := by group
      rw [this]; exact hy'⟩]

theorem sum_left {Z : Finset G} (hZ : IsDoubleCosetSystem J t Z) {c : G} (hc : c ∈ J) {V : Type} [AddCommMonoid V] {Φ : G → V}
    (hΦ : ∀ x, ∀ k ∈ J, Φ (x * k) = Φ x) : ∑ z ∈ Z, Φ (c * z) = ∑ z ∈ Z, Φ z := by
  rw [← isDoubleCosetSystem_sum_eq (isDoubleCosetSystem_mul_left hZ hc) hZ hΦ, Finset.sum_image fun a _ b _ h => mul_left_cancel h]

theorem isDoubleCosetSystem_central_mul {Z : Finset G} (hZ : IsDoubleCosetSystem J t Z) {s : G} (hs : ∀ x, s * x = x * s) :
    IsDoubleCosetSystem J (s * t) (Z.image (s * ·)) := by
  refine ⟨fun z' hz' => ?_, fun d hd => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'
    obtain ⟨a, ha, b, hb, rfl⟩ := hZ.1 z hz
    exact ⟨a, ha, b, hb, by rw [← mul_assoc, ← mul_assoc, hs a, mul_assoc a s t]⟩
  · obtain ⟨z, ⟨hz, h⟩, hu⟩ := hZ.2 d hd
    have e : ∀ y, (s * y)⁻¹ * (d * (s * t)) = y⁻¹ * (d * t) := fun y => by
      rw [← mul_assoc d s t, ← hs d, mul_inv_rev]; group
    refine ⟨s * z, ⟨Finset.mem_image_of_mem _ hz, by rw [e]; exact h⟩, ?_⟩
    rintro y ⟨hy, hy'⟩
    obtain ⟨y, hy1, rfl⟩ := Finset.mem_image.1 hy
    rw [e] at hy'
    rw [hu y ⟨hy1, hy'⟩]
end IntegralDuality.CosetSystemSum
end
end
section

open NormFunctor (HyperspecialFactorData GQ IwahoriPowerSubgroupPi)
open NormFunctor.MonomialFactorization (IwahoriPowerDiagonalSubgroup)
open IntegralDuality.CosetSystemFibreSum (IsDoubleCosetSystem)
open scoped Classical NumberField

noncomputable section
namespace IntegralDuality.LocalDoubleCosetSplitting
variable {F : Type} [Field F] [NumberField F] {q m M : ℕ} {w : Fin q → IsDedekindDomain.HeightOneSpectrum (𝓞 F)}

theorem split (z : GQ w m) (i : Fin q) : z = Pi.mulSingle i (z i) * Function.update z i 1 := by
  funext i'
  by_cases h : i' = i
  · subst h; simp
  · simp [Pi.mulSingle_eq_of_ne h, Function.update_of_ne h]

theorem update_one_mem_of_doubleCoset {i : Fin q} {t : TameTaylorWilesSystems.Gv (w i) m} {z : GQ w m}
    (hz : ∃ c ∈ IwahoriPowerSubgroupPi w m M, ∃ c' ∈ IwahoriPowerSubgroupPi w m M, z = c * Pi.mulSingle i t * c') : Function.update z i 1 ∈ IwahoriPowerSubgroupPi w m M := by
  obtain ⟨c, hc, c', hc', rfl⟩ := hz
  rw [NormFunctor.PermutationDoubleCosets.mem_iwahoriPowerSubgroupPi] at hc hc' ⊢
  intro i'
  by_cases h : i' = i
  · subst h; simp only [Function.update_self]; exact (IwahoriPowerDiagonalSubgroup _ _ _).one_mem
  · rw [Function.update_of_ne h]
    simp only [Pi.mul_apply, Pi.mulSingle_eq_of_ne h, mul_one]
    exact (IwahoriPowerDiagonalSubgroup _ _ _).mul_mem (hc i') (hc' i')

variable {𝒢 : Type} [Group 𝒢] {K : Subgroup 𝒢} (D : HyperspecialFactorData w m 𝒢 K)

theorem doubleCoset_sum_eq_local_sum {i : Fin q} {t : TameTaylorWilesSystems.Gv (w i) m} {X : Multiset 𝒢} (hX : D.IsDoubleCosetList (IwahoriPowerSubgroupPi w m M) (Pi.mulSingle i t) X) :
    ∃ Z : Finset (TameTaylorWilesSystems.Gv (w i) m), IsDoubleCosetSystem (IwahoriPowerDiagonalSubgroup Valued.v m M) t Z ∧ ∀ (V : Type) [AddCommMonoid V] (Φ : 𝒢 → V),
      (∀ x, ∀ k ∈ IwahoriPowerSubgroupPi w m M, Φ (x * D.j k) = Φ x) → (X.map Φ).sum = ∑ x ∈ Z, Φ (D.j (Pi.mulSingle i x)) := by
  obtain ⟨Z0, rfl, h1, h2⟩ := hX
  have hup : ∀ z ∈ Z0, Function.update z i 1 ∈ IwahoriPowerSubgroupPi w m M := fun z hz => update_one_mem_of_doubleCoset (h1 z hz)
  have inj : Set.InjOn (fun z : GQ w m => z i) Z0 := by
    intro z hz z' hz' e
    obtain ⟨c, hc, c', hc', hze⟩ := h1 z hz
    have e1 : z⁻¹ * (c * Pi.mulSingle i t) ∈ IwahoriPowerSubgroupPi w m M := by
      have : z⁻¹ * (c * Pi.mulSingle i t) = c'⁻¹ := by rw [hze]; group
      rw [this]; exact (IwahoriPowerSubgroupPi w m M).inv_mem hc'
    have e2 : z'⁻¹ * (c * Pi.mulSingle i t) ∈ IwahoriPowerSubgroupPi w m M := by
      have hzz : z'⁻¹ * z ∈ IwahoriPowerSubgroupPi w m M := by
        rw [split z i, split z' i]
        simp only at e
        rw [e, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
        exact (IwahoriPowerSubgroupPi w m M).mul_mem ((IwahoriPowerSubgroupPi w m M).inv_mem (hup z' hz')) (hup z hz)
      have : z'⁻¹ * (c * Pi.mulSingle i t) = (z'⁻¹ * z) * (z⁻¹ * (c * Pi.mulSingle i t)) := by group
      rw [this]; exact (IwahoriPowerSubgroupPi w m M).mul_mem hzz e1
    exact (h2 c hc).unique ⟨hz, e1⟩ ⟨hz', e2⟩
  refine ⟨Z0.image fun z => z i, ⟨fun x hx => ?_, fun c hc => ?_⟩, fun V _ Φ hΦ => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨c, hc, c', hc', rfl⟩ := h1 z hz
    rw [NormFunctor.PermutationDoubleCosets.mem_iwahoriPowerSubgroupPi] at hc hc'
    exact ⟨c i, hc i, c' i, hc' i, by simp⟩
  · have hC : Pi.mulSingle i c ∈ IwahoriPowerSubgroupPi w m M := by
      rw [NormFunctor.PermutationDoubleCosets.mem_iwahoriPowerSubgroupPi]; intro i'
      by_cases h : i' = i
      · subst h; simpa using hc
      · rw [Pi.mulSingle_eq_of_ne h]; exact (IwahoriPowerDiagonalSubgroup _ _ _).one_mem
    obtain ⟨z, ⟨hz, hz'⟩, hu⟩ := h2 _ hC
    have hloc : ∀ y ∈ Z0, (y i)⁻¹ * (c * t) ∈ IwahoriPowerDiagonalSubgroup Valued.v m M → y⁻¹ * (Pi.mulSingle i c * Pi.mulSingle i t) ∈ IwahoriPowerSubgroupPi w m M :=
      fun y hy h => by
        rw [NormFunctor.PermutationDoubleCosets.mem_iwahoriPowerSubgroupPi]; intro i'
        by_cases hi : i' = i
        · subst hi; simpa using h
        · have := (NormFunctor.PermutationDoubleCosets.mem_iwahoriPowerSubgroupPi.1 ((IwahoriPowerSubgroupPi w m M).inv_mem (hup y hy))) i'
          simpa [Pi.mulSingle_eq_of_ne hi, Function.update_of_ne hi] using this
    refine ⟨z i, ⟨Finset.mem_image_of_mem _ hz, ?_⟩, ?_⟩
    · have := (NormFunctor.PermutationDoubleCosets.mem_iwahoriPowerSubgroupPi.1 hz') i
      simpa using this
    · rintro x ⟨hx, hx'⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      rw [hu y ⟨hy, hloc y hy hx'⟩]
  · rw [Finset.sum_image inj, Finset.sum_eq_multiset_sum]
    congr 1
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun z hz => ?_
    simp only [Function.comp]
    conv_lhs => rw [split z i, map_mul]
    exact hΦ _ _ (hup z hz)
end IntegralDuality.LocalDoubleCosetSplitting
end
end
section

open NumberField
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IntegralDuality.IntegralBlockMatrix (du dgp)
open IntegralDuality.PlaceTransportTheta (thH)

noncomputable section
namespace IntegralDuality
def ResidueFieldRepresentatives : Prop := ∀ (L : Fld) [NumberField L] (w : Pl L), ∃ ρ : Finset (TameTaylorWilesSystems.Fv w), (∀ y ∈ ρ, Valued.v y ≤ 1) ∧
  (∀ x : TameTaylorWilesSystems.Fv w, Valued.v x ≤ 1 → ∃ y ∈ ρ, Valued.v (x - y) < 1) ∧
  (∀ y ∈ ρ, ∀ y' ∈ ρ, Valued.v (y - y') < 1 → y = y') ∧ ρ.card = Ideal.absNorm w.asIdeal
def ValuationIsDiscrete : Prop := ∀ (L : Fld) [NumberField L] (w : Pl L) (x : TameTaylorWilesSystems.Fv w), Valued.v x < 1 → Valued.v x ≤ WithZero.exp (-1 : ℤ)
def ThetaDiagonalFormula : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (w u : Pl L) (h : cP u = w) (h' : cP w = u) (π : (TameTaylorWilesSystems.Fv w)ˣ)
  (π' : (TameTaylorWilesSystems.Fv u)ˣ), (π' : TameTaylorWilesSystems.Fv u) = UnitaryLift.cL h' (π : TameTaylorWilesSystems.Fv w) → ∀ r b : ℕ, b ≤ r →
  (du fun _ => π) * thH (UnitaryLift.cL h) r (TameTaylorWilesSystems.diagonalPowerOnSet π' (TameTaylorWilesSystems.firstS r b)) = dgp π (r - b)
end IntegralDuality
end
end
