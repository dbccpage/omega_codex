import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.SymmetricPairingHomomorphism
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.SemilinearJointEigenvector
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.CoreHypotheses
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.FreeModule
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace FramedDeformation.AtS1

theorem esymm_smul (s : Multiset ℂ) (c : ℂ) (k : ℕ) :
    (s.map fun α => c * α).esymm k = c ^ k * s.esymm k := by
  unfold Multiset.esymm
  rw [Multiset.powersetCard_map, Multiset.map_map, ← Multiset.sum_map_mul_left]
  congr 1
  refine Multiset.map_congr rfl fun t ht => ?_
  have hc : Multiset.card t = k := (Multiset.mem_powersetCard.1 ht).2
  simp only [Function.comp_apply]
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hc, Multiset.map_id']

theorem coeff_hp {l a : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (M : Matrix (Fin a) (Fin a) (Ql l)) (c : ℂ)
    (s : Multiset ℂ) (hs : Multiset.card s = a) {k : ℕ} (hk : k ≤ a)
    (h : M.charpoly.map ι.toRingHom = (s.map fun α => X - C (c * α)).prod) :
    ι ((-1) ^ k * M.charpoly.coeff (a - k)) = c ^ k * s.esymm k := by
  have e := Multiset.prod_X_sub_C_coeff (s.map fun α => c * α) (k := a - k)
    (by rw [Multiset.card_map, hs]; exact Nat.sub_le a k)
  rw [Multiset.map_map, Multiset.card_map, hs, Nat.sub_sub_self hk] at e
  simp only [Function.comp_def] at e
  rw [← h, Polynomial.coeff_map] at e
  rw [map_mul, map_pow, map_neg, map_one]
  change (-1) ^ k * ι.toRingHom _ = _
  rw [e, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, esymm_smul]

theorem q_pow {a k : ℕ} (ha : 0 < a) (hk : k ≤ a) (q : ℕ) (hq : q ≠ 0) :
    (q : ℂ) ^ (k * (k - 1) / 2) * (q : ℂ) ^ (((k : ℂ) * ((a : ℂ) - k)) / 2) =
      ((q : ℂ) ^ (((((a - 1 : ℕ) : ℤ)) : ℂ) / 2)) ^ k := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have h2 : ((k * (k - 1) / 2 : ℕ) : ℂ) = (k : ℂ) * ((k : ℂ) - 1) / 2 := by
    rcases Nat.even_mul_pred_self k with ⟨m, hm⟩
    rw [hm, show m + m = 2 * m by ring, Nat.mul_div_cancel_left m two_pos]
    rcases k with _ | k
    · obtain rfl : m = 0 := by omega
      simp
    · have : ((k + 1 : ℕ) : ℂ) * (((k + 1 : ℕ) : ℂ) - 1) = 2 * (m : ℂ) := by
        have := congrArg (fun n : ℕ => (n : ℂ)) hm
        simp only [Nat.add_sub_cancel] at this
        push_cast at this ⊢; linear_combination this
      rw [this]; ring
  rw [← Complex.cpow_natCast, h2, ← Complex.cpow_add _ _ hq', ← Complex.cpow_nat_mul]
  congr 1
  have : ((a - 1 : ℕ) : ℂ) = (a : ℂ) - 1 := by rw [Nat.cast_sub ha]; simp
  push_cast [Nat.cast_sub ha]
  ring

end FramedDeformation.AtS1
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace FramedDeformation.AtS2

theorem satake_multiset_of_spherical (K : Fld) [NumberField K] {a : ℕ} (ha : 0 < a) (π : AutomorphicRepresentationsGL.Cusp K (Fin a))
    (w : TameTaylorWilesSystems.Pl K) (hs : (π.loc w).Sph) (z : Fin a → ℂ)
    (hz : LocalHarmonicAnalysis.LinkedSegments.supp (LocalHarmonicAnalysis.LinkedSegments.cl (x := WeilDeligneTheory.ptV K w) (π.loc w)) =
      Finset.univ.val.map (fun i => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV K w) (z i))))
    {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) :
    Finset.univ.val.map (fun i => (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV K w) (z i) ϖ : ℂ)) = AutomorphicTensorProduct.sat (π.loc w) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hsph, -⟩ := AutomorphicTensorProduct.CoreHypothesesAssembly.globalization_holds₂ K a π w ha
  obtain ⟨-, Z, hsat, hsupp⟩ := hsph hs
  have e1 : (Z.map (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV K w))).map BaseChangeAndInduction.ch =
      ((Finset.univ.val.map z).map (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV K w))).map BaseChangeAndInduction.ch := by
    rw [Multiset.map_map, Multiset.map_map, Multiset.map_map]
    exact hsupp.symm.trans hz
  have e2 := Multiset.map_injective TameTaylorWilesSystems.S1.characterClass_injective e1
  have e3 := congrArg (fun m : Multiset (BaseChangeAndInduction.Chr (WeilDeligneTheory.ptV K w)) => m.map fun χ => (χ ϖ : ℂ)) e2
  simp only [Multiset.map_map, Function.comp_def] at e3
  rw [hsat, ← e3]
  exact Multiset.map_congr rfl fun x _ => TameTaylorWilesSystems.S1.nu_unif K w hϖ x

theorem natCast_notMem_asIdeal_of_over {K : Fld} [NumberField K] {w : TameTaylorWilesSystems.Pl K} {P : Ideal Zb} {l : ℕ} (hOv : TameTaylorWilesSystems.Ov w P)
    (hl : (l : Zb) ∉ P) : (l : 𝓞 K) ∉ w.asIdeal := by
  intro h
  rw [← hOv.2, Ideal.under, Ideal.mem_comap, map_natCast] at h
  exact hl h

end FramedDeformation.AtS2
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace FramedDeformation.AtS3

theorem act_tr {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ}
    {wt : (K →+* ℂ) → Fin a → ℤ} {𝒢 : TameTaylorWilesSystems.DefiniteUnitaryGroupDatum l a K ∅} (𝒟 : AutomorphyLifting.E.UD0 𝒢 ι wt) {w : TameTaylorWilesSystems.Pl K}
    (hw : TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w) (hl : (l : 𝓞 K) ∉ w.asIdeal) (h : TameTaylorWilesSystems.Gv w a)
    (f : 𝒢.Γ → Fin 𝒢.n × Fin 𝒟.d → Ql l) :
    𝒢.D.act 𝒟.ξ w h f = 𝒢.D.tr w (Ql l) (Fin 𝒢.n × Fin 𝒟.d) h f := by
  funext x
  change Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 𝒢.n) (Fin 𝒢.n) (Ql l)) (𝒟.ξ (𝒢.D.i w h)) *ᵥ
    f (x * 𝒢.D.i w h * 1) = f (x * 𝒢.D.i w h)
  rw [𝒟.ξ1 w hw hl h, Matrix.one_kronecker_one, Matrix.one_mulVec, mul_one]

theorem sphGdF (hS : FramedDeformation.DefiniteUnitaryForms.T.SphericalHeckeAction) (hGal : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) : FramedDeformation.AtSSt.SphericalHeckeConstituentsPosRank := by
  intro l a _ K _ ι wt 𝒢 𝒟 x w P hFd ha hgd hw hOv hlP hne ϖ φ hϖ hφ k hk f hf
  have hG := AutomorphicTensorProduct.CoreHypothesesAssembly.globalization_holds₂
  have hgood := (hG K a (𝒟.π x) w ha).1
  have hm := 𝒟.mem x hgd
  have hCmp := (hGal l a K ι (𝒟.π x) ha hFd hm.conjSelfDual₂ ⟨wt, hm.wt⟩).2 (𝒟.r x) (𝒟.att x hgd) (𝒟.ss x)
  have hFr := (hCmp.2 P hOv.1 hlP).1
  have hnl := FramedDeformation.AtS2.natCast_notMem_asIdeal_of_over hOv hlP
  have hW : 𝒟.V x ≤ Submodule.span (Ql l) {f | ∃ φ : ((𝒟.π x).loc w).Y →ₛₗ[ι.symm.toRingHom]
      (𝒢.Γ → Fin 𝒢.n × Fin 𝒟.d → Ql l), (∀ y, φ y ∈ 𝒟.V x) ∧
      (∀ h y, φ (((𝒟.π x).loc w).π h y) = 𝒢.D.tr w (Ql l) (Fin 𝒢.n × Fin 𝒟.d) h (φ y)) ∧
      ∃ y, f = φ y} := by
    intro g hg
    refine Submodule.span_mono ?_ (𝒟.loc x w hgd hw hg)
    rintro _ ⟨ψ, h1, h2, y, rfl⟩
    exact ⟨ψ, h1, fun h y => (h2 h y).trans (act_tr 𝒟 hw hnl h _), y, rfl⟩
  have h1 : (fun g : TameTaylorWilesSystems.Gv w a => ι ((1 : TameTaylorWilesSystems.Gv w a → Ql l) g)) = 1 := by funext; simp
  have LV : ∀ f ∈ 𝒟.V x ⊓ TameTaylorWilesSystems.Iso (𝒢.D.tr w (Ql l) (Fin 𝒢.n × Fin 𝒟.d)) (TameTaylorWilesSystems.Kx w a) 1,
      ∃ (n : ℕ) (φ : Fin n → (((𝒟.π x).loc w).Y →ₛₗ[ι.symm.toRingHom] (𝒢.Γ → Fin 𝒢.n × Fin 𝒟.d → Ql l)))
      (y : Fin n → ((𝒟.π x).loc w).Y), (∀ i, (∀ y, φ i y ∈ 𝒟.V x) ∧
        ∀ h y, φ i (((𝒟.π x).loc w).π h y) = 𝒢.D.tr w (Ql l) (Fin 𝒢.n × Fin 𝒟.d) h (φ i y)) ∧
      (∀ i, y i ∈ TameTaylorWilesSystems.Iso ((𝒟.π x).loc w).π (TameTaylorWilesSystems.Kx w a) 1) ∧ f = ∑ i, φ i (y i) := fun f hf => by
    obtain ⟨n, φ, y, a1, a2, a3⟩ := TameTaylorWilesSystems.S1.loc_vec ι ((𝒟.π x).loc w) hgood _ (TameTaylorWilesSystems.Kx w a) le_rfl
      TameTaylorWilesSystems.S1.principalCongruenceSubgroup_le_maximalCompact 1 rfl (fun _ _ _ _ => (mul_one 1).symm) (fun _ _ => rfl) _ hW
      (Submodule.mem_inf.1 hf).1 (Submodule.mem_inf.1 hf).2
    exact ⟨n, φ, y, a1, fun i => h1 ▸ a2 i, a3⟩
  obtain ⟨f0, hf0, hf00⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨n, φ0, y0, -, hy0, hs0⟩ := LV f0 hf0
  obtain ⟨i0, hi0⟩ : ∃ i, y0 i ≠ 0 := by
    by_contra hc; push Not at hc
    exact hf00 (by rw [hs0]; exact Finset.sum_eq_zero fun i _ => by rw [hc i]; exact map_zero _)
  have hIso : TameTaylorWilesSystems.Iso ((𝒟.π x).loc w).π (TameTaylorWilesSystems.Kx w a) 1 ≠ ⊥ := fun e => hi0 (by
    have := hy0 i0; rw [e] at this; exact (Submodule.mem_bot _).1 this)
  have hsph : ((𝒟.π x).loc w).Sph := ⟨y0 i0, hi0, fun k hk => by
    have := TameTaylorWilesSystems.S1.mem_Iso.1 (hy0 i0) k (TameTaylorWilesSystems.S1.integralGL_le_Kx hk); simpa using this⟩
  have hsphP : PolarisedDeformation.Sph (𝒟.π x) P := ⟨hOv.1, by rw [TameTaylorWilesSystems.S1.place_eq_of_over hOv]; exact hsph⟩
  obtain ⟨-, hch⟩ := hFr hsphP
  obtain ⟨z, hz, hkz⟩ := hS (WeilDeligneTheory.ptV K w) a k ((𝒟.π x).loc w) ϖ hgood hϖ ha hk hIso
  set c : ℂ := (Ideal.absNorm w.asIdeal : ℂ) ^ (((k : ℂ) * ((a : ℂ) - k)) / 2) *
    ∑ S ∈ Finset.univ.powersetCard k, ∏ i ∈ S, (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV K w) (z i) ϖ : ℂ) with hc
  obtain ⟨n, φ', y, hφ', hy, hs⟩ := LV f hf
  have step : TameTaylorWilesSystems.hkR (𝒢.D.tr w (Ql l) (Fin 𝒢.n × Fin 𝒟.d)) (TameTaylorWilesSystems.Kx w a) (TameTaylorWilesSystems.Kx w a) 1
      (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS a k)) f = ι.symm c • f := by
    rw [hs, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (TameTaylorWilesSystems.ParahoricHeckeTheory.finIdx K w a (fun _ => 0) (fun _ => 0) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS a k))).1
    have hk' : TameTaylorWilesSystems.hkR ((𝒟.π x).loc w).π (TameTaylorWilesSystems.Kx w a) (TameTaylorWilesSystems.Kx w a) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS a k)) (y i) =
      c • y i := hkz (y i) (hy i)
    rw [← TameTaylorWilesSystems.S1.map_doubleCoset_hecke ι ((𝒟.π x).loc w).π _ (φ' i) (hφ' i).2 _ _ 1 1 (fun _ => by simp), hk', map_smulₛₗ]
    rfl
  rw [step, smul_smul]
  congr 1
  apply ι.injective
  have hc2 := hch φ hφ
  simp only [AutomorphyLifting.E.hp] at hc2
  rw [TameTaylorWilesSystems.S1.place_eq_of_over hOv, TameTaylorWilesSystems.S1.residueCard_eq_absNorm₁₀ hOv] at hc2
  have hsat := FramedDeformation.AtS2.satake_multiset_of_spherical K ha (𝒟.π x) w hsph z hz hϖ
  rw [← hsat] at hc2
  rw [map_mul, RingEquiv.apply_symm_apply, FramedDeformation.AtS1.coeff_hp ι _ _ _ (by simp) hk hc2,
    Finset.esymm_map_val, hc, map_pow, map_natCast, ← mul_assoc,
    FramedDeformation.AtS1.q_pow ha hk _ (by simpa using (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot))]

end FramedDeformation.AtS3
end
end
