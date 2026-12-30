import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BirigidifiedClasses
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyRelation
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyCriterion
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.MarkingIndependence
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG.Lvc
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Lvc
export _root_.UnitaryShimuraModels.Lvc (lieTransport app_orderActionOnPoints)
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
theorem den_one (c : ℚ) (j : Fin (2 * D.g)) (h : c • D.e j ∈ D.Λ) : c.den = 1 := by
  have := D.e_ind c.den (Pi.single j c.num) _ h (by
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]) j
  rw [Pi.single_eq_same] at this
  exact c.reduced.symm.eq_one_of_dvd (Int.natCast_dvd.1 this)
theorem sim_one {a : D.G} (ha : ∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ) :
    ∃ u : RatModInt ≃+ RatModInt, ∀ y y', D.ψ (a • y) (a • y') = u (D.ψ y y') := by
  obtain ⟨c, u, hc, h⟩ := D.G_sim a
  have key : ∀ y, c • y ∈ D.Λ ↔ y ∈ D.Λ := fun y => by
    rw [← ha y, D.perf, D.perf]
    refine ⟨fun H y' hy' => ?_, fun H y' hy' => u.injective ?_⟩
    · have := h y (a⁻¹ • y')
      rw [smul_inv_smul] at this
      rw [this, H _ ((ha _).1 (by rwa [smul_inv_smul])), map_zero]
    · rw [← h, H _ ((ha _).2 hy'), map_zero]
  let j : Fin (2 * D.g) := ⟨0, by have := D.g_pos; omega⟩
  have h1 := den_one c j ((key _).2 (D.e_mem j))
  have h2 := den_one c⁻¹ j ((key _).1 (by rw [smul_inv_smul₀ hc.ne']; exact D.e_mem j))
  have h3 : c = 1 := by
    rw [Rat.den_inv_of_ne_zero hc.ne'] at h2
    have := Rat.num_pos.2 hc
    exact Rat.ext (by rw [Rat.num_one]; omega) h1
  exact ⟨u, by simpa [h3] using h⟩
section
variable {R : Type} [CommRing R] {g g' : ℕ} {X : AbS R g} {Y : AbS R g'}
end
theorem kottwitzCondition_of_iso {T : Type} [CommRing T] {s : 𝓞 k →+* T} {X Y : AbS T D.g} {i : D.O →+* End X} {j : D.O →+* End Y}
    (θ : Hom X Y) [IsIso (Hom.m θ)] (h : IsOrderLinearHom i j θ) (K : KottwitzCondition D s X i) : KottwitzCondition D s Y j := by
  obtain ⟨d, Dv, h1, h2⟩ := K
  exact ⟨lieTransport θ d, Dv, fun b T _ _ I hI a v =>
    (app_orderActionOnPoints h b _).symm.trans (congrArg (Hom.app θ _) (h1 b T I hI a v)), h2⟩
end SG.Lvc

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG.Lvc
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Lvc
export _root_.UnitaryShimuraModels.Lvc (W app_inj app_surj mem_polarisationKernel_iff_weilPairing locallyIso_iff_class_eq lIso_pb_iff_pbc_cl_eq app_orderActionOnPoints isOrderLinearHom_iff)
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω]
theorem nsmul_inv (m : ℕ) (hm : 0 < m) (y : D.V) : m • ((m : ℚ)⁻¹ • y) = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hm.ne'), one_smul]
variable {X : AbS Ω D.g} {ι : D.O →+* End X} {L : X.A.Modules} {t : ℕ}
theorem eta_tors (μ : Mark D X ι L t) {m : ℕ} {y : D.V} (h : m • y ∈ D.Λ) : m • μ.η y = 0 := by
  rw [← map_nsmul, μ.ker]; exact h
theorem eta_eq (μ : Mark D X ι L t) {y z : D.V} (h : y - z ∈ D.Λ) : μ.η y = μ.η z := by
  rw [← sub_eq_zero, ← map_sub, μ.ker]; exact h
variable [IsAlgClosed Ω] [CharZero Ω]
theorem mem_polarisationKernel_marking_iff (hL : Inv L) (μ : Mark D X ι L t) (y : D.V) : MemPolarisationKernel X L (μ.η y) ↔ t • μ.η y = 0 := by
  obtain ⟨m, hm, hy⟩ := D.tors y
  obtain ⟨ζ, hζ, hw⟩ := μ.weil
  have e : ∀ z, D.ψ ((t * m) • y) z = D.ψ (t • y) (m • z) := fun z => by
    simp only [map_nsmul, AddMonoidHom.nsmul_apply, smul_smul, mul_comm]
  rw [mem_polarisationKernel_iff_weilPairing hL hm (eta_tors μ hy), ← map_nsmul, μ.ker, D.perf]
  refine ⟨fun h z hz => ?_, fun h x hx => ?_⟩
  · have hz' : m • (m : ℚ)⁻¹ • z ∈ D.Λ := by rwa [nsmul_inv m hm]
    have := (W.existsUnique_weilPairing_value hL hm (eta_tors μ hy) (eta_tors μ hz')).unique (hw m y _ hm hy hz') (h _ (eta_tors μ hz'))
    rw [e, nsmul_inv m hm, Units.val_eq_one, map_eq_one_iff ζ hζ] at this
    exact this
  · obtain ⟨z, rfl⟩ := μ.surj x m hm hx
    rw [← map_nsmul, μ.ker] at hx
    have := hw m y z hm hy hx
    rw [e, h _ hx, ofAdd_zero, map_one] at this
    exact this
variable {s : 𝓞 k →+* Ω} {i : Lev D}
theorem t_pos (i : Lev D) : 0 < i.t := by have := i.ht; omega
omit [CharZero Ω] in
theorem torsion_of_mem_polarisationKernel (u : NaiveModuliObject i Ω) (x : u.X.P Ω) (hx : MemPolarisationKernel u.X u.u.pol x) : ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  have hL : Inv u.u.pol := u.u.pol_isInvertible
  obtain ⟨N, P, hP⟩ := u.u.pol_veryAmple
  have f1 := (Polarisation.kernelPts_finite_and_geomFibreH0Finrank_pos_of_finiteBySections Ω u.X.f u.X.L u.X.comm
    u.X.bundle D.g u.X.dim u.u.pol hL ⟨N, P, ((IsClosedImmersion.iff_isFinite_and_mono _).1 hP).1⟩).1
  have f2 : {x : u.X.Pt (𝟙 _) | Polarisation.MemKernel u.X.f u.X.L u.u.pol _ x}.Finite :=
    f1.subset fun x hx => (RosatiCalculusLemmas.mem_kernelPts_iff₂ (X := u.X) hL x).2 hx
  rw [← RosatiCalculusLemmas.specMap_algebraMap_eq_id₂] at f2
  have f3 : (Set.range fun n : ℕ => n • x).Finite :=
    f2.subset (by rintro _ ⟨n, rfl⟩; exact RosatiCalculusLemmas.memKernel_nsmul (X := u.X) hL n x hx)
  exact isOfFinAddOrder_iff_nsmul_eq_zero.1 (finite_multiples.1 f3)
theorem polarisationKernel_eq_torsion_of_admissible (u : NaiveModuliObject i Ω) (h : u.Adm s) : KEq u.X u.u.pol i.t := by
  obtain ⟨-, μ, -⟩ := h
  refine RosatiCalculusLemmas.keq i.t u.u.pol_isInvertible (t_pos i) fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨n, hn, h⟩ := torsion_of_mem_polarisationKernel u x hx
    obtain ⟨y, rfl⟩ := μ.surj x n hn h
    exact (mem_polarisationKernel_marking_iff u.u.pol_isInvertible μ y).1 hx
  · obtain ⟨y, rfl⟩ := μ.surj x _ (t_pos i) hx
    exact (mem_polarisationKernel_marking_iff u.u.pol_isInvertible μ y).2 hx
theorem exists_levelImage_of_admissible (bc : AbelianSchemeBaseChangeExists) (u : NaiveModuliObject i Ω) (h : u.Adm s) : ∃ p : InfiniteLevelPoint D s, IsImageAtLevel i p u := by
  have K := polarisationKernel_eq_torsion_of_admissible u h
  obtain ⟨hk, μ, h1, h2⟩ := h
  have hL : Inv u.u.pol := u.u.pol_isInvertible
  have ht := t_pos i
  obtain ⟨c1, c2, c3, c4, -⟩ := clCalc_of_bcEx bc Ω D.g D.g u.X u.X
  obtain ⟨r1, r2, -, -, r5⟩ := rosatiCalculus_of_clCalc (clCalc_of_bcEx bc) Ω D.g u.X D.O u.ι
  obtain ⟨r5, r6, r7⟩ := r5 D.a D.t₀ D.a.2 D.odd D.a_tr
  obtain ⟨M₀, h₀, e₀⟩ := RosatiCalculusLemmas.root i.t u.u.pol hL ht fun x => (K Ω x).2
  have ro := (r2 _ _ h₀ ht).1 (r1 _ _ hL (invertible_tensorPower h₀ _) e₀ u.ros)
  obtain ⟨M, hM, e, hn⟩ := r7 M₀ h₀ ro
  have e' : SameCl u.X u.u.pol (tp M i.t) :=
    c1.trans (x := ⟨_, hL⟩) (y := ⟨_, invertible_tensorPower h₀ _⟩) (z := ⟨_, invertible_tensorPower hM _⟩) e₀ ((c4 _ _ _ h₀ hM ht).2 e)
  have li := (locallyIso_iff_class_eq hL (invertible_tensorPower hM _)).1 (r5 _ _ hL (invertible_tensorPower hM _) e' u.nrm (r6 _ _ hM hn))
  obtain ⟨ε⟩ := cl_eq.1 li
  have K1 : KEq u.X M 1 := RosatiCalculusLemmas.keq 1 hM one_pos fun x => by
    obtain ⟨y, rfl⟩ := RosatiCalculusLemmas.exists_nsmul_eq_point₃ i.t ht x
    rw [one_smul, ← K Ω y]
    exact (RosatiCalculusLemmas.memKernel_iff_nsmul_of_sameCl hL hM e' y).symm
  have hp : Pos u.X u.u.pol := fun k' _ _ sk => by
    have := u.u.pol_finrank k' sk
    exact (Nat.succ_pos _).trans_eq this.symm
  refine ⟨{ X := u.X, i := u.ι, L := M, inv := hM, ker := K1, nrm := hn, ros := r1 _ _ h₀ hM e ro,
            pos := (RosatiCalculusLemmas.pos_root _ _ hL hM ht ht K e').1 hp, kott := hk,
            μ := ⟨μ.η, μ.lin, μ.ker, μ.surj, ?_⟩ }, Hom.id u.X, (inferInstance : IsIso (𝟙 u.X.A)),
    isOrderLinearHom_iff.2 fun b => (Category.comp_id _).trans (Category.id_comp _).symm,
    (lIso_pb_iff_pbc_cl_eq hL (invertible_tensorPower hM _)).2 ((picPullback_id _).trans li),
    fun j => (Category.comp_id _).trans (h1 j), fun j => (Category.comp_id _).trans (h2 j)⟩
  obtain ⟨ζ, hζ, hw⟩ := μ.weil
  refine ⟨ζ, hζ, fun m y y' hm hy hy' => ?_⟩
  have a : ∀ z : D.V, m • z ∈ D.Λ → (m * i.t) • (i.t : ℚ)⁻¹ • z ∈ D.Λ := fun z hz => by
    rwa [mul_smul, nsmul_inv _ ht]
  have := (W.root hM hm ht (eta_tors μ (a y hy)) (eta_tors μ (a y' hy'))).1
    (W.iso ε.symm (hw _ _ _ (Nat.mul_pos hm ht) (a y hy) (a y' hy')))
  rw [← map_nsmul, ← map_nsmul, nsmul_inv _ ht, nsmul_inv _ ht, mul_smul, mul_smul, nsmul_inv _ ht,
    map_nsmul D.ψ i.t, AddMonoidHom.nsmul_apply, ← map_nsmul, nsmul_inv _ ht] at this
  rw [one_mul]
  exact this
theorem admissible_of_levelImage {p : InfiniteLevelPoint D s} {u : NaiveModuliObject i Ω} (h : IsImageAtLevel i p u) : u.Adm s := by
  obtain ⟨θ, hθ, hl, hp, h1, h2⟩ := h
  have hL : Inv u.u.pol := u.u.pol_isInvertible
  obtain ⟨ε⟩ := cl_eq.1 ((locallyIso_iff_class_eq (invertible_pullback _ hL) (invertible_tensorPower p.inv _)).1 hp)
  refine ⟨kottwitzCondition_of_iso θ hl p.kott, ⟨(Hom.app θ _).comp p.μ.η, fun b y => ?_, fun y => ?_, fun x n hn hx => ?_, ?_⟩, h1, h2⟩
  · exact (congrArg (Hom.app θ _) (p.μ.lin b y)).trans (app_orderActionOnPoints hl b _)
  · exact (map_eq_zero_iff _ (app_inj θ _)).trans (p.μ.ker y)
  · obtain ⟨x, rfl⟩ := app_surj θ _ x
    obtain ⟨y, rfl⟩ := p.μ.surj x n hn (app_inj θ _ (by rw [map_nsmul, hx, map_zero]))
    exact ⟨y, rfl⟩
  obtain ⟨ζ, hζ, hw⟩ := p.μ.weil
  refine ⟨ζ, hζ, fun m y y' hm hy hy' => ?_⟩
  have hx := eta_tors p.μ hy
  have hx' := eta_tors p.μ hy'
  obtain ⟨c, hc, -⟩ := W.existsUnique_weilPairing_value (x := Hom.app θ _ (p.μ.η y)) (y := Hom.app θ _ (p.μ.η y')) hL hm
    (by rw [← map_nsmul, hx, map_zero]) (by rw [← map_nsmul, hx', map_zero])
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (t_pos i).ne'
  have h3 := W.tp p.inv hm hx hx' (hw m y y' hm hy hy') r
  rw [← Nat.succ_eq_add_one, ← hr] at h3
  have := (W.existsUnique_weilPairing_value (invertible_pullback _ hL) hm hx hx').unique (W.pb θ hx hc) (h3.iso ε)
  rw [this, ← Units.val_pow_eq_pow_val, ← map_pow, ← ofAdd_nsmul, one_mul, ← AddMonoidHom.nsmul_apply,
    ← map_nsmul, ← mul_smul] at hc
  exact hc
end SG.Lvc

end
end
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SG.HeckeRelationCalculus
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeRelationCalculus
export _root_.UnitaryShimuraModels.HeckeRelationCalculus (hom_app_id oLinear_comp oLinear_id sameCl_tensorPower_pullback_iff)
open AbS Cl
variable {R : Type} [CommRing R] {g g' g'' : ℕ} {X : AbS R g} {Y : AbS R g'} {Z : AbS R g''}






variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω}

theorem rel_refl (p : InfiniteLevelPoint D s) : Rel 1 p p := by
  refine ⟨1, 1, 1, Hom.id p.X, one_pos, one_pos, one_pos, oLinear_id p.i, ?_, fun y => ?_⟩
  · rw [sameCl_tensorPower_pullback_iff _ p.inv p.inv]; intro T t x y; simp [hom_app_id]
  · rw [hom_app_id, one_smul, one_smul]

theorem rel_trans {δ δ' : D.G} {p p' p'' : InfiniteLevelPoint D s} (h1 : Rel δ p p') (h2 : Rel δ' p' p'') :
    Rel (δ * δ') p p'' := by
  obtain ⟨m, c, c', φ, hm, hc, hc', hφ, hL, hη⟩ := h1
  obtain ⟨m', d, d', φ', hm', hd, hd', hφ', hL', hη'⟩ := h2
  refine ⟨m * m', d * c, d' * c', Hom.comp φ' φ, Nat.mul_pos hm hm', Nat.mul_pos hd hc,
    Nat.mul_pos hd' hc', oLinear_comp hφ hφ', ?_, fun y => ?_⟩
  · rw [sameCl_tensorPower_pullback_iff _ p''.inv p.inv]
    rw [sameCl_tensorPower_pullback_iff _ p'.inv p.inv] at hL
    rw [sameCl_tensorPower_pullback_iff _ p''.inv p'.inv] at hL'
    intro T t x y
    rw [Hom.comp_app, Hom.comp_app, mul_comm d' c', mul_smul, hL', smul_comm, hL, ← mul_smul]
  · rw [Hom.comp_app, mul_smul, hη, map_nsmul, map_nsmul, hη', ← map_nsmul, mul_smul]

end SG.HeckeRelationCalculus

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SG.HeckeRelationCalculus
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeRelationCalculus
export _root_.UnitaryShimuraModels.HeckeRelationCalculus (IsogCrit app_nsmul_hom ker_of_sameCl oLinear_app_comm ptDet sameCl_tensorPower_pullback_iff)
open AbS Cl



variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  {s : 𝓞 k →+* Ω}

theorem div_nsmul (m : ℕ) (hm : 0 < m) (y : D.V) : m • ((m : ℚ)⁻¹ • y) = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hm.ne'), one_smul]

theorem exists_quasiInverse_of_marking_relation (ic : IsogCrit) (isog : IsogOf) (fac : Factor) {δ : D.G} {p p' : InfiniteLevelPoint D s} {m c c' : ℕ}
    {φ : Hom p.X p'.X} (hm : 0 < m) (hc : 0 < c) (hL : SameCl p.X (tp (pb (Hom.m φ) p'.L) c') (tp p.L c))
    (hη : ∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p'.μ.η (m • y)) :
    ∃ ψ : Hom p'.X p.X, Hom.comp ψ φ = c • Hom.id p.X ∧ Hom.comp φ ψ = c • Hom.id p'.X := by
  have hk := ker_of_sameCl φ p.inv p'.inv 1 c c' p.ker hL
  have hi : IsIsog φ := ic Ω D.g p.X p'.X φ c hc (fun T _ _ x hx => by simpa using hk T x hx) fun y n hn hy => by
    obtain ⟨z, rfl⟩ := p'.μ.surj y n hn hy
    exact ⟨_, by rw [hη, div_nsmul m hm]⟩
  obtain ⟨ψ, hψ, -⟩ := fac Ω D.g D.g D.g p.X p'.X p.X φ (c • Hom.id p.X) hi fun T _ _ x hx => by
    rw [app_nsmul_id]; simpa using hk T x hx
  exact ⟨ψ, hψ, (isog Ω D.g p.X p'.X φ ψ c hc hψ).2⟩

theorem orderLinear_quasiInverse (rig : Rigid) {δ : D.G} {p p' : InfiniteLevelPoint D s} {m c : ℕ} (hm : 0 < m) {φ : Hom p.X p'.X}
    {ψ : Hom p'.X p.X} (hφ : IsOrderLinearHom p.i p'.i φ) (hη : ∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p'.μ.η (m • y))
    (h1 : Hom.comp ψ φ = c • Hom.id p.X) : IsOrderLinearHom p'.i p.i ψ := fun b => by
  have e : ∀ w : p.X.P Ω, Hom.app ψ _ (Hom.app φ _ w) = c • w := fun w => by
    rw [← Hom.comp_app, h1, app_nsmul_id]
  refine ptDet rig _ _ fun x n hn hx => ?_
  obtain ⟨y, rfl⟩ := p'.μ.surj x n hn hx
  rw [← div_nsmul m hm y, ← hη, Hom.comp_app, Hom.comp_app, ← oLinear_app_comm hφ, e, e, map_nsmul]

theorem rel_inv (rig : Rigid) (ic : IsogCrit) (isog : IsogOf) (fac : Factor) {δ : D.G} {p p' : InfiniteLevelPoint D s}
    (h : Rel δ p p') : Rel δ⁻¹ p' p := by
  obtain ⟨m, c, c', φ, hm, hc, hc', hφ, hL, hη⟩ := h
  obtain ⟨ψ, h1, h2⟩ := exists_quasiInverse_of_marking_relation ic isog fac hm hc hL hη
  have hψ := orderLinear_quasiInverse rig hm hφ hη h1
  have e : ∀ w : p.X.P Ω, Hom.app ψ _ (Hom.app φ _ w) = c • w := fun w => by
    rw [← Hom.comp_app, h1, app_nsmul_id]
  have e2 : ∀ {T : SmallScheme₄} (t : T ⟶ Sp Ω) w, Hom.app φ t (Hom.app ψ t w) = c • w := fun t w => by
    rw [← Hom.comp_app, h2, app_nsmul_id]
  refine ⟨c, m ^ 2 * c' * c ^ 2, c, m • ψ, hc, by positivity, hc, fun b => ?_, ?_, fun y => ?_⟩
  · apply Subtype.ext
    show Hom.app (m • ψ) _ (p'.i b).1 = Hom.app (End.h (p.i b)) _ (m • ψ).1
    rw [app_nsmul_hom, AddSubgroup.coe_nsmul, map_nsmul]
    exact congrArg (m • ·) (congrArg Subtype.val (hψ b))
  · rw [sameCl_tensorPower_pullback_iff _ p.inv p'.inv]
    rw [sameCl_tensorPower_pullback_iff _ p'.inv p.inv] at hL
    intro T t u v
    have key : c • bil (cl p.L p.inv) (Hom.app ψ t u) (Hom.app ψ t v) = (c' * c * c) • bil (cl p'.L p'.inv) u v := by
      rw [← hL, e2, e2, bil_nsmul_left, bil_nsmul_right, smul_smul, smul_smul]
    rw [app_nsmul_hom, app_nsmul_hom, bil_nsmul_left, bil_nsmul_right, smul_smul, smul_smul,
      show c * m * m = (m * m) * c by ring, mul_smul, key, smul_smul]
    congr 1; ring
  · rw [app_nsmul_hom, ← map_nsmul (Hom.app ψ _), ← map_nsmul p'.μ.η, ← hη, e, smul_inv_smul, map_nsmul]

end SG.HeckeRelationCalculus

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SG.HeckeRelationCalculus
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeRelationCalculus
open AbS Cl
variable {R : Type} [CommRing R] {g g' : ℕ} {X : AbS R g} {Y : AbS R g'}




variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω}

theorem dvd_of_tors {p : InfiniteLevelPoint D s} {a b : ℕ} (hb : 0 < b) (h : ∀ x : p.X.P Ω, b • x = 0 → a • x = 0) : b ∣ a := by
  let j : Fin (2 * D.g) := ⟨0, by have := D.g_pos; omega⟩
  have h1 : b • p.μ.η ((b : ℚ)⁻¹ • D.e j) = 0 := by
    rw [← map_nsmul, div_nsmul b hb, p.μ.ker]; exact D.e_mem j
  have h2 := h _ h1
  rw [← map_nsmul, p.μ.ker, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul] at h2
  have hden := Lvc.den_one _ j h2
  have hq := Rat.coe_int_num_of_den_eq_one hden
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have e : (a : ℚ) = b * ((a : ℚ) * (b : ℚ)⁻¹).num := by rw [hq]; field_simp
  exact Int.natCast_dvd_natCast.1 ⟨_, by exact_mod_cast e⟩

theorem eq_of_principal {p : InfiniteLevelPoint D s} {M : p.X.A.Modules} (hM : Inv M) (hK : KEq p.X M 1) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (h : ∀ (T : SmallScheme₄) (t : T ⟶ Sp Ω) (x y : p.X.Pt t), a • bil (cl M hM) x y = b • bil (cl p.L p.inv) x y) :
    a = b := by
  refine Nat.dvd_antisymm (dvd_of_tors (p := p) ha fun x hx => ?_) (dvd_of_tors (p := p) hb fun x hx => ?_)
  · have : MemPolarisationKernel p.X p.L (b • x) := by
      rw [inK_iff_pairing_eq_zero p.inv]; intro T ψ y
      rw [map_nsmul, bil_nsmul_right, ← h, ← bil_nsmul_right, ← map_nsmul, hx, map_zero, bil_zero_right]
    simpa using (p.ker Ω _).1 this
  · have : MemPolarisationKernel p.X M (a • x) := by
      rw [inK_iff_pairing_eq_zero hM]; intro T ψ y
      rw [map_nsmul, bil_nsmul_right, h, ← bil_nsmul_right, ← map_nsmul, hx, map_zero, bil_zero_right]
    simpa using (hK Ω _).1 this

end SG.HeckeRelationCalculus

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SG.HeckeRelationCalculus
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeRelationCalculus
export _root_.UnitaryShimuraModels.HeckeRelationCalculus (IsogCrit hfac hom_app_id kEq_one_pb_of_iso neg_comm ptDet sameCl_tensorPower_pullback_iff)
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  {s : 𝓞 k →+* Ω}

theorem div_hom (isog : IsogOf) (fac : Factor) {p p' : InfiniteLevelPoint D s} {m : ℕ} (hm : 0 < m) (φ : Hom p.X p'.X)
    (hη : ∀ y, Hom.app φ _ (p.μ.η ((1 : D.G) • y)) = p'.μ.η (m • y)) :
    ∃ θ : Hom p.X p'.X, Hom.comp θ (m • Hom.id p.X) = φ ∧ ∀ y, Hom.app θ _ (p.μ.η y) = p'.μ.η y := by
  obtain ⟨θ, hθ, -⟩ := hfac isog fac φ m hm fun x hx => by
    obtain ⟨z, rfl⟩ := p.μ.surj x m hm hx
    rw [← one_smul D.G z, hη, (p'.μ.ker _).2]
    rw [← map_nsmul, p.μ.ker] at hx; exact hx
  refine ⟨θ, hθ, fun y => ?_⟩
  rw [← div_nsmul m hm y, map_nsmul, ← app_nsmul_id, ← Hom.comp_app, hθ, ← one_smul D.G ((m : ℚ)⁻¹ • y), hη,
    one_smul, div_nsmul m hm]

theorem rel_one_iso (rig : Rigid) (ic : IsogCrit) (isog : IsogOf) (fac : Factor) (cc : ClCalc) (rc : RosatiCalculus)
    {p p' : InfiniteLevelPoint D s} (h : Rel 1 p p') :
    ∃ θ, PObj.IsIsoBy p.toPObj p'.toPObj θ ∧ ∀ y, Hom.app θ _ (p.μ.η y) = p'.μ.η y := by
  obtain ⟨m, c, c', φ, hm, hc, hc', hφ, hL, hη⟩ := h
  obtain ⟨θ, hθ, hθη⟩ := div_hom isog fac hm φ hη
  obtain ⟨m₂, -, -, φ₂, hm₂, -, -, -, -, hη₂⟩ := rel_inv rig ic isog fac ⟨m, c, c', φ, hm, hc, hc', hφ, hL, hη⟩
  rw [inv_one] at hη₂
  obtain ⟨θ', -, hθη'⟩ := div_hom isog fac hm₂ φ₂ hη₂
  have e1 : Hom.comp θ' θ = Hom.id p.X := ptDet rig _ _ fun x n hn hx => by
    obtain ⟨y, rfl⟩ := p.μ.surj x n hn hx
    rw [Hom.comp_app, hθη, hθη', hom_app_id]
  have e2 : Hom.comp θ θ' = Hom.id p'.X := ptDet rig _ _ fun x n hn hx => by
    obtain ⟨y, rfl⟩ := p'.μ.surj x n hn hx
    rw [Hom.comp_app, hθη', hθη, hom_app_id]
  have hiso : IsIso (Hom.m θ) := ⟨⟨Hom.m θ', congrArg Hom.m e1, congrArg Hom.m e2⟩⟩
  have hol : IsOrderLinearHom p.i p'.i θ := fun b => ptDet rig _ _ fun x n hn hx => by
    obtain ⟨y, rfl⟩ := p.μ.surj x n hn hx
    have l1 := p.μ.lin b y
    have l2 := p'.μ.lin b y
    simp only [orderActionOnPoints] at l1 l2
    rw [Hom.comp_app, Hom.comp_app, hθη, ← l1, hθη, l2]
  refine ⟨θ, ⟨hiso, hol, ?_⟩, hθη⟩
  have hφθ : ∀ {T : SmallScheme₄} (t : T ⟶ Sp Ω) (x : p.X.Pt t), Hom.app φ t x = m • Hom.app θ t x := fun t x => by
    rw [← hθ, Hom.comp_app, app_nsmul_id, map_nsmul]
  have hbil : ∀ (T : SmallScheme₄) (t : T ⟶ Sp Ω) (x y : p.X.Pt t),
      (c' * m * m) • bil (cl p'.L p'.inv) (Hom.app θ t x) (Hom.app θ t y) = c • bil (cl p.L p.inv) x y := by
    rw [sameCl_tensorPower_pullback_iff _ p'.inv p.inv] at hL
    intro T t x y
    rw [← hL, hφθ, hφθ, bil_nsmul_left, bil_nsmul_right, smul_smul, smul_smul]
  have hK := kEq_one_pb_of_iso e2 e1 p'.inv p'.ker
  have hcN : c' * m * m = c := eq_of_principal (p := p) (invertible_pullback _ p'.inv) hK (by positivity) hc
    fun T t x y => by rw [cl_pullback₂ _ p'.inv, bil_picPullback_eq_bil_app]; exact hbil T t x y
  have hsc : SameCl p.X (pb (Hom.m θ) p'.L) p.L := by
    refine ((cc Ω D.g D.g p.X p.X).2.2.2.1 _ _ (c' * m * m) (invertible_pullback _ p'.inv) p.inv (by positivity)).1 ?_
    rw [sameCl_tensorPower_pullback_iff θ p'.inv p.inv]; intro T t x y; rw [hbil, hcN]
  have hnrm : Nrm p.X p.i (D.a : D.O) (pb (Hom.m θ) p'.L) := by
    refine ⟨?_, ?_⟩
    · show LocallyIsomorphicOnBase p.X (pb (Polarisation.negMor p.X.f p.X.L) (pb (Hom.m θ) p'.L)) (pb (Hom.m θ) p'.L)
      rw [Lvc.locallyIso_iff_class_eq (invertible_pullback _ (invertible_pullback _ p'.inv)) (invertible_pullback _ p'.inv)]
      have h0 := (Lvc.locallyIso_iff_class_eq (invertible_pullback _ p'.inv) p'.inv).1 p'.nrm.1
      change pbc _ (pbc _ (cl p'.L p'.inv)) = pbc _ (cl p'.L p'.inv)
      rw [picPullback_comp, neg_comm, ← picPullback_comp]; exact congrArg _ h0
    · rw [Lvc.locallyIso_iff_class_eq (invertible_pullback _ (invertible_pullback _ p'.inv)) (invertible_pullback _ (invertible_pullback _ p'.inv))]
      have h0 := (Lvc.locallyIso_iff_class_eq (invertible_pullback _ p'.inv) (invertible_pullback _ p'.inv)).1 p'.nrm.2
      change pbc _ (pbc _ (cl p'.L p'.inv)) = pbc _ (pbc _ (cl p'.L p'.inv))
      have o1 := congrArg Hom.m (hol (D.a : D.O))
      have o2 := congrArg Hom.m (hol (star (D.a : D.O)))
      simp only [Hom.comp_m] at o1 o2
      rw [picPullback_comp, picPullback_comp, o1, o2, ← picPullback_comp, ← picPullback_comp]; exact congrArg _ h0
  exact ((rc Ω D.g p.X D.O p.i).2.2.2.2 (D.a : D.O) D.t₀ D.a.2 D.odd D.a_tr).1 _ _ (invertible_pullback _ p'.inv) p.inv
    hsc hnrm p.nrm

end SG.HeckeRelationCalculus

end
end
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG.Lvc
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Lvc
export _root_.UnitaryShimuraModels.Lvc (W app_inj app_surj exists_A exists_inv exists_u lIso_pb_iff_pbc_cl_eq app_orderActionOnPoints isOrderLinearHom_iff)
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {i : Lev D}
def Mid (i : Lev D) (p p' : InfiniteLevelPoint D s) (α : Hom p.X p'.X) : Prop :=
  IsIso (Hom.m α) ∧ IsOrderLinearHom p.i p'.i α ∧ pbc (Hom.m α) (i.t • cl p'.L p'.inv) = i.t • cl p.L p.inv ∧
    (∀ j, Hom.app α _ (p.μ.η ((i.n : ℚ)⁻¹ • D.e j)) = p'.μ.η ((i.n : ℚ)⁻¹ • D.e j)) ∧
    ∀ r, Hom.app α _ (p.μ.η (i.x r)) = p'.μ.η (i.x r)
theorem iso_iff_mid {p p' : InfiniteLevelPoint D s} {u u' : NaiveModuliObject i Ω} (h : IsImageAtLevel i p u) (h' : IsImageAtLevel i p' u') :
    u.Iso u' ↔ ∃ α, Mid i p p' α := by
  obtain ⟨θ, hθ, hl, hp, h1, h2⟩ := h
  obtain ⟨θ', hθ', hl', hp', h1', h2'⟩ := h'
  have hL : Inv u.u.pol := u.u.pol_isInvertible
  have hL' : Inv u'.u.pol := u'.u.pol_isInvertible
  replace hp := ((lIso_pb_iff_pbc_cl_eq hL (invertible_tensorPower p.inv _)).1 hp).trans (cl_tensorPower p.inv _ _)
  replace hp' := ((lIso_pb_iff_pbc_cl_eq hL' (invertible_tensorPower p'.inv _)).1 hp').trans (cl_tensorPower p'.inv _ _)
  rw [isOrderLinearHom_iff] at hl hl'
  simp only [RosatiCalculusLemmas.specMap_algebraMap_eq_id₂, Category.id_comp] at h1 h2 h1' h2'
  constructor
  · rintro ⟨φ, hφ, l, q, a1, a2⟩
    obtain ⟨ψ, hψ⟩ := exists_inv θ'
    rw [isOrderLinearHom_iff] at l
    replace q := (lIso_pb_iff_pbc_cl_eq hL' hL).1 q
    have e : Hom.m (Hom.comp ψ (Hom.comp φ θ)) ≫ Hom.m θ' = Hom.m θ ≫ Hom.m φ := by simp [hψ]
    refine ⟨Hom.comp ψ (Hom.comp φ θ), by simp only [Hom.comp_m, hψ]; infer_instance, isOrderLinearHom_iff.2 fun b => ?_, ?_,
      fun j => Subtype.ext ?_, fun j => Subtype.ext ?_⟩
    · rw [← cancel_mono (Hom.m θ'), Category.assoc, Category.assoc, hl', e, reassoc_of% e, reassoc_of% hl, l]
    · rw [← hp', picPullback_comp, e, ← picPullback_comp, q, hp]
    · rw [← cancel_mono (Hom.m θ'), Hom.app_val, Category.assoc, e, reassoc_of% h1, h1']
      exact a1 j
    · rw [← cancel_mono (Hom.m θ'), Hom.app_val, Category.assoc, e, reassoc_of% h2, a2, h2']
  · rintro ⟨α, hα, l, q, a1, a2⟩
    obtain ⟨ψ, hψ⟩ := exists_inv θ
    rw [isOrderLinearHom_iff] at l
    have e : Hom.m θ ≫ Hom.m (Hom.comp θ' (Hom.comp α ψ)) = Hom.m α ≫ Hom.m θ' := by simp [hψ]
    refine ⟨Hom.comp θ' (Hom.comp α ψ), by simp only [Hom.comp_m, hψ]; infer_instance, isOrderLinearHom_iff.2 fun b => ?_,
      (lIso_pb_iff_pbc_cl_eq hL' hL).2 ?_, fun j => ?_, fun j => ?_⟩
    · rw [← cancel_epi (Hom.m θ), ← reassoc_of% hl, e, reassoc_of% e, reassoc_of% l, hl']
    · rw [Hom.comp_m, Hom.comp_m, ← picPullback_comp, ← picPullback_comp, hp', q, ← hp, picPullback_comp, hψ, IsIso.inv_hom_id, picPullback_id]
    · rw [← h1, ← h1']
      refine (Category.assoc _ (Hom.m θ) _).trans ?_
      rw [e, ← a1, Hom.app_val, Category.assoc]
    · rw [← h2, ← h2', Category.assoc, e, ← a2, Hom.app_val, Category.assoc]
variable [IsAlgClosed Ω] [CharZero Ω]
theorem mid_rel {p p' : InfiniteLevelPoint D s} {α : Hom p.X p'.X} (h : Mid i p p' α) : ∃ a ∈ i.K, Rel a p p' := by
  obtain ⟨hα, l, q, a1, a2⟩ := h
  have q' : cl _ (invertible_tensorPower p.inv i.t) = cl _ (invertible_tensorPower (invertible_pullback (Hom.m α) p'.inv) i.t) := by
    rw [cl_tensorPower p.inv, cl_tensorPower (invertible_pullback _ p'.inv), cl_pullback₂ _ p'.inv, ← map_nsmul, q]
  obtain ⟨ε⟩ := cl_eq.1 q'
  obtain ⟨A, hA⟩ := exists_A D.Λ ((Hom.app α _).comp p.μ.η) p'.μ.η (fun b x => orderActionOnPoints p'.i b x)
    (fun y => (map_eq_zero_iff _ (app_inj α _)).trans (p.μ.ker y)) p'.μ.ker
    (fun b y => (congrArg (Hom.app α _) (p.μ.lin b y)).trans (app_orderActionOnPoints l b _)) p'.μ.lin
    (fun y => by
      obtain ⟨m, hm, hy⟩ := D.tors y
      obtain ⟨x, hx⟩ := app_surj α _ (p'.μ.η y)
      obtain ⟨z, rfl⟩ := p.μ.surj x m hm (app_inj α _ (by rw [map_nsmul, hx, eta_tors _ hy, map_zero]))
      exact ⟨z, hx⟩)
    (fun z => by
      obtain ⟨m, hm, hz⟩ := D.tors z
      exact p'.μ.surj _ m hm (by rw [← map_nsmul, AddMonoidHom.comp_apply, (p.μ.ker _).2 hz, map_zero]))
  simp only [AddMonoidHom.comp_apply] at hA
  obtain ⟨ζ, hζ, hw⟩ := p.μ.weil
  obtain ⟨ζ', hζ', hw'⟩ := p'.μ.weil
  obtain ⟨v, hv⟩ := exists_u ζ ζ' hζ hζ'
  obtain ⟨δ, d1, d2⟩ := D.G_full A v fun m y y' z z' hm hy hy' e e' => by
    rw [hA] at e e'
    have t1 : ∀ {y z}, m • y ∈ D.Λ → Hom.app α _ (p.μ.η z) = p'.μ.η y → m • p.μ.η z = 0 := fun hy e =>
      app_inj α _ (by rw [map_nsmul, e, eta_tors _ hy, map_zero])
    have t2 : ∀ {z}, m • p.μ.η z = 0 → m • z ∈ D.Λ := fun hz => by rwa [← map_nsmul, p.μ.ker] at hz
    have w := hw' m y y' hm hy hy'
    rw [← e, ← e', ← hv] at w
    have := (W.existsUnique_weilPairing_value p.inv hm (t1 hy e) (t1 hy' e')).unique (hw m z z' hm (t2 (t1 hy e)) (t2 (t1 hy' e')))
      (W.weilPairing_of_tensorPower_iso (invertible_pullback _ p'.inv) p.inv hm (t_pos i) ε (t1 hy e) (t1 hy' e') (W.pb α (t1 hy e) w))
    have := hζ (Units.ext this)
    rw [one_mul] at this
    exact this
  have fix : ∀ y, Hom.app α _ (p.μ.η y) = p'.μ.η y → δ • y - y ∈ D.Λ := fun y e =>
    (Submodule.Quotient.eq _).1 ((d2 y).trans ((hA y y).2 e))
  refine ⟨δ, ⟨d1, fun j => fix _ (a1 j), fun j => fix _ (a2 j)⟩, 1, i.t, i.t, α, one_pos, t_pos i, t_pos i, l, ?_,
    fun y => ?_⟩
  · rw [sameCl_iff_mum_cl_eq (invertible_tensorPower (invertible_pullback _ p'.inv) _) (invertible_tensorPower p.inv _), q']
  · rw [one_smul]; exact (hA _ _).1 (d2 y).symm
omit [IsAlgClosed Ω] [CharZero Ω] in
theorem exists_twist (p : InfiniteLevelPoint D s) {a : D.G} (ha : ∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ) :
    ∃ μ : Mark D p.X p.i p.L 1, ∀ y, μ.η y = p.μ.η (a • y) := by
  refine ⟨⟨p.μ.η.comp (DistribSMul.toAddMonoidHom D.V a), fun b y => ?_, fun y => (p.μ.ker _).trans (ha y),
    fun x n hn hx => ?_, ?_⟩, fun _ => rfl⟩
  · exact (congrArg p.μ.η (D.G_lin a b y)).trans (p.μ.lin b _)
  · obtain ⟨y, rfl⟩ := p.μ.surj x n hn hx
    exact ⟨a⁻¹ • y, congrArg p.μ.η (smul_inv_smul a y)⟩
  obtain ⟨ζ, hζ, hw⟩ := p.μ.weil
  obtain ⟨v, hv⟩ := sim_one ha
  have e : ∀ (m : ℕ) (y : D.V), m • a • y = a • m • y := fun m y =>
    (map_nsmul (DistribSMul.toAddMonoidHom D.V a) m y).symm
  refine ⟨ζ.comp (AddMonoidHom.toMultiplicative v.toAddMonoidHom), hζ.comp v.injective, fun m y y' hm hy hy' => ?_⟩
  have := hw m (a • y) (a • y') hm (by rwa [e, ha]) (by rwa [e, ha])
  rw [e, hv] at this
  exact this
theorem rel_mid (rc : RelCalc) {p p' : InfiniteLevelPoint D s} {a : D.G} (ha : a ∈ i.K) (h : Rel a p p') : ∃ α, Mid i p p' α := by
  obtain ⟨μ, hμ⟩ := exists_twist p ha.1
  obtain ⟨m, c, c', φ, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨θ, ⟨hθ, l, q⟩, e⟩ := (rc k D Ω s).2.2.2.1 { p with μ := μ } p'
    ⟨m, c, c', φ, h1, h2, h3, h4, h5, fun y => by rw [one_smul]; exact (congrArg (Hom.app φ _) (hμ y)).trans (h6 y)⟩
  have fix : ∀ y, a • y - y ∈ D.Λ → Hom.app θ _ (p.μ.η y) = p'.μ.η y := fun y hy =>
    (congrArg (Hom.app θ _) ((hμ y).trans (eta_eq p.μ hy)).symm).trans (e y)
  refine ⟨θ, hθ, l, ?_, fun j => fix _ (ha.2.1 j), fun j => fix _ (ha.2.2 j)⟩
  rw [map_nsmul]
  exact congrArg (i.t • ·) ((lIso_pb_iff_pbc_cl_eq p'.inv p.inv).1 q)
end SG.Lvc
open _root_.IwahoriModel.SG.Lvc in
open _root_.UnitaryShimuraModels.Lvc hiding Mid kernelEq_of_admissible exists_level_of_admissible den_one eta_eq eta_tors exists_twist mem_polarisationKernel_marking_iff₂ torsion_of_mem_polarisationKernel₂ iso_iff_mid kottwitzCondition_of_iso₃ admissible_of_level mid_rel nsmul_inv rel_mid sim_one t_pos in
theorem SG.levelStructureCalculus_of_relationCalculus (bc : UnitaryShimuraModels.AbelianSchemeBaseChangeExists) (rc : SG.RelCalc) : SG.LevelStructureCalculus := fun _ _ _ _ _ _ _ _ _ _ _ =>
  ⟨fun u => ⟨exists_levelImage_of_admissible bc u, fun ⟨_, h⟩ => admissible_of_levelImage h⟩, polarisationKernel_eq_torsion_of_admissible, fun _ _ _ _ h h' =>
    (iso_iff_mid h h').trans ⟨fun ⟨_, h⟩ => mid_rel h, fun ⟨_, ha, h⟩ => rel_mid rc ha h⟩⟩

end
end
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SG.HeckeRelationCalculus
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeRelationCalculus
export _root_.UnitaryShimuraModels.HeckeRelationCalculus (IsogCrit app_nsmul_hom hfac hom_ext_app ptDet sameCl_tensorPower_pullback_iff)
open AbS Cl

def SimConst : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [CharZero Ω] (s : 𝓞 k →+* Ω) (δ : D.G) (p p' : InfiniteLevelPoint D s) (m c c' : ℕ) (φ : Hom p.X p'.X) (q : ℚ),
  0 < m → 0 < c → 0 < c' → SameCl p.X (tp (pb (Hom.m φ) p'.L) c') (tp p.L c) →
  (∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p'.μ.η (m • y)) → D.Sim δ q → 0 < q → (c : ℚ) * q = m ^ 2 * c'

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  {s : 𝓞 k →+* Ω}

theorem smul_nsmul' (δ : D.G) (n : ℕ) (y : D.V) : δ • (n • y) = n • δ • y :=
  map_nsmul (DistribSMul.toAddMonoidHom D.V δ) n y

theorem rel_rescale (rig : Rigid) (ic : IsogCrit) (isog : IsogOf) (fac : Factor) (cc : ClCalc) (sc : SimConst)
    (δ : D.G) (p p' : InfiniteLevelPoint D s) (m : ℕ) (h : Rel δ p p') (hm : 0 < m) (hΛ : ∀ y ∈ D.Λ, m • δ⁻¹ • y ∈ D.Λ) :
    ∃ φ : Hom p.X p'.X, IsOrderLinearHom p.i p'.i φ ∧ HasQuasiInverse φ ∧ (∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p'.μ.η (m • y)) ∧
      ∀ (c : ℚ) (c₁ c₂ : ℕ), D.Sim δ c → 0 < c → 0 < c₂ → (c₁ : ℚ) * c = m ^ 2 * c₂ →
        SameCl p.X (tp (pb (Hom.m φ) p'.L) c₂) (tp p.L c₁) := by
  obtain ⟨m₀, c, c', φ₀, hm₀, hc, hc', hφ₀, hL, hη⟩ := h
  obtain ⟨φ, hφ, -⟩ := hfac isog fac (m • φ₀) m₀ hm₀ fun x hx => by
    obtain ⟨w, rfl⟩ := p.μ.surj x m₀ hm₀ hx
    rw [← map_nsmul, p.μ.ker] at hx
    rw [← smul_inv_smul δ w, app_nsmul_hom, hη, ← map_nsmul, p'.μ.ker, ← smul_nsmul']
    exact hΛ _ hx
  have e : ∀ {T : SmallScheme₄} (t : T ⟶ Sp Ω) (z : p.X.Pt t), m₀ • Hom.app φ t z = m • Hom.app φ₀ t z := fun t z => by
    rw [← map_nsmul, ← app_nsmul_id, ← Hom.comp_app, hφ, app_nsmul_hom]
  have hηφ : ∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p'.μ.η (m • y) := fun y => by
    rw [← div_nsmul m₀ hm₀ y, smul_nsmul', map_nsmul, map_nsmul, e, hη, div_nsmul m₀ hm₀ y, map_nsmul]
  refine ⟨φ, fun b => ptDet rig _ _ fun x n hn hx => ?_, ?_, hηφ, ?_⟩
  · obtain ⟨y, rfl⟩ := p.μ.surj x n hn hx
    rw [← smul_inv_smul δ y]
    have l1 := p.μ.lin b (δ • δ⁻¹ • y)
    have l2 := p'.μ.lin b (m • δ⁻¹ • y)
    simp only [orderActionOnPoints] at l1 l2
    rw [Hom.comp_app, Hom.comp_app, ← l1, ← D.G_lin, hηφ, hηφ, ← l2, smul_comm]
  · obtain ⟨ψ₀, h1, -⟩ := exists_quasiInverse_of_marking_relation ic isog fac hm₀ hc hL hη
    refine ⟨m₀ • ψ₀, m * c, Nat.mul_pos hm hc, hom_ext_app fun t z => ?_⟩
    rw [Hom.comp_app, app_nsmul_hom, ← map_nsmul, e, map_nsmul, ← Hom.comp_app, h1, app_nsmul_id,
      app_nsmul_id, mul_smul]
  · intro q c₁ c₂ hsim hq hc₂ hc1
    have hsc := sc k D Ω s δ p p' m₀ c c' φ₀ q hm₀ hc hc' hL hη hsim hq
    have hnat : c₂ * m * m * c = m₀ * m₀ * c' * c₁ := by
      have : ((c₂ * m * m * c : ℕ) : ℚ) = ((m₀ * m₀ * c' * c₁ : ℕ) : ℚ) := by
        push_cast
        apply mul_right_cancel₀ hq.ne'
        linear_combination ((c₂ : ℚ) * m * m) * hsc - ((m₀ : ℚ) * m₀ * c') * hc1
      exact_mod_cast this
    rw [sameCl_tensorPower_pullback_iff _ p'.inv p.inv] at hL
    have key : ∀ (T : SmallScheme₄) (t : T ⟶ Sp Ω) (x y : p.X.Pt t), (m₀ * m₀) • bil (cl p'.L p'.inv) (Hom.app φ t x)
        (Hom.app φ t y) = (m * m) • bil (cl p'.L p'.inv) (Hom.app φ₀ t x) (Hom.app φ₀ t y) := by
      intro T t x y
      rw [mul_smul, ← bil_nsmul_right, ← bil_nsmul_left, e, e, bil_nsmul_left, bil_nsmul_right, ← mul_smul]
    have hN : 0 < m₀ * m₀ * c' := by positivity
    refine ((cc Ω D.g D.g p.X p.X).2.2.2.1 _ _ _ (invertible_tensorPower (invertible_pullback _ p'.inv) c₂) (invertible_tensorPower p.inv c₁) hN).1 ?_
    rw [sameCl_iff (invertible_tensorPower (invertible_tensorPower (invertible_pullback _ p'.inv) c₂) _) (invertible_tensorPower (invertible_tensorPower p.inv c₁) _)]
    intro T t x y
    rw [cl_tensorPower (invertible_tensorPower (invertible_pullback _ p'.inv) c₂), cl_tensorPower (invertible_pullback _ p'.inv), cl_tensorPower (invertible_tensorPower p.inv c₁), cl_tensorPower p.inv,
      cl_pullback₂ _ p'.inv]
    simp only [bil_nsmul, bil_picPullback_eq_bil_app, smul_smul]
    rw [show m₀ * m₀ * c' * c₂ = (c' * c₂) * (m₀ * m₀) by ring, mul_smul, key, smul_smul,
      show c' * c₂ * (m * m) = (c₂ * m * m) * c' by ring, mul_smul, hL, smul_smul, hnat]

end SG.HeckeRelationCalculus

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SG.HeckeRelationCalculus
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeRelationCalculus
export _root_.UnitaryShimuraModels.HeckeRelationCalculus (specMap_algebraMap_self₄)
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  {s : 𝓞 k →+* Ω}

theorem aut_id (rc : RosatiCalculus) (i : Lev D) (a : D.G) (haK : a ∈ i.K) (p : InfiniteLevelPoint D s) (θ : Hom p.X p.X)
    (hiso : IsIso (Hom.m θ)) (hli : LocallyIsomorphicOnBase p.X (pb (Hom.m θ) p.L) p.L)
    (hθ : ∀ y, Hom.app θ _ (p.μ.η y) = p.μ.η (a⁻¹ • y)) : Hom.m θ = 𝟙 _ := by
  obtain ⟨u, θ₀, hiso₀, -, hli₀, hP₀, -⟩ := exists_levelImage_of_rosatiCalculus rc k D Ω s i p
  haveI := hiso₀
  obtain ⟨θ₀', hθ₀'⟩ := Lvc.exists_inv θ₀
  let Θ : Hom u.X u.X := Hom.comp θ₀ (Hom.comp θ θ₀')
  have hΘ : Hom.m Θ = inv (Hom.m θ₀) ≫ Hom.m θ ≫ Hom.m θ₀ := by
    simp only [Θ, Hom.comp_m, hθ₀', Category.assoc]
  have hΘi : IsIso (Hom.m Θ) := by rw [hΘ]; infer_instance
  have he : Hom.m Θ ≫ u.u.f = u.u.f := Hom.over Θ
  have key := PolarisedAbelianScheme.iso_hom_eq_id_of_three_le i.hn
    (Nat.cast_ne_zero.2 (by have := i.hn; omega)).isUnit u.u (@asIso _ _ _ _ (Hom.m Θ) hΘi) he
    (fun {T} t x y => congrArg Subtype.val (Θ.2 t x y)) ?_ ?_
  · have k2 : (Hom.m θ₀' ≫ Hom.m θ) ≫ Hom.m θ₀ = 𝟙 _ := key
    calc Hom.m θ = Hom.m θ₀ ≫ ((Hom.m θ₀' ≫ Hom.m θ) ≫ Hom.m θ₀) ≫ Hom.m θ₀' := by
          rw [hθ₀']; simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id, IsIso.hom_inv_id_assoc]
      _ = 𝟙 _ := by rw [k2, Category.id_comp, hθ₀', IsIso.hom_inv_id]
  · intro j
    have h1 : (u.u.P j).1 = (p.μ.η ((i.n : ℚ)⁻¹ • D.e j)).1 ≫ Hom.m θ₀ := by
      rw [hP₀ j, specMap_algebraMap_self₄, Category.id_comp]
    rw [asIso_hom, h1]
    show ((p.μ.η ((i.n : ℚ)⁻¹ • D.e j)).1 ≫ Hom.m θ₀) ≫ (Hom.m θ₀' ≫ Hom.m θ) ≫ Hom.m θ₀ = _
    rw [hθ₀']
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    rw [← Category.assoc]
    congr 1
    exact (congrArg Subtype.val (hθ _)).trans (congrArg Subtype.val (Lvc.eta_eq p.μ ((i.K.inv_mem haK).2.1 j)))
  · intro q
    refine ⟨⊤, trivial, ?_⟩
    have polarization_condition := u.u.pol_isInvertible
    have c1 := (Lvc.locallyIso_iff_class_eq (invertible_pullback _ polarization_condition) (invertible_tensorPower p.inv i.t)).1 hli₀
    have c2 := (Lvc.locallyIso_iff_class_eq (invertible_pullback _ p.inv) p.inv).1 hli
    rw [cl_tensorPower p.inv] at c1
    obtain ⟨I⟩ := (cl_eq (h := invertible_pullback (Hom.m Θ) polarization_condition) (h' := polarization_condition)).1 (by
      show pbc ((Hom.m θ₀' ≫ Hom.m θ) ≫ Hom.m θ₀) (cl u.u.pol polarization_condition) = cl u.u.pol polarization_condition
      have c1' : pbc (Hom.m θ₀) (cl u.u.pol polarization_condition) = i.t • cl p.L p.inv := c1
      have c2' : pbc (Hom.m θ) (cl p.L p.inv) = cl p.L p.inv := c2
      rw [← picPullback_comp, ← picPullback_comp, c1', map_nsmul, c2', ← c1', picPullback_comp, hθ₀', IsIso.inv_hom_id, picPullback_id]
      rfl)
    exact ⟨(Scheme.Modules.pullback _).mapIso I⟩

end SG.HeckeRelationCalculus

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SG.HeckeRelationIntegrality
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeRelationIntegrality
open AbS Cl HeckeRelationCalculus Lvc

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  {s : 𝓞 k →+* Ω}

theorem smul_rat (δ : D.G) (r : ℚ) (y : D.V) : δ • (r • y) = r • δ • y :=
  map_rat_smul (DistribSMul.toAddMonoidHom D.V δ) r y

theorem smul_nat (δ : D.G) (n : ℕ) (y : D.V) : δ • (n • y) = n • δ • y :=
  map_nsmul (DistribSMul.toAddMonoidHom D.V δ) n y

theorem pair_eq {δ : D.G} {q : ℚ} (hq : q ≠ 0) {u : RatModInt ≃+ RatModInt}
    (hu : ∀ y y', D.ψ (δ • y) (δ • y') = u (D.ψ (q • y) y')) (n m : ℕ) (w b : D.V) :
    D.ψ (((m : ℚ) ^ 2 / q) • w) (n • b) = u (D.ψ ((1 * n) • m • δ⁻¹ • w) (m • δ⁻¹ • b)) := by
  have h := hu ((q⁻¹ * (m : ℚ) ^ 2) • δ⁻¹ • w) (n • δ⁻¹ • b)
  rw [smul_rat, smul_nat, smul_inv_smul, smul_inv_smul, smul_smul, ← mul_assoc, mul_inv_cancel₀ hq, one_mul,
    show q⁻¹ * (m : ℚ) ^ 2 = (m : ℚ) ^ 2 / q by ring] at h
  rw [h]
  congr 1
  have e : ((m : ℚ) ^ 2) • δ⁻¹ • w = (m ^ 2) • δ⁻¹ • w := by
    rw [← Nat.cast_smul_eq_nsmul ℚ]; push_cast; rfl
  rw [e]
  simp only [map_nsmul, AddMonoidHom.nsmul_apply, smul_smul]
  congr 1
  ring

theorem mem_polarisationKernel_pullback_iff {δ : D.G} {p p' : InfiniteLevelPoint D s} {m : ℕ} {φ : Hom p.X p'.X} {q : ℚ} (hq : 0 < q)
    (hη : ∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p'.μ.η (m • y)) (hsim : D.Sim δ q) (w : D.V) :
    MemPolarisationKernel p.X (pb (Hom.m φ) p'.L) (p.μ.η w) ↔ ((m : ℚ) ^ 2 / q) • w ∈ D.Λ := by
  obtain ⟨u, hu⟩ := hsim
  obtain ⟨n, hn, hnw⟩ := D.tors w
  obtain ⟨ζ, hζ, hw⟩ := p'.μ.weil
  have ht : ∀ b, n • b ∈ D.Λ → n • p.μ.η b = 0 := fun b hb => by rw [← map_nsmul, p.μ.ker]; exact hb
  have hx := ht w hnw
  have hφ : ∀ b, Hom.app φ _ (p.μ.η b) = p'.μ.η (m • δ⁻¹ • b) := fun b => by rw [← hη, smul_inv_smul]
  have tors' : ∀ b, n • b ∈ D.Λ → n • (m • δ⁻¹ • b) ∈ D.Λ := fun b hb => by
    rw [← p'.μ.ker, map_nsmul, ← hφ, ← map_nsmul, ht b hb, map_zero]
  have key : ∀ b, n • b ∈ D.Λ → (W p.X (pb (Hom.m φ) p'.L) n (p.μ.η w) (p.μ.η b) 1 ↔
      D.ψ (((m : ℚ) ^ 2 / q) • w) (n • b) = 0) := fun b hb => by
    have h1 : W p'.X p'.L n (Hom.app φ _ (p.μ.η w)) (Hom.app φ _ (p.μ.η b))
        (ζ (Multiplicative.ofAdd (D.ψ ((1 * n) • m • δ⁻¹ • w) (m • δ⁻¹ • b))) : Ωˣ) := by
      rw [hφ, hφ]; exact hw n _ _ hn (tors' w hnw) (tors' b hb)
    have h2 := W.pb φ hx h1
    have uq := W.existsUnique_weilPairing_value (invertible_pullback (Hom.m φ) p'.inv) hn hx (ht b hb)
    rw [pair_eq hq.ne' hu, map_eq_zero_iff u u.injective]
    constructor
    · intro h
      have h3 := uq.unique h h2
      have h4 : ζ (Multiplicative.ofAdd (D.ψ ((1 * n) • m • δ⁻¹ • w) (m • δ⁻¹ • b))) = 1 :=
        Units.val_eq_one.1 h3.symm
      have h5 := hζ (h4.trans (map_one ζ).symm)
      exact Multiplicative.ofAdd.injective h5
    · intro h
      rw [h] at h2
      simpa using h2
  rw [mem_polarisationKernel_iff_weilPairing (invertible_pullback (Hom.m φ) p'.inv) hn hx, D.perf]
  constructor
  · intro H z hz
    have hb : n • ((n : ℚ)⁻¹ • z) ∈ D.Λ := by rw [_root_.IwahoriModel.SG.HeckeRelationCalculus.div_nsmul n hn]; exact hz
    have := (key _ hb).1 (H _ (ht _ hb))
    rwa [_root_.IwahoriModel.SG.HeckeRelationCalculus.div_nsmul n hn] at this
  · intro H x' hx'
    obtain ⟨b, rfl⟩ := p.μ.surj x' n hn hx'
    have hb : n • b ∈ D.Λ := by rw [← p.μ.ker, map_nsmul]; exact hx'
    exact (key b hb).2 (H _ hb)

end SG.HeckeRelationIntegrality
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS bcEx_holds clCalc_of_bcEx RatModInt)
open _root_.IwahoriModel.SG.HeckeRelationIntegrality
open _root_.UnitaryShimuraModels.HeckeRelationIntegrality hiding inK_pullback_iff pair_eq smul_nat smul_rat
open _root_.IwahoriModel.SG.HeckeRelationCalculus
open _root_.UnitaryShimuraModels.HeckeRelationCalculus hiding SimConst div_hom div_nsmul dvd_of_tors eq_of_principal oLinear_quasiInverse exists_quasiInverse_of_marking rel_inv rel_one_iso rel_refl rel_rescale rel_trans smul_nsmul'
open _root_.IwahoriModel.SG.Lvc
open _root_.UnitaryShimuraModels.Lvc hiding kernelEq_of_admissible exists_level_of_admissible den_one eta_eq eta_tors mem_polarisationKernel_marking_iff₂ torsion_of_mem_polarisationKernel₂ kottwitzCondition_of_iso₃ admissible_of_level nsmul_inv sim_one t_pos
open AbS Cl

theorem similitudeConstant_holds : HeckeRelationCalculus.SimConst := by
  intro k _ _ D Ω _ _ _ s δ p p' m c c' φ q hm hc hc' hL hη hsim hq
  have cc := clCalc_of_bcEx bcEx_holds Ω D.g D.g p.X p.X
  have hc0 : (0 : ℚ) < c := by exact_mod_cast hc
  have hc'0 : (0 : ℚ) < c' := by exact_mod_cast hc'
  have hm0 : (0 : ℚ) < m := by exact_mod_cast hm
  have hR : 0 < (m : ℚ) ^ 2 / q * c' := by positivity
  have step : ∀ w : D.V, (((m : ℚ) ^ 2 / q * c') • w ∈ D.Λ ↔ c • w ∈ D.Λ) := fun w => by
    have a1 := cc.2.2.2.2.2.2.1 _ _ (invertible_tensorPower (invertible_pullback (Hom.m φ) p'.inv) c') (invertible_tensorPower p.inv c) hL Ω (p.μ.η w)
    have a2 := cc.2.2.2.2.2.2.2.1 _ c' (invertible_pullback (Hom.m φ) p'.inv) Ω (p.μ.η w)
    have a3 := cc.2.2.2.2.2.2.2.1 _ c p.inv Ω (p.μ.η w)
    rw [a2, a3, ← map_nsmul, ← map_nsmul, mem_polarisationKernel_pullback_iff hq hη hsim, p.ker, one_smul, p.μ.ker] at a1
    rwa [mul_smul, Nat.cast_smul_eq_nsmul]
  have fin : (m : ℚ) ^ 2 / q * c' = c := by
    generalize (m : ℚ) ^ 2 / q * c' = R at hR step
    let j : Fin (2 * D.g) := ⟨0, by have := D.g_pos; omega⟩
    have h1 : (R / c) • D.e j ∈ D.Λ := by
      have := (step ((c : ℚ)⁻¹ • D.e j)).2 (by rw [div_nsmul c hc]; exact D.e_mem j)
      rwa [smul_smul] at this
    have h2 : (R / c)⁻¹ • D.e j ∈ D.Λ := by
      have := (step (R⁻¹ • D.e j)).1 (by rw [smul_inv_smul₀ hR.ne']; exact D.e_mem j)
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, ← div_eq_mul_inv, ← inv_div] at this
    have hs : 0 < R / c := by positivity
    have d1 := den_one _ j h1
    have d2 := den_one _ j h2
    rw [Rat.den_inv_of_ne_zero hs.ne'] at d2
    have d3 := Rat.num_pos.2 hs
    have : R / c = 1 := Rat.ext (by rw [Rat.num_one]; omega) d1
    rwa [div_eq_one_iff_eq hc0.ne'] at this
  rw [← fin]
  field_simp
end SG

end
end
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SG.HeckeRelationCalculus
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeRelationCalculus
export _root_.UnitaryShimuraModels.HeckeRelationCalculus (IsogCrit)
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  {s : 𝓞 k →+* Ω}

theorem rel_K (rig : Rigid) (ic : IsogCrit) (isog : IsogOf) (fac : Factor) (cc : ClCalc) (rc : RosatiCalculus)
    (i : Lev D) (a : D.G) (p : InfiniteLevelPoint D s) (haK : a ∈ i.K) (h : Rel a p p) : a = 1 := by
  obtain ⟨μ, hμ⟩ := Lvc.exists_twist p haK.1
  let p₁ : InfiniteLevelPoint D s := { p with μ := μ }
  have h1 : Rel 1 p₁ p := by
    obtain ⟨m, c, c', φ, hm, hc, hc', hφ, hL, hη⟩ := h
    exact ⟨m, c, c', φ, hm, hc, hc', hφ, hL, fun y => by
      show Hom.app φ _ (μ.η (1 • y)) = _
      rw [one_smul, hμ]; exact hη y⟩
  obtain ⟨θ, ⟨hiso, -, hli⟩, hθ⟩ := rel_one_iso rig ic isog fac cc rc h1
  have hθ' : ∀ y, Hom.app θ _ (p.μ.η y) = p.μ.η (a⁻¹ • y) := fun y => by
    have := hθ (a⁻¹ • y)
    rwa [show p₁.μ.η (a⁻¹ • y) = p.μ.η (a • a⁻¹ • y) from hμ _, smul_inv_smul] at this
  have hid := aut_id rc i a haK p θ hiso hli hθ'
  refine D.G_faith a fun y => ?_
  rw [← p.μ.ker, map_sub, sub_eq_zero]
  have e := hθ y
  rw [show p₁.μ.η y = p.μ.η (a • y) from hμ _] at e
  rw [← e]
  exact (Subtype.ext (by rw [Hom.app_val, hid, Category.comp_id]) : Hom.app θ _ (p.μ.η (a • y)) = _).symm

end SG.HeckeRelationCalculus
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS ClCalc Factor isogCrit_holds IsogOf Rigid RosatiCalculus)
open _root_.IwahoriModel.SG.HeckeRelationCalculus
open _root_.UnitaryShimuraModels.HeckeRelationCalculus hiding SimConst aut_id div_hom div_nsmul dvd_of_tors eq_of_principal oLinear_quasiInverse exists_quasiInverse_of_marking rel_K rel_inv rel_one_iso rel_refl rel_rescale rel_trans smul_nsmul'
theorem RelCalc_of (rig : Rigid) (isog : IsogOf) (fac : Factor) (cc : ClCalc) (rc : RosatiCalculus) (ic : IsogCrit) :
    RelCalc := by
  intro k _ _ D Ω _ _ _ s
  exact ⟨rel_refl, fun δ δ' p p' p'' h1 h2 => rel_trans h1 h2, fun δ p p' h => rel_inv rig ic isog fac h,
    fun p p' h => rel_one_iso rig ic isog fac cc rc h,
    fun δ p p' m h hm hΛ => rel_rescale rig ic isog fac cc similitudeConstant_holds δ p p' m h hm hΛ,
    fun i a p ha h => rel_K rig ic isog fac cc rc i a p ha h⟩
theorem relationCalculus_of_rosatiCalculus (rig : Rigid) (isog : IsogOf) (fac : Factor) (cc : ClCalc) (rc : RosatiCalculus) : RelCalc :=
  RelCalc_of rig isog fac cc rc isogCrit_holds
end SG

end
end
end IwahoriModel
end
end
