import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.SeparationClauses
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
section

open scoped TensorProduct Matrix Classical
open Matrix PadicHodge PadicHodge.G PadicHodge.W PhiModuleTheory.G.SymmetricPowerMatrixProperties

noncomputable section
namespace DeRhamReciprocity.N.InducedRepProperties
namespace SymPowerAdmissibleBasis
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

section
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R (Qp p)] [Algebra R B]

theorem adm_sym (σ : Γ p → B →ₐ[R] B) {H : Subgroup (Γ p)} {k : ℕ} {ρ : LRep p 2} {τ : LRep p (k + 1)}
    (e : ∀ g ∈ H, (τ g).val = DeRhamReciprocity.F.symMat k (ρ g).val) (h : Adm σ H ρ) : Adm σ H τ := by
  obtain ⟨W, hW⟩ := h
  refine ⟨symPowerGL k W, fun g hg => ?_⟩
  have m1 := symMat_map (algebraMap (Qp p) (Qp p ⊗[R] B)) k (ρ g).val
  have m2 := symMat_map ((algClosureTensorMap (σ g) : Qp p ⊗[R] B →ₐ[Qp p] Qp p ⊗[R] B) : Qp p ⊗[R] B →+* Qp p ⊗[R] B) k W.val
  simp only [RingHom.coe_coe] at m2
  have := hW g hg
  simp only [act] at this ⊢
  rw [e g hg, symPowerGL_val, ← m1, ← m2, ← symMat_mul, this]
end

theorem hodgeTateBasis_symPower {H : Subgroup (Γ p)} {k : ℕ} {ρ : LRep p 2} {τ : LRep p (k + 1)} {δ : Γ p} {a : Fin 2 → ℤ}
    (ho : IsOpen (H : Set (Γ p))) (e : ∀ g ∈ H, (τ g).val = DeRhamReciprocity.F.symMat k (ρ g).val) (h : HasWeightEigenbasis₂ ρ δ a) :
    HasWeightEigenbasis₂ τ δ fun j : Fin (k + 1) => ((k : ℤ) - (j : ℕ)) * a 0 + ((j : ℕ) : ℤ) * a 1 := by
  obtain ⟨U, A, hU, h⟩ := h
  refine ⟨H ⊓ U, symPowerGL k A, ho.inter hU, fun g hg => ?_⟩
  have hd : (diagonal fun j : Fin (k + 1) => eC g ^ (((k : ℤ) - (j : ℕ)) * a 0 + ((j : ℕ) : ℤ) * a 1)) =
      DeRhamReciprocity.F.symMat k (diagonal fun l => eC g ^ a l) := by
    rw [show (diagonal fun l => eC g ^ a l) = diagonal ![eC g ^ a 0, eC g ^ a 1] from
      congrArg diagonal (funext fun l => by fin_cases l <;> rfl), symMat_diag]
    congr 1; funext j
    have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.2
    rw [zpow_add₀ (cyclotomicCharacter_padicComplex_ne_zero g), mul_comm _ (a 0), mul_comm _ (a 1), _root_.zpow_mul, _root_.zpow_mul,
      show (k : ℤ) - (j : ℕ) = ((k - (j : ℕ) : ℕ) : ℤ) by omega, zpow_natCast, zpow_natCast]
  rw [e g hg.1, symPowerGL_val, hd, ← symMat_map, ← symMat_map, ← symMat_mul, ← symMat_mul, h g hg.2]

theorem hodgeTateBasis_perm {ρ : LRep p n} {δ : Γ p} {a : Fin n → ℤ} (σ : Equiv.Perm (Fin n)) (h : HasWeightEigenbasis₂ ρ δ a) :
    HasWeightEigenbasis₂ ρ δ (a ∘ σ) := by
  obtain ⟨U, A, hU, h⟩ := h
  refine ⟨U, ⟨A.val.submatrix id σ, (A⁻¹).val.submatrix σ id, ?_, ?_⟩, hU, fun g hg => ?_⟩
  · rw [submatrix_mul_equiv, A.mul_inv, submatrix_id_id]
  · rw [show (A⁻¹).val.submatrix σ id * A.val.submatrix id σ = ((A⁻¹).val * A.val).submatrix σ σ from
      submatrix_mul_equiv _ _ _ (Equiv.refl _) _, A.inv_mul, submatrix_one_equiv]
  · simp only
    have e1 : (diagonal fun l => eC g ^ (a ∘ σ) l) = (diagonal fun l => eC g ^ a l).submatrix σ σ :=
      (submatrix_diagonal_equiv (fun l => eC g ^ a l) σ).symm
    have e2 : (ρ g).val.map (cI δ) * (A.val.map (σC g)).submatrix id σ =
        ((ρ g).val.map (cI δ) * A.val.map (σC g)).submatrix id σ := by
      simpa using submatrix_mul_equiv ((ρ g).val.map (cI δ)) (A.val.map (σC g)) id (Equiv.refl _) σ
    rw [← submatrix_map, e1, e2, submatrix_mul_equiv, h g hg]

theorem pair_cases {x y u v : ℤ} (h : ({u, v} : Multiset ℤ) = {x, y}) : (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.cons_eq_cons] at h
  rcases h with ⟨rfl, h⟩ | ⟨-, cs, h1, h2⟩
  · exact Or.inl ⟨rfl, Multiset.singleton_inj.1 h⟩
  · rw [Multiset.singleton_eq_cons_iff] at h1 h2
    exact Or.inr ⟨h2.1.symm, h1.1⟩

theorem map_fin2 (a : Fin 2 → ℤ) : Finset.univ.val.map a = ({a 0, a 1} : Multiset ℤ) := by
  simp [Fin.univ_val_map]; rfl

theorem map_univ_eq_symPowerWeights (k : ℕ) (a0 a1 : ℤ) : Finset.univ.val.map (fun j : Fin (k + 1) =>
    ((k : ℤ) - (j : ℕ)) * a0 + ((j : ℕ) : ℤ) * a1) = DeRhamReciprocity.F.symPowerWeights k a0 a1 := by
  have hr : Finset.range (k + 1) = (Finset.univ : Finset (Fin (k + 1))).map Fin.valEmbedding := by ext i; simp
  rw [DeRhamReciprocity.F.symPowerWeights, ← Finset.range_val, hr, Finset.map_val, Multiset.map_map]; rfl

end SymPowerAdmissibleBasis
end DeRhamReciprocity.N.InducedRepProperties
end
end
section

open scoped TensorProduct Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge PadicHodge.W PhiModuleTheory.G.SymmetricPowerMatrixProperties

noncomputable section
namespace DeRhamReciprocity.N.InducedRepProperties
namespace SymPowerLocalRep
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem isRep_mono {H H' : Subgroup G} {ρ : Rep n (Ol p)} (le : H' ≤ H) (h : IsRep H ρ) : IsRep H' ρ :=
  ⟨fun a ha b hb => h.1 a (le ha) b (le hb), h.2.mono fun _ hx => le hx⟩

theorem gen_sym {k : ℕ} {Y : Rep 2 (Ol p)} {S : Rep (k + 1) (Ol p)} {g : G}
    (e : (S g).val = DeRhamReciprocity.F.symMat k (Y g).val) : (gen S g).val = DeRhamReciprocity.F.symMat k (gen Y g).val := by
  simp only [gen, Matrix.GeneralLinearGroup.map]
  change (S g).val.map _ = DeRhamReciprocity.F.symMat k ((Y g).val.map _)
  rw [e, symMat_map]

theorem isRepL_loc {k : Fld} {P : Ideal Zb} {j : Qb →+* Ql p} {M : Fld} (hj : Ind j P)
    (fd : FiniteDimensional ℚ k) (le : M ≤ k) {ρ : Rep n (Ol p)} (h : IsRep (Gal M) ρ) :
    IsRepL (localGaloisComap j k P) (localPullbackRep j ρ) :=
  ((trans p).rep n P j k ρ hj fd).1 (isRep_mono (fun _ hx =>
    IntermediateField.fixingSubgroup_antitone le hx.2) h)

theorem loc_sym {k : ℕ} {a b : ℤ} {H : Subgroup (Γ p)} {ρ : LRep p 2} {τ : LRep p (k + 1)}
    (hτ : IsRepL H τ) (e : ∀ g ∈ H, (τ g).val = DeRhamReciprocity.F.symMat k (ρ g).val) (hd : DeR H ρ)
    (hw : HasHT H ρ 1 {a, b}) : DeR H τ ∧ HasHT H τ 1 (DeRhamReciprocity.F.symPowerWeights k a b) := by
  refine ⟨⟨hτ, SymPowerAdmissibleBasis.adm_sym _ e hd.2⟩, ?_⟩
  obtain ⟨c, hc, hb⟩ := exists_hodgeTateBasis_of_isHodgeTateLocal ((local_admissibility_laws p).hodgeTateOfDeRham _ _ _ hd) hw
  rw [SymPowerAdmissibleBasis.map_fin2] at hc
  obtain ⟨d, hd0, hd1, hdb⟩ : ∃ d : Fin 2 → ℤ, d 0 = a ∧ d 1 = b ∧ HasWeightEigenbasis₂ ρ 1 d := by
    rcases SymPowerAdmissibleBasis.pair_cases hc with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨c, h0, h1, hb⟩
    · exact ⟨c ∘ Equiv.swap 0 1, by simpa using h1, by simpa using h0, SymPowerAdmissibleBasis.hodgeTateBasis_perm _ hb⟩
  have := (SymPowerAdmissibleBasis.hodgeTateBasis_symPower hτ.1 e hdb).has hτ
  rwa [SymPowerAdmissibleBasis.map_univ_eq_symPowerWeights, hd0, hd1] at this

end SymPowerLocalRep

theorem symPowerRepExists_holds : SymPowerRepExists := fun _ p _ M _ k Y hY => by
  refine ⟨fun g => symPowerGL k (Y g), fun g _ => rfl, fun a ha b hb => Units.ext ?_, ?_⟩
  · rw [symPowerGL_val, hY.1 a ha b hb, Units.val_mul, symMat_mul, Units.val_mul, symPowerGL_val, symPowerGL_val]
  · have e : (fun g => (gen (fun g => symPowerGL k (Y g)) g).val) = fun g => DeRhamReciprocity.F.symMat k (gen Y g).val :=
      funext fun g => SymPowerLocalRep.gen_sym (symPowerGL_val k (Y g))
    rw [e]
    exact (symMat_cont k).comp_continuousOn hY.2

theorem symPowerRepWeights_holds : SymPowerRepWeights := fun _ p _ M _ k a b Y hY S hS hSr hW _ P hP hpP => by
  obtain ⟨⟨k', hk', fd, hc⟩, hd⟩ := hW P hP hpP
  have e : ∀ (j : Qb →+* Ql p) (k : Fld), M ≤ k → ∀ g ∈ localGaloisComap j k P,
      (localPullbackRep j S g).val = DeRhamReciprocity.F.symMat _ (localPullbackRep j Y g).val := fun j k le g hg =>
    SymPowerLocalRep.gen_sym (hS _ (IntermediateField.fixingSubgroup_antitone le hg.2))
  refine ⟨⟨k', hk', fd, cris_mk hc.1.at fun j hj =>
    ⟨SymPowerLocalRep.isRepL_loc hj fd hk' hSr, SymPowerAdmissibleBasis.adm_sym _ (e j k' hk') (hc.2 j hj).2⟩⟩,
    dR_of_forall_deR_hasHT hd.1.at fun j hj => SymPowerLocalRep.loc_sym (SymPowerLocalRep.isRepL_loc hj hd.1.1 le_rfl hSr) (e j M le_rfl)
      (hd.2 j hj).1 (hd.2 j hj).2⟩

end DeRhamReciprocity.N.InducedRepProperties
end
end
section

open scoped TensorProduct Matrix Classical
open Matrix PadicHodge PadicHodge.G PadicHodge.W

noncomputable section
namespace DeRhamReciprocity.N.InducedRepProperties
namespace TwistEigenbasis
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem map_smul_hom {T T' : Type} [CommRing T] [CommRing T'] (f : T →+* T') (c : T) (X : Matrix (Fin n) (Fin n) T) :
    (c • X).map f = f c • X.map f := by ext; simp

theorem unit00 {T : Type} [CommRing T] (w : GL (Fin 1) T) : IsUnit (w.val 0 0) := by
  have h := congrFun (congrFun w.mul_inv 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at h
  exact ⟨⟨_, _, h, by rw [mul_comm]; exact h⟩, rfl⟩

def smulGL {T : Type} [CommRing T] (c : Tˣ) (W : GL (Fin n) T) : GL (Fin n) T :=
  ⟨(c : T) • W.val, ((c⁻¹ : Tˣ) : T) • (W⁻¹).val, by rw [smul_mul_smul_comm, W.mul_inv, c.mul_inv, one_smul],
    by rw [smul_mul_smul_comm, W.inv_mul, c.inv_mul, one_smul]⟩

theorem smulGL_val {T : Type} [CommRing T] (c : Tˣ) (W : GL (Fin n) T) : (smulGL c W).val = (c : T) • W.val := rfl

section
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R (Qp p)] [Algebra R B]

theorem adm_tw (σ : Γ p → B →ₐ[R] B) {H : Subgroup (Γ p)} {ρ τ : LRep p n} {χ : LRep p 1}
    (e : ∀ g ∈ H, (τ g).val = (χ g).val 0 0 • (ρ g).val) (h : Adm σ H ρ) (hχ : Adm σ H χ) : Adm σ H τ := by
  obtain ⟨W, hW⟩ := h
  obtain ⟨w, hw⟩ := hχ
  refine ⟨smulGL (unit00 w).unit W, fun g hg => ?_⟩
  have h1 := congrFun (congrFun (hw g hg) 0) 0
  simp only [act, Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply] at h1
  have h2 := hW g hg
  have m2 := map_smul_hom ((algClosureTensorMap (σ g) : Qp p ⊗[R] B →ₐ[Qp p] Qp p ⊗[R] B) : Qp p ⊗[R] B →+* Qp p ⊗[R] B)
    (w.val 0 0) W.val
  simp only [RingHom.coe_coe] at m2
  simp only [act] at h2 ⊢
  rw [e g hg, smulGL_val, IsUnit.unit_spec, map_smul_hom, m2, smul_mul_smul_comm, h2, h1]
end

theorem hodgeTateBasis_twist {H : Subgroup (Γ p)} {ρ τ : LRep p n} {χ : LRep p 1} {δ : Γ p} {a : Fin n → ℤ} {c : ℤ}
    (ho : IsOpen (H : Set (Γ p))) (e : ∀ g ∈ H, (τ g).val = (χ g).val 0 0 • (ρ g).val) (h : HasWeightEigenbasis₂ ρ δ a)
    (hχ : HasWeightEigenbasis₂ χ δ fun _ => c) : HasWeightEigenbasis₂ τ δ fun l => a l + c := by
  obtain ⟨U, A, hU, h⟩ := h
  obtain ⟨V, w, hV, hw⟩ := hχ
  refine ⟨H ⊓ U ⊓ V, smulGL (unit00 w).unit A, (ho.inter hU).inter hV, fun g hg => ?_⟩
  have h1 := congrFun (congrFun (hw g hg.2) 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, Matrix.diagonal_apply_eq] at h1
  have hd : (diagonal fun l => eC g ^ (a l + c)) = eC g ^ c • diagonal fun l => eC g ^ a l := by
    ext i l; by_cases hil : i = l
    · subst hil; simp [zpow_add₀ (cyclotomicCharacter_padicComplex_ne_zero g), mul_comm]
    · simp [hil]
  rw [e g hg.1.1, smulGL_val, IsUnit.unit_spec, hd, map_smul_hom, map_smul_hom, smul_mul_smul_comm,
    smul_mul_smul_comm, h g hg.1.2, h1]

theorem map_univ_add_const (a : Fin n → ℤ) (c : ℤ) :
    Finset.univ.val.map (fun l => a l + c) = (Finset.univ.val.map a).map (· + c) := by
  rw [Multiset.map_map]; rfl

theorem one_cases {c : Fin 1 → ℤ} {x : ℤ} (h : Finset.univ.val.map c = {x}) : c = fun _ => x := by
  funext l
  have : c l ∈ Finset.univ.val.map c := Multiset.mem_map_of_mem _ (Finset.mem_univ_val l)
  rw [h] at this
  exact Multiset.mem_singleton.1 this

end TwistEigenbasis
end DeRhamReciprocity.N.InducedRepProperties
end
end
section

open scoped TensorProduct Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge PadicHodge.W

noncomputable section
namespace DeRhamReciprocity.N.InducedRepProperties
namespace TwistCrystalline
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem tw_val (r : Rep n (Ol p)) (θ : G → (Ol p)ˣ) (g : G) :
    (TensorProductLifting.tw r θ g).val = ((θ g : Ol p)) • (r g).val := by
  ext i l; simp [TensorProductLifting.tw, TensorProductLifting.dg, Matrix.diagonal_mul]

theorem gen_tw (r : Rep n (Ol p)) (θ : G → (Ol p)ˣ) (g : G) :
    (gen (TensorProductLifting.tw r θ) g).val = (gen (PolarisedDeformation.c1 θ) g).val 0 0 • (gen r g).val := by
  have h0 : (gen (TensorProductLifting.tw r θ) g).val = (TensorProductLifting.tw r θ g).val.map (algebraMap (Ol p) (Ql p)) := rfl
  rw [h0, tw_val, TwistEigenbasis.map_smul_hom]
  congr 1

theorem isRep_tw {H : Subgroup G} {r : Rep n (Ol p)} {θ : G → (Ol p)ˣ} (hr : IsRep H r)
    (hθ : IsRep H (PolarisedDeformation.c1 θ)) : IsRep H (TensorProductLifting.tw r θ) := by
  refine ⟨fun a ha b hb => Units.ext ?_, ?_⟩
  · have h1 := congrArg (fun u : GL (Fin 1) (Ol p) => u.val 0 0) (hθ.1 a ha b hb)
    simp [TensorProductLifting.dg] at h1
    rw [Units.val_mul, tw_val, tw_val, tw_val, hr.1 a ha b hb, h1, Units.val_mul, smul_mul_smul_comm]
  · have e : (fun g => (gen (TensorProductLifting.tw r θ) g).val) = fun g => (gen (PolarisedDeformation.c1 θ) g).val 0 0 • (gen r g).val :=
      funext (gen_tw r θ)
    rw [e]
    exact ((continuous_id.matrix_elem 0 0).comp_continuousOn hθ.2).smul hr.2

theorem cris_up {k k' : Fld} {P : Ideal Zb} {ρ : Rep n (Ol p)} (le : k ≤ k') (fd : FiniteDimensional ℚ k')
    (c : cris n p k P ρ) : cris n p k' P ρ :=
  cris_res (local_admissibility_laws p) fd (fun _ hx => ⟨hx.1, IntermediateField.fixingSubgroup_antitone le hx.2⟩)
    ⟨1, fun _ _ => by simp⟩ c

end TwistCrystalline

theorem twist_potCrystalline_holds : TwP := fun _ p _ M _ m r θ hr hθ μ a hW hWθ P hP hpP => by
  obtain ⟨⟨k1, hk1, fd1, c1r⟩, hd⟩ := hW P hP hpP
  obtain ⟨⟨k2, hk2, fd2, c2⟩, hdθ⟩ := hWθ P hP hpP
  have := fd1; have := fd2
  have fd : FiniteDimensional ℚ (k1 ⊔ k2 : Fld) := inferInstance
  have cr := TwistCrystalline.cris_up le_sup_left fd c1r
  have cθ := TwistCrystalline.cris_up le_sup_right fd c2
  have hT := TwistCrystalline.isRep_tw hr hθ
  have e : ∀ (j : Qb →+* Ql p) (k : Fld) (g : Γ p), g ∈ localGaloisComap j k P →
      (localPullbackRep j (TensorProductLifting.tw r θ) g).val = (localPullbackRep j (PolarisedDeformation.c1 θ) g).val 0 0 • (localPullbackRep j r g).val :=
    fun j k g _ => TwistCrystalline.gen_tw r θ _
  refine ⟨⟨k1 ⊔ k2, hk1.trans le_sup_left, fd, cris_mk cr.1.at fun j hj =>
    ⟨SymPowerLocalRep.isRepL_loc hj fd (hk1.trans le_sup_left) hT,
      TwistEigenbasis.adm_tw _ (e j _) (cr.2 j hj).2 (cθ.2 j hj).2⟩⟩, dR_of_forall_deR_hasHT hd.1.at fun j hj => ?_⟩
  have hTL := SymPowerLocalRep.isRepL_loc hj hd.1.1 le_rfl hT
  refine ⟨⟨hTL, TwistEigenbasis.adm_tw _ (e j M) (hd.2 j hj).1.2 (hdθ.2 j hj).1.2⟩, ?_⟩
  obtain ⟨c, hc, hb⟩ := exists_hodgeTateBasis_of_isHodgeTateLocal ((local_admissibility_laws p).hodgeTateOfDeRham _ _ _ (hd.2 j hj).1) (hd.2 j hj).2
  obtain ⟨c', hc', hb'⟩ := exists_hodgeTateBasis_of_isHodgeTateLocal ((local_admissibility_laws p).hodgeTateOfDeRham _ _ _ (hdθ.2 j hj).1) (hdθ.2 j hj).2
  rw [TwistEigenbasis.one_cases hc'] at hb'
  have := (TwistEigenbasis.hodgeTateBasis_twist hTL.1 (e j M) hb hb').has hTL
  rwa [TwistEigenbasis.map_univ_add_const, hc] at this

end DeRhamReciprocity.N.InducedRepProperties
end
end
section

open scoped TensorProduct Matrix Classical
open Matrix PadicHodge PadicHodge.G PadicHodge.W PhiModuleTheory.G.SymmetricPowerMatrixProperties

noncomputable section
namespace DeRhamReciprocity.N.InducedRepProperties
namespace SymTensorMatrix
variable {p : ℕ} [Fact p.Prime] {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1))

def prM {A : Type} [CommRing A] (y : Fin s → Matrix (Fin 2) (Fin 2) A) : Matrix (Fin D) (Fin D) A :=
  fun u v => ∏ t, DeRhamReciprocity.F.symMat (k t) (y t) (e u t) (e v t)

theorem symPowersProductMatrix_mul {A : Type} [CommRing A] (y z : Fin s → Matrix (Fin 2) (Fin 2) A) :
    prM k e (fun t => y t * z t) = prM k e y * prM k e z := by
  ext u w
  simp only [prM, Matrix.mul_apply, symMat_mul]
  rw [Fintype.prod_sum, ← e.sum_comp]
  simp only [Finset.prod_mul_distrib]

theorem symPowersProductMatrix_map {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') (y : Fin s → Matrix (Fin 2) (Fin 2) A) :
    (prM k e y).map f = prM k e (fun t => (y t).map f) := by
  ext u v
  simp only [prM, Matrix.map_apply, map_prod, symMat_map]

theorem symPowersProductMatrix_diagonal {A : Type} [CommRing A] (d : Fin s → Fin 2 → A) :
    prM k e (fun t => diagonal (d t)) =
      diagonal fun u => ∏ t, d t 0 ^ (k t - (e u t).val) * d t 1 ^ (e u t).val := by
  have h2 : ∀ t, diagonal (d t) = diagonal ![d t 0, d t 1] := fun t =>
    congrArg diagonal (funext fun l => by fin_cases l <;> rfl)
  ext u v
  simp only [prM, h2, symMat_diag, Matrix.diagonal_apply]
  by_cases h : u = v
  · subst h; simp
  · rw [if_neg h]
    have : e u ≠ e v := fun h' => h (e.injective h')
    obtain ⟨t, ht⟩ := Function.ne_iff.mp this
    exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)

theorem symPowersProductMatrix_one {A : Type} [CommRing A] : prM k e (fun _ => (1 : Matrix (Fin 2) (Fin 2) A)) = 1 := by
  have := symPowersProductMatrix_diagonal k e (fun _ _ => (1 : A))
  simp only [diagonal_one, one_pow, mul_one, Finset.prod_const_one] at this
  exact this.trans diagonal_one

def symTensorGL {A : Type} [CommRing A] (W : Fin s → GL (Fin 2) A) : GL (Fin D) A :=
  ⟨prM k e fun t => (W t).val, prM k e fun t => (W t)⁻¹.val,
    by rw [← symPowersProductMatrix_mul]; simp only [Units.mul_inv]; exact symPowersProductMatrix_one k e,
    by rw [← symPowersProductMatrix_mul]; simp only [Units.inv_mul]; exact symPowersProductMatrix_one k e⟩

theorem symTensorGL_val {A : Type} [CommRing A] (W : Fin s → GL (Fin 2) A) : (symTensorGL k e W).val = prM k e fun t => (W t).val := rfl

end SymTensorMatrix
end DeRhamReciprocity.N.InducedRepProperties
end
end
section

open scoped TensorProduct Matrix Classical
open Matrix PadicHodge PadicHodge.G PadicHodge.W PhiModuleTheory.G.SymmetricPowerMatrixProperties DeRhamReciprocity.N.InducedRepProperties.SymTensorMatrix DeRhamReciprocity.N.InducedRepProperties.TwistEigenbasis

noncomputable section
namespace DeRhamReciprocity.N.InducedRepProperties
namespace SymProductAdmissibleBasis
variable {p : ℕ} [Fact p.Prime] {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1))

section
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R (Qp p)] [Algebra R B]

theorem admissible_twisted_symProduct (σ : Γ p → B →ₐ[R] B) {H : Subgroup (Γ p)} {ρ : Fin s → LRep p 2} {χ : LRep p 1}
    {τ : LRep p D} (hτ : ∀ g ∈ H, (τ g).val = (χ g).val 0 0 • prM k e (fun t => (ρ t g).val))
    (h : ∀ t, Adm σ H (ρ t)) (hχ : Adm σ H χ) : Adm σ H τ := by
  choose W hW using h
  obtain ⟨w, hw⟩ := hχ
  refine ⟨smulGL (unit00 w).unit (symTensorGL k e W), fun g hg => ?_⟩
  have h1 := congrFun (congrFun (hw g hg) 0) 0
  simp only [act, Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply] at h1
  have h2 : ∀ t, act σ (ρ t) g (W t).val = (W t).val := fun t => hW t g hg
  let f : Qp p ⊗[R] B →+* Qp p ⊗[R] B := ((algClosureTensorMap (σ g) : Qp p ⊗[R] B →ₐ[Qp p] Qp p ⊗[R] B) : _ →+* _)
  have m2 := map_smul_hom f (w.val 0 0) (prM k e fun t => (W t).val)
  have m3 := symPowersProductMatrix_map k e f fun t => (W t).val
  simp only [f, RingHom.coe_coe] at m2 m3
  simp only [act] at h2 ⊢
  rw [hτ g hg, smulGL_val, IsUnit.unit_spec, symTensorGL_val, map_smul_hom, m2, m3, symPowersProductMatrix_map, smul_mul_smul_comm,
    ← symPowersProductMatrix_mul, h1]
  simp only [h2]
end

theorem zpow_sum' {x : ℂ_[p]} (hx : x ≠ 0) (f : Fin s → ℤ) : x ^ (∑ t, f t) = ∏ t, x ^ (f t) := by
  have : ∀ S : Finset (Fin s), x ^ (∑ t ∈ S, f t) = ∏ t ∈ S, x ^ (f t) := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hx, ih]
  exact this _

theorem zpow_lin {x : ℂ_[p]} (hx : x ≠ 0) (m j : ℕ) (hj : j ≤ m) (d0 d1 : ℤ) :
    x ^ (((m : ℤ) - j) * d0 + (j : ℤ) * d1) = (x ^ d0) ^ (m - j) * (x ^ d1) ^ j := by
  rw [zpow_add₀ hx, mul_comm _ d0, mul_comm _ d1, _root_.zpow_mul, _root_.zpow_mul,
    show (m : ℤ) - j = ((m - j : ℕ) : ℤ) by omega, zpow_natCast, zpow_natCast]

theorem hodgeTateBasis_twisted_symProduct {H : Subgroup (Γ p)} {ρ : Fin s → LRep p 2} {χ : LRep p 1} {τ : LRep p D} {δ : Γ p}
    {d : Fin s → Fin 2 → ℤ} {c : ℤ} (ho : IsOpen (H : Set (Γ p)))
    (hτ : ∀ g ∈ H, (τ g).val = (χ g).val 0 0 • prM k e (fun t => (ρ t g).val))
    (h : ∀ t, HasWeightEigenbasis₂ (ρ t) δ (d t)) (hχ : HasWeightEigenbasis₂ χ δ fun _ => c) :
    HasWeightEigenbasis₂ τ δ fun u => c + ∑ t, (((k t : ℤ) - (e u t : ℕ)) * d t 0 + ((e u t : ℕ) : ℤ) * d t 1) := by
  choose U A hU h using h
  obtain ⟨V, w, hV, hw⟩ := hχ
  have hUo : IsOpen ((⨅ t, U t : Subgroup (Γ p)) : Set (Γ p)) := by
    rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite hU
  refine ⟨H ⊓ (⨅ t, U t) ⊓ V, smulGL (unit00 w).unit (symTensorGL k e A), (ho.inter hUo).inter hV, fun g hg => ?_⟩
  have hU' : ∀ t, g ∈ U t := fun t => (Subgroup.mem_iInf.1 hg.1.2) t
  have h1 := congrFun (congrFun (hw g hg.2) 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, Matrix.diagonal_apply_eq] at h1
  have hd : (diagonal fun u => eC g ^ (c + ∑ t, (((k t : ℤ) - (e u t : ℕ)) * d t 0 + ((e u t : ℕ) : ℤ) * d t 1))) =
      eC g ^ c • prM k e (fun t => diagonal fun l => eC g ^ d t l) := by
    rw [symPowersProductMatrix_diagonal]
    ext u v; by_cases huv : u = v
    · subst huv
      simp only [diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      rw [zpow_add₀ (cyclotomicCharacter_padicComplex_ne_zero g), zpow_sum' (cyclotomicCharacter_padicComplex_ne_zero g)]
      congr 1
      exact Finset.prod_congr rfl fun t _ => zpow_lin (cyclotomicCharacter_padicComplex_ne_zero g) _ _ (Nat.lt_succ_iff.1 (e u t).2) _ _
    · simp [huv]
  rw [hτ g hg.1.1, smulGL_val, IsUnit.unit_spec, symTensorGL_val, hd, map_smul_hom, map_smul_hom, symPowersProductMatrix_map, symPowersProductMatrix_map,
    smul_mul_smul_comm, smul_mul_smul_comm, ← symPowersProductMatrix_mul, ← symPowersProductMatrix_mul, h1]
  simp only [fun t => h t g (hU' t)]

end SymProductAdmissibleBasis
end DeRhamReciprocity.N.InducedRepProperties
end
end
section

open scoped TensorProduct Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement DeRhamReciprocity.N.InducedRepProperties.SymTensorMatrix

noncomputable section
namespace DeRhamReciprocity.N.InducedRepProperties
namespace SymProductWeights
variable {p : ℕ} [Fact p.Prime]

theorem exists_hodgeTateBasis_of_weights_pair {H : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p 2} {x y : ℤ} (hd : PadicHodge.DeR H ρ) (hw : PadicHodge.HasHT H ρ 1 {x, y}) :
    ∃ d : Fin 2 → ℤ, d 0 = x ∧ d 1 = y ∧ PadicHodge.W.HasWeightEigenbasis₂ ρ 1 d := by
  obtain ⟨c, hc, hb⟩ := PadicHodge.W.exists_hodgeTateBasis_of_isHodgeTateLocal ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ hd) hw
  rw [SymPowerAdmissibleBasis.map_fin2] at hc
  rcases SymPowerAdmissibleBasis.pair_cases hc with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨c, h0, h1, hb⟩
  · exact ⟨c ∘ Equiv.swap 0 1, by simpa using h1, by simpa using h0, SymPowerAdmissibleBasis.hodgeTateBasis_perm _ hb⟩

theorem generic_product_val_eq_smul {s D : ℕ} {k : Fin s → ℕ} {e : Fin D ≃ ∀ t, Fin (k t + 1)} {θ : G → (Ol p)ˣ}
    {Y : Fin s → Rep 2 (Ol p)} {Z : Rep D (Ol p)} {H : Subgroup G} (h : DeRhamReciprocity.F.IsPrd H θ Y k e Z) {g : G} (hg : g ∈ H) :
    (gen Z g).val = (gen (PolarisedDeformation.c1 θ) g).val 0 0 • prM k e (fun t => (gen (Y t) g).val) := by
  have h0 : (Z g).val = (θ g : Ol p) • prM k e (fun t => (Y t g).val) := by
    ext u v; rw [h g hg u v]; rfl
  have h1 : (gen Z g).val = (Z g).val.map (algebraMap (Ol p) (Ql p)) := rfl
  rw [h1, h0, TwistEigenbasis.map_smul_hom, symPowersProductMatrix_map]
  rfl

theorem weights_eq_symmetricProductWeights {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1)) (j : Qb →+* Ql p)
    (aθ : (Qb →+* Ql p) → ℤ) (a b : Fin s → ℤ) :
    Finset.univ.val.map (fun u => aθ j + ∑ t, (((k t : ℤ) - (e u t : ℕ)) * a t + ((e u t : ℕ) : ℤ) * b t)) =
      DeRhamReciprocity.F.symPowerProductWeights₂ aθ (fun t _ => a t) (fun t _ => b t) k j := by
  rw [DeRhamReciprocity.F.symPowerProductWeights₂, ← Multiset.map_univ_val_equiv e, Multiset.map_map]; rfl

end SymProductWeights

theorem uniformizerNormProd_holds : ProductWeights := fun _ p _ M _ s D θ Y k e Z a b aθ hθ hY hZ hPr hWθ hWY P hP hpP => by
  have hc : ∀ t, ∃ kt : Fld, M ≤ kt ∧ FiniteDimensional ℚ kt ∧ PadicHodge.cris 2 p kt P (Y t) :=
    fun t => ((hWY t).1 P hP hpP).1
  choose kt hkt fdt ct using hc
  obtain ⟨⟨k2, hk2, fd2, c2⟩, hdθ⟩ := hWθ P hP hpP
  have := fdt; have := fd2
  have fd : FiniteDimensional ℚ ((⨆ t, kt t) ⊔ k2 : Fld) := inferInstance
  have cY : ∀ t, PadicHodge.cris 2 p ((⨆ t, kt t) ⊔ k2) P (Y t) := fun t =>
    TwistCrystalline.cris_up ((le_iSup kt t).trans le_sup_left) fd (ct t)
  have cθ := TwistCrystalline.cris_up le_sup_right fd c2
  have e' : ∀ (j : Qb →+* Ql p) (K : Fld), M ≤ K → ∀ g ∈ PadicHodge.localGaloisComap j K P, (PadicHodge.localPullbackRep j Z g).val =
      (PadicHodge.localPullbackRep j (PolarisedDeformation.c1 θ) g).val 0 0 • prM k e (fun t => (PadicHodge.localPullbackRep j (Y t) g).val) :=
    fun j K le g hg => SymProductWeights.generic_product_val_eq_smul hPr (IntermediateField.fixingSubgroup_antitone le hg.2)
  have le' : M ≤ (⨆ t, kt t) ⊔ k2 := hk2.trans le_sup_right
  refine ⟨⟨_, le', fd, PadicHodge.cris_mk cθ.1.at fun j hj =>
    ⟨SymPowerLocalRep.isRepL_loc hj fd le' hZ, SymProductAdmissibleBasis.admissible_twisted_symProduct k e _ (e' j _ le') (fun t => ((cY t).2 j hj).2)
      (cθ.2 j hj).2⟩⟩, PadicHodge.dR_of_forall_deR_hasHT hdθ.1.at fun j hj => ?_⟩
  have hZL := SymPowerLocalRep.isRepL_loc hj hdθ.1.1 le_rfl hZ
  have hdY : ∀ t, PadicHodge.deRhamWithHodgeTateWeights 2 p M P (Y t) fun _ => {a t, b t} := fun t => ((hWY t).1 P hP hpP).2
  refine ⟨⟨hZL, SymProductAdmissibleBasis.admissible_twisted_symProduct k e _ (e' j M le_rfl) (fun t => ((hdY t).2 j hj).1.2) (hdθ.2 j hj).1.2⟩, ?_⟩
  choose d hd0 hd1 hdb using fun t => SymProductWeights.exists_hodgeTateBasis_of_weights_pair ((hdY t).2 j hj).1 ((hdY t).2 j hj).2
  obtain ⟨c', hc', hb'⟩ := PadicHodge.W.exists_hodgeTateBasis_of_isHodgeTateLocal ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ (hdθ.2 j hj).1) (hdθ.2 j hj).2
  rw [TwistEigenbasis.one_cases hc'] at hb'
  have := (SymProductAdmissibleBasis.hodgeTateBasis_twisted_symProduct k e hZL.1 (e' j M le_rfl) hdb hb').has hZL
  simp only [hd0, hd1] at this
  rwa [SymProductWeights.weights_eq_symmetricProductWeights] at this

end DeRhamReciprocity.N.InducedRepProperties
end
end
section

namespace DeRhamReciprocity.N.InducedRepProperties

example : SymPowerRepExists := symPowerRepExists_holds
example : SymPowerRepWeights := symPowerRepWeights_holds
example : TwP := twist_potCrystalline_holds
example : ProductWeights := uniformizerNormProd_holds

end DeRhamReciprocity.N.InducedRepProperties

end
