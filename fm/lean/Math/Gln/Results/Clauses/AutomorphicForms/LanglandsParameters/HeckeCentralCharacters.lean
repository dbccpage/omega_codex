import Gln.Results.Clauses.GaloisRepresentations.Artin.RootsOfUnity
import Gln.Results.Clauses.AutomorphicForms.Transfer.FinitePlaces

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Param.Chars
open AutomorphicRepresentationsGL WeilDeligneTheory LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob cf)

theorem par_hecke (K : LocalLanglandsTheory.CompatibilityPrerequisites) (x : Pt) (χ : Hecke x.k) : finiteParameter x (isobaricOfHecke χ) = parameterOfQuasicharacter x (χ.loc x.v) := by
  have R := (LocalCoefficients.recs K.supercuspidalCorrespondence₅).1 x
  have L := χ.isLoc x.v
  refine (Multiset.singleton_bind _ _).trans (.trans ?_ (R.gl1 _ (χ.loc_cont _)))
  exact (R.iso _ _ (Equiv.refl _) _ _ L.1 (((LocalCoefficients.locF_holds _ _ _ x.v).2.2.1 _ L).imp fun _ he g y => he g y)).symm

theorem trP_hecke_eq_loc (K : LocalLanglandsTheory.CompatibilityPrerequisites) (x : Pt) (χ : Hecke x.k) (h : ∀ a ∈ finiteParameter x (isobaricOfHecke χ), a.2 = 0) (σ : x.W) (c : SU2) :
    boundedParameterCharacter x (finiteParameter x (isobaricOfHecke χ)) σ c = χ.loc x.v (weilReciprocityMap x σ) := by
  rw [par_hecke K] at h ⊢
  have s (c : SU2) : (TotallyRealAndCMFunctoriality.symPowerMatrix 0 c.val).trace = 1 := by simp [TotallyRealAndCMFunctoriality.symPowerMatrix, Matrix.trace]
  have d : Diag 1 (1 : ℂˣ) := by
    rw [Diag, Units.val_one, map_one]
    exact Matrix.one_fin_two
  rw [← Z_parQ LocalCoefficients.wlf x (χ.loc_cont _) 1 σ, ← Transfer.Finite.trP_eq_Z x h (by simp) d, boundedParameterCharacter, boundedParameterCharacter, parameterOfQuasicharacter, WeilDeligneTheory.parameterOfCharacter, Multiset.map_map, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun a _ => congrArg (_ * ·) ((s c).trans (s 1).symm))

variable {k : Fld} [NumberField k] {n : ℕ} {D : Datum} {ρ : D.Z → LocalLanglandsTheory.Mat n}

theorem one1_injective {χ η : Hecke k} (h : isobaricOfHecke χ = isobaricOfHecke η) : χ = η := by
  have e : χ.cusp = η.cusp := eq_of_heq (Sigma.mk.inj (congrArg Subtype.val (Multiset.singleton_inj.1 h))).2
  exact (LocalCoefficients.gl1.2 k χ.cusp).unique rfl (congrArg Subtype.val e)

theorem exists_hecke {A : Isob k} (u : AutomorphicTensorProduct.Unit A) (h : 1 = AutomorphicTensorProduct.rank A) : ∃ χ, BaseChangeAndInduction.UH χ ∧ A = isobaricOfHecke χ := by
  induction A using Multiset.induction_on with
  | empty => simp [AutomorphicTensorProduct.rank] at h
  | cons π A _ =>
    obtain ⟨⟨m, π⟩, p⟩ := π
    rw [AutomorphicTensorProduct.rank, Multiset.map_cons, Multiset.sum_cons] at h
    change 0 < m at p
    change 1 = m + _ at h
    obtain rfl : m = 1 := by omega
    obtain rfl : A = 0 := Multiset.eq_zero_of_forall_notMem fun τ t => by
      have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem CF.rk t)
      have : 0 < τ.rk := τ.2
      omega
    obtain ⟨χ, c, rfl⟩ := Dict.rank_one π (u _ (Multiset.mem_cons_self _ _))
    exact ⟨χ, c, rfl⟩

theorem unitaryHecke_of_centralCharacter {π : Cusp k (Fin n)} (u : π.Unitary) {χ : Hecke k} (cc : π.IsCC χ) : BaseChangeAndInduction.UH χ := by
  obtain ⟨z, hz, hc⟩ := u
  obtain ⟨⟨t, ht⟩, -⟩ := (LocalCoefficients.habs k).2 χ
  obtain ⟨φ, p, g, q⟩ := π.exists_ne
  have a := mul_left_injective₀ q ((cc φ p _ g).symm.trans (hc φ p 1 g))
  have r0 : t = 0 := by
    have := ht (aI 1)
    rw [a, AutomorphicRepresentationsGL.ideleNorm_archimedeanScalar, ← Real.exp_mul, Complex.norm_exp] at this
    simpa [hz, AutomorphicRepresentationsGL.dK_pos.ne'] using this.symm
  intro x
  rw [ht, r0, Real.rpow_zero]

theorem sat_cc (K : LocalLanglandsTheory.CompatibilityPrerequisites) {π : CF k} {χ : Hecke k} (cc : π.f.IsCC χ) {v} (s : AutomorphicTensorProduct.SphI {π} v) : AutomorphicTensorProduct.satI (isobaricOfHecke χ) v = {(AutomorphicTensorProduct.satI {π} v).prod} := by
  obtain ⟨-, Z, hZ, hp⟩ := (K.inn.glob k π.rk π.f v π.2).2.2.2.2.2.2.2.2.2.1 (s π (Multiset.mem_singleton_self _))
  have L := LocalCoefficients.locF_holds k _ π.f v
  have c := (BaseChangeAndInduction.multisetCentralChar_support (BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent_pos π v)).trans (BaseChangeAndInduction.cc_cl (x := ptV k v) L.1.1 (L.2.2.2.2.2.1 χ cc))
  have e (Z : Multiset ℂ) : BaseChangeAndInduction.ccM (Z.map fun z => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu (ptV k v) z)) = BaseChangeAndInduction.nu _ Z.sum ∧
      (Z.map fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)).prod = (SymplecticTransfer.qv v : ℂ) ^ (-Z.sum) := by
    induction Z using Multiset.induction_on with
    | empty => simp [BaseChangeAndInduction.ccM, BaseChangeAndInduction.nu_zero]
    | cons z Z ih =>
      rw [Multiset.sum_cons, BaseChangeAndInduction.nu_add, neg_add, cpow_add _ _ (ofReal_ne_zero.2 (SymplecticTransfer.residueCard_ne_zero₄ v)), ← ih.1, ← ih.2]
      simp [BaseChangeAndInduction.ccM, BaseChangeAndInduction.centralChar_charClass (BaseChangeAndInduction.nu_cont z)]
  rw [hp, (e Z).1] at c
  rw [(LocalLanglandsTheory.Chars.satake_isobaricOfHecke K.inn.glob χ v c.symm).2, AutomorphicTensorProduct.satI, Multiset.singleton_bind, hZ, (e Z).2]
  rfl

theorem unr_det (B : Base D) (R : D.IsRep (inc k) ρ) {v a} (u : D.Unr (inc k) ρ v a) {r : D.Z → LocalLanglandsTheory.Mat 1} (e : ∀ z, (r z).trace = (ρ z).det) :
    D.Unr (inc k) r v {a.prod} := fun p x σ j c w => by
  have pw (m : ℕ) : D.Weil (inc k) v p x (σ ^ m) (-(j * m : ℕ)) := by
    induction m with
    | zero => exact ⟨w.1, fun a => rfl, by simpa using WeilAux.deg_one⟩
    | succ m ih =>
      refine ⟨w.1, fun a => by rw [pow_succ, AlgEquiv.mul_apply, w.2.1, ih.2.1], ?_⟩
      have := WeilAux.deg_mul ih.2.2 w.2.2
      rwa [← pow_succ, ← neg_add, ← Nat.cast_add] at this
  rw [e, det_eq_prod_roots_charpoly, ← Artin.roots_unique _ _ (a.map (· ^ j)) fun m => ?_]
  · simp [Multiset.prod_map_pow]
  rw [Multiset.map_map]
  refine .trans ?_ ((u p x _ _ (c ^ m) (pw m)).trans (congrArg _ (Multiset.map_congr rfl fun y _ => pow_mul y j m)))
  congr 1
  induction m with
  | zero => rw [pow_zero, pow_zero, pow_zero, B.weil.one, R.one]
  | succ m ih =>
    have a := B.weil.inW k _ v p x _ _ (pw m)
    have b := B.weil.inW k _ v p x _ _ w
    rw [pow_succ, ih, ← R.mul _ _ (a.2 _) (b.2 _), ← B.weil.mul p x _ _ _ _ a.1 b.1, pow_succ, pow_succ]

theorem det_unitary {M : LocalLanglandsTheory.Mat n} (h : Mᴴ * M = 1) : star M.det * M.det = 1 := by rw [← det_conjTranspose, ← det_mul, h, det_one]

omit [NumberField k] in
theorem isRep_smul {m : ℕ} {τ : D.Z → LocalLanglandsTheory.Mat m} (R : D.IsRep (inc k) ρ) (T : D.IsRep (inc k) τ) : D.IsRep (inc k) fun z => (ρ z).det • τ z :=
  ⟨by rw [R.one, T.one, det_one, one_smul], fun g h a b => by rw [R.mul g h a b, T.mul g h a b, det_mul, smul_mul_smul_comm],
    fun g a => by rw [conjTranspose_smul, smul_mul_smul_comm, det_unitary (R.unitary g a), T.unitary g a, one_smul],
    (continuous_id.matrix_det.comp_continuousOn R.cont).smul T.cont⟩

theorem attached_det (B : Base D) {π : CF k} {χ : Hecke k} (a : IsAttachedParameter {π} D ρ) (cc : π.f.IsCC χ) : IsAttachedParameter (isobaricOfHecke χ) D fun z => (ρ z).det • (1 : LocalLanglandsTheory.Mat 1) :=
  ⟨LocalLanglandsTheory.Chars.unit_isobaricOfHecke (unitaryHecke_of_centralCharacter (a.1 π (Multiset.mem_singleton_self _)) cc),
    isRep_smul a.2.1 ⟨rfl, fun _ _ _ _ => (mul_one _).symm, fun _ _ => by simp, continuousOn_const⟩,
    (a.2.2.and (Loc.sph_ae B.prerequisites₃ {π})).mono fun v h => sat_cc B.prerequisites₃ cc h.2 ▸ unr_det B a.2.1 h.1 fun z => by simp⟩

theorem attached_twist (B : Base D) {A : Isob k} {χ : Hecke k} {τ : D.Z → LocalLanglandsTheory.Mat 1} (u : BaseChangeAndInduction.UH χ) (a : IsAttachedParameter A D ρ) (t : IsAttachedParameter (isobaricOfHecke χ) D τ) :
    IsAttachedParameter (AutomorphicTensorProduct.twI χ A) D fun z => (τ z).det • ρ z :=
  let ⟨_, c, _, w, _⟩ := (B.chars B.prerequisites₃).1 k χ A u a.1
  ((B.lawsA k).ten _ _ _ ρ τ _ _ _ _ a t (isRep_smul t.2.1 a.2.1) (fun g _ => by rw [trace_smul, det_fin_one, trace_fin_one, smul_eq_mul, mul_comm]) c).2 w

end MainClauses.ArithmeticGeometry.Param.Chars
