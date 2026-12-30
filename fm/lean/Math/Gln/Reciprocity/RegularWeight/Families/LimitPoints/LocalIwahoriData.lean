import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.GeneralLinearDatum
import Gln.Reciprocity.RegularWeight.LinearAlgebra.LUDecomposition.IwahoriValuedField
import Gln.Reciprocity.RegularWeight.Statements.ChangeOfWeight.PatchedFunctorExistence
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.RelationsAndIntertwiners
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.LocalDataComparison
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.LocalFamily
import Gln.Reciprocity.RegularWeight.Families.Patching.AutomorphicDataStatements
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open scoped Classical

noncomputable section
namespace NearbyCycles
namespace LocalFieldIwahoriMembership

theorem absNorm_pow {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [NumberField F] (w : Pl F)
    (h : (p : 𝓞 F) ∈ w.asIdeal) : ∃ f : ℕ, 0 < f ∧ Ideal.absNorm w.asIdeal = p ^ f := by
  classical
  have : Finite (𝓞 F ⧸ w.asIdeal) := w.asIdeal.finiteQuotientOfFreeOfNeBot w.ne_bot
  have : Fintype (𝓞 F ⧸ w.asIdeal) := Fintype.ofFinite _
  have : w.asIdeal.IsMaximal := w.isMaximal
  let _ : Field (𝓞 F ⧸ w.asIdeal) := Ideal.Quotient.field _
  have h0 : ((p : ℕ) : 𝓞 F ⧸ w.asIdeal) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk w.asIdeal)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 h
  have : CharP (𝓞 F ⧸ w.asIdeal) p := (CharP.charP_iff_prime_eq_zero hp.out).2 h0
  obtain ⟨n, -, hn⟩ := FiniteField.card (𝓞 F ⧸ w.asIdeal) p
  refine ⟨n, n.pos, ?_⟩
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, hn]

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {LA : Classicality.LocalDataAtPrime p O E} {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {pa : LA.V → Pl L}
  {κa : ∀ v, LA.K v ≃+* Fv L (pa v)} (hl : Classicality.IsLocA LA pa κa) (v : LA.V)
include hl

theorem mem_iff (x : LA.K v) : x ∈ LA.Ov v ↔ ‖κa v x‖ ≤ 1 :=
  (hl.int v x).trans Valued.toNormedField.norm_le_one_iff.symm

omit [IsCMField L] hl in
theorem ϖ_ne : ((LA.ϖ v : (LA.K v)ˣ) : LA.K v) ≠ 0 := Units.ne_zero _

theorem norm_ϖ : ‖κa v (LA.ϖ v : LA.K v)‖ = (SymplecticTransfer.qv (pa v))⁻¹ := by
  have q1 := SymplecticTransfer.one_lt_residueCard₇ (pa v)
  have h0 : κa v (LA.ϖ v : LA.K v) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (κa v).injective]; exact ϖ_ne v
  obtain ⟨j, hj⟩ := SymplecticTransfer.exists_norm_zpow h0
  have hlt : ‖κa v (LA.ϖ v : LA.K v)‖ < 1 := by
    have h2 := (LA.mem v).2
    rw [mem_iff hl, Units.val_inv_eq_inv_val, map_inv₀, norm_inv, not_le] at h2
    exact (one_lt_inv₀ (norm_pos_iff.2 h0)).1 h2
  have hj0 : j < 0 := by
    rw [hj] at hlt
    by_contra hc
    exact absurd hlt (not_lt.2 (one_le_zpow₀ q1.le (not_lt.1 hc)))
  have hy : (κa v).symm (SymplecticTransfer.unif (pa v)).val ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (κa v).symm.injective]; exact Units.ne_zero _
  obtain ⟨k, u, hu1, hu2, hk⟩ := LA.fac v (Units.mk0 _ hy)
  have hn1 : ‖κa v (u : LA.K v)‖ = 1 := by
    have a1 := (mem_iff hl v _).1 hu1
    have a2 := (mem_iff hl v _).1 hu2
    rw [Units.val_inv_eq_inv_val, map_inv₀, norm_inv] at a2
    have hpos : 0 < ‖κa v (u : LA.K v)‖ := norm_pos_iff.2 (by
      rw [Ne, map_eq_zero_iff _ (κa v).injective]; exact Units.ne_zero _)
    exact le_antisymm a1 (by rwa [inv_le_one₀ hpos] at a2)
  have e := congrArg (fun x : (LA.K v)ˣ => ‖κa v (x : LA.K v)‖) hk
  simp only [Units.val_mk0, RingEquiv.apply_symm_apply, Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul,
    map_zpow₀, norm_mul, norm_zpow, hn1, mul_one, SymplecticTransfer.norm_unif, hj, ← zpow_mul] at e
  rw [← zpow_neg_one] at e
  have e2 : -1 = j * k := zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ (pa v)) q1.ne' e
  rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one e2.symm with h | h
  · omega
  · rw [hj, h, zpow_neg_one]

theorem mul_inv_mem_iff (x : LA.K v) :
    x * (((LA.ϖ v)⁻¹ : (LA.K v)ˣ) : LA.K v) ∈ LA.Ov v ↔ ‖κa v x‖ < 1 := by
  rw [mem_iff hl, map_mul, norm_mul, Units.val_inv_eq_inv_val, map_inv₀, norm_inv, norm_ϖ hl, inv_inv,
    SymplecticTransfer.norm_lt_one_iff, ← le_div_iff₀ (SymplecticTransfer.residueCard_pos₃ (pa v)), one_div]

def ldC : EichlerShimuraIwahori.IwahoriHeckeStatements.DiscretelyValuedFieldData (LA.K v) where
  O := (LA.Ov v).toSubring
  ϖ := LA.ϖ v
  q := Ideal.absNorm (pa v).asIdeal
  rep := (Classical.choose (SymplecticTransfer.exists_reps (pa v))).image (κa v).symm
  ϖ_mem := (LA.mem v).1
  ϖ_inv := (LA.mem v).2
  val := fun x hx => by
    obtain ⟨k, u, h1, h2, h3⟩ := LA.fac v (Units.mk0 x hx)
    exact ⟨k, u, h1, h2, by rw [← Units.val_mul, ← h3]; rfl⟩
  rep_sub := fun r hr => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hr
    show _ ∈ LA.Ov v
    rw [mem_iff hl, RingEquiv.apply_symm_apply]
    exact (Classical.choose_spec (SymplecticTransfer.exists_reps (pa v))).2.1 a ha
  rep_card := by
    rw [Finset.card_image_of_injective _ (κa v).symm.injective]
    have e := (Classical.choose_spec (SymplecticTransfer.exists_reps (pa v))).1
    have e2 : ((Classical.choose (SymplecticTransfer.exists_reps (pa v))).card : ℝ) = ((Ideal.absNorm (pa v).asIdeal : ℕ) : ℝ) := e
    exact_mod_cast e2
  rep_uniq := fun x hx => by
    obtain ⟨-, -, hu, hex⟩ := Classical.choose_spec (SymplecticTransfer.exists_reps (pa v))
    obtain ⟨r, hr, hxr⟩ := hex (κa v x) ((mem_iff hl v x).1 hx)
    refine ⟨(κa v).symm r, ⟨Finset.mem_image.2 ⟨r, hr, rfl⟩, ?_⟩, ?_⟩
    · show _ ∈ LA.Ov v
      rw [mul_inv_mem_iff hl, map_sub, RingEquiv.apply_symm_apply]; exact hxr
    · rintro r' ⟨hr', h'⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hr'
      have h'' : _ ∈ LA.Ov v := h'
      rw [mul_inv_mem_iff hl, map_sub, RingEquiv.apply_symm_apply] at h''
      congr 1
      refine hu a ha r hr ?_
      have := SymplecticTransfer.norm_add_lt_of_lt_local (norm_sub_rev (κa v x) a ▸ h'') hxr
      rwa [sub_add_sub_cancel] at this

theorem localData_residueCard_eq_absNorm : (ldC hl v).q = Ideal.absNorm (pa v).asIdeal := rfl

theorem mem_iwahoriSubgroup₂ {m : ℕ} (g : GL (Fin m) (LA.K v)) :
    g ∈ EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup (ldC hl v) m ↔ ChangeOfWeight.LocalMatrixDictionary.IsIwahoriElement (LA.Ov v) ((LA.ϖ v : (LA.K v)ˣ) : LA.K v) g := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, -⟩ i j
    refine ⟨h1 i j, h2 i j, fun hij => ?_⟩
    have := h3 i j hij; rwa [Units.val_inv_eq_inv_val] at this
  · intro h
    have h' := ChangeOfWeight.LocalMatrixDictionary.isIwahoriElement_inv (LA.mem v).1 (ϖ_ne v) h
    refine ⟨⟨fun i j => (h i j).1, fun i j => (h i j).2.1⟩, fun i j hij => ?_, fun i j hij => ?_⟩
    · have := (h i j).2.2 hij
      show _ ∈ (LA.Ov v).toSubring
      rwa [Units.val_inv_eq_inv_val]
    · have := (h' i j).2.2 hij
      show _ ∈ (LA.Ov v).toSubring
      rwa [Units.val_inv_eq_inv_val]

end

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {LA : Classicality.LocalDataAtPrime p O E} {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {pa : LA.V → Pl L}
  {κa : ∀ v, LA.K v ≃+* Fv L (pa v)} (hl : Classicality.IsLocA LA pa κa)

theorem mem_iwahori_iff_forall_place₃ {m : ℕ} (g : LA.G m) : g ∈ LA.SemilocalIwahoriSubgroup m ↔ ∀ v, g v ∈ EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup (ldC hl v) m := by
  rw [ChangeOfWeight.LocalMatrixDictionary.mem_iwahori_iff_isIwahoriElement]
  exact forall_congr' fun v => (mem_iwahoriSubgroup₂ hl v (g v)).symm

theorem mem_hyperspecial_iff_forall_place {m : ℕ} (g : LA.G m) : g ∈ ReciprocityAssembly.A.hyperspecialSubgroup LA m ↔ ∀ v, g v ∈ EichlerShimuraIwahori.IwahoriHeckeStatements.integralGL₂ (ldC hl v) m := by
  have e : {g : LA.G m | ∀ v i j, (g v).val i j ∈ LA.Ov v ∧ (g v)⁻¹.val i j ∈ LA.Ov v} =
      ((Subgroup.pi Set.univ fun v => EichlerShimuraIwahori.IwahoriHeckeStatements.integralGL₂ (ldC hl v) m : Subgroup (LA.G m)) : Set (LA.G m)) := by
    ext x
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Subgroup.mem_pi, Set.mem_univ, true_implies]
    exact forall_congr' fun v => ⟨fun h => ⟨fun i j => (h i j).1, fun i j => (h i j).2⟩,
      fun h i j => ⟨h.1 i j, h.2 i j⟩⟩
  unfold ReciprocityAssembly.A.hyperspecialSubgroup
  rw [e, Subgroup.closure_eq, Subgroup.mem_pi]
  simp

end
end LocalFieldIwahoriMembership
end NearbyCycles
end
end
section

open NumberField
open scoped Classical Matrix

noncomputable section
namespace NearbyCycles
namespace DiagonalMatrixLift

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {LA : Classicality.LocalDataAtPrime p O E}

theorem dvd_pow (v : LA.V) (x : LA.K v) (hx0 : x ≠ 0) (hx : x ∈ LA.Ov v) :
    ∃ k : ℕ, ∃ c : LA.K v, c ∈ LA.Ov v ∧ ((LA.ϖ v : LA.K v)) ^ k = x * c := by
  obtain ⟨n, u, h1, h2, h3⟩ := LA.fac v (Units.mk0 x hx0)
  have hx' : x = ((LA.ϖ v ^ n : (LA.K v)ˣ) : LA.K v) * u := by
    have := congrArg Units.val h3; simpa using this
  rcases le_or_gt 0 n with hn | hn
  · refine ⟨n.toNat, (u⁻¹ : (LA.K v)ˣ), h2, ?_⟩
    rw [hx', mul_assoc, Units.mul_inv, mul_one, Units.val_zpow_eq_zpow_val, ← zpow_natCast,
      Int.toNat_of_nonneg hn]
  · exfalso
    have hm : ((LA.ϖ v ^ (-n - 1) : (LA.K v)ˣ) : LA.K v) ∈ LA.Ov v := by
      have e : ((LA.ϖ v ^ (-n - 1) : (LA.K v)ˣ) : LA.K v) = ((LA.ϖ v : LA.K v)) ^ (-n - 1).toNat := by
        rw [Units.val_zpow_eq_zpow_val, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
      rw [e]; exact pow_mem (LA.mem v).1 _
    have hmem : x * (u⁻¹ : (LA.K v)ˣ) * ((LA.ϖ v ^ (-n - 1) : (LA.K v)ˣ) : LA.K v) ∈ LA.Ov v :=
      mul_mem (mul_mem hx h2) hm
    have e2 : x * (u⁻¹ : (LA.K v)ˣ) * ((LA.ϖ v ^ (-n - 1) : (LA.K v)ˣ) : LA.K v) =
        (((LA.ϖ v)⁻¹ : (LA.K v)ˣ) : LA.K v) := by
      rw [hx', mul_assoc (((LA.ϖ v ^ n : (LA.K v)ˣ) : LA.K v)), Units.mul_inv, mul_one, ← Units.val_mul, ← zpow_add]
      congr 1; rw [show n + (-n - 1) = -1 by omega, zpow_neg_one]
    exact (LA.mem v).2 (e2 ▸ hmem)
end

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} {LB : ChangeOfWeight.LocalDataAtP O'} {LA : Classicality.LocalDataAtPrime p O E} (D : PhiModuleTheory.D.LocalDataDictionary O' LB LA)

def liftM (g : LA.G LB.m) (h : ∀ v a b, (g v).val a b ∈ LA.Ov v) : LB.IntegralMatrix₂ :=
  fun a b => D.op.symm fun v => ⟨(g v).val a b, h v a b⟩

theorem op_liftM (g : LA.G LB.m) (h : ∀ v a b, (g v).val a b ∈ LA.Ov v) (a b v) :
    ((D.op (liftM D g h a b) v : LA.Ov v) : LA.K v) = (g v).val a b := by
  unfold liftM; rw [RingEquiv.apply_symm_apply]

theorem eq_liftM (δ : LB.IwahoriTorusMonoid) (h : ∀ v a b, ((D.φ δ : LA.G LB.m) v).val a b ∈ LA.Ov v) :
    (δ : LB.IntegralMatrix₂) = liftM D (D.φ δ : LA.G LB.m) h := by
  ext a b
  apply D.op.injective
  funext v
  apply Subtype.ext
  rw [op_liftM, D.φ_eq]

theorem int_φ (δ : LB.IwahoriTorusMonoid) (v a b) : ((D.φ δ : LA.G LB.m) v).val a b ∈ LA.Ov v := by
  rw [D.φ_eq]; exact (D.op ((δ : LB.IntegralMatrix₂) a b) v).2

theorem φ_inj {δ δ' : LB.IwahoriTorusMonoid} (h : (D.φ δ : LA.G LB.m) = D.φ δ') : δ = δ' := by
  apply Subtype.ext
  ext a b
  apply D.op.injective
  funext v
  apply Subtype.ext
  rw [← D.φ_eq, ← D.φ_eq, h]

end
section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (LA : Classicality.LocalDataAtPrime p O E) (m : ℕ)
def MiS : Submonoid (LA.G m) where
  carrier := {g | ∀ v a b, (g v).val a b ∈ LA.Ov v}
  one_mem' := fun v a b => by
    show ((1 : Matrix (Fin m) (Fin m) (LA.K v)) a b) ∈ LA.Ov v
    rw [Matrix.one_apply]; split_ifs
    · exact one_mem _
    · exact zero_mem _
  mul_mem' := fun {g h} hg hh v a b => by
    show ((g v).val * (h v).val) a b ∈ LA.Ov v
    rw [Matrix.mul_apply]
    exact sum_mem fun c _ => mul_mem (hg v a c) (hh v c b)

variable {LA m} in
theorem mem_integralMatrices_iff {g : LA.G m} : g ∈ MiS LA m ↔ ∀ v a b, (g v).val a b ∈ LA.Ov v := Iff.rfl
end

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} {LB : ChangeOfWeight.LocalDataAtP O'} {LA : Classicality.LocalDataAtPrime p O E} (D : PhiModuleTheory.D.LocalDataDictionary O' LB LA)

def fv (v : LA.V) : LB.Op →+* LA.K v := (LA.Ov v).subtype.comp ((Pi.evalRingHom _ v).comp D.op.toRingHom)

theorem placeComponent_apply (v : LA.V) (x : LB.Op) : fv D v x = ((D.op x v : LA.Ov v) : LA.K v) := rfl

theorem ext_placeComponent {x y : LB.Op} (h : ∀ v, fv D v x = fv D v y) : x = y :=
  D.op.injective (funext fun v => Subtype.ext (h v))

theorem fv_liftM_apply (g : LA.G LB.m) (h : ∀ v a b, (g v).val a b ∈ LA.Ov v) (v a b) :
    fv D v (liftM D g h a b) = (g v).val a b := op_liftM D g h a b v

theorem fv_det_liftM (g : LA.G LB.m) (h : ∀ v a b, (g v).val a b ∈ LA.Ov v) (v) :
    fv D v (liftM D g h).det = (g v).val.det := by
  rw [RingHom.map_det]
  congr 1
  ext a b
  exact fv_liftM_apply D g h v a b

theorem det_mem (v : LA.V) (g : GL (Fin LB.m) (LA.K v)) (h : ∀ a b, g.val a b ∈ LA.Ov v) : g.val.det ∈ LA.Ov v := by
  have e := RingHom.map_det (LA.Ov v).subtype (Matrix.of fun a b => (⟨g.val a b, h a b⟩ : LA.Ov v))
  have e2 : (LA.Ov v).subtype.mapMatrix (Matrix.of fun a b => (⟨g.val a b, h a b⟩ : LA.Ov v)) = g.val := by
    ext a b; rfl
  rw [e2] at e
  rw [← e]; exact Subtype.prop _

theorem det_dvd (g : LA.G LB.m) (h : ∀ v a b, (g v).val a b ∈ LA.Ov v) :
    ∃ k : ℕ, (liftM D g h).det ∣ LB.ϖp ^ k := by
  have key : ∀ v, ∃ k : ℕ, ∃ c : LA.K v, c ∈ LA.Ov v ∧ ((LA.ϖ v : LA.K v)) ^ k = (g v).val.det * c := fun v =>
    dvd_pow v _ (isUnit_iff_ne_zero.1 ((g v).isUnit.map Matrix.detMonoidHom)) (det_mem v (g v) (h v))
  choose k c hc e using key
  refine ⟨∑ w, k w, D.op.symm fun v => ⟨c v * (LA.ϖ v : LA.K v) ^ (∑ w, k w - k v),
    mul_mem (hc v) (pow_mem (LA.mem v).1 _)⟩, ?_⟩
  apply ext_placeComponent D
  intro v
  rw [map_mul, fv_det_liftM, map_pow, placeComponent_apply D v LB.ϖp, D.op_ϖ, placeComponent_apply D v (D.op.symm _), RingEquiv.apply_symm_apply]
  show _ = _ * (c v * _)
  rw [← mul_assoc, ← e v, ← pow_add, Nat.add_sub_cancel' (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ v))]

def liftH : MiS LA LB.m →* LB.UniformiserPowerDetMonoid where
  toFun g := ⟨liftM D g.1 (mem_integralMatrices_iff.1 g.2), det_dvd D g.1 (mem_integralMatrices_iff.1 g.2)⟩
  map_one' := by
    apply Subtype.ext
    ext a b
    apply ext_placeComponent D; intro v
    show fv D v (liftM D _ _ a b) = _
    rw [fv_liftM_apply]
    show (1 : Matrix (Fin LB.m) (Fin LB.m) (LA.K v)) a b = fv D v ((1 : LB.IntegralMatrix₂) a b)
    rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  map_mul' g h := by
    apply Subtype.ext
    show liftM D (g * h).1 (mem_integralMatrices_iff.1 (g * h).2) = liftM D g.1 (mem_integralMatrices_iff.1 g.2) * liftM D h.1 (mem_integralMatrices_iff.1 h.2)
    ext a b
    apply ext_placeComponent D; intro v
    rw [fv_liftM_apply, Matrix.mul_apply, map_sum]
    show ((g.1 v).val * (h.1 v).val) a b = _
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul, fv_liftM_apply, fv_liftM_apply]

theorem liftH_val (g : MiS LA LB.m) : ((liftH D g : LB.UniformiserPowerDetMonoid) : LB.IntegralMatrix₂) = liftM D g.1 (mem_integralMatrices_iff.1 g.2) := rfl

def xv (v : LA.V) : LB.Op := D.op.symm fun w => if w = v then ⟨LA.ϖ w, (LA.mem w).1⟩ else 1

theorem fv_xv_eq_ite (v w : LA.V) : fv D w (xv D v) = if w = v then (LA.ϖ w : LA.K w) else 1 := by
  rw [placeComponent_apply, xv, RingEquiv.apply_symm_apply]
  split_ifs <;> rfl

theorem xv_dvd_varpi (v : LA.V) : xv D v ∣ LB.ϖp := by
  refine ⟨D.op.symm fun w => if w = v then 1 else ⟨LA.ϖ w, (LA.mem w).1⟩, ?_⟩
  apply ext_placeComponent D; intro w
  rw [map_mul, fv_xv_eq_ite, placeComponent_apply D w LB.ϖp, D.op_ϖ, placeComponent_apply D w (D.op.symm _), RingEquiv.apply_symm_apply]
  split_ifs <;> simp

def dk (v : LA.V) (k : ℕ) : LB.IntegralMatrix₂ := Matrix.diagonal fun i => if (i : ℕ) < k then xv D v else 1

theorem dk_mem_Dl (v : LA.V) (k : ℕ) : dk D v k ∈ LB.IwahoriTorusMonoid := by
  refine Submonoid.subset_closure (Or.inr ⟨fun i => if (i : ℕ) < k then xv D v else 1, 1, fun i j hij => ?_,
    fun i => ?_, rfl⟩)
  · dsimp only
    by_cases hj : (j : ℕ) < k
    · rw [if_pos hj, if_pos (lt_of_le_of_lt (Fin.le_def.1 hij) hj)]
    · rw [if_neg hj]; exact one_dvd _
  · dsimp only
    rw [pow_one]; split_ifs
    · exact xv_dvd_varpi D v
    · exact one_dvd _

theorem map_diagonalLift_eq_torus (v : LA.V) (k : ℕ) : (D.φ ⟨dk D v k, dk_mem_Dl D v k⟩ : LA.G LB.m) =
    LA.tor (fun w a => if w = v ∧ (a : ℕ) < k then 1 else 0) := by
  funext w
  apply Units.ext
  ext a b
  rw [D.φ_eq]
  show fv D w (dk D v k a b) = _
  simp only [dk, Classicality.LocalDataAtPrime.tor, Matrix.diagonal_apply]
  split_ifs with h1 h2 h3 h3 <;> (try simp_all [fv_xv_eq_ite]) <;> omega

end
end DiagonalMatrixLift
end NearbyCycles
end
end
section

open scoped Classical Matrix

noncomputable section
namespace NearbyCycles
namespace TorusCentreLift
open DiagonalMatrixLift

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} {LB : ChangeOfWeight.LocalDataAtP O'} {LA : Classicality.LocalDataAtPrime p O E} (D : PhiModuleTheory.D.LocalDataDictionary O' LB LA)
  (Lc : ∀ w, EichlerShimuraIwahori.IwahoriHeckeStatements.DiscretelyValuedFieldData (LA.K w)) (hϖ : ∀ w, (Lc w).ϖ = LA.ϖ w)
include hϖ

theorem tor_eq (v : LA.V) (k : ℕ) : LA.tor (N := LB.m) (fun w a => if w = v ∧ (a : ℕ) < k then 1 else 0) =
    Pi.mulSingle v (EichlerShimuraIwahori.IwahoriHeckeStatements.uniformizerCocharacter (Lc v) LB.m k) := by
  funext w
  apply Units.ext
  ext a b
  by_cases hw : w = v
  · subst hw
    rw [Pi.mulSingle_eq_same]
    simp only [Classicality.LocalDataAtPrime.tor, EichlerShimuraIwahori.IwahoriHeckeStatements.uniformizerCocharacter, EichlerShimuraIwahori.IwahoriHeckeStatements.diagonalUnitGL, Matrix.diagonal_apply, hϖ]
    split_ifs <;> simp_all <;> rw [if_neg (by omega)] <;> rfl
  · rw [Pi.mulSingle_eq_of_ne hw]
    simp only [Classicality.LocalDataAtPrime.tor, Matrix.diagonal_apply, hw, false_and, if_false, zpow_zero, Units.val_one,
      Matrix.one_apply]

theorem liftM_center (v : LA.V) (g : LA.G LB.m) (h : ∀ w a b, (g w).val a b ∈ LA.Ov w)
    (hg : g = Pi.mulSingle v (EichlerShimuraIwahori.IwahoriHeckeStatements.uniformizerCocharacter (Lc v) LB.m LB.m)) :
    liftM D g h = Matrix.diagonal fun _ => xv D v := by
  ext a b
  apply ext_placeComponent D; intro w
  rw [fv_liftM_apply]
  subst hg
  by_cases hw : w = v
  · subst hw
    rw [Pi.mulSingle_eq_same]
    simp only [EichlerShimuraIwahori.IwahoriHeckeStatements.uniformizerCocharacter, EichlerShimuraIwahori.IwahoriHeckeStatements.diagonalUnitGL, Matrix.diagonal_apply, hϖ]
    split_ifs with hab <;> simp_all [fv_xv_eq_ite]
  · rw [Pi.mulSingle_eq_of_ne hw]
    simp only [Units.val_one, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs with hab <;> simp_all [fv_xv_eq_ite]

end

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} {LB : ChangeOfWeight.LocalDataAtP O'} {LA : Classicality.LocalDataAtPrime p O E} (D : PhiModuleTheory.D.LocalDataDictionary O' LB LA)

theorem tau_d (v : LA.V) (k : ℕ) (e : LB.Emb) (i : Fin LB.m) :
    LB.τ e (if (i : ℕ) < k then xv D v else 1) =
      LB.τ e LB.ϖp ^ (if LA.pl (D.em e) = v ∧ (i : ℕ) < k then 1 else 0) := by
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow, D.τ_eq, D.τ_eq]
  by_cases hi : (i : ℕ) < k
  · by_cases hv : LA.pl (D.em e) = v
    · rw [if_pos hi, if_pos ⟨hv, hi⟩, pow_one]
      congr 1
      have := fv_xv_eq_ite D v (LA.pl (D.em e))
      rw [if_pos hv] at this
      exact this.trans (D.op_ϖ _).symm
    · rw [if_pos hi, if_neg (fun h => hv h.1), pow_zero]
      have := fv_xv_eq_ite D v (LA.pl (D.em e))
      rw [if_neg hv] at this
      show (LA.τ (D.em e)) (fv D _ _) = 1
      rw [this, map_one]
  · rw [if_neg hi, if_neg (fun h => hi h.2), pow_zero]
    show (LA.τ (D.em e)) (fv D _ 1) = 1
    rw [map_one, map_one]

end
end TorusCentreLift
end NearbyCycles
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace NearbyCycles
namespace GenericRatioRelation

theorem norm_l {l : ℕ} [Fact l.Prime] : ‖(l : Ql l)‖ < 1 := by
  have : ((l : ℚ_[l]) : Ql l) = (l : Ql l) := map_natCast (algebraMap ℚ_[l] (Ql l)) l
  rw [← this, PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one

theorem l_mem {l : ℕ} [Fact l.Prime] {E : Cf l} {hA : ℕ} [IsLocalRing (PS E hA)] :
    ((l : ℕ) : PS E hA) ∈ maximalIdeal (PS E hA) := fun h => by
  have h1 := (h.map (MvPowerSeries.constantCoeff)).exists_right_inv
  rw [map_natCast] at h1
  obtain ⟨x, hx⟩ := h1
  have h2 : ‖(l : Ql l)‖ * ‖(x : Ql l)‖ = 1 := by
    have := congrArg (OE E).subtype hx
    rw [map_mul, map_natCast, map_one] at this
    rw [← norm_mul, show (l : Ql l) * (x : Ql l) = 1 from this, norm_one]
  have h3 : ‖(x : Ql l)‖ ≤ 1 := by exact_mod_cast x.2.2
  exact (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) norm_l h3).ne h2

theorem zpow_sum' {F ι : Type} [Field F] (t : F) (ht : t ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    t ^ (∑ i ∈ s, f i) = ∏ i ∈ s, t ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ ht, ih]

theorem inner_rel {F : Type} [Field F] (t : F) (ht : t ≠ 0) {m : ℕ} (lv : Fin m → ℤ) (w : ℤ) (hw : ∀ i, w ≤ lv i)
    (k : ℕ) (hk : k ≤ m) :
    ∏ i : Fin m, t ^ ((lv i - w).toNat * (if (i : ℕ) < k then 1 else 0)) =
      t ^ (∑ a ∈ Finset.univ.filter (fun a : Fin m => (a : ℕ) < k), lv a) * (t ^ (-w)) ^ k := by
  have e1 : ∀ i : Fin m, t ^ ((lv i - w).toNat * (if (i : ℕ) < k then 1 else 0)) =
      if (i : ℕ) < k then t ^ (lv i - w) else 1 := fun i => by
    split_ifs
    · rw [mul_one, ← zpow_natCast, Int.toNat_of_nonneg (by linarith [hw i])]
    · rw [mul_zero, pow_zero]
  rw [Finset.prod_congr rfl fun i _ => e1 i, ← Finset.prod_filter, ← zpow_sum' t ht, Finset.sum_sub_distrib,
    Finset.sum_const, Fin.card_filter_val_lt, min_eq_right hk, sub_eq_add_neg, zpow_add₀ ht, ← zpow_natCast,
    ← zpow_mul, nsmul_eq_mul]
  congr 2
  ring

theorem prod_rel {ι F : Type} [Fintype ι] [Field F] (t : ι → F) (ht : ∀ e, t e ≠ 0) {m : ℕ} (lv : ι → Fin m → ℤ)
    (w : ι → ℤ) (hw : ∀ e i, w e ≤ lv e i) (P : ι → Prop) [DecidablePred P] (k : ℕ) (hk : k ≤ m) :
    ∏ e, ∏ i : Fin m, t e ^ ((lv e i - w e).toNat * (if P e ∧ (i : ℕ) < k then 1 else 0)) =
      (∏ e ∈ Finset.univ.filter P, t e ^ (∑ a ∈ Finset.univ.filter (fun a : Fin m => (a : ℕ) < k), lv e a)) *
        (∏ e ∈ Finset.univ.filter P, t e ^ (-w e)) ^ k := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, Finset.prod_filter]
  refine Finset.prod_congr rfl fun e _ => ?_
  split_ifs with hP
  · rw [← inner_rel (t e) (ht e) (lv e) (w e) (hw e) k hk]
    simp only [hP, true_and]
  · simp [hP]

theorem ratio_ne {F : Type} [Field F] {q C x0 x1 y0 y1 : F} (hC : C ≠ 0) (hx0 : x0 ≠ 0) (hy0 : y0 ≠ 0) (a b : ℕ)
    (h : q ^ a * x1 / x0 ≠ q * (q ^ b * y1 / y0)) :
    q ^ a * (x1 * C ^ (a + 1)) / (x0 * C ^ a) ≠ q * (q ^ b * (y1 * C ^ (b + 1)) / (y0 * C ^ b)) := by
  have e1 : ∀ (x y : F) (n : ℕ), y ≠ 0 → x * C ^ (n + 1) / (y * C ^ n) = x / y * C := fun x y n hy => by
    rw [pow_succ]; field_simp
  rw [mul_div_assoc, e1 _ _ _ hx0, mul_div_assoc, e1 _ _ _ hy0]
  intro heq; apply h
  rw [mul_div_assoc, mul_div_assoc]
  apply mul_right_cancel₀ hC
  linear_combination heq

theorem genRel {F : Type} [Field F] {m : ℕ} (uI uG : ℕ → F) (q C : F) (hC : C ≠ 0)
    (hrel : ∀ k ≤ m, uI k = uG k * C ^ k) (h1 : ∀ k ≤ m, uG k ≠ 0)
    (h2 : ∀ a < m, ∀ b < m, a ≠ b → q ^ a * uG (a + 1) / uG a ≠ q * (q ^ b * uG (b + 1) / uG b)) :
    (∀ k ≤ m, uI k ≠ 0) ∧ ∀ a < m, ∀ b < m, a ≠ b → q ^ a * uI (a + 1) / uI a ≠ q * (q ^ b * uI (b + 1) / uI b) := by
  refine ⟨fun k hk => by rw [hrel k hk]; exact mul_ne_zero (h1 k hk) (pow_ne_zero _ hC), fun a ha b hb hab => ?_⟩
  rw [hrel (a + 1) ha, hrel a ha.le, hrel (b + 1) hb, hrel b hb.le]
  exact ratio_ne hC (h1 a ha.le) (h1 b hb.le) a b (h2 a ha b hb hab)

end GenericRatioRelation
end NearbyCycles
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)

noncomputable section
namespace NearbyCycles
namespace DiagonalHeckeOperatorValue
open ChangeOfWeight
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)]
  {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}

theorem genericity_diagonalLift (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (lam : LB.Emb → Fin LB.m → ℤ) (val : LB.IwahoriDoubleCoset₃ → Ql l)
    (h : IsGenericOperatorValues W lam val) (v : W.LA.V) :
    (∀ k ≤ LB.m, val (LB.cls ⟨DiagonalMatrixLift.dk W.D v k, DiagonalMatrixLift.dk_mem_Dl W.D v k⟩) *
        ∏ e ∈ Finset.univ.filter (fun e => W.LA.pl (W.D.em e) = v), (((LB.τ e LB.ϖp : O') : E) : Ql l) ^
          (∑ a ∈ Finset.univ.filter (fun a : Fin LB.m => a.val < k), lam e a.rev) ≠ 0) ∧
    ∀ a < LB.m, ∀ b < LB.m, a ≠ b →
      (Ideal.absNorm (W.pa v).asIdeal : Ql l) ^ a * (val (LB.cls ⟨DiagonalMatrixLift.dk W.D v (a + 1), DiagonalMatrixLift.dk_mem_Dl W.D v (a + 1)⟩) *
        ∏ e ∈ Finset.univ.filter (fun e => W.LA.pl (W.D.em e) = v), (((LB.τ e LB.ϖp : O') : E) : Ql l) ^
          (∑ c ∈ Finset.univ.filter (fun c : Fin LB.m => c.val < a + 1), lam e c.rev)) /
      (val (LB.cls ⟨DiagonalMatrixLift.dk W.D v a, DiagonalMatrixLift.dk_mem_Dl W.D v a⟩) *
        ∏ e ∈ Finset.univ.filter (fun e => W.LA.pl (W.D.em e) = v), (((LB.τ e LB.ϖp : O') : E) : Ql l) ^
          (∑ c ∈ Finset.univ.filter (fun c : Fin LB.m => c.val < a), lam e c.rev)) ≠
      (Ideal.absNorm (W.pa v).asIdeal : Ql l) * ((Ideal.absNorm (W.pa v).asIdeal : Ql l) ^ b *
        (val (LB.cls ⟨DiagonalMatrixLift.dk W.D v (b + 1), DiagonalMatrixLift.dk_mem_Dl W.D v (b + 1)⟩) *
        ∏ e ∈ Finset.univ.filter (fun e => W.LA.pl (W.D.em e) = v), (((LB.τ e LB.ϖp : O') : E) : Ql l) ^
          (∑ c ∈ Finset.univ.filter (fun c : Fin LB.m => c.val < b + 1), lam e c.rev)) /
      (val (LB.cls ⟨DiagonalMatrixLift.dk W.D v b, DiagonalMatrixLift.dk_mem_Dl W.D v b⟩) *
        ∏ e ∈ Finset.univ.filter (fun e => W.LA.pl (W.D.em e) = v), (((LB.τ e LB.ϖp : O') : E) : Ql l) ^
          (∑ c ∈ Finset.univ.filter (fun c : Fin LB.m => c.val < b), lam e c.rev))) :=
  h v (fun k => ⟨DiagonalMatrixLift.dk W.D v k, DiagonalMatrixLift.dk_mem_Dl W.D v k⟩) (fun k _ => DiagonalMatrixLift.map_diagonalLift_eq_torus W.D v k)

theorem diagonal_value_eq_prod_uniformiser_pow [Algebra O' (PS E hA)] (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (lam : LB.Emb → Fin LB.m → ℤ)
    (hlam : ∀ e, Antitone (lam e)) (nv : LB.IwahoriTorusMonoid → O')
    (hnvDiag : ∀ (δ : LB.IwahoriTorusMonoid) (d : Fin LB.m → LB.Op) (k : LB.Emb → Fin LB.m → ℕ), δ.1 = Matrix.diagonal d →
      (∀ e i, ∃ u : O'ˣ, LB.τ e (d i) = u * LB.τ e LB.ϖp ^ k e i) →
      nv δ = ∏ e, ∏ i, LB.τ e LB.ϖp ^ ((lam e i.rev - MinorMonomialLattice.wDet (lam e)).toNat * k e i))
    (hoe : ∀ x, algebraMap O' (PS E hA) (W.D.oe x) = MvPowerSeries.C x) (z : 𝔇.Tr l →+* Ql l)
    (hzo : ∀ o : OE E, z (𝔇.alg l (algebraMap (OE E) (PS E hA) o)) = o) (v : W.LA.V) (k : ℕ) (hk : k ≤ LB.m) :
    z (𝔇.alg l (algebraMap O' (PS E hA)
        (nv (W.e (W.P.t (LB.cls ⟨DiagonalMatrixLift.dk W.D v k, DiagonalMatrixLift.dk_mem_Dl W.D v k⟩)))))) =
      (∏ e ∈ Finset.univ.filter (fun e => W.LA.pl (W.D.em e) = v), (((LB.τ e LB.ϖp : O') : E) : Ql l) ^
          (∑ a ∈ Finset.univ.filter (fun a : Fin LB.m => a.val < k), lam e a.rev)) *
        (∏ e ∈ Finset.univ.filter (fun e => W.LA.pl (W.D.em e) = v),
          (((LB.τ e LB.ϖp : O') : E) : Ql l) ^ (-MinorMonomialLattice.wDet (lam e))) ^ k := by
  have hne : ∀ e, (((LB.τ e LB.ϖp : O') : E) : Ql l) ≠ 0 := by
    intro e h0
    have h2 : ((LB.τ e LB.ϖp : O') : E) = 0 := by exact_mod_cast h0
    rw [W.D.τ_eq] at h2
    have h3 := (map_eq_zero_iff _ (RingHom.injective (W.LA.τ (W.D.em e)).toRingHom)).1 h2
    rw [W.D.op_ϖ] at h3
    exact Units.ne_zero _ h3
  let ιO : O' →+* Ql l := E.val.toRingHom.comp O'.subtype
  have hzy : ∀ y : O', z (𝔇.alg l (algebraMap O' (PS E hA) y)) = ιO y := fun y => by
    have h1 := hoe (W.D.oe.symm y)
    rw [RingEquiv.apply_symm_apply] at h1
    rw [h1]
    have h3 := W.D.coe_integerMap_eq_algebraMap (W.D.oe.symm y)
    rw [RingEquiv.apply_symm_apply] at h3
    show _ = (((y : O') : E) : Ql l)
    rw [h3]
    exact hzo (W.D.oe.symm y)
  have hw : ∀ e (i : Fin LB.m), MinorMonomialLattice.wDet (lam e) ≤ lam e i.rev := fun e i => by
    unfold MinorMonomialLattice.wDet
    rw [dif_pos i.pos]
    exact hlam e (Fin.le_def.2 (by simp only [Fin.val_rev]; omega))
  have he : W.e (W.P.t (LB.cls ⟨DiagonalMatrixLift.dk W.D v k, DiagonalMatrixLift.dk_mem_Dl W.D v k⟩)) =
      ⟨DiagonalMatrixLift.dk W.D v k, DiagonalMatrixLift.dk_mem_Dl W.D v k⟩ :=
    DiagonalMatrixLift.φ_inj W.D (by rw [W.he]; exact (W.tcl _ _ (DiagonalMatrixLift.map_diagonalLift_eq_torus W.D v k)).trans (DiagonalMatrixLift.map_diagonalLift_eq_torus W.D v k).symm)
  have hd := hnvDiag ⟨DiagonalMatrixLift.dk W.D v k, DiagonalMatrixLift.dk_mem_Dl W.D v k⟩
    (fun i => if (i : ℕ) < k then DiagonalMatrixLift.xv W.D v else 1)
    (fun e i => if W.LA.pl (W.D.em e) = v ∧ (i : ℕ) < k then 1 else 0) rfl
    (fun e i => ⟨1, by rw [Units.val_one, one_mul]; exact TorusCentreLift.tau_d W.D v k e i⟩)
  rw [hzy, he, hd, map_prod]
  simp only [map_prod, map_pow]
  exact GenericRatioRelation.prod_rel (fun e => ιO (LB.τ e LB.ϖp)) (fun e => hne e) (fun e i => lam e i.rev)
    (fun e => MinorMonomialLattice.wDet (lam e)) hw (fun e => W.LA.pl (W.D.em e) = v) k hk

end DiagonalHeckeOperatorValue
end NearbyCycles
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open ReciprocityAssembly.A (hyperspecialSubgroup hyperspecialAtResidueCharLevel)
set_option linter.unusedVariables false

noncomputable section
namespace ChangeOfWeight
namespace CharpolyCoefficientIndex

set_option maxHeartbeats 1000000 in
theorem killingIwahoriToHyperspecial_holds : KillingIwahoriToHyperspecial := by
  intro hIw _ l _ E L _ _ q U Λ 𝒬 J hA _ O' _ _ LB 𝔇 W J' K' T lam V V₂ 𝒦₀ j z hfd hr hI hoe hlam hLnk hAnch hz
    hzo hK' hgen
  obtain ⟨V', ev, nv, e₂, hevF, hDlMi, hnvAct, hnvIw, hnv1, hnvDiag, descentField1, he₂F, hact₂⟩ := hLnk
  let Lc : ∀ v, EichlerShimuraIwahori.IwahoriHeckeStatements.DiscretelyValuedFieldData (W.LA.K v) := fun v => NearbyCycles.LocalFieldIwahoriMembership.ldC W.loc v
  let lift := NearbyCycles.DiagonalMatrixLift.liftH W.D
  let ac : NearbyCycles.DiagonalMatrixLift.MiS W.LA LB.m →* Module.End (PS E hA) V.X :=
    { toFun := fun g => ((ev.symm : V'.X →ₗ[PS E hA] V.X) ∘ₗ V'.act (lift g)) ∘ₗ (ev : V.X →ₗ[PS E hA] V'.X)
      map_one' := by ext x; simp
      map_mul' := fun g h => by ext x; simp }
  let nvI : W.P.Δ → PS E hA := fun δ => algebraMap O' (PS E hA) (nv (W.e δ))
  let tU : W.LA.V → ℕ → LB.IwahoriDoubleCoset₃ := fun v k => LB.cls ⟨NearbyCycles.DiagonalMatrixLift.dk W.D v k, NearbyCycles.DiagonalMatrixLift.dk_mem_Dl W.D v k⟩
  have key := hIw l (PS E hA) (GLq L Rank.r) (W.LA.G LB.m) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ T.P.Δ Unit (GLLines L Rank.r) U
    (fun n => 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) W.Pk.𝒟 W.P T.P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp W.e (MulEquiv.refl _) 𝔇 W.φ W.ε
    T.𝔇 T.φ T.ε LB.m W.LA.V W.LA.K Lc (MulEquiv.refl _) tU (NearbyCycles.DiagonalMatrixLift.MiS W.LA LB.m) V V₂ (ev.trans e₂) ac nvI
    𝒦₀ j z W.pat T.pat (T.generalLinearAtP₂.iot.trans W.generalLinearAtP₂.iot.symm)
    NearbyCycles.GenericRatioRelation.l_mem
    (fun v => NearbyCycles.LocalFieldIwahoriMembership.absNorm_pow (W.pa v) ((W.loc.mem (W.pa v)).2 ⟨v, rfl⟩))
    (fun g => by rw [W.kk]; exact NearbyCycles.LocalFieldIwahoriMembership.mem_iwahori_iff_forall_place₃ W.loc g)
    (fun g => by rw [T.hK, hK']; exact NearbyCycles.LocalFieldIwahoriMembership.mem_hyperspecial_iff_forall_place W.loc g)
    (fun g => by rw [T.hK]; exact Iff.of_eq (congrArg (fun S : Set (W.LA.G LB.m) => g ∈ S) T.hΔ))
    (fun g => Iff.rfl)
    (fun v k _ => (W.tcl _ _ (NearbyCycles.DiagonalMatrixLift.map_diagonalLift_eq_torus W.D v k)).trans (NearbyCycles.TorusCentreLift.tor_eq (LB := LB) Lc (fun w => rfl) v k))
    (fun i x => (he₂F i (ev x)).trans (hevF i x))
    (fun g i x hx => by
      show ev.symm (V'.act (lift g) (ev x)) ∈ V.F i
      rw [← hevF, LinearEquiv.apply_symm_apply]
      exact V'.stab i _ _ ((hevF i x).2 hx))
    (fun δ' g hδ x => by
      show V₂.act δ' (e₂ (ev x)) = e₂ (ev (ev.symm (V'.act (lift g) (ev x))))
      rw [LinearEquiv.apply_symm_apply]
      refine hact₂ δ' (lift g) (fun v a b => ?_) (ev x)
      rw [hδ]
      exact (NearbyCycles.DiagonalMatrixLift.fv_liftM_apply W.D g.1 _ v a b).symm)
    (fun δ g hδ x => by
      have hlift : (lift g : LB.UniformiserPowerDetMonoid) = ⟨(W.e δ).1, hDlMi (W.e δ)⟩ := by
        apply Subtype.ext
        rw [NearbyCycles.DiagonalMatrixLift.liftH_val]
        ext a b
        apply NearbyCycles.DiagonalMatrixLift.ext_placeComponent W.D
        intro v
        refine (NearbyCycles.DiagonalMatrixLift.fv_liftM_apply W.D g.1 (NearbyCycles.DiagonalMatrixLift.mem_integralMatrices_iff.1 g.2) v a b).trans ?_
        have := W.D.φ_eq (W.e δ) v a b
        rw [W.he δ, hδ] at this
        exact this
      calc ac g x = ev.symm (V'.act (lift g) (ev x)) := rfl
        _ = ev.symm (V'.act ⟨(W.e δ).1, hDlMi (W.e δ)⟩ (ev x)) := by rw [hlift]
        _ = ev.symm (algebraMap O' (PS E hA) (nv (W.e δ)) • ev (V.act (W.e δ) x)) := by
          rw [hnvAct (W.e δ) (hDlMi (W.e δ)) x]
        _ = nvI δ • V.act (W.e δ) x := by rw [LinearEquiv.map_smul, LinearEquiv.symm_apply_apply])
    (fun δ δ' h => by
      show algebraMap O' (PS E hA) (nv (W.e δ)) = algebraMap O' (PS E hA) (nv (W.e δ'))
      congr 1
      rw [W.cls] at h
      have hq : Relation.EqvGen LB.DcR (W.e δ) (W.e δ') := Quot.eqvGen_exact h
      suffices hs : ∀ a b, Relation.EqvGen LB.DcR a b → nv a = nv b from hs _ _ hq
      intro a b hab
      induction hab with
      | rel a b hab =>
        obtain ⟨k, hk, k', hk', e⟩ := hab
        have eb : b = ⟨k, Submonoid.subset_closure (Or.inl hk)⟩ * a * ⟨k', Submonoid.subset_closure (Or.inl hk')⟩ :=
          Subtype.ext e
        rw [eb, hnvIw _ _ _ hk hk']
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)
    (by
      show algebraMap O' (PS E hA) (nv (W.e 1)) = 1
      rw [map_one W.e, hnv1, map_one])
    (fun v g hg => by
      have hlift : ((lift g : LB.UniformiserPowerDetMonoid) : LB.IntegralMatrix₂) = Matrix.diagonal fun _ => NearbyCycles.DiagonalMatrixLift.xv W.D v :=
        NearbyCycles.TorusCentreLift.liftM_center W.D Lc (fun w => rfl) v g.1 _ hg
      obtain ⟨c, N, hc, hact⟩ := descentField1 (NearbyCycles.DiagonalMatrixLift.xv W.D v) (hlift ▸ (lift g).2)
      refine ⟨algebraMap O' (PS E hA) c, N, ?_, fun x => ?_⟩
      · have := map_dvd (algebraMap O' (PS E hA)) hc
        rwa [map_pow, map_natCast] at this
      · show ev.symm (V'.act (lift g) (ev x)) = _
        have e3 : lift g = ⟨_, hlift ▸ (lift g).2⟩ := Subtype.ext hlift
        rw [e3, hact, LinearEquiv.map_smul, LinearEquiv.symm_apply_apply])
    (hAnch V j) hz
  intro r hr'
  have hne : ∀ e, (((LB.τ e LB.ϖp : O') : E) : Ql l) ≠ 0 := by
    intro e h0
    have h2 : ((LB.τ e LB.ϖp : O') : E) = 0 := by exact_mod_cast h0
    rw [W.D.τ_eq] at h2
    have h3 := (map_eq_zero_iff _ (RingHom.injective (W.LA.τ (W.D.em e)).toRingHom)).1 h2
    rw [W.D.op_ϖ] at h3
    exact Units.ne_zero _ h3
  let Cv : W.LA.V → Ql l := fun v => ∏ e ∈ Finset.univ.filter (fun e => W.LA.pl (W.D.em e) = v),
    (((LB.τ e LB.ϖp : O') : E) : Ql l) ^ (-MinorMonomialLattice.wDet (lam e))
  have hC : ∀ v, Cv v ≠ 0 := fun v => Finset.prod_ne_zero_iff.2 fun e _ => zpow_ne_zero _ (hne e)
  have hfin := fun v => NearbyCycles.GenericRatioRelation.genRel (m := LB.m)
    (fun k => z (𝔇.alg l (nvI (W.P.t (tU v k))) * 𝔇.utT l (tU v k)))
    (fun k => z (𝔇.utT l (tU v k)) * ∏ e ∈ Finset.univ.filter (fun e => W.LA.pl (W.D.em e) = v),
      (((LB.τ e LB.ϖp : O') : E) : Ql l) ^ (∑ a ∈ Finset.univ.filter (fun a : Fin LB.m => a.val < k), lam e a.rev))
    (Ideal.absNorm (W.pa v).asIdeal : Ql l) (Cv v) (hC v)
    (fun k hk => (map_mul z _ _).trans ((congrArg (· * z (𝔇.utT l (tU v k)))
      (NearbyCycles.DiagonalHeckeOperatorValue.diagonal_value_eq_prod_uniformiser_pow W lam hlam nv hnvDiag hoe z hzo v k hk)).trans
        ((mul_right_comm _ _ _).trans (congrArg (· * _) (mul_comm _ _)))))
    (NearbyCycles.DiagonalHeckeOperatorValue.genericity_diagonalLift W lam (fun s => z (𝔇.utT l s)) hgen v).1
    (NearbyCycles.DiagonalHeckeOperatorValue.genericity_diagonalLift W lam (fun s => z (𝔇.utT l s)) hgen v).2
  exact key (fun v => (hfin v).1) (fun v => (hfin v).2) r hr'

end CharpolyCoefficientIndex
end ChangeOfWeight
end
end
