import Gln.GaussianModel.Ramanujan.Automorphic.Lattice.Basic
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.Ideal.Quotient.Index
import Mathlib.LinearAlgebra.Quotient.Pi

noncomputable section
namespace RamanujanBound.Lat
open IsLocalRing
open scoped MatrixGroups
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] {n : ℕ}
  {A B C : Lat O K n} {g : GL (Fin n) K} {a : ℤ} {μ : Fin n → ℤ}

abbrev Quot (A B : Lat O K n) := B.sub ⧸ A.sub.comap B.sub.subtype

def index (A B : Lat O K n) : ℕ := (Module.length O (Quot A B)).toNat

def level (A : Lat O K n) : ℤ := index (std O K n) A - index A (std O K n)

theorem length_add (p : A ≤ B) (q : B ≤ C) : Module.length O (Quot A C) = Module.length O (Quot A B) + Module.length O (Quot B C) := by
  refine Module.length_eq_add_of_exact (Submodule.mapQ _ _ (Submodule.inclusion q) fun _ h => h)
    (Submodule.factor (Submodule.comap_mono p)) ((injective_iff_map_eq_zero _).2 ?_) (Submodule.factor_surjective _) ?_
  · rintro ⟨x⟩ h
    exact (Submodule.Quotient.mk_eq_zero _).2 ((Submodule.Quotient.mk_eq_zero (A.sub.comap C.sub.subtype)).1 h)
  · rintro ⟨x⟩
    refine ⟨fun h => ⟨Submodule.Quotient.mk ⟨x, (Submodule.Quotient.mk_eq_zero (B.sub.comap C.sub.subtype)).1 h⟩, rfl⟩, ?_⟩
    rintro ⟨⟨y⟩, e⟩
    exact e ▸ (Submodule.Quotient.mk_eq_zero _).2 y.2

theorem length_smul : Module.length O (Quot (g • A) (g • B)) = Module.length O (Quot A B) := by
  let e : B.sub ≃ₗ[O] (g • B).sub := (DistribMulAction.toLinearEquiv O (Fin n → K) g).submoduleMap B.sub
  refine (Submodule.Quotient.equiv _ _ e ?_).length_eq.symm
  ext x
  exact (Submodule.mem_map_equiv ..).trans (mem_smul (g := g) (A := A) (x := x.1)).symm

theorem length_diag (μ : Fin n → ℕ) : Module.length O (Quot (diag O K fun i => μ i) (std O K n)) = (∑ i, μ i : ℕ) := by
  let b : Module.Basis (Fin n) O (std O K n).sub := (Pi.basisFun K (Fin n)).restrictScalars O
  have h (x i) : x.1 i = algebraMap O K (b.equivFun x i) := ((Pi.basisFun K (Fin n)).restrictScalars_repr_apply O x i).symm
  suffices e : (Submodule.pi .univ fun i => Ideal.span {unif O ^ μ i}).map b.equivFun.symm.toLinearMap =
      (diag O K fun i => μ i).sub.comap (std O K n).sub.subtype by
    rw [← (Submodule.Quotient.equiv _ _ b.equivFun.symm e).length_eq, (Submodule.quotientPi _).length_eq, Module.length_pi_of_fintype, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Ideal.span_singleton_pow, ← (irreducible_unif O).maximalIdeal_eq, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  ext x
  refine (Submodule.mem_map_equiv ..).trans (Iff.trans (forall_congr' fun i => ?_) (mem_diag (x := x.1)).symm)
  simp only [Set.mem_univ, true_imp_iff, SetLike.mem_coe, Ideal.mem_span_singleton', RingHom.mem_range, zpow_neg, h,
    Units.eq_inv_mul_iff_mul_eq]
  simp [unifUnit, ← map_pow, ← map_mul, mul_comm]

theorem length_inf : Module.length O (Quot (A ⊓ B) B) = Module.length O (Quot A B) :=
  (Submodule.quotEquivOfEq _ _ (by simp)).length_eq

theorem length_eq (A B : Lat O K n) : Module.length O (Quot A B) = index A B := by
  obtain ⟨a, l⟩ := exists_scale_le B (A ⊓ B)
  have := length_add l inf_le_right
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (GL (Fin n) K) (std O K n) B
  have e : (std O K n).scale a = diag O K fun _ => a := by simpa using scale_diag (O := O) (K := K) (μ := (0 : Fin n → ℤ)) (a := a)
  rw [← smul_scale, length_smul, e, length_diag, length_inf] at this
  exact (ENat.natCast_toNat fun t => ENat.natCast_ne_top _ (this.trans (by rw [t, add_top]))).symm

theorem index_add (p : A ≤ B) (q : B ≤ C) : index A C = index A B + index B C := by
  simpa only [length_eq, ← Nat.cast_add, Nat.cast_inj] using length_add p q

theorem index_inf : index (A ⊓ B) B = index A B := congrArg ENat.toNat length_inf
@[simp] theorem index_smul : index (g • A) (g • B) = index A B := congrArg ENat.toNat length_smul
@[simp] theorem level_std : (std O K n).level = 0 := sub_self _

theorem level_eq_add (h : A ≤ B) : B.level = A.level + index A B := by
  have key {C D : Lat O K n} (l : C ≤ std O K n ⊓ D) : D.level = index C D - index C (std O K n) := by
    rw [index_add l inf_le_right, index_add l inf_le_left, index_inf, inf_comm, index_inf, level]; omega
  rw [key (inf_le_inf_left _ h), key (le_refl (_ ⊓ A)), index_add inf_le_right h]; omega

theorem level_strictMono : StrictMono (level : Lat O K n → ℤ) := fun A B h => by
  have : index A B ≠ 0 := fun z => h.not_ge <| Submodule.comap_subtype_eq_top.1 <| Submodule.Quotient.subsingleton_iff.1 <|
    (Module.length_eq_zero_iff (R := O)).1 (by rw [length_eq, z]; rfl)
  have := level_eq_add h.le
  omega

theorem level_mono (h : A ≤ B) : A.level ≤ B.level := level_strictMono.monotone h
theorem eq_of_level_le (h : A ≤ B) (l : B.level ≤ A.level) : A = B := h.eq_of_not_lt fun s => (level_strictMono s).not_ge l

theorem level_sup_add_inf (A B : Lat O K n) : (A ⊔ B).level + (A ⊓ B).level = A.level + B.level := by
  have : index (A ⊓ B) A = index B (A ⊔ B) := congrArg ENat.toNat (LinearMap.quotientInfEquivSupQuotient A.sub B.sub).length_eq
  have := level_eq_add (inf_le_left (a := A) (b := B))
  have := level_eq_add (le_sup_right (a := A) (b := B))
  omega

theorem level_smul (g : GL (Fin n) K) (A : Lat O K n) : (g • A).level = (g • std O K n).level + A.level := by
  have key {C D : Lat O K n} (l : C ≤ D) : (g • D).level - D.level = (g • C).level - C.level := by
    rw [level_eq_add l, level_eq_add (smul_le_smul.2 l), index_smul]; omega
  have := (key (inf_le_left (a := A) (b := std O K n))).trans (key inf_le_right).symm
  rw [level_std] at this
  omega

@[simp] theorem level_diag : (diag O K μ).level = -∑ i, μ i := by
  have nat (μ : Fin n → ℕ) : (diag O K fun i => μ i).level = -∑ i, (μ i : ℤ) := by
    have := level_eq_add ((diag_le_diag (O := O) (K := K) (μ := fun i => μ i) (ν := 0)).2 fun i => by simp)
    rw [diag_zero, level_std, index, length_diag, ENat.toNat_natCast, Nat.cast_sum] at this
    omega
  have := level_smul (torus fun i => unifUnit O K ^ ((-μ i).toNat : ℤ)) (diag O K μ)
  rw [← diag, nat, diag, ← mul_smul, ← map_mul] at this
  have e (i) : ((-μ i).toNat : ℤ) + μ i = (μ i).toNat := by omega
  simp only [Pi.mul_def, ← zpow_add, e] at this
  rw [← diag, ← diag, nat] at this
  simp only [← e, Finset.sum_add_distrib] at this
  omega

@[simp] theorem level_scale : (A.scale a).level = A.level - n * a := by
  rw [scale_eq, level_smul, ← diag]; simp; omega

theorem det_of_smul_std (e : g • std O K n = std O K n) : ∃ u : Oˣ, g.det = u.map (algebraMap O K).toMonoidHom := by
  obtain ⟨k, rfl⟩ := smul_std_eq.1 e
  exact ⟨k.det, Matrix.GeneralLinearGroup.map_det ..⟩

variable (O) in
theorem exists_det (g : GL (Fin n) K) : ∃ u : Oˣ, g.det = u.map (algebraMap O K).toMonoidHom * unifUnit O K ^ (-(g • std O K n).level) := by
  obtain ⟨h, μ, p, q⟩ := exists_adapted (std O K n) (g • std O K n)
  obtain ⟨u, hu⟩ := det_of_smul_std p
  obtain ⟨w, hw⟩ := det_of_smul_std (O := O) (g := (h * torus fun i => unifUnit O K ^ μ i)⁻¹ * g) (by simp [mul_smul, ← q, diag])
  have (s : Finset (Fin n)) : unifUnit O K ^ ∑ i ∈ s, μ i = ∏ i ∈ s, unifUnit O K ^ μ i := by
    induction s using Finset.induction <;> simp [zpow_add, *]
  refine ⟨u * w, ?_⟩
  rw [← q, level_smul, p, map_mul, ← hu, ← hw]
  simp only [level_std, level_diag, zero_add, neg_neg, this, ← det_torus, map_mul, map_inv]
  rw [mul_right_comm, mul_inv_cancel_left]

@[simp] theorem level_sl_smul (γ : SL(n, K)) : (γ • A).level = A.level := by
  obtain ⟨u, e⟩ := exists_det O γ.toGL
  rw [Matrix.SpecialLinearGroup.coeToGL_det, eq_comm] at e
  have p := (zpow_mem_range (O := O) (K := K) (a := -(γ.toGL • std O K n).level)).1 ⟨u⁻¹.1, by rw [← inv_eq_of_mul_eq_one_right e]; rfl⟩
  rw [zpow_neg, mul_inv_eq_one] at e
  have q := zpow_mem_range.1 ⟨u.1, congrArg Units.val e⟩
  rw [sl_smul, level_smul]
  omega

theorem le_of_le_sup_scale (h : A ≤ B ⊔ A.scale 1) : A ≤ B := by
  have (a : ℕ) : A ≤ B ⊔ A.scale a := by
    induction a with
    | zero => simp
    | succ a ih =>
      have := (scale_le_scale (a := 1)).2 ih
      rw [scale_sup, scale_scale] at this
      exact h.trans (sup_le le_sup_left (this.trans (sup_le_sup_right (by simpa using scale_anti (A := B) zero_le_one) _)))
  obtain ⟨a, l⟩ := exists_scale_le A B
  exact (this a).trans (sup_le le_rfl l)

variable [Finite (ResidueField O)]

instance (A B : Lat O K n) : Finite (Quot A B) := by
  obtain ⟨a, l⟩ := exists_scale_le B A
  have : Finite (O ⧸ maximalIdeal O) := ‹Finite (ResidueField O)›
  have := Ideal.finite_quotient_pow (IsNoetherian.noetherian (maximalIdeal O)) a
  have := Submodule.finite_quotient_smul (maximalIdeal O ^ a) (Module.Finite.fg_top (R := O) (M := B.sub))
  refine .of_surjective _ (Submodule.factor_surjective (p := maximalIdeal O ^ a • ⊤) ?_)
  rw [(irreducible_unif O).maximalIdeal_eq, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  rintro _ ⟨x, -, rfl⟩
  simpa [mem_scale, unifUnit, ← map_pow] using scale_le_iff.1 l x.2

def iccIso (h : A ≤ B) : Set.Icc A B ≃o Submodule O (Quot A B) :=
  .trans (β := Set.Ici (A.sub.comap B.sub.subtype)) {
    toFun C := ⟨C.1.sub.comap B.sub.subtype, Submodule.comap_mono C.2.1⟩
    invFun W :=
      have l : A.sub ≤ W.1.map B.sub.subtype := fun x m => ⟨⟨x, h m⟩, W.2 m, rfl⟩
      have := Submodule.IsLattice.of_le_of_isLattice_of_fg K l ((IsNoetherian.noetherian _).map _)
      ⟨⟨W.1.map B.sub.subtype⟩, l, Submodule.map_subtype_le ..⟩
    left_inv C := Subtype.ext <| Lat.ext <| (Submodule.map_comap_subtype ..).trans (inf_eq_right.2 C.2.2)
    right_inv W := Subtype.ext (Submodule.comap_map_eq_of_injective B.sub.injective_subtype _)
    map_rel_iff' {C D} := ⟨fun l x m => @l ⟨x, C.2.2 m⟩ m, fun l _ m => l m⟩ } (Submodule.comapMkQRelIso _).symm

instance : LocallyFiniteOrder (Lat O K n) := .ofFiniteIcc fun A B => by
  by_cases h : A ≤ B
  · exact Finite.of_equiv _ (iccIso h).toEquiv.symm
  · simp [h]

def between (A B : Lat O K n) (l : ℤ) : Finset (Lat O K n) := {C ∈ Finset.Icc A B | C.level = l}

def up (j : ℕ) (A : Lat O K n) : Finset (Lat O K n) := between A (A.scale (-1)) (A.level + j)

def down (j : ℕ) (A : Lat O K n) : Finset (Lat O K n) := between (A.scale 1) A (A.level - j)

variable {j k : ℕ}

theorem mem_between : C ∈ between A B a ↔ A ≤ C ∧ C ≤ B ∧ C.level = a := by simp [between, and_assoc]
theorem mem_up : B ∈ up j A ↔ A ≤ B ∧ B.scale 1 ≤ A ∧ B.level = A.level + j := by rw [up, mem_between, scale_le_iff]
theorem mem_down : A ∈ down j B ↔ B ∈ up j A := by rw [down, mem_between, mem_up]; grind
@[simp] theorem smul_mem_up : g • B ∈ up j (g • A) ↔ B ∈ up j A := by
  rw [mem_up, mem_up, level_smul g A, level_smul g B, ← smul_scale]; simp [add_assoc]

theorem down_eq_up (h : j + k = n) : down j A = up k (A.scale 1) := by simp [up, down]; congr 1; omega

@[simp] theorem up_zero : up 0 A = {A} := Finset.eq_singleton_iff_unique_mem.2
  ⟨mem_up.2 ⟨le_rfl, by simpa using scale_anti (A := A) zero_le_one, by simp⟩, fun _ m =>
    (eq_of_level_le (mem_up.1 m).1 (by simp [(mem_up.1 m).2.2])).symm⟩

@[simp] theorem down_zero : down 0 A = {A} := by ext; simp [mem_down, eq_comm]
@[simp] theorem up_top : up n A = {A.scale (-1)} := by simpa using (down_eq_up (A := A.scale (-1)) (zero_add n)).symm
@[simp] theorem down_top : down n A = {A.scale 1} := by simpa using down_eq_up (A := A) (add_zero n)

theorem up_of_lt (h : n < j) : up j A = ∅ := Finset.eq_empty_of_forall_notMem fun B m => by
  obtain ⟨-, l, e⟩ := mem_up.1 m
  have := level_mono l
  rw [level_scale] at this
  omega

theorem down_of_lt (h : n < j) : down j A = ∅ := by ext; simp [mem_down, up_of_lt h]

end RamanujanBound.Lat
