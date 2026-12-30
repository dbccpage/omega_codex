import Gln.Reciprocity.FontaineMazur.WittVectors.Teichmuller
import Mathlib.RingTheory.WittVector.Identities

noncomputable section

open NumberField Function Discrete CatZeroCone EuclideanCone ModP DigitProfile Filter Topology
  Module LatticeBox FiltrationCone LocalFrame ResiduePoint ParabolicBundle LimitBundleFiltration
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Witt

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}

variable {P : ResiduePoint (𝓞 F)} {ν : ℝ≥0} {L : ℕ} {β : Type} {Z : SampleSpace → β}
  {V U Y : SampleSpace → ℤ} {X X' T T' : SampleSpace → Fin L → 𝓞 F} {i n : A} {B B' : LocalPairing A P}

variable (P Z i n) in
structure IsInverse : Prop where
  opposite : IsOpposite (P.red i) (P.red n)
  acute : ∀ (x : A) [IsCentered x], DependsOnVar x Z → 0 ≤ ⟪x, n⟫

variable (A) in
theorem exists_inverse (hν : 0 < ν) (hY : UniformMod one (P.p ^ L) Y Z) :
    ∃ n, IsInverse P Z (stack A P.p ν (diag F L Y)) n := by
  obtain ⟨n, opposite, acute, -⟩ := (isWindowSum P L hν).exists_isOpposite (Φ := frame A P) hY
  exact ⟨n, (stack_diag A hν hY).2 ▸ opposite, acute⟩

theorem acute (h : Full A P.p ν X) (h' : Full A P.p ν T) : 0 ≤ ⟪stack A P.p ν X, stack A P.p ν T⟫ :=
  h'.inner_digitPoint_nonneg (FiltrationCone.dependsOnVar_digitPoint.isFinitelySupported h.isLocal)

theorem IsInverse.splits (inv : IsInverse P Z i n) (h : Full A P.p ν X) (h' : Full A P.p ν T)
    (same : P.red (stack A P.p ν T) = P.red i) (on_Z : X.FactorsThrough Z) :
    Splits (stack A P.p ν T) n (stack A P.p ν X) :=
  ((isOpposite_of_red (same ▸ inv.opposite)).inner_add_inner_nonpos _).antisymm
    (add_nonneg (Witt.acute h h') (inv.acute _ (FiltrationCone.dependsOnVar_digitPoint.mono on_Z)))

theorem IsInverse.eliminate (inv : IsInverse P Z i n) (h : Full A P.p ν X) (h' : Full A P.p ν T)
    (same : P.red (stack A P.p ν T) = P.red i) (apart : ⟪P.red (stack A P.p ν X), P.red i⟫ ≤ 0)
    (c : Fin L → 𝓞 F) (on_Z : (X + c • T).FactorsThrough Z) :
    Full A P.p ν (X + c • T) ∧ stack A P.p ν (X + c • T) = stack A P.p ν X ∔ stack A P.p ν T ∔ n ∧
      P.PreservesInner (stack A P.p ν X) (stack A P.p ν T) ∧
      P.PreservesInner (stack A P.p ν X ∔ stack A P.p ν T) n := by
  rw [← same] at apart
  obtain ⟨full, eq⟩ := translate h h' c ((P.inner_le_inner_red ..).trans apart)
  have opposite := same ▸ inv.opposite
  have line := isOpposite_of_red opposite
  have splits := inv.splits full h' same on_Z
  rw [← eq]
  exact ⟨full, (splits.coneAdd_coneAdd_eq_self line).symm, apart.trans (Witt.acute h h'),
    preservesInner_of_splits opposite.symm (splits.coneAdd line line.splits_left).symm⟩

variable (B ν X X') in
structure Agree : Prop where
  left : Full A P.p ν X
  right : Full A P.p ν X'
  same : B.SamePairing (stack A P.p ν X) (stack A P.p ν X')

theorem Agree.refl (h : Full A P.p ν X) : Agree ν X X B := ⟨h, h, fun _ => rfl⟩

variable (ν T B) in
structure Negligible : Prop where
  isLocal : IsLocal T
  agree : ∀ {V}, UniformMod one (P.p ^ L) V → Agree ν (diag F L V + T) (diag F L V) B

variable (P ν L) in
def deep (δ : ℝ≥0) : AddSubgroup (Fin L → 𝓞 F) :=
  .closure (teich P.p L '' {s | s ≠ 0 → (δ : ℝ) ≤ P.p ^ (L - 1) * ν * P.ideal.ord (s : F)})

section

variable (hν : 0 < ν)
include hν

theorem Agree.eliminate (hX : Agree ν X X' B) (hT : Agree ν T (diag F L Y) B)
    (hY : UniformMod one (P.p ^ L) Y Z)
    (apart : ⟪P.red (stack A P.p ν X'), P.red (stack A P.p ν (diag F L Y))⟫ ≤ 0) (c c' : Fin L → 𝓞 F)
    {R R'} (eq : X + c • T = R) (eq' : X' + c' • diag F L Y = R') (on_Z : R.FactorsThrough Z)
    (on_Z' : R'.FactorsThrough Z) : Agree ν R R' B := by
  subst eq eq'
  obtain ⟨n, inv⟩ := exists_inverse A hν hY
  obtain ⟨full, eq, first, second⟩ :=
    inv.eliminate hX.left hT.left hT.same.red_eq (hX.same.red_eq ▸ apart) c on_Z
  obtain ⟨full', eq', first', second'⟩ := inv.eliminate hX.right hT.right rfl apart c' on_Z'
  have middle : P.PreservesInner (stack A P.p ν X') (stack A P.p ν T) :=
    le_trans (hT.same.red_eq ▸ apart) (acute hX.right hT.left)
  refine ⟨full, full', ?_⟩
  rw [eq, eq']
  refine .coneAdd (fun y => ?_) second second'
  rw [hX.same.coneAdd first middle y, coneAdd_comm, hT.same.coneAdd middle.symm first'.symm y,
    coneAdd_comm]

theorem negligible_teich {δ : ℝ≥0} (hδ : δ ≠ 0) {s : 𝓞 F}
    (le : s ≠ 0 → (δ : ℝ) ≤ P.p ^ (L - 1) * ν * P.ideal.ord (s : F)) (hU : IsLocal U) :
    Negligible ν (teich P.p L s • diag F L U) (P.scaledPairing A hδ) := by
  refine ⟨hU.comp fun n j => teich P.p L s j * n, fun {V} hV => ?_⟩
  obtain ⟨Y, hY, -⟩ := hV.exists_independent (hV.isLocal.prodMk hU)
  have on_V := factorsThrough_pair_left V U
  have on_U := factorsThrough_pair_right V U
  have joint := hV.prodMk (hY.add_left on_U) on_V
  refine Agree.eliminate hν ⟨full_form A hν joint _, (stack_diag A hν hV).1, teichmuller hν joint hδ le⟩
    (.refl (stack_diag A hν hY).1) hY (apart_stacks hν (hV.prodMk hY on_V)) (-teich P.p L s) 0 ?_ (by simp)
    (fun _ _ eq => ?_) fun _ _ eq => ?_
  · funext o j; simp [diag]; ring
  all_goals funext j; simp [diag, on_V eq, on_U eq]

theorem Negligible.agree_add (h : Negligible ν T B) (h' : Negligible ν T' B')
    (hV : UniformMod one (P.p ^ L) V) : Agree ν (diag F L V + T' + T) (diag F L V + T') B := by
  obtain ⟨Y, hY, -⟩ := hV.exists_independent (hV.isLocal.prodMk (h.isLocal.prodMk h'.isLocal))
  have joint := (hV.prodMk hY (factorsThrough_pair_left ..)).pair_add_smul (-1)
  have shifted := h'.agree joint.fst
  refine Agree.eliminate hν (.refl shifted.left) (h.agree hY.unconditional) hY
    (shifted.same.red_eq ▸ apart_stacks hν joint) 1 1 ?_ ?_ (fun _ _ eq => ?_) fun _ _ eq => ?_
  · funext o j; simp [diag]; ring
  · funext o j; simp [diag]; ring
  all_goals
    simp only [Prod.ext_iff] at eq
    funext j
    simp [diag, eq]

theorem Negligible.add (h' : Negligible ν T' B) (h : Negligible ν T B) : Negligible ν (T' + T) B :=
  ⟨h'.isLocal.add h.isLocal, fun hV => by
    have step := h.agree_add hν h' hV
    rw [← add_assoc]
    exact ⟨step.left, (h'.agree hV).right, fun y => (step.same y).trans ((h'.agree hV).same y)⟩⟩

theorem negligible_zero : Negligible ν (0 : SampleSpace → Fin L → 𝓞 F) B :=
  ⟨.const _, fun hV => by simpa using Agree.refl (stack_diag A hν hV).1⟩

variable (A) in
theorem negligible {δ : ℝ≥0} (hδ : δ ≠ 0) (hT : IsLocal T) (mem : ∀ o, T o ∈ deep P ν L δ) :
    Negligible ν T (P.scaledPairing A hδ) := by
  classical
  have multiple {b} (hb : b ∈ deep P ν L δ) :
      ∀ {U}, IsLocal U → Negligible ν (b • diag F L U) (P.scaledPairing A hδ) := by
    induction hb using AddSubgroup.closure_induction with
    | mem b hb => obtain ⟨s, le, rfl⟩ := hb; exact negligible_teich hν hδ le
    | zero => intro U _; simpa using negligible_zero hν
    | add b b' _ _ h h' => intro U hU; rw [add_smul]; exact (h hU).add hν (h' hU)
    | neg b _ h =>
      intro U hU
      convert h (hU.comp (-·)) using 1
      funext o j; simp [diag]
  have sum : T = ∑ b ∈ hT.finite_range.toFinset, b • diag F L ((fun t => if t = b then 1 else 0) ∘ T) := by
    funext o j; simp [diag]
  rw [sum]
  refine Finset.sum_induction _ (Negligible ν · _) (fun _ _ h => h.add hν) (negligible_zero hν)
    fun b hb => multiple ?_ (hT.comp _)
  obtain ⟨o, rfl⟩ := hT.finite_range.mem_toFinset.1 hb
  exact mem o

end

def ghost {p : ℕ} [Fact p.Prime] (L : ℕ) (x : WittVector p (𝓞 F)) : Fin L → 𝓞 F :=
  fun j => WittVector.ghostComponent (L - 1 - j) x

variable (P ν L) in
def IsDeep (δ : ℝ≥0) (x : WittVector P.p (𝓞 F)) : Prop := ∀ i < L, (∃ s, s ^ P.p ^ i = x.coeff i) ∧
  (x.coeff i ≠ 0 → (δ : ℝ) ≤ P.p ^ (L - 1 - i) * ν * P.ideal.ord ((x.coeff i : 𝓞 F) : F))

theorem ghost_mem {ζ : 𝓞 F} (hζ : IsPrimitiveRoot ζ (P.p ^ L)) {δ x} (h : IsDeep P ν L δ x) :
    ghost L x ∈ deep P ν L δ := by
  have one_lt := P.prime.out.one_lt
  have sum : ghost L x = ∑ i ∈ .range L, fun j : Fin L =>
      if i ≤ L - 1 - j then (P.p : 𝓞 F) ^ i * x.coeff i ^ P.p ^ (L - 1 - j - i) else 0 := by
    funext j
    rw [ghost, WittVector.ghostComponent_apply, aeval_wittPolynomial, Finset.sum_apply, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext i; have := j.2; simp; omega) fun _ _ => rfl
  rw [sum]
  refine sum_mem fun i hi => ?_
  rw [Finset.mem_range] at hi
  obtain ⟨⟨s, root⟩, le⟩ := h i hi
  obtain ⟨ω, hω⟩ : ∃ ω : 𝓞 F, IsPrimitiveRoot ω (P.p ^ i) :=
    ⟨_, hζ.pow (by positivity) (pow_sub_mul_pow _ hi.le).symm⟩
  have roots (a : ℕ) : (ω ^ a * s) ^ P.p ^ i = x.coeff i := by
    rw [mul_pow, pow_right_comm, hω.pow_eq_one, one_pow, one_mul, root]
  have mem : ∑ a ∈ .range (P.p ^ i), teich P.p L (ω ^ a * s) ∈ deep P ν L δ :=
    sum_mem fun a _ => AddSubgroup.subset_closure ⟨_, fun ne => by
      rw [← roots a] at le
      generalize ω ^ a * s = t at *
      refine (le (pow_ne_zero _ ne)).trans_eq ?_
      rw [← pow_sub_mul_pow (P.p : ℝ) (show i ≤ L - 1 by omega)]
      simp; ring, rfl⟩
  convert mem using 1
  funext j
  simp only [Finset.sum_apply, teich]
  generalize L - 1 - j = m
  split_ifs with low
  · simp [← pow_mul_pow_sub P.p low, pow_mul, roots]
  · have hω' := hω.pow (by positivity) (pow_mul_pow_sub _ (not_le.1 low).le).symm
    have ne := hω'.ne_one (Nat.one_lt_pow (by omega) one_lt)
    have zero := geom_sum_mul (ω ^ P.p ^ m) (P.p ^ i)
    rw [pow_right_comm, hω.pow_eq_one, one_pow, sub_self] at zero
    simp only [mul_pow, pow_right_comm ω _ (P.p ^ m), ← Finset.sum_mul,
      (mul_eq_zero.1 zero).resolve_right (sub_ne_zero.2 ne), zero_mul]

variable (A) in
theorem congruence (hν : 0 < ν) {ζ : 𝓞 F} (hζ : IsPrimitiveRoot ζ (P.p ^ L))
    (hV : UniformMod one (P.p ^ L) V) {x x' : SampleSpace → WittVector P.p (𝓞 F)} (hx : IsLocal x)
    (hx' : IsLocal x') {δ δ' : ℝ≥0} (hδ : δ ≠ 0) (hδ' : δ' ≠ 0) (h : ∀ o, IsDeep P ν L δ (x o))
    (h' : ∀ o, IsDeep P ν L δ' (x' o)) :
    Full A P.p ν (fun o => ghost L ((V o : WittVector P.p (𝓞 F)) + x' o + x o)) ∧ Full A P.p ν (fun o => ghost L ((V o : WittVector P.p (𝓞 F)) + x' o)) ∧
    ∀ y, (limitLatticePairing P.ideal).pair y (δ • stack A P.p ν fun o => ghost L ((V o : WittVector P.p (𝓞 F)) + x' o + x o)) =
      (limitLatticePairing P.ideal).pair y (δ • stack A P.p ν fun o => ghost L ((V o : WittVector P.p (𝓞 F)) + x' o)) := by
  have agree : Agree ν (fun o => ghost L ((V o : WittVector P.p (𝓞 F)) + x' o + x o)) (fun o => ghost L ((V o : WittVector P.p (𝓞 F)) + x' o))
      (P.scaledPairing A hδ) := by
    convert (negligible A hν hδ (hx.comp (ghost L)) fun o => ghost_mem hζ (h o)).agree_add hν
      (negligible A hν hδ' (hx'.comp (ghost L)) fun o => ghost_mem hζ (h' o)) hV using 1 <;>
    (funext o j; simp [ghost, diag])
  exact ⟨agree.left, agree.right, fun y => by simpa [P.scaledPairing_pair, hδ] using agree.same y⟩

variable (A) in
theorem residue (hν : 0 < ν) {ζ : 𝓞 F} (hζ : IsPrimitiveRoot ζ (P.p ^ L))
    (roots : ∀ i < L, ∃ s, s ^ P.p ^ i = (P.p ^ L : WittVector P.p (𝓞 F)).coeff i)
    (hV : UniformMod one (P.p ^ L) V) {δ : ℝ≥0} (hδ : δ ≠ 0) (le : (δ : ℝ) ≤ ν * P.ideal.ord (P.p : F)) (y) :
    (limitLatticePairing P.ideal).pair y (δ • stack A P.p ν (diag F L V)) =
      (limitLatticePairing P.ideal).pair y (δ • info A (coordMod one (P.p ^ L) ∘ V)) := by
  have isDeep : IsDeep P ν L δ (P.p ^ L) := fun i hi => ⟨roots i hi, fun ne => by
    have cast (R : Type) [CommRing R] :
        (P.p ^ L : WittVector P.p R).coeff i = ((P.p ^ L : WittVector P.p ℤ).coeff i : ℤ) := by
      rw [← eq_intCast (Int.castRingHom R), ← WittVector.map_coeff, map_pow, map_natCast]
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ P.p).1
      ((cast _).symm.trans (WittVector.coeff_p_pow_eq_zero _ _ hi.ne))
    rw [cast (𝓞 F), hm] at ne ⊢
    have hp : (P.p : F) ≠ 0 := Nat.cast_ne_zero.2 P.prime.out.ne_zero
    have hm : (m : F) ≠ 0 := by simp_all
    have nonneg (a : 𝓞 F) : (0 : ℝ) ≤ P.ideal.ord (a : F) := mod_cast P.ideal.ord_algebraMap_nonneg a
    grw [le, mul_assoc, ← le_mul_of_one_le_left (mul_nonneg ν.coe_nonneg (nonneg _))
      (one_le_pow₀ (frob P Unit).one_lt_cast.le)]
    refine mul_le_mul_of_nonneg_left ?_ ν.coe_nonneg
    simpa [P.ideal.ord_mul hp hm] using nonneg m⟩
  have box := uniformMod_boxRep one hV.uniform hV.independent
  have agree := (negligible A hν hδ (hV.isLocal.comp fun n => boxDiv one (P.p ^ L) n • ghost L _)
    fun o => zsmul_mem (ghost_mem hζ isDeep) _).agree box
  have reads : stack A P.p ν (diag F L (boxRep one ∘ coordMod one (P.p ^ L) ∘ V)) = _ :=
    (stack_diag A hν box).2.trans ((isWindowSum P L hν).digitPoint_eq_info (C := integerSplittingHoms F) one hV.uniform)
  have same := agree.same y
  rw [reads, P.scaledPairing_pair, P.scaledPairing_pair, mul_right_inj' (by simpa using hδ)] at same
  rw [← same]
  congr 3
  funext o j
  simpa [diag, ghost, mul_comm] using congrArg (Int.cast (R := 𝓞 F))
    (boxRep_add_smul_boxDiv one (P.p ^ L) (V o)).symm

end FontaineMazurTheory.Witt
