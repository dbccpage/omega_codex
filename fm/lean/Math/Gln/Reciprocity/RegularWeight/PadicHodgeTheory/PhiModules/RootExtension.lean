import Mathlib
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.AbstractAnnuli
section

open Polynomial

namespace PhiModuleTheory.C.AdjoinUniformizerRoot
noncomputable section

variable {R S : Type} [CommRing R] [CommRing S]

def Adj (R : Type) [CommRing R] (π : Rˣ) (m : ℕ) : Type := AdjoinRoot (X ^ m - C (π : R))

instance instAdjRing (π : Rˣ) (m : ℕ) : CommRing (Adj R π m) :=
  inferInstanceAs (CommRing (AdjoinRoot _))
instance instAdjAlg (π : Rˣ) (m : ℕ) : Algebra R (Adj R π m) :=
  inferInstanceAs (Algebra R (AdjoinRoot _))

variable (π : Rˣ) (m : ℕ)

def incl : R →+* Adj R π m := AdjoinRoot.of _
def gen : Adj R π m := AdjoinRoot.root _

theorem algebraMap_adj : algebraMap R (Adj R π m) = incl π m := rfl

theorem gen_pow : gen π m ^ m = incl π m π := by
  have h := AdjoinRoot.eval₂_root (X ^ m - C (π : R))
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at h
  exact sub_eq_zero.1 h

theorem gen_split (q s : ℕ) : gen π m ^ (m * q + s) = incl π m ((π : R) ^ q) * gen π m ^ s := by
  rw [pow_add, pow_mul, gen_pow, map_pow]

variable [NeZero m] [Nontrivial R]

omit [Nontrivial R] in
theorem monic_adj : (X ^ m - C (π : R)).Monic := monic_X_pow_sub_C _ (NeZero.ne m)

def bas : Module.Basis (Fin m) R (Adj R π m) :=
  (AdjoinRoot.powerBasis' (monic_adj π m)).basis.reindex
    (finCongr (show (AdjoinRoot.powerBasis' (monic_adj π m)).dim = m from natDegree_X_pow_sub_C))

theorem bas_apply (j : Fin m) : bas π m j = gen π m ^ (j : ℕ) :=
  (Module.Basis.reindex_apply (AdjoinRoot.powerBasis' (monic_adj π m)).basis _ j).trans
    (congrFun (AdjoinRoot.powerBasis' (monic_adj π m)).coe_basis _)

def rootPowerCoordinates : Adj R π m ≃ₗ[R] (Fin m → R) := (bas π m).equivFun

variable {m}
def comb (m : ℕ) (b : Fin m → R) : Adj R π m := ∑ j, incl π m (b j) * gen π m ^ (j : ℕ)

theorem coordinates_symm_apply (b : Fin m → R) : (rootPowerCoordinates π m).symm b = comb π m b := by
  simp only [rootPowerCoordinates, Module.Basis.equivFun_symm_apply, comb, bas_apply, Algebra.smul_def,
    algebraMap_adj]

theorem comb_coord_eq_self (x : Adj R π m) : comb π m (rootPowerCoordinates π m x) = x := by
  rw [← coordinates_symm_apply, LinearEquiv.symm_apply_apply]

theorem coord_comb_eq_self (b : Fin m → R) : rootPowerCoordinates π m (comb π m b) = b := by
  rw [← coordinates_symm_apply, LinearEquiv.apply_symm_apply]

theorem ext_of_coordinates {x y : Adj R π m} (h : ∀ j, rootPowerCoordinates π m x j = rootPowerCoordinates π m y j) : x = y :=
  (rootPowerCoordinates π m).injective (funext h)

omit [NeZero m] [Nontrivial R] in
theorem comb_single (s : Fin m) (c : R) :
    comb π m (Pi.single s c) = incl π m c * gen π m ^ (s : ℕ) := by
  rw [comb, Finset.sum_eq_single s]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem coord_incl_mul_gen_pow (s : Fin m) (c : R) :
    rootPowerCoordinates π m (incl π m c * gen π m ^ (s : ℕ)) = Pi.single s c := by
  rw [← comb_single, coord_comb_eq_self]

theorem comb_bij : Function.Bijective (comb (R := R) π m) := by
  refine ⟨fun a b h => ?_, fun x => ⟨_, comb_coord_eq_self π x⟩⟩
  rw [← coord_comb_eq_self π a, h, coord_comb_eq_self]

end

noncomputable section
variable {R S : Type} [CommRing R] [CommRing S]
variable (π : Rˣ) (m : ℕ) (σ : Sˣ)

def adjoinRootMap (g : R →+* S) (h : g π = σ) : Adj R π m →+* Adj S σ m :=
  AdjoinRoot.lift ((incl σ m).comp g) (gen σ m) (by
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C, RingHom.comp_apply, h, gen_pow, sub_self])

variable (g : R →+* S) (h : g π = σ)

theorem amap_incl_eq_incl (b : R) : adjoinRootMap π m σ g h (incl π m b) = incl σ m (g b) :=
  AdjoinRoot.lift_of _

theorem amap_gen_eq_gen : adjoinRootMap π m σ g h (gen π m) = gen σ m := AdjoinRoot.lift_root _

theorem amap_comb_eq_comb (b : Fin m → R) :
    adjoinRootMap π m σ g h (comb π m b) = comb σ m (fun j => g (b j)) := by
  simp only [comb, map_sum, map_mul, map_pow, amap_incl_eq_incl, amap_gen_eq_gen]

variable [NeZero m] [Nontrivial R] [Nontrivial S]

theorem coord_amap_eq_map_coord (x : Adj R π m) (j : Fin m) :
    rootPowerCoordinates σ m (adjoinRootMap π m σ g h x) j = g (rootPowerCoordinates π m x j) := by
  conv_lhs => rw [← comb_coord_eq_self π x, amap_comb_eq_comb, coord_comb_eq_self]

def adjoinRootEquiv (e : R ≃+* S) (h : e π = σ) : Adj R π m ≃+* Adj S σ m :=
  RingEquiv.ofRingHom (adjoinRootMap π m σ e.toRingHom (show e.toRingHom (π : R) = σ from h))
    (adjoinRootMap σ m π e.symm.toRingHom (by simp [← h]))
    (RingHom.ext fun x => ext_of_coordinates σ fun j => by
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [coord_amap_eq_map_coord, coord_amap_eq_map_coord]
      exact e.apply_symm_apply _)
    (RingHom.ext fun x => ext_of_coordinates π fun j => by
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [coord_amap_eq_map_coord, coord_amap_eq_map_coord]
      exact e.symm_apply_apply _)

theorem adjoinRootEquiv_apply (e : R ≃+* S) (h : e π = σ) (x : Adj R π m) :
    adjoinRootEquiv π m σ e h x = adjoinRootMap π m σ e.toRingHom (show e.toRingHom (π : R) = σ from h) x := rfl

def adjoinedRootUnit : (Adj R π m)ˣ where
  val := gen π m
  inv := incl π m ((π⁻¹ : Rˣ) : R) * gen π m ^ (m - 1)
  val_inv := by
    have h1 : gen π m ^ (m - 1) * gen π m = gen π m ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne m))]
    have h2 : incl π m ((π⁻¹ : Rˣ) : R) * incl π m (π : R) = 1 := by
      rw [← map_mul]; simp
    calc gen π m * (incl π m ((π⁻¹ : Rˣ) : R) * gen π m ^ (m - 1))
        = incl π m ((π⁻¹ : Rˣ) : R) * (gen π m ^ (m - 1) * gen π m) := by ring
      _ = 1 := by rw [h1, gen_pow, h2]
  inv_val := by
    have h1 : gen π m ^ (m - 1) * gen π m = gen π m ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne m))]
    have h2 : incl π m ((π⁻¹ : Rˣ) : R) * incl π m (π : R) = 1 := by
      rw [← map_mul]; simp
    calc incl π m ((π⁻¹ : Rˣ) : R) * gen π m ^ (m - 1) * gen π m
        = incl π m ((π⁻¹ : Rˣ) : R) * (gen π m ^ (m - 1) * gen π m) := by ring
      _ = 1 := by rw [h1, gen_pow, h2]

omit [Nontrivial R] [Nontrivial S] in
theorem adjoinedRootUnit_val : ((adjoinedRootUnit π m : (Adj R π m)ˣ) : Adj R π m) = gen π m := rfl

omit [Nontrivial R] [Nontrivial S] in
theorem adjoinedRootUnit_pow : adjoinedRootUnit π m ^ m = Units.map (incl π m).toMonoidHom π := by
  ext
  simp [adjoinedRootUnit_val, gen_pow]

omit [Nontrivial R] [Nontrivial S] in
theorem adjoinedRootUnit_zpow_mul_add (q : ℤ) (s : ℕ) :
    ((adjoinedRootUnit π m ^ ((m : ℤ) * q + s) : (Adj R π m)ˣ) : Adj R π m)
      = incl π m ((π ^ q : Rˣ) : R) * gen π m ^ s := by
  have h : Units.map (incl π m).toMonoidHom π ^ q = Units.map (incl π m).toMonoidHom (π ^ q) :=
    (map_zpow _ _ _).symm
  rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast, adjoinedRootUnit_pow, h, Units.val_mul,
    Units.val_pow_eq_pow_val, adjoinedRootUnit_val]
  rfl

def idx (m : ℕ) [NeZero m] (i : ℤ) : Fin m :=
  ⟨(i % m).toNat, by
    have hm : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    have := Int.emod_lt_of_pos i hm
    have h0 := Int.emod_nonneg i hm.ne'
    omega⟩

omit [Nontrivial R] [Nontrivial S] in
theorem idx_spec (i : ℤ) : (m : ℤ) * (i / m) + (idx m i : ℕ) = i := by
  have hm : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have h0 := Int.emod_nonneg i hm.ne'
  have := Int.mul_ediv_add_emod i m
  simp only [idx]
  omega

omit [Nontrivial R] [Nontrivial S] in
theorem idx_add (q : ℤ) (s : Fin m) : idx m ((m : ℤ) * q + (s : ℕ)) = s ∧
    ((m : ℤ) * q + (s : ℕ)) / m = q := by
  have hm : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hs : ((s : ℕ) : ℤ) < m := by exact_mod_cast s.2
  have h1 : ((m : ℤ) * q + (s : ℕ)) / m = q := by
    rw [Int.add_comm, Int.add_mul_ediv_left _ _ hm.ne', Int.ediv_eq_zero_of_lt (by omega) hs]
    simp
  refine ⟨Fin.ext ?_, h1⟩
  have h2 := idx_spec (m := m) ((m : ℤ) * q + (s : ℕ))
  rw [h1] at h2
  omega

end
end PhiModuleTheory.C.AdjoinUniformizerRoot
end
section

namespace PhiModuleTheory.C.AdjoinRootNorm
open PhiModuleTheory.C.AdjoinUniformizerRoot
noncomputable section

theorem complete_of_bounds {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [CompleteSpace Y] (f : X →+ Y) (g : Y →+ X) (hgf : ∀ x, g (f x) = x) (C D : ℝ)
    (hf : ∀ x, ‖f x‖ ≤ C * ‖x‖) (hg : ∀ y, ‖g y‖ ≤ D * ‖y‖) : CompleteSpace X := by
  have lf := AddMonoidHomClass.lipschitz_of_bound f C hf
  have cg := AddMonoidHomClass.continuous_of_bound g D hg
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (lf.cauchySeq_comp hu)
  exact ⟨g y, by simpa [Function.comp_def, hgf] using (cg.tendsto y).comp hy⟩

class Sp (R : Type) [NormedCommRing R] (π : Rˣ) (m : ℕ) (r : ℝ) : Prop where
  r0 : 0 < r
  r1 : r ≤ 1
  mul : ∀ f g : R, ‖f * g‖ = ‖f‖ * ‖g‖
  one : ‖(1 : R)‖ = 1
  pi : ‖(π : R)‖ = r ^ m

variable {R : Type} [NormedCommRing R] (π : Rˣ) (m : ℕ) (r : ℝ)

theorem norm_unit_pow [h : Sp R π m r] (n : ℕ) : ‖(π : R) ^ n‖ = (r ^ m) ^ n := by
  induction n with
  | zero => simpa using h.one
  | succ n ih => rw [pow_succ, h.mul, ih, h.pi, pow_succ]

theorem norm_unit_zpow [h : Sp R π m r] (q : ℤ) : ‖((π ^ q : Rˣ) : R)‖ = (r ^ m) ^ q := by
  have h0 : (0 : ℝ) < r ^ m := pow_pos h.r0 m
  have key : ∀ n : ℕ, ‖((π ^ (n : ℤ) : Rˣ) : R)‖ = (r ^ m) ^ (n : ℤ) := fun n => by
    rw [zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, norm_unit_pow π m r]
  obtain ⟨n, rfl | rfl⟩ := q.eq_nat_or_neg
  · exact key n
  · have h1 : ‖((π ^ (-(n : ℤ)) : Rˣ) : R)‖ * ‖((π ^ (n : ℤ) : Rˣ) : R)‖ = 1 := by
      rw [← h.mul, ← Units.val_mul, ← zpow_add]
      simpa using h.one
    rw [key] at h1
    rw [zpow_neg (r ^ m)]
    exact eq_inv_of_mul_eq_one_left h1

def NormedRootAdjunction (R : Type) [NormedCommRing R] (π : Rˣ) (m : ℕ) (r : ℝ) : Type := Adj R π m

instance instCommRingNormedAdjoin : CommRing (NormedRootAdjunction R π m r) := inferInstanceAs (CommRing (Adj R π m))

variable [NeZero m] [Nontrivial R]

def nrm (x : Adj R π m) : ℝ := ⨆ j : Fin m, ‖rootPowerCoordinates π m x j‖ * r ^ (j : ℕ)

theorem le_nrm (x : Adj R π m) (j : Fin m) : ‖rootPowerCoordinates π m x j‖ * r ^ (j : ℕ) ≤ nrm π m r x :=
  le_ciSup (f := fun j : Fin m => ‖rootPowerCoordinates π m x j‖ * r ^ (j : ℕ)) (Set.finite_range _).bddAbove j

theorem nrm_le {x : Adj R π m} {c : ℝ} (h : ∀ j, ‖rootPowerCoordinates π m x j‖ * r ^ (j : ℕ) ≤ c) :
    nrm π m r x ≤ c := ciSup_le h

variable {π m r}
variable [hs : Sp R π m r]

include hs in
theorem nrm_nonneg (x : Adj R π m) : 0 ≤ nrm π m r x :=
  (mul_nonneg (norm_nonneg _) (pow_pos hs.r0 _).le).trans (le_nrm π m r x 0)

include hs in
theorem nrm_eq_zero {x : Adj R π m} (h : nrm π m r x = 0) : x = 0 := by
  refine ext_of_coordinates π fun j => ?_
  have h1 := le_nrm π m r x j
  rw [h] at h1
  have h2 := pow_pos hs.r0 (j : ℕ)
  have h3 : ‖rootPowerCoordinates π m x j‖ ≤ 0 := by
    by_contra hc
    exact absurd h1 (not_le.2 (mul_pos (not_le.1 hc) h2))
  simpa using norm_le_zero_iff.1 h3

include hs in
theorem nrm_zero : nrm π m r (0 : Adj R π m) = 0 := by
  refine le_antisymm (nrm_le π m r fun j => by simp) (nrm_nonneg 0)

include hs in
theorem nrm_neg (x : Adj R π m) : nrm π m r (-x) = nrm π m r x := by
  simp [nrm, map_neg]

variable [IsUltrametricDist R]

include hs in
theorem nrm_add_le (x y : Adj R π m) :
    nrm π m r (x + y) ≤ max (nrm π m r x) (nrm π m r y) := by
  refine nrm_le π m r fun j => ?_
  have h2 := (pow_pos hs.r0 (j : ℕ)).le
  rw [map_add, Pi.add_apply]
  calc ‖rootPowerCoordinates π m x j + rootPowerCoordinates π m y j‖ * r ^ (j : ℕ)
      ≤ max ‖rootPowerCoordinates π m x j‖ ‖rootPowerCoordinates π m y j‖ * r ^ (j : ℕ) :=
        mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) h2
    _ = max (‖rootPowerCoordinates π m x j‖ * r ^ (j : ℕ)) (‖rootPowerCoordinates π m y j‖ * r ^ (j : ℕ)) :=
        max_mul_of_nonneg _ _ h2
    _ ≤ _ := max_le_max (le_nrm π m r x j) (le_nrm π m r y j)

include hs in
theorem nrm_sum_le {ι : Type} (s : Finset ι) (f : ι → Adj R π m) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, nrm π m r (f i) ≤ c) : nrm π m r (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [nrm_zero (hs := hs)] using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (nrm_add_le _ _).trans (max_le (h a (by simp))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

include hs in
theorem nrm_term_fin (b : R) (s : Fin m) :
    nrm π m r (incl π m b * gen π m ^ (s : ℕ)) = ‖b‖ * r ^ (s : ℕ) := by
  refine le_antisymm (nrm_le π m r fun j => ?_) ?_
  · rw [coord_incl_mul_gen_pow]
    by_cases h : j = s
    · subst h; simp
    · rw [Pi.single_eq_of_ne h, norm_zero, zero_mul]
      exact mul_nonneg (norm_nonneg _) (pow_pos hs.r0 _).le
  · have := le_nrm π m r (incl π m b * gen π m ^ (s : ℕ)) s
    rwa [coord_incl_mul_gen_pow, Pi.single_eq_same] at this

include hs in
theorem nrm_term (b : R) (j : ℕ) :
    nrm π m r (incl π m b * gen π m ^ j) = ‖b‖ * r ^ j := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have h1 : gen π m ^ j = incl π m ((π : R) ^ (j / m)) * gen π m ^ (j % m) := by
    rw [← gen_split, Nat.div_add_mod]
  have h2 : incl π m b * gen π m ^ j
      = incl π m (b * (π : R) ^ (j / m)) * gen π m ^ ((⟨j % m, Nat.mod_lt _ hm⟩ : Fin m) : ℕ) := by
    rw [h1, map_mul, mul_assoc]
  rw [h2, nrm_term_fin, hs.mul, norm_unit_pow π m r, mul_assoc, ← pow_mul, ← pow_add,
    Nat.div_add_mod]

include hs in
theorem norm_incl_mul_adjoinedRootUnit_zpow (b : R) (i : ℤ) :
    nrm π m r (incl π m b * ((adjoinedRootUnit π m ^ i : (Adj R π m)ˣ) : Adj R π m)) = ‖b‖ * r ^ i := by
  have h0 : r ≠ 0 := hs.r0.ne'
  have h1 := idx_spec (m := m) i
  conv_lhs => rw [← h1, adjoinedRootUnit_zpow_mul_add, ← mul_assoc, ← map_mul, nrm_term, hs.mul,
    norm_unit_zpow π m r, mul_assoc]
  conv_rhs => rw [← h1, zpow_add₀ h0, zpow_mul, zpow_natCast, zpow_natCast]

include hs in
theorem nrm_mul_le (x y : Adj R π m) :
    nrm π m r (x * y) ≤ nrm π m r x * nrm π m r y := by
  have hx := nrm_nonneg (hs := hs) x
  have hy := nrm_nonneg (hs := hs) y
  conv_lhs => rw [← comb_coord_eq_self π x, ← comb_coord_eq_self π y]
  rw [comb, comb, Finset.sum_mul_sum]
  refine nrm_sum_le _ _ (mul_nonneg hx hy) fun j _ => nrm_sum_le _ _ (mul_nonneg hx hy) fun k _ => ?_
  have h1 : incl π m (rootPowerCoordinates π m x j) * gen π m ^ (j : ℕ) * (incl π m (rootPowerCoordinates π m y k) * gen π m ^ (k : ℕ))
      = incl π m (rootPowerCoordinates π m x j * rootPowerCoordinates π m y k) * gen π m ^ ((j : ℕ) + k) := by
    rw [map_mul, pow_add]; ring
  have h2 : ‖rootPowerCoordinates π m x j‖ * ‖rootPowerCoordinates π m y k‖ * r ^ ((j : ℕ) + k)
      = (‖rootPowerCoordinates π m x j‖ * r ^ (j : ℕ)) * (‖rootPowerCoordinates π m y k‖ * r ^ (k : ℕ)) := by
    rw [pow_add]; ring
  rw [h1, nrm_term, hs.mul, h2]
  exact mul_le_mul (le_nrm π m r x j) (le_nrm π m r y k)
    (mul_nonneg (norm_nonneg _) (pow_pos hs.r0 _).le) hx

variable (π m r)

def rootAdjunctionAddGroupNorm : AddGroupNorm (NormedRootAdjunction R π m r) where
  toFun := nrm π m r
  map_zero' := nrm_zero
  add_le' x y := (nrm_add_le x y).trans
    (max_le (le_add_of_nonneg_right (nrm_nonneg y)) (le_add_of_nonneg_left (nrm_nonneg x)))
  neg' := nrm_neg
  eq_zero_of_map_eq_zero' _ h := nrm_eq_zero h

instance instNormedCommRingNormedAdjoin : NormedCommRing (NormedRootAdjunction R π m r) :=
  let i : NormedAddCommGroup (NormedRootAdjunction R π m r) := (rootAdjunctionAddGroupNorm π m r).toNormedAddCommGroup
  { i, instCommRingNormedAdjoin π m r with
    dist_eq := i.dist_eq
    norm_mul_le := nrm_mul_le }

theorem norm_eq (x : NormedRootAdjunction R π m r) : ‖x‖ = nrm π m r x := rfl

instance instUltrametricNormedAdjoin : IsUltrametricDist (NormedRootAdjunction R π m r) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm nrm_add_le

include hs in
theorem norm_coord_le_mul_nrm (x : Adj R π m) (j : Fin m) :
    ‖rootPowerCoordinates π m x j‖ ≤ (r ^ m)⁻¹ * nrm π m r x := by
  have h0 := pow_pos hs.r0 m
  rw [← div_eq_inv_mul, le_div_iff₀ h0]
  have h1 : r ^ m ≤ r ^ (j : ℕ) := pow_le_pow_of_le_one hs.r0.le hs.r1 j.2.le
  exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans (le_nrm π m r x j)

include hs in
theorem nrm_comb_le (b : Fin m → R) {c : ℝ} (h : ∀ j, ‖b j‖ ≤ c) :
    nrm π m r (comb π m b) ≤ c := by
  refine nrm_le π m r fun j => ?_
  rw [coord_comb_eq_self]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hs.r0.le hs.r1)).trans (h j)

instance instCompleteSpaceNormedAdjoin [CompleteSpace R] : CompleteSpace (NormedRootAdjunction R π m r) := by
  refine complete_of_bounds (Y := Fin m → R)
    { toFun := fun x => rootPowerCoordinates π m x, map_zero' := map_zero _, map_add' := map_add _ }
    { toFun := fun b => (rootPowerCoordinates π m).symm b, map_zero' := map_zero _, map_add' := map_add _ }
    (fun x => (rootPowerCoordinates π m).symm_apply_apply x) (r ^ m)⁻¹ 1 (fun x => ?_) (fun b => ?_)
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg (inv_nonneg.2 (pow_pos hs.r0 m).le)
      (norm_nonneg _))).2 fun j => ?_
    exact norm_coord_le_mul_nrm π m r x j
  · rw [one_mul]
    show nrm π m r ((rootPowerCoordinates π m).symm b) ≤ _
    rw [coordinates_symm_apply]
    exact nrm_comb_le π m r b fun j => norm_le_pi_norm b j

end
end PhiModuleTheory.C.AdjoinRootNorm
end
section

namespace PhiModuleTheory.C.AdjoinRootTeichmuller
open PhiModuleTheory.C.AdjoinUniformizerRoot PhiModuleTheory.C.AdjoinRootNorm
noncomputable section

variable {F : Type} [NormedField F] {B : Type} [CommRing B]
variable (tm : F →*₀ B) (π : Bˣ) (m : ℕ)

def extensionTeichmuller : F →*₀ Adj B π m := ((incl π m).toMonoidWithZeroHom).comp tm

theorem extensionTeichmuller_apply (c : F) : extensionTeichmuller tm π m c = incl π m (tm c) := rfl

variable [NeZero m]

theorem shift_inj (j : ℕ) : Function.Injective fun q : ℤ => (m : ℤ) * q + j := by
  intro a b h
  have hm : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
  exact mul_left_cancel₀ hm (add_right_cancel h)

def part (x : ℤ →₀ F) (j : Fin m) : ℤ →₀ F :=
  x.comapDomain (fun q : ℤ => (m : ℤ) * q + (j : ℕ)) (shift_inj m j).injOn

omit [NeZero m] in
variable {m} in
theorem part_apply [NeZero m] (x : ℤ →₀ F) (j : Fin m) (q : ℤ) :
    part m x j q = x ((m : ℤ) * q + (j : ℕ)) := rfl

def asm (y : Fin m → ℤ →₀ F) : ℤ →₀ F :=
  Finsupp.onFinset
    (Finset.univ.biUnion fun j : Fin m => (y j).support.image fun q : ℤ => (m : ℤ) * q + (j : ℕ))
    (fun i => y (idx m i) (i / m))
    (fun i hi => Finset.mem_biUnion.2 ⟨idx m i, Finset.mem_univ _,
      Finset.mem_image.2 ⟨i / m, Finsupp.mem_support_iff.2 hi, idx_spec m i⟩⟩)

theorem part_asm (y : Fin m → ℤ →₀ F) (j : Fin m) : part m (asm m y) j = y j := by
  ext q
  rw [part_apply]
  show y (idx m _) (_ / (m : ℤ)) = _
  rw [(idx_add m q j).1, (idx_add m q j).2]

variable [Nontrivial B]

theorem dsum_extension_eq_comb_part (x : ℤ →₀ F) :
    teichmullerDigitSum (extensionTeichmuller tm π m) (adjoinedRootUnit π m) x = comb π m fun j => teichmullerDigitSum tm π (part m x j) := by
  classical
  have hterm : ∀ i : ℤ, extensionTeichmuller tm π m (x i) * ((adjoinedRootUnit π m ^ i : (Adj B π m)ˣ) : Adj B π m)
      = incl π m (tm (x i) * ((π ^ (i / m) : Bˣ) : B)) * gen π m ^ ((idx m i : Fin m) : ℕ) := by
    intro i
    conv_lhs => rw [← idx_spec m i, adjoinedRootUnit_zpow_mul_add]
    rw [extensionTeichmuller_apply, idx_spec, map_mul, mul_assoc]
  unfold teichmullerDigitSum comb Finsupp.sum
  rw [← Finset.sum_fiberwise x.support (fun i => idx m i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_nbij' (fun i => i / m) (fun q => (m : ℤ) * q + (j : ℕ)) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
    refine Finsupp.mem_support_iff.2 ?_
    rw [part_apply, ← h2, idx_spec]
    exact Finsupp.mem_support_iff.1 h1
  · intro q hq
    refine Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 ?_, (idx_add m q j).1⟩
    rw [← part_apply]
    exact Finsupp.mem_support_iff.1 hq
  · intro i hi
    obtain ⟨-, h2⟩ := Finset.mem_filter.1 hi
    show (m : ℤ) * (i / m) + (j : ℕ) = i
    rw [← h2, idx_spec]
  · intro q _
    exact (idx_add m q j).2
  · intro i hi
    obtain ⟨-, h2⟩ := Finset.mem_filter.1 hi
    beta_reduce
    rw [hterm, h2, part_apply, ← h2, idx_spec]

theorem coord_dsum_eq_dsum_part (x : ℤ →₀ F) (j : Fin m) :
    rootPowerCoordinates π m (teichmullerDigitSum (extensionTeichmuller tm π m) (adjoinedRootUnit π m) x) j = teichmullerDigitSum tm π (part m x j) := by
  rw [dsum_extension_eq_comb_part, coord_comb_eq_self]

section side
variable {R : Type} [NormedCommRing R] [IsUltrametricDist R] [Nontrivial R]
variable (σ : Rˣ) (r : ℝ) [hs : Sp R σ m r] (a : B →+* R) (ha : a π = σ)

def adjoinToNormed : Adj B π m →+* NormedRootAdjunction R σ m r := adjoinRootMap π m σ a ha

theorem amap_genU_zpow (i : ℤ) : adjoinRootMap π m σ a ha ((adjoinedRootUnit π m ^ i : (Adj B π m)ˣ) : Adj B π m)
    = ((adjoinedRootUnit σ m ^ i : (Adj R σ m)ˣ) : Adj R σ m) := by
  have h : Units.map (adjoinRootMap π m σ a ha).toMonoidHom (adjoinedRootUnit π m) = adjoinedRootUnit σ m :=
    Units.ext (amap_gen_eq_gen π m σ a ha)
  have h2 : Units.map (adjoinRootMap π m σ a ha).toMonoidHom (adjoinedRootUnit π m ^ i) = adjoinedRootUnit σ m ^ i := by
    rw [map_zpow, h]
  exact congrArg Units.val h2

include hs in
theorem nrm_incl (b : R) : nrm σ m r (incl σ m b) = ‖b‖ := by
  have h := nrm_term (π := σ) (m := m) (r := r) b 0
  simpa using h

include hs in
theorem nrm_amap_le_of_coord_le (z : Adj B π m) {c : ℝ} (h : ∀ j, ‖a (rootPowerCoordinates π m z j)‖ ≤ c) :
    nrm σ m r (adjoinRootMap π m σ a ha z) ≤ c := by
  refine nrm_le σ m r fun j => ?_
  rw [coord_amap_eq_map_coord]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hs.r0.le hs.r1)).trans (h j)

include hs in
theorem side_term (hn : ∀ c, ‖a (tm c)‖ = ‖c‖) (c : F) (i : ℤ) :
    nrm σ m r (adjoinRootMap π m σ a ha
      (extensionTeichmuller tm π m c * ((adjoinedRootUnit π m ^ i : (Adj B π m)ˣ) : Adj B π m))) = ‖c‖ * r ^ i := by
  rw [map_mul, extensionTeichmuller_apply, amap_incl_eq_incl, amap_genU_zpow, norm_incl_mul_adjoinedRootUnit_zpow, hn]

include hs in
theorem side_orth (ho : ∀ (x : ℤ →₀ F) (i : ℤ), ‖x i‖ * (r ^ m) ^ i ≤ ‖a (teichmullerDigitSum tm π x)‖)
    (x : ℤ →₀ F) (i : ℤ) :
    ‖x i‖ * r ^ i ≤ nrm σ m r (adjoinRootMap π m σ a ha (teichmullerDigitSum (extensionTeichmuller tm π m) (adjoinedRootUnit π m) x)) := by
  have h0 : r ≠ 0 := hs.r0.ne'
  have hj := idx_spec m i
  have h1 := ho (part m x (idx m i)) (i / m)
  rw [part_apply, hj] at h1
  have h2 : rootPowerCoordinates σ m (adjoinRootMap π m σ a ha (teichmullerDigitSum (extensionTeichmuller tm π m) (adjoinedRootUnit π m) x)) (idx m i)
      = a (teichmullerDigitSum tm π (part m x (idx m i))) := by rw [coord_amap_eq_map_coord, coord_dsum_eq_dsum_part]
  have h3 := le_nrm σ m r (adjoinRootMap π m σ a ha (teichmullerDigitSum (extensionTeichmuller tm π m) (adjoinedRootUnit π m) x)) (idx m i)
  rw [h2] at h3
  have h4 : r ^ i = (r ^ m) ^ (i / (m : ℤ)) * r ^ ((idx m i : Fin m) : ℕ) := by
    conv_lhs => rw [← hj, zpow_add₀ h0, zpow_mul, zpow_natCast, zpow_natCast]
  rw [h4, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h1 (pow_pos hs.r0 _).le).trans h3

include hs in
theorem side_dense (hd : ∀ (f : R) (ε : ℝ), 0 < ε → ∃ x, ‖f - a (teichmullerDigitSum tm π x)‖ < ε)
    (f : Adj R σ m) (ε : ℝ) (he : 0 < ε) :
    ∃ x, nrm σ m r (f - adjoinRootMap π m σ a ha (teichmullerDigitSum (extensionTeichmuller tm π m) (adjoinedRootUnit π m) x)) < ε := by
  choose y hy using fun j => hd (rootPowerCoordinates σ m f j) (ε / 2) (half_pos he)
  refine ⟨asm m y, lt_of_le_of_lt (nrm_le σ m r fun j => ?_) (half_lt_self he)⟩
  have h1 : rootPowerCoordinates σ m (f - adjoinRootMap π m σ a ha (teichmullerDigitSum (extensionTeichmuller tm π m) (adjoinedRootUnit π m) (asm m y))) j
      = rootPowerCoordinates σ m f j - a (teichmullerDigitSum tm π (y j)) := by
    rw [map_sub, Pi.sub_apply, coord_amap_eq_map_coord, coord_dsum_eq_dsum_part, part_asm]
  rw [h1]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hs.r0.le hs.r1)).trans (hy j).le

end side
end
end PhiModuleTheory.C.AdjoinRootTeichmuller
end
section

namespace PhiModuleTheory.C.AdjoinRootFrobenius
open PhiModuleTheory.C.AdjoinUniformizerRoot PhiModuleTheory.C.AdjoinRootNorm PhiModuleTheory.C.AdjoinRootTeichmuller
noncomputable section

variable {p : ℕ} {F : Type} [NormedField F] (A : AnnulusRings p F) (m : ℕ)

def rad : ℝ := A.ρ ^ ((m : ℝ)⁻¹)

theorem rad_pos : 0 < rad A m := Real.rpow_pos_of_pos A.ρ0 _

def pi1 : A.B1ˣ := Units.map (A.a1 : A.B →* A.B1) A.π
def pi2 : A.B2ˣ := Units.map (A.a2 : A.B →* A.B2) A.π

theorem pi1_val : A.a1 (A.π : A.B) = (pi1 A : A.B1) := rfl
theorem pi2_val : A.a2 (A.π : A.B) = (pi2 A : A.B2) := rfl

theorem norm_firstRestriction_teichmuller (c : F) : ‖A.a1 (A.tm c)‖ = ‖c‖ := by
  simpa using A.term1 c 0
theorem norm_secondRestriction_teichmuller (c : F) : ‖A.a2 (A.tm c)‖ = ‖c‖ := by
  simpa using A.term2 c 0
theorem norm_pi1 : ‖(pi1 A : A.B1)‖ = A.ρ ^ p := by
  simpa [pi1] using A.term1 1 1
theorem norm_pi2 : ‖(pi2 A : A.B2)‖ = A.ρ := by
  simpa [pi2] using A.term2 1 1

theorem le_a1 (f : A.B) : ‖A.a1 f‖ ≤ ‖f‖ := by rw [A.nm f]; exact le_max_left _ _
theorem le_a2 (f : A.B) : ‖A.a2 f‖ ≤ ‖f‖ := by rw [A.nm f]; exact le_max_right _ _

variable [NeZero m]

theorem rad_pow : rad A m ^ m = A.ρ := Real.rpow_inv_natCast_pow A.ρ0.le (NeZero.ne m)

theorem rad_lt : rad A m < 1 :=
  Real.rpow_lt_one A.ρ0.le A.ρ1
    (inv_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)))

theorem rootRadius_pow_pow : (rad A m ^ p) ^ m = A.ρ ^ p := by
  rw [← pow_mul, mul_comm, pow_mul, rad_pow]

variable [hI : Fact A.HasIndexTheory]

instance instNontrivialAnnulus : Nontrivial A.B := hI.out.dom.toNontrivial
instance instNontrivialAnnulusInner : Nontrivial A.B1 := hI.out.dom1.toNontrivial
instance instNontrivialAnnulusOuter : Nontrivial A.B2 := hI.out.dom2.toNontrivial

instance instRootRadiusInner : Sp A.B1 (pi1 A) m (rad A m ^ p) where
  r0 := pow_pos (rad_pos A m) p
  r1 := pow_le_one₀ (rad_pos A m).le (rad_lt A m).le
  mul := hI.out.s1.mul
  one := hI.out.s1.one
  pi := by rw [norm_pi1, rootRadius_pow_pow]

instance instRootRadiusOuter : Sp A.B2 (pi2 A) m (rad A m) where
  r0 := rad_pos A m
  r1 := (rad_lt A m).le
  mul := hI.out.s2.mul
  one := hI.out.s2.one
  pi := by rw [norm_pi2, rad_pow]

def Bd : Type := Adj A.B A.π m
instance instBdRing : CommRing (Bd A m) := inferInstanceAs (CommRing (Adj A.B A.π m))
abbrev N1 : Type := NormedRootAdjunction A.B1 (pi1 A) m (rad A m ^ p)
abbrev N2 : Type := NormedRootAdjunction A.B2 (pi2 A) m (rad A m)

def map1 : Bd A m →+* N1 A m := adjoinRootMap A.π m (pi1 A) A.a1 rfl
def map2 : Bd A m →+* N2 A m := adjoinRootMap A.π m (pi2 A) A.a2 rfl

theorem coord_map1_eq_a1_coord (x : Bd A m) (j : Fin m) :
    rootPowerCoordinates (pi1 A) m (map1 A m x) j = A.a1 (rootPowerCoordinates A.π m x j) := coord_amap_eq_map_coord _ _ _ _ _ _ _
theorem coord_map2_eq_a2_coord (x : Bd A m) (j : Fin m) :
    rootPowerCoordinates (pi2 A) m (map2 A m x) j = A.a2 (rootPowerCoordinates A.π m x j) := coord_amap_eq_map_coord _ _ _ _ _ _ _

theorem map_inj : Function.Injective ((map1 A m).prod (map2 A m)) := by
  intro x y h
  have h1 : map1 A m x = map1 A m y := congrArg Prod.fst h
  refine ext_of_coordinates A.π fun j => hI.out.s1.inj ?_
  rw [← coord_map1_eq_a1_coord, ← coord_map1_eq_a1_coord, h1]

instance instBdNormed : NormedCommRing (Bd A m) :=
  NormedCommRing.induced (Bd A m) (N1 A m × N2 A m) ((map1 A m).prod (map2 A m)) (map_inj A m)

theorem norm_Bd (x : Bd A m) : ‖x‖ = max ‖map1 A m x‖ ‖map2 A m x‖ := rfl

instance instBdUltra : IsUltrametricDist (Bd A m) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    rw [norm_Bd, norm_Bd, norm_Bd, map_add, map_add]
    exact max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le_max (le_max_left _ _) (le_max_left _ _)))
      ((IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le_max (le_max_right _ _) (le_max_right _ _)))

theorem norm_le_of_norm_coord_le (x : Bd A m) {c : ℝ} (h : ∀ j, ‖rootPowerCoordinates A.π m x j‖ ≤ c) : ‖x‖ ≤ c := by
  rw [norm_Bd]
  exact max_le (nrm_amap_le_of_coord_le A.π m (pi1 A) (rad A m ^ p) A.a1 rfl x fun j => (le_a1 A _).trans (h j))
    (nrm_amap_le_of_coord_le A.π m (pi2 A) (rad A m) A.a2 rfl x fun j => (le_a2 A _).trans (h j))

theorem norm_coord_le_mul_norm (x : Bd A m) (j : Fin m) :
    ‖rootPowerCoordinates A.π m x j‖ ≤ (((rad A m ^ p) ^ m)⁻¹ + (rad A m ^ m)⁻¹) * ‖x‖ := by
  have h1 := norm_coord_le_mul_nrm (pi1 A) m (rad A m ^ p) (map1 A m x) j
  have h2 := norm_coord_le_mul_nrm (pi2 A) m (rad A m) (map2 A m x) j
  rw [coord_map1_eq_a1_coord] at h1
  rw [coord_map2_eq_a2_coord] at h2
  have p1 : 0 ≤ ((rad A m ^ p) ^ m)⁻¹ := inv_nonneg.2 (pow_pos (pow_pos (rad_pos A m) p) m).le
  have p2 : 0 ≤ (rad A m ^ m)⁻¹ := inv_nonneg.2 (pow_pos (rad_pos A m) m).le
  have n1 : nrm (pi1 A) m (rad A m ^ p) (map1 A m x) ≤ ‖x‖ := by
    rw [norm_Bd]; exact le_max_left _ _
  have n2 : nrm (pi2 A) m (rad A m) (map2 A m x) ≤ ‖x‖ := by
    rw [norm_Bd]; exact le_max_right _ _
  have hx := norm_nonneg x
  rw [A.nm, add_mul]
  refine max_le (h1.trans ?_) (h2.trans ?_)
  · exact (mul_le_mul_of_nonneg_left n1 p1).trans (le_add_of_nonneg_right (mul_nonneg p2 hx))
  · exact (mul_le_mul_of_nonneg_left n2 p2).trans (le_add_of_nonneg_left (mul_nonneg p1 hx))

instance instBdComplete : CompleteSpace (Bd A m) := by
  refine complete_of_bounds (Y := Fin m → A.B)
    { toFun := fun x => rootPowerCoordinates A.π m x, map_zero' := map_zero _, map_add' := map_add _ }
    { toFun := fun b => (rootPowerCoordinates A.π m).symm b, map_zero' := map_zero _, map_add' := map_add _ }
    (fun x => (rootPowerCoordinates A.π m).symm_apply_apply x) (((rad A m ^ p) ^ m)⁻¹ + (rad A m ^ m)⁻¹) 1
    (fun x => ?_) (fun b => ?_)
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg (add_nonneg
      (inv_nonneg.2 (pow_pos (pow_pos (rad_pos A m) p) m).le)
      (inv_nonneg.2 (pow_pos (rad_pos A m) m).le)) (norm_nonneg _))).2 fun j => ?_
    exact norm_coord_le_mul_norm A m x j
  · rw [one_mul]
    refine norm_le_of_norm_coord_le A m ((rootPowerCoordinates A.π m).symm b) fun j => ?_
    rw [LinearEquiv.apply_symm_apply]
    exact norm_le_pi_norm b j

def rootExtendedFrobenius : N2 A m ≃+* N1 A m := adjoinRootEquiv (pi2 A) m (pi1 A) A.φ A.φπ

theorem coord_phx_eq_phi_coord (x : N2 A m) (j : Fin m) :
    rootPowerCoordinates (pi1 A) m (rootExtendedFrobenius A m x) j = A.φ (rootPowerCoordinates (pi2 A) m x j) :=
  coord_amap_eq_map_coord (pi2 A) m (pi1 A) A.φ.toRingHom A.φπ x j

theorem norm_extendedFrobenius (f : N2 A m) : ‖rootExtendedFrobenius A m f‖ = ‖f‖ ^ p := by
  have key : ∀ j, ‖rootPowerCoordinates (pi1 A) m (rootExtendedFrobenius A m f) j‖ * (rad A m ^ p) ^ (j : ℕ)
      = (‖rootPowerCoordinates (pi2 A) m f j‖ * rad A m ^ (j : ℕ)) ^ p := fun j => by
    rw [coord_phx_eq_phi_coord, A.nφ, mul_pow, pow_right_comm]
  refine le_antisymm (nrm_le _ _ _ fun j => ?_) ?_
  · rw [key]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (pow_pos (rad_pos A m) _).le)
      (le_nrm _ _ _ f j) p
  · obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite
      (f := fun j : Fin m => ‖rootPowerCoordinates (pi2 A) m f j‖ * rad A m ^ (j : ℕ))
    have h1 : ‖f‖ = ‖rootPowerCoordinates (pi2 A) m f j‖ * rad A m ^ (j : ℕ) := hj.symm
    rw [h1, ← key]
    exact le_nrm _ _ _ (rootExtendedFrobenius A m f) j

end
end PhiModuleTheory.C.AdjoinRootFrobenius
end
section

namespace PhiModuleTheory.C.AnnulusRootExtension
open PhiModuleTheory.C.AdjoinUniformizerRoot PhiModuleTheory.C.AdjoinRootNorm PhiModuleTheory.C.AdjoinRootTeichmuller PhiModuleTheory.C.AdjoinRootFrobenius
noncomputable section

variable {p : ℕ} {F : Type} [NormedField F] (A : AnnulusRings p F) (m : ℕ) [NeZero m] [hI : Fact A.HasIndexTheory]

theorem map1_incl (f : A.B) : map1 A m (incl A.π m f) = incl (pi1 A) m (A.a1 f) :=
  amap_incl_eq_incl A.π m (pi1 A) A.a1 rfl f
theorem map2_incl (f : A.B) : map2 A m (incl A.π m f) = incl (pi2 A) m (A.a2 f) :=
  amap_incl_eq_incl A.π m (pi2 A) A.a2 rfl f
theorem map1_gen : map1 A m (gen A.π m) = gen (pi1 A) m := amap_gen_eq_gen A.π m (pi1 A) A.a1 rfl
theorem map2_gen : map2 A m (gen A.π m) = gen (pi2 A) m := amap_gen_eq_gen A.π m (pi2 A) A.a2 rfl
theorem extendedFrobenius_incl (f : A.B2) : rootExtendedFrobenius A m (incl (pi2 A) m f) = incl (pi1 A) m (A.φ f) :=
  amap_incl_eq_incl (pi2 A) m (pi1 A) A.φ.toRingHom A.φπ f
theorem extendedFrobenius_root : rootExtendedFrobenius A m (gen (pi2 A) m) = gen (pi1 A) m :=
  amap_gen_eq_gen (pi2 A) m (pi1 A) A.φ.toRingHom A.φπ

theorem norm_incl_firstRadius (f : A.B1) : nrm (pi1 A) m (rad A m ^ p) (incl (pi1 A) m f) = ‖f‖ :=
  nrm_incl m (pi1 A) (rad A m ^ p) f
theorem norm_incl_secondRadius (f : A.B2) : nrm (pi2 A) m (rad A m) (incl (pi2 A) m f) = ‖f‖ :=
  nrm_incl m (pi2 A) (rad A m) f

theorem norm_incl (f : A.B) : ‖(show Bd A m from incl A.π m f)‖ = ‖f‖ := by
  rw [norm_Bd, A.nm f]
  show max (nrm (pi1 A) m (rad A m ^ p) (map1 A m (incl A.π m f)))
    (nrm (pi2 A) m (rad A m) (map2 A m (incl A.π m f))) = _
  rw [map1_incl, map2_incl, norm_incl_firstRadius, norm_incl_secondRadius]

def rootExtensionInclusion : A.B →+* Bd A m := incl A.π m

theorem continuous_rootExtensionInclusion : Continuous (rootExtensionInclusion A m) :=
  AddMonoidHomClass.continuous_of_bound (rootExtensionInclusion A m) 1 fun f => by
    rw [one_mul]
    exact (norm_incl A m f).le

theorem x_dense (f : Bd A m) (ε : ℝ) (he : 0 < ε) :
    ∃ x, ‖f - (show Bd A m from teichmullerDigitSum (extensionTeichmuller A.tm A.π m) (adjoinedRootUnit A.π m) x)‖ < ε := by
  choose y hy using fun j => A.dense (rootPowerCoordinates A.π m f j) (ε / 2) (half_pos he)
  refine ⟨asm m y, lt_of_le_of_lt (norm_le_of_norm_coord_le A m _ fun j => ?_) (half_lt_self he)⟩
  have h0 : rootPowerCoordinates A.π m (teichmullerDigitSum (extensionTeichmuller A.tm A.π m) (adjoinedRootUnit A.π m) (asm m y)) j = teichmullerDigitSum A.tm A.π (y j) := by
    rw [coord_dsum_eq_dsum_part, part_asm]
  have h1 : rootPowerCoordinates A.π m (show Adj A.B A.π m from
        f - (show Bd A m from teichmullerDigitSum (extensionTeichmuller A.tm A.π m) (adjoinedRootUnit A.π m) (asm m y))) j
      = rootPowerCoordinates A.π m f j - teichmullerDigitSum A.tm A.π (y j) :=
    (congrFun (map_sub (rootPowerCoordinates A.π m) f _) j).trans (congrArg (rootPowerCoordinates A.π m f j - ·) h0)
  exact le_of_eq_of_le (congrArg norm h1) (hy j).le

theorem x_hp : (p : Bd A m) = (show Bd A m from gen A.π m) ^ (A.e * m) := by
  have h := congrArg (rootExtensionInclusion A m) A.hp
  rw [map_natCast, map_pow] at h
  refine h.trans ?_
  have h2 : rootExtensionInclusion A m (A.π : A.B) = (show Bd A m from gen A.π m) ^ m := (gen_pow A.π m).symm
  rw [h2, ← pow_mul, mul_comm]

theorem x_carry (n : ℕ) (c : Fin n → F) (s : Fin n → ℤ) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ j, ‖c j‖ ≤ C) : ∃ d : ℕ → F, (∀ k, ‖d k‖ ≤ C) ∧
      HasSum (fun k => rootExtensionInclusion A m (A.tm (d k)) * (show Bd A m from gen A.π m) ^ (A.e * m * (k + 1)))
        (∑ j, (s j : Bd A m) * rootExtensionInclusion A m (A.tm (c j)) - rootExtensionInclusion A m (A.tm (∑ j, (s j : F) * c j))) := by
  obtain ⟨d, hd, hs⟩ := A.carry n c s C hC hc
  refine ⟨d, hd, ?_⟩
  have h := hs.map (rootExtensionInclusion A m) (continuous_rootExtensionInclusion A m)
  have h2 : rootExtensionInclusion A m (A.π : A.B) = (show Bd A m from gen A.π m) ^ m := (gen_pow A.π m).symm
  have e1 : (rootExtensionInclusion A m) ∘ (fun k => A.tm (d k) * (A.π : A.B) ^ (A.e * (k + 1)))
      = fun k => rootExtensionInclusion A m (A.tm (d k)) * (show Bd A m from gen A.π m) ^ (A.e * m * (k + 1)) := by
    funext k
    rw [Function.comp_apply, map_mul, map_pow, h2, ← pow_mul]
    congr 2
    ring
  have e2 : rootExtensionInclusion A m (∑ j, (s j : A.B) * A.tm (c j) - A.tm (∑ j, (s j : F) * c j))
      = ∑ j, (s j : Bd A m) * rootExtensionInclusion A m (A.tm (c j)) - rootExtensionInclusion A m (A.tm (∑ j, (s j : F) * c j)) := by
    rw [map_sub, map_sum]
    simp only [map_mul, map_intCast]
  rwa [e1, e2] at h

def ext : AnnulusRings p F where
  B := Bd A m
  B1 := N1 A m
  B2 := N2 A m
  nB := instBdNormed A m
  nB1 := instNormedCommRingNormedAdjoin (pi1 A) m (rad A m ^ p)
  nB2 := instNormedCommRingNormedAdjoin (pi2 A) m (rad A m)
  cB := instBdComplete A m
  cB1 := instCompleteSpaceNormedAdjoin (pi1 A) m (rad A m ^ p)
  cB2 := instCompleteSpaceNormedAdjoin (pi2 A) m (rad A m)
  uB := instBdUltra A m
  uB1 := instUltrametricNormedAdjoin (pi1 A) m (rad A m ^ p)
  uB2 := instUltrametricNormedAdjoin (pi2 A) m (rad A m)
  e := A.e * m
  he := Nat.mul_pos A.he (Nat.pos_of_ne_zero (NeZero.ne m))
  ρ := rad A m
  ρ0 := rad_pos A m
  ρ1 := rad_lt A m
  a1 := map1 A m
  a2 := map2 A m
  φ := rootExtendedFrobenius A m
  tm := extensionTeichmuller A.tm A.π m
  π := adjoinedRootUnit A.π m
  hp := x_hp A m
  nm := norm_Bd A m
  nφ := norm_extendedFrobenius A m
  φtm x := by
    show rootExtendedFrobenius A m (map2 A m (incl A.π m (A.tm x))) = map1 A m (incl A.π m (A.tm (x ^ p)))
    rw [map2_incl, extendedFrobenius_incl, map1_incl, A.φtm]
  φπ := by
    show rootExtendedFrobenius A m (map2 A m (gen A.π m)) = map1 A m (gen A.π m)
    rw [map2_gen, extendedFrobenius_root, map1_gen]
  term1 := side_term A.tm A.π m (pi1 A) (rad A m ^ p) A.a1 rfl (norm_firstRestriction_teichmuller A)
  term2 := side_term A.tm A.π m (pi2 A) (rad A m) A.a2 rfl (norm_secondRestriction_teichmuller A)
  orth1 := side_orth A.tm A.π m (pi1 A) (rad A m ^ p) A.a1 rfl (by rw [rootRadius_pow_pow]; exact A.orth1)
  orth2 := side_orth A.tm A.π m (pi2 A) (rad A m) A.a2 rfl (by rw [rad_pow]; exact A.orth2)
  dense := x_dense A m
  dense1 := side_dense A.tm A.π m (pi1 A) (rad A m ^ p) A.a1 rfl A.dense1
  dense2 := side_dense A.tm A.π m (pi2 A) (rad A m) A.a2 rfl A.dense2
  carry := x_carry A m

def firstRadiusInclusion : A.B1 →+* N1 A m := incl (pi1 A) m
def secondRadiusInclusion : A.B2 →+* N2 A m := incl (pi2 A) m

theorem sum_firstRadiusInclusion_mul_pow (b : Fin m → A.B1) : (∑ j : Fin m, firstRadiusInclusion A m (b j) *
    (map1 A m (gen A.π m)) ^ (j : ℕ)) = comb (pi1 A) m b := by
  rw [map1_gen]
  rfl

theorem sum_secondRadiusInclusion_mul_pow (b : Fin m → A.B2) : (∑ j : Fin m, secondRadiusInclusion A m (b j) *
    (map2 A m (gen A.π m)) ^ (j : ℕ)) = comb (pi2 A) m b := by
  rw [map2_gen]
  rfl

def rootExtensionData₂ : RootExtensionData A (ext A m) m where
  hm := Nat.pos_of_ne_zero (NeZero.ne m)
  β := rootExtensionInclusion A m
  β1 := firstRadiusInclusion A m
  β2 := secondRadiusInclusion A m
  he := rfl
  hρ := rad_pow A m
  a1 := map1_incl A m
  a2 := map2_incl A m
  φ := extendedFrobenius_incl A m
  tm _ := rfl
  π := (gen_pow A.π m).symm
  n1 := norm_incl_firstRadius A m
  n2 := norm_incl_secondRadius A m
  bij := comb_bij A.π
  bij1 := by
    have h : (fun b : Fin m → A.B1 => ∑ j : Fin m, firstRadiusInclusion A m (b j) *
        (map1 A m (gen A.π m)) ^ (j : ℕ)) = comb (pi1 A) m := funext (sum_firstRadiusInclusion_mul_pow A m)
    have h2 := comb_bij (m := m) (pi1 A)
    rw [← h] at h2
    exact h2
  bij2 := by
    have h : (fun b : Fin m → A.B2 => ∑ j : Fin m, secondRadiusInclusion A m (b j) *
        (map2 A m (gen A.π m)) ^ (j : ℕ)) = comb (pi2 A) m := funext (sum_secondRadiusInclusion_mul_pow A m)
    have h2 := comb_bij (m := m) (pi2 A)
    rw [← h] at h2
    exact h2
  co1 b i := by
    have h := le_nrm (pi1 A) m (rad A m ^ p) (comb (pi1 A) m b) i
    rw [coord_comb_eq_self, ← sum_firstRadiusInclusion_mul_pow A m b] at h
    exact h
  co2 b i := by
    have h := le_nrm (pi2 A) m (rad A m) (comb (pi2 A) m b) i
    rw [coord_comb_eq_self, ← sum_secondRadiusInclusion_mul_pow A m b] at h
    exact h

end
end PhiModuleTheory.C.AnnulusRootExtension

namespace PhiModuleTheory.C
variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

theorem rootExtensionExists_of_indexTheory (h1 : T.AnnulusIndexTheory p F) : T.RootExtensionExists p F := fun A m hm => by
  have : NeZero m := ⟨hm.ne'⟩
  have : Fact A.HasIndexTheory := ⟨h1 A⟩
  exact ⟨AnnulusRootExtension.ext A m, ⟨AnnulusRootExtension.rootExtensionData₂ A m⟩⟩

end PhiModuleTheory.C
end
