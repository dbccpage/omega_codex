import Gln.GaussianModel.RankTwo.Lattices.Overgroups.IrrationalSlope
import Gln.GaussianModel.RankTwo.Lattices.Overgroups.FiniteCovolume

noncomputable section
namespace RankTwoForms.Lattices.Overgroups
open Matrix Filter Topology Set NumberField
open scoped MatrixGroups
variable {S : Submonoid G} {g h : G} {R : Subring Arch}

local notation "ρ" => Prod.fst (Leg.root Leg.mu)
local notation "σ" => Prod.fst (Leg.root Leg.mu⁻¹)
theorem root_inv : ρ * σ = 1 := congrArg Prod.fst Leg.mu.root_mul_inv
theorem root_sq : ρ ^ 2 = toArch auxMu := congrArg Prod.fst mu_root_sq

def adjoint (R : Subring Arch) : Subgroup G where
  carrier := {h | ∀ i j k l, (h i j).1 * (h k l).1 ∈ R}
  one_mem' := by simp [Fin.forall_fin_two]
  mul_mem' {g h} a b i j k l := by
    simp only [mul_entry, Prod.fst_add, Prod.fst_mul, add_mul, mul_add, mul_mul_mul_comm (g _ _).1 (h _ _).1]
    refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_) <;> exact mul_mem (a ..) (b ..)
  inv_mem' {h} (a : ∀ i j k l, (h i j).1 * (h k l).1 ∈ R) := by simp [Fin.forall_fin_two, adjugate_fin_two, a]

abbrev integers : Subring Arch := (toArch.comp (algebraMap FldInt Fld)).range

theorem finite_arch {A : Fin 2 → Fin 2 → Set Arch} (f : ∀ i j, (A i j).Finite) : {h : G | ∀ i j, (h i j).1 ∈ A i j}.Finite :=
  ((Finite.pi' fun i => .pi' fun j => (f i j).prod (finite_univ (α := ModN))).preimage
    (f := fun (h : G) (i j : Fin 2) => h i j) Subtype.val_injective.injOn).subset fun _ m i j => ⟨m i j, trivial⟩

theorem countable_adjoint (c : (R : Set Arch).Countable) : (adjoint R : Set G).Countable := by
  have : Countable R := c.to_subtype
  refine (countable_iUnion fun y : Fin 2 → Fin 2 → R => 
    (finite_arch fun i j => (Finite.pi' fun v => (Polynomial.nthRoots 2 ((y i j).1 v)).finite_toSet).preimage DFunLike.coe_injective.injOn).countable).mono
    fun h m => mem_iUnion.2 ⟨fun i j => ⟨_, m i j i j⟩, fun i j v => by simp [sq]⟩

theorem mem_adjoint (s : ∀ γ, Slope (h * ofInt γ)) : h ∈ adjoint toArch.range := by
  obtain ⟨u, e, f, x, y⟩ := s (.upper 1)
  obtain ⟨t, p', q', b, d⟩ : Slope h := by simpa using s 1
  obtain ⟨s, p, q, a, c⟩ : ∃ s p q, (h 0 0).1 = s * toArch p ∧ (h 1 0).1 = s * toArch q := by
    obtain ⟨s, p, q, k⟩ := s .fricke
    simp only [mul_entry] at k; simp at k
    exact ⟨-ρ * s, p, q, by linear_combination -ρ * k.1 - (h 0 0).1 * root_inv, by linear_combination -ρ * k.2 - (h 1 0).1 * root_inv⟩
  simp only [mul_entry] at x y
  simp at x y
  have k := congrArg Prod.fst (det_eq h)
  simp only [Prod.fst_sub, Prod.fst_mul, Prod.fst_one, a, b, c, d] at k x y
  have inv {z : Arch} (r) (e : z * toArch r = 1) : z ∈ toArch.range := ⟨r⁻¹, ArchOf.ext fun v => (map_inv₀ v.embedding r).trans (inv_eq_of_mul_eq_one_left congr($e v))⟩
  have α : s * u * toArch (p * f - q * e) = 1 := by simp only [map_sub, map_mul]; linear_combination k - s * toArch p * y + s * toArch q * x
  have β : t * u * toArch (q' * e - p' * f) = 1 := by simp only [map_sub, map_mul]; linear_combination k + t * toArch p' * y - t * toArch q' * x
  have st := inv (z := s * t) (p * q' - p' * q) (by simp only [map_sub, map_mul]; linear_combination k)
  have m i j : ![s, t] i * ![s, t] j ∈ toArch.range := by
    fin_cases i <;> fin_cases j
    · convert mul_mem (mul_mem st (inv _ α)) (toArch.mem_range_self (q' * e - p' * f)) using 1; change s * s = _; linear_combination -s * s * β
    · exact st
    · exact mul_comm s t ▸ st
    · convert mul_mem (mul_mem st (inv _ β)) (toArch.mem_range_self (p * f - q * e)) using 1; change t * t = _; linear_combination -t * t * α
  have e i j : (h i j).1 = ![s, t] j * toArch (!![p, p'; q, q'] i j) := by fin_cases i <;> fin_cases j; exacts [a, b, c, d]
  intro i j k l
  rw [e, e, mul_mul_mul_comm, ← map_mul]; exact mul_mem (m ..) (toArch.mem_range_self _)

open Polynomial in
theorem isIntegral_trace {g : SL(2, ℂ)} {n : ℕ} (p : 0 < n) (i : IsIntegral ℤ ((g ^ n) 0 0 + (g ^ n) 1 1)) : IsIntegral ℤ (g 0 0 + g 1 1) := by
  obtain ⟨x, y, s, m⟩ : ∃ x y : ℂ, g 0 0 + g 1 1 = x + y ∧ x * y = 1 :=
    have ⟨r, e⟩ := IsAlgClosed.exists_eq_mul_self ((g 0 0 + g 1 1) ^ 2 - 4)
    ⟨(g 0 0 + g 1 1 + r) / 2, (g 0 0 + g 1 1 - r) / 2, by ring, by linear_combination e / 4⟩
  have e (n : ℕ) : (g ^ n) 0 0 + (g ^ n) 1 1 = x ^ n + y ^ n := by
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simpa
    | more n a b =>
      have := det_eq g
      simp only [pow_succ, mul_entry] at b ⊢
      generalize g ^ n = k at *; grind
  have k {x y : ℂ} (m : x * y = 1) (i : IsIntegral ℤ (x + y)) : IsIntegral ℤ x :=
    isIntegral_trans (A := integralClosure ℤ ℂ) x ⟨X ^ 2 - C ⟨_, i⟩ * X + 1, by monicity!, by simp; linear_combination -m⟩
  replace m : x ^ n * y ^ n = 1 := by simp [← mul_pow, m]
  rw [e] at i
  exact s ▸ ((k m i).of_pow p).add ((k (mul_comm (x ^ n) _ ▸ m) (add_comm (x ^ n) _ ▸ i)).of_pow p)

def algInt : Subring Arch := ⨅ v, (integralClosure ℤ ℂ).toSubring.comap (ArchOf.eval v).toRingHom
variable {x y : Arch}
theorem mem_algInt : x ∈ algInt ↔ ∀ v, IsIntegral ℤ (x v) := Subring.mem_iInf

theorem mem_integers : x ∈ integers ↔ x ∈ toArch.range ∧ x ∈ algInt := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, rfl⟩; exact ⟨⟨a, rfl⟩, mem_algInt.2 fun v => a.isIntegral_coe.map v.embedding.toIntAlgHom⟩
  · rintro ⟨⟨a, rfl⟩, i⟩
    obtain ⟨v⟩ : Nonempty (InfinitePlace Fld) := inferInstance
    exact ⟨⟨a, (isIntegral_algHom_iff v.embedding.toIntAlgHom v.embedding.injective).1 (mem_algInt.1 i v)⟩, rfl⟩
theorem int_mem (a : FldInt) : toArch a ∈ algInt := (mem_integers.1 ⟨a, rfl⟩).2

open Polynomial in
theorem mem_of_add_mul (a : x + y ∈ algInt) (m : x * y ∈ algInt) : x ∈ algInt ∧ y ∈ algInt :=
  have k : x ∈ algInt := mem_algInt.2 fun v => isIntegral_trans (A := integralClosure ℤ ℂ) _
    ⟨X ^ 2 - C ⟨_, mem_algInt.1 a v⟩ * X + C ⟨_, mem_algInt.1 m v⟩, by monicity!, by simp; ring⟩
  ⟨k, (add_mem_cancel_left k).1 a⟩
theorem root_mem : ρ ∈ algInt := (mem_of_add_mul (y := -ρ) (by simp) (by simp [← sq, root_sq, int_mem])).1

theorem mem_of_root_mul (r : x ∈ toArch.range) (m : ρ * x ∈ algInt) : ∃ a : FldInt, toArch a = x := by
  have k := root_sq ▸ toArch.mem_range_self auxMu
  obtain ⟨a, (e : toArch a = _)⟩ := mem_integers.2 ⟨mul_mem k r, by convert mul_mem root_mem m using 1; ring⟩
  obtain ⟨b, (f : toArch b = _)⟩ := mem_integers.2 ⟨mul_mem k (mul_mem r r), by convert mul_mem m m using 1; ring⟩
  obtain ⟨c, rfl⟩ : auxMu ∣ a := by
    have d : auxMu ∣ a ^ 2 := ⟨b, RingOfIntegers.ext (toArch.injective (by simp only [map_pow, map_mul, e, f, ← root_sq]; ring))⟩
    rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd, auxMu, datum.span_mu] at d ⊢
    exact Fintype.prod_dvd_of_coprime (fun i j n => (datum.aux i).isCoprime_of_ne _ (datum.aux_injective.ne n)) fun i =>
      (datum.aux i).prime.dvd_of_dvd_pow (Ideal.span_singleton_pow a 2 ▸ (Finset.dvd_prod_of_mem (fun i => (datum.aux i).asIdeal) (Finset.mem_univ i)).trans d)
  rw [RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul, ← root_sq] at e
  exact ⟨c, ((IsUnit.of_mul_eq_one _ root_inv).pow 2).mul_left_cancel e⟩

def middle (h : G) : Matrix (Fin 2) (Fin 2) Arch := !![(h 0 0).1, ρ * (h 0 1).1; σ * (h 1 0).1, (h 1 1).1]

def normaliser : Subgroup G := adjoint toArch.range ⊓ {
  carrier := {h | ∀ i j, middle h i j ∈ algInt}
  one_mem' := by simp [middle, Fin.forall_fin_two]
  mul_mem' {g h} a b i j := by
    convert add_mem (mul_mem (a i 0) (b 0 j)) (mul_mem (a i 1) (b 1 j)) using 1
    have := root_inv
    simp only [middle, mul_entry]; fin_cases i <;> fin_cases j <;> simp <;> grind
  inv_mem' := by simp +contextual [middle, Fin.forall_fin_two, adjugate_fin_two] }

theorem Γ_le : Γ ≤ normaliser := by
  rw [Γ_def, sup_le_iff, Subgroup.zpowers_le]
  refine ⟨?_, fun i j k l => ?_, by simp [middle, Fin.forall_fin_two, root_inv, mul_comm σ]⟩
  · rintro _ ⟨γ, ⟨c, e⟩, rfl⟩
    refine ⟨fun i j k l => mul_mem ⟨γ i j, rfl⟩ ⟨γ k l, rfl⟩, ?_⟩
    simp [middle, Fin.forall_fin_two, int_mem, mul_mem root_mem, e, ← root_sq, sq, ← mul_assoc, mul_comm σ ρ, root_inv]
  · have s : σ * σ ∈ toArch.range := ⟨(auxMu : Fld)⁻¹, left_inv_eq_right_inv (a := ρ ^ 2) (by simp [root_sq, ← map_mul]) (by have := root_inv; grind)⟩
    rw [← ofInt_fricke, ofInt_apply, ofInt_apply, IntMat.leg, ite_eq_right IntMat.fricke_notMem_even, Prod.fst_mul, Prod.fst_mul, mul_mul_mul_comm]
    exact mul_mem s (mul_mem (toArch.mem_range_self _) (toArch.mem_range_self _))

theorem finite_normaliser : ((↑) '' (normaliser : Set G) : Set Lat).Finite := by
  have c : IsClosed (integers : Set Arch) := Metric.isClosed_of_pairwise_le_dist one_pos <| by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ n
    simpa [dist_eq_norm] using (one_le_norm_toAdele (sub_ne_zero.2 (ne_of_apply_ne _ n))).trans_eq (norm_toAdele _)
  have : Countable Fld := Finsupp.Countable.of_moduleFinite (R := ℚ)
  refine (finite_cosets normaliser.isClosed_topologicalClosure ((countable_adjoint (R := toArch.range) (countable_range _)).mono ?_)
    (Γ_le.trans normaliser.le_topologicalClosure)).subset (image_mono subset_closure)
  intro h m i j k l
  have e {h} (m : h ∈ normaliser) i j : ρ * (h i j).1 ∈ algInt := by
    fin_cases i <;> fin_cases j
    exacts [mul_mem root_mem (m.2 0 0), m.2 0 1, mul_mem root_mem (by simpa [middle, ← mul_assoc, root_inv] using mul_mem root_mem (m.2 1 0)), mul_mem root_mem (m.2 1 1)]
  have : toArch auxMu * ((h i j).1 * (h k l).1) ∈ integers := closure_minimal (t := (fun h : G => toArch auxMu * ((h i j).1 * (h k l).1)) ⁻¹' integers)
    (fun h m => mem_integers.2 ⟨mul_mem ⟨_, rfl⟩ (m.1 i j k l), by convert mul_mem (e m i j) (e m k l) using 1; rw [← root_sq]; ring⟩) (c.preimage (by fun_prop)) m
  have := mul_mem (toArch.mem_range_self (auxMu : Fld)⁻¹) (mem_integers.1 this).1
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (by simp), map_one, one_mul] at this

theorem mem_Γ_of (m : ∀ i j, ∃ a : FldInt, h i j = (1 : G) i j + toAdele auxMu * a) : h ∈ Γ := by
  choose a e using m
  replace e i j : toAdele ((1 : SL(2, FldInt)) i j + auxMu * a i j) = h i j := by rw [e, map_add, map_mul, ← ofSL_apply, map_one]
  obtain ⟨γ, k⟩ : ∃ γ : SL(2, FldInt), ∀ i j, γ i j = (1 : SL(2, FldInt)) i j + auxMu * a i j :=
    ⟨⟨.of fun i j => (1 : SL(2, FldInt)) i j + auxMu * a i j, toAdele_injective (by simpa only [det_fin_two, map_sub, map_mul, of_apply, e, map_one] using det_eq h)⟩, fun _ _ => rfl⟩
  rw [← show ofSL γ = h from Matrix.SpecialLinearGroup.ext _ _ fun i j => by rw [ofSL_apply, k, e]]
  exact ofSL_mem (by simp [mem_Γ₀, k])

theorem exists_conj (m : h ∈ adjoint toArch.range) : ∃ N ≠ 0, ∀ γ ∈ Γm N, h⁻¹ * γ * h ∈ Γ := by
  choose x e using m
  obtain ⟨D, d⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors FldInt) fun w : (_ × _) × _ × _ => x w.1.1 w.1.2 w.2.1 w.2.2
  choose y d using d
  have k i j k l : toAdele D * natLevel * (h i j * h k l) ∈ toAdele.range :=
    ⟨natLevel * y ((i, j), k, l), Prod.ext (by simp [show ∀ w, (y w : Fld) = _ from d, Algebra.smul_def, e]; ring) (by simp)⟩
  replace k i j a b : toAdele D * natLevel * (h⁻¹ i j * h a b) ∈ toAdele.range := by
    rw [inv_entries]; fin_cases i <;> fin_cases j <;> simp [-RingHom.mem_range, k]
  refine ⟨.span {auxMu * D * natLevel}, by simp [natLevel_pos.ne'], ?_⟩
  rintro _ ⟨γ, m, rfl⟩
  have w := γ.corner_eq.symm
  simp only [SetLike.mem_coe, mem_gamma, Ideal.mem_span_singleton, IntMat.mem_even] at m
  obtain ⟨⟨γ, _, rfl⟩, ⟨a, s⟩, ⟨b, t⟩, ⟨c, u⟩, d, v⟩ := m
  simp only [u, IntMat.mat_of] at s t v w
  refine mem_Γ_of fun i j => ?_
  have z p q a := mul_mem (k i p q j) (toAdele.mem_range_self a)
  obtain ⟨n, e⟩ := add_mem (add_mem (z 0 0 a) (z 0 1 b)) (add_mem (z 1 0 (auxMu * c)) (z 1 1 d))
  use n
  rw [e, ← inv_mul_cancel h]
  simp only [mul_entry, ofInt_of, ofSL_apply, eq_add_of_sub_eq s, t, ← w, eq_add_of_sub_eq v, map_add, map_mul, map_one, map_natCast]; ring

theorem mem_normaliser (c : IsClosed (S : Set G)) (i : ∀ γ, ofInt γ ∈ S) (s : ∀ h ∈ S, Slope h) (m : h ∈ S) : h ∈ normaliser := by
  have r {h} (m : h ∈ S) := mem_adjoint fun γ => s _ (mul_mem m (i γ))
  let Δ : Subgroup G := ⟨S, fun m => have ⟨N, n, k⟩ := exists_conj (r m); have := NeZero.mk n; inv_mem_of_conj c i m (Γm_le N) k⟩
  have : Countable Fld := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have f := finite_cosets (Δ := Δ) c ((countable_adjoint (R := toArch.range) (countable_range _)).mono fun _ => r) fun γ m => i ⟨γ, m⟩
  have t {h} (m : h ∈ S) : (h 0 0).1 + (h 1 1).1 ∈ algInt := mem_algInt.2 fun v => by
    obtain ⟨a, b, l, e⟩ := f.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => ((h ^ n : G) : Lat)) fun n => by exact ⟨_, S.pow_mem m n, rfl⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le l.le
    obtain ⟨γ, e⟩ := mk_eq_mk.1 e
    rw [pow_add, mul_right_inj] at e
    refine isIntegral_trace (g := atPlace v h) (n := n) (by omega) ?_
    rw [← map_pow, ← e]
    have k := (Γ_le (ofInt_mem γ)).2
    exact mem_algInt.1 (add_mem (k 0 0) (k 1 1)) v
  have u {h} (m : h ∈ S) : (h 1 0).1 ∈ algInt := by
    convert sub_mem (t (mul_mem m (i (.upper 1)))) (t m) using 1; simp only [mul_entry]; simp
  have k {x} (r : x ∈ toArch.range) (m : ρ * x ∈ algInt) : x ∈ algInt := have ⟨a, e⟩ := mem_of_root_mul r m; e ▸ int_mem a
  have w : fricke ∈ S := i .fricke
  have a := u (mul_mem w m); have d := u (mul_mem m w); have b := u (mul_mem (mul_mem w m) w); have z := t (mul_mem m w)
  have e := congrArg Prod.fst (det_eq h)
  simp only [mul_entry] at a b d z; simp at a b d z e
  have x := k (r m 0 0 1 0) (by convert mul_mem a (u m) using 1; ring)
  have y := k (mul_mem ⟨_, root_sq.symm⟩ (r m 0 1 1 1)) (by convert mul_mem b d using 1; ring)
  have p := k (r m 0 0 1 1) (mem_of_add_mul (y := -ρ * (h 0 1).1 * (h 1 0).1) (by convert root_mem using 1; linear_combination ρ * e)
    (by convert neg_mem (mul_mem x y) using 1; ring)).1
  have q := mem_of_add_mul (x := ρ * (h 0 1).1) (y := -(σ * (h 1 0).1)) (by convert z using 1; ring)
    (by convert sub_mem (one_mem _) p using 1; linear_combination e - (h 0 1).1 * (h 1 0).1 * root_inv)
  exact ⟨r m, by simpa [middle, Fin.forall_fin_two, mem_of_add_mul (t m) p] using q⟩

def rational : Subgroup G where
  carrier := {h | ∀ i j, (h i j).1 ∈ toArch.range}
  one_mem' i j := ofSL.map_one ▸ toArch.mem_range_self _
  mul_mem' {g h} a b i j := mul_entry g h i j ▸ add_mem (mul_mem (a i 0) (b 0 j)) (mul_mem (a i 1) (b 1 j))
  inv_mem' := by simp +contextual [Fin.forall_fin_two, adjugate_fin_two, -RingHom.mem_range]
theorem mem_rational : h ∈ rational ↔ ∀ i j, (h i j).1 ∈ range toArch := .rfl
theorem ofSL_mem_rational (γ) : ofSL γ ∈ rational := fun i j => ⟨γ i j, rfl⟩
theorem conj_mem_rational (m : h ∈ rational) : fricke * h * fricke⁻¹ ∈ rational := fun i j => by
  have k i j a b : (fricke i j).1 * (fricke⁻¹ a b).1 ∈ toArch.range := by
    simpa [fricke_inv, -coe_fricke, -RingHom.mem_range] using (Γ_le fricke_mem).1 i j a b
  simp only [mul_entry, Prod.fst_add, Prod.fst_mul, add_mul, mul_right_comm _ (h _ _).1]
  refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_) <;> exact mul_mem (k ..) (m ..)

theorem exists_level (m : h ∈ normaliser) (r : h ∈ rational) : ∃ γ, ∀ i j, ((h * ofInt γ) i j).1 = ((1 : G) i j).1 := by
  obtain ⟨a, x⟩ := mem_of_root_mul (r 0 0) (mul_mem root_mem (m.2 0 0))
  obtain ⟨b, y⟩ := mem_of_root_mul (r 0 1) (m.2 0 1)
  obtain ⟨d, w⟩ := mem_of_root_mul (r 1 1) (mul_mem root_mem (m.2 1 1))
  have f := Γ_le fricke_mem
  obtain ⟨c, z⟩ := mem_of_root_mul (conj_mem_rational r 0 1) ((mul_mem (mul_mem f m) (inv_mem f)).2 0 1)
  replace z : toArch auxMu * -toArch c = (h 1 0).1 := by
    have := root_inv; rw [z, ← root_sq]; simp only [mul_entry, inv_entries]; simp; grind
  obtain ⟨γ, e⟩ : ∃ γ, atArch (ofInt γ) = atArch h :=
    ⟨.of ⟨!![a, b; auxMu * -c, d], RingOfIntegers.ext (toArch.injective (by simpa [← x, ← y, ← z, ← w] using congrArg Prod.fst (det_eq h)))⟩ ⟨-c, rfl⟩,
      ext_entries x y (.trans (b := toArch (auxMu * -c : FldInt)) rfl (by simpa using z)) w⟩
  exact ⟨γ⁻¹, fun i j => congr($(show atArch (h * ofInt γ⁻¹) = atArch 1 by simp [e]) i j)⟩

end RankTwoForms.Lattices.Overgroups
