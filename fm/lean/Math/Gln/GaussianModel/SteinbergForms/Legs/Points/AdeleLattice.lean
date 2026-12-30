import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LatticeLevels
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LocalCommutators

noncomputable section
namespace SteinbergForms
open NumberField Filter Topology GaussianFoundations.Ideles

variable [Datum]

def primesOverEll : Finset (Place F) := (Ideal.finite_factors (I := .span {(ℓ : 𝓞 F)}) (by simpa using (Fact.out : ℓ.Prime).ne_zero)).toFinset

@[simp] theorem mem_primesOverEll {v} : v ∈ primesOverEll ↔ (ℓ : 𝓞 F) ∈ v.asIdeal := by simp [primesOverEll]

namespace CM

def integers : AddSubgroup (Full D) := (Adelic.multiples D primesOverEll 1).comap (Alg.map (FullAdeleRing.away primesOverEll)).toAddMonoidHom ⊓
  ⨅ v ∈ primesOverEll, (AddSubgroup.closure {x | ‖reducedNorm₂ x‖ ≤ max 1 (‖algebraMap F (v.adicCompletion F) (Cyclic.param D)‖ ^ m)}).comap (Addr.fin (B := D) v (Finset.notMem_empty v)).toAddMonoidHom

section
variable {v : Place F} {x y : Full D} {N : ℕ}

theorem ramified_of_mem (h : v ∈ primesOverEll) : Ramified D v := .of (Datum.norm_param v (mem_primesOverEll.1 h))

theorem norm_reducedNorm_add_le_max_completion (h : v ∈ primesOverEll) (x y : Alg D (v.adicCompletion F)) : ‖reducedNorm₂ (x + y)‖ ≤ max ‖reducedNorm₂ x‖ ‖reducedNorm₂ y‖ := by
  refine (Alg.denseRange_local (B := D) (v := v)).induction_on₂ (p := fun x y => ‖reducedNorm₂ (x + y)‖ ≤ max ‖reducedNorm₂ x‖ ‖reducedNorm₂ y‖)
    (isClosed_le (by fun_prop) (by fun_prop)) (fun a b => ?_) x y
  simp only [← map_add, ← absReducedNorm_eq]
  exact (ramified_of_mem h).add_le (le_max_left ..) (le_max_right ..)

def integersAt (v : Place F) : AddSubgroup (Alg D (v.adicCompletion F)) where
  carrier := {x | (v ∉ primesOverEll → ‖Alg.coords x‖ ≤ 1) ∧ (v ∈ primesOverEll → ‖reducedNorm₂ x‖ ≤ max 1 (‖algebraMap F (v.adicCompletion F) (Cyclic.param D)‖ ^ m))}
  zero_mem' := by simp
  neg_mem' {x} h := ⟨by simpa only [map_neg, norm_neg] using h.1, by
    simpa only [← neg_one_smul (v.adicCompletion F) x, reducedNorm_smul₂, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] using h.2⟩
  add_mem' a b := ⟨fun h => Alg.norm_coords_le.2 fun i => by
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (Alg.norm_coords_le.1 (a.1 h) i) (Alg.norm_coords_le.1 (b.1 h) i)),
    fun h => (norm_reducedNorm_add_le_max_completion h ..).trans (max_le (a.2 h) (b.2 h))⟩

theorem mem_integersAt (h : v ∉ primesOverEll) {x} : x ∈ integersAt v ↔ ‖Alg.coords x‖ ≤ 1 := ⟨(·.1 h), fun a => ⟨fun _ => a, (absurd · h)⟩⟩

theorem mem_integersAt_ell (h : v ∈ primesOverEll) {x} : x ∈ integersAt v ↔ ‖reducedNorm₂ x‖ ≤ max 1 (‖algebraMap F (v.adicCompletion F) (Cyclic.param D)‖ ^ m) :=
  ⟨(·.2 h), fun a => ⟨(absurd h ·), fun _ => a⟩⟩

theorem mem_integers_iff : x ∈ integers ↔ ∀ v h, Addr.fin v h x ∈ integersAt v := by
  have e v k : Addr.fin v k (Alg.map (FullAdeleRing.away primesOverEll) x) = Addr.fin v (Finset.notMem_empty v) x := Alg.ext_coord fun i => by simp [Alg.coord_map]
  have c v (k : v ∈ primesOverEll) : AddSubgroup.closure {x | ‖reducedNorm₂ x‖ ≤ max 1 (‖algebraMap F (v.adicCompletion F) (Cyclic.param D)‖ ^ m)} = integersAt v :=
    (congrArg _ (Set.ext fun _ => (mem_integersAt_ell k).symm)).trans (integersAt v).closure_eq
  simp only [integers, AddSubgroup.mem_inf, AddSubgroup.mem_iInf, AddSubgroup.mem_comap, Addr.mem_multiples_iff_fin, Nat.cast_one, norm_one]
  exact ⟨fun a v _ => ⟨fun k => e v k ▸ a.1 v k, fun k => ((c v k).le (a.2 v k)).2 k⟩,
    fun a => ⟨fun v k => ((e v k).symm ▸ a v _ :).1 k, fun v k => (c v k).ge (a v _)⟩⟩

theorem mem_integers_congr (h : ∀ v h, Addr.fin v h x = Addr.fin v h y) : x ∈ integers ↔ y ∈ integers := by simp only [mem_integers_iff, h]

theorem real_mem_integers (h : ∀ v h, Addr.fin v h x = 0) : x ∈ integers := mem_integers_iff.2 fun v k => h v k ▸ zero_mem _

theorem isOpen_integers : IsOpen (integers : Set (Full D)) := by
  refine integers.isOpen_of_mem_nhds (g := 0) ?_
  have (v : Place F) : ∀ᶠ x : Full D in 𝓝 0, ‖reducedNorm₂ (Addr.fin v (Finset.notMem_empty v) x)‖ < 1 :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by rw [map_zero, reducedNorm_zero₄]; simp)
  filter_upwards [(Addr.isOpen_multiples (B := D) (S := ∅) one_ne_zero).mem_nhds (zero_mem _), primesOverEll.eventually_all.2 fun v _ => this v] with x a b
  exact mem_integers_iff.2 fun v h => ⟨fun _ => by simpa using Addr.mem_multiples_iff_fin.1 a v h, fun k => le_max_of_le_left (b v k).le⟩

theorem smul_mem_multiples (z : N ≠ 0) {k} : N • x ∈ Adelic.multiples D ∅ (N * k) ↔ x ∈ Adelic.multiples D ∅ k := by
  simp only [Addr.mem_multiples_iff_fin]
  refine forall₂_congr fun v h => ?_
  rw [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (v.adicCompletion F), norm_smul, Nat.cast_mul, norm_mul, mul_le_mul_iff_right₀ (by simpa)]

theorem exists_smul_multiples (x : Full D) : ∃ N ≠ 0, N • x ∈ Adelic.multiples D ∅ 1 := by
  choose N z h using fun i => exists_nat_mul_integral (Away.adele (Alg.coords x i))
  refine ⟨∏ i, N i, Finset.prod_ne_zero_iff.2 fun i _ => z i, fun i => ?_⟩
  obtain ⟨k, e⟩ := Finset.dvd_prod_of_mem N (Finset.mem_univ i)
  rw [map_nsmul, Pi.smul_apply, map_nsmul, e, mul_nsmul, nsmul_eq_mul (N i)]
  exact nsmul_mem (mem_multiples_one.2 (h i)) k

theorem exists_multiples_le : ∃ N ≠ 0, Adelic.multiples D ∅ N ≤ integers := by
  obtain ⟨N, z, s⟩ := Addr.hasBasis_small.mem_iff.1 (isOpen_integers.mem_nhds (zero_mem _))
  refine ⟨N, z, fun x h => ?_⟩
  have e v k : Addr.fin v k (x - Adelic.real D ∅ (realMat x)) = Addr.fin v k x := by simp
  have : x - Adelic.real D ∅ (realMat x) ∈ Adelic.small D ∅ N 0 := Addr.lattice_eq_small.le
    ⟨realMat_eq_zero.1 (by simp), Addr.mem_multiples_iff_fin.2 fun v k => e v k ▸ Addr.mem_multiples_iff_fin.1 h v k⟩
  exact (mem_integers_congr e).1 (s fun i => small_mono dvd_rfl (by positivity) (this i))

theorem exists_bound_integersAt (v : Place F) : ∃ C > 0, ∀ x ∈ integersAt v, ‖Alg.coords x‖ ≤ C := by
  by_cases h : v ∈ primesOverEll
  swap; exact ⟨1, one_pos, fun _ a => a.1 h⟩
  obtain ⟨C, p, b⟩ := ((ramified_of_mem h).isCompact_norm_reducedNorm_le_one.image Alg.coords.continuous).isBounded.exists_pos_norm_le
  obtain ⟨r, o, e⟩ : ∃ r ≥ 1, ∀ x ∈ integersAt v, ‖reducedNorm₂ x‖ ≤ r := ⟨_, le_max_left .., fun _ a => a.2 h⟩
  obtain ⟨c, z, l⟩ := NormedField.exists_norm_lt (v.adicCompletion F) (show 0 < r⁻¹ by positivity)
  refine ⟨C / ‖c‖, by positivity, fun x a => (le_div_iff₀' z).2 ?_⟩
  rw [← norm_smul, ← map_smul]
  refine b _ ⟨_, show ‖reducedNorm₂ (c • x)‖ ≤ 1 from ?_, rfl⟩
  grw [reducedNorm_smul₂, norm_mul, norm_pow, pow_le_of_le_one z.le (l.le.trans (inv_le_one_of_one_le₀ o)) n_ne_zero, l, e x a]
  exact inv_mul_le_one

theorem exists_integers_le : ∃ N ≠ 0, ∀ x ∈ integers, N • x ∈ Adelic.multiples D ∅ 1 := by
  choose C p b using exists_bound_integersAt
  obtain ⟨N, z, s⟩ := exists_nat_small primesOverEll fun v => inv_pos.2 (p v)
  refine ⟨N, z, fun x a => Addr.mem_multiples_iff_fin.2 fun v k => ?_⟩
  rw [Nat.cast_one, norm_one]
  by_cases h : v ∈ primesOverEll
  · grw [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (v.adicCompletion F), norm_smul, b v _ (mem_integers_iff.1 a v k), s v h]
    exacts [inv_mul_le_one, (p v).le]
  · exact (mem_integers_iff.1 (nsmul_mem a N) v k).1 h

theorem exists_smul_mem (x : Full D) : ∃ N ≠ 0, N • x ∈ integers := by
  obtain ⟨N, z, h⟩ := exists_multiples_le
  obtain ⟨k, o, a⟩ := exists_smul_multiples x
  exact ⟨N * k, mul_ne_zero z o, h (by simpa only [mul_one, mul_smul] using (smul_mem_multiples z).2 a)⟩

theorem exists_smul_mul_mem (y z : Full D) : ∃ N ≠ 0, ∀ x ∈ integers, N • (y * x * z) ∈ integers := by
  obtain ⟨N, o, h⟩ := exists_multiples_le
  obtain ⟨i, p, a⟩ := exists_smul_multiples y
  obtain ⟨j, q, b⟩ := exists_integers_le
  obtain ⟨k, r, c⟩ := exists_smul_multiples z
  exact ⟨N * (i * j * k), by simp [*], fun x m => h (by
    simpa only [mul_one, smul_mul_smul_comm, smul_smul] using (smul_mem_multiples o).2 (Addr.mul_mem_multiples (Addr.mul_mem_multiples a (b x m)) c))⟩

theorem exists_mul_multiples : ∃ N ≠ 0, ∀ x ∈ integers, ∀ y ∈ Adelic.multiples D ∅ N, x * y ∈ integers ∧ y * x ∈ integers := by
  obtain ⟨N, o, h⟩ := exists_multiples_le
  obtain ⟨j, q, b⟩ := exists_integers_le
  exact ⟨j * N, mul_ne_zero q o, fun x m y k =>
    ⟨h ((smul_mem_multiples q).1 (by simpa only [one_mul, smul_mul_assoc] using Addr.mul_mem_multiples (b x m) k)),
     h ((smul_mem_multiples q).1 (by simpa only [mul_one, mul_smul_comm] using Addr.mul_mem_multiples k (b x m)))⟩⟩

theorem eventually_mul_mem : ∀ᶠ h : (Full D)ˣ in 𝓝 1, ∀ x, x * h.1 ∈ integers ↔ x ∈ integers := by
  obtain ⟨N, o, k⟩ := exists_mul_multiples
  have : ∀ᶠ h : (Full D)ˣ in 𝓝 1, ∀ x ∈ integers, x * h.1 ∈ integers := by
    filter_upwards [((continuous_sub_right (1 : Full D)).comp Units.continuous_val).tendsto' 1 0 (sub_self _)
      ((Addr.isOpen_multiples o).mem_nhds (zero_mem _))] with h a x m
    simpa [mul_sub] using add_mem (k x m _ a).1 m
  filter_upwards [this, (continuous_inv.tendsto' 1 1 inv_one).eventually this] with h a b x using ⟨fun m => by simpa using b _ m, a x⟩

theorem exists_sub_multiples (z : N ≠ 0) (x : Full D) : ∃ a, Alg.of FullAdeleRing a - x ∈ Adelic.multiples D ∅ N := by
  obtain ⟨y, rfl⟩ : ∃ y, N • y = x := ⟨Alg.of FullAdeleRing (N : D)⁻¹ * x, by rw [← smul_mul_assoc, ← map_nsmul]; simp [z]⟩
  choose c h using fun i => exists_add_integral (-Away.adele (Alg.coords y i))
  obtain ⟨a, rfl⟩ := (basisD D).equivFun.surjective c
  have : Alg.of FullAdeleRing a - y ∈ Adelic.multiples D ∅ 1 := fun i => by
    rw [map_sub, Pi.sub_apply, Alg.coord_of, map_sub, ← Away.proj_algebraMap, FullAdeleRing.adele_proj, sub_eq_neg_add]
    exact mem_multiples_one.2 (h i)
  exact ⟨N • a, by simpa only [map_nsmul, smul_sub, mul_one] using (smul_mem_multiples z).2 this⟩

end

def lattice (g : (Full D)ˣ) : Submodule ℤ D := (integers.comap ((AddMonoidHom.mulRight g.1).comp (Alg.of FullAdeleRing).toAddMonoidHom)).toIntSubmodule

theorem mem_lattice {g a} : a ∈ lattice g ↔ Alg.of FullAdeleRing a * g.1 ∈ integers := .rfl

theorem exists_smul_lattice (g a) : ∃ N ≠ 0, N • a ∈ lattice g := by
  simpa only [mem_lattice, map_nsmul, smul_mul_assoc] using exists_smul_mem (Alg.of FullAdeleRing a * g.1)

instance (g) : (lattice g).IsLattice ℚ where
  fg := by
    obtain ⟨j, q, b⟩ := exists_integers_le
    obtain ⟨k, r, c⟩ := exists_smul_multiples g⁻¹.1
    have (a : lattice g) (i) : IsIntegral ℤ ((basisD D).repr ((j * k) • a.1) i) := isIntegral_iff.2 fun v => by
      have := Addr.mul_mem_multiples (b _ (mem_lattice.1 a.2)) c
      rw [smul_mul_smul_comm, Units.mul_inv_cancel_right, ← map_nsmul] at this
      simpa only [Alg.coord_of, ← Away.proj_algebraMap, FullAdeleRing.adele_proj, ev_algebraMap, mul_one, Nat.cast_one, norm_one] using this i v
    let f : lattice g →+ Fin (n ^ 2) → 𝓞 F := .mk' (fun a i => ⟨_, this a i⟩) fun _ _ => funext fun i => RingOfIntegers.ext <|
      show (basisD D).repr (_ • (_ + _)) i = (basisD D).repr _ i + (basisD D).repr _ i by rw [smul_add, map_add]; rfl
    exact Module.Finite.iff_fg.1 <| .of_injective f.toIntLinearMap fun _ _ e => Subtype.ext <| nsmul_right_injective (mul_ne_zero q r) <|
      (basisD D).ext_elem fun i => congr(($e i).1)
  span_eq_top := Submodule.eq_top_iff'.2 fun a =>
    let ⟨N, z, h⟩ := exists_smul_lattice g a
    (Submodule.smul_mem_iff _ ((Nat.cast_ne_zero (R := ℚ)).2 z)).1 (Submodule.subset_span (by rwa [Nat.cast_smul_eq_nsmul]))

theorem exists_torsion (g : (Full D)ˣ) (b : Full D) : ∃ a, Alg.of FullAdeleRing a * g.1 - b ∈ integers := by
  obtain ⟨N, o, h⟩ := exists_multiples_le
  obtain ⟨k, r, c⟩ := exists_smul_multiples g.1
  refine (exists_sub_multiples (mul_ne_zero r o) (b * g⁻¹.1)).imp fun a m => h ((smul_mem_multiples r).1 ?_)
  simpa only [mul_one, mul_smul_comm, sub_mul _ _ g.1, Units.inv_mul_cancel_right] using Addr.mul_mem_multiples m c

def torsion (g : (Full D)ˣ) (b : D) : D := (exists_torsion g (Alg.of FullAdeleRing b)).choose

theorem torsion_spec (g b) : Alg.of FullAdeleRing (torsion g b) * g.1 - Alg.of FullAdeleRing b ∈ integers := (exists_torsion g _).choose_spec

theorem sub_torsion_mem {g a b} : a - torsion g b ∈ lattice g ↔ Alg.of FullAdeleRing a * g.1 - Alg.of FullAdeleRing b ∈ integers := by
  rw [mem_lattice, ← add_mem_cancel_right (torsion_spec g b), map_sub, sub_mul, sub_add_sub_cancel]

theorem smul_torsion_mem {g b} {k : ℕ} : k • torsion g b ∈ lattice g ↔ k • b ∈ lattice 1 := by
  rw [mem_lattice (g := 1), ← add_mem_cancel_left (nsmul_mem (torsion_spec g b) k), mem_lattice, map_nsmul, map_nsmul, Units.val_one, mul_one, ← smul_add,
    sub_add_cancel, smul_mul_assoc]

theorem mem_lattice_unitOf {δ g a} : a ∈ lattice (Alg.unitOf FullAdeleRing δ * g) ↔ a * δ.1 ∈ lattice g := by simp [mem_lattice, mul_assoc]

theorem exists_smul_mul_lattice (d : D) : ∃ N ≠ 0, ∀ g, ∀ a ∈ lattice g, N • d * a ∈ lattice g :=
  (exists_smul_mul_mem (Alg.of FullAdeleRing d) 1).imp fun _ h => ⟨h.1, fun _ _ m => by
    simpa only [mem_lattice, map_mul, map_nsmul, smul_mul_assoc, mul_one, mul_assoc] using h.2 _ (mem_lattice.1 m)⟩

def PrimeTo (N : ℕ) (b : D) : Prop := ∃ k : ℕ, k.Coprime N ∧ k • b ∈ lattice 1

def units : Subgroup (Full D)ˣ where
  carrier := {h | ∀ v ∈ primesOverEll, ‖Away.fin v (Finset.notMem_empty v) (unitReducedNorm h).1‖ = 1}
  one_mem' := by simp
  mul_mem' a b v m := by rw [map_mul, Units.val_mul, map_mul, norm_mul, a v m, b v m, one_mul]
  inv_mem' a v m := by rw [map_inv, map_units_inv, norm_inv, a v m, inv_one]

def det : (Full D)ˣ →* Class F := (QuotientGroup.mk' _).comp (Away.idele.comp unitReducedNorm)

end CM
end SteinbergForms
