import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.TameTorsion
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Places.Basic
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LatticeLevels
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Defs
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HasseNorm.CyclicAlgebras

noncomputable section
namespace SteinbergForms.Abelian
open NumberField Filter Topology GaussianFoundations.Ideles
set_option linter.unusedSectionVars false

variable [Datum] {S : Finset (Place F)} {Λ Λ' Λ'' : Submodule ℤ D} {p N : ℕ} {x y : Alg D (Away S)}

def near (x : Alg D (Away S)) : Filter D := comap (fun d => (1 - Adelic.realUnit S) • Alg.of _ d) (𝓝 ((1 - Adelic.realUnit S) • x))

namespace Tame

theorem mem_multiples_iff : x ∈ Adelic.multiples D S N ↔ ∀ v h i, ‖Away.fin v h (Alg.coords x i)‖ ≤ ‖(N : v.adicCompletion F)‖ := by
  simp only [Addr.mem_multiples_iff_fin, Alg.norm_coords_le, Addr.coords_fin]

theorem smul_mem_multiples : (1 - Adelic.realUnit S) • x ∈ Adelic.multiples D S N ↔ x ∈ Adelic.multiples D S N := by simp [Addr.mem_multiples_iff_fin]

theorem smul_mem_lattice (h : x ∈ Adelic.multiples D S N) : (1 - Adelic.realUnit S) • x ∈ Adelic.lattice D S N :=
  ⟨Addr.mem_finite.2 (by rw [smul_smul, show Adelic.realUnit S * (1 - Adelic.realUnit S) = 0 from Scal.ext (by simp) (by simp), zero_smul]), smul_mem_multiples.2 h⟩

theorem nsmul_mem_multiples (h : x ∈ Adelic.multiples D S 1) (N : ℕ) : N • x ∈ Adelic.multiples D S N := mem_multiples_iff.2 fun v k i => by
  rw [map_nsmul, Pi.smul_apply, map_nsmul, nsmul_eq_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using mem_multiples_iff.1 h v k i)

theorem exists_approx (x : Alg D (Away S)) (z : N ≠ 0) : ∃ d, Alg.of _ d - x ∈ Adelic.multiples D S N := by
  have k (y : Adele F) : ∃ a : F, algebraMap F _ a - y ∈ multiples F N := by
    obtain ⟨a, h⟩ := exists_add_integral (-(algebraMap F _ (N : F)⁻¹ * y))
    refine ⟨N * a, fun v => ?_⟩
    rw [← one_mul y, ← map_one (algebraMap F (Adele F)), ← mul_inv_cancel₀ (Nat.cast_ne_zero.2 z), map_mul, map_mul, mul_assoc, ← mul_sub, map_mul, norm_mul,
      map_natCast, map_natCast, ← neg_add_eq_sub]
    exact mul_le_of_le_one_right (norm_nonneg _) (h v)
  choose a h using fun i => k (Away.adele (Alg.coords x i))
  refine ⟨(basisD D).equivFun.symm a, mem_multiples_iff.2 fun v k i => ?_⟩
  rw [map_sub, Pi.sub_apply, Alg.coord_of, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply, map_sub, Away.fin_algebraMap]
  exact h i v

end Tame

theorem hasBasis_near (x : Alg D (Away S)) : (near x).HasBasis (· ≠ 0) fun N : ℕ => {d | Alg.of _ d - x ∈ Adelic.multiples D S N} := by
  rw [near, ← nhds_translation_sub, comap_comap]
  refine (Addr.hasBasis_small.comap _).congr (fun _ => .rfl) fun N _ => Set.ext fun d => ?_
  simp only [Set.mem_preimage, Function.comp, ← smul_sub]
  refine ⟨fun h => Tame.smul_mem_multiples.1 fun i => (h i).2, fun h i => ?_⟩
  exact small_mono dvd_rfl (by positivity) ((Addr.lattice_eq_small.le (Tame.smul_mem_lattice h)) i)

instance : (near x).NeBot := (hasBasis_near x).neBot_iff.2 (Tame.exists_approx x)

def Omits (S : Finset (Place F)) (p : ℕ) : Prop := ∀ v ∈ S, (p : 𝓞 F) ∈ v.asIdeal

theorem omits_empty : Omits ∅ p := by simp [Omits]
theorem omits_lams_prime : Omits lams ℓ := fun _ h => let ⟨i, e⟩ := mem_places_iff_exists_index.1 h; e ▸ Hasse.ell_mem_lam i

variable [hp : Fact p.Prime] [Λ.IsLattice ℚ] [Λ'.IsLattice ℚ] [Λ''.IsLattice ℚ]

namespace Tame

theorem norm_lt_iff {v : Place F} : ‖(p : v.adicCompletion F)‖ < 1 ↔ (p : 𝓞 F) ∈ v.asIdeal := by
  simpa using FinitePlace.norm_lt_one_iff_mem F v (p : 𝓞 F)

variable (Λ p) in
theorem exists_level : ∃ N : ℕ, N ≠ 0 ∧ ∀ d, (∀ (v : Place F) i, (p : 𝓞 F) ∉ v.asIdeal →
    ‖algebraMap F (v.adicCompletion F) ((basisD D).repr d i)‖ ≤ ‖(N : v.adicCompletion F)‖) → toTame Λ p d = 0 := by
  choose k z m using fun i : _ × _ => exists_nsmul_mem Λ ((RingOfIntegers.basis F i.1 : F) • basisD D i.2)
  obtain ⟨N, z, m⟩ : ∃ N : ℕ, N ≠ 0 ∧ ∀ (a : 𝓞 F) i, N • (a : F) • basisD D i ∈ Λ := ⟨∏ i, k i, (Finset.prod_pos fun i _ => z i).ne', fun a i => by
    rw [← (RingOfIntegers.basis F).sum_repr a, RingOfIntegers.coe_eq_algebraMap, map_sum, Finset.sum_smul, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    obtain ⟨l, e⟩ := Finset.dvd_prod_of_mem k (Finset.mem_univ (j, i))
    rw [map_zsmul, smul_assoc, smul_comm, e, mul_nsmul]; exact zsmul_mem (nsmul_mem (m (j, i)) _) _⟩
  refine ⟨N, z, fun d h => ?_⟩
  rw [← (basisD D).sum_repr d, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨c, e⟩ := (Nat.cast_ne_zero (R := F).2 z).isUnit.dvd (a := (basisD D).repr d i)
  obtain ⟨j, l⟩ : ∃ j : ℕ, ∀ v ∈ {v : Place F | (p : 𝓞 F) ∈ v.asIdeal}, ‖(p : v.adicCompletion F)‖ ^ j * ‖algebraMap F (v.adicCompletion F) c‖ ≤ 1 :=
    ((eventually_all_finite (I := {v : Place F | (p : 𝓞 F) ∈ v.asIdeal}) (by simpa using Ideal.finite_factors (I := .span {(p : 𝓞 F)}) (by simpa using hp.1.ne_zero))).2 fun v m =>
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_lt_iff.2 m)).mul_const _).eventually_le_const (by simp)).exists
  obtain ⟨a, f⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F (p ^ j * c) fun v => by
    rw [← v.valuedAdicCompletion_eq_valuation', ← Valued.toNormedField.norm_le_one_iff]
    show ‖algebraMap F (v.adicCompletion F) (p ^ j * c)‖ ≤ 1
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow]
    refine (em _).elim (l v) fun k => (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (norm_nat_le v p))).trans ?_
    have := h v i k
    rw [e, map_mul, norm_mul, ← map_natCast (algebraMap F (v.adicCompletion F))] at this
    exact (mul_le_iff_le_one_right (norm_pos_iff.2 ((map_ne_zero _).2 (Nat.cast_ne_zero.2 z)))).1 this
  refine toTame_eq_zero.2 ⟨j, ?_⟩
  convert m a i using 1
  rw [RingOfIntegers.coe_eq_algebraMap, f, e]; module

variable (Λ) in
theorem exists_point (o : Omits S p) : ∃ (f : Alg D (Away S) →+ tame Λ p) (N : ℕ), N ≠ 0 ∧ (∀ d, f (Alg.of _ d) = toTame Λ p d) ∧
    ∀ x, (∀ v h i, (p : 𝓞 F) ∉ v.asIdeal → ‖Away.fin v h (Alg.coords x i)‖ ≤ ‖(N : v.adicCompletion F)‖) → f x = 0 := by
  obtain ⟨N, z, l⟩ := exists_level Λ p
  choose a m using fun x : Alg D (Away S) => exists_approx x z
  have k {d} (h : ∀ v h i, (p : 𝓞 F) ∉ v.asIdeal → ‖Away.fin v h (Alg.coords (Alg.of (Away S) d) i)‖ ≤ ‖(N : v.adicCompletion F)‖) :=
    l d fun v i k => by simpa only [Alg.coord_of, Away.fin_algebraMap] using h v (mt (o v) k) i k
  have e {x d} (h : Alg.of _ d - x ∈ Adelic.multiples D S N) : toTame Λ p (a x) = toTame Λ p d := by
    have := sub_mem (m x) h
    rw [sub_sub_sub_cancel_right, ← map_sub] at this
    rw [← sub_eq_zero, ← map_sub]; exact k fun v h i _ => mem_multiples_iff.1 this v h i
  refine ⟨.mk' (fun x => toTame Λ p (a x)) fun x y => (e (by rw [map_add, add_sub_add_comm]; exact add_mem (m x) (m y))).trans (map_add ..), N, z,
    fun d => e (by simp), fun x s => k fun v h i t => ?_⟩
  rw [← sub_add_cancel (Alg.of _ (a x)) x, map_add, Pi.add_apply, map_add]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (mem_multiples_iff.1 (m x) v h i) (s v h i t))

end Tame

variable (p) in
def Agree (x y : Alg D (Away S)) : Prop := ∀ v h, (p : 𝓞 F) ∉ v.asIdeal → Addr.fin v h x = Addr.fin v h y

namespace Omits
variable (o : Omits S p)

variable (Λ) in
@[irreducible] def point : Alg D (Away S) →+ tame Λ p := (Tame.exists_point Λ o).choose

@[simp] theorem point_of (d) : o.point Λ (Alg.of _ d) = toTame Λ p d := by unfold point; exact (Tame.exists_point Λ o).choose_spec.choose_spec.2.1 d

variable (Λ) in
theorem exists_point_eq : ∃ N ≠ 0, ∀ x y, x - y ∈ Adelic.multiples D S N → o.point Λ x = o.point Λ y := by
  obtain ⟨N, z, -, h⟩ := (Tame.exists_point Λ o).choose_spec
  exact ⟨N, z, fun x y m => by unfold point; rw [← sub_eq_zero, ← map_sub]; exact h _ fun v h i _ => Tame.mem_multiples_iff.1 m v h i⟩

theorem point_congr (a : Agree p x y) : o.point Λ x = o.point Λ y := by
  obtain ⟨N, -, -, h⟩ := (Tame.exists_point Λ o).choose_spec
  unfold point; rw [← sub_eq_zero, ← map_sub]
  exact h _ fun v h i k => by rw [← Addr.coords_fin, map_sub, a v h k]; simp

variable (Λ) in
theorem eventually_point (x y z : Alg D (Away S)) : ∀ᶠ d in near y, o.point Λ (x * Alg.of _ d * z) = o.point Λ (x * y * z) := by
  obtain ⟨N, w, h⟩ := o.exists_point_eq Λ
  have t := ((show Continuous fun u => x * (u - (1 - Adelic.realUnit S) • y) * z by fun_prop).tendsto' ((1 - Adelic.realUnit S) • y) 0 (by simp)).eventually_mem
    ((Addr.isOpen_multiples w).mem_nhds (zero_mem _))
  refine (t.comap _).mono fun d m => h _ _ (Tame.smul_mem_multiples.1 ?_)
  rwa [← smul_sub, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul] at m

theorem eventually_iff {a b} : (∀ᶠ d in near x, toTame Λ p (a * d) = b) ↔ o.point Λ (Alg.of _ a * x) = b :=
  (eventually_congr ((o.eventually_point Λ (Alg.of _ a) x 1).mono fun d e => by rw [mul_one, mul_one] at e; rw [← e, ← map_mul, point_of])).trans eventually_const

include o in
theorem exists_near (x : Alg D (Away S)) : ∃ b, ∀ᶠ d in near x, toTame Λ p d = b := ⟨_, by simpa only [one_mul] using (o.eventually_iff (a := 1)).2 rfl⟩

theorem agree (h : ∀ a, o.point Λ (Alg.of _ a * x) = o.point Λ (Alg.of _ a * y)) : Agree p x y := fun v k t => by
  rw [← sub_eq_zero, ← map_sub]
  refine Alg.ext_coord fun i => by_contra fun z => ?_
  let c : D →+ v.adicCompletion F := .mk' (fun d => Away.fin v k (Alg.coords (Alg.of _ d) i)) (by simp)
  obtain ⟨C, b⟩ : ∃ C, ∀ d ∈ Λ, ‖c d‖ ≤ C := by
    obtain ⟨s, e⟩ := Submodule.IsLattice.fg (A := ℚ) (M := Λ)
    refine ⟨∑ d ∈ s, ‖c d‖, fun d m => ?_⟩
    induction e.ge m using Submodule.span_induction with
    | mem d h => exact Finset.single_le_sum (f := (‖c ·‖)) (by simp) h
    | zero => rw [map_zero, norm_zero]; positivity
    | add _ _ x y a b => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (a (e.le x)) (b (e.le y)))
    | smul _ _ x a => rw [map_zsmul]; exact (IsUltrametricDist.norm_zsmul_le ..).trans (a (e.le x))
  have l (a : F) : ‖algebraMap F (v.adicCompletion F) a‖ * ‖Away.fin v k (Alg.coords (x - y) i)‖ ≤ max C 1 := by
    obtain ⟨N, w, e⟩ := o.exists_point_eq Λ
    obtain ⟨d, m⟩ := Tame.exists_approx (Alg.of _ (algebraMap F D a) * (x - y)) w
    obtain ⟨j, u⟩ := toTame_eq_zero.1 (((o.point_of d).symm.trans (e _ _ m)).trans (by rw [mul_sub, map_sub, h, sub_self]))
    have u := b _ u
    rw [map_nsmul, nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow, (norm_nat_le v p).eq_of_not_lt (mt Tame.norm_lt_iff.1 t), one_pow, one_mul] at u
    have := (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max u ((Tame.mem_multiples_iff.1 (neg_mem m) v k i).trans (norm_nat_le v N)))
    rw [Alg.of_algebraMap, ← Algebra.smul_def] at this
    simpa [c, Algebra.smul_def (A := Away S)] using this
  have z : 0 < ‖Away.fin v k (Alg.coords (x - y) i)‖ := norm_pos_iff.2 (by simpa using z)
  obtain ⟨r, g⟩ := NormedField.exists_lt_norm (v.adicCompletion F) (max C 1 / ‖Away.fin v k (Alg.coords (x - y) i)‖)
  exact g.not_ge ((v.denseRange_algebraMap F).induction_on (p := (‖·‖ ≤ _)) r (isClosed_le continuous_norm continuous_const) fun a => (le_div_iff₀ z).2 (l a))

end Omits

def Multiplies (x : Alg D (Away S)) (f : tame Λ p →+ tame Λ' p) : Prop := ∀ a, ∀ᶠ d in near x, f (toTame Λ p a) = toTame Λ' p (a * d)

variable (p Λ Λ') in
def Carries (x : Alg D (Away S)) : Prop := ∀ a ∈ Λ, ∀ᶠ d in near x, toTame Λ' p (a * d) = 0

variable {f f' : tame Λ p →+ tame Λ' p} {g : tame Λ' p →+ tame Λ'' p}

theorem Omits.multiplies_iff (o : Omits S p) : Multiplies x f ↔ ∀ a, f (toTame Λ p a) = o.point Λ' (Alg.of _ a * x) := by
  simp only [Multiplies, eq_comm (a := f _), o.eventually_iff]

theorem Omits.carries_iff (o : Omits S p) : Carries Λ Λ' p x ↔ ∀ a ∈ Λ, o.point Λ' (Alg.of _ a * x) = 0 := by simp only [Carries, o.eventually_iff]

namespace Multiplies

theorem point (h : Multiplies x f) (o : Omits S p) (y) : f (o.point Λ y) = o.point Λ' (y * x) := by
  obtain ⟨d, a, b⟩ := ((o.eventually_point Λ 1 y 1).and (o.eventually_point Λ' 1 y x)).exists
  simp only [one_mul, mul_one] at a b
  rw [← a, ← b, o.point_of, o.multiplies_iff.1 h]

theorem unique (a : Multiplies x f) (b : Multiplies x f') : f = f' :=
  AddMonoidHom.ext (toTame_surjective.forall.2 fun c => let ⟨_, u, v⟩ := ((a c).and (b c)).exists; u.trans v.symm)

theorem of_iff (o : Omits S p) {d : D} : Multiplies (Alg.of (Away S) d) f ↔ ∀ a, f (toTame Λ p a) = toTame Λ' p (a * d) := by
  simp only [o.multiplies_iff, ← map_mul, o.point_of]

theorem add (o : Omits S p) (a : Multiplies x f) (b : Multiplies y f') : Multiplies (x + y) (f + f') := by simp_all [o.multiplies_iff, mul_add]

theorem comp (o : Omits S p) (a : Multiplies x f) (b : Multiplies y g) : Multiplies (x * y) (g.comp f) :=
  o.multiplies_iff.2 (by simp [o.multiplies_iff.1 a, b.point o, mul_assoc])

theorem apply (o : Omits S p) (h : Multiplies x f) {a b} (u : ∀ᶠ d in near y, toTame Λ p d = a) (v : ∀ᶠ d in near (y * x), toTame Λ' p d = b) : f a = b := by
  rw [← (o.eventually_iff (a := 1) (b := a)).1 (by simpa), ← (o.eventually_iff (a := 1) (b := b)).1 (by simpa), h.point o, mul_assoc]

theorem agree_iff (o : Omits S p) (h : Multiplies x f) : Multiplies y f ↔ Agree p x y := by
  simp only [o.multiplies_iff, o.multiplies_iff.1 h]
  exact ⟨o.agree, fun e a => o.point_congr fun v h k => by simp [e v h k]⟩

end Multiplies

def Intertwines (f : tame Λ p →+ tame Λ' p) (e e' : Module.End ℚ D) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ a b, f (toTame Λ p a) = toTame Λ' p b → k • f (toTame Λ p (e a)) = k • toTame Λ' p (e' b)

theorem Omits.exists_multiplies (o : Omits S p) (h : ∀ d, Intertwines f (.mulLeft ℚ d) (.mulLeft ℚ d)) : ∃ x : Alg D (Away S), Multiplies x f := by
  obtain ⟨N, z, lin⟩ : ∃ N : ℕ, 0 < N ∧ ∀ a b, f (toTame Λ p a) = toTame Λ' p b → ∀ d ∈ Λ, N • f (toTame Λ p (d * a)) = N • toTame Λ' p (d * b) := by
    obtain ⟨r, g, top⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (Submodule.IsLattice.fg (A := ℚ) (M := Λ))
    choose k z l using fun i => h (g i)
    refine ⟨∏ i, k i, Finset.prod_pos fun i _ => z i, fun a b e d m => ?_⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (top.ge m)
    simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_zsmul, Finset.smul_sum, smul_comm _ (c _)]
    refine Fintype.sum_congr _ _ fun i => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_nsmul, mul_nsmul]; exact congr(_ • _ • $(l i a b e))
  obtain ⟨L, w, one⟩ := Tame.exists_nsmul_mem Λ (1 : D)
  have ex (j : ℕ) : ∃ d, L • d ∈ Λ' ∧ ∀ a, j.factorial • a ∈ Λ → f (toTame Λ p a) = toTame Λ' p (a * d) := by
    obtain ⟨b, m, e⟩ := Tame.exists_div (k := N * j.factorial * L) (by positivity) (t := f (toTame Λ p (((N * j.factorial : ℕ) : ℚ)⁻¹ • 1)))
      (by rw [← map_nsmul, ← map_nsmul, mul_nsmul, Tame.nsmul_div (by positivity), toTame_of_mem one, map_zero])
    refine ⟨(L : ℚ)⁻¹ • b, by rwa [Tame.nsmul_div w], fun a m => ?_⟩
    have := lin _ _ e.symm _ m
    simp only [← map_nsmul, smul_mul_assoc, mul_smul_comm, mul_one] at this ⊢
    convert this using 3 <;> match_scalars <;> field_simp
  choose d m e using ex
  obtain ⟨C, c, l⟩ : ∃ C : Set (Alg D (Away S)), IsCompact C ∧ ∀ d ∈ Λ', (1 - Adelic.realUnit S) • Alg.of _ d ∈ C := by
    refine Submodule.fg_induction (motive := fun U _ => ∃ C : Set (Alg D (Away S)), IsCompact C ∧ ∀ d ∈ U, (1 - Adelic.realUnit S) • Alg.of _ d ∈ C)
      (fun a => ?_) (fun U W _ _ ⟨_, a, x⟩ ⟨_, b, y⟩ => ⟨_, a.add b, fun d m => ?_⟩) Λ' (Submodule.IsLattice.fg (A := ℚ))
    · let b := basisD D ⟨0, by positivity⟩
      refine ⟨_, (Addr.isCompact_lattice (N := 1)).image (continuous_mul_const (Alg.of _ (b⁻¹ * a))), fun d m => ?_⟩
      obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 m
      refine ⟨_, Tame.smul_mem_lattice (zsmul_mem (x := Alg.of _ b) (Tame.mem_multiples_iff.2 fun v h i => ?_) k), ?_⟩
      · simp only [Alg.coord_of, b, Module.Basis.repr_self, Finsupp.single_apply]; split <;> simp
      · simp only [smul_mul_assoc, ← map_mul, mul_inv_cancel_left₀ (show b ≠ 0 from (basisD D).ne_zero _), map_zsmul]
    · obtain ⟨a, u, b, w, rfl⟩ := Submodule.mem_sup.1 m
      rw [map_add, smul_add]; exact Set.add_mem_add (x a u) (y b w)
  obtain ⟨x, -, t⟩ := c.exists_mapClusterPt (f := atTop) (tendsto_principal.2 (.of_forall fun j => l _ (m j)))
  refine ⟨Alg.of _ ((L : ℚ)⁻¹ • 1) * x, o.multiplies_iff.2 fun a => ?_⟩
  obtain ⟨k, y, m⟩ := Tame.exists_nsmul_mem Λ a
  obtain ⟨K, q, h⟩ := o.exists_point_eq Λ'
  obtain ⟨j, u, v⟩ := ((t.frequently (((show Continuous fun u => Alg.of _ ((L : ℚ)⁻¹ • a) * (u - x) by fun_prop).tendsto' x 0 (by simp)).eventually_mem
    ((Addr.isOpen_multiples q).mem_nhds (zero_mem _)))).and_eventually (eventually_ge_atTop k)).exists
  obtain ⟨i, v⟩ := Nat.dvd_factorial y v
  rw [mul_sub] at u
  rw [e j a (by rw [v, mul_nsmul]; exact nsmul_mem m _), ← mul_assoc, ← map_mul, mul_smul_one, ← h _ _ u, ← o.point_of, mul_smul_comm, ← map_mul,
    mul_smul_comm, smul_mul_assoc, Tame.nsmul_div w]
  exact o.point_congr (by simp [Agree])

end SteinbergForms.Abelian
