import Gln.GaussianModel.SteinbergForms.Deformation.Sections.NearAdele
import Gln.GaussianModel.SteinbergForms.Legs.Heights.Points.ConjugatingIdeleClasses
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.RemainingPrimes

noncomputable section
namespace SteinbergForms.Deform.Sections
open Abelian CM NumberField Filter Topology Inert
open GaussianFoundations.Ideles (Place Idele)
open scoped ComplexOrder Classical

variable [Datum] {α : Type} {c : Col} {g g' k : (Full D)ˣ} {v : Place F} {x y : Full D} {N : ℕ}

theorem exists_coprime (z : N ≠ 0) : ∃ j k, k.Coprime ℓ ∧ N = ℓ ^ j * k :=
  let ⟨j, k, n, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd z ℓ (Fact.out : ℓ.Prime).ne_one
  ⟨j, k, ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.2 n).symm, e⟩

theorem notMem_of_coprime (c : N.Coprime ℓ) (m : v ∈ primesOverEll) : (N : 𝓞 F) ∉ v.asIdeal := Ideal.IsPrime.notMem_of_isCoprime_of_mem c.symm.cast (mem_primesOverEll.1 m)

theorem pow_notMem (m : v ∉ primesOverEll) (j : ℕ) : ((ℓ ^ j : ℕ) : 𝓞 F) ∉ v.asIdeal := fun h => m (mem_primesOverEll.2 (v.isPrime.mem_of_pow_mem j (by simpa using h)))

theorem nsmul_mem_integersAt (h : (N : 𝓞 F) ∉ v.asIdeal) {x} : N • x ∈ integersAt v ↔ x ∈ integersAt v := by
  rw [← Nat.cast_smul_eq_nsmul (v.adicCompletion F)]
  exact smul_mem_integersAt (by simpa using (FinitePlace.norm_eq_one_iff_notMem F v _).2 h)

theorem mul_mem_integersAt (u : g ∈ CM.units) (m : v ∈ primesOverEll) {x h} : x * Addr.fin v h g.1 ∈ integersAt v ↔ x ∈ integersAt v := by
  simp only [mem_integersAt_ell m, map_mul, norm_mul, Addr.reducedNorm_finiteComponent, show ‖Away.fin v h (reducedNorm₂ g.1)‖ = 1 from u v m, mul_one]

theorem mem_tame_lattice (u : g ∈ CM.units) {a} :
    (lattice g).mkQ a ∈ tame (lattice g) ℓ ↔ ∀ v ∈ primesOverEll, absReducedNorm v a ≤ max 1 (abv v (Cyclic.param D) ^ m) := by
  have e {v} (m : v ∈ primesOverEll) (h) : Addr.fin v h (Alg.of FullAdeleRing a * g.1) ∈ integersAt v ↔ absReducedNorm v a ≤ max 1 (abv v (Cyclic.param D) ^ SteinbergForms.m) := by
    rw [map_mul, mul_mem_integersAt u m, mem_integersAt_ell m, absReducedNorm_eq, abv_apply]; simp
  simp only [Tame.mem_iff, mem_lattice, mem_integers_iff, map_nsmul, smul_mul_assoc]
  refine ⟨fun ⟨k, c, h⟩ v m => (e m (by simp)).1 ((nsmul_mem_integersAt (notMem_of_coprime c m)).1 (h v _)), fun h => ?_⟩
  obtain ⟨N, z, l⟩ := exists_smul_mem (Alg.of FullAdeleRing a * g.1)
  obtain ⟨j, k, c, rfl⟩ := exists_coprime z
  refine ⟨k, c, fun v n => if m : v ∈ primesOverEll then nsmul_mem ((e m n).2 (h v m)) _ else (nsmul_mem_integersAt (pow_notMem m j)).1 ?_⟩
  simpa only [map_nsmul, mul_smul] using mem_integers_iff.1 l v n

theorem integralAt_of_le {x : M} (h : ∀ v ∈ primesOverEll, absReducedNorm v (ofM x : D) ≤ 1) : IntegralAt ℓ x := by
  obtain rfl | z := eq_or_ne x 0
  · exact ⟨1, by simp [isIntegral_zero]⟩
  obtain ⟨N, o, i⟩ := exists_integral_multiples ℤ ℚ {x}
  obtain ⟨j, k, c, e⟩ := exists_coprime (Int.natAbs_ne_zero.2 o)
  let I : Ideal (𝓞 F) := (1 : Submodule (𝓞 M) M).restrictScalars (𝓞 F) |>.comap (.toSpanSingleton (𝓞 F) M (k * x))
  have mem {b : 𝓞 F} : b ∈ I ↔ IsIntegral ℤ (b • (k * x)) := Submodule.mem_one.trans (IsIntegralClosure.isIntegral_iff (A := 𝓞 M)).symm
  refine ⟨k, c, by_contra fun n => ?_⟩
  obtain ⟨J, max, l⟩ := I.exists_le_maximal fun t => n (by simpa using mem.1 (I.eq_top_iff_one.1 t))
  have ml : (ℓ : 𝓞 F) ∈ J := max.isPrime.mem_of_pow_mem j <| l <| mem.2 <| by
    convert (i x (by simp)).zsmul N.sign using 1
    rw [smul_smul, Int.sign_mul_self_eq_natAbs, e]; simp [Algebra.smul_def, mul_assoc]
  let v : Place F := ⟨J, max.isPrime, fun b => by simp [b, NeZero.ne] at ml⟩
  have r := ramified_of_mem (v := v) (mem_primesOverEll.2 ml)
  obtain ⟨a, d, u, rfl⟩ := r.exists_smul z
  have := h v (mem_primesOverEll.2 ml)
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, map_mul, r.int_eq u, mul_one, absReducedNorm_algebraMap, pow_le_one_iff_of_nonneg (by simp) n_ne_zero] at this
  obtain ⟨p, q, f⟩ := v.exists_primeCompl_mul_eq_of_integer a (by simpa [abv_apply, IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion] using this)
  refine q.2 (l (mem.2 ?_))
  convert (k * (algebraMap _ (𝓞 M) p * d)).2 using 1
  rw [← mul_smul_comm, ← algebraMap_smul F, smul_smul, mul_comm _ a, f, Algebra.smul_def]; rfl

theorem standard_lattice (u : g ∈ CM.units) : Standard ℓ (lattice g) := by
  have one : (1 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt
  refine ⟨Submodule.span_le (p := ((tame _ ℓ).comap (lattice g).mkQ.toAddMonoidHom).toIntSubmodule) |>.2 ?_, ofParts.surjective.forall.2 fun x h =>
    ((order_frame ∅ (Fact.out : ℓ.Prime)).2 x).2 fun i => integralAt_of_le fun v e => ?_⟩
  · rintro _ ⟨k, rfl⟩
    refine (mem_tame_lattice u).2 fun v _ => ?_
    grw [map_mul, map_pow, absReducedNorm_gen_eq, absReducedNorm_int, mul_one]
    exact (le_total (abv v (Cyclic.param D)) 1).elim (fun l => le_max_of_le_left (pow_le_one₀ (by simp) l)) fun l => le_max_of_le_right (pow_le_pow_right₀ l k.1.is_le)
  have r := ramified_of_mem e
  have term {a s} (z : 0 ≤ s) (m : a ∈ Cyclic.sums D v s) : absReducedNorm v (Cyclic.gen ^ i.1 * ofM (ofParts.symm a i) : D) ≤ s := by
    induction m using AddSubgroup.closure_induction with
    | mem _ m =>
      obtain ⟨⟨c, j, rfl⟩, l⟩ := m
      obtain ⟨d, rfl⟩ := (frob ^ j.1).surjective c
      rw [← Abelian.gen_pow_mul] at l ⊢
      rw [← ofParts_single j, ofParts.symm_apply_apply]
      obtain rfl | n := eq_or_ne i j <;> simp_all
    | zero => simpa
    | add _ _ _ _ a b => simpa only [map_add, Pi.add_apply, mul_add] using r.add_le a b
    | neg _ _ a => simpa using a
  have l := term (by simp) (r.mem_sums ((mem_tame_lattice u).1 (leAt_refl _ h) v e))
  obtain z | z := eq_or_ne (x i) 0
  · simp [z]
  obtain ⟨k, q⟩ := r.exists_zpow z
  rw [ofParts.symm_apply_apply, map_mul, map_pow, absReducedNorm_gen_eq, q] at l
  have : (ℓ : ℝ) ^ (k * n) ≤ ℓ ^ m := by
    obtain p | p := r.param <;> rw [p] at l
    · grw [← one_le_pow₀ (n := i) one.le, one_mul, max_eq_right (one_le_pow₀ one.le)] at l; exact l
    · rw [max_eq_left (pow_le_one₀ (by simp) (inv_le_one_of_one_le₀ one.le)), inv_pow, inv_mul_le_one₀ (by positivity)] at l
      exact l.trans (pow_le_pow_right₀ one.le i.is_le)
  rw [← zpow_natCast, zpow_le_zpow_iff_right₀ one, n_eq, Nat.cast_succ] at this
  exact q.trans_le (zpow_le_one_of_nonpos₀ one.le (mul_nonpos_of_nonpos_of_nonneg (by by_contra! p; nlinarith) (by positivity)))

theorem exists_ray_polar (f : g ∈ fits {c}) : ∃ ρ : Ray (point {c}) (lattice g), ρ.pol = polar {c} (realMat g.1) ∧ ∀ i, Columns (ρ.gen i) := by
  have pol := pol_of_fits f 1
  let P : Matrix Ix Ix ℂ →ₗ[ℝ] Matrix Ix Ix ℂ :=
    ⟨⟨Legs.Heights.columns, fun _ _ => by ext; simp [Legs.Heights.columns, ite_add_ite]⟩, fun _ _ => by ext; simp [Legs.Heights.columns]⟩
  have col : P (polar {c} (realMat g.1)) = polar {c} (realMat g.1) := by
    have (k l : Ix) (n : k.1 ≠ l.1) : mulMat {c} 1 (realMat g.1) k l = 0 :=
      ite_eq_right_iff.2 fun e => by simp [f.resolve_left (by simp) k.1.1 fun j => n (Prod.ext e j).symm]
    refine Matrix.ext fun k l => ite_eq_left_iff.2 fun n => (Finset.sum_eq_zero fun j _ => ?_).symm
    by_cases e : j.1 = k.1 <;> simp [diagonalClassOfWeights, this, e, n]
  refine (exists_ray (C := Theta.classes (point {c}) (lattice g) ⊓ P.range.toAddSubgroup) inf_le_left ?_ (pol ▸ (polarised {c} g 1).posDef)).imp fun ρ h =>
    ⟨h.1, fun i k l n => let ⟨_, e⟩ := (h.2 i).2; e ▸ ite_eq_right n⟩
  rw [← col]
  refine Submodule.mem_comap.1 (Submodule.span_le.2 (fun H h => ?_) (pol ▸ (polarised {c} g 1).real))
  have r := Legs.Heights.rational_columns h
  obtain ⟨j, z, d⟩ := r.exists_divisible (lattice g) 24 (by simp)
  refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ) |>.2 z.ne')).1 (Submodule.subset_span ⟨?_, _, rfl⟩)
  rw [Nat.cast_smul_eq_nsmul, map_nsmul]; exact ⟨r.1.smul (.all j), d⟩

@[simps] def member (h : g ∈ CM.units ⊓ fits {c}) (b : α → D) : Member c α where
  Λ := lattice g
  standard := standard_lattice h.1
  stable {x} i a m := mem_lattice.2 <| mem_integers_iff.2 fun v n => by
    have l : ‖algebraMap F (v.adicCompletion F) x‖ ≤ 1 := GaussianFoundations.Ideles.isIntegral_iff.1 i v
    have k := mem_integers_iff.1 (mem_lattice.1 m) v n
    rw [show Addr.fin v n (Alg.of FullAdeleRing (x • a) * g.1) = algebraMap F (v.adicCompletion F) x • Addr.fin v n (Alg.of FullAdeleRing a * g.1) by
      simp [Algebra.smul_def, mul_assoc, -algebraMap_smul]]
    exact ⟨fun e => by grw [map_smul, norm_smul, l, k.1 e, one_mul], fun e => by grw [reducedNorm_smul₂, norm_mul, norm_pow, l, one_pow, one_mul, k.2 e]⟩
  site a := torsion g (b a)
  ray := (exists_ray_polar h.2).choose
  columns := (exists_ray_polar h.2).choose_spec.2

variable (h : g ∈ CM.units ⊓ fits {c}) (h' : g' ∈ CM.units ⊓ fits {c}) (b : α → D)

theorem pol_member : (member h b).ray.pol = polar {c} (realMat g.1) := (exists_ray_polar h.2).choose_spec.1

theorem vol_member : (member h b).vol = modulus g ^ n * (polarised {c} 1 1).size := by rw [Member.vol, pol_member]; exact Legs.Heights.vol_eq h.2

abbrev away : Full D →+* Alg D Scal := Alg.map (FullAdeleRing.away lams)

theorem fin_away (v h) : Addr.fin v h (away x) = Addr.fin v (Finset.notMem_empty v) x := Alg.ext_coord fun i => by simp [Alg.coord_map]

theorem realMat_away (x) : realMat (away x) = realMat x := by
  induction x using Alg.induction with
  | smul r d => ext1 w; simp [realMat, val_realSplit, realSplit_of]
  | add _ _ a b => simp only [map_add, a, b]

theorem toPoint_eq (Λ : Submodule ℤ D) [Λ.IsLattice ℚ] (x) : toPoint Λ x = omits_lams_prime.point Λ x := by
  simpa using eventually_mul_iff.1 (omits_lams_prime.eventually_iff (Λ := Λ) (x := x) (a := 1) |>.2 rfl)

theorem toPoint_eq_zero (m : x * g.1 ∈ integers) : toPoint (lattice g) (away x) = 0 := by
  obtain ⟨N, z, e⟩ := omits_lams_prime.exists_point_eq (Λ := lattice g)
  obtain ⟨j, o, l⟩ := exists_multiples_le
  obtain ⟨k, r, c⟩ := exists_smul_multiples g.1
  obtain ⟨a, n⟩ := exists_sub_multiples (mul_ne_zero z (mul_ne_zero r o)) x
  rw [toPoint_eq, ← e (away (Alg.of FullAdeleRing a)) _ (Addr.mem_multiples_iff_fin.2 fun v h => by
    rw [← map_sub, fin_away]; exact Addr.mem_multiples_iff_fin.1 (Addr.multiples_le (dvd_mul_right ..) n) v _), Alg.map_of, Omits.point_of]
  refine toTame_of_mem (mem_lattice.2 ?_)
  simpa [sub_mul] using add_mem (l ((smul_mem_multiples r (x := (Alg.of FullAdeleRing a - x) * g.1)).1 (by
    simpa only [mul_one, mul_smul_comm] using Addr.mul_mem_multiples (Addr.multiples_le (dvd_mul_left ..) n) c))) m

structure Fixes (k : (Full D)ˣ) : Prop where
  real (w) : realMat k.1 w ∈ Matrix.unitaryGroup _ ℂ
  fin : ∀ x ∈ integers, x * k.1 ∈ integers
  site (a) : Alg.of FullAdeleRing (b a) * k.1 - Alg.of FullAdeleRing (b a) ∈ integers

theorem fixes_one : Fixes b 1 := ⟨by simp, by simp, by simp⟩

variable {b} in
theorem close_member (f : Fixes b k) {u} (r : realMat u = realMat (away (g' * k * g⁻¹).1)) (a : Agree ℓ u (away (g' * k * g⁻¹).1)) :
    (member h b).Close (member h' b) u 1 := by
  have e {d d'} (m : Alg.of FullAdeleRing d' * g'.1 * k.1 - Alg.of FullAdeleRing d * g.1 ∈ integers) : toPoint (lattice g) (Alg.of Scal d' * u) = toTame _ ℓ d := by
    have := toPoint_eq_zero (g := g) (x := Alg.of FullAdeleRing d' * (g' * k * g⁻¹).1 - Alg.of FullAdeleRing d) (by simpa [sub_mul, mul_assoc] using m)
    rw [map_sub, map_sub, map_mul, Alg.map_of, Alg.map_of, toPoint_of, sub_eq_zero] at this
    rw [← this, toPoint_eq, toPoint_eq]; exact Omits.point_congr _ fun v h m => by rw [map_mul, a v h m, ← map_mul]
  refine ⟨carries_iff.2 fun d m => (e (d := 0) (by simpa using f.fin _ m)).trans (map_zero _), fun i => e ?_, fun z => le_of_eq ?_⟩
  · simpa [sub_mul] using sub_mem (add_mem (f.fin _ (torsion_spec g' (b i))) (f.site i)) (torsion_spec g (b i))
  have q {g} (f : g ∈ fits {c}) (z) : quad {c} (polar {c} (realMat g.1)) z = ∑ w, ((z * realMat g.1) w * star ((z * realMat g.1) w)).trace.re := by
    rw [quad, herm_polar_self (holo_of_fits f), Complex.ofReal_re, Fintype.sum_prod_type]
    generalize z * realMat g.1 = y
    exact Fintype.sum_congr _ _ fun w => Finset.sum_comm.trans (by simp [Matrix.trace, Matrix.mul_apply, Complex.sq_norm, Complex.normSq_apply])
  rw [pol_member, pol_member, one_mul, q h.2, q h'.2, r, realMat_away, mul_assoc z, ← map_mul, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul, map_mul,
    ← mul_assoc]
  exact Fintype.sum_congr _ _ fun w => by rw [Pi.mul_apply, star_mul, mul_assoc, ← mul_assoc (realMat k.1 w), (f.real w).2, one_mul]

def IsTwist (S : Setup c) (t : (Full D)ˣ) : Prop :=
  ∀ x, realMat (S.act (Full.addr x)) = realMat (away (t.1 * x * t⁻¹.1)) ∧ Agree ℓ (S.act (Full.addr x)) (away (t.1 * x * t⁻¹.1))

theorem exists_extend : ∃ e : Alg D Scal →* Full D, ∀ x, realMat (e (away x)) = realMat x ∧
    ∀ v h, Addr.fin v h (e (away x)) = if v ∈ primesOverEll then 1 else Addr.fin v h x := by
  have n {v} (m : v ∉ primesOverEll) : v ∉ lams := fun h => m (mem_primesOverEll.2 (omits_lams_prime v h))
  have : ∀ y : Alg D Scal, ∃ x : Full D, realMat x = realMat y ∧ ∀ v h, Addr.fin v h x = if m : v ∈ primesOverEll then 1 else Addr.fin v (n m) y := by
    intro y
    obtain ⟨x, e⟩ := Full.addr_surjective (agree y)
    obtain rfl : away x = y := agree.injective e
    refine ⟨1 + (Away.proj ∅ (Away.idem primesOverEll) : FullAdeleRing) • (x - 1), ?_, fun v h => ?_⟩
    · rw [realMat_away]; ext1 w; simp [realMat, val_realSplit]
    · split <;> simp [Away.ev_idem_of_mem, Away.ev_idem, fin_away, Algebra.smul_def, *]
  choose e r f using this
  exact ⟨⟨⟨e, Addr.ext_real (by simp [r]) (by simp [f])⟩, fun _ _ => Addr.ext_real (by simp [r]) fun v h => by by_cases m : v ∈ primesOverEll <;> simp [f, m]⟩,
    by simp [r, f, realMat_away, fin_away]⟩

theorem exists_isTwist (S : Setup c) : ∃ t ∈ CM.units, (∀ m : M, Commute t.1 (Alg.of _ (ofM m))) ∧ IsTwist S t := by
  obtain ⟨e, h⟩ := exists_extend
  have s : Function.Surjective away := fun y => (Full.addr_surjective (agree y)).imp fun _ h => agree.injective h
  refine ⟨Units.map e S.special.twist⁻¹, fun v m => ?_, fun m => ?_, fun x => ?_⟩
  all_goals obtain ⟨y, a⟩ := s S.special.twist⁻¹.1
  · change ‖Away.fin v _ (reducedNorm₂ (e _))‖ = 1
    rw [← Addr.reducedNorm_finiteComponent, ← a, (h y).2]; simp [m]
  · have : away (y * Alg.of _ (ofM m)) = away (Alg.of _ (ofM m) * y) := by simpa [a] using (S.special.commute m).units_inv_left.eq
    rw [Units.coe_map, ← a]
    refine Addr.ext_real (by simpa only [realMat_away, map_mul, h] using congr(realMat $this)) fun v k => ?_
    by_cases m : v ∈ primesOverEll
    · simp [h, m]
    · simpa only [fin_away, map_mul, h, m, ite_false] using congr(Addr.fin v (fun h => m (mem_primesOverEll.2 (omits_lams_prime v h))) $this)
  obtain ⟨z, b⟩ := s S.special.twist.1
  rw [S.act_apply, Full.addr_apply, agree.symm_apply_apply, Units.coe_map, Units.coe_map_inv, inv_inv, ← a, ← b]
  exact ⟨by simp only [realMat_away, map_mul, h], fun v k m => by simp only [fin_away, map_mul, h, mem_primesOverEll, m, ite_false]⟩

end SteinbergForms.Deform.Sections
