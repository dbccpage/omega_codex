import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.BoundedSeries
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.IntegralPoints

noncomputable section

namespace SteinbergForms.Deform.Tube

open SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Half.Coef Submodule Filter
open Algebra (adjoin)
open scoped Pointwise NNReal

variable [SteinbergRankThree.Datum] {𝕜 : Coef}

open Polynomial in
theorem isIntegral_of_points {B A : Type} [CommRing B] [CommRing A] [IsDomain A] [CharZero A] [Algebra 𝕜.int B] [Algebra.FiniteType 𝕜.int B] [Algebra B A]
    {f : A} {b : B} {n : ℕ} (e : algebraMap B A b = (ℓ : A) ^ n * f)
    (h : ∀ φ : B →ₐ[𝕜.int] Cl, (∀ a, ‖φ a‖₊ ≤ 1) → ‖φ b‖₊ ≤ ‖(ℓ : Cl) ^ n‖₊) : IsIntegral B f := by
  obtain ⟨K, _, _, _, _, _⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra A K) (_ : Algebra B K), IsScalarTower B A K ∧ FaithfulSMul A K :=
    ⟨FractionRing A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  have := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective A K)
  have l : (ℓ : K) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero
  replace e : algebraMap B K b = (ℓ : K) ^ n * algebraMap A K f := by simp [IsScalarTower.algebraMap_apply B A K, e]
  rw [← isIntegral_algebraMap_iff (B := K)]
  generalize algebraMap A K f = y at e
  obtain rfl | z := eq_or_ne y 0
  · exact isIntegral_zero
  let I := RingHom.ker (aeval (R := B) y⁻¹)
  have m : (ℓ : B[X]) ^ n - C b * X ∈ I := by simp [I, e, z]
  obtain ⟨u, ⟨k, r⟩, j, v⟩ := nullstellensatz 𝕜 I (Ideal.span {X} ⊔ I).radical ⟨n, Ideal.mem_span_singleton_sup.2 ⟨C b, _, m, by ring⟩⟩ (h := 1) fun φ a b c => by
    have x := b X (Ideal.le_radical (mem_sup_left (mem_span_singleton_self _)))
    have k := h (φ.comp (CAlgHom (R := 𝕜.int))) fun _ => a _
    have := c _ m
    simp only [map_sub, map_pow, map_natCast, map_mul, sub_eq_zero] at this
    exact (congr(‖$this‖₊).not_gt (by grw [nnnorm_mul, show ‖φ (C _)‖₊ ≤ _ from k]; exact mul_lt_of_lt_one_right (nnnorm_pos.2 (pow_ne_zero _ ell_ne)) x)).elim
  replace v : aeval y⁻¹ u = 1 := .symm (by simpa [I, l, sub_eq_zero] using v)
  obtain ⟨p, q, q₀ : _ = _, E⟩ := Ideal.mem_span_singleton_sup.1 r
  have c : (1 - p * X).coeff 0 = 1 := by simp
  let := invertibleOfNonzero (inv_ne_zero z)
  refine ⟨(1 - p * X).reverse, ?_, ?_⟩
  · have := (algebraMap B A).domain_nontrivial
    rw [Monic, reverse_leadingCoeff, trailingCoeff_eq_coeff_zero (c ▸ one_ne_zero), c]
  · simpa using (eval₂_reverse_eq_zero_iff (algebraMap B K) y⁻¹ (1 - p * X)).2 (by rw [← aeval_def, eq_sub_of_add_eq E]; simp [v, q₀])

open MvPowerSeries

variable {ι : Type} [Fintype ι] {f g : MvPowerSeries ι Cl} {s t : Set (MvPowerSeries ι Cl)} {M : ℕ} {x : ι → Cl} {E E' : Subalgebra 𝕜.int (MvPowerSeries ι Cl)}

theorem nnnorm_le_of_sub {a b : Cl} {r : ℝ≥0} (h : ‖a - b‖₊ ≤ r) (k : ‖b‖₊ ≤ r) : ‖a‖₊ ≤ r := by
  simpa using (IsUltrametricDist.nnnorm_add_le_max (a - b) b).trans (max_le h k)

def pts (s : Set (MvPowerSeries ι Cl)) : Set (ι → Cl) := {x | ‖x‖₊ < 1 ∧ ∀ f ∈ s, ‖ev f x‖₊ ≤ 1}

theorem pts_anti (l : s ⊆ t) : pts t ⊆ pts s := fun _ h => ⟨h.1, fun f m => h.2 f (l m)⟩

theorem pts_union : pts (s ∪ t) = pts s ∩ pts t := by ext; simp only [pts]; grind

theorem pts_ring (h : ∀ f ∈ s, f ∈ bdd ι 𝕜) : pts (ring 𝕜 s : Set (MvPowerSeries ι Cl)) = pts s :=
  (pts_anti fun _ => subset_ring).antisymm fun x m => ⟨m.1, fun f k => by
    have i {f} (k : f ∈ integralSeries₃ ι 𝕜) : f ∈ bdd ι 𝕜 ∧ ‖ev f x‖₊ ≤ 1 := ⟨le_frac k, (gaussLe_of_mem_integralSeries k).ev_le m.1.le⟩
    let E : Subalgebra 𝕜.int (MvPowerSeries ι Cl) :=
      { carrier := {f | f ∈ bdd ι 𝕜 ∧ ‖ev f x‖₊ ≤ 1}
        mul_mem' a b := ⟨mul_mem a.1 b.1, by rw [ev_mul (analytic_of_bdd a.1) (analytic_of_bdd b.1) m.1, nnnorm_mul]; exact mul_le_one' a.2 b.2⟩
        add_mem' a b := ⟨add_mem a.1 b.1, by grw [ev_add (analytic_of_bdd a.1) (analytic_of_bdd b.1) m.1, IsUltrametricDist.nnnorm_add_le_max]; exact max_le a.2 b.2⟩
        algebraMap_mem' c := i (algebraMap_mem _ c) }
    exact (ring_le (E := E) (fun f k => ⟨h f k, m.2 f k⟩) @i k).2⟩

structure IsRing (E : Subalgebra 𝕜.int (MvPowerSeries ι Cl)) : Prop where
  gens : ∃ s, s.Finite ∧ ring 𝕜 s = E
  bdd : E ≤ bdd ι 𝕜
  small : ∃ M, ∀ i, (ℓ : Cl)⁻¹ • X i ^ M ∈ E

theorem lt_one_of_small (h : ∀ i, ‖ev ((ℓ : Cl)⁻¹ • X i ^ M) x‖₊ ≤ 1) (i) : ‖x i‖₊ ^ M ≤ (ℓ : ℝ≥0)⁻¹ ∧ ‖x i‖₊ < 1 := by
  have e : ev (X i ^ M) x = x i ^ M := by simpa [-ev_coe] using ev_coe (.X i ^ M) x
  have : ‖x i‖₊ ^ M ≤ (ℓ : ℝ≥0)⁻¹ := by simpa [e, NNReal.le_inv_iff_mul_le ell_pos.ne', mul_comm] using h i
  exact ⟨this, not_le.1 fun l => (inv_lt_one_of_one_lt₀ one_lt_ell).not_ge ((one_le_pow₀ l).trans this)⟩

theorem small_mem_polys (i : ι) (M) : (ℓ : Cl)⁻¹ • X i ^ M ∈ polys ι 𝕜 M :=
  smul_mem_polys (inv_mem (natCast_mem ..)) (by simpa using SetLike.pow_mem_graded M (X_mem_polys (𝕜 := 𝕜) i))

namespace IsRing

variable (h : IsRing E)

include h

theorem integralSeries_le : integralSeries₃ ι 𝕜 ≤ E := let ⟨_, _, e⟩ := h.gens; e ▸ integralSeries_le_ring

theorem isNoetherianRing : IsNoetherianRing E := by obtain ⟨s, f, rfl⟩ := h.gens; exact isNoetherianRing_ring f

theorem add (f : s.Finite) (b : ∀ f ∈ s, f ∈ Tube.bdd ι 𝕜) : IsRing (adjoin 𝕜.int s ⊔ E) :=
  let ⟨t, g, e⟩ := h.gens
  ⟨⟨s ∪ t, f.union g, e ▸ ring_union s t⟩, sup_le (Algebra.adjoin_le b) h.bdd, h.small.imp fun _ h i => Algebra.mem_sup_right (h i)⟩

theorem pts_add (b : ∀ f ∈ s, f ∈ Tube.bdd ι 𝕜) : pts (adjoin 𝕜.int s ⊔ E : Subalgebra ..) = pts s ∩ pts (E : Set (MvPowerSeries ι Cl)) := by
  rw [← pts_union, ← pts_ring (s := s ∪ E) fun f m => m.elim (b f) (h.bdd ·), ring_union, ring, Algebra.adjoin_eq, sup_eq_left.2 h.integralSeries_le]

theorem sup (k : IsRing E') : IsRing (E' ⊔ E) := by
  obtain ⟨s, f, rfl⟩ := k.gens
  rw [ring, sup_assoc, sup_eq_right.2 h.integralSeries_le]; exact h.add f fun _ m => k.bdd (subset_ring m)

theorem isIntegral (b : f ∈ Tube.bdd ι 𝕜) (H : ∀ x ∈ pts (E : Set (MvPowerSeries ι Cl)), ‖ev f x‖₊ ≤ 1) : IsIntegral E f := by
  obtain ⟨s, fin, rfl⟩ := h.gens
  obtain ⟨M, sm⟩ := h.small
  let t := Set.range fun i : ι => (ℓ : Cl)⁻¹ • (X i ^ M : MvPowerSeries ι Cl)
  have le : ring 𝕜 t ≤ ring 𝕜 s := ring_le (Set.forall_mem_range.2 sm) integralSeries_le_ring
  choose! δ p poly near using fun f => exists_polys (f := f) (E := ring 𝕜 t) integralSeries_le_ring fun i => subset_ring ⟨i, rfl⟩
  let B := adjoin 𝕜.int (.range X ∪ t ∪ p '' s)
  have : Algebra.FiniteType 𝕜.int B := .adjoin_of_finite (((Set.finite_range _).union (Set.finite_range _)).union (fin.image _))
  have mX (i) : X i ∈ B := Algebra.subset_adjoin (.inl (.inl ⟨i, rfl⟩))
  have l : B ≤ ring 𝕜 s := Algebra.adjoin_le <| by
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨g, m, rfl⟩)
    exacts [integralSeries_le_ring (X_mem_integralSeries i), sm i, by simpa using sub_mem (subset_ring m) (le (near g (h.bdd (subset_ring m))))]
  obtain ⟨n, m⟩ := (mem_frac.1 (polys_le_frac mX (poly f b))).exists
  have : IsIntegral B (p f) := isIntegral_of_points (𝕜 := 𝕜) (b := ⟨_, m⟩) (ell_smul (𝕜 := 𝕜) n (p f)) fun φ k => by
    let x (i) := φ ⟨_, mX i⟩
    have v {g δ} (m : g ∈ B) (q : g ∈ polys ι 𝕜 δ) : φ ⟨g, m⟩ = ev g x := by
      obtain ⟨n, k⟩ := (mem_frac.1 (polys_le_frac (E := adjoin 𝕜.int (.range X)) (fun i => Algebra.subset_adjoin ⟨i, rfl⟩) q)).exists
      obtain ⟨q, e : MvPolynomial.aeval _ _ = _⟩ := (Algebra.adjoin_range_eq_range_aeval 𝕜.int _).le k
      have a : MvPolynomial.aeval (fun i => (⟨_, mX i⟩ : B)) q = (ℓ : 𝕜.int) ^ n • ⟨g, m⟩ := Subtype.ext ((MvPolynomial.comp_aeval_apply _ B.val q).trans e)
      have b : MvPolynomial.aeval (X : ι → MvPowerSeries ι Cl) q = ↑(q.map 𝕜.int.subtype) := by
        clear a e; induction q using MvPolynomial.induction_on <;> simp [*, MvPowerSeries.algebraMap_apply]; rfl
      refine mul_left_cancel₀ (pow_ne_zero n ell_ne) (Eq.trans (b := MvPolynomial.aeval x q) ?_ ?_)
      · rw [← MvPolynomial.comp_aeval_apply, a, map_smul]; simp [Subring.smul_def]
      · simpa [b, int_smul] using! congr(ev $e x)
    have w {g δ} (m : g ∈ B) (q : g ∈ polys ι 𝕜 δ) := v m q ▸ k _
    have u (i) := w (Algebra.subset_adjoin (.inl (.inr ⟨i, rfl⟩))) (small_mem_polys i M)
    have a : x ∈ pts (ring 𝕜 t : Set (MvPowerSeries ι Cl)) :=
      (pts_ring fun _ m => h.bdd (le (subset_ring m))).ge ⟨(pi_nnnorm_lt_iff one_pos).2 fun i => (lt_one_of_small u i).2, Set.forall_mem_range.2 u⟩
    have e {g} (b : g ∈ Tube.bdd ι 𝕜) : ‖ev g x‖₊ ≤ 1 ↔ ‖ev (p g) x‖₊ ≤ 1 := by
      have := ev_sub (analytic_of_bdd b) (analytic_of_bdd (bdd_of_polys (poly g b))) a.1 ▸ a.2 _ (near g b)
      exact ⟨fun l => nnnorm_le_of_sub (by rwa [← nnnorm_neg, neg_sub]) l, nnnorm_le_of_sub this⟩
    rw [v m (smul_mem _ _ (poly f b)), int_smul, ev_smul, nnnorm_mul]
    exact mul_le_of_le_one_right' ((e b).1 (H x ((pts_ring fun _ m => h.bdd (subset_ring m)).ge
      ⟨a.1, fun g m => (e (h.bdd (subset_ring m))).2 (w (Algebra.subset_adjoin (.inr ⟨g, m, rfl⟩)) (poly g (h.bdd (subset_ring m))))⟩)))
  simpa using (isIntegral_algebraMap (R := ring 𝕜 s) (A := MvPowerSeries ι Cl) (x := ⟨_, le (near f b)⟩)).add
    (this.map_of_comp_eq (Subalgebra.inclusion l).toRingHom (.id _) rfl)

theorem exists_fg (k : IsRing E') (l : E ≤ E') (H : pts (E : Set (MvPowerSeries ι Cl)) ⊆ pts E') :
    ∃ S ≤ E'.toSubmodule, S.FG ∧ E'.toSubmodule ≤ E.toSubmodule * S := by
  obtain ⟨s, f, rfl⟩ := k.gens
  obtain ⟨b, e⟩ := fg_adjoin_of_finite f fun f m => h.isIntegral (k.bdd (subset_ring m)) fun x n => (H n).2 f (subset_ring m)
  have r : (adjoin E s).restrictScalars 𝕜.int = ring 𝕜 s := by
    rw [Algebra.restrictScalars_adjoin, Algebra.adjoin_union, Algebra.adjoin_eq]
    exact le_antisymm (sup_le l le_sup_left) (sup_le le_sup_right (le_sup_of_le_left h.integralSeries_le))
  refine ⟨span _ b, span_le.2 fun f m => r.le (e.le (subset_span m)), ⟨b, rfl⟩, fun f m => ?_⟩
  obtain ⟨c, -, rfl⟩ := mem_span_finset.1 (e.ge (r.ge m))
  exact sum_mem fun g m => mul_mem_mul (c g).2 (subset_span m)

theorem exists_smul_mem (k : IsRing E') (l : E ≤ E') (H : pts (E : Set (MvPowerSeries ι Cl)) ⊆ pts E') : ∃ c : ℕ, ∀ f ∈ E', (ℓ : 𝕜.int) ^ c • f ∈ E := by
  obtain ⟨S, s, g, e⟩ := h.exists_fg k l H
  obtain ⟨c, b⟩ := exists_smul_le g fun _ m => k.bdd (s m)
  exact ⟨c, fun f m => (mul_le (P := E.toSubmodule.comap (DistribSMul.toLinearMap _ _ ((ℓ : 𝕜.int) ^ c)))).2
    (fun x m y n => by simpa using E.mul_mem m (h.integralSeries_le (b y n))) (e m)⟩

theorem exists_pow_mem (b : f ∈ Tube.bdd ι 𝕜) (H : ∀ x ∈ pts (E : Set (MvPowerSeries ι Cl)), ‖ev f x‖₊ ^ M ≤ (ℓ : ℝ≥0)⁻¹) :
    ∀ᶠ c in atTop, ∀ n : ℕ, f ^ (M * (c + n)) ∈ (ℓ : 𝕜.int) ^ n • E.toSubmodule := by
  have m : ∀ g ∈ ({(ℓ : Cl)⁻¹ • f ^ M} : Set _), g ∈ Tube.bdd ι 𝕜 := by simpa using smul_mem_frac (inv_mem (natCast_mem _ ℓ)) (pow_mem b M)
  obtain ⟨c, k⟩ := h.exists_smul_mem (h.add (Set.finite_singleton _) m) le_sup_right fun x n => (h.pts_add m).ge
    ⟨⟨n.1, by simpa [ev_pow (analytic_of_bdd b) n.1, NNReal.le_inv_iff_mul_le ell_pos.ne', mul_comm] using H x n⟩, n⟩
  refine (eventually_ge_atTop c).mono fun d l n => mem_ell_smul.2 ?_
  have := E.smul_mem (k (((ℓ : Cl)⁻¹ • f ^ M) ^ (d + n)) (pow_mem (Algebra.mem_sup_left (Algebra.self_mem_adjoin_singleton 𝕜.int ((ℓ : Cl)⁻¹ • f ^ M))) (d + n))) ((ℓ : 𝕜.int) ^ (d - c))
  rw [smul_smul, pow_sub_mul_pow _ l, int_smul, smul_pow, smul_smul, ← pow_mul] at this
  simpa [pow_add, mul_inv_cancel_left₀ (pow_ne_zero d ell_ne)] using this

end IsRing

end SteinbergForms.Deform.Tube
