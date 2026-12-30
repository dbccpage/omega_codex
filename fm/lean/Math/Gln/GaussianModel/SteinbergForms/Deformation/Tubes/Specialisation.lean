import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.Family
import Mathlib.RingTheory.FiniteStability

noncomputable section

namespace SteinbergForms.Deform.Tube

open SteinbergRankThree.Half SteinbergRankThree.Half.Coef Filter Submodule Pair
open Algebra (adjoin)
open scoped Pointwise TensorProduct

variable [SteinbergRankThree.Datum] {𝕜 𝕜' : Coef} {ι V 𝒜 R : Type} [Fintype ι] [Fintype V] [CommRing 𝒜] [Algebra 𝕜.int 𝒜] [CommRing R] {w : ι → ℝ} {D : ℕ} {t : ℝ}

section

open MvPowerSeries

variable {B : Subalgebra 𝕜.int (MvPowerSeries ι Cl)} {f : MvPowerSeries ι Cl} {T : ι → MvPowerSeries ι Cl}

structure IsPoly (B : Subalgebra 𝕜.int (MvPowerSeries ι Cl)) : Prop where
  poly : ∀ f ∈ B, ∃ δ, f ∈ polys ι 𝕜 δ
  mem (i : ι) : X i ∈ B
  small : ∃ M, ∀ i, (ℓ : Cl)⁻¹ • X i ^ M ∈ B

theorem polys_adjoin {s : Set (MvPowerSeries ι Cl)} (h : ∀ f ∈ s, ∃ δ, f ∈ polys ι 𝕜 δ) : ∀ f ∈ adjoin 𝕜.int s, ∃ δ, f ∈ polys ι 𝕜 δ := fun _ =>
  Algebra.adjoin_induction h (fun c => ⟨0, Algebra.algebraMap_eq_smul_one (A := MvPowerSeries ι Cl) c ▸ smul_mem _ _ (SetLike.one_mem_graded _)⟩)
    (fun _ _ _ _ ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, add_mem (polys_mono le_self_add p) (polys_mono le_add_self q)⟩) fun _ _ _ _ ⟨_, p⟩ ⟨_, q⟩ => ⟨_, SetLike.mul_mem_graded p q⟩

theorem IsPoly.mem_of_polys (h : IsPoly B) (m : f ∈ B ⊔ integralSeries₃ ι 𝕜) {δ} (p : f ∈ polys ι 𝕜 δ) : f ∈ B := by
  classical
  obtain ⟨M, s⟩ := h.small
  have x (a) : mon X a ∈ B := prod_mem fun i _ => pow_mem (h.mem i) _
  have i {g} (m : g ∈ integralSeries₃ ι 𝕜) (a) : monomial a (coeff a g) ∈ B := by simpa [mon_X, int_smul, ← map_smul] using B.smul_mem (x a) ⟨_, m a⟩
  let N : Subalgebra 𝕜.int (MvPowerSeries ι Cl) :=
    { carrier := {g | ∀ a, monomial a (coeff a g) ∈ B}
      add_mem' p q a := by simpa using add_mem (p a) (q a)
      algebraMap_mem' c := i (algebraMap_mem _ c)
      mul_mem' p q a := by
        rw [coeff_mul, map_sum]
        exact sum_mem fun b m => by simpa [monomial_mul_monomial, show b.1 + b.2 = a by simpa using m] using mul_mem (p b.1) (q b.2) }
  have n (j) : (ℓ : Cl)⁻¹ • X j ^ M ∈ N := fun a => by
    rw [map_smul, coeff_X_pow, map_smul]; split_ifs with e; exacts [by simpa [e, X_pow_eq] using s j, by simp]
  obtain ⟨b, r, g, k, rfl⟩ := mem_sup.1 <| (mul_le (P := B.toSubmodule ⊔ N.toSubmodule)).2 (fun b m => by
    obtain ⟨c, k⟩ := (mem_frac.1 ((h.poly b m).elim fun _ => bdd_of_polys)).exists
    refine integralSeries_le_of_monomials (N := (B.toSubmodule ⊔ N.toSubmodule).comap (.mulLeft _ b)) (M := M * c) (fun a _ => mem_sup_left (B.mul_mem m (x a))) fun j g m => mem_sup_right ?_
    simpa [smul_pow, pow_mul, int_smul, inv_smul_smul₀ (pow_ne_zero c ell_ne), smul_inv_smul₀ (pow_ne_zero c ell_ne)] using
      N.mul_mem (i k) (N.mul_mem (pow_mem (n j) c) (i m))) ((Subalgebra.mul_toSubmodule B (integralSeries₃ ι 𝕜)).ge m)
  obtain ⟨d, q⟩ := h.poly b r
  replace p := (Submodule.add_mem_iff_right _ (polys_mono le_add_self q)).1 (polys_mono (Nat.le_add_right δ d) p)
  refine add_mem r (Set.mem_of_eq_of_mem ?_ (sum_mem fun a (_ : a ∈ low 1 (δ + d + 1 : ℕ)) => k a))
  ext a; simp only [map_sum, coeff_monomial, Finset.sum_ite_eq, mem_low_one, Nat.cast_lt]
  split; exacts [rfl, p.2 a (by omega)]

theorem IsPoly.exists_near (h : IsPoly B) (m : f ∈ B ⊔ integralSeries₃ ι 𝕜) (D : ℕ) : ∃ g ∈ B ⊔ integralSeries₃ ι 𝕜, f - (ℓ : 𝕜.int) ^ D • g ∈ B := by
  obtain ⟨M, s⟩ := h.small
  obtain ⟨δ, p, a, b⟩ := exists_polys (E := B ⊔ integralSeries₃ ι 𝕜) le_sup_right (fun i => Algebra.mem_sup_left (s i))
    (smul_mem_frac (inv_mem (pow_mem (natCast_mem _ ℓ) D)) (sup_le (c := bdd ι 𝕜) (fun f m => (h.poly f m).elim fun _ => bdd_of_polys) le_frac m))
  exact ⟨_, b, h.mem_of_polys (δ := δ) (sub_mem m (Subalgebra.smul_mem _ b _))
    (by simpa [smul_sub, int_smul, smul_inv_smul₀ (pow_ne_zero D ell_ne)] using smul_mem _ ((ℓ : 𝕜.int) ^ D) a)⟩

theorem IsPoly.mem_cut (h : IsPoly B) (k : ∀ i, T i ∈ B) (m : f ∈ B) (n : f ∈ cut ⟨B ⊔ integralSeries₃ ι 𝕜, T⟩ w D t) : f ∈ cut ⟨B, T⟩ w D t := by
  obtain ⟨x, p, _, ⟨g, q, rfl⟩, rfl⟩ := mem_sup.1 <| cut_le (N := cut ⟨B, T⟩ w D t ⊔ (ℓ : 𝕜.int) ^ D • (B ⊔ integralSeries₃ ι 𝕜).toSubmodule)
    (fun x m => mem_sup_right ⟨x, m, rfl⟩) (fun a l x m =>
      let ⟨g, p, q⟩ := h.exists_near m D
      mem_sup.2 ⟨_, mon_mem_cut (τ := ⟨B, T⟩) l q, _, ⟨mon T a * g, Subalgebra.mul_mem _ (Algebra.mem_sup_left (mon_mem (τ := ⟨B, T⟩) k a)) p, rfl⟩, by simp [mul_sub]⟩) n
  obtain ⟨δ, r⟩ := h.poly _ (sub_mem m (cut_le_self (τ := ⟨B, T⟩) k p))
  exact add_mem p (smul_mem_cut (h.mem_of_polys (δ := δ) q (by simpa [int_smul, inv_smul_smul₀ (pow_ne_zero D ell_ne)] using smul_mem_polys (inv_mem (pow_mem (natCast_mem _ ℓ) D)) r)))

end

open MvPolynomial

def sat (S : Subring R) : Subring R where
  carrier := {x | ∃ n : ℕ, ℓ ^ n * x ∈ S}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨0, by simp⟩
  neg_mem' := by simp
  add_mem' := fun ⟨m, a⟩ ⟨n, b⟩ => ⟨m + n, by convert add_mem (mul_mem (pow_mem (natCast_mem S ℓ) n) a) (mul_mem (pow_mem (natCast_mem S ℓ) m) b) using 1; ring⟩
  mul_mem' := fun ⟨m, a⟩ ⟨n, b⟩ => ⟨m + n, by convert mul_mem a b using 1; ring⟩

theorem le_sat {S : Subring R} : S ≤ sat S := fun _ m => ⟨0, by simpa⟩

theorem mem_sat_of_mul {S : Subring R} {x : R} {n : ℕ} (h : ℓ ^ n * x ∈ sat S) : x ∈ sat S := let ⟨m, h⟩ := h; ⟨m + n, by rwa [pow_add, mul_assoc]⟩

theorem exists_tensor {E O A : Type} [CommRing E] [CommRing O] [CommRing A] [Algebra 𝒜 E] [Algebra 𝒜 O] [Algebra O A] [Algebra.FiniteType 𝒜 E] [IsNoetherianRing O]
    (φ : E →+* A) (h : ∀ a : 𝒜, φ (algebraMap _ _ a) = algebraMap O A (algebraMap _ _ a)) :
    ∃ (Q : Type) (_ : CommRing Q) (_ : Algebra O Q) (j : E →+* Q), IsNoetherianRing Q ∧ (∀ a : 𝒜, j (algebraMap _ _ a) = algebraMap O Q (algebraMap _ _ a)) ∧
      (∀ S : Subring Q, (∀ c, algebraMap O Q c ∈ S) → (∀ g, j g ∈ S) → ∀ x, x ∈ S) ∧ (∃ θ : Q →ₐ[O] A, ∀ g, θ (j g) = φ g) ∧
      ∀ (W : Type) [AddCommGroup W] [Module O W] [Module 𝒜 W] [IsScalarTower 𝒜 O W] (Λ : E →ₗ[𝒜] W), ∃ Λ' : Q →ₗ[O] W, ∀ g, Λ' (j g) = Λ g := by
  let := ((algebraMap O A).comp (algebraMap 𝒜 O)).toAlgebra
  have : IsScalarTower 𝒜 O A := .of_algebraMap_eq' rfl
  exact ⟨O ⊗[𝒜] E, _, inferInstance, Algebra.TensorProduct.includeRight.toRingHom, Algebra.FiniteType.isNoetherianRing O _, fun a => AlgHom.commutes ..,
    fun S a b x => x.inductionOn (fun c g => by simpa using mul_mem (a c) (b g)) fun _ _ => add_mem,
    ⟨Algebra.TensorProduct.lift (Algebra.ofId O A) ⟨φ, h⟩ fun _ _ => .all .., by simp⟩, fun W _ _ _ _ Λ => ⟨Λ.liftBaseChange O, by simp⟩⟩

namespace Pencil

variable {L : Pencil 𝕜 ι V} {ζ : V → 𝒜} {z : V → Cl}

theorem T_mem_polys {δ b} (m : ∀ v, z v ∈ 𝕜') (h : ∀ v, L.u (L.y b v) ∈ polys ι 𝕜' δ) : L.T z b ∈ polys ι 𝕜' δ :=
  smul_mem_polys (inv_mem (pow_mem (natCast_mem ..) _)) (add_mem (h _) (sum_mem fun v _ => smul_mem_polys (m v) (h _)))

theorem tube_eq : L.tube z 𝕜' = ⟨adjoin 𝕜'.int (.range (L.T z) ∪ .range L.u) ⊔ integralSeries₃ ι 𝕜', L.T z⟩ := congrArg (Pair.mk · _) (ring_union ..).symm

theorem isPoly (l : 𝕜 ≤ 𝕜') (m : ∀ v, z v ∈ 𝕜') : IsPoly (adjoin 𝕜'.int (.range (L.T z) ∪ .range L.u)) := by
  choose δ p using L.poly
  have (j : L.κ) := polys_of_le l (polys_mono (Finset.le_sup (Finset.mem_univ j)) (p j))
  refine ⟨polys_adjoin ?_, fun i => Algebra.subset_adjoin (.inr ⟨_, L.u_x i⟩), _, fun i => Algebra.subset_adjoin (.inr (L.small i))⟩
  rintro _ (⟨b, rfl⟩ | ⟨j, rfl⟩); exacts [⟨_, T_mem_polys m fun _ => this _⟩, ⟨_, this j⟩]

namespace Family

variable (F : L.Family ζ) [Algebra 𝒜 𝕜'.int]

variable (𝕜' z) in
structure IsValue (φ : F.E →+* MvPowerSeries ι Cl) : Prop where
  le : 𝕜 ≤ 𝕜'
  mem (v : V) : z v ∈ 𝕜'
  const (a : 𝒜) : φ (algebraMap _ _ a) = algebraMap 𝕜'.int _ (algebraMap _ _ a)
  u (j : L.κ) : φ (F.u j) = L.u j
  T (b : ι) : φ (F.T b) = L.T z b

namespace IsValue

variable {F} {φ : F.E →+* MvPowerSeries ι Cl} (h : F.IsValue 𝕜' z φ)

include h

theorem map_mem (g) : φ g ∈ adjoin 𝕜'.int (.range (L.T z) ∪ .range L.u) :=
  F.mem (S := (adjoin 𝕜'.int (.range (L.T z) ∪ .range L.u)).toSubring.comap φ) (fun a => by rw [Subring.mem_comap, h.const]; exact Subalgebra.algebraMap_mem ..)
    (fun j => Algebra.subset_adjoin (.inr ⟨j, (h.u j).symm⟩)) (fun b => Algebra.subset_adjoin (.inl ⟨b, (h.T b).symm⟩)) g

theorem mem_ring (g) : φ g ∈ (L.tube z 𝕜').E := by rw [tube_eq]; exact Algebra.mem_sup_left (h.map_mem g)

theorem map_smul (a : 𝒜) (g) : φ (a • g) = algebraMap 𝒜 𝕜'.int a • φ g := by rw [Algebra.smul_def, map_mul, h.const, Algebra.smul_def]

theorem le_span : (adjoin 𝕜'.int (.range (L.T z) ∪ .range L.u)).toSubmodule ≤ span 𝕜'.int (.range φ) :=
  (Algebra.adjoin_eq_span ..).trans_le <| span_mono <| (Submonoid.closure_le (S := MonoidHom.mrange φ)).2 <| by
    rintro _ (⟨b, rfl⟩ | ⟨j, rfl⟩); exacts [⟨_, h.T b⟩, ⟨_, h.u j⟩]

theorem mem_cut {g} (m : g ∈ jetIdeal F.T w D t) : φ g ∈ (L.tube z 𝕜').cut w D t := by
  induction m using span_induction with
  | mem g m =>
    obtain rfl | ⟨a, l, rfl⟩ := m
    · simpa [ell_smul] using smul_mem_cut (τ := L.tube z 𝕜') (w := w) (D := D) (t := t) (one_mem _)
    · simpa [mon, h.T] using mon_mem_cut (τ := L.tube z 𝕜') (D := D) l (one_mem _)
  | zero => simp
  | add _ _ _ _ a b => simpa using add_mem a b
  | smul g _ _ a => simpa using mul_mem_cut (h.mem_ring g) a

theorem onto (w D t) : (L.tube z 𝕜').E.toSubmodule ≤ span 𝕜'.int (.range φ) ⊔ (L.tube z 𝕜').cut w D t := by
  rw [tube_eq]; intro f m
  obtain ⟨g, a, b⟩ := (isPoly h.le h.mem).exists_near m D
  exact mem_sup.2 ⟨_, h.le_span b, _, smul_mem_cut a, sub_add_cancel ..⟩

theorem exists_kills : ∃ c : ℕ, ∀ (w D t) (W : Type) [AddCommGroup W] [Module 𝕜'.int W] [Module 𝒜 W] [IsScalarTower 𝒜 𝕜'.int W] (Λ : F.E →ₗ[𝒜] W),
    (∀ g ∈ jetIdeal F.T w D t, Λ g = 0) → ∀ (Row : Type) [Fintype Row] (x : Row → 𝕜'.int) (f : Row → F.E),
      ∑ r, x r • φ (f r) ∈ (L.tube z 𝕜').cut w D t → (ℓ : 𝕜'.int) ^ c • ∑ r, x r • Λ (f r) = 0 := by
  obtain ⟨Q, _, _, j, noeth, comm, gen, ⟨θ, e⟩, lift⟩ := exists_tensor φ h.const
  let S := (aeval (R := 𝕜'.int) fun i => j (F.u (L.x i))).range
  have con (a : 𝒜) : j (algebraMap _ _ a) ∈ S := comm a ▸ S.algebraMap_mem _
  have u (k) : j (F.u k) ∈ sat S.toSubring := by
    obtain ⟨n, p, -, b⟩ := F.exists_num k
    refine ⟨n, Set.mem_of_eq_of_mem (by simpa using congrArg j b.symm : _ = j (aeval (F.u ∘ L.x) p)) ?_⟩
    clear b
    induction p using MvPolynomial.induction_on with
    | C c => rw [aeval_C, IsScalarTower.algebraMap_apply _ 𝒜]; exact con _
    | add _ _ a b => rw [map_add, map_add]; exact S.add_mem a b
    | mul_X _ i a => rw [map_mul, map_mul, aeval_X]; exact S.mul_mem a ⟨X i, aeval_X ..⟩
  have all (x) : x ∈ sat S.toSubring := gen _ (fun c => le_sat (S.algebraMap_mem c)) (F.mem (S := (sat S.toSubring).comap j) (fun a => le_sat (con a)) u fun b =>
    mem_sat_of_mul (x := j (F.T b)) (n := L.C) <| Set.mem_of_eq_of_mem (by simpa using congrArg j (F.solves.eqn b))
      (add_mem (u (L.y b none)) (sum_mem fun v (_ : v ∈ Finset.univ) => mul_mem (le_sat (con (ζ v))) (u (L.y b v))))) x
  obtain ⟨s, E⟩ := (RingHom.ker θ).fg_of_isNoetherianRing
  obtain ⟨c, H⟩ := ((eventually_all_finset s (l := atTop) (p := fun x (n : ℕ) => ℓ ^ n * x = 0)).2 fun x m => by
    obtain ⟨n, p, k : aeval _ _ = _⟩ := all x
    have z : θ x = 0 := E.le (subset_span m)
    have := congrArg θ k
    simp only [comp_aeval_apply, e, h.u, L.u_x, map_mul, z, mul_zero, aeval_X_series] at this
    obtain rfl : p = 0 := MvPolynomial.ext _ _ fun d => Subtype.ext (by simpa [coeff_map] using congr(MvPowerSeries.coeff d $this))
    exact (eventually_ge_atTop n).mono fun m l => by rw [← pow_sub_mul_pow _ l, mul_assoc, ← k]; simp).exists
  refine ⟨c, fun w D t W _ _ _ _ Λ k Row _ x f m => ?_⟩
  obtain ⟨Λ', e'⟩ := lift W Λ
  have (g : F.E) (m : g ∈ jetIdeal F.T w D t) (x) (n : x ∈ adjoin 𝕜'.int (.range (L.T z) ∪ .range L.u)) : φ g * x ∈ Λ'.ker.map θ.toLinearMap :=
    (span_le (p := (Λ'.ker.map θ.toLinearMap).comap (.mulLeft _ (φ g)))).2
      (Set.range_subset_iff.2 fun y => ⟨j (g * y), (e' _).trans (k _ (Ideal.mul_mem_right _ _ m)), (e _).trans (map_mul ..)⟩) (h.le_span n)
  rw [tube_eq] at m
  obtain ⟨y, a : _ = _, b : θ y = _⟩ := cut_le (N := Λ'.ker.map θ.toLinearMap) (fun x m => by simpa only [ell_smul, map_pow, map_natCast] using this _ (subset_span (.inl rfl)) x m)
    (fun a l x m => by simpa only [mon, map_prod, map_pow, h.T] using this _ (subset_span (.inr ⟨a, l, rfl⟩)) x m)
    ((isPoly h.le h.mem).mem_cut (fun b => Algebra.subset_adjoin (.inl ⟨b, rfl⟩)) (sum_mem fun r _ => Subalgebra.smul_mem _ (h.map_mem _) _) m)
  have : (ℓ : Q) ^ c * (∑ r, x r • j (f r) - y) = 0 := (span_le (p := (LinearMap.mulLeft Q ((ℓ : Q) ^ c)).ker)).2 H (E.ge (by simp [b, e]))
  rw [← ell_smul (𝕜 := 𝕜')] at this
  simpa only [_root_.map_smul, map_sub, map_sum, a, e', sub_zero, map_zero] using congrArg Λ' this

end IsValue

end Family

end Pencil

end SteinbergForms.Deform.Tube
