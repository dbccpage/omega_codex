import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.Degree
import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.SectionHypotheses
import Mathlib.RingTheory.MvPowerSeries.Equiv

noncomputable section

namespace SteinbergForms.Deform.Tube

open SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Half.Coef Submodule Filter MvPowerSeries
open Algebra (adjoin)
open Fintype (card)
open scoped Pointwise NNReal

theorem exists_span_eq {R V κ : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup V] [Module R V] [Fintype κ] {v : κ → V}
    {S : Submodule R V} (h : S ≤ span R (.range v)) : ∃ b : Finset V, b.card ≤ card κ ∧ span R b = S := by
  classical
  let L := Fintype.linearCombination R v
  obtain ⟨n, b⟩ := (S.comap L).basisOfPid (Pi.basisFun R κ)
  refine ⟨Finset.univ.image (L ∘ (S.comap L).subtype ∘ b), Finset.card_image_le.trans ?_, ?_⟩
  · simpa using (b.linearIndependent.map' _ (ker_subtype _)).fintype_card_le_finrank
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.range_comp, Set.range_comp, ← map_span, ← map_span, b.span_eq, map_subtype_top,
      map_comap_eq_self (by simpa [L] using h)]

variable [SteinbergRankThree.Datum] {𝕜 𝕜' : Coef} {ι κ : Type} {f g : MvPowerSeries ι Cl} {s : Set (MvPowerSeries ι Cl)} {δ δ' M : ℕ} {c : Cl}
  {E : Subalgebra 𝕜.int (MvPowerSeries ι Cl)} {N S : Submodule 𝕜.int (MvPowerSeries ι Cl)}

instance instIsDomainMvPowerSeriesCl : IsDomain (MvPowerSeries ι Cl) := NoZeroDivisors.to_isDomain _

instance instCharZeroMvPowerSeriesCl : CharZero (MvPowerSeries ι Cl) := (constantCoeff (σ := ι) (R := Cl)).charZero

instance instIsTorsionFreeSubtypeClMemSubringIntMvPowerSeries : Module.IsTorsionFree 𝕜.int (MvPowerSeries ι Cl) := 
  ⟨fun c r => smul_right_injective (MvPowerSeries ι Cl) (r := c.1) (mod_cast r.ne_zero)⟩

theorem int_smul (c : 𝕜.int) (f : MvPowerSeries ι Cl) : c • f = c.1 • f := rfl

theorem ell_ne : (ℓ : Cl) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero

theorem int_mono (l : 𝕜 ≤ 𝕜') : 𝕜.int ≤ 𝕜'.int := fun _ m => ⟨l m.1, m.2⟩

theorem integers_mono₅ (l : 𝕜 ≤ 𝕜') (m : f ∈ integralSeries₃ ι 𝕜) : f ∈ integralSeries₃ ι 𝕜' := fun d => int_mono l (m d)

theorem mem_ell_smul {n : ℕ} : f ∈ (ℓ : 𝕜.int) ^ n • N ↔ ((ℓ : Cl) ^ n)⁻¹ • f ∈ N := by
  simp [mem_smul_pointwise_iff_exists, int_smul, ← eq_inv_smul_iff₀ (pow_ne_zero n ell_ne)]

theorem eventually_mul_le (B : ℝ≥0) {r : ℝ≥0} (p : 0 < r) : ∀ᶠ n : ℕ in atTop, (ℓ : ℝ≥0)⁻¹ ^ n * B ≤ r :=
  ((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (inv_lt_one_of_one_lt₀ one_lt_ell)).mul_const B).eventually_le_const (by simpa)

theorem X_mem_integralSeries (i : ι) : X i ∈ integralSeries₃ ι 𝕜 := fun d => by classical rw [coeff_X]; split <;> simp

def frac (E : Subalgebra 𝕜.int (MvPowerSeries ι Cl)) : Subalgebra 𝕜.int (MvPowerSeries ι Cl) where
  carrier := {f | ∀ᶠ n : ℕ in atTop, (ℓ : 𝕜.int) ^ n • f ∈ E}
  add_mem' a b := by filter_upwards [a, b] with n a b; rw [smul_add]; exact add_mem a b
  algebraMap_mem' c := .of_forall fun _ => E.smul_mem (E.algebraMap_mem c) _
  mul_mem' a b := by
    obtain ⟨m, a⟩ := Eventually.exists a
    filter_upwards [(tendsto_sub_atTop_nat m).eventually b, eventually_ge_atTop m] with n b l
    simpa only [smul_mul_smul_comm, pow_mul_pow_sub _ l] using mul_mem a b

theorem mem_frac : f ∈ frac E ↔ ∀ᶠ n : ℕ in atTop, (ℓ : 𝕜.int) ^ n • f ∈ E := .rfl

theorem le_frac : E ≤ frac E := fun _ m => .of_forall fun _ => E.smul_mem m _

theorem frac_mono {E'} (l : E ≤ E') : frac E ≤ frac E' := fun _ m => (mem_frac.1 m).mono fun _ m => l m

theorem smul_mem_frac (k : c ∈ 𝕜) (m : f ∈ frac E) : c • f ∈ frac E := by
  rw [← smul_one_mul]
  refine mul_mem ((eventually_mul_le ‖c‖₊ one_pos).mono fun n l => ?_) m
  simpa [int_smul, mul_smul] using E.smul_mem E.one_mem ⟨ℓ ^ n * c, mul_mem (pow_mem (natCast_mem ..) _) k, by simpa using l⟩

theorem exists_smul_le (g : S.FG) (l : S ≤ (frac E).toSubmodule) : ∃ n : ℕ, ∀ f ∈ S, (ℓ : 𝕜.int) ^ n • f ∈ E := by
  obtain ⟨s, rfl⟩ := g
  obtain ⟨n, h⟩ := ((eventually_all_finset s).2 fun f m => mem_frac.1 (l (subset_span m))).exists
  exact ⟨n, (span_le (p := E.toSubmodule.comap (DistribSMul.toLinearMap _ _ ((ℓ : 𝕜.int) ^ n)))).2 h⟩

variable (ι) in
abbrev bdd (𝕜 : Coef) := frac (integralSeries₃ ι 𝕜)

theorem bdd_mono (l : 𝕜 ≤ 𝕜') (m : f ∈ bdd ι 𝕜) : f ∈ bdd ι 𝕜' := (mem_frac.1 m).mono fun _ => integers_mono₅ l

theorem gaussLe_of_mem_integralSeries (m : f ∈ integralSeries₃ ι 𝕜) : GaussLe 1 1 f := fun d => by simpa using (m d).2

theorem exists_gaussLe (m : f ∈ bdd ι 𝕜) : f ∈ Over ι 𝕜 ∧ ∃ B, GaussLe 1 B f := by
  obtain ⟨n, h⟩ := (mem_frac.1 m).exists
  rw [← inv_smul_smul₀ (pow_ne_zero n ell_ne) f]
  exact ⟨fun d => mul_mem (inv_mem (pow_mem (natCast_mem ..) _)) (h d).1, _, (gaussLe_of_mem_integralSeries h).smul _⟩

theorem analytic_of_bdd (m : f ∈ bdd ι 𝕜) : f ∈ analytic ι := let ⟨a, _, b⟩ := exists_gaussLe m; b.analytic a

def ring (𝕜 : Coef) (s : Set (MvPowerSeries ι Cl)) : Subalgebra 𝕜.int (MvPowerSeries ι Cl) := adjoin 𝕜.int s ⊔ integralSeries₃ ι 𝕜

theorem subset_ring (m : f ∈ s) : f ∈ ring 𝕜 s := Algebra.mem_sup_left (Algebra.subset_adjoin m)

theorem integralSeries_le_ring : integralSeries₃ ι 𝕜 ≤ ring 𝕜 s := le_sup_right

theorem ring_le (h : ∀ f ∈ s, f ∈ E) (k : integralSeries₃ ι 𝕜 ≤ E) : ring 𝕜 s ≤ E := sup_le (Algebra.adjoin_le h) k

theorem ring_mono {t} (l : s ⊆ t) : ring 𝕜 s ≤ ring 𝕜 t := ring_le (fun _ m => subset_ring (l m)) integralSeries_le_ring

theorem ring_union (s t : Set (MvPowerSeries ι Cl)) : ring 𝕜 (s ∪ t) = adjoin 𝕜.int s ⊔ ring 𝕜 t := by simp only [ring, Algebra.adjoin_union, sup_assoc]

variable (ι) in
def polys (𝕜 : Coef) (δ : ℕ) : Submodule 𝕜.int (MvPowerSeries ι Cl) where
  carrier := {f | f ∈ Over ι 𝕜 ∧ ∀ d : ι →₀ ℕ, δ < d.degree → coeff d f = 0}
  zero_mem' := by simp
  add_mem' a b := ⟨add_mem a.1 b.1, fun d l => by simp [a.2 d l, b.2 d l]⟩
  smul_mem' c _ a := ⟨fun d => mul_mem c.2.1 (a.1 d), fun d l => by simp [int_smul, a.2 d l]⟩

theorem polys_mono : Monotone (polys ι 𝕜) := fun _ _ l _ m => ⟨m.1, fun d k => m.2 d (l.trans_lt k)⟩

theorem polys_of_le (l : 𝕜 ≤ 𝕜') (m : f ∈ polys ι 𝕜 δ) : f ∈ polys ι 𝕜' δ := ⟨over_mono l m.1, m.2⟩

theorem smul_mem_polys (k : c ∈ 𝕜) (m : f ∈ polys ι 𝕜 δ) : c • f ∈ polys ι 𝕜 δ := ⟨fun d => mul_mem k (m.1 d), fun d l => by simp [m.2 d l]⟩

theorem monomial_mem_polys (a : ι →₀ ℕ) : monomial a 1 ∈ polys ι 𝕜 a.degree := by
  classical
  exact ⟨fun d => by rw [coeff_monomial]; split <;> simp, fun d l => coeff_monomial_ne (by grind) _⟩

instance : SetLike.GradedMonoid (polys ι 𝕜) where
  one_mem := monomial_mem_polys 0
  mul_mem m n f g a b := ⟨mul_mem a.1 b.1, fun d l => by
    classical
    rw [coeff_mul]; refine Finset.sum_eq_zero fun p h => ?_
    rw [← show p.1 + p.2 = d by simpa using h, map_add] at l
    exact mul_eq_zero.2 ((lt_or_lt_of_add_lt_add l).imp (a.2 _) (b.2 _))⟩

theorem X_mem_polys (i : ι) : X i ∈ polys ι 𝕜 1 := by simpa [X] using monomial_mem_polys (𝕜 := 𝕜) (.single i 1)

theorem coe_mem_polys {p : MvPolynomial ι Cl} (h : ∀ d, p.coeff d ∈ 𝕜) : ↑p ∈ polys ι 𝕜 p.totalDegree := ⟨h, fun _ => p.coeff_eq_zero_of_totalDegree_lt⟩

variable [Fintype ι] [Fintype κ]

theorem mon_mem_polys {u : κ → MvPowerSeries ι Cl} (h : ∀ j, u j ∈ polys ι 𝕜 δ) (a : κ →₀ ℕ) : mon u a ∈ polys ι 𝕜 (a.degree * δ) := by
  rw [Finsupp.degree_eq_sum, Finset.sum_mul]
  exact SetLike.prod_mem_graded _ _ _ fun j _ => SetLike.pow_mem_graded _ (h j)

theorem mon_X (a : ι →₀ ℕ) : mon X a = monomial a (1 : Cl) := by simp [monomial_one_eq, mon]

theorem mem_low_one {a : ι →₀ ℕ} {t : ℝ} : a ∈ low 1 t ↔ a.degree < t := by simp [mem_low (w := (1 : ι → ℝ)), weight_eq, Finsupp.degree_eq_sum]

theorem mem_of_support (m : f ∈ integralSeries₃ ι 𝕜) {s : Finset (ι →₀ ℕ)} (z : ∀ d ∉ s, coeff d f = 0) (h : ∀ d ∈ s, mon X d ∈ N) : f ∈ N := by
  classical
  convert sum_mem fun d k => N.smul_mem ⟨_, m d⟩ (h d k)
  ext d; by_cases k : d ∈ s <;> simp [int_smul, mon_X, coeff_monomial, k, z]

variable (ι) in
def box (M : ℕ) : Finset (ι →₀ ℕ) := by classical exact (Fintype.piFinset fun _ => Finset.range M).map Finsupp.equivFunOnFinite.symm.toEmbedding

theorem mem_box {a : ι →₀ ℕ} : a ∈ box ι M ↔ ∀ i, a i < M := by simp [box]

theorem degree_le_of_box {a : ι →₀ ℕ} (h : a ∈ box ι M) : a.degree ≤ card ι * M :=
  a.degree_eq_sum.trans_le (Finset.sum_le_card_nsmul _ _ _ fun i _ => (mem_box.1 h i).le)

theorem integralSeries_le_of_monomials (h : ∀ a ∈ box ι M, mon X a ∈ N) (k : ∀ i, ∀ g ∈ integralSeries₃ ι 𝕜, X i ^ M * g ∈ N) : (integralSeries₃ ι 𝕜).toSubmodule ≤ N := by
  classical
  suffices ∀ s : Finset ι, ∀ f ∈ integralSeries₃ ι 𝕜, (∀ i ∉ s, ∀ d : ι →₀ ℕ, M ≤ d i → coeff d f = 0) → f ∈ N from fun f m => this .univ f m (by simp)
  intro s
  induction s using Finset.induction with
  | empty => exact fun f m z => mem_of_support m (by simp only [mem_box]; grind) h
  | insert i s _ H =>
    intro f m z
    let g : MvPowerSeries ι Cl := fun d => coeff (d + .single i M) f
    have n : g ∈ integralSeries₃ ι 𝕜 := fun _ => m _
    refine (N.sub_mem_iff_left (k i g n)).1 (H _ (sub_mem m (mul_mem (pow_mem (X_mem_integralSeries i) _) n)) fun j n d l => ?_)
    rw [map_sub, X_pow_eq, coeff_monomial_mul, one_mul]; split_ifs with c
    · exact sub_eq_zero.2 (congrArg (coeff · f) (tsub_add_cancel_of_le c).symm)
    · rw [z j (by rw [Finsupp.single_le_iff] at c; grind) d l, sub_zero]

theorem polys_le_frac (h : ∀ i, X i ∈ E) (m : f ∈ polys ι 𝕜 δ) : f ∈ frac E := by
  classical
  convert sum_mem fun d (_ : d ∈ low 1 (δ + 1 : ℕ)) => smul_mem_frac (m.1 d) (le_frac (Pair.mon_mem (τ := ⟨E, X⟩) h d))
  ext d; simp only [mon_X, map_sum, coeff_smul, coeff_monomial, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_low_one, Nat.cast_lt]
  split; exacts [rfl, m.2 d (by omega)]

theorem bdd_of_polys (m : f ∈ polys ι 𝕜 δ) : f ∈ bdd ι 𝕜 := polys_le_frac X_mem_integralSeries m

theorem exists_gens_of_polys (g : S.FG) (l : S ≤ polys ι 𝕜 δ) {t : ℝ} (k : δ < t) :
    ∃ b : Finset (MvPowerSeries ι Cl), b.card ≤ (low (1 : ι → ℝ) t).card ∧ span 𝕜.int b = S := by
  obtain ⟨n, h⟩ := exists_smul_le g fun _ m => bdd_of_polys (l m)
  rw [← Fintype.card_coe (low _ _)]
  refine exists_span_eq (v := fun d => ((ℓ : Cl) ^ n)⁻¹ • mon X d.1) fun f m => ?_
  rw [← inv_smul_smul₀ (pow_ne_zero n ell_ne) f]
  exact mem_of_support (N := (span ..).comap (DistribSMul.toLinearMap _ _ ((ℓ : Cl) ^ n)⁻¹)) (s := low 1 t) (h f m)
    (fun d z => (l (S.smul_mem ((ℓ : 𝕜.int) ^ n) m)).2 d (mod_cast k.trans_le (not_lt.1 (mt mem_low_one.2 z)))) fun d m => subset_span ⟨⟨d, m⟩, rfl⟩

theorem ring_le_box {u : κ → MvPowerSeries ι Cl} (x : ∀ i, X i ∈ Set.range u) (h : ∀ a ∈ box κ M, mon u a ∈ N)
    (k : ∀ j, ∀ g ∈ ring 𝕜 (.range u), u j ^ M * g ∈ N) : (ring 𝕜 (.range u)).toSubmodule ≤ N := by
  have A : (adjoin 𝕜.int (.range u)).toSubmodule ≤ N := (adjoin_eq_span_mon u).trans_le <| span_le.2 <| Set.range_subset_iff.2 fun a => (em _).elim (h a) fun n => by
    obtain ⟨j, l⟩ : ∃ j, .single j M ≤ a := by simpa [mem_box] using n
    obtain ⟨b, rfl⟩ := exists_add_of_le l
    rw [mon_add, mon_single]; exact k j _ (prod_mem fun j _ => pow_mem (subset_ring (Set.mem_range_self j)) _)
  rw [ring, ← Subalgebra.mul_toSubmodule]
  refine mul_le.2 fun f m _ n => integralSeries_le_of_monomials (N := N.comap (.mulLeft _ f)) (M := M)
    (fun a _ => A (Subalgebra.mul_mem _ m (prod_mem fun i _ => pow_mem (Algebra.subset_adjoin (x i)) _))) (fun i g n => ?_) n
  obtain ⟨j, e⟩ := x i
  simpa [e, mul_left_comm f] using k j _ (mul_mem (Algebra.mem_sup_left m) (integralSeries_le_ring n))

theorem isNoetherianRing_ring (h : s.Finite) : IsNoetherianRing (ring 𝕜 s) := by
  have := isNoetherianRing_of_surjective _ (integralSeries₃ ι 𝕜) ((MvPowerSeries.map (σ := ι) 𝕜.int.subtype).codRestrict (integralSeries₃ ι 𝕜) fun f d => (coeff d f).2)
    fun f => ⟨fun d => ⟨_, f.2 d⟩, rfl⟩
  rw [ring, sup_comm, ← Algebra.adjoin_eq (integralSeries₃ ι 𝕜), ← Algebra.adjoin_union, ← Algebra.restrictScalars_adjoin]
  exact isNoetherianRing_of_fg (S := adjoin (integralSeries₃ ι 𝕜) s) (Subalgebra.fg_def.2 ⟨s, h, rfl⟩)

theorem exists_polys (l : integralSeries₃ ι 𝕜 ≤ E) (h : ∀ i, (ℓ : Cl)⁻¹ • X i ^ M ∈ E) (m : f ∈ bdd ι 𝕜) : ∃ δ, ∃ p ∈ polys ι 𝕜 δ, f - p ∈ E := by
  obtain ⟨n, m⟩ := (mem_frac.1 m).exists
  obtain ⟨p, a, g, b, e⟩ := mem_sup.1 <| integralSeries_le_of_monomials (N := polys ι 𝕜 (card ι * (M * n)) ⊔ (ℓ : 𝕜.int) ^ n • E.toSubmodule) (M := M * n)
    (fun a m => mem_sup_left (mon_X a ▸ polys_mono (degree_le_of_box m) (monomial_mem_polys a)))
    (fun i g m => mem_sup_right (mem_ell_smul.2 (by simpa [smul_pow, pow_mul] using mul_mem (pow_mem (h i) n) (l m)))) m
  refine ⟨_, _, smul_mem_polys (inv_mem (pow_mem (natCast_mem _ ℓ) n)) a, ?_⟩
  simpa [eq_sub_of_add_eq' e, smul_sub, int_smul, inv_smul_smul₀ (pow_ne_zero n ell_ne)] using mem_ell_smul.1 b

end SteinbergForms.Deform.Tube
