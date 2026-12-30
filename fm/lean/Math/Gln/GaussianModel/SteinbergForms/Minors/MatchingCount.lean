import Gln.GaussianModel.SteinbergForms.Minors.AutomorphicKernelCocycle
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

noncomputable section
namespace SteinbergForms.Minors
open Finset Filter Topology Module Equiv
open ExteriorAlgebra (algebraMapInv)
open scoped BoundedContinuousFunction

variable [Datum] {ι κ : Type} (w : κ → LeafGroup →ᵇ ℝ)

def products (S : Finset ι) : Submodule ℝ ((ι → LeafGroup) → Forms m (ι × Fin 2)) :=
  .span ℝ {F | ∃ (k : ι → κ) (α : _), (fun g => (∏ i ∈ S, w (k i) (g i)) • α) = F}

variable {w} {S T : Finset ι} {F F' : (ι → LeafGroup) → Forms m (ι × Fin 2)} {M : Mesh (ι × Fin 2) (Fin (m + 1))}

theorem mul_mem_products [DecidableEq ι] (a : F ∈ products w S) (b : F' ∈ products w T) (d : Disjoint S T) : F * F' ∈ products w (S ∪ T) := by
  refine (Submodule.span_mul_span ..).trans_le (Submodule.span_mono ?_) (Submodule.mul_mem_mul a b)
  rintro _ ⟨_, ⟨k, α, rfl⟩, _, ⟨l, β, rfl⟩, rfl⟩
  refine ⟨S.piecewise k l, α * β, funext fun g => .trans ?_ (smul_mul_smul_comm ..).symm⟩
  rw [prod_union d]; congr 2 <;> exact prod_congr rfl (by simp +contextual [disjoint_right.1 d])

theorem tame_products (h : F ∈ products w S) : (Measurable fun g => algebraMapInv (F g)) ∧ ∃ C, ∀ g, |algebraMapInv (F g)| ≤ C := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨k, α, rfl⟩ := h
    simp only [map_smul, smul_eq_mul, abs_mul, abs_prod]
    exact ⟨by fun_prop, (∏ i ∈ S, ‖w (k i)‖) * |algebraMapInv α|, fun g => by gcongr; exact (w _).norm_coe_le_norm _⟩
  | zero => exact ⟨by simp, 0, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨⟨a, C, c⟩, b, D, d⟩ := And.intro a b
    exact ⟨by simpa using! a.add b, C + D, fun g => by grw [Pi.add_apply, map_add, abs_add_le, c, d]⟩
  | smul r _ _ a => obtain ⟨a, C, c⟩ := a; exact ⟨by simpa using a.const_mul r, |r| * C, fun g => by grw [Pi.smul_apply, map_smul, smul_eq_mul, abs_mul, c]⟩

variable [Fintype ι]

theorem isContraction : IsContraction M (invariants · ⊓ products w univ) fun p => (contract p).compLeft _ where
  mono _ _ l _ h := ⟨mem_invariants.2 fun g => glued_mono l (mem_invariants.1 h.1 g), h.2⟩
  sq _ _ := funext fun _ => CliffordAlgebra.contractLeft_contractLeft ..
  mem {p _ _} l h := ⟨mem_invariants.2 fun g => contract_glued l (mem_invariants.1 h.1 g),
    (Submodule.span_le (p := (products w univ).comap ((contract p).compLeft _))).2
      (by rintro _ ⟨k, α, rfl⟩; exact Submodule.subset_span ⟨k, contract p α, by ext; simp⟩) h.2⟩
  poly h := by
    have k : (fun p : Spot ι => .proj p ∘ₗ (affine _ _).subtype) ∈ M.poly (Dual ℝ _) 1 := by
      convert! sum_mem (t := univ) fun (v : M.V) _ => M.smul_mem (M.linear_mem (M.hat_mem v))
        (M.const_mem (E := Dual ℝ _) (.proj (M.pt v) ∘ₗ (affine _ _).subtype)) using 2 with p
      ext f; simpa using affine_le M f.2 p
    exact M.map₂_mem (.mk₂ ℝ (fun (F : _ → Forms m _) ε g => CliffordAlgebra.contractLeft ε (F g)) (by intros; ext; simp) (by intros; ext; simp)
      (by intros; ext; simp) (by intros; ext; simp)) h k

variable (ι w) in
theorem exists_space [Fintype κ] : ∃ W, products w (univ : Finset ι) ≤ W ∧ FiniteDimensional ℝ W ∧
    finrank ℝ W ≤ Fintype.card κ ^ Fintype.card ι * 2 ^ (Fintype.card ι * 2 * (m + 1) + 1) := by
  classical
  have : FiniteDimensional ℝ (affine (ι × Fin 2) (Fin (m + 1))) := .span_of_finite _ (Set.finite_range _)
  have b := (finBasis ℝ (affine (ι × Fin 2) (Fin (m + 1)))).ExteriorAlgebra
  refine ⟨.span ℝ (.range fun (x : (ι → κ) × _) g => (∏ i, w (x.1 i) (g i)) • b x.2), Submodule.span_le.2 ?_, .span_of_finite _ (Set.finite_range _),
    (finrank_range_le_card _).trans ?_⟩
  · rintro _ ⟨k, α, rfl⟩
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun x => if x.1 = k then b.repr α x.2 else 0, funext fun g => ?_⟩
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single k (by simp +contextual)]; simp [smul_comm (b.repr α _), ← smul_sum]
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_finset, Fintype.card_fin]; gcongr
    exact (finrank_range_le_card _).trans (by simp)

variable [Fintype κ] [Nonempty κ] {f : ℕ → LeafGroup → ℝ} {K : LeafGroup → LeafGroup → ℝ} (compact : ∀ i, HasCompactSupport (f i))
  (lim : ∀ g g', Tendsto (fun i => kernel (f i) g g') atTop (𝓝 (K g g')))
  (rank : ∀ q ∈ cosets, (fun g g' => K g (q.out⁻¹ • g')) ∈ Submodule.span ℝ (.range fun (k : κ × κ) g g' => w k.1 g * w k.2 g'))

omit [Fintype ι] [Fintype κ] [Nonempty κ] in
include rank in
theorem series_mem_products [DecidableEq ι] {a b : ι} (n : a ≠ b) (p l) : (series a b K · p l) ∈ products w {a, b} := by
  have k {K} (h : K ∈ Submodule.span ℝ (.range fun (k : κ × κ) g g' => w k.1 g * w k.2 g')) (α) : (fun g => K (g a) (g b) • α) ∈ products w {a, b} := by
    induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨k, rfl⟩ := h; exact Submodule.subset_span ⟨fun i => if i = b then k.2 else k.1, α, by simp [n]⟩
    | zero => simp [← Pi.zero_def]
    | add _ _ _ _ a b => simpa [add_smul] using! add_mem a b
    | smul c _ _ a => simpa [mul_smul] using! Submodule.smul_mem _ c a
  convert sum_mem fun q h => k (rank q h) (graphClass a b q.out p l) using 1
  ext; simp [series]

include compact lim rank

omit [Fintype κ] in
theorem exists_matching {r} {M : Mesh _ (Fin (m + 1))} (fits : ∀ e, M.Fits e) (π : Perm (Fin r)) (s : Finset (Fin r)) :
    ∃ z : (Fin r ⊕ Fin r → LeafGroup) → _, (∀ g, IsClass M mats (#s * (2 * m)) fun δ => z (δ • g)) ∧ (∀ p l, (z · p l) ∈ products w (s.disjSum (s.image π))) ∧
      ∀ g p v, algebraMapInv (z g p [v]) = ∏ i ∈ s, algebraMapInv (series (.inl i) (.inr (π i)) K g p [v]) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ l => if l.length = 1 then 1 else 0, fun _ => by simpa using isClass_one,
      fun _ _ => Submodule.subset_span ⟨Classical.arbitrary _, _, funext fun _ => one_smul ..⟩, by simp⟩
  | insert i s n h =>
    obtain ⟨z, a, b, c⟩ := h
    refine ⟨fun g p => cup (z g p) (series (.inl i) (.inr (π i)) K g p), fun g => ?_, fun p l => cup_mem_fun fun _ t k _ => ?_, by simp [cup, c, n, mul_comm]⟩
    · rw [card_insert_of_notMem n, add_one_mul]; exact (a g).cup (isClass_series Sum.inl_ne_inr fits compact lim g)
    convert mul_mem_products (b p _) (T := {.inl i, .inr (π i)}) ?_ (by simpa) using 2
    · ext (_ | _) <;> simp
    exact series_mem_products rank Sum.inl_ne_inr p (t :: k)

theorem exists_negligible : ∃ r > 0, ∀ M : Mesh _ (Fin (m + 1)), (∀ e, M.Fits e) → ∃ c : Perm (Fin r) → ℝ, c ≠ 0 ∧
    (fun g v p => ∑ π, c π * ∏ i, algebraMapInv (series (Sum.inl i) (.inr (π i)) K g p [v])) ∈ negligible M (r * (2 * m)) := by
  obtain ⟨r, many, pos⟩ := ((Nat.eventually_mul_pow_lt_factorial_sub 2 (3 ^ (4 * (m + 1)) * Fintype.card κ ^ 2 * 2 ^ (4 * (m + 1))) 0).and (eventually_gt_atTop 0)).exists
  refine ⟨r, pos, fun M fits => ?_⟩
  obtain ⟨k, e⟩ : ∃ k, r * (2 * m) = k + 2 := Nat.exists_eq_add_of_le' (by nlinarith [two_le_m])
  choose z h mem eq using fun π => exists_matching compact lim rank fits π univ
  simp only [card_univ, Fintype.card_fin, e, image_univ_equiv, univ_disjSum_univ] at h mem ⊢
  obtain ⟨W, le, _, dim⟩ := exists_space (Fin r ⊕ Fin r) w
  obtain ⟨c, n, f, a, b⟩ := exists_vertical (z := fun π l p g => z π g p l) (d := k + 2) (V := (invariants · ⊓ products w univ))
    (D := fun p => (contract p).compLeft _) (fun π => ⟨fun l =>
      ⟨M.poly_pi fun g => by simpa using (h π g).poly 1 l, fun p _ => ⟨mem_invariants.2 fun g => (h π g).glued p l, mem π p l⟩⟩,
      fun l p => funext fun g => by simpa [delta_apply] using (((h π g).closed 1 p).2 l).1⟩)
    (isContraction (M := M) (w := w)) (.corner 0) (fun _ => inf_le_right.trans le) (by
      grw [dim, Fintype.card_perm]; simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; 
      exact lt_of_eq_of_lt (by rw [show (r + r) * 2 * (m + 1) = 4 * (m + 1) * r by ring, pow_succ, pow_mul, pow_mul 2]; generalize 3 ^ _ = x, 2 ^ _ = y; ring) many)
  choose u b d using b
  refine ⟨c, n, ?_⟩
  convert add_mem (mem_negligible (k := k + 1) ⟨a.1, fun p t => (a.2 p t).1⟩ fun x => tame_products (ryserPolarForm_mem fun p _ => (a.2 p trivial).2))
    (show _ ∈ negligible M (k + 2) from ⟨fun _ => _, fun _ => ⟨contract_mem_families (w := u) fun v => ⟨M.poly_mono (b v).1, fun p t => ((b v).2 p t).1⟩, zero_mem _⟩,
      fun v p => tendsto_const_nhds.congr fun q => (sub_self (algebraMapInv (contract p (u v p q.2)))).symm⟩ :
      (fun g v p => algebraMapInv (contract p (u v p g))) ∈ _) using 1
  ext g v p; simpa [eq] using congr(algebraMapInv ($(d v p) g))

end SteinbergForms.Minors
