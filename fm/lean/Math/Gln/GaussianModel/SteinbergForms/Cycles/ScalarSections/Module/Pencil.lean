import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Module.RegularSequences
import Mathlib.LinearAlgebra.Lagrange

noncomputable section

namespace SteinbergForms.Scalar.Cox

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Lam Submodule Function Filter
open SteinbergRankThree (Bop)
open scoped ENNReal Finset

variable {K : Lin} [Tensor K] [ValuedField K] {M Λ : Type} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] [AddCommGroup Λ] [PartialOrder Λ]
  (C : Cox K M Λ) (N : Mod K M Λ) (v : Λ) (a : C.R)

def kerDim (w : Λ) : ℝ≥0∞ := quot (N.A w ⊓ Submodule.comap (C.act a) (N.B (w + v))) (N.B w)

def tors (j : ℕ) : Mod K M Λ := { N with B w := .comap (C.act (a ^ j)) (N.B (w + j • v)) }

variable {C N v a} {w : Λ} {b : C.R} {n : ℕ} {q : Fin n → C.R}

theorem IsMod.sum_kerDim (h : C.IsMod N) (d : C.Deg v b) (s : Finset C.k) :
    ∑ t ∈ s, C.kerDim N v (t • a + b) w ≤ quot (N.A w) (N.B w) + #s * C.kerDim N v a w := by
  classical
  let P : ComplexSubmodule K (s → M) := pi .univ fun t => N.A w ⊓ .comap (C.act (t.1 • a + b)) (N.B (w + v))
  let μ (f : C.k → C.k) : (s → M) →ₗ[(Bop K)ᵐᵒᵖ] M := ∑ t : s, C.act (algebraMap _ _ (f t)) ∘ₗ .proj t
  have hμ (f x) : μ f x = ∑ t : s, C.act (algebraMap _ _ (f t)) (x t) := by simp [μ]
  clear_value μ
  have const {A} (k : C.Acts A) (t : C.k) {w x} (m : x ∈ A w) : C.act (algebraMap _ _ t) x ∈ A w := by simpa using k (C.const t) m
  let Z (l : ℕ) := ⨅ j ≤ l, (N.B w).comap (μ (· ^ j))
  have hZ {l x} : x ∈ Z l ↔ ∀ j ≤ l, μ (· ^ j) x ∈ N.B w := by simp [Z]
  have mem {x} (m : x ∈ P) (f) : μ f x ∈ N.A w := hμ .. ▸ sum_mem fun t _ => const h.top _ (m t trivial).1
  have key (l) : quot P (Z l) ≤ quot (N.A w) (N.B w) + l * C.kerDim N v a w := by
    induction l with
    | zero => exact le_add_right (quot_le_of_injective (A := P) (μ (· ^ 0)) (fun _ m => mem m (· ^ 0)) fun _ _ m => hZ.2 fun j l => Nat.le_zero.1 l ▸ m)
    | succ l ih =>
      rw [Nat.cast_succ, add_one_mul, ← add_assoc]
      refine (quot_le_add _ _ (Z l)).trans (add_le_add ih (quot_le_of_injective (μ (· ^ (l + 1))) (fun x m => ⟨mem m.1 (· ^ (l + 1)), Submodule.mem_comap.2 ?_⟩)
        fun x m k => hZ.2 fun j p => (Nat.of_le_succ p).elim (hZ.1 m.2 j) (· ▸ k)))
      convert sub_mem (sum_mem (t := .univ) fun t _ => const h.bot (t.1 ^ l) (m.1 t trivial).2) (h.bot d (hZ.1 m.2 l le_rfl)) using 1
      simp only [hμ, map_sum, ← act_mul, ← Finset.sum_sub_distrib, ← LinearMap.sub_apply, ← map_sub, Algebra.smul_def, map_pow]
      congr! 3; ring
  rw [← Finset.sum_coe_sort]
  refine (quot_pi ..).ge.trans ((quot_le_of_inf fun x m t _ => ?_).trans (key #s))
  have : μ ((Lagrange.basis s id t.1).eval ·) x ∈ N.B w := by
    simp only [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le ((Lagrange.natDegree_basis injective_id.injOn t.2).trans_le (Nat.sub_le ..))), hμ, map_sum,
      LinearMap.sum_apply]
    rw [Finset.sum_comm]
    exact sum_mem fun j l => by simpa [hμ] using const h.bot ((Lagrange.basis s id t.1).coeff j) (hZ.1 m.2 j (Finset.mem_range_succ_iff.1 l))
  rw [hμ, Fintype.sum_eq_single t fun u n => by simp [show (Lagrange.basis s id t.1).eval u.1 = 0 from Lagrange.eval_basis_of_ne (v := id) (by grind) u.2]] at this
  simpa [show (Lagrange.basis s id t.1).eval t.1 = 1 from Lagrange.eval_basis_self injective_id.injOn t.2, h.unit (m.1 t trivial).1] using this

theorem IsMod.eventually_kerDim (h : C.IsMod N) (d : C.Deg v b) (a w) : ∀ᶠ t : C.k in cocountable, C.kerDim N v (t • a + b) w ≤ C.kerDim N v a w := by
  classical
  refine mem_cocountable.2 (Set.Countable.mono (fun t => by exact mt tsub_eq_zero_iff_le.1) <|
    Summable.countable_support_ennreal (f := fun t : C.k => C.kerDim N v (t • a + b) w - C.kerDim N v a w) <|
      ne_top_of_le_ne_top (h.finite w) (ENNReal.summable.tsum_le_of_sum_le fun s => ?_))
  have k := h.sum_kerDim (a := a) (w := w) d (s.filter fun t => C.kerDim N v (t • a + b) w - C.kerDim N v a w ≠ 0)
  rw [← Finset.sum_congr rfl fun t m => tsub_add_cancel_of_le (le_of_not_ge (mt tsub_eq_zero_of_le (Finset.mem_filter.1 m).2)), Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, Finset.sum_filter_ne_zero] at k
  exact (ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top (by simp) (dim_map_ne_top (dim_ne_top_of_le (h.finite w) inf_le_left) _)) k).trans (quot_le_dim ..)

theorem exists_least (d : ∀ a ∈ span C.k (.range q), C.Deg v a) {T : Type} [Countable T] {N : T → Mod K M Λ} (h : ∀ p, C.IsMod (N p)) (w : T → Λ) :
    ∃ a ∈ span C.k (.range q), ∀ c p, C.kerDim (N p) v a (w p) ≤ C.kerDim (N p) v (q c) (w p) := by
  suffices ∀ s : Finset (Fin n), ∃ a ∈ span C.k (.range q), ∀ c ∈ s, ∀ p, C.kerDim (N p) v a (w p) ≤ C.kerDim (N p) v (q c) (w p) by simpa using this .univ
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert i s _ ih =>
    obtain ⟨a, m, k⟩ := ih
    have mq : q i ∈ span C.k (.range q) := subset_span ⟨i, rfl⟩
    obtain ⟨t, -, o⟩ := Set.not_subset.1 fun l => Set.not_countable_univ (α := C.k) <| ((Set.countable_iUnion fun p =>
      (mem_cocountable.1 ((h p).eventually_kerDim (d _ mq) a (w p))).union
        ((mem_cocountable.1 ((h p).eventually_kerDim (d a m) (q i) (w p))).preimage inv_injective)).insert 0).mono l
    simp only [Set.mem_insert_iff, Set.mem_iUnion, Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, not_or, not_exists, not_not] at o
    refine ⟨t • a + q i, add_mem (Submodule.smul_mem _ _ m) mq, (Finset.forall_mem_insert ..).2 ⟨fun p => le_trans (quot_mono (inf_le_inf_left _ fun x y => ?_) le_rfl)
      (o.2 p).2, fun c l p => le_trans (o.2 p).1 (k c l p)⟩⟩
    exact ((h p).smul_mem o.1).1 (by rwa [smul_add, smul_inv_smul₀ o.1, add_comm (q i)])

theorem IsMod.tors (h : C.IsMod N) (v a j) : C.IsMod (C.tors N v a j) := ⟨h.top, fun u b w s d m =>
  Submodule.mem_comap.2 (by rw [act_comm, add_right_comm]; exact h.bot d m), fun _ => (h.full _).comap _, h.finite, h.unit⟩

theorem IsMod.mul_kerDim_le (h : C.IsMod N) (d : ∀ c, C.Deg v (q c))
    (k : ∀ c j, C.kerDim (C.tors N v (q c) j) v a w ≤ C.kerDim (C.tors N v (q c) j) v (q c) w) (l : ℕ) :
    l * C.kerDim N v a w ≤ n * quot (N.A w) (N.B w) + l * quot (N.A w ⊓ ⨅ c, (C.tors N v (q c) l).B w) (N.B w) := by
  let Z := N.A w ⊓ .comap (C.act a) (N.B (w + v))
  have mono (c w) : Monotone fun j => (C.tors N v (q c) j).B w :=
    monotone_nat_of_le_succ fun j s m => by simpa [Cox.tors, pow_succ', succ_nsmul, add_assoc] using h.bot (d c) m
  have le (c w j) : N.B w ≤ (C.tors N v (q c) j).B w := le_trans (fun s m => by simpa [Cox.tors] using h.bot C.one m) (mono c w j.zero_le)
  have key (c) (l : ℕ) : l * quot Z ((C.tors N v (q c) l).B w) + quot (N.A w) ((C.tors N v (q c) l).B w) ≤ quot (N.A w) (N.B w) := by
    induction l with
    | zero => simpa using quot_mono le_rfl (le ..)
    | succ l ih =>
      have s := quot_mono (le_refl Z) (mono c w l.le_succ)
      grw [← ih, ← quot_add (N.A w) (mono c w l.le_succ), Nat.cast_succ, add_one_mul, add_assoc, add_comm (quot Z _)]
      refine add_le_add (mul_le_mul_right s _) (add_le_add_right (s.trans (le_trans (quot_mono (inf_le_inf_left _ (Submodule.comap_mono (le c _ l))) le_rfl)
        ((k c l).trans_eq ?_))) _)
      simp only [kerDim, Cox.tors, pow_succ, map_mul, succ_nsmul', add_assoc]; rfl
  have e : quot Z (⨅ c, (C.tors N v (q c) l).B w) ≤ ∑ c, quot Z ((C.tors N v (q c) l).B w) := by
    rw [← quot_pi]; exact quot_le_of_injective (.pi fun _ => .id) (fun _ m _ _ => m) fun _ _ m => (mem_iInf _).2 fun c => m c trivial
  grw [kerDim, quot_le_add Z _ (⨅ c, (C.tors N v (q c) l).B w), e, mul_add, Finset.mul_sum, Finset.sum_le_sum fun c _ => le_self_add.trans (key c l)]
  exact add_le_add (by simp) (by gcongr; exact inf_le_left)

end SteinbergForms.Scalar.Cox
