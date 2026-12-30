import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.Basic

noncomputable section

namespace SteinbergForms.Deform.Tube

open SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Half.Coef Submodule Filter Topology MvPowerSeries Abelian
open Algebra (adjoin)
open Fintype (card)
open scoped Pointwise NNReal

variable [SteinbergRankThree.Datum] {𝕜 𝕜' : Coef} {ι κ : Type} [Fintype ι] [Fintype κ] {w : ι → ℝ} {E : Subalgebra 𝕜.int (MvPowerSeries ι Cl)}
  {Ψ : MvPowerSeries ι Cl →ₐ[Cl] MvPowerSeries ι Cl} {e : κ → MvPowerSeries ι Cl} {f : MvPowerSeries ι Cl} {τ : Tub 𝕜 ι}
  {Y Z : Submodule 𝕜.int (MvPowerSeries ι Cl)} {Y' Z' : Submodule 𝕜'.int (MvPowerSeries ι Cl)}

variable (Ψ e) in
def comb : (κ → MvPowerSeries ι Cl) →ₗ[Cl] MvPowerSeries ι Cl where
  toFun c := ∑ j, e j * Ψ (c j)
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

theorem comb_apply (c) : comb Ψ e c = ∑ j, e j * Ψ (c j) := rfl

variable (Ψ e) in
def Spans (Y : Submodule 𝕜.int (MvPowerSeries ι Cl)) (Y' : Submodule 𝕜'.int (MvPowerSeries ι Cl)) : Prop :=
  ∀ f, f ∈ Y' ↔ f ∈ (pi .univ fun _ => Y).map ((comb Ψ e).restrictScalars _)

variable (𝕜 𝕜' Ψ e) in
structure Splits : Prop where
  le : 𝕜 ≤ 𝕜'
  map : ∀ f ∈ integralSeries₃ ι 𝕜, Ψ f ∈ integralSeries₃ ι 𝕜'
  mem (j : κ) : e j ∈ integralSeries₃ ι 𝕜'
  onto : ∀ f ∈ integralSeries₃ ι 𝕜', ∃ c, (∀ j, c j ∈ integralSeries₃ ι 𝕜) ∧ comb Ψ e c = f
  indep (c) : (∀ j, c j ∈ integralSeries₃ ι 𝕜) → comb Ψ e c = 0 → c = 0

variable (𝕜' Ψ) in
abbrev Pair.pull (τ : Tub 𝕜 ι) : Tub 𝕜' ι := ⟨ring 𝕜' (Ψ '' τ.E), Ψ ∘ τ.T⟩

theorem small_iff (l : integralSeries₃ ι 𝕜 ≤ E) :
    (∃ M, ∀ i, (ℓ : Cl)⁻¹ • X i ^ M ∈ E) ↔ FiniteMod (integralSeries₃ ι 𝕜).toSubmodule (span 𝕜.int {(ℓ : MvPowerSeries ι Cl)} * E.toSubmodule) := by
  have k {f} : f ∈ span 𝕜.int {(ℓ : MvPowerSeries ι Cl)} * E.toSubmodule ↔ (ℓ : Cl)⁻¹ • f ∈ E := by
    simp only [mem_span_singleton_mul, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul Cl, ← eq_inv_smul_iff₀ ell_ne]; simp
  refine ⟨fun ⟨M, h⟩ => ((thin_span (D := 1) (x := fun a : box ι M => mon X a.1) fun a => k.2 ?_).mono' (integralSeries_le_of_monomials (M := M)
    (fun a m => mem_sup_left (subset_span ⟨⟨a, m⟩, rfl⟩)) fun i g m => mem_sup_right (k.2 (by simpa using mul_mem (h i) (l m)))) le_rfl).fin,
    fun h => ((eventually_all (l := atTop)).2 fun i => ?_).exists⟩
  · simpa [int_smul, inv_smul_smul₀ ell_ne] using l (Pair.mon_mem (τ := ⟨_, X⟩) X_mem_integralSeries a.1)
  have := Nat.finite_of_card_ne_zero h
  obtain ⟨a, b, p, q⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem fun n : ℕ =>
    Set.mem_univ (QuotientAddGroup.mk (s := (span 𝕜.int {(ℓ : MvPowerSeries ι Cl)} * E.toSubmodule).toAddSubgroup.addSubgroupOf (integralSeries₃ ι 𝕜).toSubmodule.toAddSubgroup)
      ⟨X i ^ n, Subalgebra.pow_mem _ (X_mem_integralSeries i) n⟩)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt p
  obtain ⟨u, v⟩ := (isUnit_iff_constantCoeff.2 (by simp) : IsUnit (1 - X i ^ (b + 1) : MvPowerSeries ι 𝕜.int)).exists_right_inv
  replace v := congrArg (MvPowerSeries.map 𝕜.int.subtype) v
  simp only [map_mul, map_sub, map_one, map_pow, map_X] at v
  refine (eventually_ge_atTop a).mono fun n m => ?_
  obtain ⟨n, rfl⟩ := exists_add_of_le m
  convert mul_mem (k.1 (QuotientAddGroup.eq_iff_sub_mem.1 q)) (l (mul_mem (pow_mem (X_mem_integralSeries i) n) (show u.map 𝕜.int.subtype ∈ integralSeries₃ ι 𝕜 from fun d => (coeff d u).2))) using 1
  rw [smul_mul_assoc]; congr 1; dsimp; linear_combination -X i ^ (a + n) * v

namespace Splits

variable (h : Splits 𝕜 𝕜' Ψ e)

include h

def comap (Y' : Submodule 𝕜'.int (MvPowerSeries ι Cl)) : Submodule 𝕜.int (MvPowerSeries ι Cl) :=
  ⟨Y'.toAddSubmonoid.comap Ψ, fun c f m => (map_smul Ψ c.1 f ▸ Y'.smul_mem ⟨c, int_mono h.le c.2⟩ m : Ψ (c.1 • f) ∈ Y')⟩

theorem mul_mem_of_le {g} (m : f ∈ Y) (l : Y ≤ h.comap (Y'.comap (.mulLeft _ g))) : g * Ψ f ∈ Y' := l m

theorem ring_image (s) : ring 𝕜' (Ψ '' ring 𝕜 s) = ring 𝕜' (Ψ '' s) :=
  (ring_mono (Set.image_mono fun _ => subset_ring)).antisymm' <| ring_le (Set.forall_mem_image.2 <|
    ring_le (E := (h.comap (ring 𝕜' (Ψ '' s)).toSubmodule).toSubalgebra (((ring 𝕜' (Ψ '' s)).toSubmonoid.comap Ψ).one_mem) fun _ _ => ((ring 𝕜' (Ψ '' s)).toSubmonoid.comap Ψ).mul_mem)
      (fun f m => subset_ring ⟨f, m, rfl⟩) fun f m => integralSeries_le_ring (h.map f m)) integralSeries_le_ring

theorem map_bdd (m : f ∈ bdd ι 𝕜) : Ψ f ∈ bdd ι 𝕜' := (mem_frac.1 m).mono fun _ m => by simpa [int_smul] using h.map _ m

theorem spans (l : integralSeries₃ ι 𝕜 ≤ E) (G) : Spans Ψ e (span 𝕜.int G * E.toSubmodule) (span 𝕜'.int (Ψ '' G) * (ring 𝕜' (Ψ '' E)).toSubmodule) := by
  set Y := span 𝕜.int G * E.toSubmodule
  set N := (pi .univ fun _ => Y).map ((comb Ψ e).restrictScalars _)
  have y {x g} (m : x ∈ Y) (n : g ∈ E) : x * g ∈ Y := (show Y * E.toSubmodule = Y from (mul_assoc _ E.toSubmodule _).trans (congrArg _ E.isIdempotentElem_toSubmodule)).le (mul_mem_mul m n)
  refine fun f => ⟨fun m => ?_, ?_⟩
  · have a {f x} (m : f ∈ integralSeries₃ ι 𝕜') (n : x ∈ Y) : f * Ψ x ∈ N := by
      obtain ⟨c, k, rfl⟩ := h.onto f m
      exact ⟨(x * c ·), fun j _ => y n (l (k j)), by simp [comb_apply, Finset.sum_mul, mul_assoc, mul_comm (Ψ x)]⟩
    have b {f} (m : f ∈ integralSeries₃ ι 𝕜') : ∀ x ∈ N, x * f ∈ N := by
      rintro _ ⟨c, n, rfl⟩
      simpa [comb_apply, Finset.sum_mul, mul_right_comm _ f] using sum_mem fun j (_ : j ∈ Finset.univ) => a (mul_mem (h.mem j) m) (n j trivial)
    let S : Subalgebra 𝕜'.int (MvPowerSeries ι Cl) :=
      { carrier := {f | ∀ x ∈ N, x * f ∈ N}
        mul_mem' a b x m := mul_assoc x _ _ ▸ b _ (a x m)
        add_mem' a b x m := mul_add x _ _ ▸ add_mem (a x m) (b x m)
        algebraMap_mem' c := b (algebraMap_mem _ c) }
    have s : ring 𝕜' (Ψ '' E) ≤ S := ring_le (by
      rintro _ ⟨g, m, rfl⟩ _ ⟨c, n, rfl⟩
      exact ⟨(c · * g), fun j _ => y (n j trivial) m, by simp [comb_apply, Finset.sum_mul, mul_assoc]⟩) @b
    refine Submodule.mul_induction_on m (fun x m => ?_) fun _ _ => add_mem
    induction m using span_induction with
    | mem _ m => obtain ⟨x, m, rfl⟩ := m; exact fun g n => s n _ (by simpa using a (one_mem _) (mul_mem_mul (subset_span m) E.one_mem))
    | zero => simp
    | add x y _ _ a b => exact fun g n => add_mul x y g ▸ add_mem (a g n) (b g n)
    | smul c x _ a => exact fun g n => by simpa only [mul_smul_comm, smul_mul_assoc] using a _ (smul_mem _ c n)
  · rintro ⟨c, m, rfl⟩
    refine sum_mem fun j _ => h.mul_mem_of_le (Y := Y) (m j trivial) (mul_le.2 fun x m g n => ?_)
    change e j * Ψ (x * g) ∈ span 𝕜'.int (Ψ '' G) * (ring 𝕜' (Ψ '' E)).toSubmodule
    rw [map_mul, mul_left_comm]
    exact mul_mem_mul ((span_le (p := h.comap (span _ (Ψ '' G)))).2 (fun x m => subset_span ⟨x, m, rfl⟩) m)
      (Subalgebra.mul_mem _ (integralSeries_le_ring (h.mem j)) (subset_ring ⟨g, n, rfl⟩))

theorem spans_ring (l : integralSeries₃ ι 𝕜 ≤ E) : Spans Ψ e E.toSubmodule (ring 𝕜' (Ψ '' E)).toSubmodule := by
  simpa only [Set.image_singleton, map_one, ← one_eq_span, Submodule.one_mul] using h.spans l {1}

theorem spans_cut (l : integralSeries₃ ι 𝕜 ≤ τ.E) (w D t) : Spans Ψ e (τ.cut w D t) ((τ.pull 𝕜' Ψ).cut w D t) := by
  simpa [Pair.cut, Set.image_insert_eq, Set.image_image, mon] using! h.spans l (insert ((ℓ : MvPowerSeries ι Cl) ^ D) (mon τ.T '' {a | t ≤ a.weight w}))

theorem mem_iff (k : Spans Ψ e Z Z') (l : Z ≤ (bdd ι 𝕜).toSubmodule) {c} (b : ∀ j, c j ∈ bdd ι 𝕜) : comb Ψ e c ∈ Z' ↔ ∀ j, c j ∈ Z := by
  refine (k _).trans ⟨fun ⟨d, m, (E : comb Ψ e d = _)⟩ j => ?_, fun m => ⟨c, fun j _ => m j, rfl⟩⟩
  obtain ⟨n, i⟩ := (eventually_all.2 fun j => mem_frac.1 (Subalgebra.sub_mem _ (l (m j trivial)) (b j))).exists
  have := h.indep ((ℓ : Cl) ^ n • (d - c)) i (by simp [E])
  exact sub_eq_zero.1 ((smul_eq_zero_iff_right (pow_ne_zero n ell_ne)).1 this) ▸ m j trivial

theorem relIndex (y : Spans Ψ e Y Y') (z : Spans Ψ e Z Z') (a : Y ≤ (bdd ι 𝕜).toSubmodule) (b : Z ≤ (bdd ι 𝕜).toSubmodule) :
    Z'.toAddSubgroup.relIndex Y'.toAddSubgroup = Z.toAddSubgroup.relIndex Y.toAddSubgroup ^ card κ := by
  rw [show Y'.toAddSubgroup = (pi .univ fun _ => Y).toAddSubgroup.map (comb Ψ e).toAddMonoidHom from AddSubgroup.ext y, ← AddSubgroup.relIndex_comap,
    ← Finset.card_univ, ← Finset.prod_const, ← relIndex_pi]
  exact congrArg AddSubgroup.index (AddSubgroup.ext fun c => (h.mem_iff z b fun j => a (c.2 j trivial)).trans Set.mem_univ_pi.symm)

theorem isTube (k : τ.IsTube) : (τ.pull 𝕜' Ψ).IsTube := by
  have m {f} (m : f ∈ τ.E) : Ψ f ∈ (τ.pull 𝕜' Ψ).E := subset_ring ⟨f, m, rfl⟩
  refine ⟨⟨fun i => m (k.mem i), ?_⟩, ?_, ring_le (Set.forall_mem_image.2 fun _ m => h.map_bdd (k.bdd m)) le_frac, (small_iff integralSeries_le_ring).2 ?_⟩
  · obtain ⟨_, l, ⟨s, rfl⟩, g⟩ := k.fin
    refine ⟨span _ (.image2 (fun j f => e j * Ψ f) .univ s), span_le.2 (Set.image2_subset_iff.2 fun j _ f n =>
      Subalgebra.mul_mem _ (integralSeries_le_ring (h.mem j)) (m (l (subset_span n)))), fg_span (Set.finite_univ.image2 _ s.finite_toSet), fun f n => ?_⟩
    obtain ⟨c, v, rfl⟩ := (h.spans_ring k.integralSeries_le f).1 n
    refine sum_mem fun j _ => h.mul_mem_of_le (Y := τ.E.toSubmodule) (v j trivial) (g.trans (sup_le ?_ ?_))
    · simp only [adjoin_eq_span_mon, span_mul_span, span_le]
      rintro _ ⟨_, ⟨a, rfl⟩, f, n, rfl⟩
      exact mem_sup_left (subset_span ⟨_, ⟨a, rfl⟩, _, ⟨j, trivial, f, n, rfl⟩, by simp [mon, mul_left_comm]⟩)
    · rintro _ ⟨f, n, rfl⟩
      exact mem_sup_right ⟨e j * Ψ f, Subalgebra.mul_mem _ (integralSeries_le_ring (h.mem j)) (m n), by simp [int_smul]⟩
  · obtain ⟨s, f, E⟩ := k.gens
    exact ⟨_, f.image Ψ, by rw [← h.ring_image, E]⟩
  · have := h.relIndex (h.spans_ring le_rfl) (h.spans k.integralSeries_le {(ℓ : MvPowerSeries ι Cl)}) (fun _ => (le_frac ·))
      fun _ m => by obtain ⟨f, n, rfl⟩ := mem_span_singleton_mul.1 m; exact k.bdd (τ.E.mul_mem (natCast_mem ..) n)
    rw [Set.image_singleton, map_natCast] at this
    exact FiniteMod.mono_left (this.trans_ne (pow_ne_zero _ ((small_iff k.integralSeries_le).1 k.small))) fun _ => (integralSeries_le_ring ·)

theorem len (k : τ.IsTube) (w D t) : (τ.pull 𝕜' Ψ).len w D t = card κ * Real.logb 𝕜'.residues 𝕜.residues * τ.len w D t := by
  have := 𝕜.one_lt_residues
  rw [Pair.len, ordLen, h.relIndex (h.spans_ring k.integralSeries_le) (h.spans_cut k.integralSeries_le w D t) k.bdd ((Pair.cut_le_self k.mem).trans k.bdd), Nat.cast_pow,
    Real.logb_pow, mul_assoc, Pair.len, ordLen, Real.mul_logb] <;> linarith

theorem degree (k : τ.IsTube) : (τ.pull 𝕜' Ψ).degree = card κ * Real.logb 𝕜'.residues 𝕜.residues * τ.degree :=
  tendsto_nhds_unique ((h.isTube k).tendsto_one (w := 1) fun _ => one_pos) <| by
    simp only [h.len k, mul_div_assoc]; exact (k.tendsto_one fun _ => one_pos).const_mul _

end Splits

theorem pull_mem_integralSeries {ψ : Germ ι ι Cl} (h : ∀ i, ψ i ∈ integralSeries₃ ι 𝕜) (m : f ∈ integralSeries₃ ι 𝕜) : ψ.pull f ∈ integralSeries₃ ι 𝕜 := fun d => by
  let χ : Germ ι ι 𝕜.int := ⟨fun i d => ⟨_, h i d⟩, fun i => Subtype.ext (ψ.const i)⟩
  let g : MvPowerSeries ι 𝕜.int := fun d => ⟨_, m d⟩
  rw [← show (χ.pull g).map 𝕜.int.subtype = ψ.pull f from χ.map_pull ..]; exact (coeff d (χ.pull g)).2

theorem _root_.SteinbergForms.Deform.IsBasis.splits {ψ : Germ ι ι Cl} (h : IsBasis 𝕜 ψ e) : Splits 𝕜 𝕜 ψ.pull e :=
  ⟨le_rfl, fun _ => pull_mem_integralSeries h.germ, h.mem, h.onto, h.indep⟩

theorem exists_splits (ι : Type) [Fintype ι] (l : 𝕜 ≤ 𝕜') :
    ∃ (n : ℕ) (b : Fin n → 𝕜'.int), Splits (ι := ι) 𝕜 𝕜' (.id ..) (fun j => C (b j).1) ∧ 𝕜'.residues = 𝕜.residues ^ n := by
  let : Algebra 𝕜.int 𝕜'.int := (Subring.inclusion (int_mono l)).toAlgebra
  have sm (c : 𝕜.int) (x : 𝕜'.int) : (c • x).1 = c.1 * x.1 := rfl
  have : Module.Finite 𝕜.int 𝕜'.int := by
    have := IsIntegralClosure.finite ℤ_[ℓ] ℚ_[ℓ] 𝕜'.field (integralClosure ℤ_[ℓ] 𝕜'.field)
    let f := 𝕜'.field.val.restrictScalars ℤ_[ℓ]
    have n (a : ℤ_[ℓ]) : ‖algebraMap _ Cl a‖₊ ≤ 1 := (nnnorm_algebraMap' Cl a.1).trans_le a.2
    let g := (f.comp (integralClosure ℤ_[ℓ] 𝕜'.field).val).toRingHom.codRestrict 𝕜'.int fun a => ⟨a.1.2, nnnorm_le_of_isIntegral n (IsIntegral.map f a.2)⟩
    exact RingHom.Finite.of_comp_finite (f := (algebraMap ℤ_[ℓ] Cl).codRestrict 𝕜.int fun a => ⟨𝕜.algebraMap_mem a.1, n a⟩) (g := Subring.inclusion (int_mono l)) <|
      (RingHom.Finite.of_surjective g fun a => ⟨⟨⟨a, a.2.1⟩, (isIntegral_algHom_iff f Subtype.val_injective).1 (isIntegral_of_nnnorm_le a.2.2)⟩, rfl⟩).comp
        (RingHom.finite_algebraMap.2 this)
  have : Module.IsTorsionFree 𝕜.int 𝕜'.int := Module.isTorsionFree_iff_algebraMap_injective.2 (Subring.inclusion_injective _)
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := 𝕜.int) (M := 𝕜'.int)
  have v (c : Fin n → MvPowerSeries ι Cl) (m : ∀ j, c j ∈ integralSeries₃ ι 𝕜) (d) :
      coeff d (comb (.id ..) (fun j => C (b j).1) c) = (b.equivFun.symm fun j => ⟨_, m j d⟩).1 := by simp [comb_apply, sm, mul_comm (b _).1]
  refine ⟨n, b, ⟨l, fun _ => integers_mono₅ l, fun j d => ?_, fun f m => ?_, fun c m z => ?_⟩, ?_⟩
  · classical rw [coeff_C]; split <;> simp
  · let c (j) : MvPowerSeries ι Cl := fun d => (b.equivFun ⟨_, m d⟩ j).1
    have k (j) : c j ∈ integralSeries₃ ι 𝕜 := fun d => (b.equivFun ⟨_, m d⟩ j).2
    exact ⟨c, k, MvPowerSeries.ext fun d => (v c k d).trans congr($(b.equivFun.symm_apply_apply ⟨_, m d⟩).1)⟩
  · ext j d
    exact congr(($(b.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext ((v c m d).symm.trans congr(coeff d $z)))) j).1)
  · have k (R : Type) [CommRing R] : (Ideal.span {(ℓ : R)}).toAddSubgroup = (nsmulAddMonoidHom ℓ).range := by ext; simp [Ideal.mem_span_singleton, dvd_def, eq_comm]
    rw [residues, residues, k, k, ← AddSubgroup.index_map_equiv _ b.equivFun.toAddEquiv, AddEquiv.map_range_nsmulAddMonoidHom, ← Fin.prod_const, ← AddSubgroup.index_pi]
    congr 1; ext; simp [AddSubgroup.mem_pi, funext_iff, Classical.skolem, -Subtype.exists]

theorem Pair.IsTube.extend_field (h : τ.IsTube) (l : 𝕜 ≤ 𝕜') : (τ.pull 𝕜' (.id ..)).IsTube ∧ (τ.pull 𝕜' (.id ..)).degree = τ.degree := by
  obtain ⟨n, b, s, e⟩ := exists_splits ι l
  exact ⟨s.isTube h, by rw [s.degree h, ← Real.logb_pow, Fintype.card_fin, ← Nat.cast_pow, ← e, Real.logb_self_eq_one 𝕜'.one_lt_residues, one_mul]⟩

theorem ring_ring (l : 𝕜 ≤ 𝕜') (s : Set (MvPowerSeries ι Cl)) : ring 𝕜' (ring 𝕜 s) = ring 𝕜' s := by
  obtain ⟨n, b, h, -⟩ := exists_splits ι l
  simpa using h.ring_image s

end SteinbergForms.Deform.Tube
