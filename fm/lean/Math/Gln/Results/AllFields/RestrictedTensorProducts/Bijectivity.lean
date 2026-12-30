import Gln.Results.AllFields.RestrictedTensorProducts.MultilinearMap

set_option autoImplicit false

open Filter Module Function PiTensorProduct
open scoped TensorProduct Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.FlathDecomposition
namespace Multi

theorem rank_one {V : Type} [AddCommGroup V] [Module ℂ V] (N : Submodule ℂ (End ℂ V))
    (hN : ∀ (l : V →ₗ[ℂ] ℂ) v, l.smulRight v ∈ N) (s : Finset V) : ∃ φ ∈ N, ∀ v ∈ s, φ v = v := by
  let B := Module.Free.chooseBasis ℂ V
  refine ⟨∑ j ∈ s.biUnion fun v => (B.repr v).support, (B.coord j).smulRight (B j), N.sum_mem fun j _ => hN _ _, fun v hv => ?_⟩
  rw [LinearMap.sum_apply]
  refine Eq.trans ?_ (B.linearCombination_repr v)
  rw [Finsupp.linearCombination_apply_of_mem_supported ℂ (s := s.biUnion fun v => (B.repr v).support)
    ((Finsupp.mem_supported ℂ _).2 (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem (fun v => (B.repr v).support) hv)))]
  rfl

variable {ι : Type} {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)]

def atOne (i : ι) : End ℂ (Y i) →ₗ[ℂ] End ℂ (⨂[ℂ] j, Y j) :=
  (mapMultilinear ℂ Y Y).toLinearMap (fun _ => LinearMap.id) i

theorem atOne_tprod (i : ι) (φ : End ℂ (Y i)) (y : ∀ j, Y j) : atOne i φ (tprod ℂ y) = tprod ℂ (update y i (φ (y i))) := by
  show PiTensorProduct.map (update (fun j => (LinearMap.id : Y j →ₗ[ℂ] Y j)) i φ) (tprod ℂ y) = _
  rw [map_tprod]
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem atOne_mul (i : ι) (φ ψ : End ℂ (Y i)) (t : ⨂[ℂ] j, Y j) : atOne i φ (atOne i ψ t) = atOne i (φ * ψ) t := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r y => simp only [map_smul, atOne_tprod, update_self, update_idem, Module.End.mul_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

theorem atOne_one (i : ι) (t : ⨂[ℂ] j, Y j) : atOne i 1 t = t := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r y => rw [map_smul, atOne_tprod, Module.End.one_apply, update_eq_self]
  | add x y hx hy => rw [map_add, hx, hy]

theorem atOne_finite (i : ι) (t : ⨂[ℂ] j, Y j) :
    ∃ s : Finset (Y i), ∀ φ ψ : End ℂ (Y i), (∀ v ∈ s, φ v = ψ v) → atOne i φ t = atOne i ψ t := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r y =>
    exact ⟨{y i}, fun φ ψ h => by rw [map_smul, map_smul, atOne_tprod, atOne_tprod, h _ (Finset.mem_singleton_self _)]⟩
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨s', hs'⟩ := hy
    exact ⟨s ∪ s', fun φ ψ h => by
      rw [map_add, map_add, hs φ ψ fun v hv => h v (Finset.mem_union_left _ hv),
        hs' φ ψ fun v hv => h v (Finset.mem_union_right _ hv)]⟩

theorem zero_of_rank_one (i : ι) {e : Y i} (he : e ≠ 0) (t : ⨂[ℂ] j, Y j)
    (h : ∀ l : Y i →ₗ[ℂ] ℂ, atOne i (l.smulRight e) t = 0) : t = 0 := by
  obtain ⟨μ, hμ⟩ := Module.Projective.exists_dual_eq_one ℂ he
  obtain ⟨s, hs⟩ := atOne_finite i t
  obtain ⟨φ, hφ, h1⟩ := rank_one (LinearMap.ker (LinearMap.applyₗ t ∘ₗ atOne (Y := Y) i)) (fun l v => by
    show atOne i (l.smulRight v) t = 0
    have hl : l.smulRight v = μ.smulRight v * l.smulRight e := by
      ext u
      rw [Module.End.mul_apply, LinearMap.smulRight_apply, LinearMap.smulRight_apply, LinearMap.smulRight_apply, map_smul, hμ,
        smul_eq_mul, mul_one]
    rw [hl, ← atOne_mul, h, map_zero]) s
  rw [← atOne_one i t, ← hs φ 1 h1]
  exact hφ

def off (e : ∀ j, Y j) (S : Finset ι) : Submodule ℂ (⨂[ℂ] j, Y j) :=
  Submodule.span ℂ {t | ∃ y : ∀ j, Y j, (∀ j, j ∉ S → y j = e j) ∧ t = PiTensorProduct.tprod ℂ y}

theorem off_mono (e : ∀ j, Y j) {S S' : Finset ι} (h : S ⊆ S') : off e S ≤ off e S' :=
  Submodule.span_mono fun _ ⟨y, hy, ht⟩ => ⟨y, fun j hj => hy j fun hj' => hj (h hj'), ht⟩

theorem exists_off (e : ∀ j, Y j) {t : ⨂[ℂ] j, Y j} (ht : t ∈ restricted e) : ∃ S, t ∈ off e S := by
  refine Submodule.span_induction (p := fun t _ => ∃ S, t ∈ off e S) ?_ ⟨∅, zero_mem _⟩ ?_ ?_ ht
  · rintro _ ⟨y, hy, rfl⟩
    have h := eventually_cofinite.1 hy
    exact ⟨h.toFinset, Submodule.subset_span ⟨y, fun j hj => by_contra fun hne => hj (h.mem_toFinset.2 hne), rfl⟩⟩
  · rintro x y - - ⟨S, hS⟩ ⟨S', hS'⟩
    exact ⟨S ∪ S', add_mem (off_mono e Finset.subset_union_left hS) (off_mono e Finset.subset_union_right hS')⟩
  · rintro c x - ⟨S, hS⟩
    exact ⟨S, Submodule.smul_mem _ _ hS⟩

theorem off_step (e : ∀ j, Y j) (S : Finset ι) (i : ι) (l : Y i →ₗ[ℂ] ℂ) :
    off e (insert i S) ≤ (off e S).comap (atOne i (l.smulRight (e i))) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨y, hy, rfl⟩
  show atOne i (l.smulRight (e i)) (tprod ℂ y) ∈ off e S
  rw [atOne_tprod, LinearMap.smulRight_apply, MultilinearMap.map_update_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun j hj => ?_, rfl⟩)
  by_cases h : j = i
  · subst h; exact update_self ..
  · rw [update_of_ne h]
    exact hy j fun hj' => (Finset.mem_insert.1 hj').elim h hj

theorem stable_zero (e : ∀ j, Y j) (K : Submodule ℂ (⨂[ℂ] j, Y j)) (hK : ∀ i φ, ∀ t ∈ K, atOne i φ t ∈ K)
    (he : tprod ℂ e ∉ K) (S : Finset ι) : ∀ t ∈ off e S, t ∈ K → t = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro t ht htK
    have hle : off e ∅ ≤ Submodule.span ℂ {PiTensorProduct.tprod ℂ e} := Submodule.span_mono (by
      rintro _ ⟨y, hy, rfl⟩
      exact Set.mem_singleton_iff.2 (congrArg _ (funext fun j => hy j (Finset.notMem_empty j))))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hle ht)
    by_cases hc : c = 0
    · rw [hc, zero_smul]
    · exact absurd ((K.smul_mem_iff hc).1 htK) he
  | insert i S _ ih =>
    intro t ht htK
    have hei : e i ≠ 0 := fun h => he (by rw [MultilinearMap.map_coord_zero _ i h]; exact zero_mem _)
    exact zero_of_rank_one i hei t fun l => ih _ (off_step e S i l ht) (hK i _ t htK)

theorem restricted_stable (e : ∀ j, Y j) (i : ι) (φ : End ℂ (Y i)) : restricted e ≤ (restricted e).comap (atOne i φ) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨y, hy, rfl⟩
  show atOne i φ (tprod ℂ y) ∈ restricted e
  rw [atOne_tprod]
  refine Submodule.subset_span ⟨_, ?_, rfl⟩
  filter_upwards [hy, eventually_cofinite_ne i] with j h1 h2
  rw [update_of_ne h2, h1]
end Multi
open Multi

theorem asBijective : AsBijective := by
  intro hD ι X O Y _ _ _ _ a b e ha hb m hm hmb
  have hE : ∀ y i, IsEquivariant₂ (b i) (a i) (m.toLinearMap y i) := fun y i o v => by
    have h := hmb (update y i v) i o
    rw [update_self, update_idem] at h
    exact h
  have hA : ∀ i (α : FreeAlgebra ℂ (O i)) t,
      lift m (atOne i (FreeAlgebra.lift ℂ (b i) α) t) = FreeAlgebra.lift ℂ (a i) α (lift m t) := by
    intro i α t
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r y =>
      have h := eqv_lift (hE y i) α (y i)
      rw [MultilinearMap.toLinearMap_apply, MultilinearMap.toLinearMap_apply, update_eq_self] at h
      simp only [map_smul, atOne_tprod, lift.tprod, h]
    | add x y hx hy => rw [(atOne i _).map_add, (lift m).map_add, (lift m).map_add, hx, hy, LinearMap.map_add]
  constructor
  · refine (ha.2.2 _ ?_).resolve_left fun h => hm ?_
    · rintro ⟨i, o⟩ _ ⟨t, ht, rfl⟩
      refine ⟨_, restricted_stable e i (FreeAlgebra.lift ℂ (b i) (FreeAlgebra.ι ℂ o)) ht, ?_⟩
      rw [hA, FreeAlgebra.lift_ι_apply]
    · have h1 : m e ∈ (restricted e).map (lift m) :=
        ⟨tprod ℂ e, Submodule.subset_span ⟨e, Eventually.of_forall fun _ => rfl, rfl⟩, lift.tprod e⟩
      rw [h] at h1
      exact (Submodule.mem_bot ℂ).1 h1
  · intro t ht h0
    obtain ⟨S, hS⟩ := exists_off e ht
    refine stable_zero e (LinearMap.ker (lift m)) (fun i φ u hu => ?_) (fun h => hm ?_) S t hS h0
    · obtain ⟨s, hs⟩ := atOne_finite i u
      obtain ⟨α, hα⟩ := hD (O i) (Y i) (b i) (hb i).1 (hb i).2 s φ
      rw [LinearMap.mem_ker, ← hs _ φ hα, hA, LinearMap.mem_ker.1 hu, map_zero]
    · rw [← lift.tprod (φ := m) e]
      exact h

end MainClauses.ArithmeticGeometry.FlathDecomposition
