import Gln.Reciprocity.FontaineMazur.Character.Trace.Defs
import Gln.Reciprocity.FontaineMazur.Character.Trace.Representation

noncomputable section

open Module

namespace FontaineMazurTheory.Character

variable {k G ι : Type} [Field k] [Group G] {H S T : Subgroup G} {τ τ' τ'' : G → k} {g : G} {x : ι → G}

theorem IsTransversal.inv_mul_mem_iff (hx : IsTransversal T S x) {i j : ι} : (x i)⁻¹ * x j ∈ T ↔ i = j :=
  ⟨fun h => (hx.existsUnique _ (hx.mem j)).unique h (by simp), by rintro rfl; simp⟩

theorem exists_isTransversal [T.FiniteIndex] (le : T ≤ S) :
    ∃ (n : ℕ) (x : Fin n → G), IsTransversal T S x := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (S ⧸ T.subgroupOf S)
  refine ⟨n, fun i => (e.symm i).out.1, le, fun i => (e.symm i).out.2, fun g hg => ?_⟩
  refine (existsUnique_congr fun i => ?_).1 (e.symm.bijective.existsUnique (QuotientGroup.mk ⟨g, hg⟩))
  conv_lhs => rw [← QuotientGroup.out_eq' (e.symm i)]
  exact QuotientGroup.eq

theorem IsTransversal.card [Fintype ι] (hx : IsTransversal T S x) : Fintype.card ι * S.index = T.index := by
  rw [← Subgroup.relIndex_mul_index hx.le, ← Nat.card_eq_fintype_card]
  refine congrArg (· * _) (Nat.card_eq_of_bijective (fun i => (QuotientGroup.mk ⟨x i, hx.mem i⟩ : S ⧸ T.subgroupOf S)) ?_)
  refine (Function.bijective_iff_existsUnique _).2 (QuotientGroup.forall_mk.2 fun g => ?_)
  simp only [QuotientGroup.eq]
  exact hx.existsUnique g g.2

theorem IsTransversal.ind_eq [Fintype ι] (hx : IsTransversal H ⊤ x)
    (conj : ∀ h ∈ H, ∀ g, τ (h⁻¹ * g * h) = τ g) (g : G) : ind H τ g = ∑ i, τ ((x i)⁻¹ * g * x i) := by
  rw [← finsum_eq_sum_of_fintype]
  refine (finsum_eq_of_bijective (fun i => (x i : G ⧸ H)) ?_ fun i => ?_).symm
  · refine (Function.bijective_iff_existsUnique _).2 (QuotientGroup.forall_mk.2 fun g => ?_)
    simp only [QuotientGroup.eq]
    exact hx.existsUnique g trivial
  · obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H (x i)
    rw [e, ← conj h h.2]
    simp only [mul_inv_rev, mul_assoc]

theorem ind_conj [H.FiniteIndex] (conj : ∀ h ∈ H, ∀ g, τ (h⁻¹ * g * h) = τ g) (γ g : G) :
    ind H τ (γ⁻¹ * g * γ) = ind H τ g := by
  obtain ⟨n, x, hx⟩ := exists_isTransversal (T := H) le_top
  have hy : IsTransversal H ⊤ (γ * x ·) :=
    ⟨le_top, fun _ => trivial, fun g _ => by simpa [mul_assoc] using hx.existsUnique (γ⁻¹ * g) trivial⟩
  rw [hx.ind_eq conj, hy.ind_eq conj]
  simp only [mul_inv_rev, mul_assoc]

namespace Linear

variable {A : Type} [Ring A] (ρ : H →* A) {a b : G}

open Classical in
def extend (g : G) : A := if h : g ∈ H then ρ ⟨g, h⟩ else 0

theorem extend_of_mem (h : g ∈ H) : extend ρ g = ρ ⟨g, h⟩ := dif_pos h

theorem extend_of_notMem (h : g ∉ H) : extend ρ g = 0 := dif_neg h

@[simp] theorem extend_coe (h : H) : extend ρ h = ρ h := dif_pos h.2

@[simp] theorem extend_one : extend ρ 1 = 1 := (extend_coe ρ 1).trans ρ.map_one

theorem extend_mul (h : a ∈ H ∨ b ∈ H) : extend ρ (a * b) = extend ρ a * extend ρ b := by
  by_cases ha : a ∈ H <;> by_cases hb : b ∈ H
  · rw [extend_of_mem ρ ha, extend_of_mem ρ hb, ← map_mul, ← extend_coe]; rfl
  · rw [extend_of_notMem ρ hb, mul_zero, extend_of_notMem ρ (mt (H.mul_mem_cancel_left ha).1 hb)]
  · rw [extend_of_notMem ρ ha, zero_mul, extend_of_notMem ρ (mt (H.mul_mem_cancel_right hb).1 ha)]
  · tauto

theorem sum_extend_mul [Fintype ι] (hx : IsTransversal H S x) (a : G) (hb : b ∈ S) :
    ∑ j, extend ρ (a * x j) * extend ρ ((x j)⁻¹ * b) = extend ρ (a * b) := by
  obtain ⟨j, hj, only⟩ := hx.existsUnique b hb
  rw [Fintype.sum_eq_single j fun i ne => by rw [extend_of_notMem ρ (mt (only i) ne), mul_zero],
    ← extend_mul ρ (.inr hj)]
  simp [mul_assoc]

def induced [Fintype ι] [DecidableEq ι] (hx : IsTransversal H S x) : S →* Matrix ι ι A where
  toFun g := .of fun i j => extend ρ ((x i)⁻¹ * g * x j)
  map_one' := by
    ext i j
    obtain rfl | ne := eq_or_ne i j
    · simp
    · simp [ne, extend_of_notMem ρ (mt hx.inv_mul_mem_iff.1 ne)]
  map_mul' a b := by
    ext i j
    simpa [Matrix.mul_apply, mul_assoc] using (sum_extend_mul ρ hx ((x i)⁻¹ * a) (mul_mem b.2 (hx.mem j))).symm

variable {n : Type} [Fintype n] [DecidableEq n] [Fintype ι] (ρ : H →* Matrix n n k)

theorem eq_trace_extend (zero : ∀ g ∉ H, τ g = 0) (eq : ∀ h : H, τ h = (ρ h).trace) :
    τ = fun g => (extend ρ g).trace := by
  ext g
  by_cases h : g ∈ H
  · rw [extend_of_mem ρ h, ← eq]
  · simp [extend_of_notMem ρ h, zero g h]

def inducedMatrix [DecidableEq ι] (hx : IsTransversal H S x) : S →* Matrix (ι × n) (ι × n) k :=
  (Matrix.compRingEquiv ι n k).toMonoidHom.comp (induced ρ hx)

theorem trace_inducedMatrix [DecidableEq ι] (hx : IsTransversal H S x) (g : S) :
    (inducedMatrix ρ hx g).trace = ∑ i, (extend ρ ((x i)⁻¹ * g * x i)).trace := Fintype.sum_prod_type _

def coefficients (x : ι → G) : (ι → Matrix n n k) →ₗ[k] G → k where
  toFun B g := ∑ j, (B j * extend ρ ((x j)⁻¹ * g)).trace
  map_add' _ _ := by ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum]

theorem coefficients_apply (B : ι → Matrix n n k) (g : G) :
    coefficients ρ x B g = ∑ j, (B j * extend ρ ((x j)⁻¹ * g)).trace := rfl

theorem translates_le_range (hx : IsTransversal H ⊤ x) :
    translates (fun g => (extend ρ g).trace) ≤ LinearMap.range (coefficients ρ x) :=
  Submodule.span_le.2 (Set.range_subset_iff.2 fun a => ⟨fun j => extend ρ (a * x j), funext fun g => by
    rw [coefficients_apply, ← Matrix.trace_sum, sum_extend_mul ρ hx a (Subgroup.mem_top g)]⟩)

theorem finrank_blocks (hx : IsTransversal H ⊤ x) (r : ℕ) : finrank k (ι → Matrix (Fin r) (Fin r) k) = H.index * r ^ 2 := by
  simp [finrank_pi_fintype, finrank_matrix, ← hx.card, sq]

variable {M : Type} [Monoid M]

def onColumns (ρ : M →* Matrix n n k) : Representation k M (n → k) := Matrix.toLinAlgEquiv'.toMonoidHom.comp ρ

@[simp] theorem character_onColumns (ρ : M →* Matrix n n k) (g : M) : (onColumns ρ).character g = (ρ g).trace :=
  Matrix.trace_toLin'_eq (ρ g)

end Linear

open Linear

theorem isTrace_of_representation {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k H V) (zero : ∀ g ∉ H, τ g = 0) (eq : ∀ h : H, τ h = ρ.character h) : IsTrace H τ :=
  ⟨zero, _, (LinearMap.toMatrixAlgEquiv (finBasis k V)).toMonoidHom.comp ρ,
    fun h => (eq h).trans (LinearMap.trace_eq_matrix_trace k (finBasis k V) _)⟩

theorem Linear.isTrace {n : Type} [Fintype n] [DecidableEq n] (ρ : H →* Matrix n n k)
    (zero : ∀ g ∉ H, τ g = 0) (eq : ∀ h : H, τ h = (ρ h).trace) : IsTrace H τ :=
  isTrace_of_representation (onColumns ρ) zero (by simpa using eq)

theorem Linear.exists_extend (h : IsTrace H τ) :
    ∃ (n : ℕ) (ρ : H →* Matrix (Fin n) (Fin n) k), τ = fun g => (extend ρ g).trace :=
  let ⟨n, ρ, eq⟩ := h.exists_rep
  ⟨n, ρ, eq_trace_extend ρ h.zero eq⟩

theorem isTrace_zero : IsTrace H (0 : G → k) := ⟨fun _ _ => rfl, 0, 1, by simp⟩

theorem isTrace_monoidHom (χ : G →* k) : IsTrace ⊤ ⇑χ :=
  ⟨by simp, 1, (Matrix.scalar (Fin 1)).toMonoidHom.comp (χ.comp (Subgroup.subtype ⊤)), by simp⟩

theorem IsTrace.add (h : IsTrace H τ) (h' : IsTrace H τ') : IsTrace H (τ + τ') := by
  obtain ⟨zero, n, ρ, eq⟩ := h
  obtain ⟨zero', n', ρ', eq'⟩ := h'
  refine isTrace_of_representation ((onColumns ρ).prod (onColumns ρ')) (fun g hg => by simp [zero, zero', hg]) fun g => ?_
  rw [Pi.add_apply, eq, eq', ← character_onColumns, ← character_onColumns]
  exact (LinearMap.trace_prodMap' _ _).symm

theorem IsTrace.mul (h : IsTrace H τ) (h' : IsTrace H τ') : IsTrace H (τ * τ') := by
  obtain ⟨zero, n, ρ, eq⟩ := h
  obtain ⟨-, n', ρ', eq'⟩ := h'
  exact isTrace_of_representation ((onColumns ρ).tprod (onColumns ρ')) (fun g hg => by simp [zero, hg]) fun g => by
    simp [Representation.char_tensor, eq, eq']

theorem IsTrace.dual (h : IsTrace H τ) : IsTrace H fun g => τ g⁻¹ := by
  obtain ⟨zero, n, ρ, eq⟩ := h
  refine isTrace_of_representation (onColumns ρ).dual (fun g hg => zero _ (by simpa)) fun g => ?_
  rw [Representation.char_dual, character_onColumns, ← eq]; rfl

theorem IsTrace.restrict (h : IsTrace S τ) (le : T ≤ S) : IsTrace T (res T τ) :=
  let ⟨n, ρ, eq⟩ := h.exists_rep
  ⟨fun _ => res_of_notMem, n, ρ.comp (Subgroup.inclusion le), fun g => (res_of_mem g.2).trans (eq ⟨g, le g.2⟩)⟩

theorem IsTrace.comp {G' : Type} [Group G'] (h : IsTrace H τ) (f : G' →* G) : IsTrace (H.comap f) (τ ∘ f) :=
  let ⟨n, ρ, eq⟩ := h.exists_rep
  ⟨fun g => h.zero (f g), n, ρ.comp (f.subgroupComap H), fun g => eq ⟨f g, g.2⟩⟩

theorem IsTrace.conj (h : IsTrace H τ) : ∀ γ ∈ H, ∀ g, τ (γ⁻¹ * g * γ) = τ g := fun γ hγ g => by
  obtain ⟨n, ρ, rfl⟩ := exists_extend h
  dsimp only
  rw [extend_mul ρ (.inr hγ), Matrix.trace_mul_comm, ← extend_mul ρ (.inl hγ), mul_inv_cancel_left]

theorem Linear.sum_conj_eq_zero [Fintype ι] (h : IsTrace T τ) (hx : IsTransversal T S x) (hg : g ∉ S) :
    ∑ i, τ ((x i)⁻¹ * g * x i) = 0 :=
  Fintype.sum_eq_zero _ fun i => h.zero _ fun mem =>
    hg ((S.mul_mem_cancel_left (inv_mem (hx.mem i))).1 ((S.mul_mem_cancel_right (hx.mem i)).1 (hx.le mem)))

theorem IsTrace.sum_conj [Fintype ι] (h : IsTrace T τ) (hx : IsTransversal T S x) :
    IsTrace S fun g => ∑ i, τ ((x i)⁻¹ * g * x i) := by
  classical
  obtain ⟨n, ρ, e⟩ := exists_extend h
  exact Linear.isTrace (inducedMatrix ρ hx) (fun g => sum_conj_eq_zero h hx) fun g => by rw [trace_inducedMatrix, e]

theorem IsTrace.induce [H.FiniteIndex] (h : IsTrace H τ) : IsTrace ⊤ (ind H τ) := by
  obtain ⟨n, x, hx⟩ := exists_isTransversal (T := H) le_top
  rw [funext (hx.ind_eq h.conj)]
  exact h.sum_conj hx

theorem IsTrace.finiteDimensional [H.FiniteIndex] (h : IsTrace H τ) : FiniteDimensional k (translates τ) := by
  obtain ⟨m, x, hx⟩ := exists_isTransversal (T := H) le_top
  obtain ⟨n, ρ, rfl⟩ := exists_extend h
  exact Submodule.finiteDimensional_of_le (translates_le_range ρ hx)

theorem IsTrace.exists_rank [H.FiniteIndex] (h : IsTrace H τ) :
    ∃ r : ℕ, τ 1 = r ∧ (r = 0 → τ = 0) ∧ finrank k (translates τ) ≤ H.index * r ^ 2 := by
  obtain ⟨m, x, hx⟩ := exists_isTransversal (T := H) le_top
  obtain ⟨n, ρ, rfl⟩ := exists_extend h
  exact ⟨n, by simp, by rintro rfl; ext; simp, (Submodule.finrank_mono (translates_le_range ρ hx)).trans
    ((LinearMap.finrank_range_le _).trans (finrank_blocks hx n).le)⟩

theorem IsIrreducibleTrace.exists_rank [H.FiniteIndex] (h : IsIrreducibleTrace H τ) :
    ∃ r : ℕ, 0 < r ∧ τ 1 = r ∧ finrank k (translates τ) = H.index * r ^ 2 := by
  obtain ⟨m, x, hx⟩ := exists_isTransversal (T := H) le_top
  obtain ⟨zero, n, pos, ρ, span, eq⟩ := h
  obtain rfl := eq_trace_extend ρ zero eq
  refine ⟨n, pos, by simp, ?_⟩
  have le : LinearMap.range (coefficients ρ x) ≤ translates fun g => (extend ρ g).trace := by
    rw [LinearMap.range_eq_map, Submodule.map_le_iff_le_comap, ← LinearMap.iSup_range_single, iSup_le_iff]
    intro j
    rw [LinearMap.range_eq_map, Submodule.map_le_iff_le_comap, ← span, Submodule.span_le, Set.range_subset_iff]
    refine fun a => Submodule.subset_span ⟨a * (x j)⁻¹, funext fun g => ?_⟩
    rw [coefficients_apply, Fintype.sum_eq_single j fun i ne => by simp [ne]]
    simp [mul_assoc, extend_mul ρ (.inl a.2)]
  rw [(translates_le_range ρ hx).antisymm le, LinearMap.finrank_range_of_inj, finrank_blocks hx]
  refine (injective_iff_map_eq_zero _).2 fun B hB => funext fun j => Matrix.ext_iff_trace_mul_right.2 fun C => ?_
  have : Matrix.traceLinearMap _ k k ∘ₗ LinearMap.mulLeft k (B j) = 0 := LinearMap.ext_on_range span fun a => by
    have := congrFun hB (x j * a)
    rw [coefficients_apply, Fintype.sum_eq_single j fun i ne => by
      rw [← mul_assoc, extend_mul ρ (.inr a.2), extend_of_notMem ρ (mt hx.inv_mul_mem_iff.1 ne)]; simp] at this
    simpa using this
  simpa using LinearMap.congr_fun this C

theorem IsIrreducibleTrace.comp {G' : Type} [Group G'] (h : IsIrreducibleTrace H τ) {f : G' →* G}
    (onto : Function.Surjective f) : IsIrreducibleTrace (H.comap f) (τ ∘ f) := by
  obtain ⟨zero, n, pos, ρ, span, eq⟩ := h
  refine ⟨fun g => zero (f g), n, pos, ρ.comp (f.subgroupComap H), ?_, fun g => eq ⟨f g, g.2⟩⟩
  rwa [MonoidHom.coe_comp, (f.subgroupComap_surjective_of_surjective H onto).range_comp]

theorem IsIrreducibleTrace.conjugate (h : IsIrreducibleTrace H τ) (γ : G) :
    IsIrreducibleTrace (H.comap (MulAut.conj γ).toMonoidHom) fun g => τ (γ * g * γ⁻¹) :=
  h.comp (MulAut.conj γ).surjective

theorem IsTrace.isSummand (h : IsTrace H τ) : IsSummand H τ τ := ⟨h, sub_self τ ▸ isTrace_zero⟩

theorem IsSummand.isTrace (h : IsSummand H τ' τ) : IsTrace H τ := by simpa using h.left.add h.right

theorem IsSummand.trans (h : IsSummand H τ'' τ') (h' : IsSummand H τ' τ) : IsSummand H τ'' τ :=
  ⟨h.left, by simpa using h'.right.add h.right⟩

theorem IsSummand.restrict (h : IsSummand S τ' τ) (le : T ≤ S) : IsSummand T (res T τ') (res T τ) :=
  ⟨h.left.restrict le, by simpa only [res, Set.indicator_sub'] using h.right.restrict le⟩

end FontaineMazurTheory.Character
