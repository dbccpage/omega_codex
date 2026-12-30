import Gln.GaussianModel.Varieties.Jets.VectorFields
import Gln.GaussianModel.Varieties.Jets.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Jets
open RamanujanBound RamanujanBound.Variety Finset Filter

variable (X : Variety Qbar) {S : Blocks} [e : Embedded X S]

local notation "𝔵" => Map.ring (Variety.fst X X)
local notation "𝔶" => Map.ring (Variety.snd X X)

variable {X} in
theorem IsField.mem_pow {i n D} (h : IsField X i n D) (l) (m : ℕ) : ∀ f ∈ affine e l ^ m, D f ∈ affine e l ^ (m - if l = i then 1 else 0) := by
  have one (f) (k : f ∈ affine e l) : D f ∈ affine e l ^ (1 - if l = i then 1 else 0) := by
    split; simp
    rw [Nat.sub_zero, pow_one]
    exact Submodule.span_induction (Set.forall_mem_range.2 fun j => by rw [diff, map_sub, h.snd, h.other l ‹_›, sub_zero]; exact zero_mem _) (by simp)
      (fun _ _ _ _ a b => D.map_add .. ▸ add_mem a b) (fun _ _ k a => (h.mul ..).symm ▸ add_mem (Ideal.mul_mem_left _ _ a) (Ideal.mul_mem_right _ _ k)) k
  induction m with
  | zero => simp
  | succ m ih =>
    refine fun f k => Submodule.mul_induction_on ((pow_succ ..).subst (motive := (f ∈ ·)) k) (fun a x b y => h.mul a b ▸ add_mem ?_ ?_) fun _ _ a b => D.map_add .. ▸ add_mem a b
    · exact SetLike.le_def.1 ((pow_add ..).ge.trans (Ideal.pow_le_pow_right (by omega))) (Ideal.mul_mem_mul x (one b y))
    · exact SetLike.le_def.1 ((pow_succ' ..).ge.trans (Ideal.pow_le_pow_right (by omega))) (Ideal.mul_mem_mul y (ih a x))

theorem deriv_prod {A V : Type} [CommRing A] [Fintype V] [DecidableEq V] {D : A →+ A} (h : ∀ a b, D (a * b) = a * D b + b * D a) (ζ : V → A) (β : V → ℕ) :
    D (∏ v, ζ v ^ β v) = ∑ u, (∏ v, ζ v ^ (β - Pi.single u 1 : V → ℕ) v) * (β u * D (ζ u)) := by
  have this (p : MvPolynomial V ℤ) : D (p.aeval ζ) = ∑ u, (p.pderiv u).aeval ζ * D (ζ u) := by
    induction p using MvPolynomial.induction_on with
    | C n => simp [show D n = 0 from (Derivation.mk' D.toIntLinearMap h).map_intCast n]
    | add _ _ a b => simp [a, b, add_mul, sum_add_distrib]
    | mul_X p v ih => simp [h, ih, add_mul, sum_add_distrib, Pi.single_apply (M := MvPolynomial V ℤ), apply_ite (MvPolynomial.aeval ζ), mul_sum, mul_assoc]
  simpa [MvPolynomial.aeval_monomial, Finsupp.single_eq_pi_single, mul_assoc, mul_left_comm] using this (.monomial (Finsupp.equivFunOnFinite.symm β) 1)

structure Words (N : ℕ) (D : Multi S → FirstVariableOperator X) (ζ : Multi S → (X.prod X).A) : Prop where
  kills (α i) : (D α).Kills (affine e i ^ (α.ord i + 1))
  deg (α) : ∃ d ≤ N • α.ord, ∀ g, ∀ f ∈ (X.prod X).deg g, (D α).hom f ∈ X.deg (g.1 + g.2 + e.unit d)
  mem (α) : ∃ d ≤ N • α.ord, ζ α ∈ (X.prod X).deg (e.unit α.ord, e.unit d)
  dual (α) : ∃ w ∈ nonZeroDivisors X.A, ∀ β : Multi S, ∑ i, α.ord i ≤ ∑ i, β.ord i → ∀ r, (D α).hom (ζ β * r) = if α = β then w * (diagonal X).ring r else 0

theorem exists_words : ∃ N D ζ, Words X N D ζ := by
  choose n m δ ζ field mem deg reg zero using exists_fields X
  obtain ⟨N, le⟩ := Finite.exists_le (n + m)
  let V := Σ i, Fin (S.factor i).d
  let o (α : V → ℕ) := Multi.ord (Sigma.curry α)
  let Z (α : V → ℕ) := ∏ v : V, ζ v.1 v.2 ^ α v
  have o₀ : o 0 = 0 := funext fun _ => sum_const_zero
  have o₁ (α v) : o (α + Pi.single v 1) = o α + Pi.single v.1 1 := funext fun l => by
    obtain ⟨i, r⟩ := v
    obtain rfl | k := eq_or_ne l i
    exacts [by simp [o, V, Multi.ord, Sigma.curry, sum_add_distrib, Pi.single_apply], by simp [o, V, Multi.ord, Sigma.curry, k]]
  have small {α d v c} (l : d ≤ N • o α) (k : c ≤ n v.1 + m v.1) : d + c • Pi.single v.1 1 ≤ N • o (α + Pi.single v 1) := by
    rw [o₁, smul_add]; exact add_le_add l (nsmul_le_nsmul_left zero_le (k.trans (le _)))
  have ex (α) : ∃ D : FirstVariableOperator X, (∀ i, D.Kills (affine e i ^ (o α i + 1))) ∧ (∃ d ≤ N • o α, ∀ g, ∀ f ∈ (X.prod X).deg g, D.hom f ∈ X.deg (g.1 + g.2 + e.unit d)) ∧
      ∃ w ∈ nonZeroDivisors X.A, ∀ β : V → ℕ, ∑ v, α v ≤ ∑ v, β v → ∀ r, D.hom (Z β * r) = if α = β then w * (diagonal X).ring r else 0 := by
    induction α using steps with
    | zero =>
      refine ⟨⟨(diagonal X).ring.toAddMonoidHom, fun a r => (map_mul (diagonal X).ring ..).trans (congrArg (· * _) (pair_snd ..))⟩, fun i r k => ?_,
        ⟨0, zero_le, fun g f k => X.O.mem_of_eq ((diagonal X).map_mem k) (by simp; rfl)⟩, 1, one_mem _, fun β _ r => (map_mul (diagonal X).ring ..).trans ?_⟩
      · exact (Ideal.span_le (I := RingHom.ker (diagonal X).ring)).2 (Set.range_subset_iff.2 fun j => by
          simp only [SetLike.mem_coe, RingHom.mem_ker, diff, map_sub, pair_fst, pair_snd, sub_self]) (Ideal.pow_le_self (by simp) k)
      obtain rfl | k := eq_or_ne 0 β; simp [Z, -Map.pair_ring]
      obtain ⟨v, p⟩ := Function.ne_iff.1 k.symm
      rw [ite_eq_right k, diagonal_diag (Ideal.mem_iSup_of_mem v.1 (Ideal.prod_mem _ (mem_univ v) (Ideal.pow_mem_of_mem _ (mem _ _) _ (pos_iff_ne_zero.2 p)))), zero_mul]
    | succ α v ih =>
      obtain ⟨D, kills, ⟨d, l, hd⟩, w, hw, dual⟩ := ih
      have F := field v.1 v.2
      refine ⟨⟨D.hom.comp (δ v.1 v.2), fun a r => by rw [AddMonoidHom.comp_apply, F.mul, F.snd, mul_zero, add_zero, D.map_mul]; rfl⟩,
        fun i r k => kills i _ (Ideal.pow_le_pow_right (by rw [o₁, Pi.add_apply, Pi.single_apply]; omega) (F.mem_pow i _ r k)),
        ⟨_, small l le_self_add, fun g f k => X.O.mem_of_eq (hd _ _ (F.deg g f k)) (by rw [e.unit_plus, e.unit_times, e.unit_single]; dsimp only; abel)⟩,
        w * (algebraMap Qbar _ (α v + 1) * (diagonal X).ring (δ v.1 v.2 (ζ _ v.2))),
        mul_mem hw (mul_mem ((Nat.cast_add_one_ne_zero _).isUnit.map _).mem_nonZeroDivisors (reg ..)), fun β big r => ?_⟩
      replace big : ∑ v, α v < ∑ v, β v := by simpa [sum_add_distrib] using big
      have term (u) : D.hom (r * (Z (β - Pi.single u 1) * (β u * δ v.1 v.2 (ζ _ u.2)))) =
          if α + Pi.single u 1 = β then w * (algebraMap Qbar _ (α u + 1) * (diagonal X).ring (δ v.1 v.2 (ζ _ u.2))) * (diagonal X).ring r else 0 := by
        by_cases z : β u = 0
        · rw [ite_eq_right (by rintro rfl; simp at z), z, Nat.cast_zero, zero_mul, mul_zero, mul_zero, map_zero]
        obtain ⟨γ, rfl⟩ : ∃ γ, β = γ + Pi.single u 1 := ⟨β - Pi.single u 1, funext fun p => by by_cases k : p = u <;> simp [k]; omega⟩
        rw [add_tsub_cancel_right, mul_left_comm, dual γ (by simpa [sum_add_distrib] using big)]
        obtain rfl | k := eq_or_ne α γ
        exacts [by simp [-Map.pair_ring]; ring, by simp [k]]
      rw [AddMonoidHom.comp_apply, F.mul, map_add, dual β big.le, ite_eq_right (by rintro rfl; exact big.false), zero_add, deriv_prod F.mul, mul_sum, map_sum]
      refine (Fintype.sum_eq_single v fun u k => (term u).trans ?_).trans (term v)
      suffices (diagonal X).ring (δ v.1 v.2 (ζ _ u.2)) = 0 by rw [this]; simp
      obtain ⟨i, r⟩ := v; obtain ⟨l, s⟩ := u
      obtain rfl | n := eq_or_ne l i
      · exact zero _ _ _ (by simpa [eq_comm, V] using k)
      have := F.mem_pow l 1 _ ((pow_one (affine e l)).ge (diag_le_affine e l (mem l s)))
      rw [ite_eq_right n, Nat.sub_zero, pow_one] at this
      exact (Ideal.span_le (I := RingHom.ker (diagonal X).ring)).2 (Set.range_subset_iff.2 fun j => by
        simp only [SetLike.mem_coe, RingHom.mem_ker, diff, map_sub, pair_fst, pair_snd, sub_self]) this
  choose D kills hd dual using ex
  refine ⟨N, fun α => D (Sigma.uncurry α), fun α => Z (Sigma.uncurry α), fun _ => kills _, fun α => hd (Sigma.uncurry α),
    fun α => steps (p := fun α => ∃ d ≤ N • o α, Z α ∈ (X.prod X).deg (e.unit (o α), e.unit d)) ⟨0, zero_le, ?_⟩ (fun α v ⟨d, l, h⟩ => ⟨_, small l le_add_self, ?_⟩) (Sigma.uncurry α),
    fun α => (dual _).imp fun w => .imp_right fun h β l r => (h _ (by simpa only [V, Fintype.sum_sigma] using! l) r).trans
      (if_congr (Equiv.piCurry fun _ _ => ℕ).symm.injective.eq_iff rfl rfl)⟩
  · simp only [o₀, e.unit_nought, Z, Pi.zero_apply, pow_zero, prod_const_one]; exact (X.prod X).one_mem
  · rw [o₁, e.unit_plus, e.unit_plus, e.unit_times, e.unit_single, show Z (α + Pi.single v 1) = Z α * ζ _ v.2 by simp [Z, pow_add, prod_mul_distrib, Pi.single_apply, -mul_ite]]
    exact (X.prod X).mul_mem h (deg v.1 v.2) rfl

omit e in
theorem Size.card_boundedMultiIndices (z : Size S) : #(boundedMultiIndices z.t) = z.rank := by
  rw [← z.sum_orders, card_eq_sum_card_fiberwise (f := Multi.ord) (t := below z.t) fun _ m => by simpa using mem_boundedMultiIndices.1 m]
  exact sum_congr rfl fun s m => congrArg _ (by ext; simp at m; simp +contextual [mem_orders, mem_boundedMultiIndices, m])

variable {X} {N : ℕ} {D : Multi S → FirstVariableOperator X} {ζ : Multi S → (X.prod X).A} {t b : S.ι → ℕ}

include e in
theorem eq_zero_of_minimal {a : X.A} (h : ∀ P : minimalPrimes X.A, a ∈ P.1) : a = 0 :=
  have := reduced X; IsNilpotent.eq_zero (Ideal.sInf_minimalPrimes.le (Ideal.mem_sInf.2 fun P m => h ⟨P, m⟩))

theorem Words.kills_of_mem (W : Words X N D ζ) {α} (m : α ∈ boundedMultiIndices t) (i) : (D α).Kills (affine e i ^ t i) :=
  fun r k => W.kills α i r (Ideal.pow_le_pow_right (mem_boundedMultiIndices.1 m i) k)

def genericJet (D : Multi S → FirstVariableOperator X) (t : S.ι → ℕ) (P : minimalPrimes X.A) (f : (X.prod X).A) (α : boundedMultiIndices t) : P.1.ResidueField := algebraMap X.A _ ((D α).hom f)

theorem Words.span (W : Words X N D ζ) (l : t ≤ b + 1) (P) : Submodule.span P.1.ResidueField (.range fun a : X.deg (e.unit b) => genericJet D t P (𝔵 a)) = ⊤ := by
  classical
  by_contra n
  obtain ⟨φ, nz, ker⟩ := Submodule.exists_le_ker_of_lt_top _ (Ne.lt_top n)
  obtain ⟨β, m, max⟩ := exists_max_image {α | φ (Pi.single α 1) ≠ 0} (fun α => ∑ i, α.1.ord i) (by contrapose! nz; ext α; simpa using filter_eq_empty_iff.1 nz (mem_univ α))
  obtain ⟨d, -, deg⟩ := W.mem β
  obtain ⟨v, rfl⟩ := exists_add_of_le (show β.1.ord ≤ b from fun i => Nat.le_of_lt_succ ((mem_boundedMultiIndices.1 β.2 i).trans_le (l i)))
  have : genericJet D t P (ζ β * 𝔵 (mon e 0 v)) ∈ φ.ker := box_deg_induction ((X.prod X).mul_mem deg ((X.fst X).map_mem (mon_mem e 0 v)) rfl)
    (fun a m y _ => Set.mem_of_eq_of_mem (funext fun α => by rw [genericJet, FirstVariableOperator.map_mul, map_mul]; rfl)
      (φ.ker.smul_mem (algebraMap X.A P.1.ResidueField y) (ker (Submodule.subset_span ⟨⟨a, (e.unit_plus ..).symm ▸ m⟩, rfl⟩))))
    fun _ _ a b => Set.mem_of_eq_of_mem (funext fun α => by rw [genericJet, map_add, map_add]; rfl) (add_mem a b)
  rw [LinearMap.mem_ker, pi_eq_sum_univ' (genericJet D t P _), map_sum, Fintype.sum_eq_single β fun α n => ?_, map_smul, smul_eq_zero_iff_left (mem_filter.1 m).2] at this
  · obtain ⟨w, reg, dual⟩ := W.dual β
    rw [genericJet, dual _ le_rfl, ite_eq_left rfl, pair_fst, Ideal.algebraMap_residueField_eq_zero] at this
    exact (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes P.2).notMem_of_mem_left this (mul_mem reg (mon_regular 0 v))
  · rw [map_smul, smul_eq_zero, or_iff_not_imp_right]
    exact fun k => by rw [genericJet, (W.dual α).choose_spec.2 _ (max α (by simpa)), ite_eq_right (Subtype.coe_ne_coe.2 n), map_zero]

theorem Taylor.apply {χ w T} (h : Taylor e χ t w T) (l : t ≤ b + 1) {D : FirstVariableOperator X} (kills : ∀ i, D.Kills (affine e i ^ t i)) {g f} (m : f ∈ (X.prod X).deg (e.unit b, g)) :
    w * mon e χ.axis b * D.hom f = ∑ α : boundedMultiIndices t, (T α).hom f * D.hom (basic e χ b α) := by
  refine box_deg_induction m (fun a m y _ => ?_) fun _ _ a b => by simp only [map_add, mul_add, add_mul, sum_add_distrib, a, b]
  obtain ⟨N, m⟩ := h.form l m
  generalize hq : 𝔶 (w * mon e χ.axis b) * 𝔵 a - _ = q at m
  let K := ⨆ i, affine e i ^ t i
  obtain ⟨r, k⟩ : 𝔶 (mon e χ.axis 1) ∈ Ideal.radical (Submodule.comap (LinearMap.mulRight _ q) K) :=
    (Ideal.radical_eq_sInf _).ge <| Ideal.mem_sInf.2 fun P ⟨ann, prime⟩ => by
      have z := prime.mem_of_pow_mem _ (ann ((iSup_mono fun i => Ideal.pow_right_mono (diag_le_affine e i) _ : e.thick t ≤ K) m))
      have d (i p) := Ideal.Quotient.eq.2 (prime.le_of_pow_le (fun r h => ann (K.mul_mem_right _ (Ideal.mem_iSup_of_mem i h))) (diff_mem e i p))
      simpa only [← Ideal.Quotient.eq_zero_iff_mem, mon, map_mul, map_prod, map_pow, d, mul_self_eq_zero] using z
  have := (pow_mem (mon_regular χ.axis 1) r).1 (D.hom q) (by rw [← FirstVariableOperator.map_mul, map_pow]; exact FirstVariableOperator.Kills.iSup kills _ k)
  simp only [← hq, map_sub, map_sum, FirstVariableOperator.map_mul, sub_eq_zero] at this
  simp only [FirstVariableOperator.map_mul, mul_left_comm _ y, this, mul_assoc y, ← mul_sum, ← sum_coe_sort (boundedMultiIndices t)]

theorem Words.eq_zero (W : Words X N D ζ) (l : t ≤ b + 1) {E : FirstVariableOperator X} (kills : ∀ i, E.Kills (affine e i ^ t i)) {g f} (m : f ∈ (X.prod X).deg (e.unit b, g))
    (z : ∀ α ∈ boundedMultiIndices t, (D α).hom f = 0) : E.hom f = 0 := eq_zero_of_minimal fun P => by
  choose χ out using fun i => exists_den (Q := P.1) (i := i) (j := 0) fun m =>
    (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes P.2).notMem_of_mem_left (P.1.prod_mem (mem_univ i) (by simpa)) (mon_regular 0 1)
  obtain ⟨C, T⟩ := exists_taylor e χ
  obtain ⟨T, h⟩ := T t
  replace out := P.2.isPrime.mul_notMem (prod_pow_notMem (a := den e χ) out fun i => C + 2 * t i) (mon_notMem out b)
  generalize ∏ i, den e χ i ^ (C + 2 * t i) = w at h out
  let ι := algebraMap X.A P.1.ResidueField
  have sum {g f} (m : f ∈ (X.prod X).deg (e.unit b, g)) : ∑ α : boundedMultiIndices t, ι ((T α).hom f) • genericJet D t P (basic e χ b α) = ι (w * mon e (Charts.axis χ) b) • genericJet D t P f :=
    funext fun α => by simpa only [Finset.sum_apply, map_sum, map_mul] using! congrArg ι (h.apply l (W.kills_of_mem α.2) m).symm
  have ind := linearIndependent_of_top_le_span_of_card_eq_finrank (b := fun α : boundedMultiIndices t => genericJet D t P (basic e χ b α)) ((W.span l P).ge.trans <|
    Submodule.span_le.2 <| Set.range_subset_iff.2 fun a => (Submodule.smul_mem_iff _ (mt Ideal.algebraMap_residueField_eq_zero.1 out)).1 <|
      (Submodule.mem_span_range_iff_exists_fun _).2 ⟨_, sum ((X.fst X).map_mem a.2)⟩) (by simp)
  have zero := Fintype.linearIndependent_iff.1 ind _ ((sum m).trans (smul_eq_zero_of_right _ (funext fun α => by simp [genericJet, z α α.2])))
  exact (P.2.isPrime.mem_or_mem (h.apply l kills m ▸ sum_mem fun α _ => P.1.mul_mem_right _ (Ideal.algebraMap_residueField_eq_zero.1 (zero α)))).resolve_left out

theorem Words.mem_thick (W : Words X N D ζ) : ∀ᶠ a : ℕ in atTop, ∀ z : Size S, ∀ v ≥ a • z.t, ∀ w ≥ a • z.t, ∀ f ∈ (X.prod X).deg (e.unit v, e.unit w),
    (∀ α ∈ boundedMultiIndices z.t, (D α).hom f = 0) → f ∈ e.thick z.t := by
  obtain ⟨c₀, c, terms⟩ := exists_terms X
  obtain ⟨c₁, good⟩ := exists_saturated X
  filter_upwards [eventually_size c₀, eventually_size c₁] with a l₀ l₁ z v lv w lw f m zero
  specialize l₀ ⟨_, _, z.t_pos, le_rfl⟩; specialize l₁ ⟨_, _, z.t_pos, le_rfl⟩
  refine good z.t v w (l₁.trans lv) (l₁.trans lw) f m fun x irr =>
    (Ideal.radical_le_radical_iff (J := Submodule.comap (LinearMap.mulRight _ f) (e.thick z.t))).2 ?_ ((X.snd X).irr_le irr)
  refine Ideal.map_le_of_le_comap ((e.axes v).irr_le.trans (((Ideal.radical_isRadical _).comap _).radical_le_iff.2 (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => ?_))))
  obtain ⟨ι, T, sum⟩ := terms z.t v (l₀.trans lv) (S.axis j)
  have along (r) : (T r).D.along (.id X) f = 0 := by
    have := (T r).D.along_cross (.id X) 1 f
    rwa [cross_id, map_one, one_mul, one_mul, W.eq_zero (le_add_right (le_add_self.trans (l₀.trans lv)))
      (fun i x k => (T r).kills i x (Ideal.pow_le_pow_right ((T r).lt i) k)) m zero] at this
  have := along_sum (.id X) sum m
  simp only [along, map_zero, zero_mul, sum_const_zero, sub_zero, cross_id, Ideal.map_id, ← axes_val, map_pow] at this
  exact ⟨c, this⟩

variable (X)

theorem exists_coefficients : ∃ c : ℕ, ∀ z : Size S, ∃ (D : Fin z.rank → FirstVariableOperator X) (ζ : Fin z.rank → (X.prod X).A),
    (∀ p i, (D p).Kills (affine e i ^ z.t i)) ∧ (∀ p g h, ∀ f ∈ (X.prod X).deg (g, h), (D p).hom f ∈ X.deg (g + h + c • e.unit (z.t - 1))) ∧
    (∀ v w, ∀ f ∈ (X.prod X).deg (c • e.unit z.u + e.unit v, c • e.unit z.u + e.unit w), (∀ p, (D p).hom f = 0) → f ∈ e.thick z.t) ∧
    (∀ p, ζ p ∈ (X.prod X).deg (c • e.unit (z.t - 1), c • e.unit (z.t - 1))) ∧
    ∀ p, ∃ w ∈ nonZeroDivisors X.A, ∀ q ≥ p, ∀ a, (D p).hom (ζ q * (X.fst X).ring a) = if p = q then w * a else 0 := by
  obtain ⟨N, D, ζ, W⟩ := exists_words X
  obtain ⟨c, big, thick⟩ := ((eventually_gt_atTop N).and W.mem_thick).exists
  refine ⟨c, fun z => ?_⟩
  obtain ⟨σ, mono⟩ : ∃ σ : Fin z.rank ≃ boundedMultiIndices z.t, Monotone fun p => ∑ i, (σ p).1.ord i :=
    let τ := (equivFinOfCardEq z.card_boundedMultiIndices).symm
    ⟨(Tuple.sort _).trans τ, Tuple.monotone_sort fun p => ∑ i, (τ p).1.ord i⟩
  have pad (p) {n d} (l : n ≤ c) (k : d ≤ n • (σ p).1.ord) : ∃ x ∈ nonZeroDivisors X.A, x ∈ X.deg (c • e.unit (z.t - 1) - e.unit d) := by
    obtain ⟨v, q⟩ := e.mem_cone.1 (e.sub_mem_cone (k.trans (nsmul_le_nsmul (b := z.t - 1) (fun i => Nat.le_sub_one_of_lt (mem_boundedMultiIndices.1 (σ p).2 i)) zero_le l)))
    exact ⟨_, mon_regular 0 v, e.unit_times .. ▸ q ▸ mon_mem e 0 v⟩
  choose d ld hd using W.deg
  choose m lm hm using W.mem
  choose x rx hx using fun p => pad p big.le (ld _)
  choose y ry hy using fun p => pad p big.le (lm _)
  choose s rs hs using fun p => pad p big.pos (one_smul ..).ge
  refine ⟨fun p => ⟨(AddMonoidHom.mulLeft (x p)).comp (D (σ p)).hom, fun _ _ => (congrArg (x p * ·) (FirstVariableOperator.map_mul ..)).trans (mul_left_comm ..)⟩,
    fun p => ζ (σ p) * (𝔶 (y p) * 𝔵 (s p)), fun p i r k => mul_eq_zero_of_right (x p) (W.kills_of_mem (σ p).2 i r k),
    fun p g h f k => X.mul_mem (hx p) (hd _ _ f k) (by dsimp only; abel), fun v w f k zero => ?_,
    fun p => (X.prod X).mul_mem (hm _) (box_mem (hs p) (hy p)) (Prod.ext (add_sub_cancel ..) (add_sub_cancel ..)), fun p => ?_⟩
  · simp only [← e.unit_times, ← e.unit_plus] at k
    exact thick z _ (le_add_right (nsmul_le_nsmul_right z.le c)) _ (le_add_right (nsmul_le_nsmul_right z.le c)) f k
      (Subtype.forall'.2 (σ.surjective.forall.2 fun p => (rx p).1 _ (zero p)))
  obtain ⟨w, reg, dual⟩ := W.dual (σ p)
  refine ⟨_, mul_mem (mul_mem (rx p) reg) (mul_mem (ry p) (rs p)), fun q l a => ?_⟩
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, mul_assoc, dual _ (mono l), map_mul, pair_fst, pair_snd, Subtype.coe_inj, σ.injective.eq_iff, mul_ite_zero]
  exact ite_congr rfl (by rintro rfl; rfl) fun _ => rfl

end GaussianVarieties.Jets
