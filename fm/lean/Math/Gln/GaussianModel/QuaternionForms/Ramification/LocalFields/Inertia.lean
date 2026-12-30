import Gln.GaussianModel.QuaternionForms.Ramification.LocalFields.NormsAndTeichmuller

noncomputable section
namespace QuaternionForms.Local.Fields
open WeilGroup IntermediateField
variable {p : ℕ} [hp : Fact p.Prime] {x y t π : PadicAlgCl p} {f n : ℕ} {v w θ : WeilGroup p} {H J : Subgroup (WeilGroup p)}
  {M : IntermediateField ℚ_[p] (PadicAlgCl p)}

instance action : MulSemiringAction 𝕎 𝕂 := .compHom _ gal
instance (priority := high) smul : SMul 𝕎 𝕂 := action.toSMul

theorem smul_def (w : 𝕎) (x : 𝕂) : w • x = gal w x := rfl
@[simp] theorem norm_act (w : 𝕎) (x : 𝕂) : ‖w • x‖ = ‖x‖ := PadicAbsoluteGaloisGroup.norm_apply _ _
@[simp] theorem dist_act (w : 𝕎) (x y : 𝕂) : ‖w • x - w • y‖ = ‖x - y‖ := by rw [← smul_sub, norm_act]
@[simp] theorem deg_one : deg (1 : 𝕎) = 0 := rfl
@[simp] theorem deg_mul : deg (v * w) = deg v + deg w := rfl
@[simp] theorem deg_inv : deg w⁻¹ = -deg w := rfl
@[simp] theorem deg_pow : deg (w ^ n) = n * deg w := rfl
@[simp] theorem deg_zpow {n : ℤ} : deg (w ^ n) = n * deg w := rfl
theorem mem_inertia : w ∈ 𝕀 ↔ deg w = 0 := .rfl
instance normal_inertia : (𝕀).Normal := MonoidHom.normal_ker _
theorem continuous_gal : Continuous (gal (p := p)) := continuous_fst.comp continuous_subtype_val
theorem isOpen_inertia : IsOpen (𝕀 : Set 𝕎) := (isOpen_discrete {1}).preimage (continuous_snd.comp continuous_subtype_val)

theorem isOpen_stabilizer (x : 𝕂) : IsOpen (MulAction.stabilizer 𝕎 x : Set 𝕎) :=
  (stabilizer_isOpen_of_isIntegral x).preimage continuous_gal

theorem locallyConstant (x : 𝕂) : IsLocallyConstant fun σ : PadicAbsoluteGaloisGroup p => σ x := .iff_isOpen_fiber_apply |>.2 fun σ => by
  convert (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) x).preimage (continuous_const_mul σ⁻¹) using 1
  ext τ; simp [AlgEquiv.symm_apply_eq]

theorem isClosed_apply (x : 𝕂) (P : 𝕂 → Prop) : IsClosed {σ : PadicAbsoluteGaloisGroup p | P (σ x)} := ⟨locallyConstant x {y | ¬P y}⟩

theorem isClosed_forall (P : 𝕂 → 𝕂 → Prop) : IsClosed {σ : PadicAbsoluteGaloisGroup p | ∀ x, P x (σ x)} := by
  rw [Set.ofPred_forall]; exact isClosed_iInter fun x => isClosed_apply x _

theorem finite_conjugates (x : 𝕂) : (Set.range fun σ : PadicAbsoluteGaloisGroup p => σ x).Finite := (locallyConstant x).range_finite

theorem frobenius_near (d : deg w = f) (l : ‖x‖ ≤ 1) : ‖w • x - x ^ p ^ f‖ < 1 := by
  obtain ⟨a, b, e, h⟩ := w.2
  obtain rfl : a = f + b := by have := d.symm.trans e; omega
  exact near_of_pow (f := b) (by simpa) (pow_le l _) (by rw [← pow_mul, ← pow_add]; exact h x l)

theorem inertia_near (m : w ∈ 𝕀) (l : ‖x‖ ≤ 1) : ‖w • x - x‖ < 1 := by simpa using frobenius_near (f := 0) m l
theorem Teich.smul (h : Teich t) (d : deg w = f) : w • t = t ^ p ^ f := (h.map _).eq (h.pow _) (frobenius_near d h.le)
theorem Teich.inertia (h : Teich t) (m : w ∈ 𝕀) : w • t = t := by simpa using h.smul (f := 0) m

theorem exists_inertia {σ : PadicAbsoluteGaloisGroup p} (h : ∀ t, Teich t → σ t = t) : ∃ w ∈ 𝕀, gal w = σ := by
  refine ⟨⟨(σ, 1), 0, 0, rfl, fun x l => ?_⟩, rfl, rfl⟩
  obtain ⟨t, a, b⟩ := exists_teich l
  simpa using near_lt (by rwa [← h t a, ← map_sub, PadicAbsoluteGaloisGroup.norm_apply]) (rev_lt b) (x := σ x)

theorem isCompact_inertia : IsCompact (𝕀 : Set 𝕎) := by
  rw [Subtype.isCompact_iff]
  convert (isClosed_forall fun t y : 𝕂 => Teich t → y = t).isCompact.prod (isCompact_singleton (x := (1 : Multiplicative ℤ))) using 1
  refine subset_antisymm (Set.image_subset_iff.2 fun w m => ⟨fun t h => h.inertia m, m⟩) fun w ⟨a, b⟩ => ?_
  obtain ⟨v, m, e⟩ := exists_inertia a
  exact ⟨v, m, Prod.ext e (Eq.trans m b.symm)⟩

theorem _root_.QuaternionForms.Local.gal_injective : Function.Injective (gal (p := p)) := by
  refine (injective_iff_map_eq_one _).2 fun w e => ?_
  wlog pos : 0 ≤ deg w
  · exact inv_eq_one.1 (this w⁻¹ (by simpa) (by simp; omega))
  obtain ⟨_ | f, d⟩ := Int.eq_ofNat_of_zero_le pos
  · exact Subtype.ext (Prod.ext e d)
  have q := one_lt_q (p := p) f.add_one_pos
  obtain ⟨t, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot 𝕂 (p ^ (f + 1) + 1)
  have := (teich_iff.2 (.inr ⟨_, by rw [Nat.dvd_add_right (dvd_pow_self _ f.succ_ne_zero)]; exact hp.1.not_dvd_one, h.1⟩)).smul d
  exact absurd (h.pow_inj (i := 1) (by omega) (Nat.lt_add_one _) (by simpa [smul_def, e] using this)) q.ne

theorem exists_conj_pow (h : Teich t) : ∃ σ : PadicAbsoluteGaloisGroup p, σ t = t ^ p := by
  have i := Algebra.IsIntegral.isIntegral (R := ℚ_[p]) t
  have c := (spectralValue_le_one_iff (minpoly.monic i)).1 h.le
  let S : AddSubmonoid (𝕂 × 𝕂) := ⟨⟨{z | ‖z.1‖ ≤ 1 ∧ ‖z.1 ^ p - z.2‖ < 1}, fun {x y} a b => ⟨add_le a.1 b.1, near_lt (y := x.1 ^ p + y.1 ^ p)
    (by simpa using (add_pow_le a.1 b.1 1).trans_lt norm_p_lt) (by simpa [add_sub_add_comm] using add_lt a.2 b.2)⟩⟩, by simp [hp.1.ne_zero]⟩
  have m : ((minpoly ℚ_[p] t).aeval t, (minpoly ℚ_[p] t).aeval (t ^ p)) ∈ S := by
    simp only [Polynomial.aeval_eq_sum_range, prod_mk_sum, Algebra.smul_def]
    refine sum_mem fun j _ => ⟨mul_le (by simpa using c j) (pow_le h.le _), ?_⟩
    obtain ⟨n, k⟩ := exists_nat_near (c j)
    dsimp only; rw [mul_pow, pow_right_comm, ← sub_mul]
    exact (mul_le' le_rfl ((h.pow _).pow _).le).trans_lt (near_lt ((PadicAbsoluteGaloisGroup.norm_pow_sub_le (by simpa using c j)
      (IsUltrametricDist.norm_natCast_le_one _ n) _).trans_lt k) (near_lt (fermat n) (rev_lt k)))
  obtain ⟨y, a, b⟩ := exists_root_near (x := t ^ p) ((minpoly.monic i).map (algebraMap _ 𝕂)) zero_le_one (by simpa [hp.1.ne_zero] using m.2)
  obtain ⟨σ, rfl⟩ := minpoly.exists_algEquiv_of_root' i.isAlgebraic (x := y) (by simpa using a)
  exact ⟨σ, (h.map σ).eq (h.pow _) (rev_lt b)⟩

theorem exists_forall_teich {C : Set (PadicAbsoluteGaloisGroup p)} (c : IsClosed C) {k : ℕ} (pos : k ≠ 0) (h : ∀ t, Teich t → ∃ σ ∈ C, σ t = t ^ k) :
    ∃ σ ∈ C, ∀ t, Teich t → σ t = t ^ k := by
  obtain ⟨σ, m, e⟩ := c.isCompact.inter_iInter_nonempty (fun n : {n // ¬p ∣ n} => {σ : PadicAbsoluteGaloisGroup p | ∀ t, t ^ n.1 = 1 → σ t = t ^ k})
    (fun n => isClosed_forall fun t y => _ → y = t ^ k) fun s => by
      have cop : ¬p ∣ ∏ n ∈ s, n.1 := hp.1.prime.not_dvd_finsetProd fun n _ => n.2
      have : NeZero (∏ n ∈ s, n.1) := ⟨fun e => cop (e ▸ dvd_zero _)⟩
      obtain ⟨z, r⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot 𝕂 (∏ n ∈ s, n.1)
      obtain ⟨σ, m, e⟩ := h z (teich_iff.2 (.inr ⟨_, cop, r.1⟩))
      refine ⟨σ, m, Set.mem_iInter₂.2 fun n m t a => ?_⟩
      obtain ⟨j, d⟩ := Finset.dvd_prod_of_mem Subtype.val m
      obtain ⟨i, -, rfl⟩ := r.eq_pow_of_pow_eq_one (ξ := t) (by rw [d, pow_mul, a, one_pow])
      rw [map_pow, e, pow_right_comm]
  refine ⟨σ, m, fun t h => ?_⟩
  obtain rfl | ⟨n, a, b⟩ := teich_iff.1 h
  exacts [by simp [pos], Set.mem_iInter.1 e ⟨n, a⟩ t b]

theorem _root_.QuaternionForms.Local.deg_surjective : Function.Surjective (deg (p := p)) := by
  obtain ⟨σ, -, h⟩ := exists_forall_teich (p := p) isClosed_univ hp.1.ne_zero fun t h => by simpa using exists_conj_pow h
  refine fun n => ⟨⟨(σ, .ofAdd 1), 1, 0, rfl, fun x l => ?_⟩ ^ n, by exact mul_one n⟩
  obtain ⟨t, a, b⟩ := exists_teich l
  simpa using near_lt (x := σ x) (by rwa [← h t a, ← map_sub, PadicAbsoluteGaloisGroup.norm_apply]) ((PadicAbsoluteGaloisGroup.norm_pow_sub_le a.le l p).trans_lt (rev_lt b))

theorem exists_trace (H : Subgroup (PadicAbsoluteGaloisGroup p)) (h : Teich t) (k : ∀ σ ∈ H, σ t = t → σ x = x) : ∃ y ∈ fixedField H, ‖y‖ = ‖x‖ := by
  by_cases z : t = 0
  · exact ⟨x, fun σ => k σ σ.2 (by simp [z]), rfl⟩
  obtain ⟨n, cop, e⟩ := (teich_iff.1 h).resolve_left z
  obtain ⟨S, s⟩ := (((finite_conjugates t).prod (finite_conjugates x)).subset (t := (fun σ : PadicAbsoluteGaloisGroup p => (σ t, σ x)) '' H)
    (Set.image_subset_iff.2 fun σ _ => ⟨⟨σ, rfl⟩, σ, rfl⟩)).exists_finset
  have sum : ∑ i ∈ .range n, (∑ z ∈ S, z.1 ^ i * z.2) / t ^ i = n * x := by
    simp only [Finset.sum_div, mul_div_right_comm, ← div_pow]
    rw [Finset.sum_comm, Finset.sum_eq_single_of_mem (t, x) ((s _).2 ⟨1, H.one_mem, rfl⟩)]
    · simp [z]
    intro y hy ne
    obtain ⟨σ, m, rfl⟩ := (s _).1 hy
    rw [← Finset.sum_mul, geom_sum_eq fun a => ne (Prod.ext (eq_of_div_eq_one a) (k σ m (eq_of_div_eq_one a))), div_pow, ← map_pow, e]; simp
  obtain ⟨i, -, l⟩ := IsUltrametricDist.exists_norm_finsetSum_le (.range n) fun i => (∑ z ∈ S, z.1 ^ i * z.2) / t ^ i
  refine ⟨∑ z ∈ S, z.1 ^ i * z.2, (mem_fixedField_iff _ _).2 fun σ m => ?_, le_antisymm ?_ (by simpa [sum, norm_nat cop, h.norm_eq z] using l)⟩
  · have into : ∀ σ ∈ H, ∀ z ∈ S, σ • z ∈ S := fun σ m z hz => by
      obtain ⟨τ, k, rfl⟩ := (s _).1 hz; exact (s _).2 ⟨σ * τ, H.mul_mem m k, rfl⟩
    rw [map_sum]
    exact Finset.sum_nbij' _ _ (into σ m) (into _ (inv_mem m)) (fun _ _ => inv_smul_smul _ _) (fun _ _ => smul_inv_smul _ _) (by simp)
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun y m => ?_
    obtain ⟨σ, -, rfl⟩ := (s _).1 m; simp [h.norm_eq z]

def fixed (H : Subgroup 𝕎) : IntermediateField ℚ_[p] 𝕂 := fixedField (H.map gal)

def inertiaOf (M : IntermediateField ℚ_[p] 𝕂) : Subgroup 𝕎 := M.fixingSubgroup.comap gal ⊓ 𝕀

theorem mem_fixed : x ∈ fixed H ↔ ∀ w ∈ H, w • x = x := (mem_fixedField_iff _ _).trans Set.forall_mem_image
theorem fixed_anti (l : J ≤ H) : fixed H ≤ fixed J := fun _ m => mem_fixed.2 fun w k => mem_fixed.1 m w (l k)
theorem Teich.mem_fixed (h : Teich t) (l : J ≤ 𝕀) : t ∈ Fields.fixed J := Fields.mem_fixed.2 fun _ m => h.inertia (l m)
theorem mem_inertiaOf : w ∈ inertiaOf M ↔ (∀ x ∈ M, w • x = x) ∧ w ∈ 𝕀 := and_congr_left' (M.mem_fixingSubgroup_iff _)
theorem le_fixed : M ≤ fixed (inertiaOf M) := fun x m => mem_fixed.2 fun _ k => (mem_inertiaOf.1 k).1 x m

theorem smul_mem_fixed (n : w ∈ Subgroup.normalizer (J : Set 𝕎)) (m : x ∈ fixed J) : w • x ∈ fixed J := mem_fixed.2 fun v k => by
  simpa [mul_smul, inv_smul_eq_iff] using mem_fixed.1 m _ ((Subgroup.mem_normalizer_iff''.1 n v).1 k)

theorem isOpen_inertiaOf [FiniteDimensional ℚ_[p] M] : IsOpen (inertiaOf M : Set 𝕎) :=
  (M.fixingSubgroup_isOpen.preimage continuous_gal).inter isOpen_inertia

theorem exists_norm_eq (m : x ∈ fixed (inertiaOf M)) : ∃ y ∈ M, ‖y‖ = ‖x‖ := by
  suffices ∃ t, Teich t ∧ ∀ σ ∈ M.fixingSubgroup, σ t = t → σ x = x by
    obtain ⟨t, a, b⟩ := this; simpa only [InfiniteGalois.fixedField_fixingSubgroup] using exists_trace _ a b
  by_contra! h
  obtain ⟨σ, ⟨a, b⟩, c⟩ := exists_forall_teich ((InfiniteGalois.fixingSubgroup_isClosed M).inter (isClosed_apply x (· ≠ x))) one_ne_zero
    fun t k => (h t k).imp fun σ k => ⟨⟨k.1, k.2.2⟩, by rw [pow_one, k.2.1]⟩
  obtain ⟨w, k, rfl⟩ := exists_inertia (σ := σ) (by simpa using c)
  exact b (mem_fixed.1 m w ⟨a, k⟩)

theorem exists_norm_zpow (m : x ∈ fixed 𝕀) (z : x ≠ 0) : ∃ k : ℤ, ‖x‖ = ‖(p : 𝕂)‖ ^ k := by
  obtain ⟨-, ⟨a, rfl⟩, e⟩ := exists_norm_eq (M := ⊥) (fixed_anti inf_le_right m)
  have e : ‖a‖ = ‖x‖ := (norm_algebraMap' 𝕂 a).symm.trans e
  exact ⟨a.valuation, by rw [← e, Padic.norm_eq_zpow_neg_valuation (by rwa [← norm_pos_iff, e, norm_pos_iff]), norm_p, inv_zpow']⟩

theorem uniformiser_p : Uniformiser (fixed 𝕀) p := ⟨_root_.natCast_mem _ _, norm_p_lt, fun x m l => by
  by_cases z : x = 0
  · simp [z]
  obtain ⟨k, e⟩ := exists_norm_zpow m z
  rw [e, zpow_lt_one_iff_right_of_lt_one₀ norm_p_pos norm_p_lt] at l
  simpa [e] using zpow_le_zpow_right_of_le_one₀ (norm_p_pos (p := p)) norm_p_lt.le (show 1 ≤ k from l)⟩

theorem Teich.mem_bot (e : t ^ p = t) : t ∈ (⊥ : IntermediateField ℚ_[p] 𝕂) := by
  classical
  choose g a b using fun n : ℕ => exists_teich_of_near (x := (n : 𝕂)) one_pos (by simpa using fermat n)
  have ne := FiniteField.X_pow_card_sub_X_ne_zero 𝕂 hp.1.one_lt
  obtain ⟨n, -, rfl⟩ := Finset.surjOn_of_injOn_of_card_le (s := .range p) (t := (.X ^ p - .X : Polynomial 𝕂).roots.toFinset) g
    (fun n _ => by simpa [Polynomial.mem_roots ne, sub_eq_zero] using a n) (fun i hi j hj k => by
      have := near_lt (b i) (k ▸ rev_lt (b j))
      have : ‖((i - j : ℤ) : ℚ_[p])‖ < 1 := by rw [← norm_algebraMap' 𝕂]; push_cast; exact this
      exact ((Nat.modEq_iff_dvd.2 (Padic.norm_intCast_lt_one_iff.1 this)).eq_of_lt_of_lt (by simpa using hj) (by simpa using hi)).symm)
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (by simp [FiniteField.X_pow_card_sub_X_natDegree_eq 𝕂 hp.1.one_lt])))
    (show t ∈ _ by simpa [Polynomial.mem_roots ne, sub_eq_zero])
  exact Teich.mem ⟨1, one_pos, a n⟩ (b n) (_root_.natCast_mem _ _)

theorem _root_.QuaternionForms.Local.denseRange_gal : DenseRange (gal (p := p)) := fun σ => by
  refine (InfiniteGalois.fixingSubgroup_fixedField ⟨(gal (p := p)).range.topologicalClosure, isClosed_closure⟩).le fun x => ?_
  have u : Uniformiser (fixed ⊤) (p : 𝕂) := ⟨_root_.natCast_mem _ _, norm_p_lt, fun x m => uniformiser_p.max x (fixed_anti le_top m)⟩
  have m : x.1 ∈ fixed ⊤ := mem_fixed.2 fun w _ => x.2 ⟨gal w, subset_closure ⟨w, rfl⟩⟩
  obtain ⟨θ, d⟩ := deg_surjective (p := p) 1
  have k (x) (m : x ∈ fixed ⊤) (l : ‖x‖ ≤ 1) : σ x = x := by
    simpa [sub_eq_zero] using u.move_le (σ := σ) (fun t m h => (InfiniteGalois.mem_bot_iff_fixed t).1
      (Teich.mem_bot (by simpa [h.smul (f := 1) d] using mem_fixed.1 m θ trivial)) σ) m l
  obtain l | l := le_total ‖x.1‖ 1
  · exact k _ m l
  · simpa using k _ (inv_mem m) (by simpa using inv_le_one_of_one_le₀ l)

theorem exists_inertia_eq [FiniteDimensional ℚ_[p] M] {σ : PadicAbsoluteGaloisGroup p} (h : ∀ x ∈ M, ‖x‖ ≤ 1 → ‖σ x - x‖ < 1) : ∃ w ∈ 𝕀, ∀ x ∈ M, gal w x = σ x := by
  have : ((𝕀).map gal).Normal := ⟨fun _ ⟨w, m, e⟩ τ => exists_inertia fun t h => by
    have := (h.map τ⁻¹).inertia m; rw [smul_def, e] at this; rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, this]; simp⟩
  have u : Uniformiser (fixed 𝕀 ⊓ M) (p : 𝕂) := ⟨_root_.natCast_mem _ _, norm_p_lt, fun x m => uniformiser_p.max x m.1⟩
  have k (x) (m : x ∈ fixed 𝕀 ⊓ M) (l : ‖x‖ ≤ 1) : σ x = x := by
    simpa [sub_eq_zero] using u.move_le (σ := σ) (fun t m k => (k.map σ).eq k (h t m.2 k.le)) m l
  obtain ⟨-, ⟨w, m, rfl⟩, τ, j, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 <| (InfiniteGalois.fixingSubgroup_fixedField
    ⟨(𝕀).map gal ⊔ M.fixingSubgroup, Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono le_sup_right M.fixingSubgroup_isOpen)⟩).le (x := σ) fun x => by
      have m : x.1 ∈ fixed 𝕀 ⊓ M := ⟨fixedField_le le_sup_left x.2, (InfiniteGalois.fixedField_fixingSubgroup M).le (fixedField_le le_sup_right x.2)⟩
      obtain l | l := le_total ‖x.1‖ 1
      · exact k _ m l
      · simpa using k _ (inv_mem m) (by simpa using inv_le_one_of_one_le₀ l)
  exact ⟨w, m, fun x m => congrArg (gal w) (j ⟨x, m⟩).symm⟩

end QuaternionForms.Local.Fields
