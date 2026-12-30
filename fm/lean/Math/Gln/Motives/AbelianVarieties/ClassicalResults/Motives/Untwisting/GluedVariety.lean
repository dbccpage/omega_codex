import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Hodge
open ShtukaTheory hiding Qbar GalQ
open ShtukaTheory.Abelian ShtukaTheory.Abelian.Twist Matrix Filter Topology ShtukaTheory.Galois TensorProduct
open scoped Matrix.Norms.Elementwise

theorem exists_spanning {K L E δ ι : Type} [Field K] [Field L] [Ring E] [Algebra K E] [Algebra K L] [Fintype δ]
    [DecidableEq δ] [Fintype ι] [DecidableEq ι] [FiniteDimensional K E] [IsSemisimpleRing E] [CharZero K] [IsAlgClosed L]
    (val : E →ₐ[K] Matrix δ δ K) (inj : Function.Injective val) (φ : E →ₐ[K] Matrix ι ι L) {y : ι → L} (hy : y ≠ 0) :
    ∃ (n : ℕ) (_ : NeZero n) (α : E →ₐ[K] Matrix (Fin n) (Fin n) L), Submodule.span L (Set.range α) = ⊤ ∧
      ∃ i q, q *ᵥ y ≠ 0 ∧ ∀ x, Summand (φ x) (α x) i q := by
  have := semisimple_baseChange (L := L) val inj
  obtain ⟨m, n, pos, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed L (L ⊗[K] E)
  let α (k) : E →ₐ[K] Matrix (Fin (n k)) (Fin (n k)) L :=
    (((Pi.evalAlgHom L _ k).comp e.toAlgHom).restrictScalars K).comp Algebra.TensorProduct.includeRight
  obtain ⟨k, -, h⟩ : ∃ k ∈ Finset.univ, extend φ (e.symm (Pi.single k 1)) *ᵥ y ≠ 0 := by
    refine Finset.exists_ne_zero_of_sum_ne_zero ?_
    rwa [← sum_mulVec, ← map_sum, ← map_sum, show ∑ k, Pi.single k 1 = (1 : ∀ k, Matrix (Fin (n k)) (Fin (n k)) L) from
      Finset.univ_sum_single _, map_one, map_one, one_mulVec]
  refine ⟨n k, pos k, α k, eq_top_iff.2 fun z _ => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ x, e x k = z := ⟨e.symm (Pi.single k z), by simp⟩
    induction x with
    | tmul c x =>
      rw [tmul_eq_smul_one_tmul, map_smul]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨x, rfl⟩)
    | add x z a b => rw [map_add]; exact add_mem (a trivial) (b trivial)
  · let Φ := (extend (L := L) φ).comp e.symm.toAlgHom
    obtain ⟨i, q, a, b⟩ := exists_summand (Φ.toLinearMap ∘ₗ .single L (fun k => Matrix (Fin (n k)) (Fin (n k)) L) k)
      (fun x z => (map_mul Φ _ _).symm.trans (congrArg Φ (Pi.single_mul _ _ _).symm)) h
    refine ⟨i, q, a, fun x => ?_⟩
    rw [show φ x = Φ (e (1 ⊗ₜ x)) by simp [Φ]]
    exact b _ _ (fun z => (map_mul Φ _ _).symm.trans (congrArg Φ (Pi.single_mul_right _).symm))
      fun z => (map_mul Φ _ _).symm.trans (congrArg Φ (Pi.single_mul_left _).symm)

variable {ℓ : ℕ} [Fact ℓ.Prime] (V : WeightOne ℓ)

theorem exists_spans (con : V.Connected) {m : ℕ} {β : GalQ → Matrix (Fin m) (Fin m) (PadicAlgCl ℓ)}
    {ϑ : GalQ → PadicAlgCl ℓ} (tw : IsTwistIn V β ϑ) {y : Fin m → PadicAlgCl ℓ} (hy : y ≠ 0) :
    ∃ (n : ℕ) (_ : NeZero n) (β' : GalQ → Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) (i q : _), Spans β' ∧ q *ᵥ y ≠ 0 ∧
      ∀ᶠ σ in 𝓝 1, Summand (β σ) (β' σ) i q := by
  obtain ⟨s, r, tw⟩ := tw
  have := V.semisimple
  let Φ := (Algebra.ofId ℚ_[ℓ] (PadicAlgCl ℓ)).mapMatrix.comp V.E.val
  have one := tw.self_of_nhds.one
  have sm (x : V.E) : Summand (Φ x) (r * Φ x * s) s r := by
    refine .of_commute one ?_
    have := Submodule.eq_top_iff'.1 (span_rep V con _ tw) x
    induction this using Submodule.span_induction with
    | mem x h => obtain ⟨σ, h, rfl⟩ := h; exact Summand.commute h
    | zero => simp
    | add x y _ _ a b => rw [map_add]; exact a.add_left b
    | smul c x _ a => rw [map_smul]; exact a.smul_left c
  let φ : V.E →ₐ[ℚ_[ℓ]] Matrix (Fin m) (Fin m) (PadicAlgCl ℓ) := .ofLinearMap
    { toFun x := r * Φ x * s
      map_add' x y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' c x := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl }
    (show r * Φ 1 * s = 1 by rw [map_one, Matrix.mul_one, one])
    fun x y => show r * Φ (x * y) * s = _ by rw [map_mul]; exact ((sm x).mul (sm y)).eq
  obtain ⟨n, _, α, top, i, q, ne, k⟩ := exists_spanning V.E.val Subtype.val_injective φ hy
  have near : ∀ᶠ σ in 𝓝 1, φ (rep V σ) = ϑ σ • β σ ∧ ϑ σ ≠ 0 := by
    filter_upwards [tw, V.isOpen.mem_nhds (one_mem _)] with σ a b
    have e : φ (rep V σ) = ϑ σ • β σ := a.eq
    refine ⟨e, fun z => hy ?_⟩
    have u : rep V σ * rep V σ⁻¹ = 1 := Subtype.val_injective
      (((isRep_rep V).mul b (inv_mem b)).symm.trans (by rw [mul_inv_cancel]; exact (isRep_rep V).one))
    have := congrArg φ u
    rw [map_mul, e, z, zero_smul, zero_mul, map_one] at this
    rw [← one_mulVec y, ← this, zero_mulVec]
  refine ⟨n, ‹_›, fun σ => (ϑ σ)⁻¹ • α (rep V σ), i, q, fun U hU => ?_, ne, near.mono fun σ h => ?_⟩
  · rw [eq_top_iff, ← top, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have := Submodule.span_subset_span ℚ_[ℓ] (PadicAlgCl ℓ) _ (Submodule.apply_mem_span_image_of_mem_span α.toLinearMap
      (x := a) (by rw [span_rep V con _ (inter_mem hU near)]; trivial))
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨_, ⟨σ, ⟨u, -, z⟩, rfl⟩, rfl⟩
    exact (Submodule.smul_mem_iff _ (inv_ne_zero z)).1 (Submodule.subset_span ⟨σ, u, rfl⟩)
  · have := (k (rep V σ)).smul (ϑ σ)⁻¹
    rwa [h.1, inv_smul_smul₀ h.2] at this

theorem GluedVarietyUntwist.large (u : GluedVarietyUntwist ℓ) {K W : Type} [Field K] [NumberField K] [Algebra K Qbar] [AddCommGroup W] [Module ℚ_[ℓ] W]
    {τ : Representation ℚ_[ℓ] Gal(Qbar/K) W} (t : IsTate τ) {P : GalQ → Prop} (h : ∀ᶠ γ in 𝓝 1, P γ) :
    ∃ F : IntermediateField ℚ Qbar, FiniteDimensional ℚ F ∧ ∀ K' : IntermediateField ℚ Qbar, FiniteDimensional ℚ K' →
      F ≤ K' → ∃ res : Gal(Qbar/K') →* Gal(Qbar/K), (∀ σ a, res σ a = σ a) ∧ IsTate (τ.comp res) ∧
        ∀ (σ : Gal(Qbar/K')) (γ : GalQ), (∀ a, σ a = γ a) → P γ := by
  obtain ⟨F, _, sub⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 h
  let f := IsScalarTower.toAlgHom ℚ K Qbar
  have : FiniteDimensional ℚ f.fieldRange := (AlgEquiv.ofInjectiveField f).toLinearEquiv.finiteDimensional
  refine ⟨F ⊔ f.fieldRange, IntermediateField.finiteDimensional_sup _ _, fun K' _ le => ?_⟩
  have : NumberField K' := {}
  let : Algebra K K' := ((algebraMap K Qbar).codRestrict K' fun a => (sup_le_iff.1 le).2 ⟨a, rfl⟩).toAlgebra
  have : IsScalarTower K K' Qbar := .of_algebraMap_eq fun _ => rfl
  refine ⟨⟨⟨AlgEquiv.restrictScalars K, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, u K K' Qbar W τ _ (fun _ => rfl) t,
    fun σ γ e => @sub γ fun a => (e a).symm.trans (σ.commutes ⟨a, (sup_le_iff.1 le).1 a.2⟩)⟩

theorem GluedVarietyUntwist.u1c (u : GluedVarietyUntwist ℓ) : U1c ℓ := by
  rintro m β ⟨K, _, _, _, A, n, τ, i, t, inj, k⟩
  obtain ⟨F, fin, h⟩ := u.large ⟨A, t⟩ k
  refine ⟨F, fin, fun K' fin' le => ?_⟩
  obtain ⟨res, e, ⟨B, t⟩, k⟩ := h K' fin' le
  exact ⟨B, n, _, i, t, inj, fun σ γ s => k σ γ s (res σ) fun a => (e σ a).trans (s a)⟩

theorem InVariety.of_index {K ι : Type} [Field K] [NumberField K] [Algebra K Qbar] [Fintype ι] [DecidableEq ι]
    {τ : Representation ℚ_[ℓ] Gal(Qbar/K) (ι → ℚ_[ℓ])} (t : IsTate τ) {m : ℕ}
    {β : GalQ → Matrix (Fin m) (Fin m) (PadicAlgCl ℓ)} {i : Matrix ι (Fin m) (PadicAlgCl ℓ)}
    (inj : Function.Injective i.mulVec) (h : ∀ᶠ γ : GalQ in 𝓝 1, ∀ σ : Gal(Qbar/K), (∀ a, σ a = γ a) →
      (LinearMap.toMatrix' (τ σ)).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) * i = i * β γ) : InVariety β := by
  obtain ⟨A, n, τ', e, t, k⟩ := t.exists_fin
  refine ⟨K, inferInstance, inferInstance, inferInstance, A, n, τ',
    (LinearMap.toMatrix' e.toLinearMap).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) * i, t, fun a b z => inj ?_,
    h.mono fun γ h σ s => ?_⟩
  · have := congrArg ((LinearMap.toMatrix' e.symm.toLinearMap).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) *ᵥ ·) z
    simpa [← Matrix.mul_assoc, ← Matrix.map_mul, ← LinearMap.toMatrix'_comp] using this
  · rw [Matrix.mul_assoc, ← h σ s, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul,
      ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp,
      show τ' σ ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ τ σ from LinearMap.ext fun a => (k σ a).symm]

def IsKernel (X : Submodule ℚ_[ℓ] (Fin V.d → ℚ_[ℓ])) : Prop :=
  ∃ F : IntermediateField ℚ Qbar, FiniteDimensional ℚ F ∧ ∀ K : IntermediateField ℚ Qbar, FiniteDimensional ℚ K → F ≤ K →
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ_[ℓ] W) (τ : Representation ℚ_[ℓ] Gal(Qbar/K) W)
      (f : (Fin V.d → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] W), IsTate τ ∧ LinearMap.ker f = X ∧
      ∀ (σ : Gal(Qbar/K)) (γ : GalQ), (∀ a, σ a = γ a) → ∀ a, f (V.E.val (rep V γ) *ᵥ a) = τ σ (f a)

theorem IsKernel.inf {X Y} (a : IsKernel V X) (b : IsKernel V Y) : IsKernel V (X ⊓ Y) := by
  obtain ⟨F, _, a⟩ := a
  obtain ⟨F', _, b⟩ := b
  refine ⟨F ⊔ F', IntermediateField.finiteDimensional_sup _ _, fun K fin le => ?_⟩
  obtain ⟨W, _, _, τ, f, t, rfl, k⟩ := a K fin (sup_le_iff.1 le).1
  obtain ⟨W', _, _, τ', f', t', rfl, k'⟩ := b K fin (sup_le_iff.1 le).2
  exact ⟨W × W', inferInstance, inferInstance, τ.prod τ', f.prod f', t.prod t', LinearMap.ker_prod f f',
    fun σ γ s a => Prod.ext (k σ γ s a) (k' σ γ s a)⟩

variable [Chebotarev]

theorem exists_sees (M : Moduli ℓ) (base : GluedVarietyUntwist ℓ) (un : Untwist ℓ) (con : V.Connected) (gl : V.Glued M)
    {y : Fin V.d → ℚ_[ℓ]} (hy : y ≠ 0) : ∃ X, IsKernel V X ∧ y ∉ X := by
  obtain ⟨g, pos, gl⟩ := gl
  choose x K S B φ le h using gl
  have (n : ℕ) := (h n).finite
  have := V.semisimple
  let G : Gauge := ⟨B, le⟩
  have bs := M.basic pos
  obtain ⟨C, mw⟩ := (M.arithmetic pos).masserWustholz
  obtain ⟨R, hR⟩ := (V.H.isClosed_of_isOpen V.isOpen).isCompact.exists_bound_of_continuousOn
    (E := Matrix (Fin V.d) (Fin V.d) ℚ_[ℓ]) (isRep_rep V).continuous
  let S' (n) := S n ∪ .range (V.p₀ + (M.family g).p₀)
  have out {n p} (m : p ∉ S' n) : p ∉ S n ∧ (M.family g).p₀ ≤ p := by simp [S'] at m; exact ⟨m.1, by omega⟩
  let T (n σ) := PadicInt.Coe.ringHom.mapMatrix ((M.family g).gal σ (x n))
  have fix {n} {σ : GalQ} (m : σ ∈ (K n).fixingSubgroup) : σ ∘ x n = x n := funext fun i => m ⟨_, (h n).mem i⟩
  have hV (n) : IsRep (K n).fixingSubgroup (S' n) _ := (isRep_rep V).mono (K n).fixingSubgroup_isOpen (h n).le
    ((Finset.range_mono (Nat.le_add_right _ _)).trans Finset.subset_union_right)
  have hT (n) : IsRep (K n).fixingSubgroup (S' n) (T n) :=
    { isOpen := (hV n).isOpen
      one := by simp only [T, bs.gal_one (h n).on, map_one]
      mul _ b := by simp only [T, bs.gal_mul (h n).on, fix b, map_mul]
      continuous := ((bs.continuous_gal (h n).on).matrix_map continuous_subtype_val).continuousOn
      unramified hv hp m f := by
        simp only [T, bs.gal_eq_one hv (out hp).2 (h n).on (fun i => (h n).integral i hv (out hp).1) f (fix m), map_one]
      weil hv hp m f :=
        ((M.arithmetic pos).weil hv (out hp).2 (h n).on (fun i => (h n).integral i hv (out hp).1) f (fix m)).2.imp fun P k =>
          ⟨(charpoly_map _ _).trans (by rw [k.1, Polynomial.map_map]; congr 1), k.2⟩ }
  have mB : G.Mod fun n => B n * (ℓ * (C * (B n * B n) ^ C)) + |R| + B n :=
    ((G.mod_self.mul ((G.mod_const _).mul ((G.mod_const _).mul ((G.mod_self.mul G.mod_self).pow C)))).add (G.mod_const _)).add
      G.mod_self
  obtain ⟨n, m, _, β, ϑ, i, q, s, r, ne, tw⟩ := exists_twist (G := G) (L := PadicAlgCl ℓ) (val := V.E.val) Subtype.val_injective
    hV hT (span_rep V con) (fun n v m σ k => (h n).unramified (v.isPrimeOver k.1) (out m).1 k.toAbs)
    (G.mod_self.le fun n => by
      rw [Real.norm_natCast, ← IntermediateField.finrank_eq_fixingSubgroup_index]; exact (h n).degree)
    ((G.mod_self.add (G.mod_const (logSum (.range (V.p₀ + (M.family g).p₀))))).le fun n => by
      rw [Real.norm_of_nonneg (logSum_nonneg _)]
      exact ((le_add_of_nonneg_right (logSum_nonneg _)).trans_eq Finset.sum_union_inter).trans (add_le_add (h n).conductor le_rfl))
    (φ := φ) mB G.small_pow
    (fun n => by
      have one : 1 ≤ B n := G.one_le n
      have nn : 0 ≤ B n * (ℓ * (C * (B n * B n) ^ C)) := by positivity
      have := abs_nonneg R
      refine ⟨inv_pos.2 (pow_pos (G.pos n) _), fun a => ((h n).bounded a).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)),
        fun a => ((h n).faithful a).trans (by gcongr; linarith), (h n).one, (h n).mul, ?_, ?_, fun u ε hε a b => ?_⟩
      · rintro _ ⟨σ, m, rfl⟩
        exact ⟨(hR σ ((h n).le m)).trans (by linarith [le_abs_self R]),
          ((Matrix.norm_le_iff zero_le_one).2 fun a b => ((M.family g).gal σ (x n) a b).2).trans (by linarith)⟩
      · rintro a _ ⟨σ, m, rfl⟩
        exact (h n).conj ⟨σ, (h n).le m⟩ (a * rep V σ) (rep V σ * a) m (by rw [← val_rep]; exact (mul_assoc _ _ _).symm)
      · obtain ⟨k, k0, lk, mw⟩ := mw (K n) (x n) (h n).on (h n).mem
        obtain ⟨w, c, l⟩ := exists_commute_near ((K n).fixingSubgroup : Set GalQ) ((M.family g).gal · (x n)) k0 mw
          (mul_pos (G.pos n) hε) ((h n).commutant u ε a b)
        refine ⟨w, Set.forall_mem_image.2 c, l.trans ?_⟩
        have hp : 0 ≤ height (x n) := height_nonneg (x n)
        have : (k : ℝ) ≤ C * (B n * B n) ^ C := lk.trans (by gcongr; exacts [(h n).degree, (h n).height])
        calc _ = ε * (B n * (ℓ * k)) := by ring
          _ ≤ ε * (B n * (ℓ * (C * (B n * B n) ^ C))) := by gcongr
          _ ≤ _ := by gcongr; linarith)
    (y := algebraMap ℚ_[ℓ] _ ∘ y) fun z => hy (funext fun a => by simpa using congrFun z a)
  have : NumberField (K n) := {}
  obtain ⟨A, τ, t, hτ⟩ := M.algebraic (K n) (x := fun i => ⟨x n i, (h n).mem i⟩) pos
    ((Family.on_map_iff (algebraMap (K n) Qbar)).1 (h n).on)
  obtain ⟨m', _, β', i', q', sp, ne', sub⟩ := exists_spans V con ⟨s, r, tw.mono fun _ k => k.2⟩ ne
  have left := (tw.and sub).mono fun σ k => k.1.1.trans k.2
  have right := (tw.and sub).mono fun σ k => k.1.2.trans (k.2.smul (ϑ σ))
  obtain ⟨K', _, _, _, A', k, τ', c, t', inj, l⟩ := un V m' β' ϑ con
    (.of_index ⟨A, t⟩ (i := i * i')
      (fun a b z => by simpa [left.self_of_nhds.one] using congrArg ((q' * q) *ᵥ ·) z)
      (left.mono fun γ k σ e => by rw [hτ σ γ e, LinearMap.toMatrix'_toLin']; exact k.incl)) sp ⟨_, _, right⟩
  obtain ⟨α, t, z, w, eq, comm⟩ := exists_components (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) (c * (q' * r))
  obtain ⟨a, ha⟩ : ∃ a, w a *ᵥ y ≠ 0 := by
    by_contra! all
    refine ne' (inj ?_)
    rw [mulVec_zero, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, eq, sum_mulVec]
    refine Finset.sum_eq_zero fun a _ => (smul_mulVec _ _ _).trans (smul_eq_zero_of_right _ (funext fun b => ?_))
    exact ((algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).map_mulVec (w a) y b).symm.trans (by simp [all])
  obtain ⟨F, fin, big⟩ := base.large ⟨A', t'⟩ (l.and right)
  refine ⟨LinearMap.ker (w a).mulVecLin, ⟨F, fin, fun K₁ fin₁ le => ?_⟩, ha⟩
  obtain ⟨res, e, t₁, p⟩ := big K₁ fin₁ le
  refine ⟨_, inferInstance, inferInstance, _, _, t₁, rfl, fun σ γ o b => ?_⟩
  obtain ⟨p₁, p₂⟩ := p σ γ o
  have := comm _ (V.E.val (rep V γ)) (by
    rw [← Matrix.mul_assoc, p₁ (res σ) fun a => (e σ a).trans (o a), Matrix.mul_assoc, Matrix.mul_assoc c, p₂.proj]) a
  change w a *ᵥ _ = τ' (res σ) (w a *ᵥ b)
  rw [mulVec_mulVec, ← this, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]

variable {V} in
theorem occurs_of_glued {M : Moduli ℓ} (gl : V.Glued M) (base : GluedVarietyUntwist ℓ) (un : Untwist ℓ) (con : V.Connected) :
    V.Occurs := by
  obtain ⟨X, hX, min⟩ := wellFounded_lt.has_min {X | IsKernel V X} <| by
    have : NeZero V.d := ⟨V.pos.ne'⟩
    exact (exists_sees V M base un con gl one_ne_zero).imp fun _ h => h.1
  obtain rfl : X = ⊥ := eq_bot_iff.2 fun y z => by
    by_contra hy
    obtain ⟨Y, hY, ne⟩ := exists_sees V M base un con gl hy
    exact min _ (IsKernel.inf V hX hY) ⟨inf_le_left (a := X), fun h => ne (h z).2⟩
  obtain ⟨F', _, h⟩ := hX
  obtain ⟨F, _, sub⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (V.isOpen.mem_nhds (one_mem _))
  obtain ⟨K, _, le⟩ : ∃ K : IntermediateField ℚ Qbar, FiniteDimensional ℚ K ∧ F ⊔ F' ≤ K :=
    ⟨_, IntermediateField.finiteDimensional_sup _ _, le_rfl⟩
  have : NumberField K := {}
  obtain ⟨W, _, _, τ, f, t, ker, k⟩ := h K ‹_› (sup_le_iff.1 le).2
  obtain ⟨A, n, τ', e, t, l⟩ := t.exists_fin
  refine ⟨K, inferInstance, this, inferInstance, A, n, τ', e ∘ₗ f, t, e.injective.comp (LinearMap.ker_eq_bot.1 ker),
    fun σ => ?_⟩
  have mem := @sub (σ.restrictScalars ℚ) fun a => σ.commutes ⟨a, (sup_le_iff.1 le).1 a.2⟩
  refine ⟨⟨_, mem⟩, fun _ => rfl, fun a => ?_⟩
  change e (f _) = τ' σ (e (f a))
  rw [← l, ← k σ (σ.restrictScalars ℚ) fun _ => rfl, val_rep V mem]

end AbelianMotives.ClassicalResults₂.Hodge
