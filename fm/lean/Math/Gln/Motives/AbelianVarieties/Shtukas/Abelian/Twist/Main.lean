import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Twist.ExactTwist
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Twist.Motive
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Defs
import Gln.Motives.AbelianVarieties.Weights.Examples.Basic

noncomputable section
namespace ShtukaTheory.Abelian
open Matrix Filter Topology Galois
open scoped Matrix.Norms.Elementwise

variable {ℓ : ℕ} [Fact ℓ.Prime]

namespace Twist
variable (V : WeightOne ℓ)

open Classical in
def rep (σ : GalQ) : V.E := if h : σ ∈ V.H then ⟨V.ρ ⟨σ, h⟩, Algebra.subset_adjoin ⟨_, rfl⟩⟩ else 1

theorem val_rep {σ : GalQ} (h : σ ∈ V.H) : V.E.val (rep V σ) = V.ρ ⟨σ, h⟩ := by simp [rep, h]

theorem isRep_rep : IsRep V.H (.range V.p₀) fun σ => V.E.val (rep V σ) where
  isOpen := V.isOpen
  one := (val_rep V (one_mem _)).trans V.ρ.map_one
  mul a b := by rw [val_rep V a, val_rep V b, val_rep V (mul_mem a b), ← map_mul]; rfl
  continuous := continuousOn_iff_continuous_domRestrict.2 (V.continuous.congr fun σ => (val_rep V σ.2).symm)
  unramified hv hp m f := (val_rep V m).trans (V.unramified hv (by simpa using hp) f).2
  weil hv hp m f := val_rep V m ▸ V.weil hv (by simpa using hp) f

theorem span_rep (c : V.Connected) (U : Set GalQ) (hU : U ∈ 𝓝 1) : Submodule.span ℚ_[ℓ] (rep V '' U) = ⊤ := by
  by_contra ne
  obtain ⟨l, ne, le⟩ := Submodule.exists_le_ker_of_lt_top _ (Ne.lt_top ne)
  obtain ⟨l, rfl⟩ := LinearMap.dualMap_surjective_of_injective (f := V.E.val.toLinearMap) Subtype.val_injective l
  have e (A : Matrix (Fin V.d) (Fin V.d) ℚ_[ℓ]) :
      MvPolynomial.eval (fun i => A i.1 i.2) (∑ x : Fin V.d × Fin V.d, .C (l (single x.1 x.2 1)) * .X x) = l A := by
    simp [apply_eq_sum l A]
  have z (σ) : l (V.ρ σ) = 0 := (e _).symm.trans <| c _ (Subtype.val ⁻¹' interior U)
    (isOpen_interior.preimage continuous_subtype_val) ⟨1, mem_interior_iff_mem_nhds.2 hU⟩
    (fun σ m => by rw [e, ← val_rep V σ.2]; exact le (Submodule.subset_span ⟨σ, interior_subset m, rfl⟩)) σ
  have : V.E.toSubmodule ≤ LinearMap.ker l := by
    rw [Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq, Submodule.span_le]
    rintro _ ⟨σ, rfl⟩
    exact z σ
  exact ne (LinearMap.ext fun a => this a.2)

theorem exists_commute_near {ι α : Type} [Fintype ι] [DecidableEq ι] (s : Set α) (T : α → Matrix ι ι ℤ_[ℓ]) {b : ℕ} (pos : 0 < b)
    (mw : ∀ (j : ℕ) (u : Matrix ι ι ℤ_[ℓ]), (∀ σ ∈ s, ∃ w, T σ * u - u * T σ = ℓ ^ j • w) →
      ∃ w, ∀ σ ∈ s, Commute (T σ) (b • u + ℓ ^ j • w)) {u : Matrix ι ι ℚ_[ℓ]} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ σ ∈ s, ‖PadicInt.Coe.ringHom.mapMatrix (T σ) * u - u * PadicInt.Coe.ringHom.mapMatrix (T σ)‖ ≤ ε) :
    ∃ w, (∀ σ ∈ s, Commute (PadicInt.Coe.ringHom.mapMatrix (T σ)) w) ∧ ‖w - u‖ ≤ ε * (ℓ * b) := by
  set f : Matrix ι ι ℤ_[ℓ] →+* Matrix ι ι ℚ_[ℓ] := PadicInt.Coe.ringHom.mapMatrix
  have inj : Function.Injective f := Matrix.map_injective Subtype.val_injective
  have int (A) (le : ‖A‖ ≤ 1) : ∃ Z, f Z = A := ⟨of fun x y => ⟨A x y, (norm_entry_le_entrywise_sup_norm A).trans le⟩, rfl⟩
  have le (Z) : ‖f Z‖ ≤ 1 := (Matrix.norm_le_iff zero_le_one).2 fun x y => (Z x y).2
  clear_value f
  have lt : (1 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt
  obtain ⟨c, c0, hc⟩ := NormedField.exists_norm_lt ℚ_[ℓ] (r := 1 / (‖u‖ + ε)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at hc
  obtain ⟨j, lo, hi⟩ := exists_nat_pow_near_of_lt_one (mul_pos c0 hε) (by nlinarith [norm_nonneg u])
    (by positivity) (inv_lt_one_of_one_lt₀ lt)
  obtain ⟨Z, hZ⟩ := int (c • u) (by rw [norm_smul]; nlinarith)
  obtain ⟨w, hw⟩ := mw j Z fun σ m => by
    obtain ⟨w, e⟩ := int (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • c • (f (T σ) * u - u * f (T σ))) <| by
      rw [norm_smul, norm_smul, norm_inv, norm_pow, Padic.norm_p, inv_mul_le_one₀ (by positivity)]
      exact le_trans (by gcongr; exact h σ m) hi
    refine ⟨w, inj ?_⟩
    rw [map_nsmul, e, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], Nat.cast_pow, smul_inv_smul₀ (NeZero.ne _)]
    simp [hZ, smul_sub]
  have b0 : (b : ℚ_[ℓ]) ≠ 0 := by simpa using pos.ne'
  refine ⟨(b * c)⁻¹ • f (b • Z + ℓ ^ j • w), fun σ m => ((hw σ m).map f).smul_right _, ?_⟩
  rw [map_add, map_nsmul, map_nsmul, hZ, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], smul_smul, smul_add,
    inv_smul_smul₀ (mul_ne_zero b0 (norm_pos_iff.1 c0)), add_sub_cancel_left, norm_smul, norm_smul, norm_inv, norm_mul,
    Nat.cast_pow, norm_pow, Padic.norm_p, inv_mul_le_iff₀ (by positivity)]
  rw [pow_succ, mul_inv_lt_iff₀ (by positivity)] at lo
  calc _ ≤ ‖c‖ * ε * ℓ * (‖(b : ℚ_[ℓ])‖ * b) := by gcongr; exact (le w).trans (one_le_norm_mul b pos.ne')
    _ = _ := by ring

theorem height_nonneg {ι : Type} [Fintype ι] (x : ι → Qbar) : 0 ≤ height x :=
  add_nonneg zero_le_one <| Finset.sum_nonneg fun i _ => Real.log_nonneg <| by
    unfold NumberField.absMulHeight₁
    split_ifs with h
    · have := IntermediateField.adjoin.finiteDimensional h
      have : NumberField (IntermediateField.adjoin ℚ {x i}) := {}
      exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
    · rfl

variable [Chebotarev]

theorem frequently_frob (p₀ : ℕ) : ∃ᶠ σ : GalQ in 𝓝 1, ∃ p v, IsPrimeOver p v ∧ p₀ ≤ p ∧ IsFrob v p σ := by
  refine frequently_iff.2 fun hU => ?_
  obtain ⟨F, _, le⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hU
  obtain ⟨C, -, k⟩ := exists_frob_coset
  obtain ⟨S, u⟩ := exists_unram F.fixingSubgroup_isOpen
  obtain ⟨σ, ⟨v, w, f⟩, m⟩ := k _ S _ F.fixingSubgroup_isOpen u (le_max_left _ (p₀ : ℝ)) 1
  exact ⟨σ, le (by rwa [inv_one, one_mul] at m), v.p, v.abs, v.isPrimeOver f.1,
    Nat.cast_le.1 (max_le_iff.1 (mem_window.1 w).2.2.1).2, f.toAbs⟩

theorem exists_sees (M : Moduli ℓ) (N : Hodge ℓ) (con : V.Connected) (gl : V.Glued M) {y : Fin V.d → ℚ_[ℓ]} (hy : y ≠ 0) :
    ∃ (n : ℕ) (μ : Matrix (Fin n) (Fin n) ℂ) (ρ : GalQ → Matrix (Fin n) (Fin n) ℚ_[ℓ]) (f : Matrix (Fin n) (Fin V.d) ℚ_[ℓ]),
      N.IsMotive 1 μ ρ ∧ μ * μ = μ ∧ f *ᵥ y ≠ 0 ∧ ∀ᶠ σ in 𝓝 1, ρ σ * f = f * V.E.val (rep V σ) := by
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
  obtain ⟨j⟩ := Weights.Examples.exists_j ℓ
  have : NumberField (K n) := {}
  obtain ⟨A, τ, ⟨t⟩, hτ⟩ := M.algebraic (K n) (x := fun i => ⟨x n i, (h n).mem i⟩) pos
    ((Family.on_map_iff (algebraMap (K n) Qbar)).1 (h n).on)
  obtain ⟨μ, ρ, b, mot, e, hb⟩ := N.variety (K n) t
  obtain ⟨F, _, sub⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (tw.and ((hV n).isOpen.mem_nhds (one_mem _)))
  have le : F.fixingSubgroup ≤ (K n).fixingSubgroup := fun σ m => (sub m).2
  obtain ⟨k, μ₁, ρ₁, c, m₁, e₁, inj, l⟩ := exists_motive N (j := j.comp (algebraMap ℚ_[ℓ] _)) (ϑ := fun σ => j (ϑ σ))
    (β := fun σ => (β σ).map j) (s := s.map j) (r := r.map j)
    ((hV n).mono F.fixingSubgroup_isOpen le le_rfl) ((hT n).mono F.fixingSubgroup_isOpen le le_rfl) frequently_frob mot e b
    (fun σ m => by
      rw [hb ((K n).fixingSubgroupEquiv ⟨σ, le m⟩) σ fun _ => rfl, hτ _ σ fun _ => rfl, LinearMap.toMatrix'_toLin']; rfl)
    (fun σ m => (sub m).1.1.map j) fun σ m => map_smul_eq j (ϑ σ) (β σ) ▸ (sub m).1.2.map j
  obtain ⟨α, t, z, w, eq, comm⟩ := exists_components (j.comp (algebraMap ℚ_[ℓ] _)) (c * r.map j)
  obtain ⟨a, ha⟩ : ∃ a, w a *ᵥ y ≠ 0 := by
    by_contra! all
    refine ne (funext fun a => j.injective ((j.map_mulVec _ _ a).trans ((congrFun (inj _ ?_) a).trans j.map_zero.symm)))
    rw [mulVec_mulVec, eq, sum_mulVec]
    refine Finset.sum_eq_zero fun a _ => (smul_mulVec _ _ _).trans (smul_eq_zero_of_right _ (funext fun b => ?_))
    exact ((j.comp (algebraMap ℚ_[ℓ] _)).map_mulVec (w a) y b).symm.trans (by simp [all])
  exact ⟨k, μ₁, ρ₁, w a, m₁, e₁, ha, l.mono fun σ h => comm _ _ h a⟩

end Twist

open Twist in
theorem WeightOne.Glued.occurs [Chebotarev] {V : WeightOne ℓ} {M : Moduli ℓ} (gl : V.Glued M) (N : Hodge ℓ)
    (con : V.Connected) : V.Occurs := by
  obtain ⟨_, ⟨ι, _, _, μ, ρ, f, m, e, comm, rfl⟩, min⟩ := wellFounded_lt.has_min
    {X : Submodule ℚ_[ℓ] (Fin V.d → ℚ_[ℓ]) | ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (μ : Matrix ι ι ℂ)
      (ρ : GalQ → Matrix ι ι ℚ_[ℓ]) (f : Matrix ι (Fin V.d) ℚ_[ℓ]), N.IsMotive 1 μ ρ ∧ μ * μ = μ ∧
      (∀ᶠ σ in 𝓝 1, ρ σ * f = f * V.E.val (rep V σ)) ∧ LinearMap.ker f.mulVecLin = X} <| by
    have : NeZero V.d := ⟨V.pos.ne'⟩
    obtain ⟨n, μ, ρ, f, m, e, -, c⟩ := exists_sees V M N con gl one_ne_zero
    exact ⟨_, Fin n, inferInstance, inferInstance, μ, ρ, f, m, e, c, rfl⟩
  have inj : Function.Injective f.mulVecLin := (injective_iff_map_eq_zero _).2 fun y z => by
    by_contra hy
    obtain ⟨n, μ', ρ', f', m', e', ne, c⟩ := exists_sees V M N con gl hy
    refine min _ ⟨ι ⊕ Fin n, inferInstance, inferInstance, _, _, fromRows f f', N.sum m m', by simp [fromBlocks_multiply, e, e'],
      (comm.and c).mono fun σ h => by simp [fromBlocks_mul_fromRows, h.1, h.2], rfl⟩
      ⟨fun x h => funext fun a => congrFun h (.inl a), fun h => ne (funext fun a => congrFun (h z) (.inr a))⟩
  obtain ⟨s, hs⟩ := N.riemann m e
  obtain ⟨F, _, sub⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (comm.and (V.isOpen.mem_nhds (one_mem _)))
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := (s : Set Qbar)) fun a _ => Algebra.IsIntegral.isIntegral a
  obtain ⟨K, _, le⟩ : ∃ K : IntermediateField ℚ Qbar, FiniteDimensional ℚ K ∧ F ⊔ .adjoin ℚ s ≤ K :=
    ⟨_, IntermediateField.finiteDimensional_sup _ _, le_rfl⟩
  have : NumberField K := {}
  obtain ⟨A, τ, ⟨t⟩, hτ⟩ := hs K fun a h => ⟨⟨a, (sup_le_iff.1 le).2 (IntermediateField.subset_adjoin _ _ h)⟩, rfl⟩
  let b := (Module.finBasis ℚ_[ℓ] (ι → ℚ_[ℓ])).equivFun
  refine ⟨K, inferInstance, this, inferInstance, A, _, (b.conjRingEquiv : _ →* _).comp τ, b ∘ₗ f.mulVecLin,
    ⟨fun a => t.point (b.symm a), fun _ _ => by rw [map_add, t.point_add], fun P => ?_, ?_, fun σ a => ?_⟩,
    b.injective.comp inj, fun σ => ?_⟩
  · rw [← t.range, b.symm.surjective.exists]
  · obtain ⟨n, c, h⟩ := t.kernel
    exact ⟨n, c.map b, fun a => h _⟩
  · exact (congrArg t.point (b.symm_apply_apply _)).trans (t.galois σ _)
  · obtain ⟨k, mem⟩ := @sub (σ.restrictScalars ℚ) fun a => σ.commutes ⟨a, (sup_le_iff.1 le).1 a.2⟩
    refine ⟨⟨_, mem⟩, fun _ => rfl, fun a => ?_⟩
    change b (f *ᵥ _) = b (τ σ (b.symm (b (f *ᵥ a))))
    rw [b.symm_apply_apply, hτ σ (σ.restrictScalars ℚ) fun _ => rfl, toLin'_apply, mulVec_mulVec, mulVec_mulVec, k, val_rep V mem]

end ShtukaTheory.Abelian
