import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.DenseGaloisImage
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Ordinary.WeilPolynomialSlopes
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.GaloisLevels
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Size

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Reference
open Filter Matrix Polynomial TensorProduct Speed

variable {ℓ g : ℕ} [Fact ℓ.Prime]

theorem weil_coeff {P : ℤ[X]} {q : ℝ} (m : P.Monic) (h : ∀ z : ℂ, aeval z P = 0 → ‖z‖ ^ 2 = q) (k : ℕ) :
    |(P.coeff k : ℝ)| ≤ √q ^ (P.natDegree - k) * P.natDegree.choose k := by
  simpa using coeff_le_of_roots_le (f := algebraMap ℤ ℂ) (B := √q) k m (IsAlgClosed.splits _) fun z hz =>
    Real.le_sqrt_of_sq_le (h z (mem_aroots.1 hz).2).le

theorem weil_trace {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℚ_[ℓ]} {P : ℤ[X]} {q : ℝ}
    (c : A.charpoly = P.map (Int.castRingHom _)) (h : ∀ z : ℂ, aeval z P = 0 → ‖z‖ ^ 2 = q) :
    ∃ u : ℤ, A.trace = u ∧ |(u : ℝ)| ≤ Fintype.card ι * √q := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, by simp⟩
  refine ⟨-P.coeff (Fintype.card ι - 1), by simp [trace_eq_neg_charpoly_coeff A, c], ?_⟩
  have := weil_coeff (Ordinary.monic_of_charpoly c) h (Fintype.card ι - 1)
  rw [Ordinary.natDegree_of_charpoly c, Nat.sub_sub_self Fintype.card_pos, Nat.choose_symm Fintype.card_pos] at this
  simpa [mul_comm] using this

theorem coe_charpoly {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ_[ℓ]} {P : ℤ[X]}
    (c : A.charpoly = P.map (Int.castRingHom _)) : (A.map PadicInt.Coe.ringHom).charpoly = P.map (Int.castRingHom _) := by
  rw [charpoly_map, c, Polynomial.map_map]; rfl

theorem adjoin_symplectic : Algebra.adjoin ℤ_[ℓ] (symplecticGroup (Fin g) ℤ_[ℓ] : Set (Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ])) = ⊤ := by
  set W := Algebra.adjoin ℤ_[ℓ] (symplecticGroup (Fin g) ℤ_[ℓ] : Set (Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]))
  have j : J (Fin g) ℤ_[ℓ] ∈ W := Algebra.subset_adjoin (SymplecticGroup.J_mem _ _)
  have symm (S : Matrix (Fin g) (Fin g) ℤ_[ℓ]) (h : Sᵀ = S) : fromBlocks S 0 0 0 ∈ W := by
    have : 1 + fromBlocks 0 S 0 0 ∈ W := Algebra.subset_adjoin <| by
      simp [SymplecticGroup.mem_iff, ← fromBlocks_one, fromBlocks_add, J, fromBlocks_transpose, fromBlocks_multiply, h]
    simpa [J, fromBlocks_multiply] using W.mul_mem (W.sub_mem this W.one_mem) j
  have all (S : Matrix (Fin g) (Fin g) ℤ_[ℓ]) : fromBlocks S 0 0 0 ∈ W := by
    induction S using Matrix.induction_on' with
    | h_zero => exact symm 0 rfl
    | h_add S T a b => simpa [fromBlocks_add] using W.add_mem a b
    | h_std_basis i k c =>
      by_cases e : i = k
      · exact symm _ (by simp [e])
      simpa [fromBlocks_multiply, mul_add, e] using
        W.mul_mem (symm (single i i 1) (by simp)) (symm (single i k c + single k i c) (by simp [add_comm]))
  refine eq_top_iff.2 fun A _ => ?_
  simpa [J, fromBlocks_multiply, fromBlocks_add, fromBlocks_toBlocks] using
    W.add_mem (W.add_mem (all A.toBlocks₁₁) (W.mul_mem (all (-A.toBlocks₁₂)) j))
      (W.mul_mem j (W.add_mem (all A.toBlocks₂₁) (W.mul_mem (all (-A.toBlocks₂₂)) j)))

theorem span_symplectic : Submodule.span ℤ_[ℓ] (symplecticGroup (Fin g) ℤ_[ℓ] : Set (Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ])) = ⊤ := by
  rw [← Submonoid.closure_eq (symplecticGroup _ _), ← Algebra.adjoin_eq_span, adjoin_symplectic]; rfl

variable {V : WeightOne ℓ}

variable (g V) in
def both : pairs g V →* V.O ⊗[ℤ_[ℓ]] Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ] where
  toFun k := V.order.rep (fst k) ⊗ₜ mat k
  map_one' := by simp [Algebra.TensorProduct.one_def]
  map_mul' := by simp

theorem exists_symplectic {s} (h : s ∈ symplecticGroup (Fin g) ℤ_[ℓ]) : ∃ γ : pairs g V, sym γ = 1 ∧ mat γ = s :=
  exists_pair V.H.one_mem (by simpa using sim_one.2 h)

theorem span_mat : Submodule.span ℤ_[ℓ] (Set.range (mat : pairs g V → _)) = ⊤ :=
  top_unique (span_symplectic.ge.trans (Submodule.span_mono fun _ h => (exists_symplectic h).imp fun _ h => h.2))

theorem fst_surjective : Function.Surjective (fst : pairs g V → _) := fun h =>
  let ⟨s, _, _, e⟩ := exists_section (g := g) (V := V); ⟨s h, Subtype.ext (e h)⟩

theorem span_fst : Submodule.span ℤ_[ℓ] (Set.range (V.order.rep.comp (fst (g := g)))) = ⊤ := by
  rw [MonoidHom.coe_comp, fst_surjective.range_comp, V.order.span]

theorem span_both : Submodule.span ℤ_[ℓ] (Set.range (both g V)) = ⊤ := by
  set W := Submodule.span ℤ_[ℓ] (Set.range (both g V))
  have k (γ : pairs g V) (A) : V.order.rep (fst γ) ⊗ₜ (mat γ * A) ∈ W := by
    refine (Submodule.span_le (p := W.comap (TensorProduct.mk _ _ _ _ ∘ₗ .mulLeft _ (mat γ)))).2 (fun s h => ?_)
      (span_symplectic.ge (Submodule.mem_top (x := A)))
    obtain ⟨t, e, rfl⟩ := exists_symplectic (V := V) h
    exact Submodule.subset_span ⟨γ * t, congrArg₂ (tmul ℤ_[ℓ])
      (by rw [map_mul fst, show fst t = 1 from Subtype.ext e, mul_one]) (map_mul mat γ t)⟩
  rw [eq_top_iff, ← span_tmul_eq_top, Submodule.span_le]
  rintro _ ⟨x, A, rfl⟩
  refine (Submodule.span_le (p := W.comap ((TensorProduct.mk _ _ _).flip A))).2 ?_ (V.order.span.ge (Submodule.mem_top (x := x)))
  rintro _ ⟨h, rfl⟩
  obtain ⟨γ, rfl⟩ := fst_surjective (g := g) h
  simpa [← mul_assoc, ← map_mul] using k γ (mat γ⁻¹ * A)

theorem isTrace_matrix {ι : Type} [Fintype ι] [DecidableEq ι] : IsTrace (traceLinearMap ι ℤ_[ℓ] ℤ_[ℓ]) :=
  ⟨trace_mul_comm, fun _ h => ext_iff_trace_mul_right.2 fun y => by simpa using h y⟩

theorem isTrace_tensor : IsTrace (trace V g) := by
  refine ⟨fun x y => ?_, fun x h => (matrixEquivTensor (HomologyBasisIndex g) ℤ_[ℓ] V.O).symm.injective ?_⟩
  · induction x using TensorProduct.induction_on with
    | zero => simp
    | add x z a b => simp only [mul_add, add_mul, map_add, a, b]
    | tmul a b =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add x z a b => simp only [mul_add, add_mul, map_add, a, b]
      | tmul c d => simp [V.isTrace.comm a, trace_mul_comm b]
  rw [map_zero]
  refine Matrix.ext fun i j => V.isTrace.nondeg _ fun y => Eq.trans ?_ (h (y ⊗ₜ single j i 1))
  clear h
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z a b => simp only [Matrix.add_apply, add_mul, map_add, a, b]
  | tmul a b => simp [trace_mul_single, Algebra.algebraMap_eq_smul_one, mul_comm]

theorem trace_adjoint (x y : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) : (adjoint ℓ g x * y).trace = (x * adjoint ℓ g y).trace := by
  rw [← trace_transpose]
  simp only [adjoint, LinearMap.coe_mk, AddHom.coe_mk, transpose_mul, transpose_neg, J_transpose, transpose_transpose,
    neg_mul, mul_neg, neg_neg, trace_neg]
  rw [← mul_assoc, trace_mul_comm]
  simp only [mul_assoc]

theorem mul_adjoint (γ : pairs g V) : mat γ * adjoint ℓ g (mat γ) = cyc ℓ (sym γ) • 1 := by
  refine ((Group.isUnit γ).map mat).mul_right_cancel ?_
  have := sim_mat γ
  rw [Sim, mul_assoc] at this
  simp [adjoint, mul_assoc, this, J_squared]

section Weight
variable {I : Index} {O : Type} [Ring O] [Algebra ℤ_[ℓ] O] [Module.Free ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] [Nontrivial O]

def WeightAt (tr : O →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (d : O →ₗ[ℤ_[ℓ]] O) (w C p : ℕ) (F : O) : Prop :=
  F * d F = (p : O) ^ w ∧ ∃ u : ℤ, tr F = u ∧ |(u : ℝ)| ≤ C * √p ^ w

theorem hasWeight_of {R : I → GalRep ℤ_[ℓ] O} {tr} {d : O →ₗ[ℤ_[ℓ]] O} {w C : ℕ} (t : IsTrace tr)
    (adj : ∀ x y, tr (d x * y) = tr (x * d y)) (deg : ∃ C : ℕ, ∀ᶠ i in I.𝒰, (R i).G.index ≤ C)
    (ram : I.Poly fun i => Galois.logSum (R i).S) (fr : ∀ i, ∃ g, (R i).IsFrame 0 g)
    (h : ∀ i (v : AlgebraicPrime), v.p.Prime → v.p ∉ (R i).S → v.frob ∈ (R i).G → WeightAt tr d w C v.p ((R i).ρ v.frob)) :
    HasWeight R tr (fun _ => d) w := by
  refine ⟨⟨t, ‹_›, ‹_›, ‹_›, deg, ⟨0, .of_forall fr⟩, ram, C + w, .of_forall fun i v p _ n m => ?_⟩, .of_forall fun _ => adj,
    C, .of_forall fun i v p _ n m => ?_⟩ <;> obtain ⟨e, u, hu, le⟩ := h i v p n m
  · have one : (1 : ℝ) ≤ v.p := mod_cast p.one_le
    have : |(u : ℝ)| ≤ v.p ^ (C + w) := le.trans <| by
      rw [pow_add]
      gcongr
      exacts [mod_cast (Nat.lt_pow_self p.one_lt).le, Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩]
    exact ⟨1, u, one_ne_zero, by rw [abs_one]; exact_mod_cast Nat.one_le_pow _ _ p.pos, mod_cast this, by simpa using hu⟩
  · exact ⟨e, u, hu, by rwa [Real.rpow_div_two_eq_sqrt _ v.p.cast_nonneg, Real.rpow_natCast]⟩

end Weight

section V
variable [Chebotarev]

theorem trace_involution₂_mul (x y : V.O) : V.tr (V.dag x * y) = V.tr (x * V.dag y) := by
  rw [← V.trace_involution₂, V.dagger_mul₂, V.dagger_dagger₂, V.isTrace.comm]

theorem rep_mul_dag_of_isFrob {v : AlgebraicPrime} {σ : GalQ} (f : v.IsFrob σ) (le : V.p₀ ≤ v.p) (m : σ ∈ V.H) :
    V.rep σ * V.dag (V.rep σ) = v.p ∧ V.dag (V.rep σ) * V.rep σ = v.p := by
  simp [V.involution_rep m, ← V.rep_mul, m, V.rep_one, cyc_frob f (V.lt_p₀.trans_le le).ne', ← Algebra.algebraMap_eq_smul_one]

theorem weightAt_V {v : AlgebraicPrime} (p : v.p.Prime) (le : V.p₀ ≤ v.p) (m : v.frob ∈ V.H) :
    WeightAt V.tr V.dag 1 V.d v.p (V.rep v.frob) := by
  obtain ⟨P, c, -, -, w⟩ := Ordinary.exists_weil V (σ := ⟨_, m⟩) le (AlgebraicPrime.isFrob_frob p)
  obtain ⟨u, e, b⟩ := weil_trace c w
  exact ⟨by simpa using (rep_mul_dag_of_isFrob (AlgebraicPrime.isFrob_frob p) le m).1, u, Subtype.ext (by rw [V.coe_tr, V.ι_rep m, e]; rfl), by simpa using b⟩

variable (V) in
theorem hasWeight_base (I : Index) : HasWeight (fun _ : I => V.base) V.tr (fun _ => V.dag) 1 := by
  refine hasWeight_of V.isTrace trace_involution₂_mul ⟨_, .of_forall fun _ => le_rfl⟩ (.const _) (fun _ => Galois.exists_isFrame _ ?_)
    fun _ v p n m => weightAt_V p (by have := Finset.mem_range.not.1 n; omega) m.1
  refine le_top.trans (V.order.span.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨h, rfl⟩
  exact ⟨h, ⟨h.2, trivial⟩, V.rep_eq h.2⟩

end V

variable {X : Family ℓ g}

namespace Point
variable (A : Point V X)

def Dense (U : Subgroup (pairs g V)) : Prop := image V A.basic A.on ⊔ U = ⊤

variable {A} in
theorem Dense.mono {U U' : Subgroup (pairs g V)} (h : A.Dense U) (le : U ≤ U') : A.Dense U' :=
  top_unique (Eq.ge h |>.trans (sup_le_sup_left le _))

variable {A} in
theorem Dense.exists {U : Subgroup (pairs g V)} [U.Normal] (h : A.Dense U) (γ) : ∃ k ∈ image V A.basic A.on, k⁻¹ * γ ∈ U := by
  obtain ⟨k, m, u, hu, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (Eq.ge h (Subgroup.mem_top γ))
  exact ⟨k, m, by simpa⟩

variable {A} in
theorem Dense.frame {O : Type} [Ring O] [Algebra ℤ_[ℓ] O] [Module.Free ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
    {π : pairs g V →* O} (h : A.Dense (Galois.level π ℓ)) (sp : Submodule.span ℤ_[ℓ] (Set.range π) = ⊤) {R : GalRep ℤ_[ℓ] O}
    (hG : R.G = A.G) (e : ∀ k ∈ image V A.basic A.on, R.ρ (sym k) = π k) : ∃ g, R.IsFrame 0 g := by
  refine Galois.exists_isFrame _ (le_top.trans ((Galois.span_eq_top_of_level π sp h.exists).ge.trans (Submodule.span_mono ?_)))
  rintro _ ⟨k, m, rfl⟩
  exact ⟨sym k, hG.ge ⟨sym_mem k, m.1⟩, e k m⟩

theorem weightAt_T (Ar : X.Arithmetic) {v : AlgebraicPrime} (p : v.p.Prime) (n : v.p ∉ A.S) (m : v.frob ∈ A.G) :
    WeightAt (traceLinearMap _ _ _) (adjoint ℓ g) 1 (g + g) v.p (X.gal v.frob A.x) := by
  have f := AlgebraicPrime.isFrob_frob p
  obtain ⟨-, P, c, w⟩ := Ar.weil (f := 1) (v.isPrimeOver p) (A.large n).1 A.on (A.integral v p n) (by simpa using f.toAbs) m.2
  obtain ⟨u, e, b⟩ := weil_trace (coe_charpoly c) w
  refine ⟨?_, u, Subtype.ext ((AddMonoidHom.map_trace PadicInt.Coe.ringHom _).trans e), by simpa using b⟩
  obtain ⟨k, hk, e⟩ := exists_image A.basic A.on m.1 m.2
  rw [← e, hk.2, mul_adjoint, e, cyc_frob f (A.basic.lt_p₀.trans_le (A.large n).1).ne']
  simp [← Algebra.algebraMap_eq_smul_one]

end Point

variable (g V) in
def firstLevel : Subgroup (pairs g V) :=
  Galois.level (V.order.rep.comp fst) ℓ ⊓ Galois.level mat ℓ

theorem isOpen_level_mat (n : ℕ) : IsOpen (Galois.level (mat : pairs g V →* _) (ℓ ^ n) : Set (pairs g V)) :=
  Subgroup.isOpen_of_mem_nhds _ (g := 1) <| mem_of_superset
    (continuous_mat.tendsto 1 ((basis_mults _).mem_of_mem (i := n) trivial)) fun _ h => by simpa using sub_mem_mults.1 h

theorem isOpen_firstLevel : IsOpen (firstLevel g V : Set (pairs g V)) := by
  simpa [firstLevel] using (Galois.isOpen_level (V.order.rep.comp (fst (g := g))) 1
    fun l => (V.order.continuous l).comp continuous_fst').inter (isOpen_level_mat 1)

instance : (firstLevel g V).Normal := by unfold firstLevel; infer_instance

theorem along_of [Chebotarev] (Ar : X.Arithmetic) (pos : 0 < g) {I : Index} {A : I → Point V X}
    (deg : ∃ C : ℕ, ∀ᶠ i in I.𝒰, (A i).G.index ≤ C) (ram : I.Poly fun i => Galois.logSum (A i).S)
    (h : ∀ i, (A i).Dense (firstLevel g V)) : Along A := by
  have : Nonempty (Fin g) := ⟨⟨0, pos⟩⟩
  have := (matrixEquivTensor (HomologyBasisIndex g) ℤ_[ℓ] V.O).injective.nontrivial
  have a : HasWeight (fun i => (A i).galoisRepOverStabilizer) V.tr (fun _ => V.dag) 1 := hasWeight_of V.isTrace trace_involution₂_mul deg ram
    (fun i => ((h i).mono inf_le_left).frame span_fst rfl fun k _ => V.rep_eq (sym_mem k))
    fun i v p n m => weightAt_V p ((A i).large n).2.2 m.1
  have b : HasWeight (fun i => (A i).tateModuleGaloisRep) _ (fun _ => adjoint ℓ g) 1 := hasWeight_of isTrace_matrix trace_adjoint deg ram
    (fun i => ((h i).mono inf_le_right).frame span_mat rfl fun k m => m.2) fun i v => (A i).weightAt_T Ar
  have c : HasWeight (fun i => (A i).rep) (trace V g) (fun _ => dagger V g) 2 := by
    refine hasWeight_of (C := V.d * (g + g)) isTrace_tensor (fun x y => ?_) deg ram
      (fun i => ((h i).mono ?_).frame span_both rfl fun k m => congrArg₂ (tmul ℤ_[ℓ]) (V.rep_eq (sym_mem k)) m.2) fun i v p n m => ?_
    · induction x using TensorProduct.induction_on with
      | zero => simp
      | add x z a b => simp only [add_mul, map_add, a, b]
      | tmul a b =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add x z a b => simp only [mul_add, map_add, a, b]
        | tmul c d => simp [trace_involution₂_mul, trace_adjoint]
    · rintro k ⟨⟨x, hx⟩, y, hy⟩
      refine ⟨1 ⊗ₜ y + x ⊗ₜ mat k, ?_⟩
      rw [smul_add, ← tmul_smul, smul_tmul', ← add_assoc, Algebra.TensorProduct.one_def, ← tmul_add, ← hy, ← add_tmul, ← hx]
      rfl
    obtain ⟨e, u, hu, le⟩ := weightAt_V p ((A i).large n).2.2 m.1
    obtain ⟨e', u', hu', le'⟩ := (A i).weightAt_T Ar p n m
    refine ⟨?_, u * u', (congrArg₂ (· * ·) hu hu').trans (by simp), ?_⟩
    · change V.rep v.frob ⊗ₜ X.gal v.frob (A i).x * dagger V g (V.rep v.frob ⊗ₜ X.gal v.frob (A i).x) = _
      rw [dagger_tmul, Algebra.TensorProduct.tmul_mul_tmul, e, e', pow_two]
      nth_rw 1 [Algebra.TensorProduct.natCast_def]
      rw [Algebra.TensorProduct.natCast_def']
      simp
    · push_cast at le' ⊢
      exact (abs_mul _ _).trans_le ((mul_le_mul le le' (abs_nonneg _) (by positivity)).trans_eq (by ring))
  exact ⟨hasWeight_base V I, a, b, c, ⟨_, _, _, _, _, c.small, a, b, fun _ _ => rfl⟩, .of_forall fun _ _ m => ⟨m, m, rfl⟩⟩

end ShtukaTheory.Abelian.Reference
