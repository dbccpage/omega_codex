import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.CartierCurves
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Embeddings
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Reduction.Main

noncomputable section
namespace SteinbergForms.Abelian
open NumberField Function Module Matrix
open scoped Classical
set_option linter.unusedSectionVars false

variable {V ι κ M : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype κ] [Field M] [NumberField M] [IsCMField M] {p : ℕ}
  {Λ Λ' : Submodule ℤ V} {P : QPlace}

theorem Formal.mk_mem_tame {a : V} : Λ.mkQ a ∈ tame Λ p ↔ ∃ k : ℕ, k.Coprime p ∧ k • a ∈ Λ :=
  exists_congr fun k => and_congr_right' (by rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero])

theorem Formal.exists_common {W : Type} [AddCommGroup W] {L : Submodule ℤ W} (g : L.FG) (f : W →+ V) (S : ℕ → Prop) (one : S 1)
    (mul : ∀ k l, S k → S l → S (k * l)) (h : ∀ a ∈ L, ∃ k, S k ∧ k • f a ∈ Λ) : ∃ k, S k ∧ ∀ a ∈ L, k • f a ∈ Λ := by
  obtain ⟨s, rfl⟩ := g
  choose! k a b using h
  refine ⟨s.prod k, Finset.prod_induction _ _ mul one fun x m => a x (Submodule.subset_span m), fun x m => ?_⟩
  refine (Submodule.span_le (p := Λ.comap (s.prod k • f).toIntLinearMap)).2 (fun x m => ?_) m
  show s.prod k • f x ∈ Λ
  rw [← Finset.mul_prod_erase s k m, mul_nsmul]; exact nsmul_mem (b x (Submodule.subset_span m)) _

variable (Λ) in
theorem Formal.exists_nsmul_mem [Λ.IsLattice ℚ] (a : V) : ∃ k : ℕ, 0 < k ∧ k • a ∈ Λ := by
  obtain ⟨⟨k, z⟩, m⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) ℚ (Λ : Set V) a (by simp [Submodule.IsLattice.span_eq_top])
  have z := nonZeroDivisors.ne_zero z
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg <;> exact ⟨k, by omega, by simpa using m⟩

namespace Torus.Power
variable {A : Torus V ι} (α : A.Power κ M) {b : κ → V}

def idx (i : ι) (k : κ) : ι := (α.existsUnique i k).exists.choose

@[simp] theorem type_idx (i k) : α.type (α.idx i k) = α.type i := (α.existsUnique i k).exists.choose_spec.1
@[simp] theorem col_idx (i k) : α.col (α.idx i k) = k := (α.existsUnique i k).exists.choose_spec.2

theorem idx_eq_iff {i j k} : α.idx i k = j ↔ α.type j = α.type i ∧ α.col j = k :=
  ⟨by rintro rfl; simp, (α.existsUnique i k).unique (by simp)⟩

@[simp] theorem idx_col (i) : α.idx i (α.col i) = i := by simp [idx_eq_iff]
@[simp] theorem idx_idx (i k l) : α.idx (α.idx i k) l = α.idx i l := by simp [idx_eq_iff]
theorem index_eq_iff {i j} : i = j ↔ α.type j = α.type i ∧ α.col j = α.col i := by rw [← idx_eq_iff, idx_col]

theorem sum_idx {N : Type*} [AddCommMonoid N] (i) (f : ι → N) : ∑ k, f (α.idx i k) = ∑ j, if α.type j = α.type i then f j else 0 :=
  Fintype.sum_of_injective (α.idx i) (LeftInverse.injective (α.col_idx i)) _ _ (fun j h => ite_eq_right fun e => h ⟨_, α.idx_eq_iff.2 ⟨e, rfl⟩⟩) (by simp)

include α in
theorem nonempty : Nonempty ι := by
  by_contra! h
  simpa using α.conj_mem (Classical.arbitrary _)

theorem eq_zero_of_emb {w : ι → ℂ} (h : ∀ a, w ⬝ᵥ A.emb a = 0) : w = 0 :=
  dotProduct_eq_zero _ fun z => congr($(LinearMap.ext_on_range (f := dotProductBilin ℝ ℝ w) (g := 0) A.span_eq h) z)

theorem period_ne_zero (i) : α.period (α.type i) ≠ 0 := fun z => by
  simpa using eq_zero_of_emb (A := A) (w := Pi.single i 1) (by simp [α.emb_eq, z])

@[simp] theorem coord_act (x a i) : α.coord (α.act x a) i = α.type i x * α.coord a i :=
  toC.injective (mul_left_cancel₀ (α.period_ne_zero i) (by rw [← emb_eq, α.emb_act, α.emb_eq, map_mul, mul_left_comm]))

def base (b : κ → V) : Matrix ι ι Qbar := .of fun i j => if α.type j = α.type i then α.coord (b (α.col j)) i else 0

theorem sum_base {N : Type*} [AddCommMonoid N] [Module Qbar N] (b i) (f : ι → N) : ∑ j, α.base b i j • f j = ∑ k, α.coord (b k) i • f (α.idx i k) := by
  simpa [base, ite_smul] using (α.sum_idx i fun j => α.coord (b (α.col j)) i • f j).symm

theorem base_mulVec (b z i) : (α.base b *ᵥ z) i = ∑ k, α.coord (b k) i * z (α.idx i k) := α.sum_base b i z

theorem base_act (x) : α.base (fun k => α.act x (b k)) = diagonal (α.type · x) * α.base b := by ext; simp [base]

@[simps!] def combine (b : κ → V) : (κ → M) →+ V := .mk' (fun x => ∑ k, α.act (x k) (b k)) (by simp [Finset.sum_add_distrib])

theorem combine_single (k x) : α.combine b (Pi.single k x) = α.act x (b k) := (Fintype.sum_eq_single k (by simp +contextual)).trans (by simp)
theorem combine_smul (y : M) (x) : α.combine b (y • x) = α.act y (α.combine b x) := by simp

theorem coord_combine (b x) : α.coord (α.combine b x) = α.base b *ᵥ fun j => α.type j (x (α.col j)) := by ext; simp [base_mulVec, mul_comm]

theorem isUnit_base (h : Surjective (α.combine b)) : IsUnit (α.base b) := by
  refine (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => ?_)
  obtain ⟨w, n, e⟩ := exists_vecMul_eq_zero_iff.2 z
  refine n (funext fun i => ?_)
  simpa [α.period_ne_zero] using congrFun (eq_zero_of_emb (A := A) (w := fun i => toC (w i) / α.period (α.type i)) fun a => by
    have : w ⬝ᵥ α.coord a = 0 := by obtain ⟨x, rfl⟩ := h a; rw [coord_combine, dotProduct_mulVec, e, zero_dotProduct]
    simpa [dotProduct, α.emb_eq, ← mul_assoc, α.period_ne_zero] using congrArg toC this) i

theorem combine_injective (h : Surjective (α.combine b)) : Injective (α.combine b) := fun x y e => funext fun k => by
  obtain ⟨i⟩ := α.nonempty
  have := congrArg α.coord e
  rw [coord_combine, coord_combine] at this
  exact (α.type i).injective (by simpa using congrFun (mulVec_injective_of_isUnit (α.isUnit_base h) this) (α.idx i k))

@[simps mat] def hom (h : Surjective (α.combine b)) (a : κ → V) : A.Hom A where
  map := ((α.combine a).comp (AddEquiv.ofBijective _ ⟨α.combine_injective h, h⟩).symm.toAddMonoidHom).toRatLinearMap
  mat := α.base a * (α.base b)⁻¹
  emb_map := (AddEquiv.ofBijective _ ⟨α.combine_injective h, h⟩).surjective.forall.2 fun x => by
    have e b : A.emb (α.combine b x) = (α.base b).map toC *ᵥ fun j => α.period (α.type j) * toC (α.type j (x (α.col j))) := by
      ext i
      simp only [α.emb_eq, coord_combine, mulVec, dotProduct, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases t : α.type j = α.type i <;> simp [base, t, mul_left_comm]
    refine (congrArg (fun x => A.emb (α.combine a x)) (AddEquiv.symm_apply_apply ..)).trans ?_
    show _ = _ *ᵥ A.emb (α.combine b x)
    rw [e, e, mulVec_mulVec, ← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ ((α.isUnit_base h).map detMonoidHom)]

theorem hom_combine (h : Surjective (α.combine b)) (a x) : (α.hom h a).map (α.combine b x) = α.combine a x :=
  congrArg (α.combine a) ((AddEquiv.ofBijective _ ⟨α.combine_injective h, h⟩).symm_apply_apply x)

theorem hom_commute (h : Surjective (α.combine b)) (a x) : Commute (α.act x) (α.hom h a).map :=
  LinearMap.ext (h.forall.2 fun y => by simp only [Module.End.mul_apply, hom_combine, ← combine_smul])

theorem exists_basis : ∃ b : κ → V, ∀ a, ∃ x : κ → M, ∑ k, α.act (x k) (b k) = a := by
  let : Module M V := .compHom V α.act
  have := A.finite
  have : FiniteDimensional M V := .right ℚ M V
  let c (σ : M →+* Qbar) := σ.comp (IsCMField.complexConj M : M →+* M)
  have cc : Involutive c := fun σ => by ext; simp [c]
  have e := Nat.card_congr (Equiv.sumCompl (· ∈ Set.range α.type))
  rw [Nat.card_sum, Nat.card_congr (cc.toPerm.subtypeEquiv (q := (· ∈ Set.range α.type)) fun σ => (α.conj_mem σ).symm),
    Nat.card_eq_fintype_card (α := M →+* Qbar), Embeddings.card] at e
  have f := Nat.card_eq_of_bijective (fun i => (Set.rangeFactorization α.type i, α.col i))
    ⟨fun i j h => α.index_eq_iff.2 (by simpa using h.symm), by rintro ⟨⟨_, i, rfl⟩, k⟩; exact ⟨α.idx i k, by simp [Set.rangeFactorization]⟩⟩
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := κ)] at f
  have r : finrank M V = Fintype.card κ := Nat.eq_of_mul_eq_mul_left (finrank_pos (R := ℚ) (M := M)) (by
    rw [finrank_mul_finrank, A.finrank_eq, f, ← e, ← mul_assoc, two_mul])
  let b := (finBasisOfFinrankEq M V r).reindex (Fintype.equivFin κ).symm
  exact ⟨b, fun a => ⟨_, b.sum_repr a⟩⟩

variable [Λ.IsLattice ℚ] [Λ'.IsLattice ℚ]

variable (Λ) in
theorem eventually_frame (h : ∀ a, ∃ x : κ → M, ∑ k, α.act (x k) (b k) = a) : ∃ N, ∀ p ≥ N, p.Prime → α.Frame Λ p b := by
  let f : (κ → 𝓞 M) →+ V := (α.combine b).comp ((algebraMap (𝓞 M) M).toAddMonoidHom.compLeft κ)
  have r {x} : α.combine b x ∈ LinearMap.range f.toIntLinearMap ↔ ∀ k, IsIntegral ℤ (x k) :=
    ⟨fun ⟨y, e⟩ k => α.combine_injective h e ▸ (y k).2, fun i => ⟨fun k => ⟨_, i k⟩, rfl⟩⟩
  obtain ⟨k, pk, hk⟩ := Formal.exists_common Module.Finite.fg_top f (0 < ·) one_pos (@Nat.mul_pos) fun a _ => Formal.exists_nsmul_mem Λ _
  obtain ⟨l, pl, hl⟩ := Formal.exists_common (Λ := LinearMap.range f.toIntLinearMap) (Submodule.IsLattice.fg (A := ℚ) (M := Λ)) (.id V) (0 < ·)
    one_pos (@Nat.mul_pos) fun a _ => by
      obtain ⟨x, rfl⟩ := h a
      choose n z i using fun k => exists_nat_mul_isIntegral (Algebra.IsAlgebraic.isAlgebraic (x k))
      refine ⟨∏ k, n k, Finset.prod_pos fun k _ => z k, (map_nsmul (α.combine b) _ x).subst (r.2 fun k => ?_)⟩
      rw [← Finset.mul_prod_erase _ n (Finset.mem_univ k), mul_nsmul]; exact .nsmul (by simpa using i k) _
  refine ⟨k + l, fun p g q => ⟨h, fun x => Formal.mk_mem_tame.trans ?_⟩⟩
  have c {n} (z : 0 < n) (s : n < p) := (Nat.coprime_of_lt_prime z.ne' s q).symm
  refine ⟨fun ⟨n, z, m⟩ j => ⟨n * l, z.mul_left (c pl (by omega)), ?_⟩, fun i => Formal.mk_mem_tame.1 ?_⟩
  · simpa using (r (x := (n * l) • x)).1 (by rw [map_nsmul, mul_nsmul]; exact hl _ m) j
  · rw [map_sum]
    refine sum_mem fun j _ => Formal.mk_mem_tame.2 ?_
    obtain ⟨n, z, m⟩ := i j
    obtain ⟨y, e⟩ := (r (x := Pi.single j (n * x j))).2 fun j' => by by_cases e : j' = j <;> simp [e, m, isIntegral_zero]
    have := hk y trivial
    rw [show f y = _ from e, combine_single, ← nsmul_eq_mul, map_nsmul] at this
    exact ⟨n * k, z.mul_left (c pk (by omega)), by rwa [mul_nsmul]⟩

variable {α}

theorem Frame.act_mem (h : α.Frame Λ p b) {x} (i : IntegralAt p x) (k) : Λ.mkQ (α.act x (b k)) ∈ tame Λ p :=
  α.combine_single k x ▸ (h.mem_iff _).2 fun j => by by_cases e : j = k <;> simp [e, i, IntegralAt.of_isIntegral isIntegral_zero]

variable [A.Algebraic]

theorem Frame.mem_curves (h : α.Frame Λ P.p b) {X : Model A Λ P} (Y : Model A Λ' P) {a : κ → V}
    (i : ∀ k x, IntegralAt P.p x → Λ'.mkQ (α.act x (a k)) ∈ tame Λ' P.p) {y n} (m : y ∈ X.curves n) :
    (fun i d => ∑ j, (α.base a * (α.base b)⁻¹) i j * y j d) ∈ Y.curves n := by
  have s : Surjective (α.combine b) := h.exists_eq
  obtain ⟨k, c, l⟩ := Formal.exists_common (Λ := Λ') (Submodule.IsLattice.fg (A := ℚ) (M := Λ)) (α.hom s a).map.toAddMonoidHom (·.Coprime P.p) (by simp)
    (fun _ _ => .mul_left) (s.forall.2 fun x m => Formal.mk_mem_tame.1 (by
      rw [LinearMap.toAddMonoidHom_coe, hom_combine, combine_apply, map_sum]
      exact sum_mem fun k _ => i k _ ((h.mem_iff x).1 (Formal.mk_mem_tame.2 ⟨1, by simp, by simpa using m⟩) k)))
  obtain ⟨ψ, e⟩ := X.exists_extends Y (α.hom s (k • a)) (s.forall.2 fun x m => by
    have := l _ m
    rw [LinearMap.toAddMonoidHom_coe, hom_combine] at this
    rw [hom_combine]; simpa [Finset.smul_sum] using this)
  refine Model.mem_curves_of_smul c ?_
  convert Model.Lifts.mem_curves e.log m using 1
  have : α.base (k • a) = (k : Qbar) • α.base a := by ext; simp [base]
  ext; simp [this, Finset.mul_sum, mul_assoc]

theorem Frame.type_mem (h : α.Frame Λ P.p b) (X : Model A Λ P) (x : 𝓞 M) : (fun i _ => α.type i x) ∈ X.mult := by
  refine ⟨fun i _ => P.v_emb_le _ x.2, fun n y m => ?_⟩
  convert h.mem_curves X (a := fun k => α.act x (b k)) (fun k z i => ?_) m using 1
  · ext; simp [base_act, mul_nonsing_inv_cancel_right _ _ ((α.isUnit_base h.exists_eq).map detMonoidHom), diagonal]
  · simpa using h.act_mem (x := z * x) (i.imp fun n i => ⟨i.1, mul_assoc _ z _ ▸ i.2.mul x.2⟩) k

end Torus.Power
end SteinbergForms.Abelian
