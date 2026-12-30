import Gln.GaussianModel.Cohomology.Rank.Main
noncomputable section
namespace GaussianVarieties.Transfer
open Matrix GaussianCohomology
variable {G G' J α β γ 𝕜 M Λ : Type} [Fintype J] [Fintype α] [Fintype β] [Fintype γ] [Ring 𝕜] [AddCommGroup M] [Module 𝕜 M] [Ring Λ]

theorem exists_sum_pi {α β M : Type} {p : (α ⊕ β → M) → Prop} : (∃ v, p v) ↔ ∃ a b, p (Sum.elim a b) :=
  (Equiv.sumArrowEquivProdArrow ..).exists_congr_left.trans Prod.exists

inductive Term (G : Type) | top | bot | ker (g : G) | range (g : G) | sup (s t : Term G) | inf (s t : Term G)

namespace Term
@[simp] def eval (x : G → Module.End 𝕜 M) : Term G → Submodule 𝕜 M
  | top => ⊤ | bot => ⊥ | ker g => (x g).ker | range g => (x g).range | sup s t => s.eval x ⊔ t.eval x | inf s t => s.eval x ⊓ t.eval x

def map (f : G → G') : Term G → Term G'
  | top => top | bot => bot | ker g => ker (f g) | range g => range (f g) | sup s t => sup (s.map f) (t.map f) | inf s t => inf (s.map f) (t.map f)

def sum (t : J → Term G) : Term G := Finset.univ.toList.foldr (sup <| t ·) bot
def inter (t : J → Term G) : Term G := Finset.univ.toList.foldr (inf <| t ·) top

variable (x : G → Module.End 𝕜 M) (t : J → Term G)

@[simp] theorem eval_map (f : G' → G) (t : Term G') : (t.map f).eval x = t.eval (x <| f ·) := by induction t <;> simp [map, *]

@[simp] theorem eval_sum : (sum t).eval x = ⨆ j, (t j).eval x := by
  have (l : List J) : (l.foldr (sup <| t ·) bot).eval x = ⨆ j ∈ l, (t j).eval x := by induction l <;> simp [*, iSup_or, iSup_sup_eq]
  simp [sum, this]

@[simp] theorem eval_inter : (inter t).eval x = ⨅ j, (t j).eval x := by
  have (l : List J) : (l.foldr (inf <| t ·) top).eval x = ⨅ j ∈ l, (t j).eval x := by induction l <;> simp [*, iInf_or, iInf_inf_eq]
  simp [inter, this]
end Term

abbrev Formula (G α β : Type) := Matrix α β (G ⊕ ℤ)

def subst (x : G → Λ) (A : Formula G α β) : Matrix α β Λ := A.map (Sum.elim x Int.cast)

def apply (x : G → Module.End 𝕜 M) (A : Formula G α β) : (α → M) →ₗ[𝕜] β → M := .pi fun b => ∑ a, subst x A a b ∘ₗ .proj a

theorem apply_eq (x : G → Module.End 𝕜 M) (A : Formula G α β) (v b) : apply x A v b = ∑ a, (A a b).elim x Int.cast (v a) := by simp [apply, subst]

abbrev right (x : G → Λ) (g : G) : Module.End Λ Λ := .mulRight Λ (x g)

theorem apply_right (x : G → Λ) (A : Formula G α β) : apply (right x) A = (subst x A).vecMulLinear := LinearMap.ext fun v => funext fun b => by
  rw [apply_eq]; refine Finset.sum_congr rfl fun a _ => ?_
  cases h : A a b <;> simp [subst, h, Int.cast_comm]

abbrev ModuleTuplePredicate (G α : Type) := ∀ (𝕜 M : Type) [Ring 𝕜] [AddCommGroup M] [Module 𝕜 M], (G → Module.End 𝕜 M) → (α → M) → Prop

def Definable (Φ : ModuleTuplePredicate G α) : Prop := ∃ (β γ : Type) (_ : Fintype β) (_ : Fintype γ) (A : Formula G α γ) (B : Formula G β γ),
  ∀ (𝕜 M : Type) [Ring 𝕜] [AddCommGroup M] [Module 𝕜 M] (x v), Φ 𝕜 M x v ↔ ∃ y, apply x B y = apply x A v

namespace Definable
variable {Φ Ψ : ModuleTuplePredicate G α}

theorem congr (h : Definable Φ) (e : ∀ (𝕜 M : Type) [Ring 𝕜] [AddCommGroup M] [Module 𝕜 M] (x v), Ψ 𝕜 M x v ↔ Φ 𝕜 M x v) : Definable Ψ := by
  simpa only [Definable, e] using h

theorem all {Φ : J → ModuleTuplePredicate G α} (h : ∀ j, Definable (Φ j)) : Definable fun 𝕜 M _ _ _ x v => ∀ j, Φ j 𝕜 M x v := by
  classical
  choose β γ _ _ A B e using h
  refine ⟨Σ j, β j, Σ j, γ j, inferInstance, inferInstance, of fun a c => A c.1 a c.2, of fun b c => if h : b.1 = c.1 then B c.1 (h ▸ b.2) c.2 else .inr 0, fun 𝕜 M _ _ _ x v => ?_⟩
  simp only [e, Classical.skolem, funext_iff, Sigma.forall]
  refine (Equiv.piCurry fun _ _ => M).symm.exists_congr fun y => forall₂_congr fun j c => ?_
  simp only [apply_eq]
  rw [Fintype.sum_sigma, Fintype.sum_eq_single j] <;> simp +contextual [Sigma.uncurry]

theorem rel (h : Definable Φ) (C : Formula G β γ) (D : Formula G α γ) : Definable fun 𝕜 M _ _ _ x v => ∃ z, Φ 𝕜 M x z ∧ apply x D z = apply x C v := by
  obtain ⟨β', γ', _, _, A, B, e⟩ := h
  refine ⟨α ⊕ β', γ ⊕ γ', inferInstance, inferInstance, fromCols C (of fun _ _ => .inr 0), fromBlocks D A (of fun _ _ => .inr 0) B, fun 𝕜 M _ _ _ x v => ?_⟩
  refine Iff.trans (b := ∃ z y, apply x D z = apply x C v ∧ apply x A z + apply x B y = 0) (exists_congr fun z => ?_) (by
    simp [exists_sum_pi, funext_iff, apply_eq])
  rw [e, exists_and_left, and_comm, neg_surjective.exists]; simp [neg_eq_iff_add_eq_zero, add_comm]

theorem comap (h : Definable Φ) (C : Formula G β α) : Definable fun 𝕜 M _ _ _ x v => Φ 𝕜 M x (apply x C v) := by
  classical
  refine (h.rel C (map 1 .inr)).congr fun 𝕜 M _ _ _ x v => ?_
  have (z : α → M) : apply x (map 1 .inr) z = z := by ext; simp [apply_eq, one_apply, -Int.cast_ite]
  simp [this]

theorem top : Definable (G := G) (α := α) fun _ _ _ _ _ _ _ => True := (all (J := Empty) (Φ := nofun) nofun).congr (by simp)

theorem and (h : Definable Φ) (k : Definable Ψ) : Definable fun 𝕜 M _ _ _ x v => Φ 𝕜 M x v ∧ Ψ 𝕜 M x v :=
  (all (Φ := ![Φ, Ψ]) (Fin.forall_fin_two.2 ⟨h, k⟩)).congr (by simp)

theorem term (t : Term G) (a : α) : Definable fun _ _ _ _ _ x v => v a ∈ t.eval x := by
  classical
  have move {t : Term G} (h : Definable fun _ _ _ _ _ x v => v () ∈ t.eval x) {α : Type} [Fintype α] (a : α) : Definable fun _ _ _ _ _ x v => v a ∈ t.eval x :=
    (h.comap (of fun b _ => .inr (if b = a then 1 else 0))).congr (by simp [apply_eq, -Int.cast_ite])
  refine move ?_ a
  induction t with
  | top => exact top.congr (by simp)
  | bot => exact (top.rel (γ := Unit) (α := Unit) (of fun _ _ => .inr 1) (of fun _ _ => .inr 0)).congr (by simp [funext_iff, apply_eq, eq_comm])
  | ker g => exact (top.rel (γ := Unit) (α := Unit) (of fun _ _ => .inl g) (of fun _ _ => .inr 0)).congr (by simp [funext_iff, apply_eq, eq_comm])
  | range g => exact (top.rel (γ := Unit) (α := Fin 1) (of fun _ _ => .inr 1) (of fun _ _ => .inl g)).congr (by simp [funext_iff, apply_eq, Fin.exists_fin_succ_pi])
  | inf s t h k => exact h.and k
  | sup s t h k =>
    exact (((move h (0 : Fin 2)).and (move k 1)).rel (γ := Unit) (of fun _ _ => .inr 1) (of fun _ _ => .inr 1)).congr
      (by simp [funext_iff, apply_eq, Fin.exists_fin_succ_pi, Submodule.mem_sup, and_assoc])

theorem _root_.GaussianVarieties.Transfer.Term.exists_idempotent [RegularRing Λ] (t : Term G) (x : G → Λ) :
    ∃ e : Λ, e * e = e ∧ ∀ {Λ' : Type} [Ring Λ'] (φ : Λ →+* Λ') (v), v ∈ t.eval (right (φ <| x ·)) ↔ v * φ e = v := by
  classical
  obtain ⟨β, γ, _, _, A, B, h⟩ := term t ()
  obtain ⟨B', b⟩ := exists_quasi_matrix (subst x B)
  obtain ⟨C', c⟩ := exists_quasi_matrix (subst x A * (1 - B' * subst x B))
  generalize eq : subst x A * (1 - B' * subst x B) = C at c
  refine ⟨1 - (C * C') () (), IsIdempotentElem.one_sub ?_, fun {Λ'} _ φ v => (h Λ' Λ' _ fun _ => v).trans ?_⟩
  · exact Eq.trans (by rw [Matrix.mul_assoc (C * C'), mul_apply (M := C * C')]; simp) congr(($c * C') () ())
  have m {α β} (A : Formula G α β) : subst (φ <| x ·) A = (subst x A).map φ := by ext a b; cases h : A a b <;> simp [subst, h]
  have unit : v * φ (1 - (C * C') () ()) = v ↔ (fun _ => v) ᵥ* (C * C').map φ = 0 := by simp [mul_sub, funext_iff, vecMul, dotProduct, -Matrix.map_mul, Unique.forall_iff]
  simp only [apply_right, vecMulLinear_apply, m, unit]
  refine Iff.trans (b := (fun _ => v) ᵥ* C.map φ = 0) ?_ ⟨fun z => by simp [← vecMul_vecMul, z], fun z => by rw [← c, Matrix.map_mul, ← vecMul_vecMul, z, zero_vecMul]⟩
  simp only [← eq, Matrix.mul_sub, Matrix.mul_one, Matrix.map_sub _ (map_sub φ), Matrix.map_mul, vecMul_sub, sub_eq_zero, ← vecMul_vecMul]
  exact ⟨fun ⟨y, e⟩ => by rw [← e]; simp only [vecMul_vecMul, ← Matrix.map_mul, b], fun e => ⟨_, e.symm⟩⟩

end Definable

def IsRank (Θ : ∀ (Λ : Type) [Ring Λ] [Norm Λ] [Neumann Λ], (G → Λ) → ℝ) : Prop := ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β) (A B : Formula G α β),
  ∀ (Λ : Type) [Ring Λ] [Norm Λ] [Neumann Λ] (x), Θ Λ x = mrank (subst x A) - mrank (subst x B)

theorem IsRank.sub {Θ Θ'} : IsRank (G := G) Θ → IsRank Θ' → IsRank fun Λ _ _ _ x => Θ Λ x - Θ' Λ x := fun ⟨α, β, _, _, A, B, e⟩ ⟨α', β', _, _, A', B', e'⟩ => by
  refine ⟨_, _, inferInstance, inferInstance, fromBlocks A (map 0 .inr) (map 0 .inr) B', fromBlocks B (map 0 .inr) (map 0 .inr) A', fun Λ _ _ _ x => ?_⟩
  simp [e, e', subst, fromBlocks_map]; ring

theorem IsRank.mrank (A : Formula G α β) : IsRank fun _ _ _ _ x => mrank (subst x A) := ⟨α, β, ‹_›, ‹_›, A, map 0 .inr, by simp [subst]⟩

variable [Norm Λ] [Neumann Λ]

theorem range_fromRows (A : Matrix α γ 𝕜) (B : Matrix β γ 𝕜) : (fromRows A B).vecMulLinear.range = A.vecMulLinear.range ⊔ B.vecMulLinear.range := by
  ext; simp [Submodule.mem_sup, exists_sum_pi, vecMul_fromRows]

theorem rdim_comap_range_vecMulLinear (A : Matrix α γ Λ) (B : Matrix β γ Λ) : rdim Λ (B.vecMulLinear.range.comap A.vecMulLinear) = Fintype.card α - (mrank (fromRows A B) - mrank B) := by
  have := realModuleDim_inf_ker_add_map A.vecMulLinear (B.vecMulLinear.range.comap A.vecMulLinear)
  rw [inf_eq_right.2 (LinearMap.ker_le_comap _), Submodule.map_comap_eq] at this
  rw [mrank, linearMapRealRank, range_fromRows, mrank, linearMapRealRank, show (Fintype.card α : ℝ) = rdim Λ (α → Λ) by simp, ← realDim_ker_add_lrank A.vecMulLinear, linearMapRealRank]
  linarith [realModuleDim_sup_add_inf A.vecMulLinear.range B.vecMulLinear.range]

theorem Definable.isRank {Φ : ModuleTuplePredicate G α} (h : Definable Φ) (Y : ∀ (Λ : Type) [Ring Λ], (G → Λ) → Submodule Λ (α → Λ))
    (e : ∀ (Λ : Type) [Ring Λ] (x v), v ∈ Y Λ x ↔ Φ Λ Λ (right x) v) : IsRank fun Λ _ _ _ x => rdim Λ (Y Λ x) := by
  classical
  obtain ⟨β, γ, _, _, A, B, h⟩ := h
  convert (IsRank.mrank (α := α) (β := α) (map 1 .inr)).sub ((IsRank.mrank (fromRows A B)).sub (.mrank B)) with Λ _ _ _ x
  rw [show Y Λ x = (subst x B).vecMulLinear.range.comap (subst x A).vecMulLinear by ext; simp [e, h, apply_right], rdim_comap_range_vecMulLinear]
  simp [subst, fromRows_map]

def codim (T : Submodule Λ Λ) (M : J → Submodule Λ Λ) (f : J → α → Λ) : ℝ := rdim Λ (Submodule.pi .univ fun _ : α => T) -
  rdim Λ ↥(Submodule.pi .univ (fun _ : α => T) ⊓ ⨅ j, (M j).comap (Fintype.linearCombination Λ (f j)))

variable (α) in
theorem isRank_codim (T : Term G) (M : J → Term G) :
    IsRank fun _ _ _ _ (x : G ⊕ J × α → _) => codim (T.eval (right (x <| .inl ·))) (fun j => (M j).eval (right (x <| .inl ·))) fun j a => x (.inr (j, a)) := by
  have t := Definable.all fun a : α => .term (T.map (Sum.inl (β := J × α))) a
  refine .sub (t.isRank (fun _ _ x => .pi .univ fun _ => T.eval (right (x <| .inl ·))) (by simp)) ((t.and (.all fun j =>
    (Definable.term ((M j).map .inl) ()).comap (of fun a _ => .inl (.inr (j, a))))).isRank (fun Λ _ x => .pi .univ (fun _ => T.eval (right (x <| .inl ·))) ⊓
      ⨅ j, ((M j).eval (right (x <| .inl ·))).comap (Fintype.linearCombination Λ fun a => x (.inr (j, a)))) (by simp [apply_eq, Fintype.linearCombination_apply]))

theorem codim_eq (e : Λ) {p : J → Λ} {f : J → α → Λ} (c : ∀ j a, Commute (p j) (f j a)) :
    codim (Λ ∙ e) (fun j => (right p j).ker) f = mrank (of fun a j => e * p j * f j a) := by
  classical
  have a : Submodule.pi .univ (fun _ : α => Λ ∙ e) = (diagonal fun _ : α => e).vecMulLinear.range := by
    ext; simp [Submodule.mem_span_singleton, Classical.skolem, funext_iff, Ideal.mem_span_singleton']
  have b : ⨅ j, (right p j).ker.comap (Fintype.linearCombination Λ (f j)) = (of fun a j => p j * f j a).vecMulLinear.ker := by
    ext; simp [funext_iff, vecMul, dotProduct, Fintype.linearCombination_apply, (c ..).eq, mul_assoc]
  rw [codim, b, ← realModuleDim_inf_ker_add_map (of fun a j => p j * f j a).vecMulLinear, add_sub_cancel_left, a, ← linearMapRealRank_comp, ← vecMulLinear_mul]
  exact congrArg mrank (by ext; simp [mul_assoc])

end GaussianVarieties.Transfer
