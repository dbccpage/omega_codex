import Gln.GaussianModel.Varieties.YoungSymmetricGroup.SuperWords

noncomputable section

namespace GaussianVarieties.Young
open Equiv Finset Perm

variable {α β : Type} {ι R R' : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [CommRing R] [CommRing R']

theorem rotate_induction {P : ∀ (α : Type) [Fintype α] [DecidableEq α], Perm α → Prop}
    (congr : ∀ (α β : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (e : α ≃ β) σ, P α σ → P β (e.permCongr σ))
    (sum : ∀ (α β : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] σ τ, P α σ → P β τ → P (α ⊕ β) (σ.sumCongr τ))
    (empty : P (Fin 0) 1) (rotate : ∀ n, P _ (finRotate (n + 1))) (σ : Perm α) : P α σ := by
  induction h : Fintype.card α using Nat.strong_induction_on generalizing α with | _ m ih
  rcases isEmpty_or_nonempty α with _ | ⟨⟨x⟩⟩
  · exact Subsingleton.elim ((equivOfIsEmpty (Fin 0) α).permCongr 1) σ ▸ congr _ _ _ _ empty
  obtain ⟨n, e⟩ := Nat.exists_eq_add_one.2 (Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x))
  have mod (k) : (σ ^ (k % (n + 1))) x = (σ ^ k) x := e ▸ Function.iterate_mod_minimalPeriod_eq
  let E : Fin (n + 1) ≃ {y // σ.SameCycle x y} := .ofBijective (fun k => ⟨(σ ^ k.1) x, k.1, rfl⟩)
    ⟨fun k l h => Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (k.2.trans_eq e.symm) (l.2.trans_eq e.symm) congr($(h).1)),
      fun y => have ⟨k, h⟩ := y.2.exists_nat_pow_eq; ⟨.ofNat _ k, Subtype.ext ((mod k).trans h)⟩⟩
  convert congr _ _ ((E.sumCongr (.refl _)).trans (sumCompl _)) _ (sum _ _ _ (σ.subtypePerm (by simp)) (rotate n)
    (ih _ (h ▸ Fintype.card_subtype_lt (x := x) (not_not.2 .rfl)) _ rfl))
  refine Equiv.ext (((E.sumCongr (.refl _)).trans (sumCompl _)).surjective.forall.2 fun y => ?_)
  rw [permCongr_apply, symm_apply_apply]
  cases y <;> simp [show ∀ k, (E k).1 = (σ ^ k.1) x from fun _ => rfl, Fin.val_add, mod, pow_succ']

def cyc (N : ℕ → R) (σ : Perm α) : R := (σ.partition.parts.map N).prod

variable {N N' : ℕ → R} {σ : Perm α} {τ : Perm β}

theorem cyc_eq : cyc N σ = (σ.cycleType.map N).prod * N 1 ^ (Fintype.card α - σ.cycleType.sum) := by simp [cyc, parts_partition, sum_cycleType]

theorem cyc_congr (h : ∀ n, N (n + 1) = N' (n + 1)) : cyc N σ = cyc N' σ :=
  congrArg _ (Multiset.map_congr rfl fun n m => Nat.sub_add_cancel (σ.partition.parts_pos m) ▸ h _)

theorem map_cyc {F : Type*} [FunLike F R R'] [MonoidHomClass F R R'] (φ : F) : φ (cyc N σ) = cyc (fun n => φ (N n)) σ := by
  simp [cyc, map_multiset_prod]

theorem cycleType_of_embedding (e : α ↪ β) (h : ∀ a, τ (e a) = e (σ a)) (o : ∀ b ∉ Set.range e, τ b = b) : τ.cycleType = σ.cycleType := by
  rw [show τ = σ.viaFintypeEmbedding e from Equiv.ext fun b => ?_, viaFintypeEmbedding, cycleType_extendDomain]
  obtain ⟨a, rfl⟩ | m := em (b ∈ Set.range e)
  exacts [by simp [h], by rw [o _ m, viaFintypeEmbedding_apply_notMem_range _ _ m]]

@[simp] theorem cyc_permCongr (e : α ≃ β) : cyc N (e.permCongr σ) = cyc N σ := by
  rw [cyc_eq, cyc_eq, cycleType_of_embedding (σ := σ) e.toEmbedding (by simp) (by simp), Fintype.card_congr e]

theorem cyc_conj (τ : Perm α) : cyc N (τ * σ * τ⁻¹) = cyc N σ := cyc_permCongr τ

theorem cyc_comm (τ : Perm α) : cyc N (τ * σ) = cyc N (σ * τ) := by simpa [mul_assoc] using cyc_conj (N := N) (σ := σ * τ) τ

@[simp] theorem cyc_inv : cyc N σ⁻¹ = cyc N σ := by simp [cyc_eq]

@[simp] theorem cyc_one : cyc N (1 : Perm α) = N 1 ^ Fintype.card α := by simp [cyc_eq]

@[simp] theorem cyc_sumCongr : cyc N (σ.sumCongr τ) = cyc N σ * cyc N τ := by
  have := Perm.Disjoint.cycleType_mul (σ := σ.sumCongr 1) (τ := Perm.sumCongr 1 τ) (by simp [Perm.Disjoint])
  rw [sumCongr_mul, mul_one, one_mul, cycleType_of_embedding (σ := σ) (τ := σ.sumCongr (1 : Perm β)) .inl (by simp) (by simp),
    cycleType_of_embedding (σ := τ) (τ := Perm.sumCongr (1 : Perm α) τ) .inr (by simp) (by simp)] at this
  simp [cyc_eq, this, ← tsub_add_tsub_comm σ.sum_cycleType_le τ.sum_cycleType_le]; ring

@[simp] theorem cyc_finRotate (n : ℕ) : cyc N (finRotate (n + 1)) = N (n + 1) := by
  cases n
  exacts [by simp [finRotate_one, ← Perm.one_def], by simp [cyc_eq]]

variable [Fintype ι] (w : ι → ℕ)

def power (x : ι → R) (n : ℕ) : R := ∑ i, (-1) ^ w i * x i ^ n

theorem cyc_power [Algebra ℝ R] (x : ι → R) (σ : Perm α) : cyc (power w x) σ = ∑ f : α → ι, sign w f σ • ∏ k, (-1) ^ w (f k) * x (f k) := by
  refine rotate_induction (P := fun α _ _ σ => cyc (power w x) σ = ∑ f : α → ι, sign w f σ • ∏ k, (-1) ^ w (f k) * x (f k))
    (fun α β _ _ _ _ e σ h => ?_) (fun α β _ _ _ _ σ τ a b => ?_) (by simp) (fun n => ?_) σ
  · rw [cyc_permCongr, h]
    exact (Fintype.sum_bijective _ e.bijective.comp_right _ _ fun f => by rw [sign_permCongr, ← e.prod_comp]; rfl).symm
  · rw [cyc_sumCongr, a, b, sum_mul_sum, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (sumArrowEquivProdArrow ..).symm _ _ fun f => by rw [smul_mul_smul_comm, ← sign_sumCongr, Fintype.prod_sum_type]; rfl
  · rw [cyc_finRotate]
    refine Fintype.sum_of_injective _ Function.const_injective _ _ (fun f h => ?_) fun i => ?_
    · rw [sign_eq_zero fun e => h ⟨f 0, funext (Fin.induction rfl fun k h => h.trans (by simpa using (e k.castSucc).symm))⟩, zero_smul]
    · unfold Function.const
      rcases (w i).even_or_odd with h | h <;> rcases n.even_or_odd with o | o <;> simp [sign_const, h, o, neg_pow (x i), pow_succ (-1 : R)]

end GaussianVarieties.Young
