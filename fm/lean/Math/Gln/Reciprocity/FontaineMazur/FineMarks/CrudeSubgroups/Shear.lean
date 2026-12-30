import Gln.Reciprocity.FontaineMazur.Traces.Pairing
import Gln.Reciprocity.FontaineMazur.Traces.Subgroups
import Gln.Reciprocity.FontaineMazur.Traces.Boxes.Displacement

noncomputable section

open CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Traces

@[simps] def shearBy {A B : Type} [AddCommGroup B] (θ : A → B) : Equiv.Perm (A × B) where
  toFun v := (v.1, v.2 + θ v.1)
  invFun v := (v.1, v.2 - θ v.1)
  left_inv v := by simp
  right_inv v := by simp

namespace Points

open Boxes (move_nonneg move_mul_le move_inv move_relabel move_sum_left move_sum_right move_coneAdd_le
  move_le_add relabel_rightComm)

variable (P : Points) {A A' B C α γ : Type} [Finite A] [Nonempty A] [Finite A'] [Nonempty A']
  [AddCommGroup B] [Finite B] [AddCommGroup C] [Finite C]
  (θ θ' : A → B) (x x' : P.Point A) (y y' : P.Point B) (z : P.Point C) (w : P.Point A')

def shearDist : ℝ := P.move (shearBy θ) (P.sum x y)

theorem shearDist_eq : P.shearDist θ x y = dist (P.relabel (shearBy θ) (P.sum x y)) (P.sum x y) := rfl

theorem shearDist_nonneg : 0 ≤ P.shearDist θ x y := dist_nonneg

@[simp] theorem shearDist_zero : P.shearDist (fun _ => 0) x y = 0 := by
  rw [shearDist_eq, show shearBy (fun _ : A => (0 : B)) = 1 by ext <;> simp, relabel_one, dist_self]

@[simp] theorem shearDist_neg : P.shearDist (fun a => -θ a) x y = P.shearDist θ x y := by
  rw [shearDist, show shearBy (fun a => -θ a) = (shearBy θ)⁻¹ by ext <;> simp [sub_eq_add_neg], move_inv]
  rfl

theorem shearDist_add_le :
    P.shearDist (fun a => θ a + θ' a) x y ≤ P.shearDist θ x y + P.shearDist θ' x y := by
  rw [shearDist, show shearBy (fun a => θ a + θ' a) = shearBy θ * shearBy θ' by ext <;> simp; abel]
  exact move_mul_le ..

theorem shearDist_relabel (e : A ≃ A') (f : B ≃ C) {θ : A → B} {θ' : A' → C}
    (h : ∀ a b, f b + θ' (e a) = f (b + θ a)) (x y) :
    P.shearDist θ' (P.relabel e x) (P.relabel f y) = P.shearDist θ x y := by
  rw [shearDist, ← relabel_prodCongr]
  exact move_relabel _ (fun a => by simp [h]) _

@[simp] theorem shearDist_fst : P.shearDist (fun a => θ a.1) (P.sum x w) y = P.shearDist θ x y := by
  rw [shearDist, ← relabel_rightComm, move_relabel (e := (shearBy θ).prodCongr (.refl _)) _ fun _ => by rfl]
  exact move_sum_left ..

@[simp] theorem shearDist_snd : P.shearDist (fun a => θ a.2) (P.sum w x) y = P.shearDist θ x y := by
  rw [shearDist, ← relabel_prodAssoc_symm,
    move_relabel (e := (Equiv.refl _).prodCongr (shearBy θ)) _ fun _ => by rfl]
  exact move_sum_right ..

@[simp] theorem shearDist_inl : P.shearDist (fun a => (θ a, 0)) x (P.sum y z) = P.shearDist θ x y := by
  rw [shearDist, ← relabel_prodAssoc,
    move_relabel (e := (shearBy θ).prodCongr (.refl _)) _ fun _ => by simp]
  exact move_sum_left ..

@[simp] theorem shearDist_inr : P.shearDist (fun a => (0, θ a)) x (P.sum z y) = P.shearDist θ x y := by
  rw [← P.shearDist_inl θ x y z, ← P.shearDist_relabel (.refl _) (.prodComm B C) (θ' := fun a => (0, θ a))
    (θ := fun a => (θ a, 0)) (by simp), relabel_prodComm, relabel_refl]

theorem shearDist_prod_le (κ : A → C) :
    P.shearDist (fun a => (θ a, κ a)) x (P.sum y z) ≤ P.shearDist θ x y + P.shearDist κ x z := by
  simpa using P.shearDist_add_le (fun a => (θ a, 0)) (fun a => (0, κ a)) x (P.sum y z)

theorem shearDist_comp_le (κ : B → C) (add : ∀ a b, κ (a + b) = κ a + κ b) :
    P.shearDist (fun a => κ (θ a)) x z ≤ 2 * (P.shearDist θ x y + P.shearDist κ y z) := by
  let s : Equiv.Perm ((A × B) × C) := (shearBy θ).prodCongr (.refl _)
  let t := shearBy fun a : A × B => κ a.2
  have e : shearBy (fun a : A × B => κ (θ a.1)) = t⁻¹ * s⁻¹ * t * s := by
    ext <;> simp [s, t, add]; abel
  have hs : P.move s (P.sum (P.sum x y) z) = P.shearDist θ x y := move_sum_left ..
  have ht : P.move t (P.sum (P.sum x y) z) = P.shearDist κ y z := P.shearDist_snd ..
  rw [← P.shearDist_fst (fun a => κ (θ a)) x z y, shearDist, e]
  grw [move_mul_le, move_mul_le, move_mul_le, move_inv, move_inv]
  linarith

theorem shearDist_coneAdd_le :
    P.shearDist θ (x ∔ x') (y ∔ y') ≤ P.shearDist θ x y + P.shearDist θ x' y' := by
  rw [shearDist, ← sum_coneAdd_sum]
  exact move_coneAdd_le ..

theorem shearDist_le_add : P.shearDist θ x' y' ≤ P.shearDist θ x y + 2 * (dist x x' + dist y y') :=
  (move_le_add _ (P.sum x y) _).trans (by grw [P.dist_sum_le]; rfl)

@[simp] theorem shearDist_smul (c : ℝ≥0) : P.shearDist θ (c • x) (c • y) = c * P.shearDist θ x y := by
  rw [shearDist_eq, ← smul_sum, relabel_smul, shearDist_eq, EuclideanCone.dist_smul_smul]

@[simp] theorem shearDist_coneAdd_whole :
    P.shearDist θ (x ∔ P.whole A) (y ∔ P.whole B) = P.shearDist θ x y := by
  simp [shearDist_eq, ← sum_coneAdd_sum, sum_whole, relabel_coneAdd]

@[simp] theorem shearDist_coneAdd_neg : P.shearDist θ (x ∔ P.neg A) (y ∔ P.neg B) = P.shearDist θ x y := by
  simp [shearDist_eq, ← sum_coneAdd_sum, sum_neg, relabel_coneAdd]

@[simp] theorem shearDist_zero_zero : P.shearDist θ 0 0 = 0 := by simp [shearDist_eq]

@[simp] theorem shearDist_whole_whole : P.shearDist θ (P.whole A) (P.whole B) = 0 := by
  simp [shearDist_eq, sum_whole]

@[simp] theorem shearDist_neg_neg : P.shearDist θ (P.neg A) (P.neg B) = 0 := by simp [shearDist_eq, sum_neg]

theorem shearDist_info_info [AddCommGroup γ] {f : A → α} (hf : IsUniform f) (g : B →+ γ)
    (h : ∀ a a', f a = f a' → g (θ a) = g (θ a')) : P.shearDist θ (P.info f) (P.info g) = 0 := by
  rw [shearDist_eq, dist_eq_zero, ← P.info_prodMap hf (isUniform_addMonoidHom g)]
  refine P.relabel_info_eq _ fun a b => ?_
  simp only [shearBy_apply, Prod.mk.injEq, map_add]
  exact and_congr_right fun e => by rw [h _ _ e, add_left_inj]

@[simp] theorem shearDist_info_zero (f : A → α) : P.shearDist θ (P.info f) 0 = 0 := by
  rw [shearDist_eq, dist_eq_zero, ← info_comp_fst]
  exact P.relabel_info_eq _ fun _ _ => .rfl

@[simp] theorem shearDist_whole_zero : P.shearDist θ (P.whole A) 0 = 0 := by
  rw [← info_id, shearDist_info_zero]

@[simp] theorem shearDist_whole_info [AddCommGroup γ] (g : B →+ γ) :
    P.shearDist θ (P.whole A) (P.info g) = 0 := by
  rw [← info_id]
  exact P.shearDist_info_info θ isUniform_id g fun _ _ e => by rw [e]

@[simp] theorem noise_shearDist_infoSubWhole_neg (f : A → α) : P.shearDist θ (P.noise f) (P.neg B) = 0 := by
  rw [← shearDist_coneAdd_whole, noise_infoSubWhole_coneAdd_whole, neg_coneAdd_whole, shearDist_info_zero]

@[simp] theorem noise_shearDist_zero_infoSubWhole [AddCommGroup γ] (g : B →+ γ) : P.shearDist θ 0 (P.noise g) = 0 := by
  rw [← P.whole_coneAdd_neg, noise, shearDist_coneAdd_neg, shearDist_whole_info]

@[simp] theorem shearDist_zero_neg : P.shearDist θ 0 (P.neg B) = 0 := by
  rw [← P.noise_infoSubWhole_of_injective Function.injective_id, noise_shearDist_infoSubWhole_neg]

def subgroupPointNoise (K : AddSubgroup B) : P.Point B := P.infoMod K ∔ P.neg B

theorem subgroupPointNoise_eq (K : AddSubgroup B) : P.subgroupPointNoise K = P.noise (QuotientAddGroup.mk' K) := rfl

theorem info_eq_infoMod_ker [AddCommGroup γ] (g : B →+ γ) : P.info g = P.infoMod g.ker :=
  P.info_congr fun _ _ => by simp [QuotientAddGroup.eq, neg_add_eq_zero]

theorem subgroupPointNoise_ker [AddCommGroup γ] (g : B →+ γ) : P.subgroupPointNoise g.ker = P.noise g := by
  rw [noise, info_eq_infoMod_ker, subgroupPointNoise]

@[simp] theorem subgroupPointNoise_bot : P.subgroupPointNoise (⊥ : AddSubgroup B) = 0 :=
  P.noise_infoSubWhole_of_injective fun _ _ => by simp [QuotientAddGroup.eq, neg_add_eq_zero]

@[simp] theorem subgroupPointNoise_top : P.subgroupPointNoise (⊤ : AddSubgroup B) = P.neg B := by
  rw [subgroupPointNoise, infoMod, P.info_of_forall_eq (by simp [QuotientAddGroup.eq])]
  simp

theorem norm_subgroupPointNoise_sq (K : AddSubgroup B) : ‖P.subgroupPointNoise K‖ ^ 2 = Real.log (Nat.card K) :=
  (P.norm_noise_sq (isUniform_mk K)).trans (by rw [logRange_mk, logIndex_eq, sub_sub_cancel])

@[simp] theorem mass_subgroupPointNoise (K : AddSubgroup B) : P.mass (P.subgroupPointNoise K) = -Real.log (Nat.card K) := by
  simp [subgroupPointNoise, logIndex_eq]; ring

theorem sum_infoMod (K : AddSubgroup B) (L : AddSubgroup C) :
    P.sum (P.infoMod K) (P.infoMod L) = P.infoMod (K.prod L) :=
  (P.info_prodMap (isUniform_mk K) (isUniform_mk L)).symm.trans <| P.info_congr fun _ _ => by
    simp [QuotientAddGroup.eq, AddSubgroup.mem_prod]

theorem subgroupPointNoise_prod (K : AddSubgroup B) (L : AddSubgroup C) :
    P.subgroupPointNoise (K.prod L) = P.sum (P.subgroupPointNoise K) (P.subgroupPointNoise L) := by
  simp only [subgroupPointNoise, ← sum_infoMod, ← sum_neg, sum_coneAdd_sum]

theorem relabel_subgroupPointNoise (e : B ≃ C) {K : AddSubgroup B} {L : AddSubgroup C}
    (h : ∀ a b, a - b ∈ K ↔ e a - e b ∈ L) : P.relabel e (P.subgroupPointNoise K) = P.subgroupPointNoise L :=
  P.noise_relabel_infoSubWhole_eq e fun a b => by simp only [QuotientAddGroup.eq_iff_sub_mem, h]

end Points

end FontaineMazurTheory.Traces
