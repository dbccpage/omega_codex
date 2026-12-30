import Gln.GaussianModel.Varieties.Fibre.LargePlace.Pairing

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Fibre
open Filter Module RamanujanBound RamanujanBound.Variety Function Finset GaussianCohomology GaussianFoundations.Laurent Contract MulOpposite
open scoped Kronecker

variable {A Λ : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Ring Λ] (G : Local A)

structure Primes where
  set : G.I → Finset ℕ
  prime (j : Σ i, set i) : j.2.1.Prime
  filter : Ultrafilter (Σ i, set i)
  tendsto : Tendsto Sigma.fst (filter : Filter (Σ i, set i)) G.filter

abbrev commutant : Subring G.O := .centralizer G.coefs

def inside (𝔣 : G.Frame) [G.Has 𝔣] : (𝔣.Mat fun _ => A) →+* commutant G := (G.mat 𝔣).codRestrict _ fun m c h =>
  by simpa only [G.spare_act (Local.Has.mem (𝔣 := 𝔣))] using! (Local.coefs.spare ⟨c, h⟩ (G.act (𝔣.ker m))).eq

namespace Primes
variable {G} (V : Primes G)

abbrev I := Σ i, V.set i
abbrev p (j : V.I) : ℕ := j.2

theorem exists_lift {P : G.I → Type} [∀ i, AddCommGroup (P i)] (x : ∀ j : V.I, P j.1) : ∃ y : ∀ i, P i, ∀ j, ∃ z, x j = y j.1 + V.p j • z := by
  classical
  have (j : V.I) : IsCoprime (V.p j : ℤ) (∏ q ∈ univ.erase j.2, (q : ℤ)) := .prod_right fun q m => Nat.isCoprime_iff_coprime.2 <|
    (Nat.coprime_primes (V.prime j) (V.prime ⟨_, q⟩)).2 (Subtype.coe_ne_coe.2 (ne_of_mem_erase m).symm)
  choose a b one using this
  refine ⟨fun i => ∑ q, (1 - a ⟨i, q⟩ * q) • x ⟨i, q⟩, fun j => ?_⟩
  suffices x j - _ ∈ (nsmulAddMonoidHom (V.p j)).range from this.imp fun _ => eq_add_of_sub_eq' ∘ .symm
  dsimp only
  rw [← add_sum_erase _ _ (mem_univ j.2), ← sub_sub]
  refine sub_mem ⟨a j • x j, by simp only [nsmulAddMonoidHom_apply, Sigma.eta]; module⟩ (sum_mem fun q m => ?_)
  obtain ⟨c, z⟩ := (dvd_prod_of_mem (fun q : V.set j.1 => (q : ℤ)) (mem_erase.2 ⟨(ne_of_mem_erase m).symm, mem_univ _⟩)).mul_left (b ⟨_, q⟩)
  exact ⟨c • x ⟨_, q⟩, by rw [← eq_sub_of_add_eq' (one ⟨_, q⟩), z]; simp only [nsmulAddMonoidHom_apply, p]; module⟩

def Sees (χ : commutant G →+* Λᵐᵒᵖ) : Prop := ∀ c : G.I → A, (∀ᶠ j in V.filter, (V.p j : A) ∣ c j.1) → χ (inside G .one (c · • 1)) = 0

variable {V} {χ : commutant G →+* Λᵐᵒᵖ} (h : V.Sees χ) (𝔣 : G.Frame) [G.Has 𝔣]

theorem inside_frame (c : G.I → A) : inside G 𝔣 (c · • 1) = inside G .one (c · • 1) := by
  simp only [Matrix.smul_one_eq_diagonal]; exact Subtype.ext (congrArg G.act (𝔣.ker_diagonal .one c))

include h

theorem Sees.exists_action : ∃ θ : Action A Λ Λ fun j : V.I => 𝔣.w j.1, θ.filter = V.filter ∧
    ∀ (m : ∀ j : V.I, Matrix (𝔣.w j.1) (𝔣.w j.1) A) (n : 𝔣.Mat fun _ => A), (∀ᶠ j in V.filter, ∃ z : Matrix (𝔣.w j.1) (𝔣.w j.1) A, m j = n j.1 + V.p j • z) → ∀ q, θ.op m q = q * (χ (inside G 𝔣 n)).unop := by
  classical
  let φ := (RingEquiv.moduleEndSelf Λ).toRingHom.comp (χ.comp (inside G 𝔣))
  choose lift near using V.exists_lift (P := fun i => Matrix (𝔣.w i) (𝔣.w i) A)
  have key (m : ∀ j : V.I, Matrix (𝔣.w j.1) (𝔣.w j.1) A) (n : 𝔣.Mat fun _ => A) (k : ∀ᶠ j in V.filter, ∃ z : Matrix (𝔣.w j.1) (𝔣.w j.1) A, m j = n j.1 + V.p j • z) : φ (lift m) = φ n := by
    choose c gen using fun i => (IsPrincipalIdealRing.principal (.span (.range (uncurry (lift m i - n i))))).principal
    choose z eq using fun i a b => Submodule.mem_span_singleton.1 ((gen i).le (Ideal.subset_span ⟨(a, b), rfl⟩))
    rw [← sub_eq_zero, ← map_sub, show lift m - n = (fun i => .of (z i)) * (c · • 1) from funext₃ fun i a b => (eq i a b).symm.trans (by simp [mul_comm]), map_mul]
    refine mul_eq_zero_of_right _ ((congrArg (RingEquiv.moduleEndSelf Λ) ((congrArg χ (inside_frame 𝔣 c)).trans (h c (k.mono fun j ⟨x, p⟩ => ?_)))).trans (map_zero _))
    obtain ⟨y, q⟩ := near m j
    refine Ideal.span_singleton_le_span_singleton.1 ((gen _).ge.trans (Ideal.span_le.2 (Set.range_subset_iff.2 fun t => Ideal.mem_span_singleton.2 ⟨(x - y) t.1 t.2, ?_⟩)))
    rw [show lift m j.1 - n j.1 = V.p j • (x - y) by linear_combination (norm := module) p - q]; exact nsmul_eq_mul ..
  refine ⟨⟨.mk' ⟨⟨(φ <| lift ·), (key 1 1 (.of_forall fun _ => ⟨0, by simp⟩)).trans φ.map_one⟩, fun m n => (key _ _ (.of_forall fun j => ?_)).trans (φ.map_mul ..)⟩
    fun m n => (key _ _ (.of_forall fun j => ?_)).trans (φ.map_add ..), V.filter, fun {m n} z => key m _ (z.mono fun j z => z ▸ near n j)⟩, rfl, fun m n k q => congr($(key m n k) q)⟩
  all_goals obtain ⟨⟨x, p⟩, y, q⟩ := near m j, near n j
  · exact ⟨x * n j + lift m j.1 * y, by simp only [Pi.mul_apply, p, q, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]; module⟩
  · exact ⟨x + y, by simp only [Pi.add_apply, p, q]; module⟩

def Sees.action : Action A Λ Λ fun j : V.I => 𝔣.w j.1 := (h.exists_action 𝔣).choose

theorem Sees.filter : (h.action 𝔣).filter = V.filter := (h.exists_action 𝔣).choose_spec.1

theorem Sees.op {m : ∀ j : V.I, Matrix (𝔣.w j.1) (𝔣.w j.1) A} {n : 𝔣.Mat fun _ => A} (k : ∀ j, ∃ z : Matrix (𝔣.w j.1) (𝔣.w j.1) A, m j = n j.1 + V.p j • z) (q) : (h.action 𝔣).op m q = q * (χ (inside G 𝔣 n)).unop := (h.exists_action 𝔣).choose_spec.2 m n (.of_forall k) q

theorem Sees.op_lift (n : 𝔣.Mat _) (q) : (h.action 𝔣).op (n ·.1) q = q * (χ (inside G 𝔣 n)).unop := h.op 𝔣 (fun _ => ⟨0, by simp⟩) q

theorem Sees.kills : (h.action 𝔣).Kills (V.p ·) := LinearMap.ext fun q => (h.op 𝔣 (n := 0) (fun _ => ⟨1, by simp [Nat.cast_smul_eq_nsmul]⟩) q).trans (by simp)

theorem Sees.exists_power {S : Blocks} (L : Layout S G) (v w : List ℕ) : ∃ σ : ∀ j : V.I, (L.power (v ++ w)).w j.1 ≃ (L.power v).w j.1 × (L.power w).w j.1,
    ∀ m, (h.action (L.power (v ++ w))).op (fun j => (m j ⊗ₖ 1).submatrix (σ j) (σ j)) = (h.action (L.power v)).op m := by
  have (i : _) : ∃ σ : (L.power (v ++ w)).w i ≃ (L.power v).w i × (L.power w).w i, ∀ x : G.Ω i, σ ((L.power (v ++ w)).head x) = ((L.power v).mul (L.power w)).head x ∧
      (L.power (v ++ w)).tail x = ((L.power v).mul (L.power w)).tail x := by
    induction v with
    | nil => exact ⟨(Equiv.punitProd _).symm, fun _ => ⟨rfl, rfl⟩⟩
    | cons _ _ ih =>
      obtain ⟨σ, h⟩ := ih
      exact ⟨((Equiv.refl _).prodCongr σ).trans (Equiv.prodAssoc ..).symm, fun x => ⟨congr((Equiv.prodAssoc ..).symm (L.frame.head x, $((h _).1))), (h _).2⟩⟩
  choose σ eq using this
  refine ⟨(σ ·.1), fun m => LinearMap.ext fun q => ?_⟩
  obtain ⟨n, k⟩ := V.exists_lift (P := fun i => Matrix ((L.power v).w i) ((L.power v).w i) A) m
  rw [h.op _ k, h.op _ (n := fun i => (n i ⊗ₖ 1).submatrix (σ i) (σ i)) fun j => have ⟨z, k⟩ := k j
    ⟨(z ⊗ₖ 1).submatrix (σ j.1) (σ j.1), by rw [k, Matrix.add_kronecker, Matrix.smul_kronecker]; rfl⟩]
  refine congrArg (fun x => q * (χ x).unop) (Subtype.ext (.trans (congrArg G.act (funext₃ fun i x y => ?_)) (G.mat_left (L.power v) (L.power w) n)))
  simp only [Contract.Frame.ker, Matrix.submatrix_apply, (eq i x).1, (eq i y).1]
  exact @if_congr _ _ _ (_) (_) _ _ _ _ (Eq.congr (eq i x).2 (eq i y).2) rfl rfl

end Primes
end GaussianVarieties.Fibre
