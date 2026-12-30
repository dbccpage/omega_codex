import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.RestrictedTensorProducts.IsotypicModules

set_option autoImplicit false

open Module
open scoped Classical

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.Line
open FlathDecomposition (Simple IsEquivariant₂ Joint)

section
variable {O X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

def typed (a : O → End ℂ X) (R : O → ℂ → Prop) : Submodule ℂ X where
  carrier := {x | ∀ o c, R o c → a o x = c • x}
  add_mem' p q o c r := by rw [map_add, p o c r, q o c r, smul_add]
  zero_mem' o c _ := by rw [map_zero, smul_zero]
  smul_mem' s x p o c r := by rw [map_smul, p o c r, smul_comm]

variable {a : O → End ℂ X} {b : O → End ℂ Y} {R : O → ℂ → Prop}

theorem typed_map {f : Y →ₗ[ℂ] X} (e : IsEquivariant₂ b a f) {y} (h : y ∈ typed b R) : f y ∈ typed a R := fun o c r => by
  rw [← e, h o c r, map_smul]

variable (a R) in
def Projects : Prop := ∃ Q : Set (End ℂ X), (∀ P ∈ Q, (∀ o, P * a o ∈ Q) ∧ ∀ x ∈ typed a R, ∃ c : ℂ, P x = c • x) ∧ ∃ P ∈ Q, ∀ x ∈ typed a R, P x = x

theorem projects {J : Type} (E : X ≃ₗ[ℂ] (J →₀ Y)) (hE : ∀ o x j, E (a o x) j = b o (E x j))
    (h : ∀ y ∈ typed b R, y ≠ 0 → ∀ y' ∈ typed b R, ∃ c : ℂ, y' = c • y) : Projects a R := by
  have t (x) (m : x ∈ typed a R) (j) : E x j ∈ typed b R := typed_map (f := Finsupp.lapply j ∘ₗ E.toLinearMap) (fun o x => hE o x j) m
  by_cases z : ∀ y ∈ typed b R, y = 0
  · refine ⟨Set.univ, fun P _ => ⟨fun _ => trivial, fun x m => ⟨0, ?_⟩⟩, 1, trivial, fun _ _ => rfl⟩
    rw [E.map_eq_zero_iff.1 (Finsupp.ext fun j => z _ (t x m j)), map_zero, smul_zero]
  simp only [not_forall] at z
  obtain ⟨y, m, ne⟩ := z
  obtain ⟨l₀, one⟩ := Module.Projective.exists_dual_eq_one ℂ ne
  let P (l : Dual ℂ Y) : End ℂ X := E.symm.toLinearMap ∘ₗ Finsupp.mapRange.linearMap (l.smulRight y) ∘ₗ E.toLinearMap
  have p (l x j) : E (P l x) j = l (E x j) • y := by simp [P]
  have s (l x) (q : x ∈ typed a R) : P l x = l y • x := E.injective (Finsupp.ext fun j => by
    obtain ⟨c, e⟩ := h y m ne _ (t x q j)
    rw [p, map_smul, Finsupp.smul_apply, e, map_smul, smul_smul, smul_eq_mul, mul_comm])
  refine ⟨Set.range P, ?_, _, ⟨l₀, rfl⟩, fun x q => by rw [s _ x q, one, one_smul]⟩
  rintro _ ⟨l, rfl⟩
  exact ⟨fun o => ⟨l ∘ₗ b o, LinearMap.ext fun x => E.injective (Finsupp.ext fun j => by rw [End.mul_apply, p, p, hE, LinearMap.comp_apply])⟩, fun x q => ⟨_, s l x q⟩⟩

variable (a R) in
def Thin : Prop := ∀ x ∈ typed a R, x ≠ 0 → ∃ N : Submodule ℂ X, (∀ o, ∀ u ∈ N, a o u ∈ N) ∧ x ∉ N ∧ ∀ x' ∈ typed a R, ∃ c : ℂ, x' - c • x ∈ N

theorem Thin.line (h : Thin a R) (s : Simple b) (oc : FlathDecomposition.Occurs b a) : ∀ y ∈ typed b R, y ≠ 0 → ∀ y' ∈ typed b R, ∃ c : ℂ, y' = c • y := by
  obtain ⟨f, ne, e⟩ := oc
  have k (N : Submodule ℂ X) (st : ∀ o, ∀ u ∈ N, a o u ∈ N) (y) (n : f y ∉ N) (u) (m : f u ∈ N) : u = 0 :=
    (s.2 (N.comap f) fun o v q => show f (b o v) ∈ N from (e o v).symm ▸ st o _ q).elim (fun z => z.le m) fun z => (n (z.ge Submodule.mem_top)).elim
  intro y m n y' m'
  obtain ⟨y₀, n₀⟩ := DFunLike.ne_iff.1 ne
  obtain ⟨N, st, o, l⟩ := h _ (typed_map e m) fun z => n (k ⊥ (by rintro o _ rfl; exact map_zero _) y₀ n₀ y z)
  obtain ⟨c, q⟩ := l _ (typed_map e m')
  exact ⟨c, sub_eq_zero.1 (k N st y o _ (by rwa [map_sub, map_smul]))⟩
end

variable {ι X : Type} {O : ι → Type} [AddCommGroup X] [Module ℂ X] {a : ∀ i, O i → End ℂ X} {R : ∀ i, O i → ℂ → Prop}

theorem Thin.projects {Y : Type} [AddCommGroup Y] [Module ℂ Y] {i} {b : O i → End ℂ Y} {R} (h : Thin (a i) R) (J : Joint a) (s : Simple b) (oc : FlathDecomposition.Occurs b (a i)) :
    Projects (a i) R := by
  obtain ⟨_, E, hE⟩ := FlathDecomposition.isotypic ι X Y O a i b J s oc
  exact Line.projects E hE (h.line s oc)

theorem simple (J : Joint a) {S : Set ι} (fin : S.Finite) : (∀ i ∈ S, Projects (a i) (R i)) → ∀ U : Submodule ℂ X, U ≠ ⊥ → (∀ i ∈ S, U ≤ typed (a i) (R i)) →
    (∀ i ∉ S, ∀ o, ∀ u ∈ U, a i o u ∈ U) → ∀ x, (∀ i ∈ S, x ∈ typed (a i) (R i)) → x ∈ U := by
  induction S, fin using Set.Finite.induction_on with
  | empty => exact fun _ U ne _ st x _ => ((J.2.2 U fun p => st p.1 id p.2).resolve_left ne).ge Submodule.mem_top
  | @insert w S n _ ih =>
    intro pr U ne ty st x hx
    obtain ⟨Q, hQ, P₀, m₀, fix⟩ := pr w (.inl rfl)
    let U' : Submodule ℂ X := (⨅ i ∈ S, typed (a i) (R i)) ⊓ ⨅ (β : End ℂ X) (_ : ∀ o, Commute β (a w o)) (_ : ∀ u ∈ U, β u ∈ U) (P ∈ Q), U.comap (P * β)
    have mem (u) : u ∈ U' ↔ (∀ i ∈ S, u ∈ typed (a i) (R i)) ∧ ∀ β : End ℂ X, (∀ o, Commute β (a w o)) → (∀ u ∈ U, β u ∈ U) → ∀ P ∈ Q, P (β u) ∈ U := by
      simp only [U', Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap, End.mul_apply]
    have le : U ≤ U' := fun u m => (mem u).2 ⟨fun i q => ty i (.inr q) m, fun β _ k P q => by
      obtain ⟨c, e⟩ := (hQ P q).2 _ (ty w (.inl rfl) (k u m))
      exact e ▸ U.smul_mem c (k u m)⟩
    have := ih (fun i q => pr i (.inr q)) U' (fun z => ne (le_bot_iff.1 (le.trans_eq z))) (fun i q u m => ((mem u).1 m).1 i q) (fun i q o u m => ?_) x fun i q => hx i (.inr q)
    · exact fix x (hx w (.inl rfl)) ▸ ((mem x).1 this).2 1 (fun _ => .one_left _) (fun _ => id) P₀ m₀
    obtain ⟨t, g⟩ := (mem u).1 m
    refine (mem _).2 ⟨fun j r => typed_map (fun o' y => LinearMap.congr_fun (J.1 i j (fun e => q (e ▸ r)) o o') y) (t j r), fun β c k P r => ?_⟩
    by_cases e : i = w
    · subst e
      rw [show β (a i o u) = a i o (β u) from LinearMap.congr_fun (c o) u]
      exact g β c k _ ((hQ P r).1 o)
    · exact g (β * a i o) (fun o' => (c o').mul_left (J.1 i w e o o')) (fun v m => k _ (st i (fun z => z.elim e q) o v m)) P r

end MainClauses.ArithmeticGeometry.Congruence.Line
