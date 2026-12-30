import Gln.GaussianModel.Varieties.Contraction.LocalOperators

noncomputable section
namespace GaussianVarieties.Contract
open Filter Matrix TensorProduct Submodule Module
open scoped Kronecker
set_option linter.unusedSectionVars false

variable {A Λ : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] {G : Local A} [Ring Λ]

theorem exists_span_eq {P J : Type} [AddCommGroup P] [Module A P] [Fintype J] {N : Submodule A P} {v : J → P} (h : N ≤ span A (.range v)) :
    ∃ e : J → P, span A (.range e) = N := by
  let f := Fintype.linearCombination A v
  obtain ⟨n, b⟩ := (N.comap f).basisOfPid (Pi.basisFun A J)
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le ((Pi.basisFun A J).card_le_card_of_submodule _ b)
  refine ⟨Function.extend j (fun k => f (b k)) 0, le_antisymm (span_le.2 (Set.range_subset_iff.2 fun k => ?_)) fun x m => ?_⟩
  · classical rw [Function.extend_def]; split_ifs; exacts [(b _).2, N.zero_mem]
  · obtain ⟨c, rfl⟩ := (Fintype.range_linearCombination A v).ge (h m)
    have := congrArg (fun x : N.comap f => f x) (b.sum_repr ⟨c, m⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, map_sum, map_smul] at this
    exact this ▸ sum_mem fun k _ => smul_mem _ _ (subset_span ⟨j k, j.injective.extend_apply ..⟩)

section
variable {B T P : Type} [Ring B] [Algebra A B] [Ring T] [Algebra A T] [AddCommGroup P] [Module A P] [Module T P] [IsScalarTower A T P]

def coef (l : Dual A P) (v : P) : B ⊗[A] T →ₗ[A] B := TensorProduct.rid A B ∘ₗ (l ∘ₗ LinearMap.smulRight .id v).lTensor B

@[simp] theorem coef_tmul (l : Dual A P) (v) (b : B) (t : T) : coef l v (b ⊗ₜ t) = l (t • v) • b := rfl

abbrev tens₂ (H : Submodule A B) (K : Submodule A T) : Submodule A (B ⊗[A] T) := map₂ (TensorProduct.mk A B T) H K

theorem coef_mem {H : Submodule A B} {K : Submodule A T} (l : Dual A P) (v) {n} (h : n ∈ tens₂ H K) : coef l v n ∈ H :=
  (map₂_le (r := H.comap (coef l v))).2 (fun _ m _ _ => H.smul_mem _ m) h

theorem exists_coef {H : Submodule A B} {K : Submodule A T} {n} (m : n ∈ tens₂ H K) {X J : Type} [Fintype J] (l : X → Dual A P) (v : X → P) (e : J → X → A)
    (h : ∀ t ∈ K, ∃ a : J → A, ∀ x, l x (t • v x) = ∑ j, e j x * a j) : ∃ c : J → B, (∀ j, c j ∈ H) ∧ ∀ x, coef (l x) (v x) n = ∑ j, e j x • c j := by
  rw [tens₂, map₂_eq_span_image2] at m
  induction m using span_induction with
  | mem _ m =>
    obtain ⟨b, m, t, k, rfl⟩ := m
    obtain ⟨a, h⟩ := h t k
    exact ⟨(a · • b), fun _ => H.smul_mem _ m, by simp [h, Finset.sum_smul, mul_smul]⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨⟨c, m, h⟩, d, n, k⟩ := And.intro a b
    exact ⟨c + d, fun j => add_mem (m j) (n j), by simp [h, k, Finset.sum_add_distrib]⟩
  | smul a _ _ b =>
    obtain ⟨c, m, h⟩ := b
    exact ⟨a • c, fun j => H.smul_mem _ (m j), by simp [h, Finset.smul_sum, smul_comm a]⟩

theorem coef_mul {J : Type} [Fintype J] {n : B ⊗[A] T} {v : P} {e : J → P} {c : J → B} (h : ∀ l : Dual A P, coef l v n = ∑ j, l (e j) • c j) (l : Dual A P) (m) :
    coef l v (m * n) = ∑ j, coef l (e j) m * c j := by
  induction m with
  | add _ _ a b => simp [add_mul, a, b, Finset.sum_add_distrib]
  | tmul b t =>
    have : ∀ n, coef l v (b ⊗ₜ t * n) = b * coef (l ∘ₗ Algebra.lsmul A A P t) v n := fun n => by induction n <;> simp [mul_add, mul_smul, *]
    simp [this, h, Finset.mul_sum]

end

variable {B T P : G.I → Type} [∀ i, Ring (B i)] [∀ i, Algebra A (B i)] [∀ i, Ring (T i)] [∀ i, Algebra A (T i)]
  [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)] [∀ i, Module (T i) (P i)] [∀ i, IsScalarTower A (T i) (P i)] (𝔣 : G.Frame) (𝒯 : Bounds A T)

def Small (s : ∀ i, Set (P i)) : Prop := ∃ (J : Type) (_ : Fintype J) (v : ∀ i, J × 𝔣.w i → P i), ∀ i, s i ⊆ span A (.range (v i))

variable (P) in
def Vec := {v : ∀ i, 𝔣.w i → P i // ∀ K, 𝒯.Adm K → Small 𝔣 fun i => {p | ∃ t ∈ K i, ∃ u, t • v i u = p}}

variable (P) in
abbrev Cov := ∀ i, 𝔣.w i → Dual A (P i)

variable {𝔣 𝒯}

def pair (l : Cov P 𝔣) (v : ∀ i, 𝔣.w i → P i) : 𝔣.Mat fun _ => A := fun i => .of fun p q => l i p (v i q)

theorem Vec.exists_span (v : Vec P 𝔣 𝒯) {K} (a : 𝒯.Adm K) :
    ∃ (J : Type) (_ : Fintype J) (e : J → Vec P 𝔣 𝒯), ∀ i u, ∀ t ∈ K i, t • v.1 i u ∈ span A (.range fun j : J × _ => (e j.1).1 i j.2) := by
  obtain ⟨J, _, e, h⟩ := v.2 K a
  choose e h using fun i => exists_span_eq (span_le.2 (h i))
  refine ⟨J, ‹_›, fun j => ⟨fun i u => e i (j, u), fun K' a' => ?_⟩, fun i u t m => (h i).ge (subset_span ⟨t, m, u, rfl⟩)⟩
  obtain ⟨J', _, e', k⟩ := v.2 _ (𝒯.mul a' a)
  refine ⟨J', ‹_›, e', ?_⟩
  rintro i _ ⟨t, m, u, rfl⟩
  refine (span_le (p := (span A _).comap (Algebra.lsmul A A (P i) t))).2 ?_ ((h i).le (subset_span ⟨(j, u), rfl⟩))
  rintro _ ⟨t', m', u, rfl⟩
  exact k i ⟨_, mul_mem_mul m m', u, mul_smul ..⟩

namespace Local.Value
variable [G.Has 𝔣] (Q Q' : G.Value Λ)

variable (P 𝔣 𝒯) in
def total : (Vec P 𝔣 𝒯 →₀ Q) →ₗ[Λ] Cov P 𝔣 → Q := Finsupp.lsum ℕ fun v => .pi fun l => Q.op (G.mat 𝔣 (pair l v.1))

variable (P 𝔣 𝒯) in
def Tens : Type := (Q.total P 𝔣 𝒯).range deriving AddCommGroup, Module Λ

def eval (l : Cov P 𝔣) : Q.Tens P 𝔣 𝒯 →ₗ[Λ] Q := .proj l ∘ₗ (Q.total P 𝔣 𝒯).range.subtype

def pure (v : Vec P 𝔣 𝒯) : Q →ₗ[Λ] Q.Tens P 𝔣 𝒯 := (Q.total P 𝔣 𝒯).rangeRestrict ∘ₗ Finsupp.lsingle v

@[simp] theorem eval_pure (l) (v : Vec P 𝔣 𝒯) (q) : Q.eval l (Q.pure v q) = Q.op (G.mat 𝔣 (pair l v.1)) q := congrFun (Finsupp.lsum_single ℕ ..) l

variable {Q Q'}

@[ext] theorem Tens.ext {s t : Q.Tens P 𝔣 𝒯} (h : ∀ l, Q.eval l s = Q.eval l t) : s = t := Subtype.ext (funext h)

theorem lsum_surjective : Function.Surjective (Finsupp.lsum ℕ (Q.pure (P := P) (𝔣 := 𝔣) (𝒯 := 𝒯))) := by
  rw [show Finsupp.lsum ℕ Q.pure = (Q.total P 𝔣 𝒯).rangeRestrict from (Finsupp.lsum ℕ).apply_symm_apply _]
  exact LinearMap.surjective_rangeRestrict _

@[elab_as_elim] theorem Tens.induction {p : Q.Tens P 𝔣 𝒯 → Prop} (s) (zero : p 0) (pure : ∀ v q, p (Q.pure v q)) (add : ∀ s t, p s → p t → p (s + t)) : p s := by
  obtain ⟨s, rfl⟩ := lsum_surjective s
  exact Finset.sum_induction _ p add zero fun _ _ => pure _ _

theorem eval_congr {l l' : Cov P 𝔣} (h : ∀ᶠ i in G.filter, l i = l' i) (s : Q.Tens P 𝔣 𝒯) : Q.eval l s = Q.eval l' s := by
  induction s using Tens.induction with
  | pure v q => rw [eval_pure, eval_pure, G.mat_congr 𝔣 (h.mono fun i e => by rw [pair, e])]; rfl
  | _ => simp [*]

theorem exists_lift {M : Type} [AddCommGroup M] [Module Λ M] (f : Vec P 𝔣 𝒯 → Q →ₗ[Λ] M)
    (h : ∀ (J : Type) [Fintype J] (v : J → _) (q : J → Q), ∑ j, Q.pure (v j) (q j) = 0 → ∑ j, f (v j) (q j) = 0) :
    ∃ L : Q.Tens P 𝔣 𝒯 →ₗ[Λ] M, ∀ v q, L (Q.pure v q) = f v q := by
  have k : (Finsupp.lsum ℕ Q.pure).ker ≤ (Finsupp.lsum ℕ f).ker := fun s m =>
    (Finset.sum_coe_sort ..).symm.trans (h s.support (↑) (s ·) ((Finset.sum_coe_sort _ fun v => Q.pure v (s v)).trans m))
  refine ⟨liftQ _ _ k ∘ₗ (LinearMap.quotKerEquivOfSurjective _ lsum_surjective).symm.toLinearMap, fun v q => ?_⟩
  rw [← Finsupp.lsum_single ℕ Q.pure, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.quotKerEquivOfSurjective_symm_apply]; simp

theorem exists_map (f : Q →ₗ[Λ] Q') (h : ∀ m q, f (Q.op (G.mat 𝔣 m) q) = Q'.op (G.mat 𝔣 m) (f q)) :
    ∃ L : Q.Tens P 𝔣 𝒯 →ₗ[Λ] Q'.Tens P 𝔣 𝒯, ∀ l s, Q'.eval l (L s) = f (Q.eval l s) := by
  refine (exists_lift (Q'.pure · ∘ₗ f) fun J _ v q z => Tens.ext fun l => ?_).imp fun L e l s => ?_
  · simpa [h] using congrArg (f <| Q.eval l ·) z
  · induction s using Tens.induction <;> simp [*]

variable (P 𝔣 𝒯 Q Q') in
def map (f : Q →ₗ[Λ] Q') : Q.Tens P 𝔣 𝒯 →ₗ[Λ] Q'.Tens P 𝔣 𝒯 := Classical.epsilon fun L => ∀ l s, Q'.eval l (L s) = f (Q.eval l s)

theorem Hom.eval {f} (h : Q.Hom Q' f) (l s) : Q'.eval l (Q.map P 𝔣 𝒯 Q' f s) = f (Q.eval l s) := Classical.epsilon_spec (exists_map f (h.mat 𝔣)) l s

theorem Hom.pure {f} (h : Q.Hom Q' f) (v q) : Q.map P 𝔣 𝒯 Q' f (Q.pure v q) = Q'.pure v (f q) := by ext; simp [h.eval, h.mat 𝔣]

theorem eval_shift (x l s) : Q.eval l (Q.map P 𝔣 𝒯 Q (Q.op (𝔣.shift x)) s) = Q.op (𝔣.shift x) (Q.eval l s) :=
  Classical.epsilon_spec (exists_map _ fun _ => op_comm (G.mat_shift ..).symm) l s

variable (P 𝔣 𝒯 Q)

def tensOp : G.O →+* End Λ (Q.Tens P 𝔣 𝒯) where
  toFun x := Q.map P 𝔣 𝒯 Q (Q.op (𝔣.shift x))
  map_one' := by ext; rw [eval_shift]; simp
  map_zero' := by ext; rw [eval_shift]; simp
  map_mul' _ _ := by ext; simp only [End.mul_apply, eval_shift]; simp
  map_add' _ _ := by ext; rw [eval_shift]; simp [eval_shift]

abbrev tens : G.Value Λ := ⟨Q.Tens P 𝔣 𝒯, Q.tensOp P 𝔣 𝒯⟩

variable {P 𝔣 𝒯 Q}

@[simp] theorem eval_op (x l s) : Q.eval l (Q.tensOp P 𝔣 𝒯 x s) = Q.op (𝔣.shift x) (Q.eval l s) := eval_shift ..

theorem op_pure (x v q) : Q.tensOp P 𝔣 𝒯 x (Q.pure v q) = Q.pure v (Q.op (𝔣.shift x) q) := by ext; simp [op_comm (G.mat_shift ..)]

@[simp] theorem eval_scalar (c l s) : Q.eval l ((Q.tens P 𝔣 𝒯).scalar c s) = Q.scalar c (Q.eval l s) := by simp [scalar]

theorem Hom.tens {f} (h : Q.Hom Q' f) : (Q.tens P 𝔣 𝒯).Hom (Q'.tens P 𝔣 𝒯) (Q.map P 𝔣 𝒯 Q' f) := fun x s =>
  Tens.ext fun l => by simp [h.eval, ← G.spare_shift Has.mem, h _]

end Local.Value
end GaussianVarieties.Contract
