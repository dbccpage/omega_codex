import Gln.GaussianModel.Varieties.Contraction.Tensor
import Mathlib.LinearAlgebra.Dual.BaseChange

noncomputable section
namespace GaussianVarieties.Contract
open Filter Matrix TensorProduct Submodule Module
open scoped Kronecker
set_option linter.unusedSectionVars false

local notation "ℚ̄" => AlgebraicClosure ℚ

variable {A Λ : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] {G : Local A} [Ring Λ]
  {B T P : G.I → Type} [∀ i, Ring (B i)] [∀ i, Algebra A (B i)] [∀ i, Ring (T i)] [∀ i, Algebra A (T i)]
  [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)] [∀ i, Module (T i) (P i)] [∀ i, IsScalarTower A (T i) (P i)]
  {𝔣 𝔤 : G.Frame} [G.Has 𝔣] [G.Has 𝔤] {𝓑 : Bounds A B} {𝒯 : Bounds A T} {H : ∀ i, Submodule A (B i)} {K : ∀ i, Submodule A (T i)}

theorem tens₂_mul {B T : Type} [Ring B] [Algebra A B] [Ring T] [Algebra A T] {H H' : Submodule A B} {K K' : Submodule A T} :
    tens₂ H K * tens₂ H' K' ≤ tens₂ (H * H') (K * K') := by
  rw [tens₂, tens₂, map₂_eq_span_image2, map₂_eq_span_image2, span_mul_span, span_le]
  rintro _ ⟨_, ⟨a, h, b, k, rfl⟩, _, ⟨c, h', d, k', rfl⟩, rfl⟩
  simpa using apply_mem_map₂ (TensorProduct.mk A B T) (mul_mem_mul h h') (mul_mem_mul k k')

def Bounds.tens {I : Type} {B T : I → Type} [∀ i, Ring (B i)] [∀ i, Algebra A (B i)] [∀ i, Ring (T i)] [∀ i, Algebra A (T i)] (𝓑 : Bounds A B) (𝒯 : Bounds A T) :
    Bounds A fun i => B i ⊗[A] T i where
  Adm L := ∃ H K, 𝓑.Adm H ∧ 𝒯.Adm K ∧ ∀ i, L i ≤ tens₂ (H i) (K i)
  one := ⟨1, 1, 𝓑.one, 𝒯.one, fun _ => one_le.2 (apply_mem_map₂ _ (one_le.1 le_rfl) (one_le.1 le_rfl))⟩
  mul := fun ⟨_, _, a, b, h⟩ ⟨_, _, c, d, k⟩ => ⟨_, _, 𝓑.mul a c, 𝒯.mul b d, fun i => (mul_le_mul' (h i) (k i)).trans tens₂_mul⟩
  mono := fun ⟨_, _, a, b, h⟩ k => ⟨_, _, a, b, fun i => (k i).trans (h i)⟩

theorem Bounds.adm_tens (a : 𝓑.Adm H) (b : 𝒯.Adm K) : (𝓑.tens 𝒯).Adm fun i => tens₂ (H i) (K i) := ⟨_, _, a, b, fun _ => le_rfl⟩

def coefs (l : Cov P 𝔣) (v : Vec P 𝔣 𝒯) (m : 𝔤.Mat fun i => B i ⊗[A] T i) : (𝔣.mul 𝔤).Mat B := fun i => .of fun p q => coef (l i p.1) (v.1 i q.1) (m i p.2 q.2)

variable {m n : 𝔤.Mat fun i => B i ⊗[A] T i}

theorem Entries.coefs (h : Entries (fun i => tens₂ (H i) (K i)) m) {l} {v : Vec P 𝔣 𝒯} : Entries H (coefs l v m) := fun i _ _ => coef_mem _ _ (h i _ _)

theorem Entries.mono {H'} {m : 𝔤.Mat B} (h : Entries H m) (l : ∀ i, H i ≤ H' i) : Entries H' m := fun i p q => l i (h i p q)

namespace Local
open Value

namespace Mod
variable (M M' : G.Mod Λ 𝓑) {N N' : Submodule Λ M}

theorem act_expand {J : Type} [Fintype J] {m : (𝔣.mul 𝔤).Mat B} {c : J → (𝔣.mul 𝔤).Mat B} {r : J → 𝔣.Mat fun _ => A} (a : 𝓑.Adm H) (h : ∀ j, Entries H (c j)) :
    ((∀ i p q, m i p q = ∑ j, ∑ u, r j i u q.1 • c j i p (u, q.2)) → M.act (Frame.ker _ m) = ∑ j, M.act (Frame.ker _ (c j)) * M.op (G.mat 𝔣 (r j))) ∧
    ((∀ i p q, m i p q = ∑ j, ∑ u, r j i p.1 u • c j i (u, p.2) q) → M.act (Frame.ker _ m) = ∑ j, M.op (G.mat 𝔣 (r j)) * M.act (Frame.ker _ (c j))) := by
  simp only [← G.mat_left 𝔣 𝔤, ← M.act_scalar, ← M.act_mul a 𝓑.one (h _) (.scalar _), ← M.act_mul 𝓑.one a (.scalar _) (h _)]
  rw [← M.act_sum _ (𝓑.mul a 𝓑.one) fun j => (h j).mul (.scalar _), ← M.act_sum _ (𝓑.mul 𝓑.one a) fun j => .mul (.scalar _) (h j)]
  constructor <;> intro e <;> congr 2 <;> ext i p q <;>
    simp [e, Matrix.sum_apply, mul_apply, Fintype.sum_prod_type, one_apply, Algebra.algebraMap_eq_smul_one, ite_smul]

theorem persists {J κ : Type} [Fintype J] [Fintype κ] (q : J → M) (v : J → Vec P 𝔣 𝒯) (ω : κ → ℚ̄) (D : ∀ i, Submodule A (κ → Dual A (P i)))
    (a : 𝓑.Adm H) (maps : M.Maps H N N') (e : Entries (fun i => tens₂ (H i) (K i)) m)
    (h : ∀ l : κ → Cov P 𝔣, (∀ i u, (l · i u) ∈ D i) → ∑ k, M.scalar (ω k) (M.eval (l k) (∑ j, M.pure (v j) (q j))) ∈ N)
    (l : κ → Cov P 𝔣) (d : ∀ i u, ∀ t ∈ K i, (l · i u ∘ₗ Algebra.lsmul A A (P i) t) ∈ D i) :
    ∑ k, M.scalar (ω k) (∑ j, M.act (Frame.ker _ (coefs (l k) (v j) m)) (q j)) ∈ N' := by
  let f i : (κ → Dual A (P i)) →ₗ[A] (κ × J) × 𝔣.w i → A := .pi fun x => LinearMap.applyₗ ((v x.1.2).1 i x.2) ∘ₗ .proj x.1.1
  choose g s using fun i => exists_span_eq (N := (D i).map (f i)) (le_top.trans (Pi.basisFun A _).span_eq.ge)
  choose L mem eq using fun i x => (s i).le (subset_span ⟨x, rfl⟩)
  choose c mc ec using fun i (p : 𝔣.w i × 𝔤.w i) z => exists_coef (e i p.2 z) (fun x : (κ × J) × _ => l x.1.1 i p.1) (fun x => (v x.1.2).1 i x.2) (g i) fun t k =>
    ((mem_span_range_iff_exists_fun A).1 ((s i).ge ⟨_, d i p.1 t k, rfl⟩)).imp fun _ e x => by simpa [f, mul_comm] using (congrFun e x).symm
  let C y : (𝔣.mul 𝔤).Mat B := fun i => .of fun p q => c i p q.2 (y, q.1)
  have en y : Entries H (C y) := fun _ _ _ => mc ..
  have ex k j := (M.act_expand (m := coefs (l k) (v j) m) (r := fun y => pair (fun i u => L i (y, u) k) (v j).1) a en).1 fun i p q =>
    (ec i p q.2 ((k, j), q.1)).trans (by simp only [← eq]; exact Fintype.sum_prod_type _)
  convert N'.sum_mem (t := .univ) fun y _ => maps (en y) _ (h (fun k i u => L i (y, u) k) fun i u => mem i _) using 1
  simp only [ex, map_sum, LinearMap.sum_apply, M.act_comm a (en _), eval_pure, End.mul_apply]
  exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

variable (P 𝔣 𝒯) in
def tensAct (k : ∀ i, G.Ω i → G.Ω i → B i ⊗[A] T i) : End Λ (M.Tens P 𝔣 𝒯) := Classical.epsilon fun L => ∀ l v q,
  M.eval l (L (M.pure v q)) = M.act (fun i x y => coef (l i (𝔣.head x)) (v.1 i (𝔣.head y)) (k i (𝔣.tail x) (𝔣.tail y))) q

theorem exists_expand (a : 𝓑.Adm H) (b : 𝒯.Adm K) (e : Entries (fun i => tens₂ (H i) (K i)) m) (v : Vec P 𝔣 𝒯) :
    ∃ (J : Type) (_ : Fintype J) (w : J → Vec P 𝔣 𝒯) (c : J → (𝔣.mul 𝔤).Mat B), (∀ j, Entries H (c j)) ∧
      (∀ l q, M.act (Frame.ker _ (coefs l v m)) q = M.eval l (∑ j, M.pure (w j) (M.act (Frame.ker _ (c j)) q))) ∧
      ∀ l n, coefs l v (n * m) = ∑ j, coefs l (w j) n * c j := by
  obtain ⟨J, _, w, s⟩ := v.exists_span b
  choose c mc ec using fun i y (q : 𝔣.w i × 𝔤.w i) => exists_coef (e i y q.2) id (fun _ => v.1 i q.1) (fun (j : J × _) l => l ((w j.1).1 i j.2)) fun t k =>
    ((mem_span_range_iff_exists_fun A).1 (s i q.1 t k)).imp fun _ e l => by simp [← e, mul_comm]
  let C j : (𝔣.mul 𝔤).Mat B := fun i => .of fun p q => c i p.2 q (j, p.1)
  have en y : Entries H (C y) := fun _ _ _ => mc ..
  refine ⟨J, ‹_›, w, C, en, fun l q => ?_, fun l n => ?_⟩
  · rw [(M.act_expand (m := coefs l v m) (r := fun j => pair l (w j).1) a en).2 fun i p q => (ec i p.2 q _).trans (Fintype.sum_prod_type _)]; simp
  · ext i p q
    simp only [coefs, Pi.mul_apply, mul_apply, of_apply, map_sum, coef_mul (ec i _ q), Finset.sum_apply, Matrix.sum_apply]
    rw [Finset.sum_comm]; simp [Fintype.sum_prod_type, C]

theorem eval_act {L} (a : (𝓑.tens 𝒯).Adm L) (e : Entries L m) (l v q) :
    M.eval l (M.tensAct P 𝔣 𝒯 (𝔤.ker m) (M.pure v q)) = M.act (Frame.ker _ (coefs l v m)) q := by
  obtain ⟨H, K, a, b, le⟩ := a
  replace e := e.mono le
  have k (l : Cov P 𝔣) (v : Vec P 𝔣 𝒯) : (fun i x y => coef (l i (𝔣.head x)) (v.1 i (𝔣.head y)) (𝔤.ker m i (𝔣.tail x) (𝔣.tail y))) = Frame.ker _ (coefs l v m) := by
    ext; simp only [Frame.ker]; split_ifs <;> simp [coefs]
  simp only [tensAct, k]
  refine Classical.epsilon_spec (p := fun L : End Λ _ => ∀ l v q, M.eval l (L (M.pure v q)) = M.act (Frame.ker _ (coefs l v m)) q) ?_ l v q
  obtain ⟨L, h⟩ := exists_lift (Q := M.toValue) (fun v : Vec P 𝔣 𝒯 => .pi fun l => M.act (Frame.ker _ (coefs l v m))) fun J _ v q z => funext fun l => by
    simpa using M.persists (κ := Unit) (N := ⊥) (N' := ⊥) q v 1 ⊤ a (by simp +contextual [Maps]) e (by simp [z]) (fun _ => l) (by simp)
  refine ⟨L.codRestrict (M.total P 𝔣 𝒯).range fun s => ?_, fun l v q => congrFun (h v q) l⟩
  induction s using Tens.induction with
  | zero => simp
  | add _ _ a b => rw [map_add]; exact add_mem a b
  | pure v q =>
    obtain ⟨J, _, w, c, -, k, -⟩ := M.exists_expand a b e v
    exact ((h v q).trans (funext (k · q))).symm.subst (motive := (· ∈ _)) (∑ j, M.pure (w j) _ : M.Tens P 𝔣 𝒯).2

variable (P 𝔣 𝒯) in
abbrev tens : G.Mod Λ (𝓑.tens 𝒯) where
  toValue := M.toValue.tens P 𝔣 𝒯
  act := M.tensAct P 𝔣 𝒯
  act_add {𝔤 _ L m n} a h k := by
    ext s l
    induction s using Tens.induction with
    | pure v q =>
      have ⟨H, K, b, _, le⟩ := a
      rw [M.eval_act a (m := m + n) fun i p q => add_mem (h i p q) (k i p q), show coefs l v (m + n) = coefs l v m + coefs l v n by ext; simp [coefs],
        M.act_add b (h.mono le).coefs (k.mono le).coefs]
      simp [M.eval_act a, h, k]
    | _ => simp only [map_add, map_zero, *]
  act_mul {𝔤 _ L L' m n} a a' h k := by
    ext s l
    induction s using Tens.induction with
    | pure v q =>
      have ⟨H, K, b, _, le⟩ := a
      have ⟨H', K', b', d, le'⟩ := a'
      obtain ⟨J, _, w, c, en, x, y⟩ := M.exists_expand b' d (k.mono le') v
      rw [M.eval_act (Bounds.mul _ a a') (h.mul k), y, M.act_sum _ (𝓑.mul b b') fun j => (h.mono le).coefs.mul (en j), End.mul_apply,
        Tens.ext fun l => (M.eval_act a' k l v q).trans (x l q)]
      simp [M.eval_act a h, M.act_mul b b' (h.mono le).coefs (en _)]
    | _ => simp only [map_add, map_zero, *]
  act_scalar {𝔤 _} m := by
    ext s l
    induction s using Tens.induction with
    | pure v q =>
      rw [M.eval_act (𝓑.tens 𝒯).one (.scalar m), eval_op, eval_pure, ← End.mul_apply, ← map_mul, ← mat_kronecker, ← M.act_scalar]
      congr 3; ext; simp [coefs, Algebra.TensorProduct.algebraMap_apply, Algebra.smul_def, pair]
    | _ => simp only [map_add, map_zero, *]
  act_shift {𝔤 _ L m} a h x s := Tens.ext fun l => by
    induction s using Tens.induction with
    | pure v q =>
      have ⟨H, K, b, _, le⟩ := a
      rw [eval_op, op_pure, M.eval_act a h, M.eval_act a h]
      exact M.act_shift b (h.mono le).coefs x q
    | _ => simp only [map_add, map_zero, *]

variable {M M'} in
theorem Hom.tens {f} (h : M.Hom M' f) : (M.tens P 𝔣 𝒯).Hom (M'.tens P 𝔣 𝒯) (M.map P 𝔣 𝒯 M'.toValue f) := by
  refine ⟨h.op.tens, fun {𝔤 _ L m} a e s => Tens.ext fun l => ?_⟩
  induction s using Tens.induction with
  | pure v q =>
    have ⟨H, K, b, _, le⟩ := a
    rw [h.op.eval, h.op.pure, M.eval_act a e, M'.eval_act a e, h.act b (e.mono le).coefs]
  | _ => simp only [map_add, map_zero, *]

end Mod

namespace Value
variable (Q : G.Value Λ) {κ : Type} [Fintype κ] (𝔣 𝒯)

def cut (ω : κ → ℚ̄) (D : ∀ i, Submodule A (κ → Dual A (P i))) (N : Submodule Λ Q) : Submodule Λ (Q.Tens P 𝔣 𝒯) :=
  ⨅ (l : κ → Cov P 𝔣) (_ : ∀ i u, (l · i u) ∈ D i), N.comap (∑ k, Q.scalar (ω k) ∘ₗ Q.eval (l k))

variable (P) in
def sub (N : Submodule Λ Q) : Submodule Λ (Q.Tens P 𝔣 𝒯) := ⨅ l, N.comap (Q.eval l)

def part (E : ∀ i, Set (P i)) : Submodule Λ (Q.Tens P 𝔣 𝒯) := ⨅ (l : Cov P 𝔣) (_ : ∀ i u, ∀ p ∈ E i, l i u p = 0), (Q.eval l).ker

def mark [Algebra A ℚ̄] (N : Submodule Λ Q) (E : ∀ i, Set (ℚ̄ ⊗[A] P i)) : Submodule Λ (Q.Tens P 𝔣 𝒯) := ⨅ (n) (ω : Fin n → ℚ̄),
  Q.cut 𝔣 𝒯 ω (fun i => ⨅ x ∈ E i, (∑ k, ω k • (LinearMap.applyₗ' A x ∘ₗ Dual.baseChange ℚ̄ ∘ₗ LinearMap.proj k)).ker) N

variable {Q 𝔣 𝒯} {N : Submodule Λ Q} {s : Q.Tens P 𝔣 𝒯}

theorem mem_cut {ω : κ → ℚ̄} {D} : s ∈ Q.cut 𝔣 𝒯 ω D N ↔ ∀ l : κ → Cov P 𝔣, (∀ i u, (l · i u) ∈ D i) → ∑ k, Q.scalar (ω k) (Q.eval (l k) s) ∈ N := by simp [cut]
theorem mem_sub : s ∈ Q.sub P 𝔣 𝒯 N ↔ ∀ l, Q.eval l s ∈ N := by simp [sub]
theorem mem_part {E} : s ∈ Q.part 𝔣 𝒯 E ↔ ∀ l : Cov P 𝔣, (∀ i u, ∀ p ∈ E i, l i u p = 0) → Q.eval l s = 0 := by simp [part]

theorem mem_mark [Algebra A ℚ̄] {E} : s ∈ Q.mark 𝔣 𝒯 N E ↔ ∀ n (ω : Fin n → ℚ̄) (l : Fin n → Cov P 𝔣),
    (∀ i u, ∀ x ∈ E i, ∑ k, ω k * (l k i u).baseChange ℚ̄ x = 0) → ∑ k, Q.scalar (ω k) (Q.eval (l k) s) ∈ N := by simp [mark, mem_cut]

end Value

namespace Mod
variable {M : G.Mod Λ 𝓑} {N N' : Submodule Λ M} {κ : Type} [Fintype κ] (a : 𝓑.Adm H) (b : 𝒯.Adm K)
include a b

theorem Maps.cut (h : M.Maps H N N') (ω : κ → ℚ̄) {D D' : ∀ i, Submodule A (κ → Dual A (P i))} (d : ∀ i, ∀ l ∈ D' i, ∀ t ∈ K i, (l · ∘ₗ Algebra.lsmul A A (P i) t) ∈ D i) :
    (M.tens P 𝔣 𝒯).Maps (fun i => tens₂ (H i) (K i)) (M.cut 𝔣 𝒯 ω D N) (M.cut 𝔣 𝒯 ω D' N') := fun 𝔤 _ m e s k => mem_cut.2 fun l n => by
  obtain ⟨s, rfl⟩ := lsum_surjective s
  rw [Finsupp.lsum_apply, Finsupp.sum, ← Finset.sum_coe_sort s.support] at k ⊢
  simpa only [map_sum, M.eval_act (Bounds.adm_tens a b) e] using M.persists _ _ ω D a h e (mem_cut.1 k) l fun i u => d i _ (n i u)

theorem Maps.sub (h : M.Maps H N N') : (M.tens P 𝔣 𝒯).Maps (fun i => tens₂ (H i) (K i)) (M.sub P 𝔣 𝒯 N) (M.sub P 𝔣 𝒯 N') := fun 𝔤 _ m e s k => mem_sub.2 fun l => by
  simpa using mem_cut.1 (h.cut a b (1 : Unit → ℚ̄) (D := ⊤) (D' := ⊤) (by simp) e s (by simp [mem_cut, mem_sub.1 k])) (fun _ => l) (by simp)

variable (M) in
theorem maps_part {E E' : ∀ i, Set (P i)} (h : ∀ i, ∀ t ∈ K i, ∀ p ∈ E i, t • p ∈ E' i) :
    (M.tens P 𝔣 𝒯).Maps (fun i => tens₂ (H i) (K i)) (M.part 𝔣 𝒯 E) (M.part 𝔣 𝒯 E') := fun 𝔤 _ m e s k => mem_part.2 fun l z => by
  let D (E : ∀ i, Set (P i)) i : Submodule A (Unit → Dual A (P i)) := ⨅ p ∈ E i, (LinearMap.applyₗ p ∘ₗ LinearMap.proj ()).ker
  have d E i l : l ∈ D E i ↔ ∀ p ∈ E i, l () p = 0 := by simp [D]
  simpa using mem_cut.1 (Maps.cut (N := ⊥) (N' := ⊥) a b (by simp +contextual [Maps]) 1 (D := D E) (D' := D E')
    (fun i l n t m => (d ..).2 fun p k => (d ..).1 n _ (h i t m p k)) e s
    (mem_cut.2 fun l n => by simpa using mem_part.1 k _ fun i u => (d ..).1 (n i u))) (fun _ => l) fun i u => (d ..).2 (z i u)

theorem Maps.mark [Algebra A ℚ̄] (h : M.Maps H N N') {E : ∀ i, Set (ℚ̄ ⊗[A] P i)} (k : ∀ i, ∀ t ∈ K i, ∀ x ∈ E i, (Algebra.lsmul A A (P i) t).lTensor ℚ̄ x ∈ E i) :
    (M.tens P 𝔣 𝒯).Maps (fun i => tens₂ (H i) (K i)) (M.mark 𝔣 𝒯 N E) (M.mark 𝔣 𝒯 N' E) := fun 𝔤 _ m e s n => by
  simp only [Value.mark, Submodule.mem_iInf] at n ⊢
  refine fun r ω => h.cut a b ω (fun i l z t mem => ?_) e s (n r ω)
  have c (l : Dual A (P i)) x : Dual.baseChange ℚ̄ (l ∘ₗ Algebra.lsmul A A (P i) t) x = l.baseChange ℚ̄ ((Algebra.lsmul A A (P i) t).lTensor ℚ̄ x) := by
    induction x <;> simp [*]
  simp only [Submodule.mem_iInf] at z ⊢
  exact fun x m => by simpa [c] using z _ (k i t mem x m)

end Mod
end Local
end GaussianVarieties.Contract
