import Gln.GaussianModel.QuaternionForms.Length.Gauge
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Tactic

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open QuaternionForms Finset
open scoped ENNReal

variable {R : Type} [Ring R] (G : Gauge R) {e k m n j T : ℕ} {α β : Fin (e + 1) → ℕ} {A B : Finset (Fin (e + 1) → ℕ)}

theorem sum_steps {M ι κ : Type} [AddCommGroup M] [Module R M] [LinearOrder κ] [DecidableLT κ] {o : ι → κ} (inj : o.Injective) (f : ι → Submodule R M) (N) (A : Finset ι) :
    ∑ a ∈ A, G (f a) ({b ∈ A | o b < o a}.sup f ⊔ N) = G (A.sup f) N := by
  classical
  induction A using Finset.induction_on_max_value o with
  | empty => simp
  | insert a s n l ih =>
    rw [sum_insert n, sup_insert, sup_comm (f a), G.sup_left, add_comm, ← ih, filter_insert, ite_eq_right (lt_irrefl _),
      filter_true_of_mem fun b m => (l b m).lt_of_ne (inj.ne (ne_of_mem_of_not_mem m n))]
    exact congrArg (· + _) (sum_congr rfl fun b m => by rw [filter_insert, ite_eq_right (l b m).not_gt])

variable (e) in
def mons (m : ℕ) : Finset (Fin (e + 1) → ℕ) := Nat.antidiagonalTuple (e + 1) m

@[simp] theorem mem_monomials₂ : α ∈ mons e m ↔ ∑ i, α i = m := Nat.mem_antidiagonalTuple

theorem add_mem_monomials (a : α ∈ mons e m) (b : β ∈ mons e j) : α + β ∈ mons e (m + j) := by simp_all [sum_add_distrib]

theorem sub_mem_monomials (a : α ∈ mons e m) (b : β ∈ mons e j) (l : β ≤ α) : j ≤ m ∧ α - β ∈ mons e (m - j) := by
  rw [mem_monomials₂] at *; subst a b
  exact ⟨sum_le_sum fun i _ => l i, sum_tsub_distrib _ fun i _ => l i⟩

variable (R e) in
structure Graded where
  obj : ℕ → Type
  [group : ∀ n, AddCommGroup (obj n)]
  [module : ∀ n, Module R (obj n)]
  mul (a b : ℕ) (α : Fin (e + 1) → ℕ) : obj a →ₗ[R] obj b
  one (a : ℕ) : mul a a 0 = .id
  comp {a b c m j : ℕ} {α β : Fin (e + 1) → ℕ} : α ∈ mons e m → β ∈ mons e j → a + m = b → b + j = c → mul b c β ∘ₗ mul a b α = mul a c (α + β)

attribute [instance] Graded.group Graded.module

namespace Graded

variable (V : Graded R e)

def span (A : Finset (Fin (e + 1) → ℕ)) (n : ℕ) (Y : Submodule R (V.obj k)) : Submodule R (V.obj n) := A.sup fun α => Y.map (V.mul k n α)

def gen (n : ℕ) (Y : Submodule R (V.obj k)) : Submodule R (V.obj n) := if k ≤ n then V.span (mons e (n - k)) n Y else ⊥

def Keeps (N : ∀ n, Submodule R (V.obj n)) : Prop := ∀ ⦃a b m α⦄, α ∈ mons e m → a + m = b → (N a).map (V.mul a b α) ≤ N b

variable {V} {Y : Submodule R (V.obj k)} {N : ∀ n, Submodule R (V.obj n)}

theorem gen_eq (h : k + m = n) : V.gen n Y = V.span (mons e m) n Y := by simp [gen, ← h]

@[simp] theorem gen_self : V.gen k Y = Y := by simp [gen, span, mons, Nat.antidiagonalTuple_zero_right, V.one]

theorem le_span (a : α ∈ A) : Y.map (V.mul k n α) ≤ V.span A n Y := le_sup (f := fun α => Y.map (V.mul k n α)) a

theorem span_mono (l : A ⊆ B) : V.span A n Y ≤ V.span B n Y := sup_mono l

theorem map_span {n'} (a : A ⊆ mons e m) (b : β ∈ mons e j) (h : k + m = n) (l : n + j = n') :
    (V.span A n Y).map (V.mul n n' β) = V.span (A.image (· + β)) n' Y := by
  rw [span, span, sup_image, apply_sup_eq_sup_comp (Submodule.map _) (fun _ _ => Submodule.map_sup ..) (Submodule.map_bot _)]
  exact sup_congr rfl fun α i => by simp only [Function.comp, ← Submodule.map_comp, V.comp (a i) b h l]

theorem Keeps.sup {N'} (h : V.Keeps N) (k : V.Keeps N') : V.Keeps fun n => N n ⊔ N' n :=
  fun _ _ _ _ a b => (Submodule.map_sup ..).trans_le (sup_le_sup (h a b) (k a b))

theorem keeps_gen (Y : Submodule R (V.obj k)) : V.Keeps (V.gen · Y) := fun a b m α h l => by
  obtain p | p := le_or_gt k a
  · obtain ⟨j, rfl⟩ := exists_add_of_le p
    dsimp only
    rw [gen_eq rfl, map_span subset_rfl h rfl l, gen_eq (m := j + m) (by omega)]
    exact span_mono (image_subset_iff.2 fun _ i => add_mem_monomials i h)
  · simp [gen, p.not_ge]

theorem Keeps.gen_le (h : V.Keeps N) (l : Y ≤ N k) : V.gen n Y ≤ N n := by
  unfold gen; split
  exacts [Finset.sup_le fun _ i => (Submodule.map_mono l).trans (h i (by omega)), bot_le]

theorem Keeps.exists_lead (h : V.Keeps N) (Y : Submodule R (V.obj k)) (T : ℕ) : ∃ u ≤ G Y (N k),
    (∀ ⦃m n A⦄, m ≤ T → k + m = n → A ⊆ mons e m → #A * u ≤ G (V.span A n Y) (N n)) ∧
    ∀ ⦃m n⦄, k + (m + (e + 1) * T) = n → G (V.gen n Y) (N n) ≤ #(mons e m) * u + (#(mons e (m + (e + 1) * T)) - #(mons e m) : ℕ) * G Y (N k) := by
  have : DecidableLT (Lex (Fin (e + 1) → ℕ)) := Classical.decRel _
  let c (m n α) := G (Y.map (V.mul k n α)) (V.span {β ∈ mons e m | toLex β < toLex α} n Y ⊔ N n)
  have top {m n α} (a : α ∈ mons e m) (p : k + m = n) : c m n α ≤ G Y (N k) := (G.anti_right ((h a p).trans le_sup_right)).trans (G.map_le ..)
  have anti {m n m' n' α α'} (a : α ∈ mons e m) (b : α' ∈ mons e m') (l : α ≤ α') (p : k + m = n) (q : k + m' = n') : c m' n' α' ≤ c m n α := by
    obtain ⟨i, d⟩ := sub_mem_monomials b a l
    have r : n + (m' - m) = n' := by omega
    refine le_trans (G.mono (le_of_eq ?_) ?_) (G.map_le (V.mul n n' (α' - α)) _ _)
    · rw [← Submodule.map_comp, V.comp a d p r, add_tsub_cancel_of_le l]
    rw [Submodule.map_sup, map_span (filter_subset ..) d p r]
    refine sup_le_sup (span_mono (image_subset_iff.2 fun β o => ?_)) (h d r)
    rw [mem_filter] at o ⊢
    refine ⟨Nat.add_sub_cancel' i ▸ add_mem_monomials o.1 d, ?_⟩
    conv_rhs => rw [← add_tsub_cancel_of_le l]
    exact add_lt_add_left (α := Lex (Fin (e + 1) → ℕ)) o.2 (toLex (α' - α))
  have D : (fun _ => T) ∈ mons e ((e + 1) * T) := by simp
  refine ⟨c ((e + 1) * T) (k + (e + 1) * T) fun _ => T, top D rfl, fun m n A l p s => ?_, fun m n p => ?_⟩
  · rw [span, ← sum_steps G toLex.injective, ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun α a => (anti (s a) D (fun i => ?_) p rfl).trans (G.anti_right (sup_le_sup_right (sup_mono (filter_subset_filter _ s)) _))
    exact ((single_le_sum (by simp) (mem_univ i)).trans (mem_monomials₂.1 (s a)).le).trans l
  · have s : (mons e m).image (· + fun _ => T) ⊆ mons e (m + (e + 1) * T) := image_subset_iff.2 fun _ i => add_mem_monomials i D
    rw [gen_eq p, span, ← sum_steps G toLex.injective, ← sum_sdiff s, add_comm, ← card_image_of_injective (mons e m) (add_left_injective fun _ => T),
      ← card_sdiff_of_subset s, ← nsmul_eq_mul, ← nsmul_eq_mul]
    exact add_le_add (sum_le_card_nsmul _ _ _ (forall_mem_image.2 fun α a => anti D (add_mem_monomials a D) le_add_self rfl p))
      (sum_le_card_nsmul _ _ _ fun α a => top (mem_sdiff.1 a).1 p)

end Graded

end FormsAsCovers.Summit.Products.First
