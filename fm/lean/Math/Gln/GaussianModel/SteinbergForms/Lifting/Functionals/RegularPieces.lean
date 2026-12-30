import Gln.GaussianModel.SteinbergForms.Lifting.Toric.RegularPieces
import Gln.GaussianModel.SteinbergForms.Lifting.Basic.BoundedFamilies

namespace SteinbergForms.Lifting.Nets
open CategoryTheory Limits RamanujanBound Finset

theorem exists_cuts (κ : Type) [Fintype κ] [DecidableEq κ] (n b : ℕ) [NeZero n] : ∃ H w K c V, ∑ j ∈ range w, c j = 1 ∧
    ∀ {A : Nets κ n} (S : A.Parts) {C : LenCat ℚ} (N : A.Mod C) (k : ℕ), (∀ a, N.act a a (S.ϖ ^ k) = 0) →
      ∃ (D : LenCat ℚ) (M P : ℕ → A.Mod D), Cuts S H w K c b V (2 * k) N M P := by
  obtain ⟨H, w, K, c, V, one, h⟩ := Toric.exists_rough κ n b
  refine ⟨H, w, K, c, V, one, fun {A} S C N k tor => ?_⟩
  obtain ⟨D, M, P, h⟩ := h S N k tor; obtain ⟨T, _, t, X, p, q, i, near, size⟩ := h.rounds
  have kills {X : A.Mod D} {a d s} (z : X.act a d s = 0) : ((trunc (b + n)).obj X).act a d s = 0 := by ext; simp [z]
  have small {X : A.Mod D} (h : ∀ a ∈ window κ (b + n), len (X.obj a) ≤ V * A.size V N) a : len (((trunc (b + n)).obj X).obj a) ≤ V * A.size V N := by
    rw [len_trunc]; split_ifs with m
    exacts [h a m, mul_nonneg V.cast_nonneg (A.size_nonneg ..)]
  refine ⟨D, fun j => (trunc (b + n)).obj (M j), fun j => (trunc (b + n)).obj (P j), ⟨T, ‹_›, t, _, (trunc _).map p, (trunc _).map q,
    fun d s m z a => kills (i d s m z a), small fun a m => (size a m).2, fun a m => ?_⟩, sum_eq_zero fun a _ => by rw [len_trunc, h.zero, ite_self],
    fun d s m z a => kills (h.inherits d s m z a), small fun a m => have := (size a m).1; (len_le_of_epi (q.app a)).trans (size a m).2,
    fun j l => let ⟨_, _, s⟩ := h.ext j l; ⟨_, _, isShort_trunc _ fun a _ => s a⟩, fun j l => (defect_trunc ..).trans (h.regular j l),
    fun j l a d s m => kills (h.side j l a d s m)⟩
  have : a ∈ window κ (b + n) := mem_window.2 fun k => le_add_right (mem_window.1 m k)
  simpa [isoError_eq, this] using near a m

end SteinbergForms.Lifting.Nets
