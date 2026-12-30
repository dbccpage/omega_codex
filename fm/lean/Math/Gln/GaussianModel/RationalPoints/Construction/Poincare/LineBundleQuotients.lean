import Gln.GaussianModel.RationalPoints.Construction.Poincare.BellInequalityBundles
import Gln.GaussianModel.RationalPoints.Elliptic.Pencils.ExactnessDefect

noncomputable section
namespace GaussianFoundations.Points.Construction.Poincare
open Herm Module Submodule
variable {k : Type} [Field k] [Ground k] {ι κ σ τ X : Type} [Finite ι] [Finite κ] [Fintype σ] [Fintype τ] [Variety k X]

theorem pencil_bundle (a : σ → GaussianInt) : Subbundle fun p : σ → M k => pencil (M.row a p) := Subbundle.pencil.comp _

variable (k ι) in
def pencilSum : Matrix ι (ι × Fin 2 ⊕ ι × Fin 2) k := scalarMatrixOf k fun x i => x (.inl (i, 0)) + x (.inr (i, 1))

variable (k ι) in
def pencilKer : Matrix (ι × Fin 2 ⊕ ι × Fin 2) ((ι × Fin 2) × Fin 2) k :=
  .fromRows (scalarMatrixOf k fun x p => x (p, 1)) (scalarMatrixOf k fun x p => -x (p, 0))

omit [Ground k] [Finite ι] in
theorem mem_tensor_pencil {A : Submodule k (ι → k)} {q : M k} {x} : x ∈ tensor A (pencil q) ↔ ∃ v ∈ A, (fun p => pen q p.2 * v p.1) = x := by
  obtain ⟨b, e⟩ : ∃ b, pen q b = 1 := by cases q <;> simp [pen]
  rw [mem_tensor]
  refine ⟨fun h => ⟨_, h.1 b, funext fun ⟨i, c⟩ => ?_⟩, ?_⟩
  · obtain ⟨t, h⟩ := mem_span_singleton.1 (h.2 i)
    simp [← congrFun h, e, mul_comm]
  · rintro ⟨v, m, rfl⟩
    exact ⟨fun c => A.smul_mem (pen q c) m, fun i => mem_span_singleton.2 ⟨v i, funext fun _ => mul_comm ..⟩⟩

omit [Ground k] in
theorem pencil_exact (A : Submodule k (ι → k)) (q : M k) : let C := tensor A (pencil q)
    (submoduleDirectSum C C).map (actₗ k (pencilSum k ι)) = A ∧
      (tensor C (pencil q)).map (actₗ k (pencilKer k ι)) = submoduleDirectSum C C ⊓ LinearMap.ker (actₗ k (pencilSum k ι)) := by
  obtain ⟨a, b, e⟩ : ∃ a b, pen q 0 * a + pen q 1 * b = 1 := by cases q; exacts [⟨0, 1, by simp [pen]⟩, ⟨1, 0, by simp [pen]⟩]
  refine ⟨le_antisymm ?_ fun v m => ?_, le_antisymm ?_ fun x ⟨m, z⟩ => ?_⟩
  · rintro _ ⟨x, m, rfl⟩
    rw [actₗ_apply, pencilSum, act_scalarMatrix_of_formula]; exact A.add_mem ((mem_tensor.1 m.1).1 0) ((mem_tensor.1 m.2).1 1)
  · refine ⟨Sum.elim _ _, mem_submoduleDirectSum.2 ⟨mem_tensor_pencil.2 ⟨_, A.smul_mem a m, rfl⟩, mem_tensor_pencil.2 ⟨_, A.smul_mem b m, rfl⟩⟩, ?_⟩
    ext i; simp [pencilSum]; linear_combination v i * e
  · rintro _ ⟨_, h, rfl⟩
    obtain ⟨w, m, rfl⟩ := mem_tensor_pencil.1 h
    refine ⟨mem_submoduleDirectSum.2 ⟨?_, ?_⟩, ?_⟩
    · convert smul_mem _ (pen q 1) m; simp [pencilKer]
    · convert smul_mem _ (-pen q 0) m; simp [pencilKer]
    · obtain ⟨v, -, rfl⟩ := mem_tensor_pencil.1 m
      simp [pencilKer, pencilSum, funext_iff, mul_left_comm]
  · obtain ⟨u, mu, eu⟩ := mem_tensor_pencil.1 (mem_submoduleDirectSum.1 m).1
    obtain ⟨w, mw, ew⟩ := mem_tensor_pencil.1 (mem_submoduleDirectSum.1 m).2
    replace z : ∀ i, pen q 0 * u i + pen q 1 * w i = 0 := by simpa [pencilSum, funext_iff, ← congrFun eu, ← congrFun ew] using z
    refine ⟨_, mem_tensor_pencil.2 ⟨_, mem_tensor_pencil.2 ⟨_, A.sub_mem (A.smul_mem b mu) (A.smul_mem a mw), rfl⟩, rfl⟩, ?_⟩
    ext (p | p) <;> simp [pencilKer, ← congrFun eu, ← congrFun ew] <;> have := z p.1 <;> grind

def Covered (E : (σ → M k) → Submodule k (ι → k)) (N : Herm σ) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (C : (σ → M k) → Submodule k (κ → k)) (f : Matrix ι κ k) (n : ℕ),
    Subbundle C ∧ Vect.of C = n * Vect.L k (-N) ∧ ∀ p, (C p).map (actₗ k f) = E p

namespace Covered
variable {E E' : (σ → M k) → Submodule k (ι → k)} {F : (σ → M k) → Submodule k (κ → k)} {N N' : Herm σ}

theorem of_eq (b : Subbundle E) {n : ℕ} (e : Vect.of E = n * Vect.L k (-N)) : Covered E N :=
  ⟨ι, ‹_›, E, scalarMatrixOf k fun x => x, n, b, e, fun p => by ext; simp⟩

omit [Finite κ] in
theorem map (h : Covered E N) (f : Matrix κ ι k) (e : ∀ p, (E p).map (actₗ k f) = F p) : Covered F N :=
  let ⟨_, _, C, g, n, b, c, h⟩ := h
  ⟨_, _, C, scalarComp f g, n, b, c, fun p => by rw [← e, ← h]; ext; simp⟩

theorem top : Covered (ι := ι) (fun _ : σ → M k => ⊤) 0 := of_eq (.const _) (n := Nat.card ι) (by simp)

theorem row (a : σ → GaussianInt) : Covered (fun p : σ → M k => pencil (M.row a p)) (square a) :=
  of_eq (pencil_bundle a) (n := 1) (by simp [Vect.of_pencil])

protected theorem tensor (h : Covered E N) (h' : Covered F N') : Covered (fun p => tensor (E p) (F p)) (N + N') := by
  obtain ⟨_, _, C, f, n, b, c, h⟩ := h
  obtain ⟨_, _, C', g, n', b', c', h'⟩ := h'
  have := (of_eq (b'.tensor b) (n := n * n') (N := N + N') (by rw [Vect.of_tensor b' b, c, c', neg_add, Vect.L_add]; push_cast; ring)).map
    (kroneckerOneRight _ g) fun p => QuotientVectorBundle.map_tensor _ _ g
  refine (this.map (F := fun p => tensor (C p) (F p)) _ fun p => (QuotientVectorBundle.map_eq_rename _ (.prodComm ..)).trans ?_).map (kroneckerOneRight _ f) fun p => by rw [QuotientVectorBundle.map_tensor, h]
  ext; simp [h', and_comm]

omit [Finite ι] in
theorem sup (h : Covered E N) (h' : Covered E' N) : Covered (fun p => E p ⊔ E' p) N :=
  let ⟨_, _, _, f, n, b, c, h⟩ := h
  let ⟨_, _, _, g, n', b', c', h'⟩ := h'
  ⟨_, _, _, f.fromCols g, n + n', b.subbundle_directSum b', by rw [Vect.of_directSum₂ b b', c, c', Nat.cast_add, add_mul], fun p => by rw [QuotientVectorBundle.map_submoduleDirectSum_fromCols, h, h']⟩

theorem add (h : Covered E N) (e : Effective N') : Covered E (N + N') := by
  induction e with
  | zero => simpa
  | add_sq a _ ih =>
    have t := add_assoc N _ _ ▸ ih.tensor (row a)
    convert (t.map (scalarMatrixOf k fun x i => x (i, 0)) fun _ => rfl).sup (t.map (scalarMatrixOf k fun x i => x (i, 1)) fun _ => rfl) with p
    rw [← QuotientVectorBundle.map_submoduleDirectSum_fromCols]; convert (pencil_exact (E p) (M.row a p)).1.symm using 2; ext x; simp [pencilSum]

theorem mono (h : Covered E N) (e : Effective (N' - N)) : Covered E N' := by simpa using h.add e

omit [Finite ι] in
theorem comp (h : Covered E N) (φ : (τ → M k) → σ → M k) (A : σ → τ → GaussianInt) (e : ∀ p b, φ p b = M.row (A b) p) (m : Morphism φ := by fun_prop) :
    Covered (fun p => E (φ p)) (pull A N) :=
  let ⟨_, _, _, f, n, b, c, h⟩ := h
  ⟨_, _, _, f, n, m.pull b, by rw [← Vect.pull_of m b, c, map_mul, map_natCast, Vect.pull_L m A e, map_neg], fun _ => h _⟩

theorem of_low (b : Subbundle E) {m : ℕ} (h : (Vect.of E).Low m) : Covered E (m • 1) := by
  obtain ⟨n, y, h⟩ := h
  obtain ⟨κ, _, D, d, e⟩ : ∃ (κ : Type) (_ : Finite κ) (D : (σ → M k) → Submodule k (κ → k)), Subbundle D ∧ Vect.of D = (n : Vect (σ → M k)) * Vect.L k (-(m • 1 : Herm σ)) := by
    obtain ⟨_, _, L, l, e⟩ := Vect.exists_sub k ((Effective.one (σ := σ)).nsmul m)
    clear h
    induction n with
    | zero => exact ⟨Unit, inferInstance, _, .const ⊥, by simp⟩
    | succ n ih => obtain ⟨_, _, D, d, h⟩ := ih; exact ⟨_, _, _, d.subbundle_directSum l, by simp [Vect.of_directSum₂ d l, e, h, add_mul]⟩
  generalize hy : (n : Vect (σ → M k)) * _ = u at h e
  generalize hz : Vect.of E = w at h
  obtain ⟨b₀, b₁, b₂, l, l'⟩ := h
  obtain ⟨A, f, g, cf, cg⟩ := Pencils.exists_graph ((Vect.of_eq d).symm.trans e)
  obtain ⟨A', f', g', cf', cg'⟩ := Pencils.exists_graph ((Vect.of_eq b).symm.trans hz)
  have fibre := (A.top_bundle.subbundle_directSum A'.top_bundle).ker b₂ (g.fromCols g') fun p => by rw [QuotientVectorBundle.map_submoduleDirectSum_fromCols, cg.top, cg'.top, sup_idem]
  let π : Matrix (κ ⊕ ι) (A.ι ⊕ A'.ι) k := .fromRows (f.fromCols 0) (.fromCols 0 f')
  let G p := (submoduleDirectSum (A.top p) (A'.top p) ⊓ LinearMap.ker (actₗ k (g.fromCols g'))).map (actₗ k π)
  have mem {p x} : x ∈ G p ↔ ∃ a ∈ A.top p, ∃ a' ∈ A'.top p, act g a + act g' a' = 0 ∧ Sum.elim (act f a) (act f' a') = x :=
    ⟨fun ⟨v, ⟨m, z⟩, e⟩ => ⟨_, (mem_submoduleDirectSum.1 m).1, _, (mem_submoduleDirectSum.1 m).2, by simpa using z, by simpa [π] using e⟩,
      fun ⟨a, m, a', m', z, e⟩ => ⟨Sum.elim a a', ⟨⟨m, m'⟩, by simpa⟩, by simpa [π]⟩⟩
  have left p : (G p).map (actₗ k (scalarMatrixOf k fun x i => x (.inl i))) = D p := by
    refine Eq.trans (le_antisymm ?_ ?_) (cf.top p) <;> rintro _ ⟨x, m, rfl⟩
    · obtain ⟨a, h, a', -, -, rfl⟩ := mem.1 m; exact ⟨a, h, by simp⟩
    · obtain ⟨a', m', z⟩ := (cg'.top p).ge (neg_mem ((cg.top p).le ⟨x, m, rfl⟩))
      exact ⟨_, mem.2 ⟨x, m, a', m', by simp_all, rfl⟩, by simp⟩
  have inj p v (h : v ∈ G p) (z : act (scalarMatrixOf k fun x (i : κ) => x (Sum.inl i)) v = 0) : v = 0 := by
    obtain ⟨a, m, a', m', s, rfl⟩ := mem.1 h
    replace z : act f a = 0 := by simpa using z
    have := l p ((cg.bot p a).1 ((cf.bot p a).2 ⟨m, z⟩)).2
    have : act f' a' = 0 := ((cf'.bot p a').1 ((cg'.bot p a').2 ⟨m', eq_neg_of_add_eq_zero_right s ▸ neg_mem this⟩)).2
    simp [z, this]
  have r p : finrank k (G p) = finrank k (D p) := by
    rw [← QuotientVectorBundle.finrank_ker_add (G p) (actₗ k (scalarMatrixOf k fun x i => x (.inl i))), left, Nat.add_eq_right, Submodule.finrank_eq_zero, eq_bot_iff]
    exact fun v m => inj p v m.1 m.2
  have bG : Subbundle G := fibre.map π (fun _ => rfl) fun p q => by rw [r, r, d.rank_eq]
  refine (of_eq bG ((Vect.of_eq_of bG d _ left inj).trans (e.trans hy.symm))).map (scalarMatrixOf k fun x i => x (.inr i)) fun p => ?_
  refine Eq.trans (le_antisymm ?_ ?_) (cf'.top p) <;> rintro _ ⟨x, m, rfl⟩
  · obtain ⟨a, -, a', h, -, rfl⟩ := mem.1 m; exact ⟨a', h, by simp⟩
  · obtain ⟨a, m', z⟩ := (cg.top p).ge (neg_mem ((cg'.top p).le ⟨x, m, rfl⟩))
    exact ⟨_, mem.2 ⟨a, m', x, m, eq_neg_iff_add_eq_zero.1 z, rfl⟩, by simp⟩

theorem _root_.GaussianFoundations.Points.Subbundle.exists_covered (b : Subbundle E) : ∃ m : ℕ, Covered E (m • 1) :=
  let ⟨n, m, h⟩ := Vect.exists_diag_onto (.of E); ⟨m, of_low b ⟨n, h⟩⟩

end Covered
end GaussianFoundations.Points.Construction.Poincare
