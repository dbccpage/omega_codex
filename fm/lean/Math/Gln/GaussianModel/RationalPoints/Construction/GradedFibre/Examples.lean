import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.SimpleLinks
import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.SignOperators
import Gln.GaussianModel.RationalPoints.Scalars.OrdinarySubspaces

namespace GaussianFoundations.Points.Construction.Recording
open Lin.Sub
variable {L : Lin} [World L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

theorem halves (k : Type) [Field k] [CharZero k] [Module k L.M] [Scalars k L] : Halves L :=
  ⟨fun {_ _ X x} m => (X.smul_mem_iff (two_ne_zero' k)).1 (by rwa [two_smul])⟩

theorem exists_sum_elim {α β M : Type} {p : (α ⊕ β → M) → Prop} : (∃ x, p x) ↔ ∃ a b, p (Sum.elim a b) :=
  ⟨fun ⟨x, h⟩ => ⟨x ∘ .inl, x ∘ .inr, by simpa⟩, fun ⟨_, _, h⟩ => ⟨_, h⟩⟩

def normalForms (P Q : Class L) : Class L where
  Mem {ι} _ Z := ∃ (κ : Type) (_ : Finite κ) (f : Mat κ ι) (X Y : L.Sub κ), P X ∧ Q Y ∧ Z = (X ⊓ Y).map f
  top {ι} _ := ⟨ι, ‹_›, 1, ⊤, ⊤, P.top, Q.top, by simp⟩
  inf := by
    rintro ι _ _ _ ⟨κ, _, f, X, Y, x, y, rfl⟩ ⟨κ', _, f', X', Y', x', y', rfl⟩
    refine ⟨κ ⊕ κ', inferInstance, f.comp .fst, X.prod X' ⊓ ker (f.comp .fst - f'.comp .snd), Y.prod Y', by in_class, by in_class, ?_⟩
    ext; simp [exists_sum_elim, sub_eq_zero]; grind
  map := by
    rintro ι _ _ _ g _ ⟨κ, _, f, X, Y, x, y, rfl⟩
    exact ⟨κ, ‹_›, _, X, Y, x, y, map_map ..⟩
  comap := by
    rintro ι _ _ _ g _ ⟨κ, _, f, X, Y, x, y, rfl⟩
    refine ⟨ι ⊕ κ, inferInstance, .fst, X.comap .snd ⊓ ker (f.comp .snd - g.comp .fst), Y.comap .snd, by in_class, by in_class, ?_⟩
    ext; simp [exists_sum_elim, sub_eq_zero]; grind

theorem simple_copies {A B : Set Site} (_ : Disjoint A B) {Z : L.Sub ι} (m : (On A ⊔ On B : Class L).closure Z) {ε : ℝ} (pos : 0 < ε) :
    ∃ K, ∀ {R : ℕ} (a b : Fin R → Site → Site) (g : Fin R → Fin R → Equiv.Perm Site), (∀ i j, A.EqOn (g i j) (a i) ∧ B.EqOn (g i j) (b j)) →
      Simple K ε (a · '' A) (b · '' B) fun i j => perm (g i j) Z := by
  obtain ⟨Z', m, l⟩ := Metric.mem_closure_iff.1 m ε pos
  have : (On A ⊔ On B : Class L) ≤ normalForms (On A) (On B) :=
    sup_le (fun ι _ X x => ⟨ι, ‹_›, 1, X, ⊤, x, by simp⟩) fun ι _ Y y => ⟨ι, ‹_›, 1, ⊤, Y, by simpa⟩
  obtain ⟨κ, _, f, X, Y, x, y, rfl⟩ := this m
  refine ⟨Nat.card κ, fun a b g e => ⟨κ, ‹_›, f, fun i => perm (g i i) X, fun j => perm (g j j) Y, rk (X ⊓ Y), rk ((X ⊓ Y).map f), le_rfl,
    fun i => On.mono (On.image x _) (e i i).1.image_eq.le, fun j => On.mono (On.image y _) (e j j).2.image_eq.le, fun i j => ?_⟩⟩
  dsimp only
  rw [On.congr x ((e i i).1.trans (e i j).1.symm), On.congr y ((e j j).2.trans (e i j).2.symm), ← Hom.map_inf, ← Hom.map_map]
  exact ⟨(Emb.dist_eq ..).trans_le l.le, Emb.rk_eq .., Emb.rk_eq ..⟩

theorem Simple.emb {L' : Lin} [World L'] (φ : Emb L L') (o : ∀ (S : Set Site) {ι : Type} [Finite ι] {X : L.Sub ι}, On S X → On S (φ X))
    {R K : ℕ} {ε : ℝ} {A B} {Z : Fin R → Fin R → L.Sub ι} (h : Simple K ε A B Z) : Simple K ε A B fun i j => φ (Z i j) := by
  obtain ⟨κ, _, f, X, Y, a, b, k, x, y, h⟩ := h
  refine ⟨κ, ‹_›, f, _, _, a, b, k, fun i => o _ (x i), fun j => o _ (y j), ?_⟩
  simpa only [← Hom.map_inf, ← Hom.map_map, Emb.dist_eq, Emb.rk_eq]

theorem simple_scalarKer {k : Type} [Field k] [Module k L.M] [Scalars k L] {R : ℕ} (l : Fin R → Matrix κ μ k) (r : Fin R → Matrix μ ι k)
    {Z : Fin R → Fin R → L.Sub ι} (e : ∀ i j x, x ∈ Z i j ↔ act (l i) (act (r j) x) = 0) {a : ℝ} (c : ∀ i j, rk (Z i j) = a) (A B) :
    Simple (Nat.card ι + Nat.card μ) 0 A B Z := by
  have m (i j) : ((scalarKer (l i)).comap .snd ⊓ (Lin.Map.ofMatrix (r j)).graph).map .fst = Z i j := by
    ext; simp [exists_sum_elim, Lin.Map.mem_graph, e]
  refine ⟨ι ⊕ μ, inferInstance, .fst, fun i => (scalarKer (l i)).comap .snd, fun j => (Lin.Map.ofMatrix (r j)).graph, a, a, Nat.card_sum.le,
    fun i => by in_class, fun j => (On _).hasMap_ofMatrix _, fun i j => ⟨by simp [m], ?_, by simp [m, c]⟩⟩
  rw [← c i j, ← m, rk_map_eq]
  intro x h z
  have := Lin.Map.mem_graph.1 h.2
  rw [Mat.pull_app] at z; rw [z, map_zero] at this
  exact funext (Sum.forall.2 ⟨congrFun z, congrFun this.symm⟩)

end GaussianFoundations.Points.Construction.Recording
