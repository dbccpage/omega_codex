import Gln.GaussianModel.FormsAsCovers.RankModules.RationalFiltrations.Product
import Gln.GaussianModel.FormsAsCovers.RankModules.RationalFiltrations.InvariantSubspaces

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.Nullstellensatz (SeparablyClosed)

open Steps

variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {ι : Type} {M : Kron k ι} {j : SitedFieldEmbedding k L}
  {P : L.Sub Unit} {Y : k.Sub Unit} {W T T' : Set Site} {η : ℝ} {n : ℕ} {D : ℕ → k.Sub Unit}

namespace Kron

structure IsChain (M : Kron k ι) (T : Set Site) (n : ℕ) (D : ℕ → k.Sub Unit) : Prop where
  mono : Monotone D
  zero : D 0 = ⊥
  last {l} : n ≤ l → D l = ⊤
  lies (l) : On (M.sites ∪ T) (D l)
  keeps (l) : ∀ a ∈ off M.ring T, Keeps a (D l)

theorem IsChain.wider (h : M.IsChain T n D) (l : T ⊆ T') : M.IsChain T' n D :=
  ⟨h.mono, h.zero, h.last, fun i => On.mono (h.lies i) (by grind), fun i a m => h.keeps i a ⟨m.1, m.2.mono (by grind)⟩⟩

theorem IsShadow.keeps_off (s : M.IsShadow j W P Y) (h : M.IsSub j P) {a} (m : a ∈ off M.ring W) : Keeps a Y :=
  have d := s.apart.mono_left Set.subset_union_left
  keeps_up.1 <| ((shades_of_solved (N := M.pad s.countable) s.countable d s.rk_eq s.le fun u m => ⟨.of_mem m.1, Lies.mono m.2 (by grind)⟩).isSub
    (h.pad _) (by simpa using s.lies)).keeps ⟨m.1, m.2.mono Set.subset_union_right⟩

theorem Shadows.steps [Fintype ι] [RamanujanBound.IsHard k] (closed : SeparablyClosed k) (s : M.Shadows j W P Y) (h : M.IsSub j P) (m : M.Matched 0)
    (tight : M.tilt j P ≤ 0) (pos : 0 < η) : ∃ (T : Set Site) (n : ℕ) (D D' : _) (Z Z' : L.Sub Unit), T.Countable ∧ Disjoint (M.sites ∪ M.spare) T ∧
      M.IsChain T n D ∧ M.IsChain T n D' ∧ On (M.sites ∪ M.spare ∪ W)ᶜ Z ∧ On (M.sites ∪ M.spare ∪ W)ᶜ Z' ∧ 0 < rk Z ∧ rk Z' = rk Z ∧
      (∀ l, M.tilt j (P ⊓ Z ⊓ j (D l)) ≤ 0) ∧ (∀ l, M.tilt j (j Y ⊓ Z' ⊓ j (D' l)) ≤ 0) ∧
      SameGraded (fun i => up j (M.letter i)) (η * rk Z) n (fun l => P ⊓ Z ⊓ j (D l)) fun l => j Y ⊓ Z' ⊓ j (D' l) := by
  obtain ⟨B, sub, good, semi⟩ := m.exists_ring h tight
  have d := s.apart; have d' := M.disjoint
  let N := Mod.pad ⟨M.sites ∪ M.spare, M.countable.union M.spare_countable, B, fun l => sub (M.mem_of_lies (l.mono (by grind)))⟩ s.countable
  have sites : N.sites = M.sites ∪ M.spare ∪ W := rfl
  have shades := shades_of_solved (N := N) s.countable (d.mono_left Set.subset_union_left) s.rk_eq s.le fun u m =>
    ⟨(good u m.1).2.1, Lies.mono m.2 (by grind)⟩
  have p : N.IsSub j P := ⟨On.mono h.lies (by grind), fun m => (good _ m.1).1⟩
  have y := shades.isSub p (On.mono (S := M.sites ∪ W) (by simpa using s.lies) (by grind))
  obtain ⟨n, D, D', Z, Z', f, f', o, o', z, e, same⟩ := exists_filtrations (a := M.letter) closed p y (shades.alike p)
    (fun i => ⟨sub (M.letter_mem i), (M.letter_lies i).mono Set.subset_union_left⟩) (fun i => (M.letter_lies i).mono Set.subset_union_left) pos
  have key {Q D Z} (q : N.IsSub j Q) (f : Filtration N n D) (o : On N.sitesᶜ Z) :
      ∃ T : Set Site, T.Countable ∧ Disjoint (M.sites ∪ M.spare) T ∧ M.IsChain T n D ∧ ∀ l, M.tilt j (Q ⊓ Z ⊓ j (D l)) ≤ 0 := by
    obtain ⟨U, cU, keeps⟩ := f.keeps
    obtain ⟨V, v, cV, fix⟩ := o
    obtain ⟨T, c, t⟩ : ∃ T : Set Site, T.Countable ∧ T = W ∪ V ∪ U \ (M.sites ∪ M.spare) := ⟨_, (s.countable.union cV).union (cU.mono Set.sdiff_subset), rfl⟩
    have mem {u} (m : u ∈ B) (l : Lies (M.sites ∪ Tᶜ) u) : u ∈ N.ring := ⟨m, l.mono (by grind)⟩
    have keeps i {u} (m : u ∈ B) (l : Lies (M.sites ∪ Tᶜ) u) := keeps i u (mem m l) (l.mono (by grind))
    have k i a (m : a ∈ off M.ring T) := keeps i (sub m.1) (m.2.mono Set.subset_union_right)
    exact ⟨T, c, by grind, ⟨f.mono, f.zero, f.last _, fun i => on_of_keeps c (k i), k⟩, fun i => semi T _ c fun u m l =>
      ((q.keeps (mem m l)).inf (keeps_of_lies (S := V) ⟨V, le_rfl, cV, fix⟩ ((up j).lies_iff.2 (l.mono (by grind))))).inf ((keeps i m l).up j)⟩
  obtain ⟨T, c, t, a, b⟩ := key p f o
  obtain ⟨T', c', t', a', b'⟩ := key y f' o'
  exact ⟨_, n, D, D', Z, Z', c.union c', t.union_right t', a.wider Set.subset_union_left, a'.wider Set.subset_union_right, o, o', z, e, b, b', same⟩

end Kron
end FormsAsCovers.Labels
