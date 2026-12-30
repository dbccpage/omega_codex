import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.BuildingVertices

noncomputable section
namespace SteinbergRankThree.Bundles.Corner
open Half Set Vertex

variable [Datum] {M : Type*} [AddCommGroup M] {t : Vertex → Vertex → Vertex → M}

def star (u : Vertex) : Finset Vertex := (finite_star u).toFinset

theorem mem_star {u w S} (h : IsSimplex S) (a : u ∈ S) (b : w ∈ S) : w ∈ star u :=
  (Finite.mem_toFinset _).2 (h.imp fun _ => (pair_subset a b).trans)

structure IsTriple (t : Vertex → Vertex → Vertex → M) : Prop where
  swap (u v w) : t u v w = t v u w
  comm (u v w) : t u v w = t u w v
  zero {u v w} : ¬IsSimplex {u, v, w} → t u v w = 0
  sum (u v) {d} : d ∈ divisors → ∑ w ∈ star u, d w • t u v w = 0

variable (h : IsTriple t) {a b c : Vertex} (k : IsChamber a b c)
include h k

theorem IsTriple.chamber : ∀ u v w, IsChamber u v w → t u v w = t a b c := by
  refine gallery (fun u v w e => by rwa [h.comm, h.swap]) (fun u v w e => by rwa [h.swap]) (fun u v w x p q e => ?_) k rfl
  have f : {w | IsChamber u v w}.Finite := (star u).finite_toSet.subset fun _ c => mem_star c.1 (by simp) (by simp)
  obtain ⟨d, m, o⟩ := (exists_divisor_iff (p.1.imp fun _ => Subset.trans (by grind)) p.2.1 (Pi.single w 1 - Pi.single x 1)
    (by simp [p.2.2.1, q.2.2.1]) (by simp [p.2.2.2, q.2.2.2])).2 (by rw [finsum_mem_eq_finite_toFinset_sum _ f]; simp [p, q])
  have r (y) : d y • t u v y = (if y = w then t u v y else 0) - if y = x then t u v y else 0 := by
    by_cases s : IsSimplex {u, v, y}
    · simp [o y s, sub_smul, Pi.single_apply]
    · simp [h.zero s]
  simpa [r, mem_star p.1 (u := u) (w := w), mem_star q.1 (u := u) (w := x), sub_eq_zero, e, eq_comm] using h.sum u v m

theorem IsTriple.mem (u v w) : t u v w ∈ AddSubgroup.zmultiples (t a b c) := by
  set S := AddSubgroup.zmultiples (t a b c)
  have x (u v w) (n : u ≠ v ∧ u ≠ w ∧ v ≠ w) : t u v w ∈ S := by
    by_cases s : IsSimplex {u, v, w}
    · simp [h.chamber k u v w ⟨s, n⟩, S]
    · simp [h.zero s]
  have y (u v) (n : ∀ w, u ≠ w → v ≠ w → t u v w ∈ S) : t u v u ∈ S := by
    by_cases s : IsSimplex {u, v, u}
    · obtain ⟨d, m, o⟩ := s.exists_divisor (Pi.single u 1)
      have e := h.sum u v m
      rw [← Finset.add_sum_erase _ _ (mem_star (w := u) s (by simp) (by simp)), o (by simp), Pi.single_eq_same, one_smul, add_eq_zero_iff_eq_neg] at e
      refine e ▸ neg_mem (sum_mem fun w i => ?_)
      obtain rfl | j := eq_or_ne v w
      · simp [o (x := v) (by simp), Finset.ne_of_mem_erase i]
      · exact zsmul_mem (n w (Finset.ne_of_mem_erase i).symm j) _
    · simp [h.zero s]
  have z (u v) (n : u ≠ v) := y u v fun w p q => x u v w ⟨n, p, q⟩
  have z (u v) : t u v u ∈ S := by
    obtain rfl | n := eq_or_ne u v
    exacts [y u u fun w n _ => h.comm u w u ▸ z u w n, z u v n]
  obtain rfl | p := eq_or_ne u v
  · rw [h.comm]; apply z
  obtain rfl | q := eq_or_ne u w
  · apply z
  obtain rfl | r := eq_or_ne v w
  · rw [h.swap]; apply z
  exact x u v w ⟨p, q, r⟩

end SteinbergRankThree.Bundles.Corner
