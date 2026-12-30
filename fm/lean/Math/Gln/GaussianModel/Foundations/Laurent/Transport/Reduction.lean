import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.Reduction
import Gln.GaussianModel.Foundations.Laurent.Transport.Compression

namespace GaussianFoundations.Laurent.Cover
variable {F : Type} [OpField F] {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] {Y : Cover (Ser F) G} {D : ℝ}
  {N : Subgroup G} [IsClosed (N : Set G)]

theorem Poles.exists_reduction (p : Y.Poles D) (h : Y.Reduces N) : ∃ Z : Cover (Ser F) N, Z.Poles (3 * D) ∧ Z.push (subHom N) ≋ Y := by
  obtain ⟨_, s, h⟩ := h
  obtain ⟨r, m, e⟩ := exists_representatives N
  obtain ⟨Z, n, i, k⟩ := h.exists_reduction m e
  refine ⟨Z, Link.in_of_apart fun a b ab => .of_subgroup ?_, i.iso⟩
  rw [(k a b ab).2]
  exact (((h.poles p a).map.inv.mul (p a b)).mul (h.poles p b).map).mono (by linarith)

theorem Meromorphic.exists_reduction (p : Y.Meromorphic) (h : Y.HasGroup N) : ∃ Z : Cover (Ser F) N, Z.Meromorphic ∧ Z.Connected ∧ Z.push (subHom N) ≋ Y :=
  (p.choose_spec.exists_reduction h.1).imp fun _ k => ⟨k.1.meromorphic, k.2.connected_iff_hasGroup.2 h, k.2⟩

end GaussianFoundations.Laurent.Cover
