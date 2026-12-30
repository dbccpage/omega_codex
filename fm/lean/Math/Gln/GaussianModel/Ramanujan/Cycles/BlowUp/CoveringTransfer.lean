import Gln.GaussianModel.Ramanujan.Cycles.ChangeOfCovering
import Gln.GaussianModel.Ramanujan.Cycles.Tor.SubschemeProduct
import Gln.GaussianModel.Ramanujan.Cycles.Pushforward.Gysin
import Gln.GaussianModel.Ramanujan.Cycles.BlowUp.FibreDegree

noncomputable section
namespace RamanujanBound.Variety.Blow
open Function Test Covering
variable {k : Type} [Field k] {X Y W : Variety k} {Γ Γ' M M' : Type} [Group Γ] [Group Γ'] [AddCommGroup M] [Module ℂ M] [AddCommGroup M']
  [Module ℂ M'] {C : X.Covering Γ} {D : Y.Covering Γ} {E : W.Covering Γ} {C' : X.Covering Γ'} {ρ : Representation ℂ Γ M}
  {ρ' : Representation ℂ Γ' M'} {x : X.Point}

abbrev factor (f : E.Hom C) (f' : D.Hom C) (g : Map W Y) (e : f'.toMap.comp g = f.toMap) : E.Hom D :=
  have h (w) : f.pt w = f'.pt (g.pt w) := by rw [← e, Map.pt_comp]
  have z {w} : w ∈ E.Z ↔ g.pt w ∈ D.Z := by rw [f.mem_Z, f'.mem_Z, h]
  ⟨g, z, fun m l => by rw [f.move_eq m l, f'.move_eq (z.1 m) (g.pt_mono l), h, h]⟩

theorem hom_ext {f g : D.Hom C} (e : f.toMap = g.toMap) : f = g := by cases f; cases g; congr

def comap (R : LocalSystemAddMap C ρ C' ρ') (f : Map Y X) : LocalSystemAddMap (C.comap f) ρ (C'.comap f) ρ' :=
  ⟨fun y => R.map (f.pt y), fun _ z => f.le_pt.1 (R.subset (f.le_pt.2 z)), fun m z l => R.comm m (f.le_pt.2 z) (f.pt_mono l)⟩

variable [X.Projective] [Y.Projective] (R : LocalSystemAddMap C ρ C' ρ')

theorem recolour_point (z : x ∈ C.Z) (m : M) : recolour R (C.point ρ x m) = C'.point ρ' x (R.map x m) := by
  have l := (@Classical.epsilon_spec _ _ x.exists_isMax).1
  simp only [point, LinearMap.comp_apply]
  generalize @Classical.epsilon X.Point ⟨x⟩ _ = y at l
  rw [recolour_gen R (mem_Z_of_le z l), ← ρ'.inv_self_apply (C'.move x y) (R.map y _), ← R.comm _ z l, ρ.self_inv_apply]

theorem recolour_cyc {p : ℕ} [CharP k p] [Fact p.Prime] [IsAlgClosed k] [X.Integral] [C.Smooth] [C'.Smooth] (z : x ∈ C.Z) (m : M) :
    recolour R (C.cyc ρ x m) = C'.cyc ρ' x (R.map x m) := by
  obtain ⟨j, e⟩ := Nat.le.dest x.dim_le
  refine sub_eq_zero.1 (eq_zero_of_codim (sub_mem ?_ (cyc_mem_codim e _)) ?_ e.le)
  · refine Module.End.mem_eigenspace_iff.2 ?_
    rw [Hom.pull_recolour C.frobenius C'.frobenius rfl R R fun y _ _ => ?_, Module.End.mem_eigenspace_iff.1 (cyc_mem_codim e m)]
    · simp only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul]
    · congr 2
      exact (X.frobenius_pt p 1 y).symm
  · simpa [recolour_gen R z] using sub_mem (C'.gen_sub_cyc (ρ := ρ') x (R.map x m)) (recolour_mem_below R (gen_sub_cyc x m))

theorem exists_gysin (j : D.Hom C) [j.Onto] (s : C.Z ⊆ X.zeros (RingHom.ker j.ring)) (g : X.G) {n : ℕ} {t : C.Test ρ} (h : t ∈ C.below ρ n) :
    ∃ a ∈ D.below ρ n, j.gysin g a = t := by
  induction n generalizing t with
  | zero => exact ⟨0, zero_mem _, by simpa [eq_comm] using h⟩
  | succ n ih =>
    obtain ⟨b, hb, e⟩ := ih (todd_sub_mem g h)
    obtain ⟨a, ha, rfl⟩ := (j.map_below s).ge h
    exact ⟨a - b, sub_mem ha (below_mono n.le_succ hb), by rw [map_sub, e, Hom.gysin_apply, sub_sub_cancel]⟩

variable [IsGround k]

theorem eq_total (φ : C.Test (.trivial ℂ Γ ℂ) →+ ℂ) (h : ∀ x ∈ C.Z, IsMax x → ∀ m, φ (C.point _ x m) = m) {t} (b : t ∈ C.below _ 1) :
    φ t = total t := by
  obtain ⟨a, z, rfl⟩ := exists_sum_gen b
  rw [map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun x m => ?_
  have c := Point.dim_eq_zero.1 (Nat.lt_one_iff.1 (z x m).2)
  rw [← point_of_isMax c, h x (z x m).1 c, total_point (z x m).1]

theorem total_gysin (j : D.Hom C) [j.Onto] (g : X.G) {t} (b : t ∈ D.below (.trivial ℂ Γ ℂ) 1) : total (j.gysin g t) = total t := by
  rw [show j.gysin g t = j.push t by simpa [sub_eq_zero, Hom.gysin_apply] using todd_sub_mem g (j.push_mem_below b)]
  refine eq_total (total ∘ₗ j.push).toAddMonoidHom (fun y z c m => ?_) b
  show total (j.push _) = m
  rw [point_of_isMax c, j.push_gen, ← point_of_isMax ((Map.Onto.isMax_pt _).2 c), total_point (j.mem_Z.1 z)]

end RamanujanBound.Variety.Blow
