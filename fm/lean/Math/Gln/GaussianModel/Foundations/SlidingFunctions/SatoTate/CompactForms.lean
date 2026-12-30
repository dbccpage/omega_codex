import Gln.GaussianModel.Foundations.SlidingFunctions.SatoTate.MaximalCompact
import Gln.GaussianModel.Foundations.CompactLieGroups.SubgroupChains

noncomputable section
namespace GaussianFoundations.SlidingFunctions.SatoTate
open Set Module Matrix
variable {n : ℕ} {G K : Submonoid (Mat n)} {H H' : Subgroup (GL (Fin n) ℂ)} {g : GL (Fin n) ℂ}

def mats (H : Subgroup (GL (Fin n) ℂ)) : Submonoid (Mat n) := H.toSubmonoid.map (Units.coeHom _)

@[simp] theorem val_mem_mats : g.1 ∈ mats H ↔ g ∈ H := Units.val_injective.mem_set_image

theorem isCompact_mats : IsCompact (mats H : Set (Mat n)) ↔ IsCompact (H : Set (GL (Fin n) ℂ)) :=
  open scoped Matrix.Norms.Operator in (Units.isOpenEmbedding_val (R := Mat n)).isCompact_iff.symm

def inner (g : GL (Fin n) ℂ) : Mat n ≃ₐ[ℂ] Mat n := MulSemiringAction.toAlgEquiv ℂ _ (ConjAct.toConjAct g)

theorem inner_apply (x) : inner g x = g.1 * x * g⁻¹.1 := rfl

def IsMaximal (G : Submonoid (Mat n)) : Subgroup (GL (Fin n) ℂ) → Prop :=
  Maximal fun H => IsCompact (H : Set (GL (Fin n) ℂ)) ∧ ∀ g ∈ H, g.1 ∈ G

namespace IsForm

theorem compactSpace (f : IsForm G (mats H)) : CompactSpace H := isCompact_iff_compactSpace.1 (isCompact_mats.1 f.compact)

theorem mem (f : IsForm G (mats H)) (h : H) : h.1.1 ∈ G := f.le (val_mem_mats.2 h.2)

theorem small (f : IsForm G (mats H)) : IsCompact (H : Set (GL (Fin n) ℂ)) ∧ ∀ g ∈ H, g.1 ∈ G :=
  ⟨isCompact_mats.1 f.compact, fun g m => f.mem ⟨g, m⟩⟩

theorem mem_zariski (f : IsForm G (mats H)) {x} (m : x ∈ G) : x ∈ zariski (range fun h : H => h.1.1) :=
  zariski_mono (by rintro _ ⟨h, m, rfl⟩; exact ⟨⟨h, m⟩, rfl⟩) (f.dense m)

theorem exists_mats (f : IsForm G K) : ∃ H, IsForm G (mats H) := by
  refine ⟨K.units, le_antisymm (a := K) (b := mats K.units) (fun x m => ?_) (by rintro _ ⟨x, m, rfl⟩; exact m.1) ▸ f⟩
  obtain ⟨y, i, e⟩ := f.inv m
  exact ⟨⟨x, y, mul_eq_one_comm.1 e, e⟩, ⟨m, i⟩, rfl⟩

variable (f : IsForm G (mats H)) (a : Algebraic G)
include f a

theorem conj (m : g.1 ∈ G) : IsForm G (mats (H.map (MulAut.conj g))) := by
  convert f.map (inner g)
  · refine le_antisymm (fun x i => ⟨_, mul_mem (mul_mem (a.inv_mem m) i) m, by simp [inner_apply, mul_assoc]⟩) ?_
    rintro _ ⟨x, i, rfl⟩; exact mul_mem (mul_mem m i) (a.inv_mem m)
  · ext; simp [mats, inner_apply]

theorem exists_le (s : IsCompact (H' : Set (GL (Fin n) ℂ)) ∧ ∀ g ∈ H', g.1 ∈ G) : ∃ g : GL (Fin n) ℂ, g.1 ∈ G ∧ ∀ k ∈ H', g * k * g⁻¹ ∈ H := by
  obtain ⟨g, m, h⟩ := f.absorbs (K := mats H') (Submonoid.map_le_iff_le_comap.2 s.2) (isCompact_mats.2 s.1)
  obtain ⟨g, rfl⟩ := a.isUnit m
  refine ⟨g, m, fun k i => val_mem_mats.1 ?_⟩
  obtain ⟨h, j, e⟩ := h k (val_mem_mats.2 i)
  rwa [Units.val_mul, Units.val_mul, e, Units.mul_inv_cancel_right]

theorem maximal : IsMaximal G H := by
  refine ⟨f.small, fun K s l k i => ?_⟩
  obtain ⟨g, -, h⟩ := f.exists_le a s
  have : CompactSpace K := isCompact_iff_compactSpace.1 s.1
  have : Lie.IsLie K := open scoped Matrix.Norms.Operator in
    .of_rep ((Units.coeHom (Mat n)).comp K.subtype) (Units.continuous_val.comp continuous_subtype_val) (Units.val_injective.comp Subtype.val_injective)
  let c : K →* K := .mk' (fun k => ⟨_, l (h k k.2)⟩) (by simp)
  obtain ⟨x, -, ⟨⟩⟩ := (Lie.map_eq_of_le (S := ⊤) c (.subtype_mk (by fun_prop) _) (fun _ _ => by simp [c]) isClosed_univ le_top).ge (Subgroup.mem_top ⟨k, i⟩)
  exact h x x.2

theorem exists_eq (s : IsMaximal G H') : ∃ g : GL (Fin n) ℂ, g.1 ∈ G ∧ H' = H.map (MulAut.conj g) :=
  have ⟨g, m, h⟩ := f.exists_le a s.1
  ⟨g⁻¹, a.inv_mem m, s.eq_of_le (f.conj a (a.inv_mem m)).small fun k i => ⟨_, h k i, by simp [mul_assoc]⟩⟩

theorem of_maximal (s : IsMaximal G H') : IsForm G (mats H') := have ⟨_, m, e⟩ := f.exists_eq a s; e ▸ f.conj a m

theorem exists_conj {x s} (m : x ∈ G) (r : IsChevalleyReplica id x s) (u : ∀ z ∈ spectrum ℂ x, ‖z‖ = 1) :
    ∃ (g : GL (Fin n) ℂ) (h : H), g.1 ∈ G ∧ (g * h * g⁻¹).1 = s := by
  obtain ⟨K, c, b⟩ := r.bounded u
  have i : s ∈ G := a.closed (envelope.of_powers (subset_zariski m) (r.mem_zariski rfl fun _ _ => rfl))
  obtain ⟨g, m, h⟩ := f.absorbs ((Submonoid.powers s).topologicalClosure_minimal (Submonoid.powers_le.2 i) a.isClosed)
    (c.closure_of_subset (range_subset_iff.2 b))
  obtain ⟨g, rfl⟩ := a.isUnit m
  obtain ⟨_, ⟨h, j, rfl⟩, e⟩ := h s (subset_closure (Submonoid.mem_powers s))
  exact ⟨g⁻¹, ⟨h, j⟩, a.inv_mem m, by simpa [mul_assoc] using congr(g⁻¹.1 * $e).symm⟩

end GaussianFoundations.SlidingFunctions.SatoTate.IsForm
