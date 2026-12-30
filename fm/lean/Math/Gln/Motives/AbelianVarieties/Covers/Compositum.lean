import Gln.GaussianModel.Foundations.Statement.Towers
import Gln.Motives.AbelianVarieties.Covers.Group

noncomputable section
namespace AbelianMotives
open GaussianFoundations (Flow)
open GaussianFoundations.Motives (Onto)
open ShtukaTheory.Positive.Cover (CompositumGroupData)

namespace QGroup

open Classical in
def disc (Γ : Type) [Group Γ] [Finite Γ] : QGroup :=
  letI : MetricSpace Γ :=
    { dist a b := if a = b then 0 else 1
      dist_self := by simp
      dist_comm := by simp [eq_comm]
      dist_triangle := by grind
      eq_of_dist_eq_zero := by simp }
  { carrier := Γ
    left := ⟨fun a => .of_dist_eq fun _ _ => if_congr (mul_right_inj a) rfl rfl⟩
    right := ⟨fun a => .of_dist_eq fun _ _ => if_congr (mul_left_inj a.unop) rfl rfl⟩ }

instance (Γ : Type) [Group Γ] [Finite Γ] : Finite (disc Γ) := ‹_›

def sub {G G' : QGroup} (H : Subgroup (G × G')) (h : IsCompact (H : Set (G × G'))) : QGroup where
  carrier := H
  compact := isCompact_iff_compactSpace.1 h
  left := ⟨fun a => .of_dist_eq fun x y => dist_mul_left a.1 x.1 y.1⟩
  right := ⟨fun a => .of_dist_eq fun x y => dist_mul_right x.1 y.1 a.unop.1⟩

end QGroup

variable {𝒵 : Flow} {G₀ : QGroup}

theorem exists_compositum {G₁ : QGroup} (f : 𝒵 →* G₀ × G₁) (hf : Continuous f) (real : ∀ x, f (𝒵.real x) = 1) :
    ∃ (G : QGroup) (ι : G →* G₀ × G₁) (π : Onto 𝒵 (Z.flow G)), Continuous ι ∧ Function.Injective ι ∧ ∀ z, ι (π z).g = f z := by
  have k : IsCompact (f.range : Set (G₀ × G₁)) := by
    convert (isCompact_iff_compactSpace.2 (inferInstance : CompactSpace 𝒵.ker)).image hf using 1
    refine Set.Subset.antisymm ?_ (Set.image_subset_range ..)
    rintro _ ⟨z, rfl⟩
    exact ⟨𝒵.phase z, 𝒵.pos_phase z, by rw [𝒵.phase_apply, map_mul, real, one_mul]⟩
  refine ⟨.sub _ k, f.range.subtype, ⟨⟨.mk' (fun z => (⟨𝒵.pos z, f.rangeRestrict z⟩ : Z (.sub _ k)))
    fun x y => Z.ext (𝒵.pos_mul x y) (map_mul f.rangeRestrict x y), Z.continuous_mk 𝒵.continuous_pos (hf.subtype_mk _)⟩, ?_, fun _ => rfl⟩,
    continuous_subtype_val, Subtype.val_injective, fun _ => rfl⟩
  rintro ⟨t, _, z, rfl⟩
  refine ⟨𝒵.real (t - 𝒵.pos z) * z, Z.ext ?_ (Subtype.ext ?_)⟩
  · show 𝒵.pos _ = t
    simp
  · show f _ = f z
    rw [map_mul, real, one_mul]

theorem exists_level {Γ : Type} [Group Γ] [Finite Γ] (π₀ : Onto 𝒵 (Z.flow G₀)) (real : ∀ x, π₀ (𝒵.real x) = Z.tau x)
    (κ : 𝒵 →* Γ) (o : IsOpen (κ.ker : Set 𝒵)) (real' : ∀ x, κ (𝒵.real x) = 1) {E : ℝ} (hE : 2 ≤ E) :
    ∃ (Λ : CompositumGroupData G₀ Γ) (π : Onto 𝒵 (Z.flow Λ.G)), Λ.E = E ∧ (∀ z, Λ.φ (π z).g = (π₀ z).g) ∧ (∀ z, Λ.κ (π z).g = κ z) ∧
      ∀ z, π₀ z = 1 → κ z = 1 → π z = 1 := by
  let κ' : 𝒵 →* QGroup.disc Γ := κ
  have c : Continuous κ' := continuous_of_continuousAt_one κ' (continuousAt_const.congr
    (Filter.eventually_of_mem (o.mem_nhds (one_mem κ.ker)) fun z m => (MonoidHom.mem_ker.1 m).symm))
  obtain ⟨G, ι, π, hι, inj, e⟩ := exists_compositum
    ((MonoidHom.mk' (fun z => (π₀ z).g) fun x y => congrArg Z.g (map_mul π₀.hom x y)).prod κ')
    ((Z.continuous_g.comp (map_continuous π₀.hom)).prodMk c) fun x => Prod.ext (congrArg Z.g (real x)) (real' x)
  refine ⟨⟨G, (MonoidHom.fst ..).comp ι, hι.fst, (MonoidHom.snd G₀ (QGroup.disc Γ)).comp ι,
    (isOpen_discrete ({1} : Set (QGroup.disc Γ))).preimage hι.snd, E, hE⟩, π, rfl, fun z => congrArg Prod.fst (e z),
    fun z => congrArg Prod.snd (e z), fun z a b => Z.ext ?_ (inj ?_)⟩
  · exact (π.pos_hom z).trans ((π₀.pos_hom z).symm.trans (congrArg Z.t a))
  · exact (e z).trans ((Prod.ext (congrArg Z.g a) b).trans (map_one ι).symm)

end AbelianMotives
