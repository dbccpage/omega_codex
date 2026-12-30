import Gln.GaussianModel.Ramanujan.Cycles.ChernClass

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory Covering
variable {k : Type} [Field k] {X : Variety k} [X.Projective] {Γ Γ' M M' : Type} [Group Γ] [Group Γ'] [AddCommGroup M] [Module ℂ M] [AddCommGroup M']
  [Module ℂ M'] {C : X.Covering Γ} {C' : X.Covering Γ'} {ρ : Representation ℂ Γ M} {ρ' : Representation ℂ Γ' M'} {c : X.Point → M} {V : X.Mod}
  {x : X.Point}

structure LocalSystemAddMap (C : X.Covering Γ) (ρ : Representation ℂ Γ M) (C' : X.Covering Γ') (ρ' : Representation ℂ Γ' M') where
  map : X.Point → M →+ M'
  subset : C.Z ⊆ C'.Z
  comm {x y : X.Point} (m : M) : x ∈ C.Z → x ≤ y → map x (ρ (C.move x y) m) = ρ' (C'.move x y) (map y m)

@[simps] def LocalSystemAddMap.ofSection (C : X.Covering Γ) (c : X.Point → M') (h : C.Z ⊆ C'.dom ρ' c) : LocalSystemAddMap C (.trivial ℂ Γ ℂ) C' ρ' :=
  ⟨fun x => (smulAddHom ℂ M').flip (c x), fun _ m => (h m).1, fun a z l => by simp [← (h z).2 _ l]⟩

variable (R : LocalSystemAddMap C ρ C' ρ')

theorem LocalSystemAddMap.dom_subset : C.dom ρ c ⊆ C'.dom ρ' fun x => R.map x (c x) :=
  fun _ h => ⟨R.subset h.1, fun y l => by rw [← R.comm _ h.1 l, ← h.2 y l]⟩

theorem LocalSystemAddMap.exists_map :
    ∃ φ : C.Test ρ →+ C'.Test ρ', ∀ x ∈ C.Z, ∀ V : X.Mod, V.Over x → ∀ m, φ (C.symbol ρ x V m) = C'.symbol ρ' x V (R.map x m) :=
  Test.exists_addHom (l := fun x V m => C'.symbol ρ' x V (R.map x m)) (fun _ => ⟨fun m => isFamily_symbol.null (R.dom_subset m),
    fun f g m => isFamily_symbol.exact f g (R.dom_subset m), fun m => isFamily_symbol.spec (R.dom_subset m)⟩) (by simp)

namespace Test

def recolour : C.Test ρ →+ C'.Test ρ' := R.exists_map.choose

theorem recolour_symbol (z : x ∈ C.Z) (o : V.Over x) (m : M) : recolour R (C.symbol ρ x V m) = C'.symbol ρ' x V (R.map x m) :=
  R.exists_map.choose_spec x z V o m

theorem recolour_gen (z : x ∈ C.Z) (m : M) : recolour R (C.gen ρ x m) = C'.gen ρ' x (R.map x m) := recolour_symbol R z x.over m

theorem recolour_of (o : V.IsCoherentSupportedIn (C.dom ρ c)) : recolour R (C.of ρ c V) = C'.of ρ' (fun x => R.map x (c x)) V :=
  ((C.isAdditive_of ρ c).map (recolour R)).eq ((C'.isAdditive_of ρ' _).mono R.dom_subset) o fun x s g => by
    rw [of_eq_symbol (o.2 s) (x.over.twist g), of_eq_symbol (R.dom_subset (o.2 s)) (x.over.twist g), recolour_symbol R (o.2 s).1 (x.over.twist g)]

theorem recolour_smul {a b : ℂ} (h : ∀ x ∈ C.Z, ∀ m, R.map x (a • m) = b • R.map x m) (t : C.Test ρ) : recolour R (a • t) = b • recolour R t := by
  refine symbol_induction (by simp) (fun _ _ p q => by simp [p, q]) (fun x z V o m => ?_) t
  rw [← map_smul, recolour_symbol R z o, recolour_symbol R z o, h x z, map_smul]

theorem recolour_twist (g : X.G) (t : C.Test ρ) : recolour R (twist g t) = twist g (recolour R t) := by
  refine induction (by simp) (fun _ _ p q => by simp [p, q]) (fun _ _ _ _ _ o => ?_) t
  rw [twist_of o, recolour_of R o, recolour_of R (o.twist g), twist_of (o.mono R.dom_subset)]

theorem recolour_todd (g : X.G) (t : C.Test ρ) : recolour R (todd g t) = todd g (recolour R t) := map_todd' _ (recolour_twist R g) t
theorem recolour_chern (g : X.G) (t : C.Test ρ) : recolour R (chern g t) = chern g (recolour R t) := map_chern' _ (recolour_twist R g) t

theorem recolour_mem_below {j : ℕ} {t : C.Test ρ} (h : t ∈ C.below ρ j) : recolour R t ∈ C'.below ρ' j := by
  obtain ⟨f, s, rfl⟩ := exists_sum_gen h
  rw [Finsupp.sum, map_sum]
  exact sum_mem fun x m => by rw [recolour_gen R (s x m).1]; exact gen_mem_below (s x m).2 _

end Test
end RamanujanBound.Variety
