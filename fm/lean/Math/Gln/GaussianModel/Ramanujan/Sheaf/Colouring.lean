import Gln.GaussianModel.Ramanujan.Sheaf.Sections
import Gln.GaussianModel.Ramanujan.Variety.ZariskiCovering
import Gln.GaussianModel.Ramanujan.LengthCategory.Basic

namespace RamanujanBound
open CategoryTheory Limits Variety Filter
noncomputable section

variable {k : Type} [CommRing k] {X : Variety k} [X.Projective] {C D : Type} [SmallCategory C] [Abelian C] [SemiLength C] [SmallCategory D] [Abelian D]
  [SemiLength D] {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] {π : X.Covering Γ} {𝒞 : Colours Ω} [𝒞.Invariant Γ] {E : X.Sheaf C}

def Variety.Covering.Compact.IsMap (γ : Γ) (V V' : π.Compact) (u : V.V →ₗ[X.A] V'.V) : Prop := X.supp u.range ⊆ (γ • V.piece ⊓ V'.piece).base

theorem Variety.Covering.Compact.supp_subset (V : π.Compact) : X.supp V.V ⊆ π.Z := fun _ h => let ⟨_, m⟩ := V.supp_le h; V.piece.mem_Z m

instance [r : E.RegularNear π.Z] (V : π.Compact) : (E.tensor V.V).IsRegular := r.out _ V.supp_subset

variable (E π 𝒞) in
structure GrMod.Colouring where
  [regular : E.RegularNear π.Z]
  e (V : π.Compact) : 𝒞 → (E.sec V.V ⟶ E.sec V.V)
  rules (V : π.Compact) : SetRules (e V)
  bounded (V : π.Compact) (a : X.G) : ∃ c, ∀ B, rank ((e V B).app a) ≤ c * 𝒞.mass B
  natural {γ : Γ} {V V' : π.Compact} {u : V.V →ₗ[X.A] V'.V} {g : X.G} (B : 𝒞) (m : (E.sec V.V).el) : u ∈ V.V.homDeg V'.V g → V.IsMap γ V' u →
    E.secLin u ((e V B).el m) = (e V' (γ • B)).el (E.secLin u m)

variable (X) in
structure Variety.IsHilbert (f P : X.G → ℝ) : Prop where
  polynomial : ∃ r, ∀ l : List X.G, r ≤ l.length → l.foldr fwdDiff P = 0
  eq : P =ᶠ[X.large] f

variable (X) in
def Variety.hilbert (f : X.G → ℝ) : X.G → ℝ := Classical.epsilon (X.IsHilbert f)

def GrMod.euler (E : X.Sheaf C) : X.G → ℝ := X.hilbert fun a => len (E.obj a)

namespace GrMod.Colouring
variable (c : E.Colouring π 𝒞) {γ : Γ} {V V' : π.Compact} {a b : X.G}

abbrev space (V : π.Compact) (a : X.G) : Coloured 𝒞 C where
  obj := (E.sec V.V).obj a
  e B := (c.e V B).app a
  rules := ⟨congr_app (c.rules V).top a, fun A B => congr_app ((c.rules V).inf A B) a, fun h => congr_app ((c.rules V).sup h) a⟩
  bounded := c.bounded V a

theorem isMap {u : V.V →ₗ[X.A] V'.V} (h : V.IsMap γ V' u) (hu : u ∈ V.V.homDeg V'.V (b - a)) :
    (c.space V a).IsMap γ (c.space V' b) (E.secHom u a b) := fun B => obj_ext fun m => by
  have := c.regular
  simp only [Functor.map_comp, ModuleCat.comp_apply, E.of_secHom hu, ← modMap_of, c.natural B _ hu h]

def euler (V : π.Compact) (B : 𝒞) : X.G → ℝ := X.hilbert fun a => rank ((c.e V B).app a)

variable (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] {w : ℝ} [Scales T w]

def map : Colouring π 𝒞 (E.map T) :=
  haveI := c.regular
  { e V B := (E.secIso V.V T).hom ≫ (mapCoefficientsFunctor _ T).map (c.e V B) ≫ (E.secIso V.V T).inv
    rules V := ⟨by rw [(c.rules V).top, (mapCoefficientsFunctor _ T).map_id, Category.id_comp, Iso.hom_inv_id],
      fun A B => by rw [(c.rules V).inf, (mapCoefficientsFunctor _ T).map_comp]; simp only [Category.assoc, Iso.inv_hom_id_assoc],
      fun h => by rw [(c.rules V).sup h, (mapCoefficientsFunctor _ T).map_add, Preadditive.add_comp, Preadditive.comp_add]⟩
    bounded V a := by
      obtain ⟨d, h⟩ := c.bounded V a
      refine ⟨|w| * d, fun B => (rank_comp_le_right ..).trans ((rank_comp_le_left ..).trans ((rank_map T _).trans_le ?_))⟩
      rw [mul_assoc]; exact mul_le_mul (le_abs_self w) (h B) (rank_nonneg _) (abs_nonneg w)
    natural {γ V V' u g} B m hu h := by
      induction m using mod_induction with
      | add m n a b => simp only [map_add, a, b]
      | of a m =>
        replace hu : u ∈ V.V.homDeg V'.V (g + a - a) := by simpa
        simp only [modMap_of, ← of_secHom _ hu, ← ModuleCat.comp_apply, ← (FreydMitchellEmbedding D).map_comp]
        refine congrArg _ (congrArg (fun f => (FreydMitchellEmbedding D).map f m) ?_)
        rw [← cancel_mono ((E.secIso V'.V T).hom.app _)]
        simp only [comp_app, Category.assoc]
        rw [secHom_secIso, secHom_secIso_assoc, inv_hom_app_assoc, inv_hom_app, Category.comp_id]
        exact _ ≫= (T.map_comp ..).symm.trans ((T.congr_map (c.isMap h hu B)).trans (T.map_comp ..)) }

theorem map_e [E.RegularNear π.Z] (V : π.Compact) (B : 𝒞) :
    (c.map T).e V B ≫ (E.secIso V.V T).hom = (E.secIso V.V T).hom ≫ (mapCoefficientsFunctor _ T).map (c.e V B) := by
  simp only [map, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end GrMod.Colouring
end
end RamanujanBound
