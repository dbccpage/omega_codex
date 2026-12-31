import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.CircleCharacters
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.ComponentField
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.Assembly
import Gln.Results.Clauses.GaloisRepresentations.LGroup.ShapiroLemma
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.SchurOrthogonality
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Centre

set_option autoImplicit false

noncomputable section

open NumberField Topology Function
open GeneralLinearForms.Unique (Cpt Over componentMapKernel s_centre s_char s_small)
open Subgroup (connectedComponentOfOne)

namespace MainClauses.ArithmeticGeometry.Name
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param MainClauses.ArithmeticGeometry.Joint
open CharactersWithLocalConditions (Fld Gal)
open Lift (U)
open Transfer (Grp)
open Field (el matrix_conj_eq_val)

namespace Types

section
variable {G Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {δ : G →ₜ* Γ}

omit [IsTopologicalGroup Γ] in
theorem mem_iff [TotallyDisconnectedSpace Γ] (o : Over δ) (u : G) : u ∈ connectedComponentOfOne G ↔ δ u = 1 :=
  ⟨fun m => (isPreconnected_connectedComponent.image _ δ.continuous.continuousOn).subsingleton ⟨u, m, rfl⟩ ⟨1, mem_connectedComponent, map_one δ⟩,
    fun m => o.2.isPreconnected.subset_connectedComponent (one_mem (componentMapKernel δ)) m⟩

theorem isOpen_map [CompactSpace G] [T2Space Γ] (s : Surjective δ) {V : Subgroup G} (o : IsOpen (V : Set G)) : IsOpen (V.map δ.toMonoidHom : Set Γ) :=
  have := V.quotient_finite_of_isOpen o
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (V.map δ.toMonoidHom).FiniteIndex := ⟨ne_zero_of_dvd_ne_zero this.1 (V.index_map_dvd s)⟩
  Subgroup.isOpen_of_isClosed_of_finiteIndex _ ((V.isClosed_of_isOpen o).isCompact.image δ.continuous).isClosed

theorem le_open {V : Subgroup G} (o : IsOpen (V : Set G)) : connectedComponentOfOne G ≤ V :=
  IsClopen.connectedComponent_subset ⟨V.isClosed_of_isOpen o, o⟩ V.one_mem

omit [IsTopologicalGroup Γ] in
theorem mem_open [TotallyDisconnectedSpace Γ] (up : Over δ) {V : Subgroup G} (o : IsOpen (V : Set G)) {u : G} (m : δ u ∈ V.map δ.toMonoidHom) : u ∈ V :=
  have ⟨v, m, d⟩ := m
  have d : δ v = δ u := d
  (V.mul_mem_cancel_left (V.inv_mem m)).1 (le_open o ((mem_iff up _).2 (by rw [map_mul, map_inv, d, inv_mul_cancel])))

omit [IsTopologicalGroup G] [IsTopologicalGroup Γ] in
theorem map_conj (a b : G) : δ (a⁻¹ * b * a) = (δ a)⁻¹ * δ b * δ a := by rw [map_mul, map_mul, map_inv]

omit [IsTopologicalGroup Γ] in
theorem closed_map [CompactSpace G] [T2Space Γ] (χ : connectedComponentOfOne G →ₜ* Circle) : IsClosed ((componentMapKernel χ).map (δ.toMonoidHom.comp (Subgroup.subtype _)) : Set Γ) :=
  have : CompactSpace (connectedComponentOfOne G) := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  ((GeneralLinearForms.Unique.isClosed_continuousHomKer χ).isCompact.image (δ.continuous.comp continuous_subtype_val)).isClosed
end

variable {D : Datum} {k : Fld} [NumberField k] {c : Qb ≃ₐ[k] AlgebraicClosure k} {γ : Grp D k →ₜ* AbsGaloisGroupOf k}

theorem gal_one (g : IsGal c γ) {z : Grp D k} (e : D.gal z = 1) : γ z = 1 :=
  AlgEquiv.ext (c.surjective.forall.2 fun a => (g.apply z a).trans (congrArg (fun s : GQ => c (s a)) e))

theorem exists_open (g : IsGal c γ) {W : Subgroup (AbsGaloisGroupOf k)} (o : IsOpen (W : Set (AbsGaloisGroupOf k))) : ∃ N : Subgroup GQ, IsOpen (N : Set GQ) ∧ N ≤ Gal k ∧ ∀ z : Grp D k, D.gal z ∈ N → γ z ∈ W := by
  refine ⟨(W.comap (LGroupGaloisRepresentations.gal c).symm.toMonoidHom).map (Gal k).subtype, k.fixingSubgroup_isOpen.isOpenMap_subtype_val _ (o.preimage (LGroupGaloisRepresentations.ShapiroLemma₂.continuous_gal_symm c)),
    Subgroup.map_subtype_le _, fun z ⟨s, m, e⟩ => ?_⟩
  have : γ z = (LGroupGaloisRepresentations.gal c).symm s := AlgEquiv.ext (c.surjective.forall.2 fun a => (g.apply z a).trans (e ▸ (congrArg (fun b => c (s.val b)) (c.symm_apply_apply a)).symm))
  exact this ▸ m

variable (k) in
def along (x : D.Z) : ℂˣ →ₜ* Grp D k := ⟨MonoidHom.mk' (el k x) fun s t => Subtype.ext (by
    change x⁻¹ * D.ι (s * t) * x = x⁻¹ * D.ι s * x * (x⁻¹ * D.ι t * x)
    rw [map_mul]
    group), ((continuous_const.mul D.ι_cont).mul continuous_const).subtype_mk _⟩

end Types
open Types

set_option maxHeartbeats 800000 in
theorem s_types (gen : St_generic) (fld : St_field) (fib : St_fibre) (weil : St_weil) : St_types := fun D all k _ n ρ c γ g mo => by
  obtain ⟨i1, i2, i3, generic, -⟩ := gen k
  have := generic.td
  have := secondU
  have := compact_image (ρ.prod γ)
  have : IsTopologicalGroup (image (ρ.prod γ)) := subGroup _
  obtain ⟨L, q, F⟩ := fld D k (all k) n ρ
  obtain ⟨r, j, δ, -, val, -, up, qr, -⟩ := fib D k n ρ L q c γ F g
  have mem (u) : u ∈ connectedComponentOfOne (image (ρ.prod γ)) ↔ u.val.2 = 1 := (val u).2 ▸ mem_iff up u
  have one (x t) : γ (el k x t) = 1 := gal_one g (show D.gal (x⁻¹ * D.ι t * x) = 1 by simp [D.ι_gal])
  let κ (x : D.Z) : ℂˣ →* connectedComponentOfOne (image (ρ.prod γ)) := ((toImage (ρ.prod γ)).comp (along k x)).toMonoidHom.codRestrict _ fun t => (mem _).2 (one x t)
  have ext {a b : connectedComponentOfOne (image (ρ.prod γ))} (e : a.val.val.1 = b.val.val.1) : a = b :=
    Subtype.ext (Subtype.ext (Prod.ext e (((mem _).1 a.2).trans ((mem _).1 b.2).symm)))
  have neg (x) : κ x (-1) = κ 1 (-1) := ext (Subtype.ext ((matrix_conj_eq_val ρ x _).symm.trans (((mo x).2.trans (mo 1).2.symm).trans (matrix_conj_eq_val ρ 1 _))))
  have at' (x t) (z : Grp D k) (e : z.val = x⁻¹ * D.ι t * x) : (κ x t).val = toImage _ z := congrArg (toImage (ρ.prod γ)) (Subtype.ext e.symm)
  refine ⟨fun x => κ x, at', mem, neg, fun χ => ?_⟩
  choose h hh using fun x => exists_type (χ.toMonoidHom.comp (κ x)) (χ.continuous.comp (((toImage (ρ.prod γ)).comp (along k x)).continuous.subtype_mk _)) fun t p =>
    (congrArg χ (ext (b := κ x 1) (Subtype.ext ((matrix_conj_eq_val ρ x t).symm.trans ((((mo x).1 t p).trans ((mo x).1 1 (by simp)).symm).trans (matrix_conj_eq_val ρ x 1)))))).trans (χ.toMonoidHom.comp (κ x)).map_one
  have ty (x) (t : ℂˣ) : (χ (κ x t) : ℂ) = ((t : ℂ) / ‖(t : ℂ)‖) ^ (h ∘ surjInv D.onto) (D.gal x) := by
    refine Eq.trans (congrArg _ ?_) (hh _ t)
    have e := surjInv_eq D.onto (D.gal x)
    generalize surjInv D.onto (D.gal x) = y at e
    have e : D.gal (y⁻¹ * x) = 1 := by rw [map_mul, map_inv, e, inv_mul_cancel]
    let w : Grp D k := ⟨y⁻¹ * x, Subgroup.mem_comap.2 (e ▸ one_mem _)⟩
    let a : connectedComponentOfOne (image (ρ.prod γ)) := ⟨toImage _ w, (mem _).2 (gal_one g e)⟩
    have : κ x t = a⁻¹ * κ y t * a := Subtype.ext ((at' x t (w⁻¹ * el k y t * w) (by
      change (y⁻¹ * x)⁻¹ * (y⁻¹ * D.ι t * y) * (y⁻¹ * x) = _
      group)).trans (map_conj _ _))
    exact (congrArg χ this).trans ((map_conj _ _).trans (inv_mul_cancel_comm _ _))
  refine ⟨_, ty, ?_, fun z => ContinuousMonoidHom.ext fun u => ?_⟩
  · obtain ⟨V, ψ, ⟨-, o⟩, e⟩ := ((s_centre s_char s_small).2 ⟨image (ρ.prod γ)⟩).2.2.2.2.2.2.2 χ
    obtain ⟨N, oN, le, hN⟩ := exists_open g (isOpen_map up.1 o)
    let i : N.comap D.gal →* Grp D k := Subgroup.inclusion (Subgroup.comap_mono le)
    have inV (z) : toImage (ρ.prod γ) (i z) ∈ V := mem_open up o ((congrArg (· ∈ _) (val _).2).mpr (hN (i z) z.2))
    refine weil D all N (ψ.comp ⟨((toImage (ρ.prod γ)).toMonoidHom.comp i).codRestrict V inV,
      ((toImage (ρ.prod γ)).continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩) _ ((h ∘ surjInv D.onto) (D.gal 1)) oN
      (fun x t z p => (congrArg _ (e (κ x t) ⟨_, inV z⟩ (at' x t (i z) p).symm)).trans (ty x t)) (D.onto.forall.2 fun x => even ?_)
    exact ((ty x _).symm.trans (congrArg (fun a => (χ a : ℂ)) (neg x))).trans (ty 1 _)
  · let f : image (ρ.prod γ) →ₜ* U n := (standard _).comp j
    obtain ⟨a, m, e⟩ := Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 (by
      rintro y ⟨x, t, e⟩
      exact ⟨κ x t, Circle.ext ((ty x t).trans (by rw [z]; exact zpow_zero _)), (val _).1.trans (Subtype.ext (e.trans (matrix_conj_eq_val ρ x t)).symm)⟩)) (closed_map (δ := f) χ)
      ((F.generated (j u)).1 ((qr _).trans ((congrArg r ((mem_iff up _).1 u.2)).trans r.map_one)))
    exact (congrArg χ (ext (((val _).1.symm.trans e).trans (val _).1))).symm.trans m

end MainClauses.ArithmeticGeometry.Name
