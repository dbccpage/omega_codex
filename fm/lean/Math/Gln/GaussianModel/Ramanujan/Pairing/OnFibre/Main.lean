import Gln.GaussianModel.Ramanujan.Pairing.OnFibre.LabelRestrictions
import Gln.GaussianModel.Ramanujan.Cycles.Tor.SubschemeProduct

noncomputable section
namespace RamanujanBound.Pairing
open CategoryTheory Limits Variety Value
open Lift (underMap near toNear colour nearMap Presents)

variable {k : Type} [Field k] {P : Variety k} [P.Projective] {Γ Ω : Type} [Group Γ] {π : P.Covering Γ} [MeasurableSpace Ω] {𝒞 : Colours Ω}
  [MulAction Γ Ω] [𝒞.Invariant Γ] (p : ℕ) [Fact p.Prime] [CharP k p]

structure IsOverlap (z : P.Point) (T : π.Piece) (A : 𝒞) (l : P.Mod → 𝒞 → ℝ) : Prop where
  additive : Variety.IsAdditive (.Ici z ∩ T.base) l
  value {y γ} : z ≤ y → (y, γ) ∈ T.pts → ∀ g A', l (y.sheaf.twist g) A' = y.sheaf.rootEuler p g * 𝒞.mass ((π.move z y)⁻¹ • A' ⊓ γ⁻¹ • A)

namespace Value

variable {I : Ideal P.A} [P.Homog I] {M : Type} [AddCommGroup M] {l : P.Mod → M} {S : Set P.Point}

theorem isAdditive_direct (h : Variety.IsAdditive S l) {S' : Set (P.cut I).Point} (m : Set.MapsTo (P.cutMap I).pt S' S) {M' : Type} [AddCommGroup M']
    (φ : M → M') (add : ∀ a b, φ (a + b) = φ a + φ b) : Variety.IsAdditive S' fun V => φ (l ((P.cutMap I).direct V)) :=
  ⟨fun z => (congrArg φ (h.null ((P.cutMap I).null_direct z))).trans (map_zero (AddMonoidHom.mk' φ add)), fun f g o i e s =>
    (congrArg φ (h.exact ((P.cutMap I).directMap f) ((P.cutMap I).directMap g)
      ⟨(P.cutMap I).coherent_direct o.1, ((P.cutMap I).supp_direct _).trans_subset (m.mono_left o.2).image_subset⟩ i e s)).trans (add ..)⟩

theorem apply_direct (h : Variety.IsAdditive S l) {y : P.Point} (m : .Ici y ⊆ S) {J : Ideal (P.cut I).A} [(P.cut I).Homog J]
    (e : y.ideal = J.comap (P.cutMap I).ring) (g : P.G) : l ((P.cutMap I).direct (((P.cut I).O.quot J).twist g)) = l (y.sheaf.twist g) := by
  let u := y.ideal.mapQ J (P.cutMap I).ring.toSemilinearMap e.le
  have b : Function.Bijective u := ⟨(injective_iff_map_eq_zero _).2 <| y.ideal.mkQ_surjective.forall.2 fun a z =>
    (Submodule.Quotient.mk_eq_zero _).2 (e.ge ((Submodule.Quotient.mk_eq_zero J).1 z)),
    .of_comp (g := y.ideal.mkQ) (J.mkQ_surjective.comp Ideal.Quotient.mk_surjective)⟩
  exact ((Mod.Like.of_isoOn ((P.cutMap I).toDirect (N := y.sheaf.twist g) (V := ((P.cut I).O.quot J).twist g) u
    (by rintro _ _ ⟨a, m, rfl⟩; exact ⟨_, (P.cutMap I).map_mem m, rfl⟩)) (.of_bijective b)).apply_eq h
      ⟨.of_finite, (on_zeros (W := y.sheaf) Ideal.annihilator_quotient.ge).2.trans m⟩).symm

theorem exists_real (c : Coords P) (O : π.Operators 𝒞) {z : P.Point} (hz : z ∈ π.Z) {D D' : LenCat k} {w : ℝ} (F : LenFunctor k D D' w) {N : GrMod O.deg D}
    (h : LiesOn I N) (g : P.G) : ∃ (R : Type) (_ : Ring R) (_ : BigLength R) (U : D ⥤ ModuleCat.{0} R) (_ : U.Additive) (_ : PreservesFiniteLimits U)
    (_ : PreservesFiniteColimits U) (E : _) (_ : (((c.cut I).axes (cutAlg O.toAlg I)).of R).obj ((real U h).twist g) ≅ E), (∀ W, elen (U.obj W) ≠ ⊤) ∧
      (∀ {A B} (f : A ⟶ B), (erank (U.map f)).toReal = w * rank f) ∧
      c.cls O I hz ((N.twist g).map F.toFunctor) = (c.setting O I z).cls (c.fibreColourSections O I hz) (cutSheaf I z) E := by
  have h' : LiesOn (𝒜 := O.toAlg) I ((N.twist g).map F.toFunctor) := fun x m a b => (F.congr_map (h x m ..)).trans (F.map_zero ..)
  refine ⟨_, _, _, F.toFunctor ⋙ (large D').F, inferInstance, comp_preservesFiniteLimits .., comp_preservesFiniteColimits .., _, ?_,
    fun W => ((large D').elen_obj _).trans_ne ENNReal.ofReal_ne_top, fun f => ?_, c.cls_eq O I hz h'⟩
  · refine Functor.mapIso _ (GrMod.isoMk (fun _ => .refl _) fun a b => (toCut_surjective O.toAlg I).forall.2 fun x => ?_)
    exact (Category.comp_id _).trans (.trans ((large D').F.congr_map ((F.congr_map (h.act_toCut _ _ x)).trans (h'.act_toCut a b x).symm)) (Category.id_comp _).symm)
  · rw [← rank_map F.toFunctor, Functor.comp_map, (large D').erank_map, ENNReal.toReal_ofReal (rank_nonneg _)]

end Value

variable {p} [P.Integral] [π.Smooth] (c : Coords P) {O : π.Operators 𝒞} {I : Ideal P.A} [P.Homog I] {z : P.Point} (hz : z ∈ π.Z) (le : I ≤ z.ideal)
  (perfect : (P.cut I).Perfect (cutSheaf I z)) {D D' D'' : LenCat k} (L : O.Start p D D') {W : D} {N : GrMod O.deg D'} {w : ℝ} (F : LenFunctor k D' D'' w)
include perfect

include le in
theorem Coords.cls_label {l : P.Mod → ℝ} (add : Variety.IsAdditive (.Ici z) l) (value : ∀ y ≥ z, ∀ g, l (y.sheaf.twist g) = y.sheaf.rootEuler p g)
    {q : L.module.obj W ⟶ N} (h : ∀ b, Presents (underMap (𝒜 := O.toAlg) q).el (I • ⊤) b) (g : P.G) :
    c.cls O I hz ((N.twist g).map F.toFunctor) = (w * len W * z.sheaf.rootEuler p g) • 𝒞.mass := by
  obtain ⟨o, desc⟩ := liesOn_of_presents h
  obtain ⟨R, _, _, U, _, _, _, E, ι, fin, scale, e⟩ := exists_real c O hz F o g
  have quot := isQuotient_fromPull U o o q (.of_forall fun b => presents_mod U (h b))
  have lies : Set.MapsTo (P.cutMap I).pt ((P.cut I).zeros (z.ideal.map (P.cutMap I).ring)) (.Ici z) := fun _ => (P.cutMap I).le_pt.2
  refine e.trans ((cls_of_flatOn (c.admits O I hz perfect) (fun _ m => le_trans (α := Ideal P.A) hz (lies m))
    ((quot.flatOn (flatOn_label U L W Covering.Smooth.out) (Ideal.map_quotient_self I)).of_equiv (nonempty_untwist _ _ _).some.symm)
    (agrees_twist (isAdditive_direct add lies (fun x => (w * len W * x) • 𝒞.mass) (by simp [mul_add, add_smul])) le_rfl (fun y m => ?_) g) ι).trans ?_)
  · have base : P.zeros ((P.cutMap I).pt y).ideal ⊆ (π.closure z hz 1).base := fun _ l => Covering.base_closure.ge (le_trans (α := P.Point) (lies m) l)
    obtain ⟨f, e⟩ := desc ((toNear L base).app W) (liesOn_mono (liesOn_near L W base) (le.trans (lies m)))
    convert restricts U L W c hz fin scale y (lies m) base o quot.surj e (Category.id_comp (𝟙 N)) (A := ⊤)
      (GrMod.hom_ext fun b => ((Category.id_comp _).trans (Category.id_comp _)).trans
        ((_ ≫= ((L.colouring W).space _ b).rules.top).trans (Category.comp_id _)).symm) using 2 with g
    rw [apply_direct add (Set.Ici_subset_Ici.2 (lies m)) (P.ideal_pt_cut I y), value _ (lies m)]
    ext A; simp [mul_assoc]
  · rw [apply_direct add le_rfl (J := z.ideal.map (P.cutMap I).ring) (Ideal.comap_map_mk le).symm, value z le_rfl]

theorem Coords.cls_colour {T : π.Piece} {J : Ideal P.A} [P.Homog J] (base : P.zeros J ⊆ T.base) (le : I ≤ J) {A : 𝒞} {l} (hl : IsOverlap p z T A l)
    {r : (near L (T.cyclic J base)).obj W ⟶ N} {i} (ir : i ≫ r = 𝟙 _) (ri : r ≫ i = (colour L (T.cyclic J base) A).app W) (g : P.G) :
    c.cls O I hz ((N.twist g).map F.toFunctor) = (w * len W) •
      Variety.altSum (fun V => l (((P.cutMap I).direct V).twist g)) ((cutSheaf I z).tor ((P.cut I).O.quot (J.map (P.cutMap I).ring))) := by
  have n := liesOn_mono (liesOn_near L W base) le
  have o := liesOn_summand n ir
  obtain ⟨R, _, _, U, _, _, _, E, ι, fin, scale, e⟩ := exists_real c O hz F o g
  obtain ⟨θ⟩ := nonempty_untwist (P.cut I) (real U o) g
  have lies {y} (m : y ∈ (P.cut I).zeros (z.ideal.map (P.cutMap I).ring ⊔ J.map (P.cutMap I).ring)) :
    z ≤ (P.cutMap I).pt y ∧ J ≤ ((P.cutMap I).pt y).ideal := (sup_le_iff.1 m).imp (P.cutMap I).le_pt.2 (P.cutMap I).le_pt.2
  have flat := (isQuotient_near U L W base le).flatOver ((flatOn_label U L W Covering.Smooth.out).mono fun _ m => T.mem_Z (base ((P.cutMap I).le_pt.2 m)).choose_spec)
    (realLin U o n i ∘ₗ θ.toLinearMap) (θ.symm.toLinearMap ∘ₗ realLin U n o r) (LinearMap.ext fun t => θ.symm_apply_eq.2 (realLin_retract U n o ir _))
  refine e.trans ((cls_of_flatOver (c.admits O I hz perfect)
    (fun a m t => θ.injective (by rw [map_smul, kills_real U o (liesOn_summand (liesOn_near L W base) ir) a m, map_zero])) flat
    (agrees_twist (isAdditive_direct hl.additive (fun _ m => ⟨(lies m).1, base (lies m).2⟩) ((w * len W) • ·) (smul_add _)) le_sup_left (fun y m => ?_) g) ι).trans ?_)
  · obtain ⟨hy, hJ⟩ := lies m
    obtain ⟨γ, mem⟩ := base hJ
    have base' : P.zeros ((P.cutMap I).pt y).ideal ⊆ (π.closure z hz 1).base := fun _ l => Covering.base_closure.ge (hy.trans l)
    have := Lift.hasSat_quot L base' W
    have map : (T.cyclic J base).IsMap (π.move z ((P.cutMap I).pt y) * γ⁻¹) (Covering.Piece.cyclic _ _ base') (shrink hJ).hom := fun x s =>
      have l : (P.cutMap I).pt y ≤ x := supp_quot_ring.le ((InjOn.of_injective (S := .univ) (Submodule.injective_subtype _)).supp ⟨trivial, s⟩)
      ⟨1 * π.move z x, Covering.Piece.mem_smul.2 (by simpa [← π.move_mul hz hy l, mul_assoc] using T.spec mem l), hy.trans l, rfl⟩
    convert restricts U L W c hz fin scale y hy base' n (isQuotient_near U L W base le).surj
      (f := (nearMap L (V := T.cyclic J base) (V' := Covering.Piece.cyclic _ _ base') (shrink hJ)).app W)
      (GrMod.hom_ext (GrMod.congr_app (Lift.toCyclic_secMap J (L.sheaf.obj W) hJ) :)) ir
      (((reassoc_of% ri) _).trans (GrMod.hom_ext (GrMod.congr_app ((L.colouring W).e_secMap map A) :))) (A := (π.move z ((P.cutMap I).pt y) * γ⁻¹) • A) using 2 with g
    rw [apply_direct hl.additive (fun _ l => ⟨hy.trans l, base (hJ.trans l)⟩) (P.ideal_pt_cut I y)]
    ext A'
    rw [Pi.smul_apply, hl.value hy mem, ← 𝒞.mass_smul (π.move z ((P.cutMap I).pt y)), Colours.smul_inf, smul_inv_smul, mul_smul (π.move ..), smul_eq_mul]
  · simp only [Variety.altSum, smul_finsum, smul_comm (w * len W)]; rfl

end RamanujanBound.Pairing
