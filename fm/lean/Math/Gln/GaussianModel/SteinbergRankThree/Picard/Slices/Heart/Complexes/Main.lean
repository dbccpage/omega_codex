import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.Bounded.BoundedComplexes
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.AbelianModel
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.TwistedMaps
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.NearlyRegularCubes

namespace SteinbergRankThree.Picard.Slices
open CategoryTheory Limits Cubes Loose
open ObjectProperty (homMk)

variable {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S] {D : ι → ℕ} (R : Pencils ι S)

theorem Pencils.exists_complexes (h : 1 ≤ D) : ∃ C ≥ 0, ∀ E : Graded R.sec D, E.Regular R.x → Nonempty (Complexes R E C) := by
  refine ⟨4 ^ (∑ k, D k) * unitMass, mul_nonneg (by positivity) unitMass_nonneg, fun E r => ?_⟩
  obtain ⟨m⟩ := nonempty_model R r
  obtain ⟨O, H⟩ := exists_loose ι m.𝒜
  have bdd (M : Deg ι ⥤ m.𝒜) (a) : O.bounded (cube.obj ((tw a).obj M)) :=
    (H 0 0 le_rfl M (by rintro k _ _ _ _ rfl l; simpa using l k)).bounded a
  let X M a : O.Core := ⟨_, bdd M a⟩
  have ext {A B : O.Core} {f g : A ⟶ B} : f.hom = g.hom → f = g := ObjectProperty.hom_ext _
  exact ⟨{
    T := O.Core
    lines := O.lines
    X := X m.M
    isModule := by simpa only [mul_zero] using (H D 0 le_rfl _ m.near).lines le_rfl (G := fun a => cls (X m.M a)) (fun _ => rfl) fun _ l => m.rank_eq (l.trans h)
    act a b s := homMk (cube.map (m.act a b s))
    act_one _ := ext ((cube.congr_map (m.act_one _)).trans (cube.map_id _))
    act_add e _ s t := ext ((cube.congr_map (m.act_add e s t)).trans cube.map_add)
    act_mul e f _ s t := ext ((cube.congr_map (m.act_mul e f s t)).trans (cube.map_comp ..))
    act_eq_zero _ s k := ext ((cube.congr_map (m.act_eq_zero _ s k)).trans (cube.map_zero ..))
    exact e f l := by
      have := cone_lift (m.act_x e) (m.act_x f) (m.reg.tw (by simpa only [← add_assoc, e, f]))
      exact val_injective ((val_cone_lift ..).trans this)
    prev {a b k B} f e l := by
      obtain ⟨B', f', g, c, d⟩ := exists_prev (m.act_x e) (m.reg.tw (by rwa [← add_assoc, e])) f.hom
      exact ⟨⟨B', (congrArg O.Bounded c).mpr (B.2.vadd _)⟩, homMk f', fun i => (g i).elim fun g z => ⟨homMk g, ext z⟩,
        val_injective (by rwa [val_vadd]), val_injective (by rwa [val_vadd, val_cone, val_cone])⟩
    next {a b k B} f _ e l := by
      obtain ⟨B', f', g, z, y, c, d⟩ := exists_next (m.act_x e) (m.reg.tw (by rwa [← add_assoc, e])) f.hom
      refine ⟨⟨B', (congrArg O.Bounded c).mpr (B.2.vadd _)⟩, homMk f', biprod.desc (homMk (g 1)) (-homMk (g 0)), ?_,
        val_injective (by rwa [val_shift, val_vadd, val_cone_desc]), val_injective (by rwa [val_vadd]),
        val_injective (by rwa [val_vadd, val_cone, val_cone])⟩
      apply biprod.hom_ext' <;> simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.inl_desc, biprod.inr_desc, Preadditive.neg_comp, neg_inj] <;>
        exact ext (z _)
    sub A := X (m.sub A)
    incl A a := homMk (cube.map ((tw a).map (m.incl A)))
    incl_act l e _ s := (m.incl_act l e s).elim fun g z =>
      ⟨homMk (cube.map g), ext ((cube.map_comp ..).symm.trans ((cube.congr_map z).trans (cube.map_comp ..)))⟩
    isModule_sub p r := (H D _ p _ (m.near_sub r)).lines p (fun _ => rfl) fun _ l => m.rank_sub _ (l.trans h)
    isModule_cone p r :=
      let ⟨_, _, _, s, n⟩ := m.near_quot r
      ⟨_, (H D _ p _ n).lines p (fun a => (val_cone _).trans (cone_cube (s.map_of_exact (tw a)))) fun _ _ => rfl⟩ }⟩

end SteinbergRankThree.Picard.Slices
