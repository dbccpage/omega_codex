import Gln.GaussianModel.Ramanujan.Lifting.IntersectionNumbers
import Gln.GaussianModel.Ramanujan.Lifting.SpecialFibre.Main
import Gln.GaussianModel.Ramanujan.Cycles.Tor.SubschemeProduct
import Gln.GaussianModel.Ramanujan.Cycles.Tor.Symmetry

noncomputable section

namespace RamanujanBound.Lift
open CategoryTheory Variety Function Filter Finsupp
open scoped PowerSeries

variable {k : Type} [Field k] {P Y : Variety k} [P.Projective] [Y.Projective] {M : Type} [AddCommGroup M] {S : Set P.Point} {l : P.Mod → M}

theorem additive_direct (h : Variety.IsAdditive S l) (f : Map Y P) [f.Onto] : Variety.IsAdditive (f.pt ⁻¹' S) fun V => l (f.direct V) :=
  ⟨fun n => h.null (f.null_direct n), fun u v o i e s => h.exact (f.directMap u) (f.directMap v)
    ⟨f.coherent_direct o.coherent, (f.supp_direct ..).trans_subset (Set.image_subset_iff.2 o.supp)⟩ i e s⟩

theorem direct_twist {W : Variety k} [W.Projective] (h : Variety.IsAdditive S l) (f : Map Y P) (u : Map W Y) [f.Onto] [u.Onto] {V : W.Mod} {N : Y.Mod}
    (like : Mod.Like .univ N (u.direct V)) (o : V.IsCoherentSupportedIn (u.pt ⁻¹' (f.pt ⁻¹' S))) (g : P.G) :
    l (f.direct (u.direct (V.twist (u.deg (f.deg g))))) = l ((f.direct N).twist g) := by
  have lies {Y W : Variety k} [Y.Projective] [W.Projective] (u : Map W Y) [u.Onto] {S} {V : W.Mod} (o : V.IsCoherentSupportedIn (u.pt ⁻¹' S)) : (u.direct V).IsCoherentSupportedIn S :=
    ⟨u.coherent_direct o.coherent, (u.supp_direct ..).trans_subset (Set.image_subset_iff.2 o.supp)⟩
  exact ((Mod.Like.of_iso (u.directTwist ..)).apply_eq (additive_direct h f) (lies u (o.twist _))).trans <|
    ((Mod.Like.of_iso (f.directTwist ..)).apply_eq h (lies f ((lies u o).twist _))).trans (like.symm.apply_eq (additive_direct (h.twist g) f) (lies u o))

theorem additive_tor {T : Set Y.Point} {l : Y.Mod → M} (h : Variety.IsAdditive T l) (f : Map Y P) (fin : ∀ V : P.Mod, V.IsCoherentSupportedIn S → FinOn T (f.tor V)) :
    Variety.IsAdditive S fun V => Variety.altSum l (f.tor V) :=
  ⟨fun n => altSum_eq_zero fun i => h.null (RightExact.null_of_null n i), fun u v o i e s =>
    RightExact.altSum_tor_add ⟨i, e, s⟩ h (fin _ (o.left ⟨u, v, i, e, s⟩)) (fin _ (o.right ⟨u, v, i, e, s⟩))⟩

theorem altSum_tor_twist {T : Set Y.Point} {l : Y.Mod → M} (h : Variety.IsAdditive T l) (f : Map Y P) {V : P.Mod} {g : P.G}
    (fin : FinOn T (f.tor (V.twist g))) : Variety.altSum l (f.tor (V.twist g)) = Variety.altSum (fun W => l (W.twist (f.deg g))) (f.tor V) :=
  fin.altSum_like h (f.like_tor_twist V g)

variable {Γ : Type} [Group Γ] {π : P.Covering Γ} [π.Smooth] {B : P.Params} {a : B.τ → k⟦X⟧} {x z : P.Point} {w : P.Mod → ℝ}

theorem flatLimit_twist (hB : B.Regular) (arc : IsArc a) (hx : x ∈ π.Z) {l : (P.cut B.ideal).Mod → M}
    (h : Variety.IsAdditive ((P.cutMap B.ideal).pt ⁻¹' .Ici x) l) (g : P.G) :
    l (((P.cutMap B.ideal).pull (P.O.quot (flatLimit B a x.ideal))).twist g) = Variety.altSum l ((P.cutMap B.ideal).tor (x.sheaf.twist g)) :=
  (flatLimit_class hB arc x.ideal (n := P.dim) (fun y l => Covering.Smooth.projDimLE _ y (Covering.mem_Z_of_le hx l)) (h.twist g)).trans
    (altSum_tor_twist h _ (finOn_tor hx _ (x.over.twist g))).symm

theorem direct_cyclic (f : Map Y P) [o : f.Onto] {J : Ideal P.A} [P.Homog J] {V : Y.Mod} {q : Y.O ⟶ V} (s : Surjective q.hom)
    (e : ∀ a, a ∈ J ↔ q (f.ring a) = 0) : Nonempty (P.O.quot J ≅ f.direct V) :=
  Tor.iso_of_surj (a := P.O.toQuot J) (b := f.toDirect (q.hom ∘ₛₗ f.ring.toSemilinearMap) fun _ _ d => q.map_mem (f.map_mem d)) J.mkQ_surjective
    (s.comp o.surjective) fun a => (Submodule.Quotient.mk_eq_zero _).trans (e a)

theorem direct_pull (f : Map Y P) [o : f.Onto] {J : Ideal P.A} [P.Homog J] (le : RingHom.ker f.ring ≤ J) (g : P.G) :
    Nonempty ((P.O.quot J).twist g ≅ f.direct ((f.pull (P.O.quot J)).twist (f.deg g))) :=
  let e := Special.pullCyclic f (J := J) rfl
  (direct_cyclic f (q := Y.O.toQuot (J.map f.ring) ≫ e.inv) ((Mod.equiv e.symm).surjective.comp (Submodule.mkQ_surjective _)) fun a =>
    .trans (by rw [Submodule.Quotient.mk_eq_zero, ← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ o.surjective, sup_eq_left.2 le])
      ((Mod.equiv e.symm).map_eq_zero_iff (x := Submodule.Quotient.mk (f.ring a))).symm).map ((Mod.twistFunctor g).mapIso · ≪≫ (f.directTwist ..).symm)

theorem flatLimit_direct (hB : B.Regular) (arc : IsArc a) (hx : x ∈ π.Z) (h : Variety.IsAdditive π.Z l) (g : P.G) :
    l ((P.O.quot (flatLimit B a x.ideal)).twist g) =
      Variety.altSum (fun V => l ((P.cutMap B.ideal).direct V)) ((P.cutMap B.ideal).tor (x.sheaf.twist g)) := by
  replace h := h.mono (show Set.Ici x ⊆ _ from fun _ => Covering.mem_Z_of_le hx)
  obtain ⟨e⟩ := direct_pull (P.cutMap B.ideal) (J := flatLimit B a x.ideal) (Ideal.mk_ker.trans_le (ideal_le_flatLimit arc)) g
  exact ((Mod.Like.of_iso e).apply_eq h (Mod.IsCoherentSupportedIn.twist (.of_finite (supp_quot_ring.trans_subset fun _ => le_trans (α := Ideal P.A) le_flatLimit)) g)).trans
    (flatLimit_twist hB arc hx (additive_direct h (P.cutMap B.ideal)) g)

variable {I : Ideal P.A} [P.Homog I] (le : I ≤ z.ideal)

def liftCut (f : Map Y P) (h : ∀ a ∈ I, f.ring a = 0) : Map Y (P.cut I) :=
  ⟨Ideal.Quotient.lift I f.ring h, f.deg, by rintro _ _ ⟨a, h, rfl⟩; exact f.map_mem h,
    f.irr_le.trans (Ideal.radical_mono (Ideal.map_map (Ideal.Quotient.mk I) (Ideal.Quotient.lift I f.ring h)).ge)⟩

theorem onto_liftCut (f : Map Y P) [o : f.Onto] (h) : (liftCut (I := I) f h).Onto where
  commutes := o.commutes
  deg_bijective := o.deg_bijective
  surjective := Ideal.Quotient.lift_surjective_of_surjective I h o.surjective
  le_irr := (Ideal.map_map (Ideal.Quotient.mk I) (Ideal.Quotient.lift I f.ring h)).le.trans o.le_irr

abbrev into : Map (P.cut z.ideal) (P.cut I) := liftCut (P.cutMap z.ideal) fun _ h => Ideal.Quotient.eq_zero_iff_mem.2 (le h)

instance : (into le).Onto := onto_liftCut ..

theorem like_into (N : (P.cut I).Mod) (n) :
    Mod.Like .univ (((P.cut I).O.quot (z.ideal.map (P.cutMap I).ring)).tor N n) ((into le).direct ((into le).tor N n)) := by
  obtain ⟨e⟩ := direct_cyclic (into le) (J := z.ideal.map (P.cutMap I).ring) (q := 𝟙 _) surjective_id <|
    Ideal.Quotient.mk_surjective.forall.2 fun _ => (Ideal.mem_quotient_iff_mem le).trans Ideal.Quotient.eq_zero_iff_mem.symm
  exact ((N.rightExact.like_tor (.of_iso (U := .univ) e) n).trans (Mod.tor_comm ..)).trans (Tor.like_direct ..)

variable (perfect : (P.cut I).Perfect ((P.cut I).O.quot (z.ideal.map (P.cutMap I).ring)))

include perfect in
theorem finOn_into {S} (N : (P.cut I).Mod) (o : N.IsCoherentSupportedIn S) : FinOn ((into le).pt ⁻¹' S) ((into le).tor N) :=
  let ⟨r, d⟩ := perfect.bounded
  ⟨(into le).on_tor o, (eventually_gt_atTop r).mono fun n l => Tor.null_of_disjoint <| Set.disjoint_right.2 fun _ m _ =>
    (Null.supp_eq ((like_into le N n).null (RightExact.null_tor le_top d l))).le ((into le).pt_mem_supp_direct.2 m)⟩

variable (w z) in
def onPiece (T : π.Piece) : P.Mod → Γ →₀ ℝ :=
  weighted (.Ici z ∩ T.base) w fun y => single (π.move z y * (Classical.epsilon fun γ => (y, γ) ∈ T.pts)⁻¹) 1

variable (w) in
def crossOn (T : π.Piece) (N : (P.cut I).Mod) : Γ →₀ ℝ :=
  Variety.altSum (fun W => onPiece z w T ((P.cutMap I).direct ((into le).direct W))) ((into le).tor N)

namespace IsWeight
variable (h : IsWeight π.Z w) (hz : z ∈ π.Z)
include h hz

theorem onPiece (T : π.Piece) : Variety.IsAdditive (.Ici z ∩ T.base) (onPiece z w T) ∧
    ∀ y γ, z ≤ y → (y, γ) ∈ T.pts → ∀ V : P.Mod, V.Over y → onPiece z w T V = w V • single (π.move z y * γ⁻¹) 1 := by
  have e {y γ} (m : (y, γ) ∈ T.pts) : (Classical.epsilon fun γ => (y, γ) ∈ T.pts) = γ := T.unique (Classical.epsilon_spec (p := fun γ => (y, γ) ∈ T.pts) ⟨γ, m⟩) m
  refine (weighted_spec (S := .Ici z ∩ T.base) h (fun _ m => Covering.mem_Z_of_le hz m.1) (fun _ _ l ⟨a, _, b⟩ => ⟨le_trans a l, _, T.spec b l⟩) ?_).imp_right
    fun v y γ l m V o => (v y ⟨l, γ, m⟩ V o).trans (by rw [e m])
  rintro x ⟨a, γ, m⟩ y l
  rw [e m, e (T.spec m l), ← π.move_mul hz a l]; simp [mul_assoc]

theorem additive_onPiece (T : π.Piece) : Variety.IsAdditive ((into le).pt ⁻¹' ((P.cutMap I).pt ⁻¹' T.base))
    fun W => Lift.onPiece z w T ((P.cutMap I).direct ((into le).direct W)) :=
  (additive_direct (additive_direct (h.onPiece hz T).1 _) _).mono fun y m => ⟨(le_pt_cut y).trans (Map.pt_comp (P.cutMap I) (into le) y).le, m⟩

include perfect in
theorem map_crossOn [Module ℝ M] (φ : (Γ →₀ ℝ) →ₗ[ℝ] M) {T : π.Piece} {J : Ideal P.A} [P.Homog J] (base : P.zeros J ⊆ T.base) (g : P.G) :
    φ (crossOn w le T (((P.cutMap I).pull (P.O.quot J)).twist g)) = Variety.altSum (fun V => φ (Lift.onPiece z w T (((P.cutMap I).direct V).twist g)))
      (((P.cut I).O.quot (z.ideal.map (P.cutMap I).ring)).tor ((P.cut I).O.quot (J.map (P.cutMap I).ring))) := by
  have lies : ((P.cutMap I).pull (P.O.quot J)).IsCoherentSupportedIn _ := (P.cutMap I).on_tor (V := P.O.quot J) (.of_finite (supp_quot_ring.trans_subset base)) 0
  have add := h.additive_onPiece le hz T
  have fin := finOn_into le perfect _ lies
  rw [crossOn, altSum_tor_twist add _ (finOn_into le perfect _ (lies.twist g))]
  refine (map_altSum φ (fin.zero (add.twist g))).trans (altSum_congr fun n => congrArg φ ?_)
  refine direct_twist (h.onPiece hz T).1 (P.cutMap I) (into le) (.trans ?_ (like_into le _ n))
    ⟨(fin.each n).coherent, fun y m => ⟨(le_pt_cut y).trans (Map.pt_comp (P.cutMap I) (into le) y).le, (fin.each n).supp m⟩⟩ g
  exact ((Mod.tor_comm ..).trans (RightExact.like_tor (Mod.rightExact _) (.of_iso (U := .univ) (Special.pullCyclic (P.cutMap I) rfl).symm) n)).trans
    (Mod.tor_comm ..)

theorem crossOn_flatLimit (hB : B.Regular) (arc : IsArc a) (le : B.ideal ≤ z.ideal)
    (perfect : (P.cut B.ideal).Perfect ((P.cut B.ideal).O.quot (z.ideal.map (P.cutMap B.ideal).ring))) (hx : x ∈ π.Z) (g : P.G) :
    crossOn w le (π.closure x hx 1) (((P.cutMap B.ideal).pull (P.O.quot (flatLimit B a x.ideal))).twist g) = cross π w z x (x.sheaf.twist g) := by
  have add := h.additive_onPiece le hz (π.closure x hx 1)
  rw [Covering.base_closure] at add
  have fin := finOn_tor hx (P.cutMap B.ideal) (x.over.twist g)
  refine (flatLimit_twist hB arc hx (additive_tor add _ (finOn_into le perfect)) g).trans <|
    ((P.cutMap B.ideal).altSum_tor_comp _ fin.null (fun n => finOn_into le perfect _ (fin.each n)) add).symm.trans <|
    (h.cross_eq hz hx (x.over.twist g) le_rfl (single · (1 : ℝ)) (add.mono fun y m => le_trans m (Map.pt_comp (P.cutMap B.ideal) (into le) y).le)
      fun u l W o => ?_).symm.trans (by simp [linearCombination_apply])
  obtain ⟨add, val⟩ := h.onPiece hz (π.closure x hx 1)
  rw [← val _ _ (le_pt_cut u) ⟨l, (one_mul _).symm⟩ _ (over_push o)]
  exact ((Mod.Like.of_iso ((P.cutMap z.ideal).isoPushOf W ((P.cutMap B.ideal).direct ((into le).direct W)) ⟨⟨id, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    fun _ => Set.bijOn_id _).symm).apply_eq add ((over_push o).on.mono fun y m =>
      ⟨le_trans (α := Ideal P.A) (le_pt_cut u) m, Covering.base_closure.ge (l.trans m)⟩)).symm

end IsWeight

end RamanujanBound.Lift
