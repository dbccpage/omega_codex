import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.LiftData.FacePoles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Conclusion.LevelInequality
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.FaceMaps
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.ThickParts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.FirstTest.OddEvenCopies
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.TermStructure
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Lifts.BracketTestApproximation

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Yoneda

open QuaternionForms hiding len
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Model Model.Over
open Grand.Limit (Divisors)
open Interior (Face Sect)

local notation "Cv" => Grand.Limit.IsConvex

variable {P F : Type} [Divisors P] [OpField F] {d s k K : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {o t h c u : Deg H} [Consts Y.C F] [Serves Y.C F]
  {S : Exchange Y.C F} {T : NearSectionPair H S} {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {Z : Products.GradedSubmodules M} {ω : Term.Windows} {V : Term.Piece N Z ω o h s} {j : Y.C →ₒ B.E} (Λ : Term.RegularPieceModule V j)
  {E : Set (Deg H)} {ν : Deg H → ℕ}

set_option maxHeartbeats 400000 in
theorem _root_.FormsAsCovers.Summit.Prime.Term.RegularPieceModule.exists_isBaseLattice_of_convex (high : Cv (t - T.deg 1).1) : ∃ (ν : Deg H → ℕ) (R : ∀ a : Deg H, Cv a.1 → N.Row Λ.L (a + t) (ν a)), Sites.IsBaseLattice R := by
  obtain ⟨-, taut, reg, -⟩ := V.isBed
  rw [← Λ.eq] at taut reg
  have gen {a : Deg H} (k : Cv a.1) : T.Generates Λ.L (a + t) := Λ.bed.pencils.of_taut (v := 1) Λ.bed.big taut (isFed reg) _ one_pos one_pos (by rw [add_sub_assoc]; exact k.add high)
  have R (a : Deg H) (k : Cv a.1) := (N.nonempty_row (gen k) ((gen k).nonempty_limit _).some).some
  have : Products.Rough.HasLengths Λ.E.M := (⟨taut.isOver · |>.finite⟩)
  exact ⟨_, R, Λ.bed.tidy, Λ.bed.big, Λ.bed.pencils,
    Ends.IsTied.isThick (N := ⊥) (k := 1) (E := {0}) taut reg (fun a b _ _ l => by specialize l 0 rfl; rw [add_zero, add_zero] at l; simpa using le_self_add.trans l) rfl (by simp)
      Λ.bed.pencils Λ.bed.big high (by simpa using high.add (T.isConvex (v := 1) zero_le_one)) one_pos taut (fun a => (Split.dim_top_quot_eq_row (⊥ : Products.GradedSubmodules Λ.E.M) a).symm.trans (one_mul _).symm) R,
    high, fun k => Nat.ceil_mono ((gen k).limit_eq (R _ k).1.1).le, Λ.bed.deep, Λ.bed.flat⟩

set_option maxHeartbeats 1600000 in
theorem _root_.FormsAsCovers.Summit.Prime.Interior.Face.casts_raise [Products.Rough.HasLengths M]
    {U : Products.GradedSubmodules M} (I : Face t U N) (J : Face o U N) (deep : IsDeep S.toTwin N.Φ) {p : I.inner.Poles N.splits} (pole : p.Mem u 1)
    (eq : u + t = o) (cv : Cv c.1) (cell : B.Cell tripleUltrafilter) (m) [Algebra ℚ (Op A.L)] [Algebra ℚ (Op (cell.Λ m).L)] {κ a} (rows : ∀ b ∈ Generic.window κ h K, Cv (b + a : Deg H).1) :
    Generic.Casts (((I.inner.twist cv).module N.splits cell m).twist a) (((J.inner.twist cv).module N.splits cell m).twist a) κ h K 0 := by
  obtain ⟨⟨R, x, -⟩, f, e⟩ := And.intro (Lift.exists_higher I.R (p.isConvex pole) eq) (I.exists_factor J.π fun a => (J.ker a).ge)
  obtain ⟨π, full⟩ := ((Lift.mapsOnto_raise pole).trans N.splits x).trans N.splits
    ((Lift.exists_onto R deep J.big I.taut J.taut f (fun a => (J.onto a).forall.2 fun v => ⟨_, e a v⟩) J.R).imp fun _ => And.left)
  obtain ⟨G, onto, comm, -⟩ := Weak.Cone.Onto.exists_maps
    (show ((I.inner.twist cv).cone N.splits cell m).Onto ((J.inner.twist cv).cone N.splits cell m) from { π.onto (h := N.splits) cv cell m (RingHom.id _) rfl (full cell m) with })
  refine ⟨fun i => (Lift.length_cone_module _ (rows _ i)).trans_ne ENNReal.ofReal_ne_top, ⟨fun b => ModuleCat.ofHom (G _ (rows _ b.2)), fun b b' x i =>
    ModuleCat.hom_ext (LinearMap.ext (comm (rows _ b.2) (rows _ b'.2) (by simpa using i)))⟩, fun n i => ?_⟩
  have q := rows _ (Generic.rung (κ := κ) (h := h) i).2; have l := q.add cv
  have := (ModuleCat.epi_iff_surjective (ModuleCat.ofHom (G _ q))).2 (onto _ _)
  have same (b : Deg H) (l : Cv b.1) : Interior.rank I.inner b b = Interior.rank J.inner b b := (Inner.Poles.rank_eq pole (.one l)).trans
    (tendsto_nhds_unique (I.tendsto_row (a := b + u) (l.add (p.isConvex pole))) (by rw [add_assoc, eq]; exact J.tendsto_row l))
  refine le_of_eq_of_le (congrArg (_ - 2 * ENNReal.toReal ·) (RamanujanBound.imageLength_of_epi (ModuleCat.ofHom (G _ q)))) (sub_nonpos.2 ((add_le_add_left ?_ _).trans (two_mul _).ge))
  exact (((I.inner.twist cv).dim_module N.splits cell m q).trans ((same _ l).trans ((J.inner.twist cv).dim_module N.splits cell m q).symm)).le

variable (taut : IsTaut M) (reg : IsRegular M) (tied : Ends.IsTied Z k E) (zero : 0 ∈ E) (fin : E.Finite) (room : ∀ e ∈ E, Grand.Limit.IsConvex (t + e).1)
  {R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → N.Row Λ.L (a + t) (ν a)}

include Λ taut reg tied zero fin room

set_option maxHeartbeats 400000 in
theorem face_thick {σ : Sect Y H} (J : Face t (V.odd.ker σ) N) (cv : Cv σ.e.1) : J.inner.IsThick := by
  have := taut.space; have := V.taut.space
  have : Products.Rough.HasLengths V.Q := (⟨V.taut.isOver · |>.finite⟩)
  have h := (Interior.isGentle taut reg Λ.bed.pencils).quot taut (u := t) tied zero fin fun e m => by rw [sub_zero]; exact room e m
  have finite (a) : RamanujanBound.elen ((Products.GradedSubmodules.quot Z).obj a) ≠ ⊤ := ne_top_of_le_ne_top (taut.isOver a).finite (RamanujanBound.moduleLength_le_of_surjective _ (Submodule.mkQ_surjective _))
  have key : Interior.IsGentle V.Q t T := fun e ε p => (h e _ (div_pos p V.pos)).mono fun _ h a b s x y z mem unit i => by
    specialize h a b s x y z mem unit i
    rw [Over.loss_eq (Y := Y) (finite _) (finite _), ← mul_div_assoc, le_div_iff₀ V.pos] at h; rw [V.taut.loss_eq, V.multiple.dim, V.multiple.dim, V.multiple.reach]; linarith only [h]
  replace key := (key.parts V.taut V.odd cv cv).1
  exact (J.isThickFrom (ι := Unit) (c := 0) (fun _ => key) (fun _ => by rw [add_zero, sub_self]; exact (convex P).Convex.zero_mem)
    fun a => (Split.dim_top_quot_eq_row (V.odd.ker σ) a).symm.trans (by rw [Fintype.sum_unique]; rfl)).isThick

set_option maxHeartbeats 800000 in
theorem face_pole {σ : Sect Y H} (J : Face t (V.odd.ker σ) N) (cv : Cv σ.e.1) (bed : Sites.IsBaseLattice R) (cell : B.Cell tripleUltrafilter) :
    Lift.MapsOnto (Sites.inner R) J.inner ∧ ∀ {u y}, ((Sites.inner R).allPoles N.splits).Mem u y → (J.inner.allPoles N.splits).Mem u y := by
  obtain ⟨many, firm, f, onto⟩ : IsMultiple V.w M Λ.E.M ∧ IsTaut Λ.E.M ∧ ∃ f : Λ.E.M ⟶ V.Q, ∀ a, Function.Surjective (f.app a) := by
    rw [Λ.eq]; exact ⟨V.isBed.1, V.isBed.2.1, _, V.isBed.2.2.2⟩
  obtain ⟨_, _, _, ⟨Γ⟩⟩ := J.standard
  have : Products.Rough.HasLengths V.Q := (⟨V.taut.isOver · |>.finite⟩)
  have c0 : Cv (0 : Deg H).1 := (convex P).Convex.zero_mem
  have gen {a : Deg H} (k : Cv a.1) : T.Generates V.L (a + t) :=
    bed.pencils.of_taut (v := 1) bed.big V.taut (((isFed reg).quot _).multiple V.multiple V.taut.1) _ one_pos one_pos (by rw [add_sub_assoc]; exact k.add bed.base)
  have Q (a : Deg H) (k : Cv a.1) := (N.nonempty_row (gen k) ((gen k).nonempty_limit _).some).some
  have first : Lift.MapsOnto _ _ := (Lift.exists_onto R bed.deep bed.big firm V.taut f onto Q).imp fun _ => And.left
  have second : Lift.MapsOnto _ J.inner := (Lift.exists_onto Q bed.deep bed.big V.taut J.taut J.π J.onto J.R).imp fun _ => And.left
  have same (R : Inner Y H A) : Lift.MapsOnto R (R.twist c0) := Lift.mapsOnto_raise (R.allPoles N.splits).one
  refine ⟨first.trans N.splits second, fun {u y} pole => ?_⟩
  obtain ⟨⟨π, x⟩, ρ, z⟩ := And.intro (first.trans N.splits (same _)) (second.trans N.splits (same _))
  replace pole := pole_of_zero (isPole_of Q c0 pole cell π x fun a p => by
    rw [add_zero, add_zero]
    exact rank_multiple Q V.pos V.multiple Γ J.clears J.big taut reg tied zero fin ⟨add_zero t ▸ room 0 zero, 0, fun e m => by rw [zero_nsmul, zero_add]; exact room e m⟩ R ⟨many, firm⟩ pole cell a p)
  refine pole_of_zero (isPole_of J.R c0 pole cell ρ z fun a p => ?_)
  rw [add_zero, add_zero, J.rank_ker Q V.taut cv p p rfl, J.rank_ker (a := a + u) (b := a + u) Q V.taut cv (p.add pole.1) (p.add pole.1) rfl, add_right_comm]
  exact Inner.Poles.rank_eq pole ⟨p, p.add cv, fun _ => mem_step σ.mem a⟩

set_option maxHeartbeats 1600000 in
theorem exists_setting [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {σ : Bool → Sect Y H} (J : ∀ i, Face t (V.odd.ker (σ i)) N) (nef : ∀ i, Cv (σ i).e.1) {cv : Cv c.1}
    (link : Lift.Linked V.R (J false) (J true) cv) (cu : Cv u.1) (eq : c + t = u + o) {z₀ z W Φ g : Deg H} {β y} (suit : Sites.IsSuited z₀ W Φ R β)
    (regular : (Sites.inner R).genericCone.IsRegular) (root : ((Sites.inner R).allPoles N.splits).Mem (Φ - z₀) y) (chart : Sites.IsOpen z R) (cell : B.Cell tripleUltrafilter) (roomy : Lift.IsRoomy .aleph0 B)
    (moves : Rate.Moves (X.self.all.deg H) .univ × Rate.Moves (Y.all.deg H) .univ) (D : Lift.Depths X z W Φ g K) (depth : D.n = fun m => β * (m + 1))
    {x : Bool → Fin (d + 1) → Subring.center Y.Ring} (sec : ∀ s l, (x s l).1 ∈ Y.all.sec ↑(Lift.steps d s • g)) (p : V.inner.Poles N.splits) :
    ∃ site full pole poles weak T halves, letI S : Lift.Setting p z W Φ g K := {
        D, R := (J · |>.inner), corner := c, cv, site, q := fun i => i.rec link.q (Lift.after N.splits link.q link.π), π := link.π, eq := rfl
        full, y, pole, poles, weak, x, sec, roomy, moves, T, halves }
      ∀ s ∈ Transport.injective X.self H, S.T.ev s ∈ Transport.injective X.self H := by
  have : Products.Rough.HasLengths V.Q := (⟨V.taut.isOver · |>.finite⟩)
  have key (i) := face_pole Λ taut reg tied zero fin room (J i) (nef i) suit.bed cell
  replace suit := suit.suits regular cell root
  obtain ⟨T, halves, even⟩ := Lift.exists_halves (X := X) (H := H)
  refine ⟨link.site, ⟨link.full.1, Bool.rec link.full.2.1 link.full.2.2⟩, fun i => (((J i).inner.allPoles N.splits).exists_twist cv).elim fun q e =>
    ⟨q, by rw [e]; exact ⟨(key i).2 (chart.mem cell), (key i).2 suit.pole.1⟩⟩, fun i => ⟨Inner.allPoles _ N.splits, fun {v _} pole => ?_⟩, fun i c m a l => ?_, T, halves, even⟩
  · obtain ⟨π, full⟩ : Lift.MapsOnto V.inner ((J i).inner.twist cv) := by cases i; exacts [⟨_, link.full.2.1⟩, ⟨_, link.full.2.2⟩]
    have rank {a : Deg H} (l : Cv a.1) := (J i).rank_ker (a := a + u) (b := a + c) V.R V.taut (nef i) (l.add cu) (l.add cv) (by rw [add_assoc, eq, add_assoc])
    refine isPole_of (J i).R cv pole cell π full fun a l => (rank l).trans (.trans ?_ (rank (a := a + v) (l.add (p.isConvex pole))).symm)
    rw [add_right_comm a v, add_right_comm _ v]
    exact Inner.Poles.rank_eq pole ⟨l.add cu, (l.add cu).add (nef i), fun _ => mem_step (σ i).mem _⟩
  rw [depth]
  exact isWeak_withExtraUnit suit (key i).1.choose_spec (face_thick Λ taut reg tied zero fin room (J i) (nef i)) chart.2 ((key i).2 (chart.mem cell)) ((key i).2 suit.pole.1) c m a l

end FormsAsCovers.Summit.Prime.Yoneda
