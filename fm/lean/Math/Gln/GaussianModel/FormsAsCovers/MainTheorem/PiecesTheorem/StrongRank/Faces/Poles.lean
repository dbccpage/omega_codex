import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.LiftData.Faces

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Yoneda

open QuaternionForms hiding len
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Model Model.Over
open Grand.Limit (Divisors)
open Interior (Face Sect)

local notation "Cv" => Grand.Limit.IsConvex

variable {P F : Type} [Divisors P] [OpField F] {d s k K : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {o t h c u : Deg H} [Consts Y.C F] [Serves Y.C F]
  {S : Exchange Y.C F} {T : NearSectionPair H S} {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {Z : Products.GradedSubmodules M} {ω : Term.Windows} {V : Term.Piece N Z ω o h s} {j : Y.C →ₒ B.E} (Λ : Term.RegularPieceModule V j)
  {E : Set (Deg H)} {ν : Deg H → ℕ}

set_option maxHeartbeats 800000 in
theorem low_pole (taut : IsTaut M) (reg : IsRegular M) (tied : Ends.IsTied Z k E) (zero : 0 ∈ E) (fin : E.Finite) (room : Cv t.1 ∧ ∃ j : ℕ, ∀ e ∈ E, Cv (j • T.deg 1 + (t + e)).1)
    {R : ∀ a : Deg H, Cv a.1 → N.Row Λ.L (a + t) (ν a)} {σ : Sect Y H} (J : Face t (V.odd.ker σ) N) (cv : Cv σ.e.1) (bed : Sites.IsBaseLattice R) (cell : B.Cell tripleUltrafilter) :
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
    exact rank_multiple Q V.pos V.multiple Γ J.clears J.big taut reg tied zero fin room R ⟨many, firm⟩ pole cell a p)
  refine pole_of_zero (isPole_of J.R c0 pole cell ρ z fun a p => ?_)
  rw [add_zero, add_zero, J.rank_ker Q V.taut cv p p rfl, J.rank_ker (a := a + u) (b := a + u) Q V.taut cv (p.add pole.1) (p.add pole.1) rfl, add_right_comm]
  exact Inner.Poles.rank_eq pole ⟨p, p.add cv, fun _ => mem_step σ.mem a⟩

end FormsAsCovers.Summit.Prime.Yoneda
