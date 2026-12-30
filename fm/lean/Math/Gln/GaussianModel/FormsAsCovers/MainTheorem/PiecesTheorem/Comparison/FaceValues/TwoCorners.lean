import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.LiftData.Faces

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

theorem _root_.FormsAsCovers.Summit.Prime.Weak.Cone.Onto.untwist {K : Type} [OpField K] {n k : Deg H → ℕ} {C : Weak.Cone K Y n} {D : Weak.Cone K Y k} {cv : Cv (0 : Deg H).1}
    (O : (C.twist cv).Onto (D.twist cv)) : Nonempty (C.Onto D) := by
  suffices ∀ f : Deg H → Deg H, f = id → ∀ app : ∀ a, Matrix (Fin (k (f a))) (Fin (n (f a))) K,
      (∀ {a b : Deg H} {s}, Cv a.1 → Cv b.1 → s ∈ Y.all.sec ↑(b - a) → app b * C.act (f a) (f b) s = D.act (f a) (f b) s * app a) →
      (∀ {a : Deg H}, Cv a.1 → Mx.rk (D.act (f a) (f a) 1) ≤ Mx.rk (app a * C.act (f a) (f a) 1)) → Nonempty (C.Onto D) from this (· + 0) (funext add_zero) O.app O.comm O.onto
  rintro _ rfl app comm onto
  exact ⟨app, comm, onto⟩

theorem _root_.FormsAsCovers.Summit.Prime.Interior.Face.casts_corner [Products.Rough.HasLengths M] {U : Products.GradedSubmodules M} (I : Face t U N) (J : Face o U N) (deep : IsDeep S.toTwin N.Φ)
    {p : I.inner.Poles N.splits} (pole : p.Mem u 1) (eq : u + t = c + o) (cv : Cv c.1) (cell : B.Cell tripleUltrafilter) (m) [Algebra ℚ (Op A.L)] [Algebra ℚ (Op (cell.Λ m).L)] {κ a}
    (rows : ∀ b ∈ Generic.window κ h K, Cv (b + a : Deg H).1) :
    Generic.Casts ((I.inner.module N.splits cell m).twist a) (((J.inner.twist cv).module N.splits cell m).twist a) κ h K 0 := by
  obtain ⟨⟨R, x, -⟩, f, e⟩ := And.intro (Lift.exists_higher I.R (p.isConvex pole) eq) (I.exists_factor J.π fun a => (J.ker a).ge)
  obtain ⟨Q, -, y⟩ := Lift.exists_higher J.R cv rfl
  obtain ⟨π, full⟩ := (((Lift.mapsOnto_raise pole).trans N.splits x).trans N.splits
    ((Lift.exists_onto R deep J.big I.taut J.taut f (fun a => (J.onto a).forall.2 fun v => ⟨_, e a v⟩) Q).imp fun _ => And.left)).trans N.splits y
  have zero : Cv (0 : Deg H).1 := .zero
  obtain ⟨O⟩ := Weak.Cone.Onto.untwist (C := I.inner.cone N.splits cell m) (D := (J.inner.twist cv).cone N.splits cell m) (cv := zero)
    { π.onto (h := N.splits) zero cell m (RingHom.id _) rfl (full cell m) with }
  obtain ⟨G, onto, comm, -⟩ := O.exists_maps
  refine ⟨fun i => (Lift.length_cone_module _ (rows _ i)).trans_ne ENNReal.ofReal_ne_top, ⟨fun b => ModuleCat.ofHom (G _ (rows _ b.2)), fun b b' x i =>
    ModuleCat.hom_ext (LinearMap.ext (comm (rows _ b.2) (rows _ b'.2) (by simpa using i)))⟩, fun n i => ?_⟩
  have q := rows _ (Generic.rung (κ := κ) (h := h) i).2
  have := (ModuleCat.epi_iff_surjective (ModuleCat.ofHom (G _ q))).2 (onto _ _)
  have same (b : Deg H) (l : Cv b.1) : Interior.rank I.inner b b = Interior.rank J.inner (b + c) (b + c) := (Inner.Poles.rank_eq pole (.one l)).trans
    (tendsto_nhds_unique (I.tendsto_row (a := b + u) (l.add (p.isConvex pole))) (by rw [add_assoc, eq, ← add_assoc]; exact J.tendsto_row (a := b + c) (l.add cv)))
  refine le_of_eq_of_le (congrArg (_ - 2 * ENNReal.toReal ·) (RamanujanBound.imageLength_of_epi (ModuleCat.ofHom (G _ q)))) (sub_nonpos.2 ((add_le_add_left ?_ _).trans (two_mul _).ge))
  exact ((I.inner.dim_module N.splits cell m q).trans ((same _ q).trans ((J.inner.twist cv).dim_module N.splits cell m q).symm)).le

end FormsAsCovers.Summit.Prime.Yoneda
