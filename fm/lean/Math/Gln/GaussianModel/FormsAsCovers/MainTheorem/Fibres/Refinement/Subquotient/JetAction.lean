import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.CurveLegIntersection

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Fibres.Finer
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Prime.Yoneda FibreRefinement
open Grand.Limit (Divisors IsConvex)
open Products.Lat (unit unit_mem)

variable {F P P₀ : Type} [OpField F] [Divisors P] [Divisors P₀] {d : ℕ} {X : Summit.Model P 2} {Y : X.Over} {X₀ : Summit.Model P₀ d} {Y₀ : X₀.Over}

namespace Stage
variable {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F] {E : Exchange Y.C F} {T : NearSectionPair H E} (S : Stage T)

theorem commutes (ι : F →ₒ Y₀.Fn) : ∀ y ∈ jetRing ι S.σ S.R, ∃ z, Prime.Yoneda.up ι z = y ∧ ∀ᶠ u in atTop, (S.R.plane S.even).Commutes .univ u z := by
  rintro _ ⟨_, ⟨p, ⟨u, h⟩, rfl⟩, rfl⟩
  exact ⟨_, rfl, (eventually_ge_atTop u).mono fun _ l => (h.mono l).commutes S.big S.thick S.even _⟩

theorem isUnit {x : Subring.center Y.Ring} {u z} (h : S.σ.HasJets S.R u x z) (inv : IsUnit x.1) : IsUnit z := by
  obtain ⟨n, l⟩ := (tendsto_square.eventually_ge_atTop u).exists
  replace h := h.mono l
  have j := ((Second.hasJets_central x h.1).1 h).standard S.even (Model.Over.steady_mem h.1) (left_central T.free x ▸ (lies_left T.free _).mono T.off_free.subset_compl_right)
  exact isUnit_iff_rank.2 ((Laurent.rank_le_one _).antisymm ((isUnit_iff_rank.1 (inv.map Y.steady)).ge.trans (j.le_norm n.cast_nonneg)))

end Stage

theorem FibreRefinement.Subquotient.exists_crosses {H} {E : Y₀.Sheaf H} {L : Model.Over.Flat fun _ => E.M} {J near} (Q : Subquotient L J near) {g h w : Deg H} {k : ℕ} {n φ y a} (pos : 0 < k)
    (eq : (X₀.val n · φ) ⊔ 0 = (k • h).1) (h0 : 0 ≤ h.1) (w0 : 0 ≤ w.1) (m : y ∈ near g) (p : a ∈ near ((w + k • h - g).1 - (X₀.val n · φ)))
    (q : 1 - y * a ∈ near ((w + k • h - h).1 - (X₀.val n · φ))) : ∃ k, Crosses J near g y h w k := by
  obtain ⟨c, div⟩ : ∃ c : ℝ, Products.Lat.Divides Y₀ (unit Y₀ <| ![φ, 0] ·) ↑(k • h) (c • (k • h).1) := ⟨_, Products.Lat.divides_units Y₀ fun p => by
    rw [← eq]; exact ⟨(max_choice (X₀.val n p φ) 0).elim (⟨0, ·.symm⟩) fun k => ⟨1, (map_zero _).trans k.symm⟩, Set.forall_mem_range.2 (by simp)⟩⟩
  obtain ⟨N, l⟩ := exists_nat_ge c
  refine ⟨(N + 1) * k, m, fun s mem => ?_⟩
  obtain ⟨x, sec, rfl⟩ := div.out (Divisors.smul_mem (sub_nonneg.2 l) (IsLeg.isConvex ⟨n, φ, eq⟩)) s (Products.Lat.sec_of mem (by ext; simp; ring))
  have first := Q.mem (Y₀.all.mul (unit_mem Y₀ (φ := φ) fun _ => le_rfl) (sec 0))
  have cast {D D' t} (m : t ∈ near D) (e : D = D') : t ∈ near D' := e ▸ m
  refine ⟨_, cast (Q.mul p first) (by ext; simp; ring), ?_⟩
  rw [Fin.sum_univ_two, map_add, add_sub_right_comm (FibreRefinement.left Y₀ J _), ← mul_assoc y]
  refine add_mem ?_ (Q.mem (Y₀.sec_le (fun p => ?_) (Y₀.all.mul (unit_mem Y₀ (φ := (0 : X₀.E n)) fun _ => le_rfl) (sec 1))))
  · exact Set.mem_of_eq_of_mem (one_sub_mul ..).symm (cast (Q.mul q first) (by ext; simp; ring))
  simp; linarith [le_mul_of_one_le_left (h0 p) (Nat.one_le_cast.2 pos), show 0 ≤ w.1 p from w0 p]

theorem FibreRefinement.Slant.twist {H : (convex P₀).Convex} {Φ z z' : Deg H} {e u} (h : Slant X₀ Φ.1 z.1 z'.1 e) (pos : 0 ≤ u) : Slant X₀ (twists Φ z z' u).1 z.1 z'.1 (degree e u) :=
  ⟨h.isConvex pos, add_nonneg pos.2.2 (mul_nonneg h.nonneg pos.1), h.legs, fun w m l => let ⟨p, k⟩ := h.scaled (w * u.1) (m + w * u.2.2) (l.trans_eq (by unfold degree; ring))
    ⟨p - w * u.2.1, fun t z => (k t z).mono fun _ => le_of_eq (by simp [twists, -mul_eq_mul_left_iff]; ring)⟩⟩

section
open GaussianFoundations.Galois Powers FormsAsCovers.Near.Diagonal

variable {L : Lin} [World L] [Arith L] {F : CoverField L} [Closed.IsCover F] {𝓣 : F.Two} {G : Set (Op F.lin)} {P₁ : Type} [FormsAsCovers.Graph.Meets 1 P₁] {W : Counted P₁} {H : Marked F W}
  {B : FormsAsCovers.Near.Diagonal.Base 𝓣 G} {A : W.Atlas} {π π'} {f : A.model.Lower X₀ π} {f' : A.model.Lower X π'} {β : Beside f f' Y₀} {U : ConstantCompositum (toFn H f Y₀)} {h : IsBase H B A}
  {Λ : (thin U.change B).Layout} {K : (convex P₀).Convex} {K' : (convex P).Convex} (dom : ∀ v, π (poles H v) ∈ Deg K) {dom' : ∀ v, π' (poles H v) ∈ Deg K'}

set_option maxHeartbeats 800000 in
theorem Stage.exists_subquotient [NeZero d] (S : Stage (β.finerBaseComparison h Λ dom')) {E : Y₀.Sheaf K} (tidy : E.IsTidy (CategoryTheory.CategoryStruct.id E.M)) (big : X₀.IsBig K)
    {flat : Model.Over.Flat fun _ => E.M} {C : Prime.Ground} {D : C.Tame tripleUltrafilter} {N : Sites (h.baseComparison₂ U Λ dom) D} {k : Deg K → ℕ} {a}
    {R : ∀ a : Deg K, IsConvex a.1 → N.Row flat (a + (h.baseComparison₂ U Λ dom).deg 1) (k a)} {x : Fin (k a) → _} : letI T := h.baseComparison₂ U Λ dom
    ∀ (g : Sites.Germ (T := T) (S.R.plane S.even) R x), Plane.HasPencils (T := T) (S.R.plane S.even) → T.Clears →
      ∃ V₀ : Set Site, V₀.Countable ∧ ∀ V ⊇ V₀, ∀ (count : V.Countable) (J : Site ↪ Site), .range J ⊆ Vᶜ →
        ∃ Q : Subquotient flat (J.trans T.free) (nearSec (FibreRefinement.left Y₀ (J.trans T.free)) (jetRing U.ι S.σ S.R) ((Deg K).subtype ∘ₗ T.deg)),
          Q.N = g.span count ∧ Q.K = T.generic ⊥ ∧ Q.IsTrue a (T.deg 1) T (jetRing U.ι S.σ S.R) (genericSpanFlaw (Sites.inner R) V x) := fun g pencils clears =>
  FibreRefinement.exists_subquotient g pencils clears (fun _ c => (h.hasPencils U Λ dom).ample tidy big flat (by rwa [add_sub_cancel_right]))
    (isFit (h.hasPencils U Λ dom) pencils N.order (isLeg_deg_fst_and_snd h U Λ dom) tidy big) ((h.baseComparison₂ U Λ dom).isConvex zero_le_one) fun y m =>
      (S.commutes U.ι y m).imp fun _ k => ⟨k.1, k.2.mono fun _ c => { c with }⟩

end
end FormsAsCovers.Summit.Fibres.Finer
