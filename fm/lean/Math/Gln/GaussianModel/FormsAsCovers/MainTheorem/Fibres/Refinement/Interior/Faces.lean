import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Interior.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.SectionAvoidsLines

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Filter Topology Products Products.Rough Finset
open Grand.Limit (Divisors IsConvex)
open Transport (Dom IsAmple cost cost_twist_constant_pos)
open Language.Thick (coh)
open Prime.Split (len_sq rank_sq)
open scoped NNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [NeZero d] {F : Type} [OpField F]
  {E : Y.Sheaf H} [HasLengths E.M] [Consts Y.C F] [Serves Y.C F] {Ξ : Prime.Yoneda.Exchange Y.C F} {T : Prime.Yoneda.NearSectionPair H Ξ} {B : Prime.Ground} {A : B.Tame tripleUltrafilter}
  {Z : Prime.Yoneda.Sites T A} {M : Y.Mod H} [HasLengths M] {U V : GradedSubmodules M} {a c h o v w x : Deg H} {η δ : ℝ} {k : ℕ}

open Prime.Interior (Face Halved IsRound Sect)

omit [NeZero d] [Serves Y.C F] in
theorem often_of_tendsto {f : Deg H → ℝ} {r} (t : Tendsto (fun i : ℕ => f (a + o + T.deg (i, i)) / i ^ 2) atTop (𝓝 r)) (l : r ≤ η) (pos : 0 < η) : Often T a o (2 * η) f :=
  (((t.eventually_le_const (l.trans_lt (lt_two_mul_self pos))).and (eventually_gt_atTop 0)).mono fun _ ⟨l, _⟩ => (div_le_iff₀ (by positivity)).1 l).frequently

variable (π : E.M ⟶ M) (onto : ∀ a, Function.Surjective (π.app a))
include onto

omit [NeZero d] in
theorem ex_pre : ex ((pre π U).1 a) ((pre π V).1 a) = ex (U.1 a) (V.1 a) :=
  (ex_map (π.app a).hom _ _).symm.trans (congrArg (ex · _) (Submodule.map_comap_eq_of_surjective (onto a) _))

def pullFace (q : Face o U Z) : Face o (pre π U) Z :=
  { q with π := π ≫ q.π, onto := fun a => (q.onto a).comp (onto a), ker := fun a => congrArg (Submodule.comap (π.app a).hom) (q.ker a) }

theorem often_defect_whole (q : Face o U Z) (k : IsRound q.inner h a η) (pos : 0 < η) (ch : IsConvex h.1) (ca : IsConvex a.1) (𝔸) [Transport.Same (Y.all.axes H) 𝔸] (e : 𝔸.h = h) :
    Often T a o (2 * η) (submoduleKoszulLength 𝔸.cen h (Prime.Split.whole (pre π U))) :=
  often_of_tendsto ((pullFace π onto q).tendsto_interiorKoszulLength_div_sq (z := 𝔸.cen) (e := h) (e ▸ 𝔸.mem) ca ch) (k 𝔸 e) pos

set_option maxHeartbeats 800000 in
theorem halves {S : Prime.Interior.Odd M} {ρ σ r s y : Sect Y H} {Γ t D} (split : Halved o T S ρ σ Γ t D η) (J : Face o (S.ker (ρ * σ)) Z) (N : Face o (S.rest ρ σ) Z)
    (le : S.ker ρ ≤ S.ker (ρ * σ)) (pos : 0 < η) (cv : ∀ a ∈ [h, w, c, c + v, t, σ.e, s.e, h - 2 • σ.e, δ • h - s.e], IsConvex a.1) (under : v ∈ Set.Icc 0 D) (ratio : δ ∈ Set.Ioc 0 1)
    (fg : ∀ U ∈ [S.ker ρ, S.ker (ρ * σ), S.rest ρ σ, (S.shift r).map ⊤, (S.shift s).map ⊤], ∀ a, ((pre π U).1 a).FG)
    (scalar : ∃ y : Subring.center Y.Ring, r.s = y * σ.s) (x0 : 0 ≤ x) (central : y.s ∈ Subring.center Y.Ring) (rel : σ * y = ⟨x, 1, Y.all.one x0⟩ * s)
    (interior : ∀ i j : ℕ, i + j ∈ Icc 1 k → IsRound J.inner (h + w) (i • h + j • (h + w) + (c + t + v)) η)
    (rows : ∀ n ∈ Icc 1 k, n • h + c ∈ Γ ∧ IsRound N.inner h (n • h + (c + t)) η ∧ (Often T (n • h + (c + t)) o η fun a => Model.dim M a - Model.reach M (a - r.e) a r.s) ∧
      ∀ j : ℕ, j * δ ≤ 1 → Prime.Interior.rank N.inner (n • h + j • s.e + (c + t)) (n • h + j • s.e + (c + t)) ≤ η / δ ∧
        Often T (n • h + (j + 1) • s.e + (c + t)) o η fun a => Model.dim M a - Model.reach M (a - s.e) a s.s) :
    Halves T (pre π (S.ker ρ)) (pre π (S.ker (ρ * σ))) (pre π (S.rest ρ σ)) (c + t) h o v w x (2 * η) k := by
  simp only [List.forall_mem_cons] at cv fg
  obtain ⟨⟨ch, cw, cc, cv, ct, cσ, cs, half, narrow, -⟩, f₁, f₂, f₃, f₄, f₅, -⟩ := And.intro cv fg
  replace rel : y * σ = s * ⟨x, 1, Y.all.one x0⟩ := Sect.ext ((add_comm ..).trans (congr(($rel).e).trans (add_comm ..)))
    ((Subring.mem_center_iff.1 central _).symm.trans (congr(($rel).s).trans (Commute.one_left _).eq))
  have start := Divisors.add_mem cc ct; have round : IsConvex (h + w).1 := Divisors.add_mem ch cw
  have more (i : ℕ) : η * i ^ 2 ≤ 2 * η * i ^ 2 := by gcongr; linarith
  have row (U a) : Prime.Split.row (pre π U) a = Prime.Split.row U a := ex_pre (U := ⊤) π onto
  have coker (r : Sect Y H) (a) : Prime.Split.row (pre π ((S.shift r).map ⊤)) a = Model.dim M a - Model.reach M (a - r.e) a r.s := by
    rw [row, Prime.Split.row, (S.shift r).map_apply (sub_add_cancel a _), Model.dim, Summit.Generic.elen_eq_top_bot, Transport.Frame.gauge_eq, ex_of_le le_top,
      ← S.rank (r.mem_of (sub_add_cancel a _).le)]
    exact congrArg (_ - dm ·) (Submodule.map_top _)
  have range {a b} (s) : (E.M.act a b s).hom.range.map (π.app b).hom = (M.act a b s).hom.range :=
    (LinearMap.range_comp ..).symm.trans (congr($(π.comm a b s).hom.range).trans (LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (onto a))))
  have reach {a b} (s U) : ex (E.M.act a b s).hom.range ((pre π U).1 b) = ex (M.act a b s).hom.range (U.1 b) := (ex_map (π.app b).hom _ _).symm.trans (by rw [range])
  refine ⟨⟨fun a => Submodule.comap_mono (le a), fun _ => Submodule.comap_mono le_sup_right⟩, fun a => ⟨f₁ a, f₂ a, f₃ a⟩, fun n m => ?_, fun n m => ?_,
    fun i j m => often_defect_whole π onto J (interior i j m) pos round (Divisors.add_mem (Divisors.add_mem (multiple ch i) (multiple round j)) (show IsConvex (c + t + v).1 from
      add_right_comm c v t ▸ Divisors.add_mem cv ct)),
    fun n m => often_defect_whole π onto N (rows n m).2.1 pos ch (Divisors.add_mem (multiple ch n) start),
    σ.e, s.e, Y.all.of σ.e σ.s, s.s, Y.all.of y.e y.s, δ, _, _, ⟨cσ, half, Tests.Filtration.of_mem .., ?_⟩, ⟨ratio.1, ratio.2, cs, narrow⟩, fun a => ⟨f₄ a, f₅ a⟩, fun a => ⟨?_, ?_⟩,
    fun n m => ⟨(rows n m).2.2.1.mono fun i l => (coker ..).trans_le (l.trans (more i)), fun j l => ((rows n m).2.2.2 j l).imp
      (fun l => mul_div_assoc 2 η δ ▸ often_of_tendsto ((pullFace π onto N).tendsto_row (a := n • h + j • s.e + (c + t))
        (Divisors.add_mem (Divisors.add_mem (multiple ch n) (multiple cs j)) start)) l (div_pos pos ratio.1)) (·.mono fun i l => (coker ..).trans_le (l.trans (more i)))⟩⟩
  · rw [← add_assoc]
    refine ⟨split.mono fun i k => le_trans ?_ ((k _ (rows n m).1).1.1.trans (more i)), split.mono fun i k =>
      (ex_pre (U := S.ker (ρ * σ) ⊓ S.rest ρ σ) π onto).trans_le ((k _ (rows n m).1).1.2.trans (more i))⟩
    refine (ex_mono le_rfl ?_).trans (row ..).le
    exact ((Submodule.comap_map_eq_self (le_sup_of_le_left (LinearMap.ker_le_comap _))).symm.trans (congrArg _ (Submodule.map_sup_comap_of_surjective (onto _) _ _))).ge
  · have a : IsConvex (n • h + c).1 := Divisors.add_mem (multiple ch n) cc
    have up : IsConvex (n • h + c + v).1 := add_assoc (n • h) c v ▸ Divisors.add_mem (multiple ch n) cv
    have b := Divisors.add_mem a ct; have b' := Divisors.add_mem up ct
    let q := pullFace π onto J
    refine often_of_tendsto ((((q.tendsto_row (a := n • h + c + t) b).add (q.tendsto_row (a := n • h + c + v + t) b')).sub ((q.tendsto_bar (a := n • h + c + t) (b := n • h + c + v + t) b b'
      (add_le_add (le_add_of_nonneg_right under.1) le_rfl)).const_mul 2)).congr fun i => ?_) (split.loss_le J (rows n m).1 ct a under up) pos
    simp only [Prime.Split.loss, ← add_assoc, add_right_comm _ v]; ring
  · exact (Tests.Filtration.of_mul s.mem (Y.all.one x0) rfl).symm.trans (congr(Y.all.of ($rel).e ($rel).s).symm.trans (Tests.Filtration.of_mul y.mem σ.mem rfl))
  · obtain ⟨y, e⟩ := scalar
    rw [coker, rank_sq (by simpa using Tests.Filtration.of_mem (F := Y.all) σ.e σ.s), show (⊤ : GradedSubmodules E.M).1 a = ⊤ from rfl, Submodule.map_top, reach]
    refine le_of_eq_of_le ?_ (S.reach_rest (ρ := ρ) y e (sub_add_cancel a _))
    rw [Model.reach, ← LinearMap.range_comp_of_range_eq_top _ ((S.rest ρ σ).1 a).range_mkQ, add_sub_cancel_left, ← ((S.rest ρ σ).1 (a + σ.e)).ker_mkQ]
    exact (ex_map _ _ ⊥).symm.trans (congrArg dm (LinearMap.range_comp ..).symm)
  rw [coker, ← Model.coker_eq (Prime.Split.hasRows M a), sub_sub_cancel]
  refine (ex_mono le_rfl ?_).trans (((ex_map (π.app a).hom ⊤ _).symm.trans_le (ex_mono le_top le_rfl)))
  rw [← range, Submodule.comap_map_eq]; exact sup_le_sup_left (LinearMap.ker_le_comap _) _

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
