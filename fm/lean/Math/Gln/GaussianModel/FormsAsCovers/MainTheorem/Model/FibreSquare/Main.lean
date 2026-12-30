import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.GeneratedField
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.DensePlaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.VerticalDivisors
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.ChartApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.Main

noncomputable section
namespace FormsAsCovers.Summit.Square
open Grand Grand.Limit FormsAsCovers.Graph Filter NumberField FormsAsCovers.Period
open Period.Over (Wide)
open GaussianFoundations (Lin World)
open Twin (π)
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (𝓖 : Grand.Setting L n) (𝓗 : Grand.Setting L (base n)) (S : Total.Surface L n)

def back : (∀ j, (kinds 𝓖 𝓗 S 1 j).E) →+ Fin 2 → Wide n :=
  ∑ j : Index 1, (((side j.copy).comp (Total.back 𝓖 𝓗 S)).comp (.single _ j.1)).comp (Pi.evalAddMonoidHom (fun j => (kinds 𝓖 𝓗 S 1 j).E) j)

variable {𝓖 𝓗 S}

theorem back_single (j : Index 1) (ψ) : back 𝓖 𝓗 S (Pi.single j ψ) = side j.copy (Total.back 𝓖 𝓗 S (Pi.single j.1 ψ)) :=
  DFunLike.congr_fun (show (back 𝓖 𝓗 S).comp (.single _ j) = _ from sum_comp_single (E := fun j => (kinds 𝓖 𝓗 S 1 j).E) _ j) ψ

theorem back_expo_eq_side_back {G : Val (Fin 2 → Wide n)} (h : ∀ i, G.comp (side i) ∈ Set.range Period.Over.val ∧ ∀ χ, G (side i (basic n χ)) = G (side 0 (basic n χ))) (i ψ) :
    G (back 𝓖 𝓗 S (expo 𝓖 𝓗 S i ψ)) = G (side i (Total.back 𝓖 𝓗 S ψ)) := by
  rw [← Finset.univ_sum_single ψ]; simp only [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [copyExponentMap_single, back_single]
  generalize hv : Pi.single (M := fun j => (Period.Over.factors 𝓖 𝓗 S.factor j).E) b (ψ b) = v
  obtain rfl | ne := eq_or_ne b (some true)
  · rfl
  obtain ⟨χ, e⟩ : ∃ χ, ∀ q, Period.Over.val q (Total.back 𝓖 𝓗 S v) = Period.Over.val q (basic n χ) := by
    have z : (Total.parts 𝓖 𝓗 S v).1 = 0 := hv ▸ Pi.single_eq_of_ne' ne _
    refine ⟨letI w := Total.parts 𝓖 𝓗 S v; -(Total.legs (base n) w.2.2.1 + w.2.1, w.2.2.2), fun q => ?_⟩
    have this (r) : q.1.det.val (Total.legs (base n) r) = q.1.chain.val (Total.legs n r) := by
      simp only [Total.legs, Fintype.linearCombination_apply, Fin.sum_univ_two, map_add, map_rat_smul, Matrix.cons_val, val_anomalyExponent, val_fmirror_anomalyExponent]
      exact congrArg₂ (r 0 • · + r 1 • ·) (q.1.first _) (q.1.second _)
    rw [map_neg, map_neg, val_basic, map_add, this, show Total.back 𝓖 𝓗 S v = letI w := Total.parts 𝓖 𝓗 S v; -((w.1 + Total.legs n w.2.2.1, w.2.1), w.2.2.2) from rfl,
      map_neg, z, zero_add]; rfl
  have this (i) : G (side i (Total.back 𝓖 𝓗 S v)) = G (side 0 (basic n χ)) := let ⟨q, k⟩ := (h i).1; (k ▸ e q :).trans ((h i).2 χ)
  rw [this, this]

theorem sub_back_mem {T : Total.Core 𝓖 𝓗 S} (full : T.IsFull) (v) : v - both 𝓖 𝓗 S (back 𝓖 𝓗 S v) ∈ Period.Over.trivialUnits (square full).numbers := by
  rw [← Finset.univ_sum_single v]; simp only [map_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun j _ => Set.mem_of_eq_of_mem ?_ (expo_mem_nullDivisorUnits full _ j.copy (T.sub_back_mem (Pi.single j.1 (v j))))
  rw [map_sub, back_single, copyExponentMap_single]
  exact congrArg₂ _ (congrArg (fun c => Pi.single (M := fun j => (kinds 𝓖 𝓗 S 1 j).E) ⟨j.1, c⟩ (v j)) (funext fun h => by simp [Index.copy, h]))
    (DFunLike.congr_fun (both_side _) _)

end Square

namespace Total
open Grand Grand.Limit FormsAsCovers.Graph Filter NumberField FormsAsCovers.Period
open Square (paired side both basic)
open GaussianFoundations (Lin World)
open Twin (π)
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n} {T : Total 𝓖 𝓗 S}

structure HasSquare (T : Total 𝓖 𝓗 S) : Prop where
  full : T.IsFull
  keeps : T.Keeps (Square.allowed T)

theorem hasSquare (full : T.IsFull) : T.HasSquare := ⟨full, fun _ => T.spreads⟩

theorem exists_hasSquare {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) (rank : 2 ≤ frank n) {Z : GaussianFoundations.Flow} (N : GaussianFoundations.Integers.Cover (thetaCode L) Z) (lie : Z.Lie) :
    ∃ (𝓖 : Grand.Setting L n) (𝓗 : _) (S : _) (T : Total 𝓖 𝓗 S), N.field ≤ S.F.field ∧ T.HasSquare := by
  obtain ⟨G, full⟩ := Ground.exists_isFull L n
  obtain ⟨_, _, _, T, a, b, le, rfl, -⟩ := nonvacuous n rank N lie G (nonempty_bases hi two).some
  exact ⟨_, _, _, T, le, hasSquare ⟨full, a, b⟩⟩

namespace HasSquare
variable (h : T.HasSquare)

@[irreducible] def dense := (Square.dense T h.full h.keeps).2.choose

theorem dense_spec : h.dense.S ⊆ Square.matched (Square.allowed T) ∧ Square.Separable h.dense.φ h.dense.S := by
  unfold dense; exact (Square.dense T h.full h.keeps).2.choose_spec

theorem livesOn {φ} (j : Square.Major T.count.numbers (2 * frank n - 1) φ)
    (le : ∀ p, Square.Converges φ (Over.val (T.place p)) → weak p ≤ Square.total φ (Over.val (T.place p))) :
    LivesOn (Square.numbers h.full) {G ∈ Square.matched (Square.allowed T) | (∀ i, Square.Converges φ (G.comp (side i))) ∧ ∀ D, IsToric D →
      (∀ x : Twin T.under, D (paired (Over.val <| T.place ·) x) ≤ x.weak) → D G ≤ Square.total φ (G.comp (side 0)) + Square.total φ (G.comp (side 1))} := by
  have lift (i) := (Square.transfers_side h.full i).major ((Square.isProduct_square h.full).covers i).big Joined.two_mul_frank j
  obtain ⟨Φ, j, sum⟩ := (lift 0).exists_add (lift 1)
  refine ((Square.dense T h.full h.keeps).1 Φ j).mono fun G ⟨m, c, k⟩ => ⟨m, Fin.forall_fin_two.2 ⟨(sum c).1, (sum c).2.1⟩,
    fun D t l => (k D t fun x c => (l x).trans ?_).trans (sum c).2.2.ge⟩
  have this (i) := le (π i x)
  simp only [← Square.paired_side (val := (Over.val <| T.place ·))] at this
  exact (Fin.sum_univ_two _).trans_le ((add_le_add (this 0 (sum c).1) (this 1 (sum c).2.1)).trans_eq (sum c).2.2)

@[irreducible] def square : Square T.under (2 * frank n - 2) := (h.dense.exists_square (Square.isProduct_square h.full)).choose

theorem square_eq : h.square.toClosure = h.dense.closure := by unfold square; exact (h.dense.exists_square (Square.isProduct_square h.full)).choose_spec

theorem independent : h.square.Independent (.range fun χ p => Over.val (T.place p) (basic n χ)) := by
  obtain ⟨b, A, p, q, pos⟩ := Square.exists_pos h.full
  refine h.dense.independent h.square_eq (fun u => ⟨_, _, _, _, _, Square.isProduct h.full (u := u) rfl, (Square.units_basic · 0), ⟨b, p, pos rfl⟩, fun i j l => ?_⟩) q ?_
  · obtain ⟨g, covers, e⟩ := Square.exists_pair_map h.full rfl (M := 2 * frank n - 1 + (2 * frank n - 2) + 1) (by have := T.rank; omega) l
    have k (l) : (g.comp (both 𝓖 𝓗 S)).comp (side l) = Square.units 𝓖 𝓗 S (![i, j] l) :=
      AddMonoidHom.ext fun φ => (congrArg g (DFunLike.congr_fun (Square.both_side l) φ)).trans (DFunLike.congr_fun (e l) _)
    exact ⟨_, covers.comap (both 𝓖 𝓗 S) h.dense.big, k 0, k 1⟩
  obtain ⟨s, count, near⟩ := T.exists_dense
  exact ⟨_, count.image (back 𝓖 𝓗 S), fun ψ ε z => let ⟨χ, m, l⟩ := near (exponent 𝓖 𝓗 S ψ) ε z; ⟨_, ⟨χ, m, rfl⟩, fun p => T.val_exponent p ψ ▸ l p⟩⟩

theorem back_both (q : h.dense.Place) (φ) : q.val (Square.back 𝓖 𝓗 S (both 𝓖 𝓗 S φ)) = q.val φ := by
  rw [← Finset.univ_sum_single φ]; simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show both 𝓖 𝓗 S (Pi.single i (φ i)) = _ from DFunLike.congr_fun (Square.both_side i) _, AddMonoidHom.comp_apply,
    Square.back_expo_eq_side_back fun i => (h.dense_spec.1 q.mem i).imp_left (Set.image_subset_range _ _ ·), back_exponent]; rfl

abbrev counted : Counted h.dense.Place where
  toSource := Square.small h.full (u := 1) (by have := T.rank; omega)
  val q := q.val.comp (Square.back 𝓖 𝓗 S)
  mem_units _ := ⟨fun ⟨φ, e⟩ => ⟨_, .trans (funext (h.back_both · φ)) e⟩, fun ⟨_, e⟩ => ⟨_, e⟩⟩
  computes := by
   rw [Square.numbers_small]
   exact fun j D t => (h.dense.computes fun i => (t i).comp (Square.back 𝓖 𝓗 S)).trans <| by
    simpa only [← Chow.map_of _ (t _), Numbers.comap_num, map_prod, Square.map_map, Chow.map_id, AlgHom.id_apply] using congrArg (·.num (∏ i, Chow.of (D i)))
      (Over.comap_congr (g := .id _) (g' := (both 𝓖 𝓗 S).comp (Square.back 𝓖 𝓗 S)) (Square.sub_back_mem h.full)).symm
  separable := by
    obtain ⟨s, count, near⟩ := h.dense_spec.2
    refine ⟨_, count.image (both 𝓖 𝓗 S), fun ψ ε z => ?_⟩
    obtain ⟨χ, m, l⟩ := near (Square.back 𝓖 𝓗 S ψ) ε z
    exact ⟨_, ⟨χ, m, rfl⟩, fun q => by rw [AddMonoidHom.comp_apply, back_both]; exact (l _ q.mem).trans (mul_le_mul_of_nonneg_left (le_weak q) z.le)⟩

abbrev hom (i : Fin 2) : T.counted.Hom h.counted.toSource := Square.homSmall h.full (by have := T.rank; omega) i

variable (A : T.counted.Atlas) (B : h.counted.Atlas)

def Above : Prop := ∀ i k, (h.hom i).Maps (A.piece k) (B.piece k)

theorem eventually_above : ∀ᶠ B in h.counted.aligned, h.Above A B := eventually_all.2 fun _ => A.eventually_maps _

variable (T) in
def val (x : Twin T.under) : Val (∀ j, (Square.kinds 𝓖 𝓗 S 1 j).E) := (paired (Over.val <| T.place ·) x).comp (Square.back 𝓖 𝓗 S)

theorem val_expo_eq_val_proj (x i ψ) : val T x (Square.expo 𝓖 𝓗 S i ψ) = T.val (π i x) ψ := by
  have e (i φ) : paired (Over.val <| T.place ·) x (side i φ) = Over.val (T.place (π i x)) φ := by rw [← AddMonoidHom.comp_apply, Square.paired_side]
  refine (Square.back_expo_eq_side_back (fun i => ⟨⟨T.place (π i x), by rw [Square.paired_side]⟩, fun χ => ?_⟩) i ψ).trans (e ..)
  rw [e, e, Square.val_basic, Square.val_basic]; exact congrArg (fun r => r.1.val χ.1 + Over.extra r.2 χ.2) (x.base i 0)

theorem unit (ψ) : (val T · ψ) ∈ units (Twin T.under) := (Square.mem_units_paired T.places.mem_units _).2 ⟨_, rfl⟩

variable {h A B} (k : h.Above A B)

abbrev Above.model : Model (Twin T.under) (2 * frank n - 1 + (2 * frank n - 2) + 1) where
  k := h.counted.K
  F := h.counted.F
  algebra := h.counted.algebra
  E j := (B.piece j).V
  chart j := (B.piece j).chart
  val j x := (val T x).comp (B.piece j).V.subtype.toAddMonoidHom
  unit _ _ := unit _
  mono l := ⟨(Submodule.inclusion (B.mono l)).toAddMonoidHom, ⟨fun _ => (Source.Piece.x ..).trans (Eq.symm (Source.Piece.x ..)), by simpa using B.base l⟩, fun _ => rfl⟩
  weak := Twin.weak
  le_weak _ := Finset.sum_le_sum fun _ _ => le_weak _
  dense {D} c ε z := by
    obtain ⟨j, Q, q, l⟩ := (Square.eventually_between (fun j x => (val T x).comp (B.piece j).V.subtype.toAddMonoidHom) (fun _ _ => unit _) A.model
      (fun j i => ⟨(k i j).exp, fun x => AddMonoidHom.ext fun φ => val_expo_eq_val_proj x i φ.1⟩) le_weak (fun D c ε z => let ⟨j, Q, q, l⟩ := A.exists_polytope c z
        ⟨j, Q, q, fun p => ⟨sub_le_comm.1 (le_of_abs_le (l p)), neg_le_sub_iff_le_add.1 (neg_le_of_abs_le (l p))⟩⟩) c ε z).exists
    exact ⟨j, Q, q, fun x => abs_le.2 ⟨neg_le_sub_iff_le_add.2 (l x).2, sub_le_comm.1 (l x).1⟩⟩
  vol u := Tests.volume (h.dense.ext u)
  vol_eq {j Q} q := (B.model.vol_eq q).trans (congrArg Tests.volume
    (h.dense.extends_toric ((q.comp (B.piece j).V.subtype.toAddMonoidHom).comp (Square.back 𝓖 𝓗 S)).toric).eq.symm)
  vol_near {u} a ε z := (B.model.vol_near (h.dense.closure.convex a) ε z).imp fun δ k => ⟨k.1, fun v b l => k.2 _ (h.dense.closure.convex b) fun q => by
    simpa using h.dense.abs_le (v := v - u) (b.isDivisor.sub a.isDivisor) k.1.le l q⟩

abbrev Above.over : h.square.Over A.model where
  model := k.model
  weak := rfl
  vol _ := by rw [square_eq]
  hom i := ⟨⟨fun x => .inl ⟨π i x, fun _ => rfl⟩, (Twin.convex · i)⟩, (h.hom i).change, fun j => (k i j).exp, fun j => (k i j).chart,
    fun _ φ => funext (val_expo_eq_val_proj · i φ.1), 1, one_pos, fun x => (x.le_weak i).trans (one_mul _).ge⟩

variable (h A) in
theorem nonempty_over : Nonempty (h.square.Over A.model) := let ⟨_, k⟩ := (h.eventually_above A).exists; ⟨k.over⟩

end HasSquare
end FormsAsCovers.Summit.Total
