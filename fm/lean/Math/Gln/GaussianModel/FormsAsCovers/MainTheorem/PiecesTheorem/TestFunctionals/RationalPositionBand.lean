import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.TotalSpaceUnits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.NarrowBand
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.DeepUnits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Boxes.TotalSpaceComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Divisors.UnitInversePoles

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Cover
open GaussianFoundations Grand FormsAsCovers.Graph NumberField
open Grand.Limit (Divisors units IsConvex)
variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [IsGauss (Fld n)] {P : Type} [Divisors P] {c : P → Chain n} {Y : GaussianFoundations.Flow}

def IsAbove (good : (Y → ℝ) → (P → ℝ) → Prop) (r s : ℝ) (w : P → ℝ) : Prop :=
  ∃ κ > 0, ∀ (t : ℝ) (ψ : Y → ℝ), (∀ y, 0 < ψ y → |Y.pos y - s| ≤ r ∧ ψ y ≤ t * κ) → good ψ (t • w)

theorem HasUnitProfiles.exists_pair [RankOne n] {τ : P → (Y → ℝ) →ₗ[ℝ] ℝ} {good} (h : HasUnitProfiles c τ good) (lies : Lies c τ) (σ : ℚ) (k : ℕ) : letI w : ℝ := (k + 10)⁻¹; ∃ u v : P → ℝ,
    (∃ C > 0, (∀ p (t : ℝ), |t - σ| ≤ 1 / 4 → graph (c p) t ≠ 0 → min (u p) (v p) ≤ C * graph (c p) t) ∧
      ∀ p, IsFinite (c p) → 0 < u p → ∃ t : ℝ, |t - σ| ≤ 2 * w ∧ graph (c p) t ≠ 0 ∧ u p ≤ C * graph (c p) t) ∧ IsAbove good w (-σ) u ∧ IsAbove good w (-σ) (v - u) ∧
      ∀ 𝔭 (b : ℝ), ∀ t > (0 : ℝ), IsAbove good w (-σ) (t • u - b • fun p => Cover.leg c 𝔭 p - step 𝔭 / fdeg n * (c p).z) := by
  obtain ⟨𝒩, all, thetas, legs⟩ := h
  obtain ⟨θ, s, u, mem, eq, -⟩ := thetas (-σ) k
  have w1 : (k + 10 : ℝ)⁻¹ ≤ 1 / 10 := by rw [one_div]; exact inv_anti₀ (by simp) (by simp)
  have w0 : 0 < (k + 10 : ℝ)⁻¹ := by positivity
  rw [Rat.cast_neg] at s; generalize (k + 10 : ℝ)⁻¹ = w at s w0 w1
  have above {x} (m : x ∈ 𝒩) {κ} (p : 0 < κ) (l : ∀ y, |Y.pos y - -σ| ≤ w → κ ≤ x.1 y) : IsAbove good w (-σ) x.2 := ⟨κ, p, fun t ψ k => all _ (𝒩.smul_mem t m) ψ fun y =>
    le_max_iff.2 ((lt_or_ge 0 (ψ y)).imp_left fun q => (k y q).2.trans (mul_le_mul_of_nonneg_left (l y (k y q).1) (pos_of_mul_pos_left (q.trans_le (k y q).2) p.le).le))⟩
  obtain ⟨C, pos, le⟩ := s.exists_le lies w0 w1
  replace le (p f) := eq p f ▸ le p
  have first := above mem one_half_pos fun _ => s.big
  refine ⟨u, u + u, ⟨C, pos, fun p t near ne => min_le_of_left_le ?_, le⟩, first, by rwa [add_sub_cancel_left],
    fun 𝔭 b t p => above (sub_mem (𝒩.smul_mem t mem) (𝒩.smul_mem b (legs 𝔭))) (κ := t * (1 / 2)) (by positivity) fun y l => by grw [s.big l]; simp⟩
  obtain l | l := le_or_gt (u p) 0; exact l.trans (mul_nonneg pos.le (graph_nonneg ..))
  obtain ⟨x, close, z, l⟩ := le p (isFinite_of_graph (lies.fixed p) ne) l
  rwa [GraphBandOrders.graph_apart (lies.fixed p) ne z (by clear * - close near w1; grind)]

theorem IsAbove.mono {good good' : (Y → ℝ) → (P → ℝ) → Prop} {r s w} (h : IsAbove good r s w) (le : ∀ ψ u, good ψ u → good' ψ u) : IsAbove good' r s w :=
  h.imp fun _ => .imp_right fun k t ψ l => le _ _ (k t ψ l)

theorem isConcaveBand_legs (N : ℕ) [NeZero N] : ∃ (S : Finset (Ideles.Place (Fld n))) (k : _ → ℝ), 0 ≤ k ∧ ∀ {P : Type} [Divisors P] {pr : P → Pair n} {u v} {σ C : ℝ},
    FormsAsCovers.Tests.Hecke.Places (Fibres.sharp pr) (fun p => (pr p).chain) (fun p => graph (pr p).det) → IsConvex (fun p => (pr p).chain.zp N) →
    (∀ 𝔭, IsConvex (Fibres.leg pr 𝔭)) → u ∈ units P → v ∈ units P → 0 < C → (∀ p s, |s - σ| ≤ 1 / 4 → graph (pr p).det s ≠ 0 → min (u p) (v p) ≤ C * graph (pr p).det s) →
      Generic.IsConcaveBandAtFinitePlaces ((u ⊓ v - C • ∑ 𝔭 ∈ S, k 𝔭 • Fibres.leg pr 𝔭) ⊔ 0) N pr σ := by
  have fin := Set.Finite.preimage (f := FinitePlace.mk (K := Fld n)) (fun _ _ _ _ => FinitePlace.mk_eq_iff.1) (FinitePlace.hasFiniteMulSupport (NeZero.natCast_ne N (Fld n)))
  have pos (𝔭) : 0 ≤ |Real.log (FinitePlace.mk 𝔭 (N : Fld n))| / step 𝔭 := div_nonneg (abs_nonneg _) GraphBandOrders.step_pos.le
  refine ⟨fin.toFinset, _, pos, fun {P} _ pr u v σ C places level legs a b C0 le => ?_⟩
  generalize e : ∑ 𝔭 ∈ fin.toFinset, (|Real.log (FinitePlace.mk 𝔭 (N : Fld n))| / step 𝔭) • Fibres.leg pr 𝔭 = l
  have cv : IsConvex l := e ▸ (convex P).Convex.sum_mem fun 𝔭 _ => Divisors.smul_mem (pos 𝔭) (legs 𝔭)
  have same {p} (z : (pr p).chain.z = 0) : l p = (pr p).chain.zp N := by
    rw [← e, Finset.sum_apply, Finset.sum_eq_single (pr p).chain.prime (fun 𝔭 _ ne => by erw [Pi.smul_apply, Fibres.leg, Pair.zFin_det, Chain.zFin_of_ne _ ne]; simp) (by simp +contextual),
      ← abs_of_nonneg (show 0 ≤ (pr p).chain.zp N from le_max_right ..), Horoball.primeOrder_eq_neg_mul_log (pr p).fixed z (NeZero.ne N), abs_neg, abs_mul, abs_of_nonneg (Chain.zFin_nonneg ..)]
    erw [Pi.smul_apply, Fibres.leg, Pair.zFin_det, smul_eq_mul]; field [GraphBandOrders.step_pos.ne']
  have div {D} (c : IsConvex D) := Tests.Space.mem_div (Y := FormsAsCovers.Near.Copy.whole P) c
  simpa only [add_sub_cancel_right] using Generic.isConcaveBand places level (W := u ⊓ v - C • l + C • fun p => (pr p).chain.zp N) (v := -u ⊔ -v) (σ := σ)
    (add_mem (sub_mem (by simpa only [neg_sup, neg_neg] using neg_mem (div (D := -u ⊔ -v) (.max (.of_unit (neg_mem a)) (.of_unit (neg_mem b))))) (Submodule.smul_mem _ C (div cv)))
      (Submodule.smul_mem _ C (div level))) (.max (.of_unit (neg_mem a)) (.of_unit (neg_mem b))) (fun p z _ => by simp [same z, max_neg_neg]) C0
    fun p s near ne => by simpa [same ((FormsAsCovers.Infinity.Pole.legs_det (pr p)).1.symm.trans (isFinite_of_graph (pr p).det_fixed ne).1)] using le p s near ne

end Cover

namespace Total
open GaussianFoundations GaussianFoundations.Galois Grand Filter FormsAsCovers.Period FormsAsCovers.Powers FormsAsCovers.Cover.Model Square Total.Core NumberField FormsAsCovers.Summit.Prime FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations.Laurent (Op Products)
open FormsAsCovers.Cover.ClassField (sqMap)
open FormsAsCovers.Period.Over (extra)
open scoped Grand.Volume
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [FormsAsCovers.Graph.IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (FormsAsCovers.Graph.base n)} {S : Surface L n} (T : Total 𝓖 𝓗 S) (full : T.IsFull)

theorem eventually_absorbs_all {F : CoverField L} (le : F.field ≤ S.F.field) (𝓣 : F.Two) {ι : Type} [Countable ι] {x : ι → ℕ → InvertibleMatrixClass F.Sq} {χ : ι → ℕ →₀ ℝ}
    (h : ∀ i, ∀ H ∈ S.F.sqSizes, H.matrixSizes.Agree Variety.late (InvertibleMatrixClass.emb (sqMap le) <| x i ·) (S.unit (χ i))) :
    ∀ᶠ A in (T.toBase full).counted.aligned, ∀ i, Absorbs (T.marking full le 𝓣) A (T.equation full (χ i)) (x i) := by
  classical
  obtain ⟨f, inj⟩ := exists_injective_nat ι
  refine ⟨fun k => (Finset.preimage {k} f inj.injOn).image (T.equation full <| χ ·), (eventually_countable_forall.2 fun j => eventually_matrices (W := (T.toBase full).counted)
    (ψ := T.equation full (χ j)) (a := fun i => Laurent.OpHom.ofFEmb (T.marking full le 𝓣).emb (Volume.ofMap (x j i).rep.1)) ?_).mono
      fun A k m j => have m := m (f j) (T.equation full (χ j)) (Finset.mem_image.2 ⟨j, by simp, rfl⟩); ⟨_, m, k j _ m⟩⟩
  specialize h j
  generalize x j = x, χ j = χ at h
  have mono : S.factor.monos.Mono (0, χ) fun i => Laurent.OpHom.ofFEmb (sqMap le) (Volume.ofMap (x i).rep.1) := ⟨fun i => Auto.hom (sqMap le).toHom (x i).rep, fun H m => by
    simp only [← InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.matrixClass_rep]
    exact (h H m).trans (by simpa using! (S.two.isUnits_sq.agrees_one H m).mul (S.isUnits.agrees_rep χ H m)), funext fun i => Laurent.Op.graph_inj.1 (by simp [Auto.val_hom])⟩
  have same {Ω} [Tensor Ω] [Complete Ω] [Products Ω] (τ : SitedFieldEmbedding S.F.Sq Ω) (a : Op F.Sq) :
    Laurent.OpHom.ofFEmb (τ.comp (sqMap le)) a = Laurent.OpHom.ofFEmb τ (Laurent.OpHom.ofFEmb (sqMap le) a) := Laurent.Op.graph_inj.1 (by simp)
  exact (congrArg _ (funext fun _ => same (full.source.𝓚.emb none) _)).mpr (full.source.𝓚.mono_op full.source.𝓢 (j := none) mono)

open FormsAsCovers.Near FormsAsCovers.Near.Diagonal FormsAsCovers.Summit.Model FormsAsCovers.Summit.Model.Over in
set_option maxHeartbeats 1600000 in
theorem eventually_positive {Z : GaussianFoundations.Flow} {W : Integers.Cover (thetaCode L) Z} {Λ₀ : LanglandsGroupTheory.Labels W (Fld n)} {F : CoverField L} [Summit.Closed.IsCover F] (le : F.field ≤ S.F.field)
    (𝓣 : F.Two) {s : Set ((FormsAsCovers.Close.flow Λ₀ → ℝ) × (ℕ → InvertibleMatrixClass F.Sq))} {ι : Type} [Countable ι] {width place : ι → ℝ} {w : ι → T.P → ℝ}
    (above : ∀ i, Summit.Cover.IsAbove (fun ψ u => ∃ x χ, (ψ, x) ∈ s ∧ (∀ H ∈ S.F.sqSizes, H.matrixSizes.Agree Variety.late (InvertibleMatrixClass.emb (sqMap le) <| x ·) (S.unit χ)) ∧
      u = fun p => extra (T.place p).2 χ) (width i) (place i) (w i)) :
    ∀ᶠ A in (T.toBase full).counted.aligned, ∀ {V} {B : FormsAsCovers.Near.Diagonal.Base 𝓣 V} {H : Marked _ (T.toBase full).counted} {ρ} (h : IsBase H B A),
      H.Scales (full.holds.restrict le 𝓣) ρ → (∀ s, Fixes B s) → ∀ {P : Type} [Limit.Divisors P] {d} {X : Model P d} {pull} {f : A.model.Lower X pull} {Y : X.Over} {π : P → T.P},
      (∀ χ, pull (fun p => extra (T.place p.1).2 χ) = fun p => extra (T.place (π p)).2 χ) →
      ∀ (U : ConstantCompositum (toFn H f Y)) (Λ : (thin U.change B).Layout) {K₀} (low : ∀ v, Yoneda.poles H v ∈ Deg K₀) {M : (f.under Y).Mod K₀}
        {flat : Model.Over.Flat fun _ => M} (_ : (h.baseComparison U Λ low).Trivial flat), (h.baseComparison U Λ low).IsEven flat → ∀ {K} (dom : ∀ v, pull (Yoneda.poles H v) ∈ Deg K)
        {L₂ Ω : Lin} [World L₂] [GaussianFoundations.Sheaves L₂] [GaussianFoundations.Places L₂] [Tensor Ω] [Complete Ω] [Products Ω] {𝓡 : Integers.Realisation (absolute L) L₂} {k : SubField Ω} [Volume.Exact k]
        [Wild k] {σ} {hosts : ContainsCurveConstants 𝓡 k σ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {z : Zone (Weil L) G} {rows shared : Set Site}
        {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared} {𝓐 : ((hosts.banded z).ground count apart).Tame tripleUltrafilter} (host : Yoneda.Host 𝓐 Λ.exchange.toTwin)
        (p : Placing _ (h.baseComparison₂ U Λ dom)) {c ψ} (i), (∃ (𝓢 : F.Two) (V : _) (B : FormsAsCovers.Near.Diagonal.Base 𝓢 V), hosts.BandEquationsMatch z B Λ₀ s c) →
      (∀ a, host.ψ (Bunch.incl (U.hom a)) = Laurent.OpHom.ofFEmb ((σ.comp (Closed.toClosure _)).comp (turn _ (.log (ρ 0)) (.log (ρ 1)))) a) →
      Profile ψ → 0 < ∫ y, ψ y → (∀ y, 0 < ψ y → |(FormsAsCovers.Close.flow Λ₀).pos y - place i| ≤ width i) → z.ψ ≤ c • lifted Λ₀ ψ →
      w i ∘ π ⊔ 0 ∈ Deg K ∧ -(w i ∘ π) ⊔ 0 ∈ Deg K → Sites.IsPositive (host.sites p) (w i ∘ π) := by
  choose κ κ0 good using above
  choose x χ mem agree eq using fun j : ι × ℚ => good j.1 j.2 (fun y => if |(FormsAsCovers.Close.flow Λ₀).pos y - place j.1| ≤ width j.1 then j.2 * κ j.1 else 0) fun y => by split <;> simp_all
  filter_upwards [T.eventually_absorbs_all full le 𝓣 (x := fun j => (x j)⁻¹) (χ := (-χ ·)) fun j H m => by
    have k : S.isUnits.Agrees (χ j) fun i => Auto.hom (sqMap le).toHom (x j i).rep := fun H m => by simpa only [← InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.matrixClass_rep] using agree j H m
    simpa only [Pi.inv_apply, ← map_inv, ← InvertibleMatrixClass.emb_matrixClass, matrixClass_inv, InvertibleMatrixClass.matrixClass_rep] using k.inv H m] with A absorbs
  intro V B H ρ h scales fixes P _ d X pull f Y π up U Λ K₀ low M flat R even K dom L₂ Ω _ _ _ _ _ _ 𝓡 k _ _ σ hosts G _ _ _ _ _ z rows shared count apart 𝓐 host p c ψ i ⟨_, _, _, ties⟩ same prof
    pos near under deg
  choose k ζ val mono poles using fun t => h.exists_poles (hosts := hosts) (z := z) scales fixes (absorbs (i, t)) U Λ low R even dom
  have value (t : ℚ) : pull ((T.toBase full).counted.val · (T.equation full (-χ (i, t)))) = (t : ℝ) • w i ∘ π :=
    .trans (congrArg pull (funext fun p => (T.val_square full ..).trans (by simp [extra]))) ((up (χ (i, t))).trans (congrArg (· ∘ π) (eq (i, t))).symm)
  obtain ⟨b, top⟩ := prof.continuous.bddAbove_range_of_hasCompactSupport prof.compact
  obtain ⟨β, β0, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const (κ0 i)).eventually_ge_atTop b)).exists
  have one : w i ∘ π = (X.val _ · (ζ 1)) := by rw [val, value]; simp
  refine ⟨⟨_, _, one, fun t => (mono t).imp fun _ m => ⟨m.1, m.2, ?_⟩⟩, ⟨β, β0, fun cell m => poles (β * (m + 1) : ℕ) host p same ?_
    (ties.deep (ψ := (m + 1 : ℝ) • ψ) m ⟨fun y => mul_nonneg (by positivity) (prof.1 y), prof.2.const_smul _, prof.3.mul_left⟩
      ((mul_pos m.cast_add_one_pos pos).trans_eq (MeasureTheory.integral_const_mul ..).symm) ?_ (mem _) fun y => ?_) cell⟩, deg⟩
  · convert m.3 using 2; rw [val, value, one]; ext; simp [Val.map_rat]
  · rw [value, Rat.cast_natCast, Nat.cast_smul_eq_nsmul]; exact nsmul_le_nsmul_right le_sup_left _
  · rw [show lifted Λ₀ ((m + 1 : ℝ) • ψ) = (m + 1 : ℝ) • lifted Λ₀ ψ from 
      funext fun u => by simp only [lifted, Fast.extendedProfile, Function.extend, Function.comp_apply, Pi.smul_apply]; split <;> simp [mul_left_comm], smul_comm]
    exact smul_le_smul_of_nonneg_left under (by positivity)
  dsimp only [Pi.smul_apply, smul_eq_mul]; split
  · grw [top ⟨y, rfl⟩, big]; push_cast; linarith
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 (mt (near y) ‹_›))

end FormsAsCovers.Summit.Total
