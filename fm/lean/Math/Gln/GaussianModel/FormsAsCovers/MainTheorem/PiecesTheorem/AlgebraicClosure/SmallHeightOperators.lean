import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.Sections
import Gln.GaussianModel.FormsAsCovers.Cover.Model.HeightBoundCost
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Fraction.Hulls
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.GeneralSection
import Gln.GaussianModel.AllRanks.ModeratePlaces.OperatorSizes
import Gln.GaussianModel.AllRanks.Variety.CommonDenominators

noncomputable section

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass QuaternionForms Grand Grand.Count Grand.Variety FormsAsCovers.Powers Filter Topology
open Grand.Volume (Exact Rep sp tail)
open RankTwoForms.Slopes (exists_small)
open Grand.Place (operatorSizeLe_of_rep operatorSizeLe_range mem_combs)
open Submodule (span)
open scoped Pointwise Grand.Volume

section

variable {K R : Type} [OpField K] [OpField R] [Consts K R] {U W : Finset R} {n ε : ℝ} {x : R}

theorem excess_le_of_tails (sub : W ⊆ U) (n0 : 0 < n) (fair : 1 - ε ≤ tail K n W) (few : tail K (2 * n) U < 1 / 2 + ε) : excess K n (U : Set R) W ≤ 3 * ε := by
  obtain ⟨y, r, r0, le, lt⟩ := exists_of_excess_lt few
  rw [Submodule.span_empty, bot_sup_eq, ← sup_of_le_right (Submodule.span_mono (R := Kᵐᵒᵖ) (Finset.coe_subset.2 sub)), Rk.sup_left] at le
  obtain ⟨b, a⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top le)
  replace le := ENNReal.toReal_add b a ▸ ENNReal.toReal_le_of_le_ofReal (by positivity) le
  have bound {S T : Set R} {Y} (e : span Kᵐᵒᵖ T ⊔ ideal K y = Y) (f : Rk (span Kᵐᵒᵖ S) Y ≠ ⊤) : n * excess K n S T ≤ (Rk (span Kᵐᵒᵖ S) Y).toReal + n * ‖y‖ := by
    grw [excess_le (y := y) (r := (Rk (span Kᵐᵒᵖ S) Y).toReal / n) (by positivity) (by rw [mul_div_cancel₀ _ n0.ne', e, ENNReal.ofReal_toReal f]),
      mul_add, mul_div_cancel₀ _ n0.ne']
  refine le_of_mul_le_mul_left ?_ n0
  linear_combination bound (T := W) rfl a + bound (T := ∅) (by simp) b + le + 2 * n * lt.le + n * (show 1 - ε ≤ excess K n (W : Set R) ∅ from fair : _ ≤ _)

theorem exists_ratio [Serves K R] (sep : Volume.Sep {1, x} W) (n0 : 0 < n) (p : 0 < ε) (fair : 1 - ε ≤ tail K n W) (few : tail K (2 * n) ({1, x} * W) < 1 / 2 + ε)
    {m : ℕ} (m0 : 0 < m) : ∃ a ∈ sp K W, ∃ b ∈ sp K W, x ⫫ b ∧ 1 - (4 * m + 1) * ε ≤ ‖b‖ ∧ ‖x * b - a‖ ≤ 4 * ε + (m : ℝ)⁻¹ := by
  have le := excess_le_of_tails (Finset.subset_mul_right _ (by simp)) n0 fair few
  rw [Finset.coe_mul] at le
  obtain ⟨b, mem, big, g, w, small, fix, h⟩ := exists_denominator (K := K) (Finset.finite_toSet _) W.finite_toSet W.finite_toSet
    (by rw [Set.union_self]; exact sep) n0 (θ := 4 * ε) (le.trans_lt (by linarith)) m0
  obtain ⟨a, mem', _, ⟨c, rfl⟩, e⟩ := Submodule.mem_sup.1 (h x (by simp)).2
  have back {a} (m : a ∈ sp K W) : g⁻¹ • a ∈ sp K W := Submodule.span_mono (by rintro _ ⟨s, m, rfl⟩; simpa [inv_smul_eq_iff.2 (fix s (.inl m)).symm] using m) <|
    map_mem_span (MulSemiringAction.toRingHom _ K g⁻¹) (DistribSMul.toAddMonoidHom R g⁻¹) (by simp) m
  refine ⟨_, back mem', _, back mem, by simpa using (h x (by simp)).1.smul g⁻¹, by rw [rank_smul]; linarith [show 1 - ε ≤ excess K n (W : Set R) ∅ from fair], ?_⟩
  rw [← rank_smul g, smul_sub, smul_mul', smul_inv_smul, smul_inv_smul, ← e, add_sub_cancel_left]
  exact (rank_mul_le_left ..).trans small

end

variable {L Ω : Lin} [World L] [Arith L] [Tensor Ω] [Complete Ω] {ι : Type} [Finite ι] {F : CoverField L} [IsCover F] {T γ ε : ℝ}

namespace Surface

variable (S : Surface Ω F)

def height (b : Bool) : Height S.k ⊤ := ⟨_, (S.curve b).height.emb, le_top, fun x => (S.curve b).height.neutral (S.le_curve b x)⟩

variable [Products Ω] [Exact S.k]

omit [IsCover F] [Products Ω] [Exact S.k] in
theorem const {A : F.Sq.Sub ι} : F.sqConsts A → S.k (S.σ A) := by rintro ⟨C, -, rfl⟩; exact S.generic.const C

theorem tilt_span_le (b) (T0 : 0 < T) (g : 0 < γ) (g1 : γ < 1) {X V a} (small : F.sqSizes.tilt X T ≤ γ ^ 2 * T) (r : Rep F.sqConsts X V) (one : 1 ∈ V)
    (m : a ∈ span (Op S.k.lin)ᵐᵒᵖ (OpHom.ofFEmb S.σ '' V)) : tiltHt T ((S.height b).emb a.graph) ≤ 28 * γ * T := by
  replace small := (forall_sqSizes F (p := fun h => h.tilt X T ≤ γ ^ 2 * T)).1
    (fun h m => (Finset.single_le_sum (fun h _ => h.tilt_nonneg X T0.le) m).trans small) b
  obtain ⟨z, p, ne, real, rest⟩ := r
  have r : Rep F.sqConsts (sys ⊤ z.ker) V := ⟨z, p, ne, Volume.realises_ker _ z, rest⟩
  have pos := (Sys.over_sys.1 (r.over one)).2.2
  rw [← Lower.sys_tiltedCostHeight _ T0.le rfl, FormsAsCovers.Cover.Model.cost_sys_eq_of_realises real, Lower.sys_tiltedCostHeight _ T0.le] at small
  have le := (operatorSizeLe_of_rep (rep_emb S.const r) (Finset.mem_image.2 ⟨1, one, map_one _⟩) (Lower.tiltedCostHeight (S.height b) T rfl)).graph
    (Finset.mem_image.2 ⟨1, one, map_one _⟩) (mem_combs (x := a) (by rwa [sp, Finset.coe_image]))
  rw [← Lower.sys_tiltedCostHeight _ T0.le rfl] at small
  simp only [sysMap_sys, Lower.Cost.sys_sys, ← Hom.map_inf, top_inf_eq, Emb.excess_hom_eq, Lower.tiltedCostHeight_toFun, abs_of_pos T0] at le small
  rw [RankTwoForms.Slopes.excess_top_unit] at pos le small
  exact le.trans ((div_le_iff₀ pos).2 (((S.curve b).tiltHt_eq T0 _).trans_le (S.tilt_le b T0 g g1 (sub_pos.1 pos) ((div_le_iff₀ pos).1 small))))

omit [IsCover F] in
theorem exists_pair (x : Op Ω) : ∃ Y, Rep S.k (sys ⊤ Y) {1, x} ∧ ∀ h : Lower.Cost S.k, h.sys (sys ⊤ Y) ≤ h x.graph := by
  obtain ⟨z, r, -⟩ := Blur.Long.exists_row (k := S.k) (S := {1, x}) (by simp)
  refine ⟨_, r, fun h => ?_⟩
  rw [FormsAsCovers.Cover.Model.cost_sys_eq_rels_of_rep r (by simp)]
  convert (operatorSizeLe_range h (Sum.elim (fun _ : Unit => x) fun _ : Unit => -1)).combs (g := fun s : ({1, x} : Finset _) => s.1) ?_ using 2
  · exact congrArg _ (funext fun s => Lin.Map.graph_injective (by simp))
  · ext; simp [Lin.Sub.mem_iff_rel, unit_fun_eq, add_neg_eq_zero]
  · rintro ⟨s, m⟩
    obtain rfl | rfl : s = 1 ∨ s = x := by simpa using m
    · exact ⟨Unit, inferInstance, -1, -1, fun _ => ⟨⟨.inr (), rfl⟩, (Volume.const_iff _).2 ⟨-1, by simp⟩⟩, by simp⟩
    · exact ⟨Unit, inferInstance, fun _ => s, 1, fun _ => ⟨⟨.inl (), rfl⟩, (Volume.const_iff _).2 ⟨1, by simp⟩⟩, by simp⟩

end Surface

variable (F) in
theorem eventually_isRatio (p : 0 < ε) : ∃ δ > 0, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] (S : Surface Ω F) [Exact S.k] {T} (x : Op Ω), 0 < T →
    (∀ b, tiltHt T ((S.height b).emb x.graph) ≤ δ * T) → IsFraction S.k S.σ (8 * T) ε x := by
  obtain ⟨m, m0, inv⟩ := ((eventually_gt_atTop 0).and ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const (half_pos p))).exists
  obtain ⟨η, η0, (η1 : η ≤ _), (tiny : η ≤ _), tiny'⟩ := exists_small <| (RankTwoForms.Slopes.small (ε := 1 / 16) id).and <| (RankTwoForms.Slopes.small (ε := ε / 128) id).and
    (RankTwoForms.Slopes.small (ε := ε) fun η => (4 * m + 1) * (16 * η))
  refine ⟨η ^ 2, by positivity, fun S _ T x T0 small U count => ?_⟩
  obtain ⟨Y, r, cheap⟩ := S.exists_pair x
  have ρ := (Sys.over_sys.1 (r.over (x := 1) (by simp))).2.2
  rw [RankTwoForms.Slopes.excess_top_unit] at ρ
  obtain ⟨K, n, -, ⟨stock, size⟩, f⟩ := S.exists_fits T0 η0 η1 (sub_pos.1 ρ) (fun b => by
    have le := cheap (Lower.tiltedCostHeight (S.height b) T rfl)
    simp only [Lower.Cost.sys_sys, top_inf_eq, Lower.tiltedCostHeight_toFun, abs_of_pos T0, RankTwoForms.Slopes.excess_top_unit] at le
    exact ((S.curve b).tiltHt_eq T0 Y).ge.trans (((div_le_iff₀ ρ).1 (le.trans (small b))).trans_eq (by ring))) Set.countable_empty
  obtain ⟨Q, V, stock, q, rep, one, sep⟩ : ∃ Q V, IsInCountableFamilyOrbit F V ∧ Sys.Over Q F.sqConsts F.sqConsts ∧ Rep F.sqConsts (sys ⊤ K * Q) V ∧ 1 ∈ V ∧
      Volume.Sep {1, x} (V.image (OpHom.ofFEmb S.σ)) := by
    obtain ⟨V, stock, Q, q, rep, one⟩ := exists_stock stock size.size.over
    obtain ⟨g, sep⟩ := Volume.exists_sep (V.image (OpHom.ofFEmb S.σ)) {1, x}
    exact ⟨Q, _, stock.copy g, q, rep.copy g, Finset.mem_smul_finset.2 ⟨1, one, smul_one g⟩, by rw [Finset.image_smul_comm _ _ _ (map_smul _ g)]; exact sep.symm⟩
  have one' : 1 ∈ V.image (OpHom.ofFEmb S.σ) := Finset.mem_image.2 ⟨1, one, map_one _⟩
  have row : Fraction.Row S.k (sys ⊤ (S.σ K)) (V.image (OpHom.ofFEmb S.σ)) :=
    ⟨by simpa using f.lt, _, const_emb S.const q, by simpa using rep_emb S.const rep⟩
  have n0 := f.pos; have r0 := sub_pos.2 f.lt
  have fair := row.tail_eq n0
  have few := ((Fraction.Row.of_rep r (by simp)).mul row sep).tail_eq (mul_pos two_pos n0)
  obtain ⟨R, o, o'⟩ := f.indep
  rw [Volume.tail_one one', one_mul, Sys.hull_sys, RankTwoForms.Slopes.excess_top_unit, eq_div_iff r0.ne'] at fair
  rw [Volume.tail_one (Finset.subset_mul_right _ (by simp) one'), one_mul, sys_mul (Class.top _) o (Class.top _) o', inf_idem, Sys.hull_sys,
    RankTwoForms.Slopes.excess_top_unit, f.indep.rk_sup, sub_sub_cancel, eq_div_iff (mul_pos ρ r0).ne'] at few
  obtain ⟨a, ma, b, mb, apart, big, near⟩ := exists_ratio (K := Op S.k.lin) (ε := 16 * η) sep n0 (by positivity)
    (le_of_mul_le_mul_right (by linear_combination f.fair - fair) (mul_pos n0 r0))
    (lt_of_le_of_lt (b := 1 / 2 + 8 * η) (le_of_mul_le_mul_right (by linear_combination (f.few + few) / 2) (mul_pos n0 (mul_pos ρ r0))) (by linarith)) m0
  rw [sp, Finset.coe_image] at ma mb
  have zero : Sized F Q 0 := fun _ k => have q := const_emb k.const q; ⟨q.mono le_rfl le_top, fun z => (Finset.sum_eq_zero fun h _ => by
    rw [Height.tilt, tiltHt_neutral z (h.neutral (Class.inf _ q.source q.kernel)), zero_div]).le⟩
  replace size := (size.mul zero).mono (add_zero _).le
  have span : Spanned S.k S.σ (8 * T) ![a, b] := ⟨_, V, ⟨stock, size⟩, size.size, rep, one, Fin.forall_fin_two.2 ⟨ma, mb⟩⟩
  obtain ⟨A, B, cA, cB, d, oA, oB⟩ := (Op.apart_iff.1 apart).exists_countable
  obtain ⟨g, fix, far⟩ := GaussianFoundations.exists_copy cA cB count d
  refine ⟨g • a, g • b, span.copy g (Fin.forall_fin_two.2 ⟨⟨0, rfl⟩, 1, rfl⟩), ((Op.lies_iff.2 oB).image g).mono far.subset_compl_left,
    by rw [rank_smul]; linarith, ?_⟩
  rw [← (Op.lies_iff.2 oA).fixed fix, ← smul_mul', ← smul_sub, rank_smul]; linarith

end FormsAsCovers.Summit.Closed
