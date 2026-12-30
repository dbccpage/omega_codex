import Gln.GaussianModel.RankTwo.Automorphic.Covers.CharacterExtension
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.DegreeOnePrimes
import Gln.GaussianModel.RankTwo.BaseField.RayClass.LargerCovers

noncomputable section
namespace Automorphic
open GaussianFoundations GaussianFoundations.Integers Filter Topology Metric RayClassTheory
open GaussianFoundations.Ideles (DegOne)
open Maass.Legs (Selects)
variable {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {div : Place F → L.Div} {div' : Place E → L.Div} (P : RayClassTheory.Part div N) (P' : RayClassTheory.Part div' N)

instance (d) : CompactSpace (U d) := isCompact_iff_compactSpace.1 <|
  (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary fun _ m i j => by simpa using entry_norm_bound_of_unitary m i j

theorem degOne_iff {Q : Place F → Prop} : (∀ᶠ v in degOne F, Q v) ↔ ∀ᶠ v : DegOne F in cofinite, Q v := by
  rw [degOne, ← subtype_coe_map_comap, Subtype.val_injective.comap_cofinite_eq]; rfl

theorem eventually_near (s : P.S) {ε : ℝ} (e : 0 < ε) (sub : ball 1 ε ⊆ (P.S : Set Z)) {Q : DegOne F → Prop} (h : ∀ᶠ 𝔭 in cofinite, Q 𝔭) :
    ∀ᶠ t in atTop, ∃ 𝔭 w, Q 𝔭 ∧ IsConj (P.Fr 𝔭) w ∧ dist (w.1 * Z.real (-t)) s < ε := by
  let A := Set.range fun c : P.S => c.1 * s * c.1⁻¹
  let f z := max (ε - infDist z A) 0
  have c : Continuous f := by fun_prop
  have near {z} (n : f z ≠ 0) : ∃ c : P.S, dist z (c.1 * s * c.1⁻¹) < ε :=
    Set.exists_range_iff.1 ((infDist_lt_iff (Set.range_nonempty _)).1 (by simpa [f] using n))
  have k : HasCompactSupport f := .intro (isCompact_closedBall 1 (ε + dist s.1 1)) fun z => not_imp_comm.1 fun n =>
    let ⟨c, l⟩ := near n
    (dist_triangle ..).trans (add_le_add l.le (by rw [← dist_mul_left c.1 s.1, ← dist_mul_right (c.1 * s) _ c.1⁻¹]; simp))
  have lim := P.chebotarev f c k (fun z => not_imp_comm.1 fun n => by
    obtain ⟨c, l⟩ := near n
    exact (P.S.mul_mem_cancel_right (c * s * c⁻¹)⁻¹.2).1 (sub (by
      rw [mem_ball, ← dist_mul_right _ _ (c * s * c⁻¹).1, one_mul, Subgroup.coe_inv, inv_mul_cancel_right]; exact l))) fun g m z => by
    have : (g * · * g⁻¹) '' A = A := by
      rw [← Set.range_comp]; refine .trans ?_ ((mul_left_surjective (⟨g, m⟩ : P.S)).range_comp _); simp [Function.comp_def, mul_assoc]
    have i := infDist_image (Φ := (g * · * g⁻¹)) (x := z * g) (t := A) (.of_dist_eq (by simp))
    rw [this] at i; simp only [f, ← i]; simp [mul_assoc]
  have pos := mul_pos (Nat.cast_pos.2 (Module.finrank_pos (R := ℚ) (M := F))) <|
    c.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := MeasureTheory.volume) (x := s.1) k (fun _ => le_max_right ..)
      (by simpa [f, infDist_zero_of_mem (show s.1 ∈ A from ⟨1, by simp⟩)])
  filter_upwards [lim.eventually_ne pos.ne', (eventually_cofinite.1 h).eventually_all.2 fun 𝔭 _ =>
    eventually_ge_atTop (Z.pos (P.Fr 𝔭) - Z.pos s + ε)] with t n large
  obtain ⟨𝔭, n⟩ : ∃ 𝔭, f (P.Fr 𝔭 * Z.real (-t)) ≠ 0 := by contrapose! n; simp only [n, mul_zero, tsum_zero]
  obtain ⟨c, l⟩ := near n
  refine ⟨𝔭, c⁻¹ * P.Fr 𝔭 * c, by_contra fun b => ?_, isConj_iff.2 ⟨c⁻¹, by simp⟩, ?_⟩
  · have := (abs_lt.1 ((Z.abs_pos_sub_le ..).trans_lt l)).1
    simp at this; linarith [large 𝔭 b]
  · rw [← dist_mul_left c.1, ← dist_mul_right _ _ c.1⁻¹]; convert l using 2
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, Z.real_comm (-t) c.1⁻¹, mul_inv_cancel_left]

theorem mem_of_frobenius {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] (π : P.S →* K) (c : Continuous π)
    {C : Set K} (cl : IsClosed C) (h : ∀ᶠ 𝔭 in cofinite, ∀ w, IsConj (P.Fr 𝔭) w → π w ∈ C) (s) : π s ∈ C := by
  by_contra n
  obtain ⟨A, a, B, b, sub⟩ := mem_nhds_prod_iff.1 ((by fun_prop : Continuous fun x : P.S × K => π x.1 * x.2).tendsto' (s, 1) _ (mul_one _)
    (cl.compl_mem_nhds n))
  obtain ⟨ε, e, a⟩ := Metric.mem_nhds_iff.1 a
  obtain ⟨δ, d, o⟩ := Metric.isOpen_iff.1 P.isOpen 1 P.S.one_mem
  let r (t) : P.S := ⟨Z.real t, real_mem P.isOpen t⟩
  obtain ⟨k, m, 𝔭, w, q, j, l⟩ := (((mapClusterPt_one_atTop_pow (π (r 1))).frequently b).and_eventually
    (eventually_near P s (lt_min e d) ((ball_subset_ball inf_le_right).trans o) h).natCast_atTop).exists
  have : r (-k) * r 1 ^ k = 1 := by
    have (k : ℕ) : Z.real k = Z.real 1 ^ k := by induction k <;> simp [Z.real_add, pow_succ, *]
    ext; simp [r, ← this, ← Z.real_add]
  exact @sub (w * r (-k), _) ⟨a (l.trans_le inf_le_left), m⟩ (by simpa only [← map_pow, ← map_mul, mul_assoc, this, mul_one] using q w j)

variable (F) in
def down (w : DegOne E) : DegOne F := ⟨below F w.1, (pnorm_below (F := F) w.2).symm ▸ w.2⟩

variable (tower : ∀ᶠ x in likely Θ.primes, ∀ w : DegOne E, Selects Θ.primes div' x.1 x.2 w → Selects Θ.primes div x.1 x.2 (below F w.1))
include tower

theorem likely_down : ∀ᶠ x in likely Θ.primes, ∀ w : DegOne E, Selects Θ.primes div' x.1 x.2 w → ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 →
    ∃ c : P.S, (c * P.Fr (down F w) * c⁻¹).1 = u := by
  filter_upwards [tower, P.period, period_unique N P.lie] with x t h unique w s u per pos
  obtain ⟨y, j, per'⟩ := h (down F w) (t w s)
  obtain ⟨c, rfl⟩ := isConj_iff.1 j
  exact ⟨c, unique _ per' _ per (by simp [pos, P.pos_Fr, RayClassTheory.pnorm_eq (𝔭 := down F w) (t w s).mem])⟩

theorem part_le : P'.S ≤ P.S := P'.le_of_most P.isOpen <|
  ((likely_down P tower).filter_mono most_le_likely).mono fun _ h w s u a b => let ⟨_, e⟩ := h w s u a b; e ▸ Subtype.prop _

theorem conj_down : ∀ᶠ w in cofinite, ∃ c : P.S, (c * P.Fr (down F w) * c⁻¹).1 = P'.Fr w := by
  refine RayClassTheory.eventually_degOne.1 ((P'.factors.exists_selects ((likely_down P tower).and P'.period)).mono fun p h w e => ?_)
  obtain ⟨v, -, s, a, b⟩ := h _ (Maass.Legs.mem_primesAbove_of_eq e) ∅ (by simp)
  obtain ⟨y, j, per⟩ := b w s
  obtain ⟨c, rfl⟩ := isConj_iff.1 j
  obtain ⟨d, k⟩ := a w s _ per (by simp [P'.pos_Fr, e])
  exact ⟨⟨c.1⁻¹, part_le P P' tower c⁻¹.2⟩ * d, by simpa [mul_assoc] using congr(c.1⁻¹ * $k * c.1)⟩

theorem conj_frobenius [IsGalois F E] {Q : DegOne E → Prop} (q : ∀ᶠ w in cofinite, Q w) :
    P'.S.relIndex P.S = Module.finrank F E ∧ ∀ᶠ w in cofinite, ∀ u, IsConj (P'.Fr w) u → ∀ g ∈ P.S,
      ∃ w' y, Q w' ∧ below F w'.1 = below F w.1 ∧ IsConj (P'.Fr w') y ∧ g * u * g⁻¹ = y := by
  have index : P'.S.relIndex P.S = Module.finrank F E := Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := ℚ) (M := F)) <| by
    rw [mul_comm (Module.finrank F E), Module.finrank_mul_finrank, ← P.index, ← P'.index, Subgroup.relIndex_mul_index (part_le P P' tower)]
  refine ⟨index, RayClassTheory.eventually_degOne.1 ?_⟩
  filter_upwards [RayClassTheory.eventually_degOne.2 ((conj_down P P' tower).and (q.and (P'.eq_of_isConj.and
    (degOne_iff.1 ((tendsto_below F E).eventually ((card_above F E).filter_mono degOne_le))))))] with p h w e u j g m
  have norm (x : above E (below F w.1)) : pnorm x.1 = p := (mem_above.1 x.2).2.trans ((pnorm_below F w.2).trans e)
  let up (x : above E (below F w.1)) : DegOne E := ⟨x, (norm x).symm ▸ p.2⟩
  have same (x) : down F (up x) = down F w := Subtype.ext (mem_above.1 x.2).1
  choose c k using fun x => (h (up x) (norm x)).1
  simp only [same] at k
  have key (x) (d : P.S) (r : (↑(c x)⁻¹ : P.S ⧸ P'.S.subgroupOf P.S) = ↑d⁻¹) : ∃ y, IsConj (P'.Fr (up x)) y ∧ (d * P.Fr (down F w) * d⁻¹).1 = y :=
    ⟨_, isConj_iff.2 ⟨⟨(d⁻¹⁻¹ * (c x)⁻¹).1, (QuotientGroup.eq (s := P'.S.subgroupOf P.S)).1 r.symm⟩, rfl⟩, by simp [← k, mul_assoc]⟩
  have : (P'.S.subgroupOf P.S).FiniteIndex := ⟨index.trans_ne Module.finrank_pos.ne'⟩
  have onto := (Function.Injective.bijective_of_nat_card_le (f := fun x => (↑(c x)⁻¹ : P.S ⧸ P'.S.subgroupOf P.S)) (fun x x' r => by
    obtain ⟨y, j, e⟩ := key x _ r
    obtain rfl := Subtype.ext ((k x').symm.trans e)
    exact Subtype.ext congr($((h (up x) (norm x)).2.2.1 _ j).1)) (by
    rw [Nat.card_eq_finsetCard, (h w e).2.2.2.resolve_left (Finset.card_ne_zero_of_mem (mem_above.2 ⟨rfl, (pnorm_below F w.2).symm⟩))]
    exact index.le)).2
  obtain ⟨d, f⟩ := (h w e).1
  obtain ⟨b, rfl⟩ := isConj_iff.1 j
  obtain ⟨x, r⟩ := onto ↑(⟨g, m⟩ * ⟨b, part_le P P' tower b.2⟩ * d)⁻¹
  obtain ⟨y, j, e⟩ := key x _ r
  exact ⟨up x, y, (h (up x) (norm x)).2.1, (mem_above.1 x.2).1, j, by simp [← e, ← f, mul_assoc]⟩

theorem exists_extension [IsGalois F E] (p : (Module.finrank F E).Prime) {f : P'.S → ℂ} {t : Place F → ℂ} (h : IsChar 2 f)
    (e : ∀ᶠ w in cofinite, f (P'.Fr w) = t (below F w.1)) : ∃ f' : P.S → ℂ, IsChar 2 f' ∧ ∀ᶠ w : DegOne E in cofinite, f' (P.Fr (down F w)) = t (below F w.1) := by
  obtain ⟨index, fr⟩ := conj_frobenius P P' tower e
  have mem (g : P.S) (s : P'.S) : g.1 * s * g.1⁻¹ ∈ P'.S := by
    have := finiteIndex P'.isOpen
    have := QuotientGroup.discreteTopology (P'.S.normalCore.isOpen_of_isClosed_of_finiteIndex
      (P'.S.normalCore_isClosed (P'.S.isClosed_of_isOpen P'.isOpen)))
    refine (Subgroup.comap_map_eq_self (f := QuotientGroup.mk' P'.S.normalCore) (by simpa using P'.S.normalCore_le)).le <|
      mem_of_frobenius P' ((QuotientGroup.mk' P'.S.normalCore).comp ((MulAut.conj g.1).toMonoidHom.comp P'.S.subtype))
        (QuotientGroup.continuous_mk.comp (by fun_prop : Continuous fun s : P'.S => g.1 * s * g.1⁻¹))
        (isClosed_discrete (QuotientGroup.mk '' (P'.S : Set Z))) (fr.mono fun w h u j => ?_) s
    obtain ⟨_, y, -, -, -, e⟩ := h u j g g.2
    exact ⟨y, y.2, congrArg _ e.symm⟩
  have : (P'.S.subgroupOf P.S).Normal := ⟨fun s m g => mem g ⟨s, m⟩⟩
  obtain ⟨f', k, ext⟩ := (h.comp (H := P'.S.subgroupOf P.S) (.mk' (fun s => ⟨s, s.2⟩) fun _ _ => rfl)
    (continuous_subtype_val.subtype_val.subtype_mk _)).extend (P'.isOpen.preimage continuous_subtype_val) (index ▸ p : (P'.S.relIndex P.S).Prime) fun g s => by
      obtain ⟨ρ, c, tr⟩ := isChar_iff.1 h
      let a : P'.S →* P'.S := .mk' (fun s => ⟨_, mem g s⟩) fun _ _ => by simp
      refine (tr _).symm.trans (.trans (mem_of_frobenius P' ((ρ.comp a).prod ρ) (.prodMk (c.comp (.subtype_mk (by fun_prop) _)) c)
        (isClosed_eq continuous_fst.subtype_val.matrix_trace continuous_snd.subtype_val.matrix_trace) ?_ ⟨s, s.2⟩) (tr _))
      filter_upwards [fr, e] with w fr e u j
      obtain ⟨w', y, e', same, j', k⟩ := fr u j g g.2
      show (ρ (a u)).1.trace = (ρ u).1.trace
      rw [tr, tr, show a u = y from Subtype.ext k, ← h.eq_of_isConj j, ← h.eq_of_isConj j', e, e', same]
  refine ⟨f', k, ?_⟩
  filter_upwards [conj_down P P' tower, e] with w ⟨c, j⟩ e
  rw [← k.map_conj _ c, ← e, show c * P.Fr (down F w) * c⁻¹ = ⟨_, part_le P P' tower (P'.Fr w).2⟩ from Subtype.ext j]
  exact ext ⟨⟨_, _⟩, (P'.Fr w).2⟩

end Automorphic
