import Gln.GaussianModel.RankTwo.Points.Cuts.DirectionCount
import Gln.GaussianModel.RankTwo.Points.Cuts.RandomGaussPoint
import Gln.GaussianModel.RankTwo.Points.Cuts.EvaluationCode
import Gln.GaussianModel.RankTwo.Points.Rows.Algebraic
import Gln.GaussianModel.RankTwo.Points.Rows.Bezout
import Gln.GaussianModel.RankTwo.Points.Rows.SheetTransfer
import Gln.GaussianModel.RankTwo.Points.RandomPoints.TypicalPrimes
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Lift
import Gln.GaussianModel.RankTwo.Points.Grid.RandomRowsColumns

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations hiding red
open GaussianFoundations.Galois Maass Planes Lin.Sub Rows Knives ValuedField Topology
open Lattices hiding move
open Finset hiding pi
open Filter hiding pi
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W) (Y : Rules W) {k : ℕ} (h : Fin k → Equiv.Perm Site)
  (m : Member) {S T : Set Site} {b d r x C D γ δ : ℝ}

instance {I : Type} (m) (P : I → Problem) : HasLim fun i => Line.product Y h m (P i) :=
  .of_on (Set.countable_iUnion fun _ => Y.countable.image _) fun _ => on_block Y h ..

def powerKernel (z : F.Pt) : F.K.Sub Unit := F.limit.lim fun i => Line.product Y h (fun _ => m) (far (F.p i) (z i))

theorem on_powerKernel (z) : On (⋃ a, h a '' Y.sites) (F.powerKernel Y h m z) := F.limit.point.on (on_ultralimit (.of_forall fun _ => on_block ..))

instance : HasLim (F.powerKernel Y h m) := .of_on (Set.countable_iUnion fun _ => Y.countable.image _) (F.on_powerKernel Y h m)

variable {h} in
theorem samp_powerKernel_eq_pow (d : Pairwise fun a b => Disjoint (h a '' Y.sites) (h b '' Y.sites)) : sampledSystem₂ ⊤ (F.powerKernel Y h m) = sampledSystem₂ ⊤ (F.value Y · m) ^ k := by
  let B (s : Finset (Fin k)) (z : F.Pt) i := s.sup fun a => perm (h a) (Y.member (far (F.p i) (z i)) m)
  have o (s z i) : On (⋃ a ∈ s, h a '' Y.sites) (B s z i) := sup_induction (On _).bot (fun _ a _ b => (On _).sup a b) fun a n =>
    On.mono (On.image (Y.on _) (h a)) (Set.subset_biUnion_of_mem (u := (h · '' Y.sites)) n)
  have c (s : Finset (Fin k)) : (⋃ a ∈ s, h a '' Y.sites).Countable := Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => Y.countable.image _
  have o' (s z) : On _ (F.limit.lim (B s z)) := F.limit.point.on (on_ultralimit (.of_forall (o s z)))
  have i (s z) := HasLim.of_on (c s) (o s z)
  have i' (s) := HasLim.of_on (c s) (o' s)
  have : HasLim (F.value Y · m) := .of_on Y.countable fun _ => F.on_member ..
  suffices ∀ s, (sampledSystem₂ ⊤ fun z => F.limit.lim (B s z)) = sampledSystem₂ ⊤ (F.value Y · m) ^ #s from (this univ).trans (by simp)
  intro s; induction s using Finset.induction with
  | empty => simp [B, Samp.one_def]
  | insert a s n ih =>
    have apart : Disjoint (⋃ a ∈ s, h a '' Y.sites) (h a '' Y.sites) := Set.disjoint_iUnion₂_left.2 fun _ k => d (ne_of_mem_of_not_mem k n)
    rw [card_insert_of_notMem n, pow_succ, ← ih, ← sampled_perm (h a) ⊤ (F.value Y · m), Lax.map_top,
      sampled_mul_of_disjoint apart (On _).top (o' s) (On _).top fun z => On.image (X := F.value Y z m) (F.on_member ..) _, inf_top_eq]
    congr 1; funext z
    have := F.limit.lim_sup_pow apart (.of_forall (o s z)) (.of_forall fun i => On.image (X := Y.member (far (F.p i) (z i)) m) (Y.on _) (h a))
    simp only [pow_unit] at this
    rw [value, member, ← F.limit.lim_perm]; refine Eq.trans ?_ this; simp only [B, sup_insert, sup_comm, Rules.member]

theorem exists_lift_off (c : T.Countable) {X : F.K.Res.Sub Unit} (o : On Tᶜ X) : ∃ Z, HasLim Z ∧ (∀ i, On Tᶜ (Z i)) ∧ red (F.limit.lim Z) = X := by
  obtain ⟨S, i, s, e⟩ := o
  obtain ⟨Z, U, -, -, d, z, -, rfl⟩ := exists_lift_fresh (Y := ⊤) (F := X) s c (Lies S).top ⟨S, subset_rfl, s, e⟩ (by simp)
  obtain ⟨Z, l, o, rfl⟩ := F.limit.exists_lim_off c (On.mono z (Set.union_subset i d.subset_compl_left))
  exact ⟨Z, l, o, rfl⟩

theorem powerKernel_root (B : F.I → G) (e : F.I → ℕ) : F.powerKernel Y h m (fun i => ofLine (F.p i) (B i) (gaussRoot (F.p i) ^ e i)) =
    F.limit.lim fun i => Line.product Y h (fun _ => m) (Line.direction (B i) ((F.p i).leg, 1) (gaussRoot (F.p i) ^ e i)) :=
  F.limit.lim_congr <| ((F.tendsto_real.const_mul_atTop (m.pos 0)).eventually_ge_atTop (m.scale 1)).mono fun i l =>
    sup_congr rfl fun _ _ => congrArg _ ((onFar_member Y l ..).symm.trans (onFar_root ..))

variable {F Y h m}

private theorem rk_sup_of_disjoint {K : Lin} [Ranked K] {X Z : K.Sub Unit} (d : Disjoint X Z) : rk (X ⊔ Z) = rk X + rk Z := by
  simpa [d.eq_bot] using RankLattice.rk_sup_add_inf X Z

theorem line_ae {B : F.I → G} {A : F.I → G → Qbar → L.Sub Unit} {n X g} (size : ∀ᶠ i in F.𝒰, Lattices.size (B i) ≤ C)
    (fill : ∀ θ > 0, ∀ᶠ i in F.𝒰, ∀ B, Lattices.size B ≤ C → Knives.Fills Y (F.p i) (F.v i) m k D γ θ B)
    (formula : IsFormula W F.𝒰 (F.p ·) A) (tilt : TiltLe F.𝒰 (F.p ·) A (D ^ 2 / δ + D) d) (on : ∀ i B z, On S (A i B z))
    (copies : Pairwise fun a b => Disjoint (h a '' Y.sites) (h b '' Y.sites)) (c : CutChain ⊤ S (⋃ a, h a '' Y.sites) n X g)
    (r0 : 0 ≤ r) (D0 : 0 < D) (g0 : 0 < γ) (g1 : γ < 1) (d0 : 0 < δ) :
    ∀ᶠ e in F.index.ae, ∀ z : F.Pt, (z = fun i => ofLine (F.p i) (B i) (gaussRoot (F.p i) ^ e i)) → 1 - rk (F.valueOf A z) < r →
      (1 - γ) * ∑ l ∈ range n, exc (X l) (X (l + 1) ⊔ (red (F.valueOf A z) ⊔ perm (g l) (red (F.powerKernel Y h m z)))) ≤
        γ * r + (d + 9 * δ) / D + n * (γ * r / 2 ^ k) := by
  have image (l) : ⋃ a, (g l * h a) '' Y.sites = g l '' ⋃ a, h a '' Y.sites := by simp only [Set.image_iUnion, Equiv.Perm.coe_mul, Set.image_comp]
  have lift (l) : ∃ Z, HasLim Z ∧ (l < n → ∀ i, On (⋃ a, (g l * h a) '' Y.sites)ᶜ (Z i)) ∧ red (F.limit.lim Z) = X l := by
    by_cases lt : l < n
    · simpa only [lt, true_imp_iff] using F.exists_lift_off (Set.countable_iUnion fun _ => Y.countable.image _) (image l ▸ (c.sites l lt).2)
    · obtain ⟨U, -, o⟩ := exists_on (X l)
      exact (F.exists_lift_off Set.countable_empty (On.mono o (by simp))).imp fun _ k => ⟨k.1, (absurd · lt), k.2.2⟩
  choose Z _ off lim using lift
  have apart (l) (lt : l < n) := image l ▸ (c.sites l lt).1
  obtain ⟨e, e0, b, good⟩ := tilt.goodLine formula D0.le d0 C
  obtain ⟨u, thin⟩ := exists_nat_gt (max (γ * D) (γ * D / e))
  rw [max_lt_iff, div_lt_iff₀ e0] at thin
  have u0 : 0 < u := Nat.cast_pos.1 ((mul_pos g0 D0).trans thin.1)
  have := tilt.nonneg (by positivity) fun i => (F.p i).2.pos
  let t (j : ℕ) i (X Y : L.Sub Unit) := (testAt (power W (F.p i) 1) (F.v i)).exc (1 / (j + 1)) X Y
  let V l i z := Line.product Y (fun a => g l * h a) (fun _ => m) (Line.direction (B i) ((F.p i).leg, 1) z)
  have ae := index_ae F (bad := fun j i z => 1 - rk (A i (B i) z) ≤ r ∧
      γ * r + (d + 9 * δ) / D + n * (γ * r / 2 ^ k) + ∑ l ∈ range n, t j i (Z (l + 1) i) (Z l i) <
        (1 - γ) * ∑ l ∈ range n, (t j i (Z l i) (A i (B i) z ⊔ V l i z) - t j i (Z (l + 1) i) (A i (B i) z ⊔ V l i z))) (b + ⌈4 / γ⌉₊ * u) fun j => by
    filter_upwards [fill (1 / (j + 1)) (by positivity), size, good, F.eventually_lies] with i fill size good lies U spread bad
    have : HasLim (A i (B i)) := let ⟨_, c, o⟩ := formula.on; .of_on c (o i _)
    have p0 := (F.p i).2.pos
    refine (fill _ size).card_le (X := (Z · i)) (g := fun l a => g l * h a) lies (by positivity) D0 g0 g1 r0 (by positivity) u0 thin.1.le
      (fun l a b n => by simpa only [Equiv.Perm.coe_mul, Set.image_comp] using (Set.disjoint_image_iff (g l).injective).2 (copies n))
      (fun l lt => off l lt i) (fun l lt z => On.mono (on ..) (apart l lt).subset_compl_right) (fun Φ q0 high a M le => ?_) spread
      (fun z m => (bad z m).1) fun z m => (bad z m).2
    refine good p0 _ size Φ q0 a _ (by positivity) ?_ _ ?_
    · grw [high]; field_simp; linarith
    · push_cast; field_simp; linarith
  filter_upwards [ae] with e ae
  rintro _ rfl
  rw [valueOf, funext fun i => onFar_root (F.p i) (A i) (B i) (e i), powerKernel_root]; intro rank
  let ζ i := gaussRoot (F.p i) ^ e i
  have := formula.hasLim B ζ
  have low := ((F.limit.tendsto_rk (X := fun i => A i (B i) (ζ i))).const_sub 1).eventually_le_const rank
  let E l := F.limit.lim fun i => A i (B i) (ζ i) ⊔ V l i (ζ i)
  have depth (j : ℕ) : (1 - γ) * ∑ l ∈ range n, (excMod (1 / (j + 1)) (F.limit.lim (Z l)) (E l) - excMod (1 / (j + 1)) (F.limit.lim (Z (l + 1))) (E l)) ≤
      γ * r + (d + 9 * δ) / D + n * (γ * r / 2 ^ k) + ∑ l ∈ range n, excMod (1 / (j + 1)) (F.limit.lim (Z (l + 1))) (F.limit.lim (Z l)) := by
    have k (X Y : F.I → L.Sub Unit) [HasLim X] [HasLim Y] := F.limit.tendsto_excMod (X := X) (Y := Y) (Nat.one_div_pos_of_nat (n := j))
    exact le_of_tendsto_of_tendsto ((tendsto_finsetSum _ fun l _ => (k ..).sub (k ..)).const_mul _) ((tendsto_finsetSum _ fun l _ => k ..).const_add _)
      (((ae j).and low).mono fun i h => not_lt.1 fun k => h.1 ⟨h.2, k⟩)
  have k (X Y : F.K.Sub Unit) := (tendsto_excMod_zero (X := X) (Y := Y)).comp
    (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun _ => Nat.one_div_pos_of_nat (α := ℝ)⟩)
  have fibre := le_of_tendsto_of_tendsto' ((tendsto_finsetSum _ fun l _ => (k ..).sub (k ..)).const_mul _) ((tendsto_finsetSum _ fun l _ => k ..).const_add _) depth
  simp only [lim, excess_eq_zero₂.2 (c.anti (Nat.le_add_right _ 1)), sum_const_zero, add_zero] at fibre
  refine le_of_eq_of_le (congr_arg _ (sum_congr rfl fun l m' => ?_)) fibre
  have d := apart l (mem_range.1 m')
  have sup := F.limit.lim_sup_pow (Q := fun i => V l i (ζ i)) d (.of_forall fun i => on i (B i) (ζ i)) (.of_forall fun _ => on_block ..)
  have oA : On S (F.limit.lim fun i => A i (B i) (ζ i)) := F.limit.point.on (on_ultralimit (.of_forall fun _ => on ..))
  have oV : On _ (F.limit.lim fun i => V l i (ζ i)) := F.limit.point.on (on_ultralimit (.of_forall fun _ => on_block Y (g l * h ·) ..))
  simp only [pow_unit] at sup
  rw [exc_eq_exc_sup_add_of_le (c.anti l.le_succ) (red (E l)), add_sub_cancel_right, show E l = _ from sup, red.map_sup_of_indep
    (On.indep oA oV d),
    ← red.map_perm, ← F.limit.lim_perm]
  congr 5; funext i
  simp only [V, Line.product, perm_mul, Hom.map_finsetSup]; rfl

theorem Algebraic.sup_const {l} {B : F.Pt → F.K.Sub Unit} {Z} (h : F.Algebraic l B d) (apart : ∀ z, Disjoint (B z) Z) : F.Algebraic l (B · ⊔ Z) d := fun Λ p δ o => by
  obtain ⟨A, a, t, n⟩ := h Λ p (δ / 3) (by positivity)
  obtain ⟨Z, _, rfl⟩ := F.limit.exists_lim Z
  have := a.hasLim
  have e (X Z : L.Sub Unit) : (Z.comap (.snd - .fst)).relImage X = X ⊔ Z := by
    ext y; simp only [mem_relImage, Lin.Sub.mem_sup]; simp [Lin.Sub.Rel, ← eq_sub_iff_add_eq']
  generalize (Mat.snd - Mat.fst : Mat (Unit ⊕ Unit) Unit) = f at e
  refine ⟨_, a.relImage fun i => (Z i).comap f, t.relImage (fun i => (F.p i).2.pos) p.le (by linarith) _, n.mono fun z n => ?_⟩
  simp only [e]
  have le : F.valueOf A z ⊔ F.limit.lim Z ≤ F.valueOf (fun i B z => A i B z ⊔ Z i) z :=
    sup_le (F.limit.lim_mono (.of_forall fun _ => le_sup_left)) (F.limit.lim_mono (.of_forall fun _ => le_sup_right))
  have r : rk (F.valueOf (fun i B z => A i B z ⊔ Z i) z) ≤ rk (F.valueOf A z) + rk (F.limit.lim Z) :=
    le_of_tendsto_of_tendsto' (F.limit.tendsto_rk ..) ((F.limit.tendsto_rk ..).add (F.limit.tendsto_rk ..)) fun _ => rk_sup_le ..
  have sum := RankLattice.rk_sup_add_inf (B z) (F.limit.lim Z)
  rw [(apart z).eq_bot, RankLattice.rk_bot] at sum; rw [dist_eq_excess_add_excess] at n; rw [dist_eq_two_mul_excess]
  linarith [(excess_mono₃ le_rfl le).trans (excess_sup_right_le (B z) _ _), rk_le_rk_add_excess (F.valueOf A z) (B z), exc_nonneg (F.valueOf A z) (B z)]

variable (W) in
theorem exists_tight (g : 0 < γ) : ∃ C, ∀ F : Far W, F.w.prob {z | ¬∀ᶠ i in F.𝒰, Lattices.size (basis (farLine (F.p i) (z i).1)) ≤ C} ≤ γ := by
  classical
  obtain ⟨C, h⟩ := exists_edgeMean_le g
  let f (x : Lattices.Lat × Lattices.Lat) : ℝ := if altitude x.1 ≤ C then 0 else 1
  refine ⟨C, fun F => le_of_eq_of_le (congr_arg F.w (funext fun z => .symm ?_)) <| le_of_tendsto' (F.isRandomRow (fun _ => f)
    (fun _ => .ite (measurableSet_le (by fun_prop) measurable_const) measurable_const measurable_const) 1 fun _ _ => by unfold f; split <;> simp) fun i => ?_⟩
  · refine ultrafilterLimitMean_eq (tendsto_const_nhds.congr' ?_)
    by_cases k : ∀ᶠ i in F.𝒰, Lattices.size (basis (farLine (F.p i) (z i).1)) ≤ C
    · exact k.mono fun i l => (Set.indicator_of_notMem (not_not.2 k) _).trans (ite_eq_left l).symm
    · exact (Ultrafilter.eventually_not.2 k).mono fun i l => (Set.indicator_of_mem k _).trans (ite_eq_right l).symm
  · simpa [edgeMean] using h (p := F.p i) (f := f) le_rfl zero_le_one (fun _ => by unfold f; split <;> simp) fun _ l => by simp [f, l]

theorem wears_gauss {X : Samp F.K F.Pt} (tight : F.w.prob {z | ¬∀ᶠ i in F.𝒰, Lattices.size (basis (farLine (F.p i) (z i).1)) ≤ C} ≤ γ)
    (fill : ∀ θ > 0, ∀ᶠ i in F.𝒰, ∀ B, Lattices.size B ≤ C → Knives.Fills Y (F.p i) (F.v i) m k D γ θ B)
    (rank : X.HasRank F.gauss x) (degree : F.Algebraic F.gauss.ae X.kernel (b * x)) (D0 : 0 < D) (g0 : 0 < γ) (g1 : γ < 1) :
    (X.map red).SampledCutSharesBounded F.gauss ((sampledSystem₂ ⊤ (F.value Y · m) ^ k).map red) ((γ + b / D) / (1 - γ)) (γ / (1 - γ) + γ) := by
  classical
  obtain ⟨h, copies, -⟩ := exists_copies (Fin k) Set.countable_empty Y.countable Set.countable_empty (by simp)
  replace copies := copies.pairwise
  have : HasLim (F.value Y · m) := .of_on Y.countable fun _ => F.on_member ..
  have block (z) : (sampledSystem₂ ⊤ (F.value Y · m) ^ k).rank z = (2 ^ k)⁻¹ := by
    rw [Samp.rank_pow, Samp.rank_sampledSystem, excess_of_ge₂ le_top, value, rk_member, ← inv_pow]; norm_num
  have mean : F.gauss X.rank = x := by simp [rank.mean_eq]
  have x0 : 0 ≤ x := mean ▸ F.gauss.share_nonneg ..
  have b0 := degree.nonneg
  have g2 := sub_pos.2 g1
  rw [← F.samp_powerKernel_eq_pow Y m copies] at block ⊢
  refine Samp.sampledCutSharesBounded_map red (by simp) ?_
  obtain ⟨u, -, e⟩ := Samp.exists_perm ⊤ (F.powerKernel Y h m)
  simp only [e, top_inf_eq, red.map_perm, Samp.rank_mul', block, Weight.mul_const, mean]
  suffices F.gauss.CutSharesBoundedOffCountable (red X.source) (fun z => red (X.kernel z)) (fun z => red (F.powerKernel Y h m z)) ((γ + b / D) / (1 - γ) * x)
    ((γ / (1 - γ) + γ) * (x * (2 ^ k)⁻¹)) by simpa only [perm_one] using this.perm 1 u
  obtain ⟨Z, -, compl⟩ := rich_top.exists_isCompl (X := red X.source) (by simp)
  obtain ⟨Z, rfl⟩ := red_surjective Z
  have apart (z) : Disjoint (red (X.kernel z)) (red Z) := compl.1.mono_left (red.mono (X.kernel_le z))
  have apart' (z) : Disjoint (X.kernel z) Z := disjoint_iff.2 <| .symm <| eq_of_le_of_rk_le bot_le <| by
    simpa using rk_mono ((apart z) (red.mono inf_le_left) (red.mono inf_le_right))
  have sup (z) : red (X.kernel z) ⊔ red Z = red (X.kernel z ⊔ Z) := eq_of_le_of_rk_le (sup_le (red.mono le_sup_left) (red.mono le_sup_right)) <| by
    simp [rk_sup_of_disjoint (apart z), rk_sup_of_disjoint (apart' z)]
  have corank (z) : 1 - rk (X.kernel z ⊔ Z) = X.rank z := by
    have := rk_sup_of_disjoint compl.1
    rw [compl.2.eq_top] at this; simp at this; rw [rk_sup_of_disjoint (apart' z), X.rank_eq, Samp.size]; linarith
  refine .of_compl (Z := red Z) ?_ compl.1.symm fun z => red.mono (X.kernel_le z)
  simp only [sup]
  let δ (j : ℕ) : ℝ := 1 / (j + 1)
  have d0 (j) : 0 < δ j := Nat.one_div_pos_of_nat
  choose A formula tilt near using fun j => degree.sup_const apart' (D ^ 2 / δ j + D) (by have := d0 j; positivity) _ (d0 j)
  choose S cS on using fun j => (formula j).on
  obtain ⟨S', cS', on'⟩ := HasLim.exists_on fun z => red (X.kernel z ⊔ Z)
  refine ⟨S' ∪ ⋃ j, S j, ⋃ a, h a '' Y.sites, cS'.union (Set.countable_iUnion cS), Set.countable_iUnion fun _ => Y.countable.image _, fun n N g c => ?_⟩
  let c₁ (δ : ℝ) := (γ * (x + 2 * δ) + (b * x + δ + 9 * δ) / D + n * (γ * (x + 2 * δ) / 2 ^ k)) / (1 - γ) + n * δ
  let c₂ (δ : ℝ) := n * ((x + δ) * (2 ^ k)⁻¹)
  refine le_of_le_of_eq (ge_of_tendsto' ((Continuous.tendsto (f := fun δ => c₁ δ + c₂ δ * γ) (by fun_prop) 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
    fun j => ?_) (by simp only [c₁, c₂]; ring)
  have := d0 j
  have p₁ : 0 ≤ c₁ (δ j) := by positivity
  have p₂ : 0 ≤ c₂ (δ j) := by positivity
  change _ ≤ c₁ (δ j) + c₂ (δ j) * γ
  let bad : Set F.Pt := {z | ¬∀ᶠ i in F.𝒰, Lattices.size (basis (farLine (F.p i) (z i).1)) ≤ C}
  refine le_trans ?_ (show F.w.prod F.index (fun a => c₁ (δ j) + c₂ (δ j) * bad.indicator (fun _ => 1) a.1) ≤ _ by
    rw [Weight.prod_apply]; simpa [Weight.prob] using mul_le_mul_of_nonneg_left (show F.w.prob bad ≤ γ from tight) p₂)
  have ae := (near j).and ((Samp.hasRank_iff_tendsto.1 rank).eventually_lt_const (lt_add_of_pos_right x (d0 j)))
  rw [gauss, Weight.ae_map, eventually_map] at ae
  have line := Weight.eventually_prod (w := F.w) (v := F.index) (p := fun a => a.1 ∉ bad → ∀ z, z = F.gaussPt (fun i => (a.1 i).1) a.2 →
    1 - rk (F.valueOf (A j) z) < x + 2 * δ j →
      (1 - γ) * ∑ l ∈ range n, exc (N l) (N (l + 1) ⊔ (red (F.valueOf (A j) z) ⊔ perm (g l) (red (F.powerKernel Y h m z)))) ≤
        γ * (x + 2 * δ j) + (b * x + δ j + 9 * δ j) / D + n * (γ * (x + 2 * δ j) / 2 ^ k)) <|
    .of_forall fun a => eventually_imp_distrib_left.2 fun good : a ∉ bad => line_ae (B := fun i => basis (farLine (F.p i) (a i).1)) (r := x + 2 * δ j)
      (not_not.1 good) fill (formula j) (tilt j) (on j) copies
      ⟨c.le, c.anti, fun l lt => ⟨(c.sites l lt).1.mono_left fun _ h => .inr (Set.mem_iUnion.2 ⟨j, h⟩), (c.sites l lt).2⟩⟩ (by positivity) D0 g0 g1 (d0 j)
  rw [← Weight.map_sum, gauss, Weight.map_apply]
  refine Weight.mono_ae _ ?_ (by fun_prop) ((Bdd.const _).add ((Bdd.const _).mul (((Bdd.const 1).indicator bad).comp Prod.fst)))
  filter_upwards [ae, line] with a ae line
  generalize F.gaussPt _ a.2 = z at ae line ⊢
  by_cases good : a.1 ∈ bad
  · rw [Set.indicator_of_mem good, mul_one]
    refine le_add_of_nonneg_of_le p₁ ((sum_le_card_nsmul _ _ ((x + δ j) * (2 ^ k)⁻¹) fun l lt => ?_).trans (by simp [c₂]))
    have e := excess_inf_sup_pow (On _).top (On.inl (on' z)) (On _).top
      (On.mono (On.image (red.on (F.on_powerKernel Y h m z)) (g l)) (c.sites l (mem_range.1 lt)).1.subset_compl_left)
    have v := block z
    rw [pow_unit, pow_unit, inf_top_eq] at e
    grw [excess_mono₃ le_top le_sup_right, e, ← ae.2, ← corank, ← v]; simp [excess_of_ge₂ le_top]
  rw [Set.indicator_of_notMem good, mul_zero, add_zero]
  have d := (excess_le_dist₂ _ _).trans ae.1
  have d' := (excess_le_dist₂ _ _).trans ((dist_comm ..).trans_le ae.1)
  replace line := line good z rfl (by linarith [corank z, rk_le_rk_add_excess (X.kernel z ⊔ Z) (F.valueOf (A j) z)])
  simp only [c₁]; grw [← (le_div_iff₀' g2).2 line]
  rw [← card_range n, ← nsmul_eq_mul, ← sum_const, card_range, ← sum_add_distrib]
  refine sum_le_sum fun l _ => (excess_triangle₄ ..).trans (add_le_add le_rfl ?_)
  grw [excess_sup_sup, excess_self₃, zero_add, excess_sup_right_le, red.excess_spec_le, d']

end RankTwoForms.Points.Far
