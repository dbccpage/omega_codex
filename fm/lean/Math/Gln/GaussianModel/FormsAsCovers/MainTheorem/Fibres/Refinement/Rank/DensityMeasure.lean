import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Rank.LengthComparison

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand Grand.Variety Filter Topology Products Products.Rough Prime.Yoneda
open Grand.Limit (Divisors IsConvex)
open Model.Over (Flat)
open FormsAsCovers.Summit.Prime (many)
open Transport (IsAmple)

variable {P F Ω C ι : Type} [OpField F] [OpField Ω] [OpField C] [Divisors P] {d : ℕ} [NeZero d] {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {J : Site ↪ Site}
  {b h o Φ z z' : Deg H} {a e r ε η : ℝ} {q : ℕ} {E : 𝕐.Sheaf H} {L : Flat fun _ => E.M} [Consts 𝕐.C F] [Serves 𝕐.C F] {S : Exchange 𝕐.C F} {T : NearSectionPair H S} {φ : F →ₒ Ω}
  {W : Plane S φ T.reserved} {B : Prime.Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {k : Deg H → ℕ} {R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)} {j : C →+* Up W.E}
  {𝒰 : Ultrafilter ι} {m p : ι → ℝ} {τ : ι → Transport.Test H} {y : Fin (d + 1) → Subring.center 𝕐.Ring}

variable (d) in
abbrev longCount : ℕ := Generic.reach d + 1 + bareCount d

variable (d q) in
def measureCount : ℕ := q + Generic.reach d + slantCount d (longCount d) + (d + 1)

variable (d) in
def nearCostConst₂ : ℝ := bracketCostConstant d * (3 * Generic.reach d ^ 2 + 1)

variable (d) in
def densityValueCostConstant : ℝ := 1 + 4 * longTwistFlawConstantCost d (longCount d) * (1 + 6 * 2 ^ (d + 1))

variable (d) in
def densityMeasureCostConstant : ℝ := 150 * nearCostConst₂ d + 2 * bracketCostConstant d * densityValueCostConstant d

theorem bracketCostConstant_nonneg : 0 ≤ bracketCostConstant d := by unfold bracketCostConstant; positivity

theorem ex_sups {M : Type} [AddCommGroup M] [Module Fᵐᵒᵖ M] [Finite' F M] (K U V : Submodule Fᵐᵒᵖ M) : ex V U + ex (K ⊔ V) (K ⊔ U) - 2 * ex V (K ⊔ U) ≤ ex K U := by
  have := dim_submodule_mono (sup_le_sup_left (le_sup_right (a := K) (b := U)) V)
  rw [ex_eq' V, ex_eq' V, ex_eq' K, ex_eq' (K ⊔ V), show K ⊔ V ⊔ (K ⊔ U) = V ⊔ (K ⊔ U) by order]; linarith

theorem eventually_torsion (ray : IsRay 𝒰 m p) (fit : IsFit L T) (legs : AreLegs z z' T) (ch : IsConvex h.1) (c : IsConvex b.1) {u v : ι → ℕ} (whole : ∀ i, m i + p i = u i ∧ m i = v i) (pos : 0 < η)
    {t : ℕ} (one : 0 < t) : ∀ᶠ i in 𝒰, ray.weight i * dm ((torsion J L T).1 (t • long h 0 z z' m p i + b)) ≤ η := by
  obtain ⟨⟨x, w⟩, k⟩ := eventually_atTop.1 ((fit.null (a := t • h + b) (Divisors.add_mem (many ch t) c)).eventually_le_const (by positivity : 0 < η / (2 * t ^ 2)))
  refine (ray.eventually (q := fun m p => (x : ℝ) ⊔ w ≤ m ∧ m ≤ p) ((eventually_ge_atTop _).mono fun m l => (eventually_ge_atTop m).mono fun _ => .intro l)).mono fun i ⟨big, le⟩ => ?_
  obtain ⟨⟨_, _, same⟩, ⟨e₁, e₂⟩, m0, p0⟩ := And.intro (legs (t * u i) (t * v i)) (And.intro (whole i) (ray.pos i))
  specialize k (t * u i, t * v i) ⟨le_mul_of_one_le_of_le one (Nat.cast_le.1 ((le_of_max_le_left big).trans (by linarith))), le_mul_of_one_le_of_le one (Nat.cast_le.1 ((le_of_max_le_right big).trans e₂.le))⟩
  dsimp only at k
  rw [Nat.cast_mul, Nat.cast_mul, ← e₁, ← e₂, div_le_iff₀ (by positivity)] at k
  refine ray.le_iff.2 (le_of_eq_of_le (dim_eq_of_unit_twist (b := t • h + b + T.deg (Prime.Yoneda.whole (t * u i, t * v i))) _ (same.trans (by ext; simp [twists, whole_apply, ← e₁, ← e₂]; ring))) (k.trans ?_))
  nth_grw 1 [le]; exact le_of_eq (by field_simp; ring)

variable (h Φ z z' e W R j y) in
structure IsAdmissibleSetting : Prop where
  holds : Sites.Holds W R j
  pencils : W.HasPencils
  rows : ∀ b : Deg H, IsConvex b.1 → T.Ample L (b + o)
  start : IsConvex o.1
  fit : IsFit L T
  slant : Slant 𝕏 Φ.1 z.1 z'.1 e
  small : e ≤ 2
  legs : AreLegs z z' T
  pole : ∃ k : ℕ, ∃ s ∈ 𝕐.all.sec (twists Φ z z' (-1, k, k)), IsUnit s
  ample : IsAmple (𝕐.all.rich H) h
  low : ∀ v, ∀ t > 0, 𝕐.all.sec ↑(T.deg v - t • h) = ⊥
  divides : Lat.Divides 𝕐 y h (d • h.1)

namespace IsAdmissibleSetting
variable (bed : IsAdmissibleSetting h Φ z z' e W R j y) (ray : IsRay 𝒰 m p)

local notation "𝐧" => measureCount d q

include bed in
theorem round : IsConvex h.1 := bed.ample.nef

include bed ray in
theorem isAmple (i) : IsAmple (𝕐.all.rich H) (long h Φ z z' m p i) :=
  bed.ample.add (bed.slant.isConvex ⟨(ray.pos i).1.le, (add_pos (ray.pos i).1 (ray.pos i).2).le, (ray.pos i).1.le⟩)

def gap (Y X : Sites.Sub W R j) (t : ℕ) : ℝ := xs (Y.row (many bed.round t)) (X.row (many bed.round t))

variable (h o Φ z z' q τ) in
def _root_.FormsAsCovers.Summit.Fibres.Finer.FibreRefinement.IsTestValue (Y X : GradedSubmodules (moved (J.trans T.free) L)) (v : ℤˣ → ℝ) (η δ : ℝ) : Prop := ∀ ⦃ω⦄, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∀ᶠ i in 𝒰,
  ∀ Q : Strong.Rounded 𝕐 (long h Φ z z' m p i) η ω, Mirrors Q (ray.weight i) (part Y) (part X) (q • h + o) → ∀ s : ℤˣ, |v s - (s : ℤ) * τ i Q.chi| ≤ δ

section
variable {σ} {X Y X' Y' : Sites.Sub W R j} {U V U' V' : GradedSubmodules (moved (J.trans T.free) L)}
  (rank : AreBrackets (hasRows_moved (J.trans T.free) L) (q • h + o) 𝒰 (bed.isAmple ray) ray.weight (part (torsion J L T)) τ (longCount d) (a * bracketCostConstant d) σ)
  (x : Shows ε (measureCount d q) U X bed.round) (w : Shows ε (measureCount d q) V Y bed.round) (low : torsion J L T ≤ U) (pos : 0 < ε)
include rank x w low pos

theorem near (x' : Shows ε 𝐧 U' X' bed.round) (w' : Shows ε 𝐧 V' Y' bed.round) (u : U ≤ U') (v : V ≤ V') (η0 : 0 ≤ η)
    (le : ∀ t ∈ Finset.Icc 1 𝐧, bed.gap Y X t + bed.gap Y' X' t - 2 * bed.gap Y X' t ≤ η) (s) : |σ s (part V) (part U) - σ s (part V') (part U')| ≤ a * nearCostConst₂ d * (η + 24 * ε) := by
  refine (rank.near s (X := part U) (Y := part V) (X' := part U') (Y' := part V') (η := (3 * Generic.reach d ^ 2 + 1) * (η + 24 * ε)) low u v (by positivity)
    ((Finset.Icc _ _).eventually_all.2 fun t l => ?_)).trans_eq (by rw [nearCostConst₂]; ring)
  rw [Finset.mem_Icc] at l
  have mem : q + t ∈ Finset.Icc 1 𝐧 := by rw [Finset.mem_Icc, measureCount]; omega
  have eq : (q + t) • h + o = q • h + o + t • h := by rw [add_nsmul, add_right_comm]
  have key {X Y : Sites.Sub W R j} {U V : GradedSubmodules (moved (J.trans T.free) L)} (x : Shows ε 𝐧 U X bed.round) (w : Shows ε 𝐧 V Y bed.round) (low : torsion J L T ≤ U) : ∃ r, |r - bed.gap Y X (q + t)| ≤ 6 * ε ∧
      Tendsto (fun i => ray.weight i * ex (V.1 (t • long h Φ z z' m p i + (q • h + o))) (U.1 _)) 𝒰 (𝓝 (r * (t ^ 2 * (1 + e)))) := by
    choose r rate using fun V : GradedSubmodules (moved (J.trans T.free) L) => exists_hasRate V bed.pencils bed.rows N.order (many bed.round (q + t))
    refine ⟨_, ?_, tendsto_gap ray bed.fit bed.slant bed.legs (K := torsion J L T) (fun _ _ => rfl) bed.pole (eq ▸ rate (V ⊔ U)) (eq ▸ rate U) low
      (eq ▸ Divisors.add_mem (many bed.round _) bed.start)⟩
    have h₁ := (rate (V ⊔ U)).abs_le bed.holds bed.pencils bed.rows (many bed.round _) (family_sup (V := V) (V' := U) ▸ (w _ mem).sup (x _ mem))
    have h₂ := (rate U).abs_le bed.holds bed.pencils bed.rows (many bed.round _) (x _ mem)
    grw [gap, relLength_eq_mass_sup_sub, sub_sub_sub_comm, abs_sub, h₁, h₂]; linarith only
  obtain ⟨⟨r₁, a₁, t₁⟩, ⟨r₂, a₂, t₂⟩, r₃, a₃, t₃⟩ := And.intro (key x w low) (And.intro (key x' w' (low.trans u)) (key x' w (low.trans u)))
  simp only [gauge_ex]
  refine ((t₁.add t₂).sub (t₃.const_mul 2)).eventually_le_const ?_
  have := bed.slant.nonneg
  refine lt_of_le_of_lt (b := (η + 24 * ε) * (Generic.reach d ^ 2 * (1 + 2))) ?_ (by linarith only [pos, η0])
  grw [← mul_assoc 2, ← add_mul, ← sub_mul, show r₁ + r₂ - 2 * r₃ ≤ η + 24 * ε by linarith only [le _ mem, le_of_abs_le a₁, le_of_abs_le a₂, neg_le_of_abs_le a₃], bed.small, l.2]

theorem value (le : U ≤ V) (one : 1 ≤ q) (flaws : ∀ t ∈ Finset.Icc 1 𝐧, X.scalarKoszulHomology bed.round y t ≤ ε ∧ Y.scalarKoszulHomology bed.round y t ≤ ε) :
    |σ 1 (part V) (part U) + σ (-1) (part V) (part U)| ≤ a * bracketCostConstant d * (densityValueCostConstant d * ε) ∧
      ∀ U₀ ≤ U, ∀ V₀ ≤ V, (∀ᶠ i in 𝒰, ∀ t ∈ Finset.Icc 1 (Generic.reach d), letI gap (V U : GradedSubmodules (moved (J.trans T.free) L)) := ray.weight i * ex (V.1 (t • long h Φ z z' m p i + (q • h + o))) (U.1 _)
        gap V₀ U₀ + gap V U - 2 * gap V₀ U ≤ ε) → IsTestValue h o Φ z z' q τ ray V₀ U₀ (σ · (part V) (part U)) ε (a * bracketCostConstant d * (densityValueCostConstant d * ε)) := by
  have := longTwistFlawConstantCost_pos (d := d) (longCount d)
  have more : ε ≤ densityValueCostConstant d * ε := le_mul_of_one_le_left pos.le (le_add_of_nonneg_right (by positivity))
  have key {X : Sites.Sub W R j} {U : GradedSubmodules (moved (J.trans T.free) L)} (x : Shows ε 𝐧 U X bed.round) (l : ∀ t ∈ Finset.Icc 1 𝐧, X.scalarKoszulHomology bed.round y t ≤ ε) :=
    have eq (t) : (q + t) • h + o = q • h + o + t • h := by rw [add_nsmul, add_right_comm]
    eventually_weight_mul_defect_le (V := U) (o := q • h + o) (η := ε + 6 * 2 ^ (d + 1) * ε) ray bed.fit bed.slant bed.legs (K := torsion J L T) (fun _ _ => rfl) bed.pole (longCount d) bed.small
      (Divisors.add_mem (many bed.round q) bed.start) bed.round bed.divides (fun t => eq t ▸ exists_hasRate U bed.pencils bed.rows N.order (many bed.round (q + t))) (by positivity)
      (fun t k => eq t ▸ (x.exists_grows_koszulDefect_le (t := q + t) bed.holds bed.pencils bed.rows bed.divides.mem (by omega) (by rw [measureCount]; omega)).imp fun _ => .imp_left
        (·.trans (add_le_add (l _ (by rw [Finset.mem_Icc, measureCount]; omega)) le_rfl))) (bed.isAmple ray)
  refine (rank.value (X := part U) (Y := part V) low (pos.trans_le more) ?_).imp_right fun k U₀ u V₀ v gaps ω lim => ((k lim).and gaps).mono fun _ k Q same =>
    k.1 (Q.weaken more le_rfl) (part U₀) u (part V₀) v same fun t m => by simp only [gauge_ex]; exact (k.2 t m).trans more
  filter_upwards [key x (flaws · · |>.1), key w (flaws · · |>.2)] with i x w t l
  have := mul_le_mul_of_nonneg_left (Robustness.Ranks.koszulHomologyLength_shortExact_le (𝔸 := (bed.isAmple ray i).axes) (c := t • long h Φ z z' m p i + (q • h + o))
    (Generic.Part.exists_short (X := part (torsion J L T)) (Y := part U) (Z := part V) (hasRows_moved _ L) low le).choose_spec).2.1 (ray.weight i).coe_nonneg
  exact (this.trans ((mul_add ..).trans_le (add_le_add (w t l) (x t l)))).trans (by rw [densityValueCostConstant]; linarith only [pos])

end

variable (q τ) in
structure IsDensity (C : ℝ) (ν : ℤˣ → Sites.Sub W R j → Sites.Sub W R j → ℝ) : Prop where
  add (s : ℤˣ) {X Y Z : {Z : Sites.Sub W R j // Z.IsSteady bed.round}} : X ≤ Y → Y ≤ Z → ν s Z X ≤ ν s Y X + ν s Z Y
  zero (s : ℤˣ) (X : Sites.Sub W R j) : ν s X X = 0
  near (s : ℤˣ) {X Y X' Y' : {Z : Sites.Sub W R j // Z.IsSteady bed.round}} {η : ℝ} : X ≤ Y → X' ≤ Y' → X ≤ X' → Y ≤ Y' → 0 ≤ η →
    (∀ t ∈ Finset.Icc 1 (measureCount d q), bed.gap Y X t + bed.gap Y' X' t - 2 * bed.gap Y X' t ≤ η) → |ν s Y X - ν s Y' X'| ≤ C * η
  close {X Y : {Z : Sites.Sub W R j // Z.IsSteady bed.round}} {η : ℝ} : X ≤ Y → 0 < η →
    (∀ t ∈ Finset.Icc 1 (measureCount d q), X.1.scalarKoszulHomology bed.round y t ≤ η ∧ Y.1.scalarKoszulHomology bed.round y t ≤ η) → |ν 1 Y X + ν (-1) Y X| ≤ C * η
  densityValue {X Y : {Z : Sites.Sub W R j // Z.IsSteady bed.round}} {η : ℝ} {D : Set Site} : X ≤ Y → 0 < η →
    (∀ t ∈ Finset.Icc 1 (measureCount d q), X.1.scalarKoszulHomology bed.round y t ≤ η ∧ Y.1.scalarKoszulHomology bed.round y t ≤ η) → D.Countable → ∃ J : Site ↪ Site, .range J ⊆ Dᶜ ∧
    ∀ U V : GradedSubmodules (moved (J.trans T.free) L), (∀ t ∈ Finset.Icc 1 (Generic.reach d), ∀ᶠ i in 𝒰, ray.weight i * ex ((torsion J L T).1 (t • long h Φ z z' m p i + (q • h + o))) (U.1 _) ≤ η) →
    U ≤ V → Shows η (measureCount d q) U X.1 bed.round → Shows η (measureCount d q) V Y.1 bed.round → IsTestValue h o Φ z z' q τ ray V U (ν · Y X) η (C * η)

set_option maxHeartbeats 1600000 in
theorem exists_measure (one : 1 ≤ q) {𝒯 U} (norm : Strong.HasNorm 𝕏 𝒯 U ∅ b a) (a0 : 0 < a) (nb : IsConvex b.1) (r0 : 0 < r) {n : ι → ℝ} (top : Tendsto n 𝒰 atTop)
    (admits : ∀ᶠ i in 𝒰, letI l := long h Φ z z' m p i; IsConvex (l.1 - U) ∧ IsConvex (l - r • (Tests.Space.polar H + n i • b)).1 ∧ τ i ∈ 𝒯 l) :
    ∃ ν, bed.IsDensity q τ ray (a * densityMeasureCostConstant d) ν := by
  classical
  have start : IsConvex (q • h + o).1 := Divisors.add_mem (many bed.round q) bed.start
  choose σ rank using fun J => (areThin ray bed.fit bed.slant bed.legs (K := torsion J L T) (fun _ _ => rfl) bed.ample start).exists_brackets (bed.isAmple ray)
    (.of_forall fun i => inv_pos.2 (mul_pos (ray.pos i).2 (ray.pos i).1)) norm a0 nb r0 top admits
  let I := Finset {Z : Sites.Sub W R j // Z.IsSteady bed.round} × ℕ × Finset {D : Set Site // D.Countable}
  have data (i : I) : ∃ J : Site ↪ Site, (∀ D ∈ i.2.2, .range J ⊆ D.1ᶜ) ∧ ∃ V : Sites.Sub W R j →o GradedSubmodules (moved (J.trans T.free) L), (∀ Z, torsion J L T ≤ V Z) ∧
      ∀ Z ∈ i.1, Shows (1 / (i.2.1 + 1)) 𝐧 (V Z.1) Z.1 bed.round := by
    obtain ⟨U, few, k⟩ := exists_shows bed.holds bed.pencils bed.rows bed.fit bed.start bed.low i.1 𝐧 (Nat.one_div_pos_of_nat (n := i.2.1))
    obtain ⟨J, off⟩ := exists_avoid (few.union (i.2.2.countable_toSet.biUnion fun D _ => D.2))
    simp only [Set.disjoint_union_right, Set.disjoint_iUnion_right] at off
    exact ⟨J, (off.2 · · |>.subset_compl_right), k J off.1.subset_compl_right⟩
  choose J off V low shows using data
  obtain ⟨𝒱, le⟩ := Ultrafilter.exists_le (atTop : Filter I)
  replace shows (Z : {Z : Sites.Sub W R j // Z.IsSteady bed.round}) {ε} (pos : 0 < ε) : ∀ᶠ i in 𝒱, Shows ε 𝐧 (V i Z) Z.1 bed.round :=
    let ⟨n, lt⟩ := exists_nat_one_div_lt pos
    le ((eventually_ge_atTop (({Z}, n, ∅) : I)).mono fun i l => (shows i Z (Finset.singleton_subset_iff.1 l.1)).mono ((Nat.one_div_le_one_div l.2.1).trans lt.le))
  let f (s Y X) (i : I) := σ (J i) s (part (V i Y)) (part (V i X))
  have lim (s) {X Y : {Z : Sites.Sub W R j // Z.IsSteady bed.round}} (l : X ≤ Y) : Tendsto (f s Y X) 𝒱 (𝓝 (limUnder 𝒱 (f s Y X))) := by
    obtain ⟨η, pos, big⟩ := ((eventually_ge_atTop 0).and ((Finset.Icc 1 𝐧).eventually_all.2 fun t _ =>
      eventually_ge_atTop (bed.gap Y X t + bed.gap Y Y t - 2 * bed.gap Y Y t))).exists
    refine tendsto_nhds_limUnder (((isCompact_closedBall 0 (a * nearCostConst₂ d * (η + 24 * 1))).ultrafilter_le_nhds' (𝒱.map (f s Y X)) ?_).imp fun _ => And.right)
    refine ((shows X one_pos).and (shows Y one_pos)).mono fun i ⟨x, w⟩ => ?_
    have := bed.near ray (rank _) x w (low i X) one_pos w w ((V i).mono l) le_rfl pos big s
    rwa [(rank _).zero s (low i Y)] at this
  have c₀ := bracketCostConstant_nonneg (d := d); have := longTwistFlawConstantCost_pos (d := d) (longCount d)
  have c₁ : 0 ≤ nearCostConst₂ d := by unfold nearCostConst₂; positivity
  have c₂ : 0 ≤ densityValueCostConstant d := by unfold densityValueCostConstant; positivity
  unfold densityMeasureCostConstant
  refine ⟨fun s Y X => limUnder 𝒱 (f s Y X), fun s X Y Z x w => le_of_tendsto_of_tendsto' (lim s (x.trans w)) ((lim s x).add (lim s w)) fun i =>
    (rank _).add s (low i X) ((V i).mono x) ((V i).mono w), fun s X => (tendsto_const_nhds.congr fun i => ((rank (J i)).zero s (low i X)).symm).limUnder_eq,
    fun s X Y X' Y' η l l' u v pos gaps => ?_, fun {X Y η} l pos flaws => le_of_tendsto ((lim 1 l).add (lim (-1) l)).abs (((shows X pos).and (shows Y pos)).mono fun i k => ?_),
    fun {X Y η D} l pos flaws few => ?_⟩
  · refine le_trans (b := a * nearCostConst₂ d * (η + 24 * 0)) (ge_of_tendsto (x := 𝓝[>] 0) (f := fun ε => a * nearCostConst₂ d * (η + 24 * ε)) (tendsto_nhdsWithin_of_tendsto_nhds
      (Continuous.tendsto (by fun_prop) _)) (eventually_nhdsWithin_of_forall fun ε p => le_of_tendsto ((lim s l).sub (lim s l')).abs ?_)) (by rw [← sub_nonneg]; ring_nf; positivity)
    filter_upwards [shows X p, shows Y p, shows X' p, shows Y' p] with i x w x' w' using bed.near ray (rank _) x w (low i X) p x' w' ((V i).mono u) ((V i).mono v) pos gaps s
  · exact (bed.value ray (rank _) k.1 k.2 (low i X) pos ((V i).mono l) one flaws).1.trans (by rw [← sub_nonneg]; ring_nf; positivity)
  have c₃ : 0 < a * nearCostConst₂ d * η := by have := bareCount_pos (d := d); unfold nearCostConst₂ bracketCostConstant; positivity
  obtain ⟨i, x, w, late, close⟩ := ((shows X pos).and ((shows Y pos).and (.and (le (eventually_ge_atTop ((∅, 0, {⟨D, few⟩}) : I)))
    (eventually_all.2 fun s => (lim s l).eventually (eventually_abs_sub_lt _ c₃))))).exists
  refine ⟨J i, off i ⟨D, few⟩ (Finset.singleton_subset_iff.1 late.2.2), fun U' V' null le x' w' ω small => ?_⟩
  replace x' := x'.torsion bed.fit bed.start pos; replace w' := w'.torsion bed.fit bed.start pos
  have two := add_pos pos pos; have three := add_pos pos two; have more {δ} (p : 0 < δ) := le_add_of_nonneg_right (a := η) p.le; have most := le_add_of_nonneg_left (a := η + η) pos.le
  refine ((bed.value ray (rank _) x' w' le_sup_left two (sup_le_sup_left le _) one fun t m => (flaws t m).imp (more pos).trans' (more pos).trans').2 U' le_sup_right V' le_sup_right
    ((Finset.Icc _ _).eventually_all.2 fun t m => (null t m).mono fun n l => le_trans ?_ (l.trans (more pos))) small).mono fun _ k Q same s => ?_
  · exact le_of_eq_of_le (by dsimp only; rw [mul_sub, mul_add, mul_left_comm _ (2 : ℝ)]; rfl) (mul_le_mul_of_nonneg_left (ex_sups _ _ (V'.1 _)) (ray.weight n).coe_nonneg)
  have h₁ := bed.near ray (rank _) (x.mono (more two)) (w.mono (more two)) (low i X) three (x.sup x' le_rfl) (w.sup w' le_rfl) le_sup_left le_sup_left le_rfl (fun _ _ => by linarith only) s
  have h₂ := bed.near ray (rank _) (x'.mono most) (w'.mono most) le_sup_left three (x.sup x' le_rfl) (w.sup w' le_rfl) le_sup_right le_sup_right le_rfl (fun _ _ => by linarith only) s
  have h₃ : |_ - _ * τ _ Q.chi| ≤ _ := k (Q.weaken (more pos) le_rfl) same s; have h₄ := (close s).le
  rw [abs_le] at h₁ h₂ h₃ h₄ ⊢; constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2, c₃]

end IsAdmissibleSetting
end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
