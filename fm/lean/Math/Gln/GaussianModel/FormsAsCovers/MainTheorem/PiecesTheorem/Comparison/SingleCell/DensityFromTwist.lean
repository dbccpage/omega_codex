import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Rank.DensityMeasure

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand Grand.Variety Filter Topology Products Products.Rough Prime.Yoneda
open Grand.Limit (Divisors IsConvex)
open Free (act)
open NearSectionPair (Preserves push pushMat)
open Model.Over (Flat steady_mem)
open FormsAsCovers.Summit.Prime (many)
variable {P F Ω C ι κ : Type} [OpField F] [OpField Ω] [OpField C] [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {J : Site ↪ Site}
  {a b h o : Deg H} {r ε δ : ℝ} {n t : ℕ} {E : Y.Sheaf H} {L : Flat fun _ => E.M} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {φ : F →ₒ Ω} {W : Plane S φ T.reserved}
  {B : Prime.Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {k : Deg H → ℕ} {R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)} {j : C →+* Up W.E} {U : Set Site}
  {V V' : GradedSubmodules (moved (J.trans T.free) L)} {Z Z' : Sites.Sub W R j} (c : IsConvex h.1)
variable {c}
variable {q : ℕ}

def ShowsFrom (q : ℕ) (ε : ℝ) (n : ℕ) (V : GradedSubmodules (moved (J.trans T.free) L)) (Z : Sites.Sub W R j) (c : IsConvex h.1) : Prop :=
  ∀ t, t ∈ Finset.Icc 1 n ∧ q ≤ t → W.Nears (fun _ => (R _ (many c t)).1.1) (Sites.family T L (t • h) o V.1) (Z.row (many c t)) ε

theorem Shows.late (x : Shows ε n V Z c) : ShowsFrom q ε n V Z c := (x · ·.1)

theorem ShowsFrom.mono (x : ShowsFrom q ε n V Z c) (l : ε ≤ δ) : ShowsFrom q δ n V Z c := (x · · |>.mono l)

theorem ShowsFrom.sup (x : ShowsFrom q ε n V Z c) (y : ShowsFrom q δ n V' Z' c) (l : Z' ≤ Z) : ShowsFrom q (ε + δ) n (V ⊔ V') Z c := fun t m => by
  rw [family_sup, ← sup_eq_left.2 (show Z'.row (many c t) ≤ Z.row (many c t) from l ⟨_, many c t⟩)]; exact (x t m).sup (y t m)

theorem ShowsFrom.torsion (x : ShowsFrom q ε n V Z c) (fit : IsFit L T) (start : IsConvex o.1) (pos : 0 < δ) : ShowsFrom q (δ + ε) n (torsion J L T ⊔ V) Z c := fun t m => by
  rw [family_sup, ← bot_sup_eq (Z.row _)]; exact (nears_torsion (c := c) fit start pos).sup (x t m)

variable (holds : Sites.Holds W R j) (pencils : W.HasPencils) (ample : ∀ b : Deg H, IsConvex b.1 → T.Ample L (b + o))

include holds pencils ample in
set_option maxHeartbeats 800000 in
theorem ShowsFrom.exists_grows_koszulLength (x : ShowsFrom q ε n V Z c) {y : Fin (d + 1) → Subring.center Y.Ring} (mem : ∀ j, (y j).1 ∈ Y.all.sec h) (one : 1 ≤ t ∧ q ≤ t) (le : t + (d + 1) ≤ n) :
    ∃ r ≤ Z.scalarKoszulHomology c y t + 6 * 2 ^ (d + 1) * ε, Grows (fun v => submoduleKoszulLength (Y.all.cen h <| y ·) h V (t • h + o + T.deg v)) r := by
  replace x (A : Finset (Fin (d + 1))) := x (t + A.card) (by have := card_finset_fin_le A; rw [Finset.mem_Icc]; omega)
  have fixed (z : Subring.center Y.Ring) : mover Y J z = z := let ⟨γ, e⟩ := exists_mover J z.1; e.trans (smul_center γ z)
  have coef (A B) : (Koszul.coef y B A).1 ∈ Y.all.sec ↑(B.card • h - A.card • h) := by rw [Koszul.coef, AddSubmonoidClass.coe_finsetSum]; exact sum_mem (coef_term mem B A)
  have f (A B : Finset _) : (T.room Set.countable_empty).Fresh ((t + A.card) • h + o) ((t + B.card) • h + o) (QuaternionForms.move T.free fun _ => (Koszul.coef y B A).1) :=
    fixed _ ▸ fresh_left _ (by simp) (by rw [add_sub_add_right_eq_sub, add_nsmul, add_nsmul, add_sub_add_left_eq_sub]; exact coef A B)
  choose s rate using fun A : Finset (Fin (d + 1)) => exists_hasRate V pencils ample N.order (many c (t + A.card))
  let M (v) := (Submodule.pi .univ fun A => V.1 ((t + Finset.card A) • h + o + T.deg v)).map (push L (fun B A => (f A B).free.maps E.M) v)
  obtain ⟨r, grows⟩ := exists_grows pencils ample (fun A : Finset (Fin (d + 1)) => many c (t + A.card)) N.order (M := M) (by
    rintro v w z m _ ⟨_, ⟨x, k, rfl⟩, rfl⟩
    refine ⟨fun j => act L _ _ (Y.steady z) (x j), fun j _ => keeps_scalar (by simpa using m) (k j trivial), funext fun r => ?_⟩
    rw [NearSectionPair.on_scalar, NearSectionPair.push_apply, NearSectionPair.push_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(f j r).lim, (f j r).lim, Free.act_act L (steady_mem (by simpa using m)) (f j r).mem, Free.act_act L (f j r).mem (steady_mem (by simpa using m)), (NearSectionPair.commute_steady z _).eq])
  have image := (Plane.Nears.sum (s := .univ) fun A _ => (x A).map (fun B : Finset _ => (R _ (many c (t + B.card))).1.1) fun B _ => (f A B).free.maps E.M).abs_le holds.clears (r := r) (by
    refine grows.congr fun v => congrArg (· / _) ((congrArg (mass <| M ·) (sub_add_cancel _ 1)).symm.trans (congrArg mass ?_))
    simp only [M, ← Submodule.iSup_map_single, Submodule.map_iSup, Finset.sup_univ_eq_iSup, iSup_apply]
    have e (A : Finset (Fin (d + 1))) (v) (x : L.mod.obj ((t + A.card) • h + o + T.deg v)) :
        push L (fun B A => (f A B).free.maps E.M) v (Pi.single A x) = push L (fun B (_ : Unit) => (f A B).free.maps E.M) v fun _ => x := funext fun B => by
      rw [NearSectionPair.push_apply, NearSectionPair.push_apply, Fintype.sum_eq_single A fun _ n => by rw [Pi.single_eq_of_ne n, LinearMap.map_zero], Pi.single_eq_same, Fintype.sum_unique]
    refine iSup_congr fun A => le_antisymm ?_ ?_
    exacts [by rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩; exact ⟨fun _ => x, m, (e ..).symm⟩, by rintro _ ⟨x, m, rfl⟩; exact ⟨_, ⟨x (), m, rfl⟩, e ..⟩])
  refine ⟨_, ?_, ((tendsto_finsetSum .univ fun A _ => rate A).sub (grows.const_mul 2)).congr fun v => ?_⟩
  · have sizes := Finset.sum_le_card_nsmul .univ _ _ fun A _ => le_of_abs_le ((rate A).abs_le holds pencils ample (many c _) (x A))
    simp only [Finset.sum_sub_distrib, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at sizes image
    simp only [Sites.Sub.scalarKoszulHomology, NearSectionPair.Room.column_eq _ _ (f _)]; linarith [neg_le_of_abs_le image]
  rw [← Finset.sum_div, mul_div, ← sub_div]
  refine congrArg (· / _) (.trans (congrArg (fun f => _ - 2 * dm (Submodule.map f _)) (LinearMap.ext fun w => funext fun B => ?_))
    (defect_koszul_rows V mem (c := fun A => (t + A.card) • h + o + T.deg (whole v)) fun _ => by rw [add_nsmul]; abel).symm)
  rw [NearSectionPair.push_apply, LinearMap.pi_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun A _ => by rw [(f A B).lim, moved_act _ L (coef A B) (by simp only [add_nsmul]; abel), left_trans, fixed]; rfl

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement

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
namespace IsAdmissibleSetting
variable (bed : IsAdmissibleSetting h Φ z z' e W R j y) (ray : IsRay 𝒰 m p)
local notation "𝐧" => measureCount d q

section
variable {σ} {X Y X' Y' : Sites.Sub W R j} {U V U' V' : GradedSubmodules (moved (J.trans T.free) L)}
  (rank : AreBrackets (hasRows_moved (J.trans T.free) L) (q • h + o) 𝒰 (bed.isAmple ray) ray.weight (part (torsion J L T)) τ (longCount d) (a * bracketCostConstant d) σ)
  (x : ShowsFrom q ε (measureCount d q) U X bed.round) (w : ShowsFrom q ε (measureCount d q) V Y bed.round) (low : torsion J L T ≤ U) (pos : 0 < ε)
include rank x w low pos

theorem near_from (x' : ShowsFrom q ε 𝐧 U' X' bed.round) (w' : ShowsFrom q ε 𝐧 V' Y' bed.round) (u : U ≤ U') (v : V ≤ V') (η0 : 0 ≤ η)
    (le : ∀ t ∈ Finset.Icc 1 𝐧, bed.gap Y X t + bed.gap Y' X' t - 2 * bed.gap Y X' t ≤ η) (s) : |σ s (part V) (part U) - σ s (part V') (part U')| ≤ a * nearCostConst₂ d * (η + 24 * ε) := by
  refine (rank.near s (X := part U) (Y := part V) (X' := part U') (Y' := part V') (η := (3 * Generic.reach d ^ 2 + 1) * (η + 24 * ε)) low u v (by positivity)
    ((Finset.Icc _ _).eventually_all.2 fun t l => ?_)).trans_eq (by rw [nearCostConst₂]; ring)
  rw [Finset.mem_Icc] at l
  have mem : q + t ∈ Finset.Icc 1 𝐧 := by rw [Finset.mem_Icc, measureCount]; omega
  have eq : (q + t) • h + o = q • h + o + t • h := by rw [add_nsmul, add_right_comm]
  have key {X Y : Sites.Sub W R j} {U V : GradedSubmodules (moved (J.trans T.free) L)} (x : ShowsFrom q ε 𝐧 U X bed.round) (w : ShowsFrom q ε 𝐧 V Y bed.round) (low : torsion J L T ≤ U) : ∃ r, |r - bed.gap Y X (q + t)| ≤ 6 * ε ∧
      Tendsto (fun i => ray.weight i * ex (V.1 (t • long h Φ z z' m p i + (q • h + o))) (U.1 _)) 𝒰 (𝓝 (r * (t ^ 2 * (1 + e)))) := by
    choose r rate using fun V : GradedSubmodules (moved (J.trans T.free) L) => exists_hasRate V bed.pencils bed.rows N.order (many bed.round (q + t))
    refine ⟨_, ?_, tendsto_gap ray bed.fit bed.slant bed.legs (K := torsion J L T) (fun _ _ => rfl) bed.pole (eq ▸ rate (V ⊔ U)) (eq ▸ rate U) low
      (eq ▸ Divisors.add_mem (many bed.round _) bed.start)⟩
    have h₁ := (rate (V ⊔ U)).abs_le bed.holds bed.pencils bed.rows (many bed.round _) (family_sup (V := V) (V' := U) ▸ (w _ ⟨mem, le_self_add⟩).sup (x _ ⟨mem, le_self_add⟩))
    have h₂ := (rate U).abs_le bed.holds bed.pencils bed.rows (many bed.round _) (x _ ⟨mem, le_self_add⟩)
    grw [gap, relLength_eq_mass_sup_sub, sub_sub_sub_comm, abs_sub, h₁, h₂]; linarith only
  obtain ⟨⟨r₁, a₁, t₁⟩, ⟨r₂, a₂, t₂⟩, r₃, a₃, t₃⟩ := And.intro (key x w low) (And.intro (key x' w' (low.trans u)) (key x' w (low.trans u)))
  simp only [gauge_ex]
  refine ((t₁.add t₂).sub (t₃.const_mul 2)).eventually_le_const ?_
  have := bed.slant.nonneg
  refine lt_of_le_of_lt (b := (η + 24 * ε) * (Generic.reach d ^ 2 * (1 + 2))) ?_ (by linarith only [pos, η0])
  grw [← mul_assoc 2, ← add_mul, ← sub_mul, show r₁ + r₂ - 2 * r₃ ≤ η + 24 * ε by linarith only [le _ mem, le_of_abs_le a₁, le_of_abs_le a₂, neg_le_of_abs_le a₃], bed.small, l.2]

theorem value_from (le : U ≤ V) (one : 1 ≤ q) (flaws : ∀ t ∈ Finset.Icc 1 𝐧, X.scalarKoszulHomology bed.round y t ≤ ε ∧ Y.scalarKoszulHomology bed.round y t ≤ ε) :
    |σ 1 (part V) (part U) + σ (-1) (part V) (part U)| ≤ a * bracketCostConstant d * (densityValueCostConstant d * ε) ∧
      ∀ U₀ ≤ U, ∀ V₀ ≤ V, (∀ᶠ i in 𝒰, ∀ t ∈ Finset.Icc 1 (Generic.reach d), letI gap (V U : GradedSubmodules (moved (J.trans T.free) L)) := ray.weight i * ex (V.1 (t • long h Φ z z' m p i + (q • h + o))) (U.1 _)
        gap V₀ U₀ + gap V U - 2 * gap V₀ U ≤ ε) → IsTestValue h o Φ z z' q τ ray V₀ U₀ (σ · (part V) (part U)) ε (a * bracketCostConstant d * (densityValueCostConstant d * ε)) := by
  have := longTwistFlawConstantCost_pos (d := d) (longCount d)
  have more : ε ≤ densityValueCostConstant d * ε := le_mul_of_one_le_left pos.le (le_add_of_nonneg_right (by positivity))
  have key {X : Sites.Sub W R j} {U : GradedSubmodules (moved (J.trans T.free) L)} (x : ShowsFrom q ε 𝐧 U X bed.round) (l : ∀ t ∈ Finset.Icc 1 𝐧, X.scalarKoszulHomology bed.round y t ≤ ε) :=
    have eq (t) : (q + t) • h + o = q • h + o + t • h := by rw [add_nsmul, add_right_comm]
    eventually_weight_mul_defect_le (V := U) (o := q • h + o) (η := ε + 6 * 2 ^ (d + 1) * ε) ray bed.fit bed.slant bed.legs (K := torsion J L T) (fun _ _ => rfl) bed.pole (longCount d) bed.small
      (Divisors.add_mem (many bed.round q) bed.start) bed.round bed.divides (fun t => eq t ▸ exists_hasRate U bed.pencils bed.rows N.order (many bed.round (q + t))) (by positivity)
      (fun t k => eq t ▸ (x.exists_grows_koszulLength (t := q + t) bed.holds bed.pencils bed.rows bed.divides.mem (by omega) (by rw [measureCount]; omega)).imp fun _ => .imp_left
        (·.trans (add_le_add (l _ (by rw [Finset.mem_Icc, measureCount]; omega)) le_rfl))) (bed.isAmple ray)
  refine (rank.value (X := part U) (Y := part V) low (pos.trans_le more) ?_).imp_right fun k U₀ u V₀ v gaps ω lim => ((k lim).and gaps).mono fun _ k Q same =>
    k.1 (Q.weaken more le_rfl) (part U₀) u (part V₀) v same fun t m => by simp only [gauge_ex]; exact (k.2 t m).trans more
  filter_upwards [key x (flaws · · |>.1), key w (flaws · · |>.2)] with i x w t l
  have := mul_le_mul_of_nonneg_left (Robustness.Ranks.koszulHomologyLength_shortExact_le (𝔸 := (bed.isAmple ray i).axes) (c := t • long h Φ z z' m p i + (q • h + o))
    (Generic.Part.exists_short (X := part (torsion J L T)) (Y := part U) (Z := part V) (hasRows_moved _ L) low le).choose_spec).2.1 (ray.weight i).coe_nonneg
  exact (this.trans ((mul_add ..).trans_le (add_le_add (w t l) (x t l)))).trans (by rw [densityValueCostConstant]; linarith only [pos])

end


variable (q τ) in
structure IsDensityFrom (C : ℝ) (ν : ℤˣ → Sites.Sub W R j → Sites.Sub W R j → ℝ) : Prop where
  add (s : ℤˣ) {X Y Z : {Z : Sites.Sub W R j // Z.IsSteady bed.round}} : X ≤ Y → Y ≤ Z → ν s Z X ≤ ν s Y X + ν s Z Y
  zero (s : ℤˣ) (X : Sites.Sub W R j) : ν s X X = 0
  near (s : ℤˣ) {X Y X' Y' : {Z : Sites.Sub W R j // Z.IsSteady bed.round}} {η : ℝ} : X ≤ Y → X' ≤ Y' → X ≤ X' → Y ≤ Y' → 0 ≤ η →
    (∀ t ∈ Finset.Icc 1 (measureCount d q), bed.gap Y X t + bed.gap Y' X' t - 2 * bed.gap Y X' t ≤ η) → |ν s Y X - ν s Y' X'| ≤ C * η
  close {X Y : {Z : Sites.Sub W R j // Z.IsSteady bed.round}} {η : ℝ} : X ≤ Y → 0 < η →
    (∀ t ∈ Finset.Icc 1 (measureCount d q), X.1.scalarKoszulHomology bed.round y t ≤ η ∧ Y.1.scalarKoszulHomology bed.round y t ≤ η) → |ν 1 Y X + ν (-1) Y X| ≤ C * η
  worth {X Y : {Z : Sites.Sub W R j // Z.IsSteady bed.round}} {η : ℝ} {D : Set Site} : X ≤ Y → 0 < η →
    (∀ t ∈ Finset.Icc 1 (measureCount d q), X.1.scalarKoszulHomology bed.round y t ≤ η ∧ Y.1.scalarKoszulHomology bed.round y t ≤ η) → D.Countable → ∃ J : Site ↪ Site, .range J ⊆ Dᶜ ∧
    ∀ U V : GradedSubmodules (moved (J.trans T.free) L), (∀ t ∈ Finset.Icc 1 (Generic.reach d), ∀ᶠ i in 𝒰, ray.weight i * ex ((torsion J L T).1 (t • long h Φ z z' m p i + (q • h + o))) (U.1 _) ≤ η) →
    U ≤ V → ShowsFrom q η (measureCount d q) U X.1 bed.round → ShowsFrom q η (measureCount d q) V Y.1 bed.round → IsTestValue h o Φ z z' q τ ray V U (ν · Y X) η (C * η)

set_option maxHeartbeats 1600000 in
theorem exists_measureFrom (one : 1 ≤ q) {𝒯 U} (norm : Strong.HasNorm 𝕏 𝒯 U ∅ b a) (a0 : 0 < a) (nb : IsConvex b.1) (r0 : 0 < r) {n : ι → ℝ} (top : Tendsto n 𝒰 atTop)
    (admits : ∀ᶠ i in 𝒰, letI l := long h Φ z z' m p i; IsConvex (l.1 - U) ∧ IsConvex (l - r • (Tests.Space.polar H + n i • b)).1 ∧ τ i ∈ 𝒯 l) :
    ∃ ν, bed.IsDensityFrom q τ ray (a * densityMeasureCostConstant d) ν := by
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
  replace shows (Z : {Z : Sites.Sub W R j // Z.IsSteady bed.round}) {ε} (pos : 0 < ε) : ∀ᶠ i in 𝒱, ShowsFrom q ε 𝐧 (V i Z) Z.1 bed.round :=
    let ⟨n, lt⟩ := exists_nat_one_div_lt pos
    le ((eventually_ge_atTop (({Z}, n, ∅) : I)).mono fun i l => (shows i Z (Finset.singleton_subset_iff.1 l.1)).late.mono ((Nat.one_div_le_one_div l.2.1).trans lt.le))
  let f (s Y X) (i : I) := σ (J i) s (part (V i Y)) (part (V i X))
  have lim (s) {X Y : {Z : Sites.Sub W R j // Z.IsSteady bed.round}} (l : X ≤ Y) : Tendsto (f s Y X) 𝒱 (𝓝 (limUnder 𝒱 (f s Y X))) := by
    obtain ⟨η, pos, big⟩ := ((eventually_ge_atTop 0).and ((Finset.Icc 1 𝐧).eventually_all.2 fun t _ =>
      eventually_ge_atTop (bed.gap Y X t + bed.gap Y Y t - 2 * bed.gap Y Y t))).exists
    refine tendsto_nhds_limUnder (((isCompact_closedBall 0 (a * nearCostConst₂ d * (η + 24 * 1))).ultrafilter_le_nhds' (𝒱.map (f s Y X)) ?_).imp fun _ => And.right)
    refine ((shows X one_pos).and (shows Y one_pos)).mono fun i ⟨x, w⟩ => ?_
    have := bed.near_from ray (rank _) x w (low i X) one_pos w w ((V i).mono l) le_rfl pos big s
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
    filter_upwards [shows X p, shows Y p, shows X' p, shows Y' p] with i x w x' w' using bed.near_from ray (rank _) x w (low i X) p x' w' ((V i).mono u) ((V i).mono v) pos gaps s
  · exact (bed.value_from ray (rank _) k.1 k.2 (low i X) pos ((V i).mono l) one flaws).1.trans (by rw [← sub_nonneg]; ring_nf; positivity)
  have c₃ : 0 < a * nearCostConst₂ d * η := by have := bareCount_pos (d := d); unfold nearCostConst₂ bracketCostConstant; positivity
  obtain ⟨i, x, w, late, close⟩ := ((shows X pos).and ((shows Y pos).and (.and (le (eventually_ge_atTop ((∅, 0, {⟨D, few⟩}) : I)))
    (eventually_all.2 fun s => (lim s l).eventually (eventually_abs_sub_lt _ c₃))))).exists
  refine ⟨J i, off i ⟨D, few⟩ (Finset.singleton_subset_iff.1 late.2.2), fun U' V' null le x' w' ω small => ?_⟩
  replace x' := x'.torsion bed.fit bed.start pos; replace w' := w'.torsion bed.fit bed.start pos
  have two := add_pos pos pos; have three := add_pos pos two; have more {δ} (p : 0 < δ) := le_add_of_nonneg_right (a := η) p.le; have most := le_add_of_nonneg_left (a := η + η) pos.le
  refine ((bed.value_from ray (rank _) x' w' le_sup_left two (sup_le_sup_left le _) one fun t m => (flaws t m).imp (more pos).trans' (more pos).trans').2 U' le_sup_right V' le_sup_right
    ((Finset.Icc _ _).eventually_all.2 fun t m => (null t m).mono fun n l => le_trans ?_ (l.trans (more pos))) small).mono fun _ k Q same s => ?_
  · exact le_of_eq_of_le (by dsimp only; rw [mul_sub, mul_add, mul_left_comm _ (2 : ℝ)]; rfl) (mul_le_mul_of_nonneg_left (ex_sups _ _ (V'.1 _)) (ray.weight n).coe_nonneg)
  have h₁ := bed.near_from ray (rank _) (x.mono (more two)) (w.mono (more two)) (low i X) three (x.sup x' le_rfl) (w.sup w' le_rfl) le_sup_left le_sup_left le_rfl (fun _ _ => by linarith only) s
  have h₂ := bed.near_from ray (rank _) (x'.mono most) (w'.mono most) le_sup_left three (x.sup x' le_rfl) (w.sup w' le_rfl) le_sup_right le_sup_right le_rfl (fun _ _ => by linarith only) s
  have h₃ : |_ - _ * τ _ Q.chi| ≤ _ := k (Q.weaken (more pos) le_rfl) same s; have h₄ := (close s).le
  rw [abs_le] at h₁ h₂ h₃ h₄ ⊢; constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2, c₃]

variable {bed ray} in
theorem IsDensityFrom.isDensity {ν} (k : bed.IsDensityFrom q τ ray a ν) : bed.IsDensity q τ ray a ν :=
  ⟨k.1, k.2, k.3, k.4, fun l p f c => (k.5 l p f c).imp fun _ => .imp_right fun k U V t l x w => k U V t l x.late w.late⟩

end IsAdmissibleSetting
end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
