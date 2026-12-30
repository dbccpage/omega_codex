import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.FirstTest.OneLevel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.FirstTest.UnitInversion

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift.First

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks Generic ZeroObject
open Language.Thick (coh)
open Transport.Frame (irreg)
open FormsAsCovers.Shear (tw)
open ObjectProperty (homMk)
open Split (IsEven NearComplexInRow Spares nef_of)
open Grand.GradedComplexes (Kills)
open scoped Grand.GradedComplexes

variable (r N : ℕ) [NeZero r]

theorem exists_lower : ∃ K > (0 : ℕ), ∃ C ≥ (0 : ℝ), ∀ {l : Stage r} {L : Type} [Ring L] [BigLength L] {T} {ν : l.Cx → ℝ} (F : Lifter T l.κ l.h N ν L), Suits l K ν →
    ∀ {E Q : l.Cx} {J : (Away l.c.R l.κ).FullSubcategory} {e} (p : coh 0 E ⟶ J.obj) [Epi p], l.κ.Has l.h E → (∀ n ∈ Icc 1 K, irreg E (n • l.h) ≤ e ∧ ∀ j < 0, E.obj.hl (n • l.h) j = 0) →
      IsNear l.κ l.h K J.obj Q e → ν Q ≤ len (F.Λ.obj ((part T 0).obj J)) + C * e := by
  obtain ⟨K, K0, D, D0, short⟩ := exists_full r
  obtain ⟨n, sub, big⟩ := ((eventually_sub r (K + N)).and (eventually_ge_atTop (K + N))).exists
  obtain ⟨γ, one, eq⟩ : ∃ γ ≥ (1 : ℝ), γ = 4 * (2 ^ (r + 1) * (r + 2)) := ⟨_, mod_cast Nat.succ_le_of_lt (by positivity), rfl⟩
  refine ⟨n + r + 1, by omega, (2 * N + D) * (n * γ), by positivity, fun {l L} _ _ T ν F s E Q J e p _ has reg near => ?_⟩
  have pos := (Frame.irreg_nonneg ..).trans (near.irreg 1 (by simp))
  have le : e ≤ n * (γ * e) := (le_mul_of_one_le_left pos one).trans (le_mul_of_one_le_left (by positivity) (mod_cast by omega))
  have lens (c) : len ((coh 0 E).obj c) = len ((kernel p).obj c) + len (J.obj.obj c) := rank_of_epi (p.app c) ▸ len_kernel_obj p c
  have away : Away _ l.κ (kernel p) := fun a y o => by
    have := has.inverts a y o; have := J.2 a y o
    have : Mono ((kernel p).act (a - y.g) a y.x) := mono_of_mono_fac ((kernel.ι p).comm ..)
    refine isoError_eq_zero_iff.1 ?_
    rw [isoError_eq, rank_of_mono]; linarith only [lens a, lens (a - y.g), len_congr (asIso ((coh 0 E).act (a - y.g) a y.x)), len_congr (asIso (J.obj.act (a - y.g) a y.x))]
  obtain ⟨P, first, -⟩ := sub l l.ample.axes rfl (s.mono (by omega) (by omega)).1 (η := γ * e) (kernel.ι p) has fun i m => by
    rw [mem_Icc] at m
    refine ⟨(reg i (mem_Icc.2 (by omega))).2, away _, ?_⟩
    obtain ⟨_, u, v, k⟩ := near.2
    have rows {X : l.Cx} (k : ∀ i ∈ Icc 1 (n + r + 1), irreg X (i • l.h) ≤ e) : koszulHomologyLength₃ l.ample.axes (coh 0 X) (i • l.ample.axes.h) ≤ 2 ^ (r + 1) * ((r + 2) * e) := by
      grw [defect_coh_le_sum_irreg, sum_le_card_nsmul _ _ e fun j o => (congrArg (irreg X) (add_smul i j l.ample.axes.h).symm).trans_le (k _ (mem_Icc.2 (by rw [mem_range] at o; omega)))]; simp
    change koszulHomologyLength₃ _ _ (i • l.ample.axes.h) ≤ _; rw [eq]
    linarith only [show koszulHomologyLength₃ _ (kernel p) _ ≤ koszulHomologyLength₃ _ J.obj _ + koszulHomologyLength₃ _ (coh 0 E) _ from (koszulHomologyLength_shortExact_le (𝔸 := l.ample.axes) (c := i • l.ample.axes.h) (shortExact_kernel p)).2.2,
      rows (reg · · |>.1), rows near.3, (abs_le.1 (abs_defect_sub_le_of_isoError (𝔹 := l.ample.axes) (n := i) u fun j _ => (k _ (mem_Icc.2 (by omega))).2.1)).1,
      (abs_le.1 (abs_defect_sub_le_of_isoError (𝔹 := l.ample.axes) (n := i) v fun j _ => (k _ (mem_Icc.2 (by omega))).2.2)).2]
  have middle := isNear_rows has (.refl _) pos (reg · · |>.1)
  have a := short l (s.mono K0 (by omega)).1 ⟨kernel.ι p, p, kernel.condition p, fun i _ => by
    simp only [rank_of_mono ((kernel.ι p).app _), rank_of_epi (p.app _), lens, le_add_iff_nonneg_right, pos.trans le, and_self]⟩ (first.mono le_rfl) (middle.mono le) (near.mono le) s.firm
  let f : (⟨_, away⟩ : (Away _ l.κ).FullSubcategory) ⟶ rowsOf has := homMk (kernel.ι p)
  have b : len ((part T 0 ⋙ F.Λ).obj ⟨_, away⟩) ≤ _ := F.near _ away (IsNear.mono ⟨first.1, (first.2.symm.iso (twistZero _).symm).symm, first.3⟩ le_rfl)
  have c : |len ((part T 0 ⋙ F.Λ).obj (rowsOf has)) - _| ≤ _ := F.rows (e := n * (γ * e)) _ (twistZero _).hom has.inverts has fun i m =>
    ⟨(isoError_eq_zero_iff.2 inferInstance).trans_le (pos.trans le), (reg i (Icc_subset_Icc_right (by omega) m)).1.trans le⟩
  have d := rank_lift F f 0
  rw [len_congr ((part T 0 ⋙ F.Λ).mapIso (X := ⟨_, away_coker f.hom away has.inverts⟩) (Y := J)
    (ObjectProperty.isoMk _ ((cokernelIsCokernel _).coconePointUniqueUpToIso (shortExact_kernel p).gIsCokernel)))] at d
  change _ ≤ len ((part T 0 ⋙ F.Λ).obj J) + _
  linarith only [(abs_le.1 a).1, b, (abs_le.1 c).1, d, rank_le_src ((part T 0 ⋙ F.Λ).map f)]

set_option maxHeartbeats 800000 in
theorem exists_quotient (K : ℕ) : ∃ (o b w : ℕ) (C : ℝ), ∀ᶠ W : ℕ in atTop, ∀ {l : Stage r} {L : Type} [Ring L] [Algebra ℚ L] [BigLength L] (D : Data N l W L)
    {y z t τ ω η}, IsOp l → 0 < η → l.κ.unit = {y} → Spares l.A l.h y → Dom l.A ((W : ℝ)⁻¹ • l.h) z.g → (∀ y ∈ l.κ.kill, z ^ (b + 1) ∣ y) → IsDouble l D.ν z t τ →
      (∀ x > (0 : ℝ), IsFirm l.κ l.h t (x • ω) (x * η) ∧ IsFirm l.κ l.h τ (x • ω) (x * η)) → ∀ {F : l.Cx} {J : (Away l.c.R l.κ).FullSubcategory} (p : coh 0 F ⟶ J.obj) [Epi p],
      l.κ.loose.Has l.h F → Kills z (𝟙 F.obj) → l.κ.Under l.h ω F → (∀ c ∈ l.window w, irreg F c ≤ η ∧ ∀ j < 0, F.obj.hl c j = 0) → IsEven l.A J.obj {c | Dom l.A ((w : ℝ) • l.h) c} η →
        ∃ (E : l.Cx) (Q : l.𝔸.Mod L), letI X := (tw _ _ (o • l.h)).obj E; letI M := module D.F J
          IsNear l.κ l.h K (J.obj.twist (o • l.h)) X (C * η) ∧ IsNear l.κ l.h K (M.twist (o • l.h)) Q (C * η) ∧ l.κ.Under l.h (C • ω) X ∧ l.κ.Under l.h (C • ω) Q ∧ |t Q - τ X| ≤ C * η ∧
          ∀ c, Dom l.A ((K : ℝ) • l.h) c → |len (M.obj (c + o • l.h)) - D.ν ((tw _ _ (c + o • l.h)).obj E)| ≤ C * η ∧ ∀ (𝔹) [Same l.𝔸 𝔹], Dom l.A l.h 𝔹.h → koszulHomologyLength₃ 𝔹 M (c + o • l.h) ≤ C * η := by
  obtain ⟨K₁, b, w₁, C₁, first⟩ := exists_first r N
  obtain ⟨C₂, one₂, w₂, round⟩ := exists_lift r N (K + K₁)
  obtain ⟨K₃, C₃, z₃, flaws⟩ := exists_flaws r N
  obtain ⟨K₄, p₄, C₄, z₄, lower⟩ := exists_lower r N
  have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  obtain ⟨ρ, a₁, a₂, a₃⟩ := ((large w₁).and ((large w₂).and (eventually_ge_atTop (K + K₃ + K₄ + N + r + 2)))).exists
  obtain ⟨N₅, p₅, C₅, one₅, away⟩ := exists_away r (2 * ρ + 3)
  obtain ⟨N₆, isNear, p₆⟩ := ((eventually_isNear r N₅).and (eventually_ge_atTop 1)).exists
  have c0 := cost_twist_constant_pos r (ρ + 3 : ℕ); have ge := eventually_ge_atTop (α := ℝ)
  obtain ⟨γ, γ0, g₁, g₂⟩ := ((eventually_gt_atTop 0).and ((ge (C₂ * (C₅ * N₆))).and (ge (C₂ * (cost r (ρ + 3 : ℕ) * (C₅ * N₆)))))).exists
  obtain ⟨δ, δ0, eq⟩ : ∃ δ ≥ 0, δ = (C₄ + 4 * N) * (C₅ * N₆) := ⟨_, by positivity, rfl⟩
  obtain ⟨C, c₁, c₂, c₃⟩ := ((ge (δ + 2 * γ)).and ((ge (C₁ * γ)).and (ge (C₃ * (C₅ * N₆) + 2 * (2 ^ (r + 1) * ((r + 2) * δ)))))).exists
  refine ⟨ρ + 3, b, N₅ + N₆ + (2 * ρ + 3), C, ?_⟩
  filter_upwards [first, round, eventually_ge_atTop (K₃ + K₄ + N₅ + N₆), large C₂] with W first round wide wide'
  intro l L _ _ _ D y z t τ ω η op pos unit spare tiny kill double firm F J p _ loose kills under reg even
  have nef := l.ample.nef
  let S : Stage r := { l with κ := { l.κ with kill := {z} } }
  have small {n : ℕ} (o : 0 < n ∧ n ≤ W) : S.κ.Small l.A ((n : ℝ)⁻¹ • l.h) := ⟨fun _ m => m ▸ tiny.of_le nef (inv_anti₀ (mod_cast o.1) (mod_cast o.2)), D.suits.1.2⟩
  have back {E : l.Cx} (k : S.κ.Has l.h E) : l.κ.Has l.h E := ⟨k.1, fun y m => kills_iff.1 ((kills_iff.2 (k.2 _ rfl)).of_dvd ((dvd_pow_self _ b.succ_ne_zero).trans (kill y m))), k.3⟩
  have hasF : S.κ.Has l.h F := ⟨loose.1, fun _ m => m ▸ kills_iff.1 kills, loose.3⟩
  obtain ⟨P, near, gauge⟩ := isNear S l.ample.axes rfl (small (by omega)) (𝟙 _) p hasF fun n m => have m := Icc_subset_Icc_right (show N₆ ≤ N₅ + N₆ + (2 * ρ + 3) by omega) m
    ⟨(reg _ (nsmul_between nef m)).2, ⟨loose.inverts _, J.2 _⟩, even l.ample.axes nef (by simpa using! dom_nat (n := 1) nef (J := N₅ + N₆ + (2 * ρ + 3)) (by omega)) _ (dom_nat nef (mem_Icc.1 m).2)⟩
  obtain ⟨E, Z, u, v, has, inv, gauge', ties⟩ := away S (small (by omega)) unit spare J.2 near
    (even.mono (fun _ d => Dom.of_le nef d (mod_cast by omega)) (le_mul_of_one_le_left pos.le (mod_cast p₆)))
  have zero := kills_iff.2 (has.2 _ rfl)
  replace has := back has
  obtain ⟨o, ho⟩ : ∃ o, (ρ + 3) • l.h = o := ⟨_, rfl⟩
  obtain ⟨e, le, he⟩ : ∃ e ≥ η, C₅ * (N₆ * η) = e := ⟨_, (le_mul_of_one_le_left pos.le (mod_cast p₆)).trans (le_mul_of_one_le_left (by positivity) one₅), rfl⟩
  have e0 := pos.le.trans le
  have ux : l.κ.Under l.h ((cost r (ρ + 3 : ℕ) * (C₅ * N₆)) • ω) ((tw _ _ o).obj E) := fun θ m => by
    grw [← ho, gauge_tw nef (dom_nat nef le_rfl) m.1, show l.κ.gauge l.h θ E ≤ _ from gauge' θ m, gauge θ m, show S.κ.gauge S.h θ F ≤ _ from under θ m]; simp [mul_assoc]
  replace ties {c} (d : Dom l.A ((ρ : ℝ) • l.h) c) : NearComplexInRow S.κ u v (c + o) e := he ▸ ho ▸ ties (c + (ρ + 3) • l.h) (nef_of d.1 (by dsimp only [S]; module)) (nef_of d.2 (by dsimp only [S]; module))
  replace reg {c} (d : Dom l.A ((ρ : ℝ) • l.h) c) := ho ▸ reg (c + (ρ + 3) • l.h) ⟨nef_of (add_mem d.1 (nsmul_mem nef 2)) ,
    nef_of (add_mem d.2 (nsmul_mem nef (N₅ + N₆))) ⟩
  rw [ho]
  let u' := (lift D.F).map (homMk u : (⟨Z, inv⟩ : (Away _ l.κ).FullSubcategory) ⟶ J)
  let v' := (lift D.F).map (homMk v : (⟨Z, inv⟩ : (Away _ l.κ).FullSubcategory) ⟶ rowsOf has)
  have main {c} (d : Dom l.A (((K + (r + 2) : ℕ) : ℝ) • l.h) c) : |len ((module D.F J).obj (c + o)) - D.ν ((tw _ _ (c + o)).obj E)| ≤ δ * η ∧
      isoError (u'.app (c + o)) ≤ δ * η ∧ isoError (v'.app (c + o)) ≤ δ * η := by
    have dom {n} (m : n ∈ Icc 1 (K₄ + N)) := D.dom (y := ρ) (n := n) d (by rw [mem_Icc] at m; norm_cast; omega)
    replace ties (n) (m : n ∈ Icc 1 (K₄ + N)) := add_assoc (n • D.h) c o ▸ ties (dom m)
    replace reg (n) (m : n ∈ Icc 1 (K₄ + N)) := add_assoc (n • D.h) c o ▸ reg (dom m)
    generalize c + o = a at ties reg
    have few {n} (m : n ∈ Icc 1 N) := ties n (Icc_subset_Icc_right (by omega) m)
    have near {V} (f : Z ⟶ V) (k : Away _ l.κ V) (le : ∀ n ∈ Icc 1 (K₄ + N), isoError (f.app (n • D.h + a)) ≤ e) : IsNear l.κ D.h (K₄ + N) (V.twist a) ((tw _ _ a).obj E) e :=
      ⟨D.has (has_tw l.ample has a), NearCommonModule.iso (cohTw E a).symm ⟨_, (GrMod.twistF _ _ a).map f, (GrMod.twistF _ _ a).map v, fun n m =>
        ⟨⟨away_twist inv a _, away_twist k a _, away_twist has.inverts a _⟩, le n m, (ties n m).3⟩⟩, fun n m => (irreg_tw ..).trans_le (ties n m).4⟩
    have top : len ((module D.F ⟨Z, inv⟩).obj a) ≤ _ := D.F.near _ inv ((near (𝟙 _) inv fun _ _ => (isoError_eq_zero_iff.2 inferInstance).trans_le e0).mono le_rfl)
    have right := (abs_le.1 (len_lift D.F D.ample (D.has has) fun n m => (few m).4)).1
    let q := (cohTw F a).hom ≫ (GrMod.twistF _ _ a).map p
    have : Epi ((GrMod.twistF _ _ a).map p) := ⟨fun _ _ e => GrMod.hom_ext fun g => (cancel_epi (p.app (g + a))).1 (GrMod.congr_app e g)⟩
    have : Epi q := epi_comp ..
    have left := lower (l := { l with h := D.h, ample := D.ample }) D.F (D.suits.mono p₄ (by omega)) (J := twist J a) q (D.has (has_tw l.ample (back hasF) a)) (fun n m =>
      have k := reg n (Icc_subset_Icc_right (by omega) m); ⟨(irreg_tw ..).trans_le (k.1.trans le), fun j o => (cohomologyLength_twist₂ ..).trans (k.2 j o)⟩) ((near u J.2 (ties · · |>.2)).mono le_rfl)
    replace left : _ ≤ len ((module D.F J).obj a) + _ := left.trans_eq (congrArg (· + _) (len_congr (D.F.Λ.mapIso (partTwist J (zero_add a)))))
    have onto {V : (Away _ l.κ).FullSubcategory} (f : ⟨Z, inv⟩ ⟶ V) (le : ∀ n ∈ Icc 1 N, isoError (f.hom.app (n • D.h + a)) ≤ e) :
        len ((module D.F V).obj a) ≤ rank (((lift D.F).map f).app a) + N * e := coker_lift D.F ((part D.T a).map f) fun n m => (sub_le_iff_le_add'.2 (len_le f.hom _).2).trans (le n m)
    have x := onto (homMk u) fun n m => (few m).2; have y := onto (V := rowsOf has) (homMk v) fun n m => (few m).3
    rw [show δ * η = (C₄ + 4 * N) * e by rw [eq, ← he]; ring, isoError_eq, isoError_eq, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith only [x, y, top, left, right, rank_le_src (u'.app a), show 0 ≤ N * e by positivity, mul_nonneg z₄ e0]
  have regular {x : ℝ} (le : x ≤ ρ) (g) (d : Dom l.A (x • l.h) g) : irreg ((tw _ _ o).obj E) g ≤ e := (irreg_tw ..).trans_le (ties (d.of_le nef le)).4
  have dead : Kills z (𝟙 ((tw _ _ o).obj E).obj) := Tests.Mods.kills_twist_obj.2 zero
  obtain ⟨Q, near, -, gauge, -⟩ := round D (has_tw l.ample has o) (regular a₂) (tiny.of_le nef (inv_anti₀ (by positivity) wide')) dead
  have l₁ : C₂ * e ≤ γ * η := by grw [← g₁, ← he]; linarith only
  have l₂ : γ ≤ C := by linarith only [c₁, δ0, γ0]
  have uq : l.κ.Under l.h (γ • ω) Q := Kind.Under.mono (fun θ m => (gauge θ m).trans ((mul_le_mul_of_nonneg_left (ux θ m) (by positivity)).trans (mul_assoc ..).ge)) (by positivity) g₂
  replace ux := ux.mono (by positivity) ((le_mul_of_one_le_left (by positivity) one₂).trans g₂)
  have l₃ := (le_mul_of_one_le_left e0 one₂).trans l₁
  have l₄ : e ≤ C * η := by grw [l₃, l₂]
  have roof : NearCommonModule l.κ l.h K ((module D.F J).twist o) (D.mod (has_tw l.ample has o)) (δ * η) := NearCommonModule.iso
    ((lift D.F).mapIso (X := rowsOf (has_tw l.ample has o)) (Y := twist (rowsOf has) o) (ObjectProperty.isoMk _ (cohTw E o)) ≪≫ liftTwist ..).symm
    ⟨_, (GrMod.twistF _ _ o).map u', (GrMod.twistF _ _ o).map v', fun n m =>
      ⟨⟨away_twist (away_lift D.F _) o _, away_twist (away_lift D.F _) o _, away_twist (away_lift D.F _) o _⟩, (main (dom_nat nef (by rw [mem_Icc] at m; omega))).2⟩⟩
  have ray {n} (m : n ∈ Icc 1 K) := ties (dom_nat (n := n) nef (by rw [mem_Icc] at m; omega))
  refine ⟨E, Q, IsNear.mono (K := K) ⟨has_tw l.ample has o, NearCommonModule.iso (cohTw E o).symm ⟨_, (GrMod.twistF _ _ o).map u, (GrMod.twistF _ _ o).map v, fun n m =>
      ⟨⟨away_twist inv o _, away_twist J.2 o _, away_twist has.inverts o _⟩, (ray m).2, (ray m).3⟩⟩, fun n m => (irreg_tw ..).trans_le (ray m).4⟩ l₄,
    ⟨near.1, (roof.trans (near.mono l₁).2).mono (by grw [← c₁]; linarith only), (near.mono (by grw [l₁, l₂])).3⟩, ux.mono γ0 l₂, uq.mono γ0 l₂, ?_, fun c d => ?_⟩
  · grw [first D op (mul_pos γ0 pos) tiny (fun y m => (pow_dvd_pow _ b.le_succ).trans (kill y m)) double (fun x p => by rw [smul_smul, ← mul_assoc]; exact firm _ (mul_pos p γ0)) _ dead
      (fun g d => (regular a₁ g d).trans l₃) (near.mono l₁) ux uq, ← mul_assoc, c₂]
  refine ⟨(main (d.of_le nef (mod_cast by omega))).1.trans (by gcongr; linarith only [c₁, γ0]), fun 𝔹 _ dom => ?_⟩
  have sum {M V : GrMod l.𝒜 (Spaces L)} (f : M ⟶ V) (k : ∀ {c}, Dom l.A (((K + (r + 2) : ℕ) : ℝ) • l.h) c → isoError (f.app (c + o)) ≤ δ * η) :
      |koszulHomologyLength₃ 𝔹 M (c + o) - koszulHomologyLength₃ 𝔹 V (c + o)| ≤ 2 ^ (r + 1) * ((r + 2) * (δ * η)) := by
    grw [abs_koszulHomologyLength_sub_le_sum_isoError f, sum_le_card_nsmul _ _ (δ * η) fun j m => add_right_comm c (j • 𝔹.h) o ▸
      k ((d.add ((dom.smul j.cast_nonneg).of_le nef (Nat.cast_le.2 (mem_range.1 m).le))).congr (by module) (by module))]; simp
  grw [← c₃]
  linarith only [(abs_le.1 (sum u' (main · |>.2.1))).1, (abs_le.1 (sum v' (main · |>.2.2))).2,
    he ▸ flaws W (by omega) D has (y := ρ) (o := o) 𝔹 dom (fun g d => (ties d).4) d (by norm_cast; omega)]

end FormsAsCovers.Summit.Prime.Lift.First
