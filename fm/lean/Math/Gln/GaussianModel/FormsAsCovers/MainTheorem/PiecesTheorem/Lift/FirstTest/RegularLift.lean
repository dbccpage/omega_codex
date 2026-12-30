import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.FirstTest.GradedModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.NearlyRegularModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.ConeSlicing

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift.First

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks Generic ZeroObject
open Language.Thick (coh)
open Transport.Frame (irreg)
open FormsAsCovers.Shear (tw)
open Robustness.Hodge (Idx coef_mem)
open ObjectProperty (homMk)
open FormsAsCovers.Summit.Far.Line (deltaRank flaw_eq_sum_ranks)
open Grand.GradedComplexes (Kills)
open scoped Grand.GradedComplexes

attribute [local instance] Abelian.hasFiniteBiproducts

section

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r N K : ℕ}
  {𝔸 : Axes 𝒜 r} (𝔹 : Axes 𝒜 r) {R L : Type} [Ring R] [Algebra ℚ R] [BigLength R] [Ring L] [BigLength L] {κ : Kind 𝒜} {h a b c : G} {X : 𝔸.Mod R} {e : ℝ}

local notation "𝒞" => ObjectProperty.FullSubcategory (Away R κ)

theorem away_sum {ι : Type} [Fintype ι] {M : ι → GrMod 𝒜 (Spaces R)} (k : ∀ i, Away R κ (M i)) : Away R κ (⨁ M) := fun a y o => by
  have := (k · a y o)
  have total (a) : ∑ i, (biproduct.π M i).app a ≫ (biproduct.ι M i).app a = 𝟙 _ := (GrMod.sum_app univ (fun i => biproduct.π M i ≫ biproduct.ι M i) a).symm.trans (GrMod.congr_app biproduct.total a)
  refine ⟨∑ i, (biproduct.π M i).app a ≫ inv ((M i).act (a - y.g) a y.x) ≫ (biproduct.ι M i).app _, ?_, ?_⟩
  · simp only [Preadditive.comp_sum, reassoc_of% GrMod.Hom.comm, IsIso.hom_inv_id_assoc, total]
  simp only [Preadditive.sum_comp, Category.assoc, ← GrMod.Hom.comm, IsIso.inv_hom_id_assoc, total]

instance : HasFiniteBiproducts 𝒞 := ⟨fun _ => ⟨fun M => hasBiproduct_of_total
  ⟨⟨_, away_sum (M · |>.2)⟩, fun i => homMk (biproduct.π (M · |>.obj) i), fun i => homMk (biproduct.ι (M · |>.obj) i), fun i j => ObjectProperty.hom_ext _ (by
    obtain rfl | n := eq_or_ne i j <;> simp [*])⟩ ((Away R κ).ι.map_injective (((Away R κ).ι.map_sum ..).trans biproduct.total))⟩⟩

def central (M : 𝒞) (x : Subring.center B) (m : x.1 ∈ 𝒜 (b - a)) : twist M a ⟶ twist M b := homMk <| GrMod.homMk (fun g => M.obj.act (g + a) (g + b) x) fun g k y o =>
  (Generic.act_comp M.obj (by rwa [add_sub_add_right_eq_sub]) ..).symm.trans
    ((congrArg _ (Subring.mem_center_iff.1 x.2 y).symm).trans (Generic.act_comp M.obj (by rwa [add_sub_add_left_eq_sub]) ..))

abbrev term (M : 𝒞) (c : G) (p : ℤ) : 𝒞 := ⨁ fun _ : Idx r p => twist M (c + p • 𝔹.h)

def dif (M : 𝒞) (c : G) (p : ℤ) : term 𝔹 M c p ⟶ term 𝔹 M c (p + 1) :=
  biproduct.matrix fun T U => central M (Koszul.coef 𝔹.cen U.1 T.1) (by convert coef_mem (𝔸 := 𝔹) U.1 T.1 using 2; module)

theorem dif_sq (M : 𝒞) (c p) : dif 𝔹 M c p ≫ dif 𝔹 M c (p + 1) = 0 := by
  classical
  refine biproduct.hom_ext' _ _ fun T => biproduct.hom_ext _ _ fun U => ?_
  have sq : ∑ V : Idx r (p + 1), Koszul.coef 𝔹.cen U.1 V.1 * Koszul.coef 𝔹.cen V.1 T.1 = 0 := by
    refine .trans (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ (fun V => Koszul.coef 𝔹.cen U.1 V * Koszul.coef 𝔹.cen V T.1) (fun V n => ?_) fun _ => rfl) ?_
    · exact mul_eq_zero_of_right _ (Koszul.coef_eq_zero _ fun e => n ⟨⟨V, by have := T.2; omega⟩, rfl⟩)
    simpa [-Koszul.d_d, Koszul.d_eq_sum, Pi.single_apply] using congrFun (Koszul.d_d 𝔹.cen (Pi.single T.1 (1 : Subring.center B))) U.1
  rw [dif, dif, Category.assoc, Category.assoc, biproduct.ι_matrix_assoc, biproduct.matrix_π, biproduct.lift_desc, comp_zero, zero_comp]
  refine (Away R κ).ι.map_injective (((Away R κ).ι.map_sum ..).trans (GrMod.hom_ext fun g => (GrMod.sum_app ..).trans (.trans ?_
    (congr(M.obj.act (g + (c + p • 𝔹.h)) (g + (c + (p + 1 + 1) • 𝔹.h)) $sq.1).trans (map_zero _)))))
  rw [AddSubmonoidClass.coe_finsetSum, map_sum]
  exact sum_congr rfl fun V _ => (Generic.act_comp M.obj (by convert coef_mem (𝔸 := 𝔹) V.1 T.1 using 2; module) ..).symm

theorem koszulLength_eq_sum_homology (M : 𝒞) (Φ : 𝒞 ⥤ Spaces L) [Φ.Additive] (V : GrMod 𝒜 (Spaces L)) (g) (i : ∀ a, Φ.obj (twist M a) ≅ V.obj (g + a))
    (k : ∀ a b x m, Φ.map (central M x m) ≫ (i b).hom = (i a).hom ≫ V.act _ _ x) :
    koszulHomologyLength₃ 𝔹 V (g + c) = ∑ p ∈ range (r + 2), homology (Φ.map (dif 𝔹 M c (p - 1))) (Φ.map (dif 𝔹 M c (p - 1 + 1))) := by
  have rank (p) : rank (Φ.map (dif 𝔹 M c p)) = deltaRank 𝔹 V p (p + 1) (g + (c + p • 𝔹.h)) (g + (c + (p + 1) • 𝔹.h)) := by
    rw [← rank_comp_mono _ (Φ.mapBiproduct _ ≪≫ biproduct.mapIso fun _ => i _).hom, ← rank_epi_comp (Φ.mapBiproduct _).inv]
    refine .trans (congrArg _ ?_) (rank_epi_comp (biproduct.mapIso fun _ => i _).hom _)
    refine biproduct.hom_ext' _ _ fun T => biproduct.hom_ext _ _ fun U => ?_
    simpa [-Functor.map_comp, Functor.mapBiproduct_hom, Functor.mapBiproduct_inv, ← Φ.map_comp_assoc, dif] using k ..
  refine (flaw_eq_sum_ranks ..).trans (sum_congr rfl fun p _ => ?_)
  rw [homology, rank, rank, len_congr (Φ.mapBiproduct _), len_biproduct]
  simp only [Function.comp_apply, len_congr (i _), sum_const, card_univ]
  rw [sub_add_cancel, sub_right_comm]; simp only [add_smul, sub_smul, one_smul, natCast_zsmul, ← add_assoc, ← add_sub_assoc, nsmul_eq_mul]

theorem sum_induction {Y : 𝔸.Mod R} (p : ℕ → 𝔸.Mod R → Prop) (zero : p 0 0) (step : ∀ n Z, p n Z → p (n + 1) (Y ⊞ Z)) (ι : Type) [Fintype ι] :
    ∃ (Z : _) (_ : Z ≅ ⨁ fun _ : ι => Y), p (Fintype.card ι) Z := by
  classical
  refine Fintype.induction_empty_option (P := fun ι _ => ∃ (Z : _) (_ : Z ≅ ⨁ fun _ : ι => Y), p (Fintype.card ι) Z) (fun α β _ e ⟨Z, i, k⟩ => ?_)
    ⟨0, ⟨0, 0, (isZero_zero _).eq_of_src .., biproduct.hom_ext _ _ nofun⟩, zero⟩ (fun α _ ⟨Z, i, k⟩ => ?_) ι
  · let _ := Fintype.ofEquiv β e.symm
    exact ⟨Z, i ≪≫ biproduct.whiskerEquiv (f := fun _ => Y) (g := fun _ => Y) e fun _ => .refl _, Fintype.card_congr e ▸ k⟩
  refine ⟨Y ⊞ Z, biprod.mapIso (.refl _) i ≪≫ ⟨biproduct.lift fun j => j.elim biprod.fst fun j => biprod.snd ≫ biproduct.π (fun _ : α => Y) j,
    biprod.lift (biproduct.π (fun _ => Y) none) (biproduct.lift fun j => biproduct.π (fun _ => Y) (some j)), biprod.hom_ext _ _ (by simp) (biproduct.hom_ext _ _ fun _ => by simp),
      biproduct.hom_ext _ _ fun j => by cases j <;> simp⟩, (Fintype.card_option (α := α)) ▸ step _ _ k⟩

theorem isRows_term [NeZero r] {A : Rich 𝔸} (am : IsAmple A h) (k : κ.Has h X) {p : ℤ} (pos : 0 ≤ e) (l : ∀ n ∈ Icc 1 K, irreg X (n • h + (c + p • 𝔹.h)) ≤ e) :
    IsRows 𝔸 κ h K (term 𝔹 (rowsOf k) c p).obj (2 ^ (r + 1) * e) := by
  let Y := (tw 𝔸 R (c + p • 𝔹.h)).obj X
  obtain ⟨Z, i, has, le⟩ := sum_induction (Y := Y) (ι := Idx r p) (fun s Z => κ.Has h Z ∧ ∀ n ∈ Icc 1 K, irreg Z (n • h) ≤ s * e)
    ⟨.zero (isZero_zero _), fun _ _ => (irreg_le_row ..).trans (by simp [(isSize_row _).zero])⟩ fun s Z z => ⟨(has_tw am k _).sum z.1, fun n m => by
      grw [irreg_ext (.biprod Y Z), z.2 n m, show irreg Y (n • h) ≤ e from le_trans (by simp [Y, irreg_eq, side]) (l n m)]; push_cast; linarith only⟩
  have : (Ordinary.spaces 𝔸 R [] 0).Additive := ⟨cohMap_add ..⟩
  refine ⟨Z, has, ⟨(Away R κ).ι.mapBiproduct _ ≪≫ biproduct.mapIso (fun _ => (cohTw X _).symm) ≪≫ ((Ordinary.spaces 𝔸 R [] 0).mapIso i ≪≫ (Ordinary.spaces 𝔸 R [] 0).mapBiproduct _).symm⟩,
    fun n m => ?_⟩
  grw [le n m, Fintype.card_subtype_le]; simp

end

variable (r N : ℕ) [NeZero r]

set_option maxHeartbeats 800000 in
theorem exists_koszulLength_module_le : ∃ K > (0 : ℕ), ∃ C ≥ (0 : ℝ), ∀ {l : Stage r} (𝔹) [Same l.𝔸 𝔹] {L : Type} [Ring L] [BigLength L] {T} {ν : l.Cx → ℝ} (F : Lifter T l.κ l.h N ν L), Suits l K ν →
    ∀ {X : l.Cx} (k : l.κ.Has l.h X) {c e}, (∀ n ≤ K, ∀ p ≤ r + 2, irreg X (n • l.h + c + p • 𝔹.h) ≤ e) → koszulHomologyLength₃ 𝔹 (module F (rowsOf k)) c ≤ C * e := by
  obtain ⟨K, K0, C, C0, exact⟩ := exists_exact r N
  obtain ⟨γ, eq⟩ : ∃ γ : ℝ, γ = 2 ^ (r + 1) * (r + 2) := ⟨_, rfl⟩
  have two : 2 ^ (r + 1) ≤ γ := eq ▸ le_mul_of_one_le_right (by positivity) (by norm_cast; omega)
  have one : 1 ≤ γ := (one_le_pow₀ one_le_two).trans two
  refine ⟨K + (r + 3) * (r + 1), by omega, (r + 2) * (C * ((r + 3) * (2 * (γ * γ)))), by positivity, fun {l} 𝔹 _ L _ _ T ν F s X k c e reg => ?_⟩
  have pos := (Frame.irreg_nonneg ..).trans (reg 0 (by omega) 0 (by omega))
  have coh (𝔹) [Same l.𝔸 𝔹] {X : l.Cx} {c e} (o : ∀ k < r + 2, irreg X (c + k • 𝔹.h) ≤ e) : koszulHomologyLength₃ 𝔹 (coh 0 X) c ≤ γ * e := by
    grw [defect_coh_le_sum_irreg, sum_le_card_nsmul _ _ e fun k m => o k (mem_range.1 m), eq]; simp [mul_assoc]
  let d := dif 𝔹 (rowsOf k) c
  have sq (p) : (d p).hom ≫ (d (p + 1)).hom = 0 := congr($(dif_sq 𝔹 (rowsOf k) c p).hom)
  have rows (p : ℤ) (o : 0 ≤ p ∧ p ≤ r + 2) := isRows_term 𝔹 (c := c) (p := p) (K := K + (r + 3) * (r + 1)) l.ample k pos fun n m => by
    lift p to ℕ using o.1
    rw [natCast_zsmul, ← add_assoc]; exact reg n (mem_Icc.1 m).2 p (by omega)
  have small {p n : ℕ} (o : p < r + 2) (m : n ≤ K + (r + 3) * (r + 1)) : homology ((d (p - 1)).hom.app (n • l.h)) ((d (p - 1 + 1)).hom.app _) ≤ γ * e := by
    refine le_trans ?_ (coh 𝔹 fun p o => reg n m p o.le)
    rw [koszulLength_eq_sum_homology 𝔹 (rowsOf k) ((Away _ _).ι ⋙ GrMod.eval _ _ (n • l.h)) (Thick.coh 0 X) (n • l.h) (fun _ => .refl _) fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm]
    refine single_le_sum (f := fun p : ℕ => homology ((d (p - 1)).hom.app (n • l.h)) ((d (p - 1 + 1)).hom.app _)) (fun p _ => ?_) (mem_range.2 o)
    rw [homology]; linarith only [rank_sylvester ((d (p - 1)).hom.app (n • l.h)) ((d (p - 1 + 1)).hom.app _),
      show rank ((d (p - 1)).hom.app (n • l.h) ≫ (d (p - 1 + 1)).hom.app _) = 0 from rank_eq_zero_iff.2 (GrMod.congr_app (sq _) _)]
  have terms (p : ℤ) {n : ℕ} (o : 0 ≤ p ∧ p ≤ r + 2) (m : 1 ≤ n ∧ n ≤ K + (r + 2) * (r + 1)) : koszulHomologyLength₃ l.ample.axes (term 𝔹 (rowsOf k) c p).obj (n • l.h) ≤ γ * (γ * e) := by
    obtain ⟨Y, -, ⟨i⟩, le⟩ := rows p o
    exact (koszulHomologyLength_eq_of_iso i).trans_le (coh _ fun j _ => (congrArg _ (add_smul n j l.h).symm).trans_le ((le _ (mem_Icc.2 ⟨by omega, by linarith⟩)).trans (by grw [two])))
  have cokers (p : ℕ) : p ≤ r + 2 → ∀ q : ℤ, q = p - 1 → ∀ n : ℕ, 1 ≤ n → n + p * (r + 1) ≤ K + (r + 2) * (r + 1) →
      koszulHomologyLength₃ l.ample.axes (cokernel (d q).hom) (n • l.h) ≤ (p + 1) * (2 * (γ * γ)) * e := by
    induction p with
    | zero =>
      rintro - q z n x y
      have : IsEmpty (Idx r q) := ⟨fun T => by have := T.2; omega⟩
      have zero : d q = 0 := biproduct.hom_ext' _ _ isEmptyElim
      rw [koszulHomologyLength_eq_of_iso (cokernelIsoOfEq (g := 0) congr(($zero).hom) ≪≫ cokernelZeroIsoTarget)]
      exact (terms _ (by omega) (by omega)).trans (by push_cast; linarith only [show 0 ≤ γ * γ * e by positivity])
    | succ p ih =>
      intro o q z n x y
      obtain rfl : q = p - 1 + 1 := by omega
      refine (defect_cokernel_le (𝔸 := l.ample.axes) _ _ (sq _) fun j _ => small (by omega) (by nlinarith)).trans ?_
      rw [← mul_assoc, ← eq]; push_cast
      exact (add_le_add_three (terms _ (by omega) (by omega)) (ih (by omega) _ rfl n x (by linarith)) le_rfl).trans (by linarith only)
  have le : γ * e ≤ (r + 3) * (2 * (γ * γ)) * e := mul_le_mul_of_nonneg_right (by nlinarith only [one, show 0 ≤ r * (γ * γ) by positivity]) pos
  rw [← zero_add c, koszulLength_eq_sum_homology 𝔹 (rowsOf k) (part T 0 ⋙ F.Λ) (module F (rowsOf k)) 0 (fun _ => F.Λ.mapIso (partTwist _ rfl)) fun a b x m => by
    rw [module_act F (by rwa [add_sub_add_left_eq_sub])]
    exact (F.Λ.map_comp ..).symm.trans ((congrArg _ (hom_ext fun _ => (act_cast (add_assoc ..) (add_assoc ..) _).trans
      (_ ≫= congrArg ((Thick.coh 0 X).act _ _) (T.central x).2.symm))).trans (F.Λ.map_comp ..))]
  refine (sum_le_card_nsmul _ _ (C * ((r + 3) * (2 * (γ * γ)) * e)) fun p m => ?_).trans (by simp only [card_range, nsmul_eq_mul]; push_cast; linarith only)
  rw [mem_range] at m
  have cut (p : ℤ) (o : 0 ≤ p ∧ p ≤ r + 2) : IsRows l.𝔸 l.κ l.h K (term 𝔹 (rowsOf k) c p).obj ((r + 3) * (2 * (γ * γ)) * e) :=
    let ⟨Y, a, b, k⟩ := rows p o; ⟨Y, a, b, fun n m => by grw [k n (Icc_subset_Icc_right (by omega) m), two, le]⟩
  refine exact l.ample.axes rfl F (s.mono K0 (by omega)) _ _ (sq _) (cut _ (by omega)) (cut _ (by omega)) fun n o => ?_
  rw [mem_Icc] at o
  have k (p) (m : p ≤ r + 2) (q e) := (cokers p m q e n o.1 (by nlinarith)).trans (show _ ≤ (r + 3) * (2 * (γ * γ)) * _ by gcongr ?_ * _ * _; norm_cast; omega)
  exact ⟨(small m (by omega)).trans le, k p m.le _ rfl, k (p + 1) m _ (by omega)⟩

theorem exists_chi : ∃ K > (0 : ℕ), ∃ C ≥ (0 : ℝ), ∀ (l : Stage r) (𝔹) [Same l.𝔸 𝔹], 𝔹.h = l.h → ∀ {M : l.Mod} {Q : l.Cx} {η}, IsNear l.κ l.h K M Q η →
    (∀ c, Dom l.A ((K : ℝ) • l.h) c → koszulHomologyLength₃ 𝔹 M c ≤ η) → ∀ c ∈ l.window 3, |Q.obj.chi c - len (M.obj c)| ≤ C * η := by
  obtain ⟨K, pos, D, D0, short⟩ := exists_full r
  obtain ⟨N, bare, big⟩ := ((exists_bare r (K + 3)).and (eventually_ge_atTop 1)).exists
  have c0 := cost_twist_constant_pos r (3 : ℕ)
  refine ⟨K + 3 + N, by omega, cost r (3 : ℕ) * (D * N) + N, by positivity, fun l 𝔹 _ eq M Q η near reg c o => ?_⟩
  have nef := l.ample.nef
  have dom {c} {n : ℕ} (x : c ∈ l.A.nef) (y : n • l.h - c ∈ l.A.nef) : Dom l.A ((n : ℝ) • l.h) c := Nat.cast_smul_eq_nsmul ℝ n l.h ▸ ⟨add_mem (nsmul_mem nef _) x, y⟩
  have η0 := koszulHomologyLength_nonneg₂.trans (reg _ (dom (nsmul_mem nef 0) (nef_sub nef)))
  have le : η ≤ N * η := le_mul_of_one_le_left η0 (mod_cast big)
  obtain ⟨E, bare⟩ := bare l 𝔹 eq M
  obtain ⟨Z, u, v, k⟩ := bare.near
  replace k {c} (x : c ∈ l.A.nef) (y) := (k c x y).imp_right (· η fun n _ => ⟨reg _ (dom (nsmul_mem nef _) (nef_sub nef)),
    reg _ (dom (add_mem x (nsmul_mem nef _)) (by convert add_mem y (nef_sub (m := n) (n := N) nef) using 1; module))⟩)
  replace k {c} (x y) := And.intro (isoError_eq_zero_iff.2 (@k c x y).1) (@k c x y).2
  have convex : c ∈ l.A.nef := by simpa using add_mem o.1 nef
  let κ : Kind l.𝒜 := ⟨∅, ∅, ∅⟩
  have has (X : l.Cx) : κ.Has l.h X := ⟨squeeze_zero (fun _ => thin_nonneg ..) (fun _ => thin_le_of le_rfl nofun) tendsto_const_nhds, nofun, nofun⟩
  have zero (a) : len ((coh 0 (0 : l.Cx)).obj a) = 0 := ((len_le_row ..).trans (isSize_row a).zero.le).antisymm (len_nonneg _)
  have add {X Y Z : l.Cx} (t : IsExt X Y Z) : Y.obj.chi c = X.obj.chi c + Z.obj.chi c := Large.chi_add (FinPart.isExt_iff.1 t) X.2 Z.2 c
  have main := short { l with κ } ⟨nofun, nofun⟩ (M := coh 0 (0 : l.Cx)) (V := M) (W := M) (X := 0) (Y := Q) (Z := E) (t := fun X => X.obj.chi c / cost r (3 : ℕ)) (η := N * η)
    ⟨0, 𝟙 _, by simp, fun n _ => by simpa [zero] using η0.trans le⟩
    (isNear_rows (has _) (.refl _) (η0.trans le) fun _ _ => (irreg_le_row ..).trans ((isSize_row _).zero.trans_le (η0.trans le)))
    (have x := near.mono (N := K) le; let ⟨_, u, v, p⟩ := x.roof; ⟨has _, ⟨_, u, v, fun n m => ⟨⟨nofun, nofun, nofun⟩, (p n m).2⟩⟩, x.irreg⟩)
    (have k {n} (m : n ∈ Icc 1 K) := k (nsmul_mem nef n) (nef_sub nef (by rw [mem_Icc] at m; omega))
     ⟨has _, ⟨_, u, v, fun n m => ⟨⟨nofun, nofun, nofun⟩, (k m).1.trans_le (η0.trans le), (le_add_of_nonneg_right (Frame.irreg_nonneg ..)).trans (k m).2⟩⟩,
      fun n m => (le_add_of_nonneg_left (isoError_nonneg _)).trans (k m).2⟩)
    fun _ => ⟨fun _ _ _ t _ _ _ => by simp only [add t, add_div], fun {X Y Z W D} t s _ _ _ _ => by
      rw [← sub_div, ← sub_div, abs_div, abs_of_pos c0, div_le_iff₀' c0, add_zero, add t, add s]
      exact le_trans (by simpa using Frame.abs_chi_le_row D c) (row_le nef (dom convex o.2) D)⟩
  rw [show (0 : l.Cx).obj.chi c = 0 by linarith only [add (ext_self Q)], zero_div, sub_zero, ← sub_div, abs_div, abs_of_pos c0, div_le_iff₀' c0] at main
  obtain ⟨a, b⟩ := k convex (nef_trans (nef_sub nef) o.2)
  have last := abs_le.1 (Frame.abs_chi_le E c)
  rw [isoError_eq] at a b; rw [abs_le] at main ⊢
  constructor <;> linarith only [a, b, last.1, last.2, main.1, main.2, rank_le_src (u.app c), rank_le_tgt (u.app c), rank_le_src (v.app c), rank_le_tgt (v.app c)]

variable {r} in
structure Data (l : Stage r) (W : ℕ) (L : Type) [Ring L] [BigLength L] where
  h : l.G
  ample : IsAmple l.A h
  le : l.h - h ∈ l.A.nef
  T : Halves l.𝒜
  ν : l.Cx → ℝ
  F : Lifter T l.κ h N ν L
  suits : Suits { l with h, ample } W ν
  has {X : l.Cx} : l.κ.Has l.h X → l.κ.Has h X
  even {s} : s ∈ l.κ.U → T.ev s ∈ l.κ.U

variable {r N} {l : Stage r} {W : ℕ} {L : Type} [Ring L] [BigLength L]

theorem Data.small (D : Data N l W L) {x : ℝ} (pos : 0 < x) (le : x ≤ W) : l.κ.Small l.A (x⁻¹ • l.h) := Kind.Small.mono (θ := (W : ℝ)⁻¹)
  ⟨fun y m => ((D.suits.1.1 y m).add (Dom.zero (l.A.nef.smul_mem (r := (W : ℝ)⁻¹) (by positivity) D.le))).congr (by dsimp only; module) (add_zero _), D.suits.1.2⟩ l.ample.nef (inv_anti₀ pos le)

theorem Data.dom (D : Data N l W L) {x y : ℝ} {c} (d : Dom l.A (x • l.h) c) {n : ℕ} (le : n + x ≤ y) : Dom l.A (y • l.h) (n • D.h + c) :=
  have k : Dom l.A (n • l.h) (n • D.h) := ⟨add_mem (nsmul_mem l.ample.nef n) (nsmul_mem D.ample.nef n), nsmul_sub l.h D.h n ▸ nsmul_mem D.le n⟩
  (show Dom l.A ((n + x) • l.h) _ from (k.add d).congr (by module) rfl).of_le l.ample.nef le

theorem Data.len (D : Data N l W L) {X : l.Cx} (k : l.κ.Has l.h X) {x y η : ℝ} {c} (reg : ∀ g, Dom l.A (y • l.h) g → irreg X g ≤ η) (d : Dom l.A (x • l.h) c) (le : N + x ≤ y) :
    |len ((module D.F (rowsOf k)).obj c) - D.ν ((tw _ _ c).obj X)| ≤ N * η := len_lift D.F D.ample (D.has k) fun n m => reg _ (D.dom d (by grw [(mem_Icc.1 m).2, le]))

theorem dom_window {c n} (o : c ∈ l.window n) : Dom l.A ((n : ℝ) • l.h) c :=
  Nat.cast_smul_eq_nsmul ℝ n l.h ▸ ⟨add_mem (nsmul_mem l.ample.nef _) (by simpa using add_mem o.1 l.ample.nef), o.2⟩

theorem Data.size (D : Data N l W L) {X : l.Cx} (k : l.κ.Has l.h X) {x : ℝ} {c} (d : Dom l.A (x • l.h) c) : RamanujanBound.len ((module D.F (rowsOf k)).obj c) ≤ N * (cost r (N + x) * size l.h X) :=
  (D.F.le _).trans ((sum_le_card_nsmul _ _ (cost r (N + x) * Transport.size l.h X) fun i m =>
    (len_le_row 0 (i • D.h + c) X).trans (row_le l.ample.nef (D.dom d (by grw [(mem_Icc.1 m).2])) X)).trans (by simp))

theorem Data.thick (D : Data N l W L) {X : l.Cx} (k : l.κ.Has l.h X) {x : ℝ} {c g s} (d : Dom l.A (x • l.h) c) (u : s ∈ l.κ.U) (m : s ∈ l.𝒜 g) :
    RamanujanBound.len ((module D.F (rowsOf k)).obj (c + g)) ≤ rank ((module D.F (rowsOf k)).act c (c + g) s) + N * (cost r (N + x) * thin l.κ.U l.h g X) := by
  have o : s ∈ l.𝒜 (c + g - c) := by rwa [add_sub_cancel_left]
  rw [module_act D.F o]
  exact coker_lift D.F (First.even D.T (rowsOf k) o) fun i p => coker_rows (X := X) (c := i • D.h + c) (b := i • D.h + (c + g)) (x := D.T.ev s) l.ample.nef (D.dom d (by grw [(mem_Icc.1 p).2]))
    (D.even u) (D.T.ev_mem m) (add_assoc ..)

variable (r N) in
theorem exists_flaws : ∃ K : ℕ, ∃ C ≥ (0 : ℝ), ∀ W ≥ K, ∀ {l : Stage r} {L : Type} [Ring L] [BigLength L] (D : Data N l W L) {X : l.Cx} (k : l.κ.Has l.h X) {x y η : ℝ} {c o} (𝔹) [Same l.𝔸 𝔹],
    Dom l.A l.h 𝔹.h → (∀ g, Dom l.A (y • l.h) g → irreg X (g + o) ≤ η) → Dom l.A (x • l.h) c → K + (x + (r + 2)) ≤ y → koszulHomologyLength₃ 𝔹 (module D.F (rowsOf k)) (c + o) ≤ C * η := by
  obtain ⟨K, p, C, z, flaws⟩ := exists_koszulLength_module_le r N
  refine ⟨K, C, z, fun W wide l L _ _ D X k x y η c o 𝔹 _ dom reg d le => ?_⟩
  refine flaws (l := { l with h := D.h, ample := D.ample }) 𝔹 D.F (D.suits.mono p wide) (D.has k) fun i a p b => (congrArg _ (by dsimp only; module)).trans_le (reg (i • D.h + (c + p • 𝔹.h)) ?_)
  exact D.dom (x := x + (r + 2)) ((d.add ((dom.smul p.cast_nonneg).of_le l.ample.nef (Nat.cast_le.2 b))).congr (by module) (by module)) (by grw [a, le])

variable (r N) in
theorem exists_lift (K : ℕ) : ∃ C ≥ (1 : ℝ), ∃ w : ℝ, ∀ᶠ W : ℕ in atTop, ∀ {l : Stage r} {L : Type} [Ring L] [Algebra ℚ L] [BigLength L] (D : Data N l W L) {X : l.Cx} (k : l.κ.Has l.h X) {η y},
    (∀ g, Dom l.A (w • l.h) g → irreg X g ≤ η) → Dom l.A (C⁻¹ • l.h) y.g → Kills y (𝟙 X.obj) → ∃ Q : l.𝔸.Mod L, IsNear l.κ l.h K (module D.F (rowsOf k)) Q (C * η) ∧
      Kills y (𝟙 Q.obj) ∧ (∀ θ ∈ Set.Icc 0 1, l.κ.gauge l.h θ Q ≤ C * l.κ.gauge l.h θ X) ∧ ∀ c ∈ l.window 3, |Q.obj.chi c - D.ν ((tw _ _ c).obj X)| ≤ C * η := by
  obtain ⟨K₁, C₁, z₁, flaws⟩ := exists_flaws r N
  obtain ⟨K₂, p₂, C₂, z₂, chi⟩ := exists_chi r
  obtain ⟨n, round, big⟩ := ((eventually_round r (K + K₂)).and (eventually_gt_atTop (K + K₂ + 3))).exists
  have c0 := cost_twist_constant_pos r (N + n)
  obtain ⟨C, ⟨l₁, l₂⟩, l₃, l₄⟩ := (((eventually_ge_atTop (n : ℝ)).and (eventually_ge_atTop (n * C₁))).and ((eventually_ge_atTop (n * (N * cost r (N + n)))).and
    (eventually_ge_atTop (C₂ * (n * C₁) + N)))).exists
  have one : (1 : ℝ) ≤ n := mod_cast by omega
  refine ⟨C, one.trans l₁, K₁ + N + (n + (r + 2)), (eventually_ge_atTop (K₁ + n)).mono fun W wide l L _ _ _ D X k η y reg tiny kills => ?_⟩
  have nef := l.ample.nef
  have η0 := (Frame.irreg_nonneg ..).trans (reg 0 (.zero (l.A.nef.smul_mem (by positivity) nef)))
  replace flaws {c} (d : Dom l.A ((n : ℝ) • l.h) c) : koszulHomologyLength₃ l.ample.axes (module D.F (rowsOf k)) c ≤ C₁ * η := by
    simpa only [add_zero] using flaws W (by omega) D k (o := 0) l.ample.axes (.refl nef) (by simpa only [add_zero] using reg) d (y := K₁ + N + (n + (r + 2))) (by norm_cast; omega)
  let l' : Stage r := ⟨⟨l.A, ⟨L⟩⟩, l.moves, l.h, l.ample, { l.κ with kill := insert y l.κ.kill }⟩
  have small := D.small (x := n) (by positivity) (mod_cast by omega)
  have dead (z) (o : z ∈ insert y l.κ.kill) := kill_lift D.F (M := rowsOf k) fun _ _ =>
    act_kill (κ := { l.κ with kill := insert y l.κ.kill }) (h := l.h) (X := X) ⟨k.1, Set.forall_mem_insert.2 ⟨kills_iff.1 kills, k.2⟩, k.3⟩ o
  have away := away_lift D.F (rowsOf k)
  have size (c) (o : c ∈ l.window n) := D.size k (dom_window o)
  have thick {c g s} (o : c ∈ l.window n) := D.thick k (g := g) (s := s) (dom_window o)
  have lens {c} (o : c ∈ l.window 3) := D.len k reg (dom_window o) (by norm_cast; omega)
  generalize module D.F (rowsOf k) = M at flaws dead away size thick lens ⊢
  obtain ⟨Q, near, gauge⟩ := round l' l.ample.axes rfl ⟨Set.forall_mem_insert.2 ⟨tiny.of_le nef (inv_anti₀ (by positivity) l₁), small.1⟩, small.2⟩ (fun y m => nef_trans D.le (D.suits.2 y m))
    (M := M) (m := N * (cost r (N + n) * Transport.size l.h X)) (ω := fun θ => N * (cost r (N + n) * thin l.κ.U l.h (θ • l.h) X)) (η := C₁ * η) away dead
    (fun i o => flaws (dom_window (l := l) (nsmul_between nef o))) size (by simpa using (k.thick.const_mul (cost r (N + n))).const_mul (N : ℝ))
    fun θ => ⟨mul_nonneg N.cast_nonneg (mul_nonneg c0.le (thin_nonneg ..)), fun s u m c o _ => thick o u m⟩
  have first := near.mono (N := K) (δ := C * η) (by grw [← mul_assoc, l₂])
  refine ⟨Q, ⟨⟨near.has.1, fun z o => near.has.2 z (.inr o), near.has.3⟩, first.2, first.3⟩, kills_iff.2 (near.has.2 y (.inl rfl)), fun θ o => (gauge θ o).trans ?_, fun c o => ?_⟩
  · have := l.κ.gauge_nonneg (h := l.h) (X := X) o.1
    grw [← l₃, Kind.gauge]; linarith only
  have a := abs_le.1 <| chi l' l.ample.axes rfl (near.mono le_rfl) (fun c d => (flaws (d.of_le nef (mod_cast by omega))).trans (le_mul_of_one_le_left (by positivity) one)) c o
  have b := abs_le.1 (lens o)
  grw [← l₄, abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2]

end FormsAsCovers.Summit.Prime.Lift.First
