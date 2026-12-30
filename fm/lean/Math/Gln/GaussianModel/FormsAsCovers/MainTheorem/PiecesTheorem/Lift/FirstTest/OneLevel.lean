import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.FirstTest.NearlyAdditiveValue
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.FirstTest.RegularLift

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift.First

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks Generic ZeroObject
open Language.Thick (coh)
open Transport.Frame (irreg)
open FormsAsCovers.Shear (tw)
open Products.Rough (twisting)
open ObjectProperty (homMk)
open Grand.GradedComplexes (Kills)
open scoped Grand.GradedComplexes

section

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r K j : ℕ} [NeZero r]
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {A : Rich 𝔸} {h : G} {X Y : 𝔸.Mod R} {κ : Kind 𝒜} {M V : GrMod 𝒜 (Spaces R)} {x y : ℝ}

theorem has_of {z} (kill : ∀ y ∈ κ.kill, z ∣ y) (k : κ.loose.Has h X ∧ Kills z (𝟙 X.obj)) : κ.Has h X := ⟨k.1.1, fun y m => kills_iff.1 (k.2.of_dvd (kill y m)), k.1.3⟩

theorem dom_pow {z : Form 𝒜} (d : Dom A (x • h) z.g) (b : ℕ) : Dom A ((b * x) • h) (z ^ b).g := (d.smul b.cast_nonneg).congr (mul_smul ..).symm (by simp [Nat.cast_smul_eq_nsmul])

theorem Short.mono {W} (k : Short h K M V W x) (l : x ≤ y) : Short h K M V W y := let ⟨f, g, z, k⟩ := k; ⟨f, g, z, fun n m => by grw [← l]; exact k n m⟩

theorem near_iso (k : IsNear κ h K M X x) (i : M ≅ V) : IsNear κ h K V X x := ⟨k.1, (k.2.symm.iso i).symm, k.3⟩

theorem near_zero (a : Away R κ M) (l : ∀ n ∈ Icc 1 K, len (M.obj (n • h)) ≤ x) : IsNear κ h K M (0 : 𝔸.Mod R) x :=
  have z : κ.Has h (0 : 𝔸.Mod R) := .zero (isZero_zero _)
  have p n m := (len_nonneg _).trans (l n m)
  ⟨z, ⟨M, 𝟙 _, 0, fun n m => ⟨⟨a _, a _, z.inverts _⟩, (isoError_eq_zero_iff.2 inferInstance).trans_le (p n m), by
    grw [isoError_eq, l n m, len_le_row]; simp [(isSize_row _).zero]⟩⟩, fun n m => (irreg_le_row ..).trans ((isSize_row _).zero.trans_le (p n m))⟩

theorem near_sum (k : IsNear κ h K M X x) (l : IsNear κ h K V Y y) : IsNear κ h K (M ⊞ V) (X ⊞ Y) (x + y) := by
  obtain ⟨⟨Z, u, v, p⟩, Z', u', v', q⟩ := And.intro k.2 l.2
  have : (Ordinary.spaces 𝔸 R [] 0).Additive := ⟨cohMap_add ..⟩
  have := preservesBinaryBiproducts_of_preservesBiproducts (Ordinary.spaces 𝔸 R [] 0)
  have total (M V : GrMod 𝒜 (Spaces R)) (a) := GrMod.congr_app (biprod.total (X := M) (Y := V)) a
  have inv {M V : GrMod 𝒜 (Spaces R)} {a} (p : κ.Inverts M a) (q : κ.Inverts V a) : κ.Inverts (M ⊞ V) a := fun z o => by
    have := p z o; have := q z o
    refine ⟨(biprod.fst : M ⊞ V ⟶ _).app a ≫ inv (M.act (a - z.g) a z.x) ≫ (biprod.inl : _ ⟶ M ⊞ V).app _ +
      (biprod.snd : M ⊞ V ⟶ _).app a ≫ inv (V.act (a - z.g) a z.x) ≫ (biprod.inr : _ ⟶ M ⊞ V).app _, ?_, ?_⟩
    · simp only [Preadditive.comp_add, reassoc_of% GrMod.Hom.comm, IsIso.hom_inv_id_assoc]; exact total ..
    simp only [Preadditive.add_comp, Category.assoc, ← GrMod.Hom.comm, IsIso.inv_hom_id_assoc]; exact total ..
  have error {Z Z' M V : GrMod 𝒜 (Spaces R)} (u : Z ⟶ M) (v : Z' ⟶ V) (a) : isoError ((biprod.map u v).app a) = isoError (u.app a) + isoError (v.app a) := by
    have := preservesBinaryBiproducts_of_preservesBiproducts (GrMod.eval 𝒜 (Spaces R) a)
    let i := (GrMod.eval 𝒜 (Spaces R) a).mapBiprod
    have e : (biprod.map u v).app a ≫ (i M V).hom = (i Z Z').hom ≫ biprod.map (u.app a) (v.app a) := by
      refine biprod.hom_ext _ _ ?_ ?_ <;> simp [i, Functor.mapBiprod_hom, -GrMod.comp_app, ← GrMod.comp_app]
    have len (M V : GrMod 𝒜 (Spaces R)) : len ((M ⊞ V).obj a) = len (M.obj a) + len (V.obj a) := (len_congr (i M V)).trans (len_biprod ..)
    simp only [isoError_eq, len]; rw [← rank_comp_mono _ (i M V).hom, e, rank_epi_comp, rank_biprod_map]; ring
  exact ⟨k.1.sum l.1, NearCommonModule.iso ((Ordinary.spaces 𝔸 R [] 0).mapBiprod X Y).symm ⟨Z ⊞ Z', biprod.map u u', biprod.map v v', fun n m => have p := p n m; have q := q n m
    ⟨⟨inv p.1.1 q.1.1, inv p.1.2.1 q.1.2.1, inv p.1.2.2 q.1.2.2⟩, (error ..).trans_le (add_le_add p.2.1 q.2.1), (error ..).trans_le (add_le_add p.2.2 q.2.2)⟩⟩,
    fun n m => (irreg_ext (.biprod X Y) _).trans (add_le_add (k.3 n m) (l.3 n m))⟩

theorem nonempty_sum {L : Type} [Ring L] [BigLength L] {T g N} {ν : 𝔸.Mod R → ℝ} (F : Lifter T κ g N ν L) (k : κ.Has h X) (k' : κ.Has h Y) :
    Nonempty (module F (rowsOf k) ⊞ module F (rowsOf k') ≅ module F (rowsOf (k.sum k'))) := by
  let b : BinaryBicone (rowsOf k) (rowsOf k') := ⟨rowsOf (k.sum k'), homMk (cohMap biprod.fst), homMk (cohMap biprod.snd), homMk (cohMap biprod.inl), homMk (cohMap biprod.inr),
    ObjectProperty.hom_ext _ ((cohMap_comp ..).symm.trans (by simp)), ObjectProperty.hom_ext _ ((cohMap_comp ..).symm.trans (by simp)),
    ObjectProperty.hom_ext _ ((cohMap_comp ..).symm.trans (by simp)), ObjectProperty.hom_ext _ ((cohMap_comp ..).symm.trans (by simp))⟩
  have total : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 _ := ObjectProperty.hom_ext _ (by simpa only [cohMap_add, cohMap_comp, cohMap_id] using! congrArg cohMap (biprod.total (X := X) (Y := Y)))
  have key (Φ : _ ⥤ GrMod 𝒜 (Spaces L)) [Φ.Additive] : Φ.obj (rowsOf k) ⊞ Φ.obj (rowsOf k') ≅ Φ.obj b.pt :=
    (biprod.uniqueUpToIso _ _ (isBinaryBilimitOfTotal (Φ.mapBinaryBicone b) (by simpa only [Φ.map_add, Φ.map_comp, Φ.map_id] using! congrArg Φ.map total))).symm
  exact ⟨key (lift F)⟩

theorem near_twist (k : IsNear κ h (K + j) M X x) (am : IsAmple A h) : IsNear κ h K (M.twist (j • h)) ((tw 𝔸 R (j • h)).obj X) x := by
  obtain ⟨Z, u, v, p⟩ := k.2
  have mem {n} (m : n ∈ Icc 1 K) : n + j ∈ Icc 1 (K + j) := by rw [mem_Icc] at *; omega
  have inv {M : GrMod 𝒜 (Spaces R)} {a g} (k : κ.Inverts M (a + g)) : κ.Inverts (M.twist g) a := fun y o => show IsIso (M.act (a - y.g + g) (a + g) y.x) from sub_add_eq_add_sub a y.g g ▸ k y o
  refine ⟨has_tw am k.1 _, NearCommonModule.iso (cohTw X _).symm ⟨_, (GrMod.twistF 𝒜 _ _).map u, (GrMod.twistF 𝒜 _ _).map v, fun n m => ?_⟩, fun n m => (irreg_tw ..).trans_le (add_smul n j h ▸ k.3 _ (mem m))⟩
  have p := add_smul n j h ▸ p _ (mem m)
  exact ⟨⟨inv p.1.1, inv p.1.2.1, inv p.1.2.2⟩, p.2⟩

end

variable {r N W K b : ℕ} [NeZero r] {l : Stage r} {L : Type} [Ring L] [Algebra ℚ L] [BigLength L] (D : Data N l W L) {X Y Z : l.Cx} {w η ε : ℝ} {ω : ℝ → ℝ}

abbrev Data.mod (k : l.κ.Has l.h X) := module D.F (rowsOf k)

theorem Data.short (t : IsExt X Y Z) (x y z) (reg : ∀ E ∈ [X, Y, Z], ∀ g, Dom l.A (w • l.h) g → irreg E g ≤ η) (le : N + K ≤ w) :
    Short l.h K (D.mod (X := X) x) (D.mod (X := Y) y) (D.mod (X := Z) z) (3 * N * η) := by
  have ⟨f, q, tri⟩ := t
  let u : rowsOf x ⟶ rowsOf y := homMk (cohMap f)
  let v : rowsOf y ⟶ rowsOf z := homMk (cohMap q)
  have zero : cohMap f ≫ cohMap q = 0 := GrMod.hom_ext (app_comp_app tri)
  refine ⟨(lift D.F).map u, (lift D.F).map v, by rw [← Functor.map_comp, show u ≫ v = 0 from ObjectProperty.hom_ext _ zero, Functor.map_zero], fun n m => ?_⟩
  have d := dom_nat l.ample.nef (mem_Icc.1 m).2
  generalize n • l.h = c at d
  have row (E o i) (m : i ∈ Icc 1 N) := reg E o _ (D.dom (n := i) d (by grw [(mem_Icc.1 m).2, le]))
  have onto (i m) : RamanujanBound.len ((coh 0 Z).obj (i • D.h + c)) - rank ((cohMap q).app (i • D.h + c)) ≤ η :=
    (sub_le_iff_le_add'.2 (coker_le tri _)).trans ((Frame.len_le_irreg one_ne_zero ..).trans (row X (by simp) i m))
  have a : |RamanujanBound.len ((part D.T c ⋙ D.F.Λ).obj ⟨_, away_coker u.hom x.inverts y.inverts⟩) - D.ν ((tw _ _ c).obj Z)| ≤ N * η :=
    D.F.rows (a := c) (e := η) (away_part (away_coker _ x.inverts y.inverts) _) ((GrMod.twistF _ _ c).map (cokernel.desc _ _ zero) ≫ (cohTw Z c).inv)
    (away_coker _ x.inverts y.inverts) (D.has (has_tw l.ample z c)) fun i m => ⟨by
      grw [(rank_comp ..).2.2.2, isoError_eq_zero_iff.2 (inferInstance : IsIso ((cohTw Z c).inv.app _))]
      change isoError ((cokernel.desc _ _ zero).app (i • D.h + c)) + 0 ≤ _
      rw [isoError_eq, desc_eq, len_coker]; linarith only [onto i m, len_tri tri (i • D.h + c)], (irreg_tw ..).trans_le (row Z (by simp) i m)⟩
  have add := (D.suits.firm 0).add (t.map (tw _ _ c)) (D.has (has_tw l.ample x c)) (D.has (has_tw l.ample y c)) (D.has (has_tw l.ample z c))
  have len {E} (k o) := abs_le.1 (D.len (X := E) k (reg E o) d le)
  obtain ⟨p, s, o⟩ := And.intro (len x (by simp)) (And.intro (len y (by simp)) (len z (by simp)))
  have e : rank (((lift D.F).map u).app c) = RamanujanBound.len ((D.mod y).obj c) - _ := rank_lift D.F u c
  have k : RamanujanBound.len ((D.mod z).obj c) ≤ rank (((lift D.F).map v).app c) + N * η := coker_lift D.F ((part D.T c).map v) onto
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [(abs_le.1 a).2, p.1, p.2, s.1, s.2, o.1, o.2, e, k, add]

structure IsPaired (l : Stage r) (ν : l.Cx → ℝ) (z : Form l.𝒜) (s : l.𝔸.Mod L → ℝ) (s' : l.Cx → ℝ) : Prop where
  firm : ∃ B > 0, ∀ ω, IsFirm l.κ l.h (s · / B) ω 0
  add : l.κ.IsAdditive l.h s'
  chain {δ : ℝ} : 0 < δ → Dom l.A (δ • l.h) z.g → ∃ (k : ℕ) (y : ℕ → Form l.𝒜) (d : ℕ → l.G), 0 < k ∧ (∀ i, (y i).g = d (i + 1) - d i) ∧ (∀ i ≤ k, Dom l.A ((2 * δ) • l.h) (d i)) ∧
    z ∣ ∏ i ∈ range k, y i ∧ ∀ i b : ℕ, ∃ f : l.G →₀ ℝ, ↑f.support ⊆ l.window 3 ∧ (∀ E, l.κ.Has l.h E → Kills (y i ^ b) (𝟙 E.obj) → s E = f.sum fun a x => x * E.obj.chi a) ∧
      ∀ E, l.κ.Has l.h E → Kills (y i ^ b) (𝟙 E.obj) → s' E = f.sum fun a x => x * ν ((tw _ _ a).obj E)

structure IsDouble (l : Stage r) (ν : l.Cx → ℝ) (z : Form l.𝒜) (t : l.𝔸.Mod L → ℝ) (τ : l.Cx → ℝ) : Prop where
  left {E} : l.κ.Has l.h E → twisting ℝ l.h ((.X - .C 1) ^ (r + 1)) (fun g => t ((tw _ _ g).obj E)) = 0
  right {E} : l.κ.Has l.h E → twisting ℝ l.h ((.X - .C 1) ^ (r + 1)) (fun g => τ ((tw _ _ g).obj E)) = 0
  near {ε : ℝ} : 0 < ε → ∃ (n : ℕ) (s s' : ℕ → _), (∀ i, IsPaired l ν z (s i) (s' i)) ∧ (∀ E, l.κ.Has l.h E → |t E - ∑ i ∈ range n, s i E| ≤ ε * size l.h E) ∧
    ∀ E, l.κ.Has l.h E → |τ E - ∑ i ∈ range n, s' i E| ≤ ε * size l.h E

def Data.Agree (K b : ℕ) (w : ℝ) (T : Set l.Cx) (s : l.𝔸.Mod L → ℝ) (s' : l.Cx → ℝ) (E : l.Cx) : Prop := ∃ (o : List l.Cx) (C : ℝ), ∀ ⦃F δ⦄, IsSmoothing l.h l.κ b F →
  (∀ Y ∈ o, Y ∈ T → ∀ g, Dom l.A (w • l.h) g → irreg (F Y) g ≤ δ) → ∀ k Q, IsNear l.κ l.h K (D.mod (X := F E) k) Q δ → |s Q - s' (F E)| ≤ C * δ

variable (r N) in
theorem exists_agree : ∃ K : ℕ, ∃ w : ℝ, ∀ b : ℕ, ∀ δ > 0, ∀ᶠ W : ℕ in atTop, ∀ {l : Stage r} {L : Type} [Ring L] [Algebra ℚ L] [BigLength L] (D : Data N l W L) {z ω η p T E},
    Ruler.Splits ⟨l.κ, l.h, z, ω, η, l.ample, p⟩ δ T E → Dom l.A ((W : ℝ)⁻¹ • l.h) z.g → (∀ y ∈ l.κ.kill, z ^ b ∣ y) → ∀ {s s' : ℕ → _}, (∀ i, IsPaired l D.ν z (s i) (s' i)) →
      ∀ n, D.Agree K b w T (∑ i ∈ range n, s i ·) (∑ i ∈ range n, s' i ·) E := by
  obtain ⟨K, K0, C₁, -, short⟩ := exists_full r
  obtain ⟨C, one, w, round⟩ := exists_lift r N K
  refine ⟨K, max w (N + K), fun b δ pos => ?_⟩
  have small (x) {y : ℝ} (p : 0 < y) := (tendsto_inv_atTop_nhds_zero_nat.const_mul x).eventually_le_const (show x * 0 < y by simpa)
  filter_upwards [round, eventually_ge_atTop K, small 2 pos, small (4 * b) (y := C⁻¹) (by positivity)] with W round l₀ l₁ l₂ l L _ _ _ D z ω η p T E ⟨_, mem, split⟩ tiny kill s s' paired n
  induction n with
  | zero => exact ⟨[], 0, by simp⟩
  | succ n ih => ?_
  suffices D.Agree K b (max w (N + K)) T (s n) (s' n) E by
    obtain ⟨⟨o, C, k⟩, o', C', k'⟩ := And.intro ih this
    refine ⟨o ++ o', C + C', fun F δ f reg has Q near => ?_⟩
    simp only [sum_range_succ]; rw [List.forall_mem_append] at reg
    grw [add_sub_add_comm, abs_add_le, k f reg.1 has Q near, k' f reg.2 has Q near, add_mul]
  have nef := l.ample.nef
  obtain ⟨⟨B, B0, firm⟩, add, chain⟩ := paired n
  obtain ⟨k, y, d, k0, deg, dom, dvd, piece⟩ := chain (inv_pos.2 (mod_cast K0.trans_le l₀)) tiny
  replace short {M V U} {X Y Z : l.𝔸.Mod L} {η} (t : Short l.h K M V U η) (x : IsNear l.κ l.h K M X η) (y : IsNear l.κ l.h K V Y η) (z : IsNear l.κ l.h K U Z η) :
      |s n Y - s n X - s n Z| ≤ B * (C₁ * η) := by
    have := short ⟨⟨l.A, ⟨L⟩⟩, l.moves, l.h, l.ample, l.κ⟩ (D.small (mod_cast K0) (mod_cast l₀)) t x y z firm
    rwa [← sub_div, ← sub_div, abs_div, abs_of_pos B0, div_le_iff₀' B0] at this
  have nonneg {M Q δ} (k : IsNear (𝔸 := l.𝔸) (R := L) l.κ l.h K M Q δ) : 0 ≤ δ := (Frame.irreg_nonneg ..).trans (k.3 1 (mem_Icc.2 (by omega)))
  have power {z : Form l.𝒜} (d : Dom l.A ((4 * (W : ℝ)⁻¹) • l.h) z.g) : Dom l.A (C⁻¹ • l.h) (z ^ b).g := (dom_pow d b).of_le nef (by linarith only [l₂])
  refine split _ deg (fun i o => (dom i o).of_le nef l₁) dvd k0 (fun i lt X m kills => ?_) fun X x Y _ Z z' t ⟨o, C₂, k⟩ ⟨o', C₃, k'⟩ => ?_
  · obtain ⟨f, supp, left, right⟩ := piece i b
    refine ⟨[X], B * (C₁ * C) + (∑ a ∈ f.support, |f a|) * C, fun F δ sm reg has Q near => ?_⟩
    have dead := (sm.has (mem X m).1 kills).2; have le := le_mul_of_one_le_left (nonneg near) one
    obtain ⟨Q', near', dies, -, chi⟩ := round D has (fun g d => reg X (by simp) m g (d.of_le nef (le_max_left ..)))
      (power (((dom (i + 1) lt).add (dom i lt.le).neg).congr (by module) (by rw [deg]; module))) dead
    have zero (a) : len ((coh 0 (0 : l.𝔸.Mod L)).obj a) = 0 := ((len_le_row ..).trans (isSize_row a).zero.le).antisymm (len_nonneg _)
    have a := short ⟨0, 𝟙 _, by simp, fun n _ => by simpa [zero] using nonneg near'⟩
      (near_zero (Kind.Has.zero (h := l.h) (isZero_zero (l.𝔸.Mod L))).inverts fun _ _ => (zero _).trans_le (nonneg near')) (near.mono le) near'
    rw [(div_eq_zero_iff.1 (firm 0).zero).resolve_right B0.ne', sub_zero] at a
    grw [abs_sub_le _ (s n Q'), a, left _ near'.1 dies, right _ has dead, ← Finsupp.sum_sub, Finsupp.sum, abs_sum_le_sum_abs,
      sum_le_sum (g := (|f ·| * (C * δ))) fun a m => by grw [← mul_sub, abs_mul, chi a (supp m)], ← sum_mul]
    linarith only
  refine ⟨[X, Y, Z] ++ (o ++ o'), (B * C₁ + C₂ + C₃) * (C + 3 * N), fun F δ sm reg has Q near => ?_⟩
  have pos := nonneg near
  have le : δ ≤ (C + 3 * N) * δ := le_mul_of_one_le_left pos (le_add_of_le_of_nonneg one (by positivity))
  have ends (X) (m : X ∈ T) (o) : ∃ (k : _) (Q : l.𝔸.Mod L), IsNear l.κ l.h K (D.mod (X := F X) k) Q ((C + 3 * N) * δ) :=
    have k := sm.has (mem X m).1 (mem X m).2
    ⟨_, (round D (has_of kill k) (fun g d => reg X o m g (d.of_le nef (le_max_left ..)))
      (power (tiny.of_le nef (le_mul_of_one_le_left (by positivity) (by norm_num)))) k.2).imp fun _ k => k.1.mono (by gcongr; simp)⟩
  obtain ⟨⟨h₁, Q₁, n₁⟩, h₃, Q₃, n₃⟩ := And.intro (ends X x (by simp)) (ends Z z' (by simp))
  obtain ⟨f, g, zero, exact⟩ := D.short (K := K) (sm.ext t) h₁ has h₃ (by simp only [List.forall_mem_cons]; exact ⟨reg X (by simp) x, reg Y (by simp) ‹_›, reg Z (by simp) z', nofun⟩) (le_max_right ..)
  have a := abs_le.1 <| short ⟨f, g, zero, fun n m => by grw [← zero_le_one.trans one, zero_add]; exact exact n m⟩ n₁ (near.mono le) n₃
  have b := abs_le.1 <| k sm (fun Y m t g d => (reg Y (by simp [m]) t g d).trans le) _ _ n₁
  have c := abs_le.1 <| k' sm (fun Y m t g d => (reg Y (by simp [m]) t g d).trans le) _ _ n₃
  rw [add (sm.ext t) h₁ has h₃, abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2, c.1, c.2]

def Data.Worth (K : ℕ) (t : l.𝔸.Mod L → ℝ) (τ : l.Cx → ℝ) (ω : ℝ → ℝ) (η x : ℝ) (X : l.Cx) (v : ℝ) : Prop :=
  ∃ k Q, IsNear l.κ l.h K (D.mod (X := X) k) Q (x * η) ∧ l.κ.Under l.h (x • ω) Q ∧ |t Q - τ X - v| ≤ x * η

namespace Data

variable {D} {t : l.𝔸.Mod L → ℝ} {τ : l.Cx → ℝ} {x y u v C : ℝ}

local notation "Has" => D.Worth K t τ ω η

theorem Worth.mono (k : Has x X v) (le : x ≤ y) (p : 0 ≤ η ∧ ∀ θ ∈ Set.Icc 0 1, 0 ≤ ω θ) : Has y X v := let ⟨k, Q, n, u, e⟩ := k; have := p.1
  ⟨k, Q, n.mono (by gcongr), fun θ m => (u θ m).trans (mul_le_mul_of_nonneg_right le (p.2 θ m)), by grw [e, le]⟩

theorem Worth.iso (k : Has x X v) (i : X ≅ Y) (f : IsFirm l.κ l.h τ ω ε) : Has x Y v := by
  obtain ⟨k, Q, n, u, e⟩ := k
  have z := (Kind.Has.zero (isZero_zero _)).of_le k.loose fun _ m => m.le₃ ((ext_self X).iso₃ i)
  have y : l.κ.Has l.h Y := ⟨z.1, fun y o => kills_iff.1 (Tests.Mods.kills_iso ((isFin _).ι.mapIso i) (kills_iff.2 (k.2 y o))), z.3⟩
  exact ⟨y, Q, near_iso n ((lift D.F).mapIso (X := rowsOf k) (Y := rowsOf y) (ObjectProperty.isoMk _ ((Ordinary.spaces l.𝔸 l.c.R [] 0).mapIso i))), u, by
    rwa [f.add ((ext_self X).iso₃ i) (.zero (isZero_zero _)) k y, f.zero, zero_add] at e⟩

theorem Worth.sum (p : Has x X u) (q : Has y Y v) (f : l.κ.IsAdditive l.h t) (g : l.κ.IsAdditive l.h τ) : Has (x + y) (X ⊞ Y) (u + v) := by
  obtain ⟨⟨k, Q, n, u, e⟩, k', Q', n', u', e'⟩ := And.intro p q
  have s := k.sum k'
  refine ⟨s, Q ⊞ Q', near_iso (add_mul x y η ▸ near_sum n n') (nonempty_sum D.F k k').some, under_le u u' fun _ m => m.le_add (.biprod ..), ?_⟩
  rw [f (.biprod ..) n.1 (n.1.sum n'.1) n'.1, g (.biprod ..) k s k']
  grw [add_sub_add_comm, add_sub_add_comm, abs_add_le, e, e', add_mul]

theorem has_zero_of_abs_le (k : l.κ.Has l.h X) (z : t 0 = 0) (p : ∀ θ ∈ Set.Icc 0 1, 0 ≤ x * ω θ) (le : N * (cost r (N + K) * Transport.size l.h X) ≤ x * η) (e : |τ X| ≤ x * η) : Has x X 0 :=
  ⟨k, 0, near_zero (away_lift D.F _) fun _ m => (D.size k (dom_nat l.ample.nef (mem_Icc.1 m).2)).trans le, fun θ m => (Kind.gauge_zero (isZero_zero _)).trans_le (p θ m), by simpa [z]⟩

variable (D) in
def twistIso (k : l.κ.Has l.h X) (g) : (D.mod k).twist g ≅ D.mod (has_tw l.ample k g) :=
  ((lift D.F).mapIso (X := rowsOf (has_tw l.ample k g)) (Y := twist (rowsOf k) g) (ObjectProperty.isoMk _ (cohTw X g)) ≪≫ liftTwist D.F (rowsOf k) g).symm

theorem value_twist_of_isNear {J j Q} (k) (near : IsNear l.κ l.h (K + J) (D.mod (X := X) k) Q η) (u : l.κ.Under l.h ω Q) (pos : 0 ≤ η) (o : j ≤ J) :
    Has (cost r J) ((tw _ _ (j • l.h)).obj X) (t ((tw _ _ (j • l.h)).obj Q) - τ ((tw _ _ (j • l.h)).obj X)) := have := cost_twist_constant_pos r J
  ⟨has_tw l.ample k _, _, (near_iso (near_twist (K := K) (j := j) (near.mono le_rfl) l.ample) (D.twistIso k _)).mono (le_mul_of_one_le_left pos (cost_one_le_constant ..)),
    fun θ m => (gauge_tw l.ample.nef (dom_nat l.ample.nef o) m.1).trans (mul_le_mul_of_nonneg_left (u θ m) this.le), by rw [sub_self, abs_zero]; positivity⟩

theorem short_self (pos : 0 ≤ η) (a b) : Short l.h K (D.mod (X := 0) a) (D.mod (X := X) b) (D.mod b) η := by
  have k (n : ℕ) := D.size a (dom_nat (n := n) l.ample.nef le_rfl)
  generalize D.mod b = V; change ∀ n, RamanujanBound.len ((D.mod a).obj _) ≤ _ at k; generalize D.mod a = M at k
  refine ⟨0, 𝟙 _, by simp, fun n _ => ?_⟩
  have := (k n).trans_eq (by rw [(isSize_size _).zero, mul_zero, mul_zero])
  simpa [this.antisymm (len_nonneg _)]

end Data

def IsOp (l : Stage r) : Prop := ∃ (K : Type) (_ : GaussianFoundations.Laurent.OpField K) (_ : Algebra ℚ Kᵐᵒᵖ), l.c = ⟨Kᵐᵒᵖ⟩

set_option maxHeartbeats 600000 in
variable (r N) in
theorem exists_first : ∃ (K b : ℕ) (w C : ℝ), ∀ᶠ W : ℕ in atTop, ∀ {l : Stage r} {L : Type} [Ring L] [Algebra ℚ L] [BigLength L] (D : Data N l W L) {z t τ ω η}, IsOp l → 0 < η →
    Dom l.A ((W : ℝ)⁻¹ • l.h) z.g → (∀ y ∈ l.κ.kill, z ^ b ∣ y) → IsDouble l D.ν z t τ → (∀ x > (0 : ℝ), IsFirm l.κ l.h t (x • ω) (x * η) ∧ IsFirm l.κ l.h τ (x • ω) (x * η)) →
      ∀ {X : l.Cx} (k) {Q : l.𝔸.Mod L}, Kills z (𝟙 X.obj) → (∀ g, Dom l.A (w • l.h) g → irreg X g ≤ η) → IsNear l.κ l.h K (D.mod (X := X) k) Q η → l.κ.Under l.h ω X →
        l.κ.Under l.h ω Q → |t Q - τ X| ≤ C * η := by
  obtain ⟨K, -, C₁, one₁, D₁, z₁, short⟩ := exists_short r
  obtain ⟨K₂, w₂, agree⟩ := exists_agree r N
  obtain ⟨C₂, one₂, w₁, round⟩ := exists_lift r N (K + K₂)
  have ge := eventually_ge_atTop (α := ℝ)
  obtain ⟨w, ⟨a₁, a₂⟩, a₃, a₄⟩ := (((ge w₁).and (ge w₂)).and ((ge (N + K)).and (ge r))).exists
  obtain ⟨γ, γ1, eq⟩ : ∃ γ ≥ (1 : ℝ), γ = D₁ + 9 * C₁ + 3 := ⟨_, by linarith, rfl⟩
  obtain ⟨C, two, c₁, c₂⟩ := ((ge 2).and ((ge ((γ + 1) * (C₂ + 3 * N))).and (ge (N * cost r (N + K))))).exists
  have one := one_le_two.trans two
  obtain ⟨b, b0, J, C₃, one₃, δ, δ0, carry⟩ := exists_carry r a₄ one
  have := cost_twist_constant_pos r (N + K)
  refine ⟨K + J, b, w + J + J, C₃ * (γ * ((C + C₂ + 3) * C₃)), ?_⟩
  have small (x) {y : ℝ} (p : 0 < y) := (tendsto_inv_atTop_nhds_zero_nat.const_mul x).eventually_le_const (show x * 0 < y by simpa)
  filter_upwards [round, agree b δ δ0, tendsto_natCast_atTop_atTop.eventually_ge_atTop C₁, small 1 δ0, small b (y := C₂⁻¹) (by positivity)] with W round agree l₀ l₁ l₂
  intro l L _ _ _ D z t τ ω η op pos tiny kill double firm X has Q kills reg near ux uq
  have nef := l.ample.nef
  have ω0 (θ) (m : θ ∈ Set.Icc 0 1) := (Kind.gauge_nonneg m.1).trans (ux θ m)
  let U : Ruler l.A := ⟨l.κ, l.h, z, ω, η, l.ample, pos.le, ω0⟩
  let Has := D.Worth K t τ ω η
  obtain ⟨ft, fτ⟩ := one_smul ℝ ω ▸ firm 1 one_pos
  have mono {x y X v} (k : Has x X v) (l : x ≤ y) : Has y X v := k.mono l U.nonneg
  have zero : Has 0 0 0 := Data.has_zero_of_abs_le (.zero (isZero_zero _)) ft.zero (by simp) (by simp [(isSize_size _).zero]) (by simp [fτ.zero])
  have little {x} {X : l.Cx} (p : 0 < x) (f : U.Fit b w x X) (le : size l.h X ≤ x * η) : Has (C * x) X 0 := have k := has_of kill ⟨f.has, f.kills⟩
    Data.has_zero_of_abs_le k ft.zero (fun θ m => mul_nonneg (by positivity) (ω0 θ m)) (by grw [le, ← c₂]; linarith only) (by grw [(firm x p).2.self k f.under, le, ← two]; linarith only)
  have add {x X Y Z u v u'} (e : IsExt X Y Z) (p : 0 < x) (s : ∀ a b c, Short l.h K (D.mod (X := X) a) (D.mod (X := Y) b) (D.mod (X := Z) c) (x * η)) :
      Has x X u → Has x Y v → Has x Z u' → |v - u - u'| ≤ γ * x * η := by
    rintro ⟨k₁, Q₁, n₁, u₁, e₁⟩ ⟨k₂, Q₂, n₂, u₂, e₂⟩ ⟨k₃, Q₃, n₃, u₃, e₃⟩
    have main := short ⟨⟨l.A, ⟨L⟩⟩, l.moves, l.h, l.ample, l.κ⟩ (D.small (by positivity) l₀) (s k₁ k₂ k₃) n₁ n₂ n₃ u₁ u₂ u₃ (mul_smul C₁ x ω ▸ (firm _ (by positivity)).1)
    rw [fτ.add e k₁ k₂ k₃] at e₂; rw [eq]; rw [abs_le] at main e₁ e₂ e₃ ⊢
    constructor <;> linarith only [main.1, main.2, e₁.1, e₁.2, e₂.1, e₂.2, e₃.1, e₃.2]
  have unique {x X v} (p : 0 < x) (k : Has x X v) (k' : Has x X 0) : |v| ≤ γ * x * η := by
    simpa using add (ext_self X) p (fun a b _ => Data.short_self (by positivity) a b) (mono zero p.le) k k'
  replace round {x e} {X : l.Cx} (f : U.Fit b w x X) (reg : ∀ g, Dom l.A (w • l.h) g → irreg X g ≤ e) :
      ∃ k Q, IsNear (𝔸 := l.𝔸) l.κ l.h (K + K₂) (D.mod (X := X) k) Q (C₂ * e) ∧ l.κ.Under l.h ((C₂ * x) • ω) Q :=
    ⟨_, (round D (has_of kill ⟨f.has, f.kills⟩) (fun g d => reg g (d.of_le nef a₁)) ((dom_pow tiny b).of_le nef l₂) f.kills).imp
      fun _ k => ⟨k.1, fun θ m => (k.2.2.1 θ m).trans ((mul_le_mul_of_nonneg_left (f.under θ m) (by positivity)).trans (mul_assoc ..).ge)⟩⟩
  have ρ : U.Rating b w C Has := by
    refine ⟨one, mono, fun k i => k.iso i fτ, zero, fun p q => p.sum q ft.add fτ.add, fun {x u v X Y Z} e p fx fy fz val => ?_⟩
    have le : x ≤ (C₂ + 3 * N) * x := le_mul_of_one_le_left p.le (le_add_of_le_of_nonneg one₂ (by positivity))
    have key {u v u'} := @add ((C₂ + 3 * N) * x) X Y Z u v u' e (by positivity) fun a b c => (D.short (K := K) (η := x * η) e a b c
      (by simp only [List.forall_mem_cons]; exact ⟨fun _ => fx.irreg, fun _ => fy.irreg, fun _ => fz.irreg, nofun⟩) a₃).mono (by linarith only [show 0 ≤ C₂ * x * η by positivity])
    have last {E} (f : U.Fit b w x E) (k : ∀ u', Has ((C₂ + 3 * N) * x) E u' → |v - u - u'| ≤ γ * ((C₂ + 3 * N) * x) * η) : Has (C * x) E (v - u) := by
      obtain ⟨has, Q, n, under⟩ := round f fun _ => f.irreg
      have c : C₂ ≤ C := by linarith only [c₁, show 0 ≤ γ * (C₂ + 3 * N) + 3 * N by positivity]
      refine ⟨has, Q, n.mono (by grw [c, mul_assoc]), under.mono (by positivity) (by gcongr), ?_⟩
      grw [abs_sub_comm, k _ (mono ⟨has, Q, n.mono (mul_assoc ..).ge, under, by rw [sub_self, abs_zero]; positivity⟩ (by gcongr; simp)), ← c₁, mul_assoc (γ + 1)]; gcongr; simp
    exact ⟨fun k => last fz fun _ => key (mono k le) (mono val le), fun k => last fx fun u' o => sub_right_comm v u' u ▸ key o (mono val le) (mono k le)⟩
  have same {L : Type} [Ring L] [Algebra ℚ L] [BigLength L] {t : l.𝔸.Mod L → ℝ} {ω ε E} (f : IsFirm l.κ l.h t ω ε) (k : l.κ.Has l.h E) : t ((tw _ _ 0).obj E) = t E := by
    rw [f.add ((ext_self _).iso₃ (Shear.twZero rfl E)) (.zero (isZero_zero _)) (has_tw l.ample k _) k, f.zero, zero_add]
  have fit : U.Fit 1 (w + J + J) 1 X := ⟨has.loose, (one_smul ℝ ω).symm ▸ ux, (pow_one z).symm ▸ kills, fun d => (reg _ d).trans (one_mul _).ge⟩
  obtain nil | ⟨T, E, split, carry⟩ := carry (i := l.toCase) op (U := U) (p := (fun g => t ((tw _ _ g).obj Q)) - fun g => τ ((tw _ _ g).obj X)) l.moves D.suits.1.2
    (tiny.of_le nef (by simpa using l₁)) ρ little fit (fun j o => Data.value_twist_of_isNear has near uq pos.le o) ((map_sub ..).trans (sub_eq_zero.2 ((double.left near.1).trans (double.right has).symm)))
  · refine (unique (x := C * 1) (by positivity) (mono ⟨has, Q, near.mono (one_mul η).ge, (one_smul ℝ ω).symm ▸ uq, by rw [sub_self]; simpa using pos.le⟩ (by simpa))
      (little one_pos (fit.mono le_rfl (by simp [add_assoc]) b0) ((size_le_gauge X).trans ((Kind.gauge_zero (κ := l.κ) nil).trans_le (by positivity))))).trans ?_
    gcongr ?_ * _
    exact le_trans (by gcongr; linarith only [one₂]) (le_mul_of_one_le_left (by positivity) one₃)
  obtain ⟨ε, ε0, lt⟩ := exists_pos_mul_lt pos (C₂ * C₃ * ω 1)
  obtain ⟨n, s, s', paired, left, right⟩ := double.near ε0
  obtain ⟨o, C₄, agree⟩ := agree D split tiny kill paired n
  obtain ⟨e, e0, l₃⟩ := exists_pos_mul_lt pos (1 + |C₄| * C₂)
  have l₄ : e ≤ η ∧ C₄ * C₂ * e ≤ η := ⟨by linarith only [l₃, show 0 ≤ |C₄| * C₂ * e by positivity], by grw [le_abs_self C₄]; linarith only [l₃, e0]⟩
  obtain ⟨μ, μ0, F, v, sm, f, val, le, tiny⟩ := carry (E :: o) e e0
  rw [Pi.sub_apply, same ft near.1, same fτ has] at le
  have big : C₃ * μ ≤ (C + C₂ + 3) * (C₃ * μ) := le_mul_of_one_le_left (by positivity) (by linarith only [one, one₂])
  suffices k : Has ((C + C₂ + 3) * (C₃ * μ)) (F E) 0 by
    grw [unique (by positivity) (mono val big) k] at le; exact le_of_mul_le_mul_left (by linarith only [le]) μ0
  obtain size | reg := tiny l₄.1
  · exact mono (little (by positivity) f size) (by gcongr; linarith only [one₂])
  obtain ⟨k, Q, near, under⟩ := round f (reg E (.head _) split.1)
  have a := abs_le.1 <| agree sm (fun Y m t g d => (reg Y (.tail _ m) t g (d.of_le nef a₂)).trans (le_mul_of_one_le_left (by positivity) one₂)) k Q (near.mono le_rfl)
  have b := left Q near.1; have c := right _ k; have := ω0 1 (by simp)
  grw [(size_le_gauge Q).trans (under 1 (by simp))] at b
  grw [show size l.h (F E) ≤ (C₂ * (C₃ * μ)) * ω 1 from (size_le_gauge _).trans ((f.mono (le_mul_of_one_le_left (by positivity) one₂) le_rfl le_rfl).under 1 (by simp))] at c
  have l₅ := mul_le_mul_of_nonneg_left l₄.2 μ0.le; have l₆ := mul_le_mul_of_nonneg_left lt.le μ0.le
  refine mono (x := (C₂ + 3) * (C₃ * μ)) ⟨k, Q, near.mono (by grw [l₄.1, ← one₃.le]; linarith only [mul_pos μ0 pos]), under.mono (by positivity) (by gcongr; simp), ?_⟩ (by gcongr; linarith only [one])
  simp only [Pi.smul_apply, smul_eq_mul, abs_le] at b c
  grw [← one₃.le, ← zero_le_one.trans one₂, abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2, c.1, c.2, l₅, l₆]

end FormsAsCovers.Summit.Prime.Lift.First
