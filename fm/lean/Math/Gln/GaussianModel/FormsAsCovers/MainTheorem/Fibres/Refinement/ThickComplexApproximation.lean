import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.BandComplex
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.NearlyRegularModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.PartialMaps

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open CategoryTheory Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Filter Topology Transport Finset Robustness.Ranks
open FormsAsCovers.Tests (Cox RegularFrom)
open FormsAsCovers.Tests.Cox (IsomorphismClass ob ext_ob_iff_isExt outIso isoClass_out)
open FormsAsCovers.Tests.Mods (row)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Robustness.Hodge (IsPlain scale sliceCostConst)
open Generic (NearCommonModule IsNear)

structure IsThickNearlyRegular {r : ℕ} (l : Stage r) (𝔸 : Axes l.𝒜 r) (N : ℕ) (W : Set l.G) (M : l.Mod) (μ η : ℝ) (ν : ℝ → ℝ) : Prop where
  kill : ∀ y ∈ l.κ.kill, Dom l.A ((N : ℝ)⁻¹ • l.h) y.g ∧ ∀ c, M.act c (c + y.g) y.x = 0
  thick : ∃ f : l.G → ℝ, ∀ c ∈ l.window N, (0 ≤ f c ∧ len (M.obj c) + f c ≤ μ) ∧ ∀ ⦃s g⦄ ⦃δ : ℝ⦄, s ∈ l.κ.U → s ∈ l.𝒜 g → 0 ≤ δ → Dom l.A (δ • l.h) g → c + g ∈ l.window N →
    len (M.obj (c + g)) + f (c + g) ≤ rank (M.act c (c + g) s) + ν δ * μ + f c
  le {δ : ℝ} : 0 ≤ δ → δ ≤ ν δ
  flaw : ∀ c ∈ insert l.h W, ∀ n ≤ N, koszulHomologyLength₃ 𝔸 M (c + n • l.h) ≤ η

theorem eventually_rounding (r K : ℕ) [NeZero r] : ∀ᶠ N : ℕ in atTop, ∀ (l : Stage r) (𝔸) [Transport.Same l.𝔸 𝔸], 𝔸.h = l.h → ∀ {W M μ η ν},
    (∀ ⦃c⦄, c ∈ W → c ∈ l.A.nef ∧ K • l.h - c ∈ l.A.nef) → IsThickNearlyRegular l 𝔸 N W M μ η ν → ∃ Q : l.Cx, Rounds W M Q (N * η) ∧ (∀ ρ ∈ l.κ.kill, Annihilates₂ ρ (ob Q)) ∧ size l.h Q ≤ N * μ ∧
      ∀ {s g} {δ : ℝ}, s ∈ l.κ.U → s ∈ l.𝒜 g → 0 ≤ δ → δ ≤ 1 → Dom l.A (δ • l.h) g → loss l.h g s Q ≤ ν δ * (N * μ) := by
  obtain ⟨C, bare, C0⟩ := ((exists_bare r K).and (eventually_gt_atTop 0)).exists
  have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  filter_upwards [eventually_ge_atTop C, large C, large (2 * C)] with N l₀ l₁ l₂ l 𝔸 _ e W M μ η ν sub k
  obtain ⟨Q, q⟩ := bare l 𝔸 e M
  obtain ⟨Z, u, v, near⟩ := q.near
  have nef := l.ample.nef
  obtain ⟨f, thick⟩ := k.thick
  have ray (n) (le : n ≤ N) := succ_nsmul' l.h n ▸ k.flaw _ (.inl rfl) n le
  have bound (n) (m : n ∈ Icc 1 C) : len (M.obj (n • l.h)) ≤ μ := by
    rw [mem_Icc] at m; linarith [(thick (n • l.h) ⟨by simpa using nef_sub nef m.1, nef_sub nef⟩).1]
  have η0 := koszulHomologyLength_nonneg₂.trans (ray 0 (by omega)); have μ0 := (len_nonneg _).trans (bound 1 (mem_Icc.2 (by omega)))
  have all (c : W) := (near c (sub c.2).1 (sub c.2).2).imp_right
    (· η fun n _ => ⟨ray _ (by omega), k.flaw c (.inr c.2) n (by omega)⟩)
  have iso (c) := (all c).1
  refine ⟨Q, ⟨⟨fun c => inv (u.app c) ≫ v.app c, fun a b s _ => ?_, fun c => ?_⟩, fun c m => ?_⟩, fun ρ o => annihilates_ob_iff.2 (Grand.GradedComplexes.kills_id.2
    congr(($(q.kill ρ ((k.kill ρ o).1.of_le nef (inv_anti₀ (by positivity) l₁)) fun _ _ => (k.kill ρ o).2 _)).hom)), by grw [q.size_ray bound, l₁], fun {s g δ} o m x y d => ?_⟩
  · simp [← cancel_epi (u.app a), ← u.comm_assoc]
  · grw [isoError_comp_le, isoError_of_isIso (inv _), ← l₁]; linarith [(all c).2, Frame.irreg_nonneg Q c.1]
  · grw [← l₁]; linarith [(all ⟨c, m⟩).2, isoError_nonneg (v.app c)]
  have := x.trans (k.le x)
  have mem {n j : ℕ} (a : n + 3 ≤ C) (b : j * δ ≤ 1) : (n + 2) • l.h + j • g ∈ l.window N := have d := dom_nsmul nef d b
    ⟨by convert add_mem (nsmul_mem nef n) d.1 using 1; module, by convert add_mem (nef_sub (m := n + 3) (n := N) nef) d.2 using 1; module⟩
  grw [q.loss_ray s f x y (mul_nonneg (x.trans (k.le x)) μ0) d bound fun n j a => ⟨fun b => (thick _ (mem a b)).1, fun b =>
    (thick _ (mem a (by push_cast at b; linarith only [b, x]))).2 o m x d (by rw [add_assoc, ← succ_nsmul]; exact mem a b)⟩, ← l₂]
  linarith only [mul_le_mul_of_nonneg_right (k.le x) (mul_nonneg C.cast_nonneg μ0)]

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Module ℝ G] [Algebra ℚ R] {κ : Kind 𝒜} {h : G} {L : ℕ} {η δ : ℝ} {ν : ℝ → ℝ}

section
variable {M : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)} {X Y Z : 𝔸.Mod R}

variable (κ h L M X η) in
def Close : Prop := NearCommonModule κ h L M (coh 0 X) η ∧ ∀ n ∈ Icc 1 L, irreg X (n • h) ≤ η

theorem Close.sub (k : Close κ h L η M Y) (t : IsExt X Y Z) (l : ∀ n ∈ Icc 1 L, κ.Inverts (coh 0 X) (n • h) ∧ row Z (n • h) ≤ δ) : Close κ h L (η + 2 * δ) M X :=
  let ⟨f, _, tri⟩ := t; ⟨k.1.pull (cohMap f) fun n m => (l n m).imp_right fun l => by grw [isoError_le_row tri, l],
    fun n m => by linarith [(irreg_near t (n • h)).2, k.2 n m, (l n m).2, Tests.Mods.row_nonneg (M := Z) (a := n • h)]⟩

theorem Close.quot (k : Close κ h L η M Y) (t : IsExt X Y Z) (l : ∀ n ∈ Icc 1 L, κ.Inverts (coh 0 Z) (n • h) ∧ row X (n • h) ≤ δ) : Close κ h L (η + 2 * δ) M Z :=
  let ⟨f, _, tri⟩ := t.rot; ⟨k.1.push (cohMap f) fun n m => (l n m).imp_right fun l => by grw [isoError_le_row tri, Tests.Mods.row_shift, l],
    fun n m => by grw [(irreg_near t.rot _).1, Tests.Mods.row_shift]; linarith [k.2 n m, (l n m).2, Tests.Mods.row_nonneg (M := X) (a := n • h)]⟩

end

variable [NeZero r] {P : Type} {K : Cox 𝔸 P} {O : Over 𝒜} {z z' : G} {A : Language.Rich (O.axes 𝔸)}

local notation "𝐅" => low (O.map 𝔸)
local notation "𝕊" => Cox.sheaves (O.cox K) A.regular R

theorem lossAt_low {X : (O.axes 𝔸).Mod R} {a b s} (m : s ∈ 𝒜 (b - a)) : lossAt a b s (𝐅 (ob X)).out = lossAt a b (O.hom s) X :=
  (hasSum_lossAt ..).unique (by simpa only [act_low O X _ m] using hasSum_lossAt ..)

section
variable (f : Spot z z' (O.cox K)) {X : (O.axes 𝔸).Mod R} {reg : RegularFrom (O.axes 𝔸) 0} (on : ((O.cox K).sheaves reg R).LiesOn f.wide (ob X))
include on

theorem Spot.nonempty_iso (a) : Nonempty ((Shear.tw _ _ (plane z z' a)).obj X ≅ X) :=
  Cox.ob_eq_ob_iff_nonempty_iso.1 (Cox.twist_isoClass.symm.trans (twist_ord.symm.trans (f.steady ((O.cox K).sheaves reg R) rfl _ on a.1 a.2)))

theorem Spot.row_eq (a) {b c} (e : b + plane z z' a = c) : row X b = row X c ∧ irreg X b = irreg X c := by
  obtain ⟨i⟩ := f.nonempty_iso on a
  have x : row X b = row X c := e ▸ ((isSize_row b).iso i).symm.trans (Tests.Mods.row_tw ..)
  exact ⟨x, congrArg₂ (· - ·) x (len_congr ((At _ R b).mapIso i.symm ≪≫ (exists_twist X e).choose))⟩

theorem Spot.isIso {g} (mem : ∃ S, K.ord S = f.wide) (e : K.ord g ⊓ f.wide = 0) {a b i} (eq : a + g = b) : IsIso ((coh i X).act a b (O.hom (K.form g).x)) := by
  rw [(O.sends K g).2]
  obtain ⟨S, wide⟩ := mem
  rw [← wide] at on e
  obtain rfl := eq_sub_of_add_eq eq
  refine isoError_eq_zero_iff.1 ((isoError_nonneg _).antisymm' ((le_hasSum (hasSum_lossAt _ b _ X) i fun _ _ => isoError_nonneg _).trans (row_cut (y := (O.cox K).form g)).ge |>.trans ?_))
  rw [Tests.Mods.row_tw, Tests.Mods.row_zero (FinPart.isZero_iff.2 (Tests.Mods.avoids_iff.1
    (Tests.Mods.avoids_of_nil ((O.cox K).noZero e) (fades_ob_iff_nil.1 ((liesOn_iff (K := O.cox K) (le_inf_iff.1 e.ge).2).1 on)))))]

theorem Spot.inverts (apart : (∃ g, K.ord g = f.wide) ∧ ∀ a ≥ 0, K.ord (plane z z' a) ⊓ f.wide = 0) (unit : ∀ x ∈ κ.unit, ∃ a ≥ 0, K.form (plane z z' a) = x) (c) :
    κ.Inverts (coh 0 (𝐅 (ob X)).out) c := fun x m => by
  obtain ⟨a, pos, rfl⟩ := unit x m
  rw [← isoError_eq_zero_iff, act_low O X 0 (by simpa using (K.form _).mem)]
  exact isoError_eq_zero_iff.2 (f.isIso on apart.1 (apart.2 a pos) (sub_add_cancel ..))

theorem Spot.size_eq (T : ℕ) : size h X = size (h + T • z) X := by
  simp only [size_eq_sum]; exact sum_congr rfl fun n _ => (f.row_eq on (n * T, 0) (by rw [plane_apply]; module)).1

end

variable {𝓡 : Set (Axes.Form O.deg)} {U : Set O.B'} {μ : ℝ} {X : (O.axes 𝔸).Mod R}

theorem IsLight.cut (k : IsLight A 𝓡 U h μ X ν) (nef : h ∈ A.nef) {y : Axes.Form O.deg} (d : Dom A h y.g) : IsLight A ∅ U h ((1 + cost r 1) * μ) (cut y X) ν :=
  have := cost_twist_constant_pos r 1; ⟨nofun, by grw [size_cut nef d, k.size], fun a b c e f => by grw [loss_cut nef d, k.loss a b c e f, mul_left_comm], k.le⟩

theorem IsLight.enlarge {h'} {ρ : ℝ} (k : IsLight A 𝓡 U h' μ X ν) (nef : h' ∈ A.nef) (one : 1 ≤ ρ) (d : Dom A (ρ • h') h) :
    IsLight A 𝓡 U h ((cost r ρ ⊔ (r + 1) * 2 * cost r ((r + 1) * ρ) * ρ) * μ) X (ν <| · * ρ) := by
  have μ0 := (size_nonneg ..).trans k.size; have := cost_twist_constant_pos r ρ; have := cost_twist_constant_pos r ((r + 1) * ρ)
  have up {t : ℝ} {g} (p : 0 ≤ t) (x : Dom A (t • h) g) : Dom A ((t * ρ) • h') g :=
    ⟨by convert add_mem x.1 (A.nef.smul_mem p d.2) using 1; module, by convert add_mem x.2 (A.nef.smul_mem p d.2) using 1; module⟩
  refine ⟨k.tied, by grw [Transport.size_le nef d, k.size, ← le_sup_left], fun {s g δ} o m p l x => ?_, fun p => (le_mul_of_one_le_right p one).trans (k.le (by positivity))⟩
  have more := k.le (δ := δ * ρ) (by positivity); have ν0 : 0 ≤ ν (δ * ρ) := le_trans (by positivity) more
  grw [← le_sup_right, ← le_mul_of_one_le_right (a := (r + 1) * 2 * cost r ((r + 1) * ρ)) (by positivity) one]
  refine (sum_le_card_nsmul _ _ (cost r ((r + 1) * ρ) * (ν (δ * ρ) * μ) * 2) fun n le => ?_).trans (by simp; linarith only)
  replace le : (n : ℝ) ≤ r := mod_cast mem_range_succ_iff.1 le
  have dn : Dom A ((r * ρ) • h') (n • h) := (dom_smul d (c := n) (a := r) (by simpa using le)).congr
  rw [(hasSum_lossAt ..).tsum_eq]
  obtain a | a := le_total (δ * ρ) 1
  · grw [cost_lossAt_le_const_mul_loss (K := (r + 1) * ρ) nef (dn.of_le nef (by linarith)), k.loss o m (by positivity) a (up p x)]; exact le_mul_of_one_le_right (by positivity) one_le_two
  grw [hasSum_le (fun j => by simp [isoError_eq, rank_nonneg]) (hasSum_lossAt (n • h) (n • h + g) s X) ((hasSum_row X (n • h)).add (hasSum_row X (n • h + g))),
    row_le (K := (r + 1) * ρ) nef (dn.of_le nef (by linarith)), row_le (K := (r + 1) * ρ) nef (((dn.add (up p x)).congr (add_smul ..).symm rfl).of_le nef (by nlinarith)), k.size, ← a.trans more]
  linarith only

open Grand.GradedComplexes in
set_option maxHeartbeats 600000 in
theorem IsSplit.isNear {T : ℕ} {w N m} (s : IsSplit w X (h + T • z) A N (splitCostConstant r) m) (k : IsLight A 𝓡 U (h + T • z) μ X ν) (lim : Tendsto ν (𝓝[>] 0) (𝓝 0))
    (f : Spot z z' (O.cox K)) (apart : (∃ g, K.ord g = f.wide) ∧ ∀ a ≥ 0, K.ord (plane z z' a) ⊓ f.wide = 0) (nef : h ∈ A.nef ∧ z ∈ A.nef)
    (on : ∀ N, Shares X (h + T • z) A N → (𝕊).LiesOn f.wide (ob N)) (reg : ∀ n ≤ L + (scale r).b₁.toNat, irreg X ((n + 1) • h) ≤ η) (tiny : m ≤ η)
    (kill : ∀ x ∈ κ.kill, ∀ N, (𝕊).LiesOn f.wide N → Annihilates₂ (w ^ power r) N → Annihilates₂ (O.form x) N) (unit : ∀ x ∈ κ.unit, ∃ a ≥ 0, K.form (plane z z' a) = x) (sub : ∀ s ∈ κ.U, O.hom s ∈ U) :
    IsNear κ h L (coh 0 (𝐅 (ob X)).out) (𝐅 (ob N)).out ((1 + 4 * cost r L * splitCostConstant r) * η) ∧ κ.Under h (ν · * (3 * splitCostConstant r * μ)) (𝐅 (ob N)).out := by
  have inv {X} (on : (𝕊).LiesOn f.wide (ob X)) := f.inverts on apart unit
  have ray (n : ℕ) : n • h + plane z z' (n * T, 0) = n • (h + T • z) := by rw [plane_apply]; module
  have big := add_mem nef.1 (nsmul_mem nef.2 T); have box := on X fun _ _ => Tests.Mods.nil_of_kills
  have := cost_twist_constant_pos r L; have η0 := (Frame.irreg_nonneg ..).trans (reg 0 (by simp)); have μ0 := (size_nonneg ..).trans k.size; have := splitCostConstant_nonneg (r := r)
  have small {X} (on : (𝕊).LiesOn f.wide (ob X)) (n) (m : n ∈ Icc 1 L) : row (𝐅 (ob X)).out (n • h) ≤ cost r L * size (h + T • z) X := by
    grw [row_low, (f.row_eq on _ (ray n)).1, row_le big (K := L) ((Dom.of_nef (nsmul_mem big n) (nef_sub big (mem_Icc.1 m).2)).congr (e' := rfl))]
  have close {N δ} (d : Drops (Shares X (h + T • z) A) (h + T • z) X N δ) : Close κ h L (η + 2 * (cost r L * δ)) (coh 0 (𝐅 (ob X)).out) (𝐅 (ob N)).out := by
    induction d with simp only [mul_add, ← add_assoc, mul_zero, add_zero]
    | refl e => rw [← e]; exact ⟨⟨_, 𝟙 _, 𝟙 _, fun n _ => ⟨⟨inv box _, inv box _, inv box _⟩, by simpa [isoError_of_isIso]⟩⟩, fun n m => by
        rw [irreg, row_low, len_low]; rw [mem_Icc] at m; exact Nat.sub_add_cancel m.1 ▸ reg (n - 1) (by omega)⟩
    | sub _ t x y ih => exact ih.sub (low_ext _ (ext_ob_iff_isExt.2 t)) fun n m => ⟨inv (on _ x) _, small (on _ y) n m⟩
    | quot _ t x y ih => exact ih.quot (low_ext _ (ext_ob_iff_isExt.2 t)) fun n m => ⟨inv (on _ y) _, small (on _ x) n m⟩
  obtain ⟨δ, le, drops⟩ := s.drops fun n l => (f.row_eq box _ (ray _)).2.ge.trans (reg n (le_add_left l))
  replace le : η + 2 * (cost r L * δ) ≤ (1 + 4 * cost r L * splitCostConstant r) * η := by grw [le, tiny]; linarith only
  obtain ⟨_, _, _, -, -, -, good, -⟩ := s.made
  replace on := on N (good N (by simp)).1
  have thin (θ) (m : θ ∈ Set.Icc (0 : ℝ) 1) : thin κ.U h (θ • h) (𝐅 (ob N)).out ≤ ν θ * (2 * splitCostConstant r * μ) := thin_le_of (mul_nonneg (m.1.trans (k.le m.1)) (by positivity)) fun x o deg => by
    have d : Dom A (θ • (h + T • z)) (θ • h) := .of_nef (A.nef.smul_mem m.1 nef.1) (by simpa using A.nef.smul_mem m.1 (nsmul_mem nef.2 T))
    have := m.1
    refine le_trans (sum_le_sum fun n _ => ?_) ((le_add_of_nonneg_right (mul_nonneg m.1 (size_nonneg ..))).trans ((s.under.2 (.loss (O.hom x) m.1 m.2 d)).trans ?_))
    · rw [(hasSum_lossAt ..).tsum_eq, (hasSum_lossAt ..).tsum_eq, lossAt_low (by simpa), ← (isSize_lossAt ..).iso (f.nonempty_iso on (n * T, 0)).some, lossAt_tw, add_right_comm, ray]
    grw [k.loss (sub x o) (O.mem deg) m.1 m.2 d, k.size]; linarith only [mul_le_mul_of_nonneg_right (k.le m.1) (mul_nonneg (splitCostConstant_nonneg (r := r)) μ0)]
  refine ⟨⟨⟨?_, fun x m => ?_, fun x m => ?_⟩, (close drops).1.mono le, fun n m => ((close drops).2 n m).trans le⟩, fun θ m => ?_⟩
  · exact squeeze_zero' (.of_forall fun _ => thin_nonneg ..) (mem_of_superset (Icc_mem_nhdsGT one_pos) thin)
      (by simpa using lim.mul_const _)
  · exact ObjectProperty.hom_ext _ (kills_id.1 (annihilates_ob_iff.2 ((show Period.Local.Sends (O.map 𝔸) x (O.form x) from ⟨rfl, rfl⟩).kills (kill x m _ on (annihilates_ob_iff.2 (good N (by simp)).2)))))
  · obtain ⟨a, pos, rfl⟩ := unit x m
    exact isIso_sec.2 fun c => (hasSum_lossAt ..).nonpos fun i =>
      ((act_low O N i (a := c) (b := c + plane z z' a) (by simpa using (K.form _).mem)).trans (isoError_eq_zero_iff.2 (f.isIso on apart.1 (apart.2 a pos) rfl))).le
  have := m.1
  grw [Kind.gauge, thin θ m, show size h (𝐅 (ob N)).out = size h N by simp only [size_eq_sum, row_low], f.size_eq on T, s.under.2 .size, k.size]; dsimp only
  linarith only [mul_nonneg (this.trans (k.le this)) μ0, mul_le_mul_of_nonneg_right (k.le this) (mul_nonneg (splitCostConstant_nonneg (r := r)) μ0)]

end FormsAsCovers.Summit.Fibres.Finer
