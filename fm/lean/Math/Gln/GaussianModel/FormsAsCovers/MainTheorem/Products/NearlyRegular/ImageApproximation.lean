import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.PreparationStep
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.TwistedMapCopies

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory Limits QuaternionForms RamanujanBound RamanujanBound.Axes Finset Filter FormsAsCovers.Summit.Transport
open Summit.Model (dim)
open Summit.Model.Over (Kernels)
open Transport.Frame (rowsOf irreg IsSharp)
open FormsAsCovers.Shear (tw)
open Grand.Limit (Divisors IsConvex)
open Spans (Slide)
open First (mat mat_apply copied)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a c e g h : Deg H} {δ : ℝ}
  {κ : Type} [Fintype κ] {b v : Deg H}

theorem IsSheaf.generates (s : IsSheaf M) (T : GradedSubmodules M) (am : IsAmple (Y.all.rich H) v) (later : IsAmple (Y.all.rich H) (b - v)) (z : ⊤ ≤ T.1 v) : ex ⊤ (T.1 b) ≤ 0 := by
  have := s.lengths
  obtain ⟨n, pos, l⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_gt_atTop (0 : ℝ)).and (am.eventually (d • (b - v))))).exists
  obtain ⟨𝔸, _, ample, e⟩ : ∃ 𝔸, Same (Y.all.axes H) 𝔸 ∧ IsAmple (Y.all.rich H) 𝔸.h ∧ b - v = (n : ℝ) • 𝔸.h :=
    have k := later.smul (inv_pos.2 pos); ⟨k.axes, inferInstance, k, (smul_inv_smul₀ pos.ne' _).symm⟩
  have first : IsConvex (v - d • 𝔸.h).1 := convex_of (convex_smul l.minus (inv_pos.2 pos).le) (by rw [e, smul_comm d, ← smul_sub, inv_smul_smul₀ pos.ne'])
  rw [eq_add_of_sub_eq' e, Nat.cast_smul_eq_nsmul]; clear e l pos
  induction n with
  | zero => rw [zero_smul, add_zero]; exact (Rk.real_eq_zero z).le
  | succ n ih =>
    refine (ex_step (𝔸 := 𝔸) (a := v + n • 𝔸.h) (⊤ : GradedSubmodules M) (by module) fun _ => T.2 ..).trans (add_nonpos ?_ (mul_nonpos_of_nonneg_of_nonpos (by positivity) ih))
    exact (s.submoduleKoszulLength_top_eq_zero 𝔸 ample.cv (convex_add first (convex_nsmul ample.cv n))).le

variable [NeZero d]

variable (d) in
theorem exists_generates (n : ℕ) : ∃ N ≥ n, ∃ C ≥ (1 : ℝ), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} (𝔸) [Same (Y.all.axes H) 𝔸] {c : Deg H}
    {Z : GradedSubmodules M} {δ}, IsSheaf M → IsAmple (Y.all.rich H) 𝔸.h → IsConvex (c - N • 𝔸.h).1 → (∀ a ∈ ray 𝔸.h c N, submoduleKoszulLength 𝔸.cen 𝔸.h Z a ≤ δ) → ∀ {a b e} (am : IsAmple (Y.all.rich H) e),
    a + e = b → IsConvex (a - c + n • 𝔸.h).1 → IsConvex (c + n • 𝔸.h - b).1 → ∀ {V W}, (∀ j, V ≤ Submodule.comap (M.act a b (am.axes.x j)).hom W) →
      ex (Z.1 b) W ≤ C * δ + (d + 1) * ex (Z.1 a) V := by
  obtain ⟨N, le, C, one, spread⟩ := exists_window d (2 * n + d * (2 * n))
  refine ⟨N, by omega, C, one, fun {P _ X Y H M} 𝔸 _ c Z δ s ample first near a b e am eq lo hi V W l => ?_⟩
  subst eq
  have := s.lengths; have nef := ample.cv
  have short : IsConvex ((2 * n) • 𝔸.h - e).1 := convex_add lo hi
  refine (ex_step (𝔸 := am.axes) Z rfl l).trans (add_le_add (isNear_iff.1 ((spread 𝔸 s ample first near (a := a - d • e) ⟨?_, ?_⟩).1 am.cv
    (convex_add short (convex_nsmul nef (d * (2 * n))))) am.axes rfl _ rfl) le_rfl)
  exacts [show IsConvex (_ + _ : Deg H).1 from convex_add (convex_add lo (convex_nsmul short d) rfl) (convex_nsmul nef n),
    show IsConvex (_ - _ : Deg H).1 from convex_add (convex_add hi (convex_nsmul am.cv (d + 1)) rfl) (convex_nsmul nef (n + d * (2 * n)))]

theorem exists_cover_of_higher_degree {k} {u : κ → Fin k → Shifted M e} {W : GradedSubmodules (power M κ)} (s : IsSheaf M) (am : IsAmple (Y.all.rich H) v) (up : IsAmple (Y.all.rich H) (a - e))
    (le : ((slides u).app v (v + e)).range ≤ W.1 _) : ∃ w : κ → Fin (d + 1) × Fin k → Shifted M a,
    (∀ j, ((slides u).app v (v + e)).range ≤ ((twistedMap (slides w) ⊤).1 (v + a)).comap ((power M κ).act _ _ (up.axes.x j)).hom) ∧
      ∀ b, IsAmple (Y.all.rich H) (b - (v + a)) → ex ((twistedMap (slides w) ⊤).1 b) (W.1 b) ≤ 0 := by
  have := s.lengths
  obtain ⟨w, key⟩ : ∃ w : κ → Fin (d + 1) × Fin k → Shifted M a, ∀ b c x, (slides w).app b c x =
      (slides u).app (b + (a - e)) c (∑ j, (power M _).act b _ (up.axes.x j) fun i => x (j, i)) :=
    ⟨fun l i => ((Shifted.central M (a - e) (up.axes.cen i.1)).comp (u l i.2)).cast (sub_add_cancel ..), fun b c x => funext fun l => by
      rw [map_sum]; exact (mat_apply ..).trans ((Fintype.sum_prod_type _).trans (.trans (sum_congr rfl fun j _ => (mat_apply (fun l i => (u l i).app _ c) _ l).symm) (Finset.sum_apply ..).symm))⟩
  refine ⟨w, ?_, fun b later => ?_⟩
  · rintro j _ ⟨x, rfl⟩
    rw [Submodule.mem_comap, twistedMap_apply _ _ rfl]
    refine ⟨fun i => if i.1 = j then x i.2 else 0, trivial, (key ..).trans (.trans (congrArg _ ?_) ((slides u).comm rfl (by module) _ x))⟩
    refine (Fintype.sum_eq_single j fun l n => ?_).trans (by simp only [ite_true])
    simp only [n, ite_false]; exact map_zero ((power M (Fin k)).act v _ (up.axes.x l)).hom
  have null := (s.pow (Fin k)).generates (twistedComap (slides u) W) (b := b - a + (a - e)) am (by convert later.add up.nef using 1; module) (LinearMap.range_le_iff_comap.1 le).ge
  replace null := (ex_map ((slides u).app _ (b - a + (a - e) + e)) ⊤ (W.1 _)).trans_le null
  rw [show b - a + (a - e) + e = b by module] at null
  refine (ex_mono ?_ le_rfl).trans null
  rintro _ ⟨x, -, rfl⟩; exact ⟨_, trivial, (key ..).symm⟩

set_option maxHeartbeats 1000000 in
variable (d) in
theorem exists_image (L : ℕ) : ∃ (N : ℕ) (C : ℝ), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y Y' : X.Over} {H} {M : Y.Mod H} {M' : Y'.Mod H} {g : Copy 1 M M'} {κ : Type}
    [Fintype κ], IsSheaf M → IsSheaf M' → (∀ ⦃a₀ : Deg H⦄, IsConvex a₀.1 → ∀ V, ∃ W, g.Reaches a₀ (GradedSubmodules.gen (M := power M κ) (a := a₀) V) W) →
    ∀ (Z : GradedSubmodules (power M κ)) ⦃h c δ⦄, IsAmple (Y.all.rich H) h → 0 < δ → IsConvex (c - N • h).1 → IsNear (GradedSubmodules.mod Z) h (ray h c N) δ →
    ∃ (α : Type) (_ : Fintype α) (u : κ → α → Shifted M' (c - (L + 1) • h)), letI R := twistedMap (slides u) ⊤
      (∀ b, IsConvex (b - (c - L • h)).1 → R.1 b ≤ copied g (Z.1 b)) ∧ IsNear (GradedSubmodules.mod R) h (ray h c L) (C * δ) ∧
        ∀ b, Dom (Y.all.rich H) ((L : ℝ) • h) (b - c) → dm (Z.1 b) ≤ dm (R.1 b) + C * δ := by
  obtain ⟨N₃, l₃, B₃, B3, spread⟩ := exists_window d (L + 1)
  obtain ⟨N₂, l₂, B₂, B2, gen₂⟩ := exists_generates d (L + d + 2)
  obtain ⟨p, hp⟩ : ∃ p, koszulPassCostBound (d + 1) (d + 1) (d + 1) = p := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = N₂ + N₃ + p + (d + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨N, l₁, B, B1, gen₁⟩ := exists_generates d n
  obtain ⟨A, A0, hA⟩ : ∃ A ≥ 0, A = 2 ^ p * (1 + 2 ^ (d + 1) * B) := ⟨_, by positivity, rfl⟩
  obtain ⟨D, D0, hD⟩ : ∃ D ≥ 0, D = B₂ * A + (d + 1) * (B₂ * A + (d + 1)) := ⟨_, by positivity, rfl⟩
  refine ⟨N, max (B₃ * A + 2 ^ (d + 1) * D) (B + D), fun {P _ X Y Y' H M M' g κ _} s s' covers Z h c δ am δ0 first reg => ?_⟩
  have := s.plain.space; have := s'.plain.space; have nef := am.cv
  have start (j : ℕ) (l : j ≤ N) := convex_ray (n := 0) first nef mem_ray j
  have above {b} (l : IsConvex (b - (c - n • h) - h).1) : IsAmple (Y.all.rich H) (b - (c - n • h)) := by simpa using am.add (show b - (c - n • h) - h ∈ _ from l)
  have more {j} (l : j ≤ n) : IsConvex (n • h - j • h).1 := convex_of (convex_smul nef (t := n - j) (by simpa))
  obtain ⟨W, eq, near, cover, -⟩ := covers (start n l₁) (Z.1 _)
  have sub := (gen_le (V := Z.1 (c - n • h)) (Z := Z)).2 le_rfl
  have close {b} {j : ℕ} (m : Dom (Y.all.rich H) ((j : ℝ) • h) (b - c)) (l : j + 1 ≤ n) : ex (Z.1 b) ((GradedSubmodules.gen (Z.1 (c - n • h))).1 b) ≤ B * δ := by
    simpa only [ex, Rk.real_self, mul_zero, add_zero] using gen₁ am.axes (s.pow κ) am first (isNear_iff.1 reg am.axes rfl) (above (convex_add m.plus (more l)))
      (add_sub_cancel (c - n • h) b) (convex_of (convex_smul nef le_rfl) (by rw [IsAmple.axes_h]; module))
      (convex_add m.minus (more (j := j) (by omega)) (by rw [IsAmple.axes_h]; module)) fun _ => (gen_le.1 le_rfl).trans ((GradedSubmodules.gen (Z.1 (c - n • h))).2 ..)
  generalize GradedSubmodules.gen (Z.1 (c - n • h)) = G at eq near sub close
  rw [hp] at near
  obtain ⟨𝔹, _, rfl, near⟩ := near am
  replace near (a) (m : a ∈ ray 𝔹.h c (N₂ + N₃)) : submoduleKoszulLength 𝔹.cen 𝔹.h W a ≤ A * δ := by
    rw [hA, mul_assoc]
    refine near (convex_add (dom_ray (Y := Y) nef m).plus (more (j := N₂ + N₃ + p + 1) (by omega))) (by positivity) (isNear_iff.2 fun 𝔸 _ e b k => ?_)
    replace k := ray_trans m le_rfl k
    have := abs_submoduleKoszulLength_sub_le_of_ray (a := b) 𝔸 sub fun _ l => close (dom_ray nef (ray_trans k le_rfl (e ▸ l))) hn.ge
    rw [e] at this; linarith only [neg_le_of_abs_le this, isNear_iff.1 reg 𝔸 e b (ray_mono (by omega) k)]
  obtain ⟨e, v, ample, lo, hi, k, u, le, small⟩ := cover (a := c - (L + 1) • 𝔹.h) (am.smul one_half_pos) (convex_add (more (j := L + 2) (by omega)) (am.smul one_half_pos).cv) δ δ0
  have up : IsAmple (Y'.all.rich H) (c - (L + 1) • 𝔹.h - e) := by convert ample.add (show _ - _ ∈ _ from hi) using 1; module
  have later {b} (m : IsConvex (b - (c - L • 𝔹.h)).1) : IsAmple (Y'.all.rich H) (b - (v + (c - (L + 1) • 𝔹.h))) := by
    convert (IsAmple.smul (A := Y'.all.rich H) am one_half_pos).add (show _ + _ ∈ _ from convex_add m (convex_add lo hi rfl) rfl) using 1; module
  obtain ⟨w, first', null⟩ := exists_cover_of_higher_degree s' ample up le
  have high {b} (m : IsConvex (b - (c - L • 𝔹.h)).1) := eq (above (convex_add m (more (j := L + 1) (by omega))) (b := b))
  have cv {b} (m : IsConvex (b - (c - L • 𝔹.h)).1) : IsConvex b.1 := convex_add m (start L (by omega))
  have inside {b} (m : IsConvex (b - (c - L • 𝔹.h)).1) : (twistedMap (slides w) ⊤).1 b ≤ W.1 b := high m ▸ le_subspaceCopy_of_excess_nonpos g (cv m) (high m ▸ null b (later m))
  have fills {b} (m : IsConvex (b - (c - L • 𝔹.h)).1) (l : IsConvex (c + (L + d + 2) • 𝔹.h - b).1) : ex (W.1 b) ((twistedMap (slides w) ⊤).1 b) ≤ D * δ := by
    have low : IsConvex (v + e - c + (L + d + 2) • 𝔹.h).1 := convex_add (convex_add ample.cv lo rfl) (convex_smul nef (t := d + 1 / 2) (by positivity))
    have one := gen₂ 𝔹 (s'.pow κ) am (start N₂ (by omega)) (fun a m => near a (ray_mono (by omega) m)) up (by module) low (convex_add l (later m).cv) first'
    grw [gen₂ 𝔹 (s'.pow κ) am (start N₂ (by omega)) (fun a m => near a (ray_mono (by omega) m)) (later m) (add_sub_cancel ..) (convex_add low up.cv) l
      fun _ => (twistedMap (slides w) ⊤).2 .., one, show ex _ ((slides u).app v (v + e)).range ≤ δ from small, hD]
    linarith only
  refine ⟨_, inferInstance, w, fun b m => (inside m).trans ((high m).trans_le (First.subspaceCopy_mono g (sub b))), isNear_iff.2 fun 𝔸 _ e a m => ?_, fun b m => ?_⟩
  · replace m := dom_ray (Y := Y') nef m
    have low (j : ℕ) : IsConvex (a + j • 𝔹.h - (c - L • 𝔹.h)).1 := convex_add m.plus (convex_nsmul nef j)
    have gap := (homol_near (D := Whole.diff (power M' κ) 𝔸.cen 𝔹.h a) (Submodule.pi_mono (s := .univ) fun T _ => inside (low #T))).trans ((ex_pi ..).trans_le
      (sum_le_card_nsmul _ _ _ fun T _ => fills (low #T) (convex_add m.minus (convex_smul nef (t := d + 2 - #T) (sub_nonneg.2 (mod_cast (card_finset_fin_le T).trans (by omega)))))))
    rw [← chains_zero, ← chains_zero, ← submoduleKoszulLength, ← submoduleKoszulLength, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul] at gap
    grw [← le_max_left]; push_cast at gap
    linarith only [abs_le.1 gap, isNear_iff.1 ((spread 𝔹 (s'.pow κ) am (start N₃ (by omega)) (fun a m => near a (ray_mono (by omega) m))
      (m.of_le am.nef (by simp))).1 nef (convex_of (convex_nsmul nef L))) 𝔸 e a rfl]
  have low : IsConvex (b - (c - L • 𝔹.h)).1 := convex_of m.plus
  have one := fills low (convex_add m.minus (convex_nsmul nef (d + 2))); have two := close m (by omega)
  rw [ex_of_le (inside low), high low, First.length_subspaceCopy g (cv low)] at one; rw [ex_of_le (sub b)] at two
  grw [← le_max_right]; linarith only [one, two]

variable (d) in
theorem exists_prepare : ∃ (N : ℕ → ℕ) (C : ℕ → ℝ), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} {ε : ℝ}, IsSheaf M → X.IsBig H → 0 < ε →
    ∃ (Y' : X.Over) (M' : Y'.Mod H) (g : Copy 1 M M'), IsSheaf M' ∧ (∀ n₀, g.Keeps n₀) ∧ (∀ ⦃a : Deg H⦄, IsConvex a.1 → dim M' a = dim M a + ε * X.vol a ∧
      ∀ ⦃v : Deg H⦄ ⦃r δ : ℝ⦄, IsConvex v.1 → 0 < δ → Kernels M a (v + δ • (convex P).polar H) r → Kernels M' a v r) ∧ ∀ (κ : Type) [Fintype κ] (Z : GradedSubmodules (power M κ)),
    (∀ ⦃a₀ : Deg H⦄, IsConvex a₀.1 → ∃ W, g.Reaches a₀ (GradedSubmodules.gen (Z.1 a₀)) W) ∧
    ∀ L ⦃h c δ⦄, IsAmple (Y.all.rich H) h → 0 < δ → IsConvex (c - N L • h).1 → IsNear (GradedSubmodules.mod Z) h (ray h c (N L)) δ →
      ∃ (α : Type) (_ : Fintype α) (u : κ → α → Shifted M' (c - (L + 1) • h)), letI R := twistedMap (slides u) ⊤
        (∀ b, IsConvex (b - (c - L • h)).1 → R.1 b ≤ copied g (Z.1 b)) ∧ IsNear (GradedSubmodules.mod R) h (ray h c L) (C L * δ) ∧
          ∀ b, Dom (Y.all.rich H) ((L : ℝ) • h) (b - c) → dm (Z.1 b) ≤ dm (R.1 b) + C L * δ := by
  choose N C image using exists_image d
  refine ⟨N, C, fun s big pos => ?_⟩
  obtain ⟨M', g, s', keeps, same, covers⟩ := s.exists_covers big pos
  exact ⟨_, M', g, s', keeps, same, fun κ _ Z => ⟨fun _ p => covers κ p _, fun L => image L s s' (covers κ) Z⟩⟩

end FormsAsCovers.Summit.Products.Rough
