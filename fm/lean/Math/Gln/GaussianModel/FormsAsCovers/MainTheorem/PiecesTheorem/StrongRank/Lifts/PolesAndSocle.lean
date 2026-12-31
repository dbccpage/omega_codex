import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Lifts.KoszulHomologyEuler
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Rays.SubquotientRules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.RankHypotheses

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Rays

open CategoryTheory RamanujanBound RamanujanBound.Axes Transport GenericFibreTheory.Rational Generic QuaternionForms Filter
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Rate.Fast (HasRows len_toSpaces)
open Transport.Frame (rowModuleFunctor gauge_eq)
open Robustness.Values (Bed Hall)

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _
open Products.Rough (HasLengths Finite' ex dm convex_of convex_add convex_smul)
open Robustness.Values (convex_nsmul)

variable {P K : Type} [Divisors P] [GaussianFoundations.Laurent.OpField K] {d : ℕ} {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {Q : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}
  {a b c g π π' : Deg H} {η δ m : ℝ} {𝔸 : Axes (𝕐.all.deg H) d}

open Tests.Filtration (of_mem)
open Robustness.Link (kos)

variable (Q π) in
structure IsPole where
  s : Subring.center (𝕐.all.Alg H)
  cv : IsConvex π.1
  mem : s.1 ∈ 𝕐.all.deg H π
  bij ⦃a b : Deg H⦄ : IsConvex a.1 → a + π = b → Function.Bijective (Q.act a b s)

namespace IsPole

noncomputable def zero : IsPole Q 0 := ⟨1, (convex P).Convex.zero_mem, SetLike.one_mem_graded _, fun a _ _ e => by
  rw [← e, add_zero, OneMemClass.coe_one, GrMod.act_one]; exact Function.bijective_id⟩

noncomputable def add (p : IsPole Q π) (q : IsPole Q π') : IsPole Q (π + π') := ⟨q.s * p.s, convex_add p.cv q.cv rfl, add_comm π' π ▸ SetLike.mul_mem_graded q.mem p.mem, fun a _ cv e => by
  rw [MulMemClass.coe_mul, act_comp Q (b := a + π) (by rw [add_sub_cancel_left]; exact p.mem)]; exact (q.bij (convex_add cv p.cv rfl) ((add_assoc ..).trans e)).comp (p.bij cv rfl)⟩

noncomputable def nsmul (p : IsPole Q π) (n : ℕ) : IsPole Q (n • π) :=
  have key : ∃ q : IsPole Q (n • π), q.s = p.s ^ n := by
    induction n with
    | zero => rw [zero_nsmul]; exact ⟨zero, (pow_zero _).symm⟩
    | succ n ih => obtain ⟨q, e⟩ := ih; rw [succ_nsmul, pow_succ', ← e]; exact ⟨q.add p, rfl⟩
  ⟨p.s ^ n, key.choose.cv, key.choose_spec ▸ key.choose.mem, key.choose_spec ▸ key.choose.bij⟩

theorem length_obj_eq_of_isPole (p : IsPole Q π) (cv : IsConvex a.1) (e : a + π = b) : elen (Q.obj b) = elen (Q.obj a) := (objectLength_congr (LinearEquiv.ofBijective _ (p.bij cv e)).toModuleIso).symm

theorem ker_le (p : IsPole Q π) (q : IsPole Q π') (z : Subring.center (𝕐.all.Alg H)) (m : z.1 ∈ 𝕐.all.deg H g) (x : IsConvex a.1) (y : IsConvex g.1) (e : a + π = b) (k : b + g + π' = c) :
    Rk (Q.act b c (q.s * z).1).hom.ker ⊥ ≤ Rk (Q.act a (a + g) z).hom.ker ⊥ := by
  refine le_trans (Rk.mono (fun w l => ?_) (Submodule.map_bot _).le) (Rk.map_le (Q.act a b p.s).hom ..)
  obtain ⟨v, rfl⟩ := (p.bij x e).2 w
  refine ⟨v, ?_, rfl⟩
  rw [LinearMap.mem_ker, MulMemClass.coe_mul, act_comp Q (b := b + g) (by rwa [add_sub_cancel_left])] at l
  replace l := (injective_iff_map_eq_zero _).1 (q.bij (convex_add (convex_add x p.cv e.symm) y rfl) k).1 _ l
  exact (injective_iff_map_eq_zero _).1 (p.bij (b := b + g) (convex_add x y rfl) (by rw [← e, add_right_comm])).1 _
    ((act_central z m (by rw [← e, add_sub_cancel_left]; exact p.mem) rfl v).symm.trans l)

theorem kos_le (p : IsPole Q π) (q : IsPole Q π') (x : IsConvex a.1) (y : IsConvex 𝔸.h.1) : kos Rk Q (q.s * 𝔸.cen ·) (𝔸.h + π') (a + π) ≤ koszul 𝔸 Q a := by
  have bij (n : ℕ) := (p.add (q.nsmul n)).bij (b := a + π + n • (𝔸.h + π')) (convex_add x (convex_nsmul y n) rfl) (by module)
  let f := LinearMap.piMap fun U : Finset (Fin (d + 1)) => (Q.act (a + U.card • 𝔸.h) (a + π + U.card • (𝔸.h + π')) (p.add (q.nsmul U.card)).s).hom
  have both : Function.Bijective f := Function.Bijective.piMap fun _ => bij _
  refine (Robustness.Link.homology_near Rk f (D := Products.Whole.diff Q 𝔸.cen 𝔸.h a) (E := Products.Whole.diff Q _ _ _) fun w => funext fun U => ?_).trans ?_; swap
  · rw [LinearMap.range_eq_top.2 both.2, LinearMap.ker_eq_bot.2 both.1, ← koszul_whole]; simp
  change (Q.act _ _ _).hom (Products.Whole.diff Q 𝔸.cen 𝔸.h a w U) = _
  rw [Products.Whole.diff_apply, Products.Whole.diff_apply, map_sum]
  refine Finset.sum_congr rfl fun i m => (map_zsmul ..).trans (congrArg _ ?_)
  have card := Finset.card_erase_add_one m
  refine congr($((act_comp Q (?_ : (𝔸.cen i).1 ∈ _) _ _).symm.trans ((congrArg _ ?_).trans (act_comp Q (b := a + π + (U.erase i).card • (𝔸.h + π'))
    (?_ : (p.add (q.nsmul (U.erase i).card)).s.1 ∈ _) (a + π + U.card • (𝔸.h + π')) (q.s * 𝔸.cen i).1))) (w (U.erase i)))
  · convert 𝔸.mem i using 2; rw [← card]; module
  · exact congrArg Subtype.val (show q.s ^ U.card * p.s * 𝔸.cen i = q.s * 𝔸.cen i * (q.s ^ (U.erase i).card * p.s) by rw [← card]; ring)
  convert (p.add (q.nsmul (U.erase i).card)).mem using 2; module

variable (d) in
def stepCount : ℕ := (d + 1 + (d + 1) + 1) * (d + 1 + (d + 1) + (d + 1) + 1)

theorem koszul_le [NeZero d] (p : IsPole Q π) (q : IsPole Q π') (x : IsConvex a.1) (y : IsConvex 𝔸.h.1) (am : IsAmple (𝕐.all.rich H) g) (e : 𝔸.h + π' = g) (k : a + π = b)
    (l : ∀ n ≤ stepCount d, koszul 𝔸 Q (a + n • 𝔸.h) ≤ .ofReal η) : koszul am.axes Q b ≤ .ofReal (((d + 2) * 2 ^ stepCount d : ℕ) * η) := by
  subst e k
  have mem i : (q.s * 𝔸.cen i).1 ∈ 𝕐.all.deg H (𝔸.h + π') := add_comm π' _ ▸ SetLike.mul_mem_graded q.mem (𝔸.mem i)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]; push_cast; rw [mul_assoc]
  refine (Robustness.Link.Wide.koszul_le_kos ..).trans (mul_le_mul_right ?_ _)
  refine Robustness.Link.kos_product Rk (z := am.axes.cen) (m := d + 1) (Ω := fun n => {b | ∃ j, j + n ≤ stepCount d ∧ a + j • 𝔸.h + (π + j • π') = b}) mem mem am.axes.mem
    (fun i j => Set.mem_of_eq_of_mem (congrArg Subtype.val (mul_pow (q.s * 𝔸.cen i) (q.s * 𝔸.cen j) _)) (Ideal.mul_mem_left _ _
      (Transport.mem_span (𝔸' := am.axes) (A := 𝕐.all.rich H) am.nef (sub_self ((d + 1) • (𝔸.h + π')) ▸ zero_mem _) (SetLike.pow_mem_graded (d + 1) (mem j)))))
    ⟨fun _ _ _ _ ⟨j, _, e⟩ => ⟨j, by omega, e⟩, ?_⟩ (fun _ ⟨j, le, e⟩ => and_self_iff.2 (e ▸ ((p.add (q.nsmul j)).kos_le q (convex_add x (convex_nsmul y j) rfl) y).trans (l j le)))
    (n := stepCount d) rfl _ ⟨0, by simp, by simp⟩
  rintro v m n _ ⟨j, _, rfl⟩
  obtain rfl : v = 𝔸.h + π' := by simpa using m
  exact ⟨j + 1, by omega, by module⟩
end IsPole

theorem clear_of (l : koszul 𝔸 Q a ≤ .ofReal η) (e : a + 𝔸.h = b) : Clear Q a b η := by
  subst e; exact ⟨𝔸.x, fun j => by rw [add_sub_cancel_left]; exact 𝔸.mem j, (gauge_eq ..).ge.trans (socle_le_koszul.trans l)⟩

variable [NeZero d]

theorem clear_of_koszul_le (n : ℕ) (cv : b - a ∈ (𝕐.all.rich H).nef) (le : n • 𝔸.h - (b - a) ∈ (𝕐.all.rich H).nef) (l : ∀ j < (d + 1) * n, koszul 𝔸 Q (a + j • 𝔸.h) ≤ .ofReal η) :
    Clear Q a b (((d + 2) ^ ((d + 1) * n) : ℕ) * η) := by
  obtain ⟨y, deg, skoda⟩ := Robustness.Link.Wide.hasSkoda _ cv
  refine ⟨(y ·), deg, ?_⟩
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← gauge_eq]; push_cast
  refine (Gauge.mono_left _ fun v z => mem_torsion.2 fun c late t m => ?_).trans (gauge_torsion (A := 𝕐.all.rich H) (q := a + ((d + 1) * n) • 𝔸.h) _ (by simp) l)
  obtain ⟨u, -, rfl⟩ := skoda (c - b) (by convert add_mem late (nsmul_mem le (d + 1)) using 1; module) t (by rwa [sub_add_sub_cancel])
  rw [Generic.act_sum]
  exact Finset.sum_eq_zero fun j _ => congr($(act_comp Q (deg j) c (u j)) v).trans ((congrArg _ ((Submodule.mem_iInf _).1 z j)).trans (map_zero (Q.act b c (u j)).hom))

omit [NeZero d] in
theorem small_earlier (U : ∀ a, Submodule Kᵐᵒᵖ (Q.obj a)) (keeps : ∀ ⦃a b s⦄, s ∈ 𝕐.all.deg H (b - a) → U a ≤ (U b).comap (Q.act a b s).hom) (n : ℕ) (e : a + n • 𝔸.h = b)
    (l : ∀ j < n, koszul 𝔸 Q (a + j • 𝔸.h) ≤ .ofReal η) (last : Rk (U b) ⊥ ≤ .ofReal η) : Rk (U a) ⊥ ≤ .ofReal (((d + 2) ^ n : ℕ) * η) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  induction n generalizing a with
  | zero => rw [zero_smul, add_zero] at e; subst e; simpa
  | succ n ih =>
  refine ((clear_of (by simpa using l 0) rfl).le fun s m => (Rk.mono_left (Submodule.map_le_iff_le_comap.2 (keeps m))).trans
    (ih (a := a + 𝔸.h) (by rw [← e]; module) fun j _ => by rw [add_assoc, ← succ_nsmul']; exact l _ (by omega))).trans ?_
  rw [← mul_assoc, ← add_one_mul]; gcongr; norm_cast; nlinarith only [pow_succ (d + 2) n, Nat.one_le_pow n (d + 2) (by omega)]

variable (d) in
theorem exists_loss (J n : ℕ) (m0 : 0 ≤ m) (pos : 0 < δ) : ∃ R : ℕ, ∀ᶠ η in nhdsWithin 0 (.Ioi 0), ∀ {P K : Type} [Divisors P] [GaussianFoundations.Laurent.OpField K] [Algebra ℚ Kᵐᵒᵖ] {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H}
    {Q : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (𝔸 𝔹 ℭ : Axes (𝕐.all.deg H) d) {o : Deg H}, ℭ.h ∈ (𝕐.all.rich H).nef → n • 𝔹.h - ℭ.h ∈ (𝕐.all.rich H).nef →
    (∀ k j : ℕ, elen (Q.obj (k • 𝔸.h + o + j • ℭ.h)) ≠ ⊤) → (∀ k ∈ Set.Icc 1 (J + 1), letI a := k • 𝔸.h + o; koszul 𝔸 Q a ≤ .ofReal η ∧
      ∀ j ≤ R, koszul 𝔹 Q (a + j • 𝔹.h) ≤ .ofReal η ∧ koszul ℭ Q (a + j • ℭ.h) ≤ .ofReal η ∧ elen (Q.obj (a + j • ℭ.h)) ≤ .ofReal m) →
    ∃ z : Subring.center (𝕐.all.Alg H), z.1 ∈ 𝕐.all.deg H ℭ.h ∧ ∀ k ∈ Set.Icc 1 J, letI a := k • 𝔸.h + o
      Rk (Q.act a (a + ℭ.h) z).hom.ker ⊥ ≤ .ofReal δ ∧ (elen (Q.obj (a + ℭ.h))).toReal - (elen (Q.obj a)).toReal ≤ δ := by
  obtain ⟨T, η₀, η0, slow⟩ := exists_slow d m pos
  obtain ⟨ε, ε0, less⟩ := exists_pos_mul_lt pos (((d + 2) ^ (J + 1) : ℕ) * (d + 2))
  obtain ⟨t, big⟩ := ENNReal.exists_nat_mul_gt (ENNReal.ofReal_pos.2 ε0).ne' (ENNReal.ofReal_ne_top (r := m))
  obtain ⟨L, hL⟩ : ∃ L, (d + 1) * (t + 1) = L := ⟨_, rfl⟩
  refine ⟨T + L * n, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT η0, Ioc_mem_nhdsGT ε0, Ioc_mem_nhdsGT (show 0 < ε / ((d + 2) ^ (L * n) : ℕ) by positivity)]
    with η ⟨p, l₀⟩ ⟨_, l₁⟩ ⟨_, l₂⟩ P K _ _ _ 𝕏 𝕐 H Q 𝔸 𝔹 ℭ o nef le fin rows
  have top := (rows (J + 1) (by simp)).2
  obtain ⟨z, mem, lose⟩ := exists_central (V := Q) (a := (J + 1) • 𝔸.h + o) (q := (J + 1) • 𝔸.h + o + (L * n) • 𝔹.h) (k := t) (ε := .ofReal ε) Robustness.Link.Wide.hasSkoda nef
    (by have := (top 0 zero_le).2.2; rw [zero_smul, add_zero] at this; exact this.trans_lt (big.trans_le (by gcongr; simp))) (by rw [hL]; convert nsmul_mem le L using 1; module)
  have last : Rk (Q.act ((J + 1) • 𝔸.h + o) ((J + 1) • 𝔸.h + o + ℭ.h) z).hom.ker ⊥ ≤ .ofReal ((d + 2) * ε) := by
    rw [← gauge_eq]
    refine (Gauge.triangle ..).trans ((add_le_add ((Gauge.mono_left _ (LinearMap.ker_le_comap _)).trans lose) (gauge_torsion (L * n) (by simp) fun j _ => (top j (by omega)).1)).trans ?_)
    replace l₂ := ENNReal.ofReal_le_ofReal ((le_div_iff₀' (by positivity)).1 l₂)
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] at l₂; push_cast at l₂
    grw [l₂, ← add_one_mul, ENNReal.ofReal_mul' ε0.le]; norm_cast
  refine ⟨z, mem, fun k ⟨_, _⟩ => ⟨?_, ?_⟩⟩
  · refine (small_earlier (𝔸 := 𝔸) (a := k • 𝔸.h + o) (fun a => (Q.act a (a + ℭ.h) z).hom.ker) (fun a b s m v l => (act_central z mem m rfl v).trans ((congrArg _ l).trans (map_zero _)))
      (J + 1 - k) (by rw [sub_nsmul _ (by omega)]; module) (fun j _ => ?_) last).trans (ENNReal.ofReal_le_ofReal (by grw [Nat.sub_le, ← less, mul_assoc]))
    rw [add_right_comm, ← add_smul]
    exact (rows _ ⟨by omega, by omega⟩).1.trans (ENNReal.ofReal_le_ofReal (l₁.trans (le_mul_of_one_le_left ε0.le (by norm_cast; omega))))
  have size a : (elen (Q.obj a)).toReal = dm (⊤ : Submodule Kᵐᵒᵖ (Q.obj a)) := by rw [elen_eq_top_bot, gauge_eq]; rfl
  have := slow (fun j => (elen (Q.obj (k • 𝔸.h + o + j • ℭ.h))).toReal) fun j _ => by
    obtain ⟨-, x, y⟩ := (rows k ⟨by omega, by omega⟩).2 j (by omega)
    refine ⟨ENNReal.abs_toReal.trans_le (ENNReal.toReal_le_of_le_ofReal m0 y), le_of_eq_of_le ?_ (((ENNReal.ofReal_le_ofReal_iff p.le).1 ((euler _ fun i => ?_).trans x)).trans l₀)⟩
    · simp only [← size, fwdDiff_iter_eq_sum_shift]
      exact congrArg abs <| Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul i, mul_one, add_smul, add_assoc (k • 𝔸.h + o)]
    rw [add_assoc, ← add_smul]; exact ⟨by rw [← gauge_eq, ← elen_eq_top_bot]; exact fin _ _⟩
  rw [one_smul, zero_smul, add_zero] at this; exact le_of_abs_le this

end FormsAsCovers.Summit.Prime.Rays
