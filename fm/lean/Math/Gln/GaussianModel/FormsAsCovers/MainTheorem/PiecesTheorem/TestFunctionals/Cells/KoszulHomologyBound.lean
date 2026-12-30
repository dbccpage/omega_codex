import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.Charts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.Summand

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Model Model.Over Finset CategoryTheory
open Robustness.Hodge (homol delta delta_apply Idx)

variable {B : Ground} {P ν K : Type} [Limit.Divisors P] [OpField K] {d r : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν]
  (𝔹 : RamanujanBound.Axes (Y.all.deg H) r)

theorem homol_le (M : RamanujanBound.GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) (c) (p : ℕ) : letI D := Model.koszul 𝔹 M (c + #· • 𝔹.h); homol 𝔹 M p (c + p • 𝔹.h) ≤ Rk D.ker D.range := by
  let π (q : ℤ) b : (∀ T : Finset (Fin (r + 1)), M.obj (c + #T • 𝔹.h)) →ₗ[Kᵐᵒᵖ] Idx r q → M.obj b := .pi fun T => (M.act _ b 1).hom ∘ₗ .proj T.1
  have back {a b} (e : a = b) v : M.act b a 1 (M.act a b 1 v) = v := by subst e; simp [M.act_one]
  have key {q q' : ℤ} {a b} (e : q + 1 = q') (x : c + q • 𝔹.h = a) (y : c + q' • 𝔹.h = b) w : π q' b (Model.koszul 𝔹 M _ w) = delta 𝔹 M q q' a b (π q a w) := funext fun U => by
    have u : c + #U.1 • 𝔹.h = b := by rw [← natCast_zsmul, U.2, y]
    subst u
    rw [delta_apply]
    refine .trans (by simp [π, M.act_one]) ((block_apply (v := w) ..).trans (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun T n => ?_) fun T => ?_).symm : Model.koszul 𝔹 M _ w U.1 = _)
    · rw [show RamanujanBound.Koszul.coef 𝔹.cen U.1 T = 0 from sum_eq_zero fun i m => by
        have : U.1.erase i ≠ T := fun k => n ⟨⟨T, by have := U.2; have := card_erase_add_one m; rw [← k]; omega⟩, rfl⟩
        simp [this, this.symm]]; simp
    · exact congr($(RamanujanBound.Axes.one_comp_act M (show c + #T.1 • 𝔹.h = a by rw [← natCast_zsmul, T.2, x]) _) (w T.1))
  rw [homol, gauge_eq]
  refine (Rk.mono (fun v z => ?_) ?_).trans (Rk.map_le (π p _) ..)
  swap; rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨_, (key (sub_add_cancel ..) (by module) (by simp) w).symm⟩
  obtain ⟨w, rfl, off⟩ : ∃ w, π p _ w = v ∧ ∀ T, #T ≠ p → w T = 0 := ⟨fun T => if h : (#T : ℤ) = p then M.act _ _ 1 (v ⟨T, h⟩) else 0,
    funext fun T => (congrArg _ (dite_eq_left T.2)).trans (back (by rw [Int.natCast_inj.1 T.2]) _), fun T n => by simp [n]⟩
  refine ⟨w, LinearMap.mem_ker.2 (funext fun U => ?_), rfl⟩
  by_cases e : #U = p + 1
  · exact (back (b := c + p • 𝔹.h + 𝔹.h) (by rw [e]; module) _).symm.trans ((congrArg _ (congrFun ((key (q := p) rfl (by simp) (by module) w).trans z) ⟨U, mod_cast e⟩)).trans (map_zero _))
  exact (koszul_apply ..).trans (sum_eq_zero fun i m => by rw [off _ (by have := card_erase_add_one m; omega)]; simp)

structure Window (Y : X.Over) (H : (convex P).Convex) (r : ℕ) where
  h : Deg H
  x : Fin (r + 1) → Y.all.Alg H
  mem (i) : x i ∈ Y.all.deg H h

abbrev Window.of : Window Y H r := ⟨𝔹.h, 𝔹.x, 𝔹.mem⟩

def Window.koszul (W : Window Y H r) (V : RamanujanBound.GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) (c : Finset (Fin (r + 1)) → Deg H) : Module.End Kᵐᵒᵖ (∀ T, V.obj (c T)) :=
  .pi fun T => ∑ i ∈ T, RamanujanBound.Koszul.sign i T • ((V.act (c (T.erase i)) (c T) (W.x i)).hom ∘ₗ .proj (T.erase i))

theorem Window.koszul_apply (W : Window Y H r) (V : RamanujanBound.GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) (c v T) :
    W.koszul V c v T = ∑ i ∈ T, RamanujanBound.Koszul.sign i T • V.act (c (T.erase i)) (c T) (W.x i) (v (T.erase i)) := by simp [Window.koszul]

theorem Window.koszul_of (V : RamanujanBound.GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) (c) : (Window.of 𝔹).koszul V c = Model.koszul 𝔹 V c :=
  LinearMap.ext fun _ => funext fun _ => by rw [Window.koszul_apply, Model.koszul_apply]

variable (𝔹 : ν → Window Y H r)

set_option maxHeartbeats 600000 in
theorem Rk_koszul_le {V : RamanujanBound.GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {g : ν → Deg H} {e e' δ z : K} (Z Z' : Generic.Part V)
    (Φ : (∀ l : Finset (Fin (r + 1)) × ν, V.obj (g l.2 + #l.1 • (𝔹 l.2).h)) ≃ₗ[Kᵐᵒᵖ] K) (o : ∀ {v}, od e ∣ Φ v ↔ ∀ l, v l ∈ Z.row _) (o' : ∀ {v}, od e' ∣ Φ v ↔ ∀ l, v l ∈ Z'.row _)
    (idem : e' * e' = e') (le : e' ∣ e) (step : ∀ w : ∀ l : Finset (Fin (r + 1)) × ν, V.obj (g l.2 + #l.1 • (𝔹 l.2).h), Φ (fun l => Window.koszul (𝔹 l.2) V (g l.2 + #· • (𝔹 l.2).h) (w ⟨·, l.2⟩) l.1) = od δ * Φ w)
    (key : ∀ x, od e ∣ od (δ * e') * x → ∃ u v, od e' * x = od e * u + od (δ * e') * v + od z * x) (k) :
    Rk (Window.koszul (𝔹 k) (Z'.mod Z) (g k + #· • (𝔹 k).h)).ker (Window.koszul (𝔹 k) (Z'.mod Z) (g k + #· • (𝔹 k).h)).range ≤ .ofReal ‖z‖ := by
  obtain ⟨Ψ, ψ⟩ : ∃ Ψ : K →ₗ[Kᵐᵒᵖ] ∀ T : Finset (Fin (r + 1)), (Z'.mod Z).obj (g k + #T • (𝔹 k).h),
      ∀ w, od e' ∣ Φ w → ∀ T, (Ψ (Φ w) T).1 = Submodule.Quotient.mk (w (T, k)) :=
    ⟨.pi fun T => .codRestrict _ (Submodule.mkQ _ ∘ₗ .proj (T, k) ∘ₗ Φ.symm.toLinearMap ∘ₗ .mulLeft _ (od e')) fun t =>
      ⟨_, o'.1 ⟨t, Φ.apply_symm_apply _⟩ (T, k), rfl⟩, fun w ⟨t, q⟩ T => congrArg Submodule.Quotient.mk (congrFun
        (Φ.symm_apply_eq.2 (show od e' * _ = Φ w by rw [q, ← mul_assoc, ← map_mul, idem])) (T, k))⟩
  have deg {l} {U : Finset _} {i} (n : i ∈ U) : (𝔹 l).x i ∈ Y.all.deg H (g l + #U • (𝔹 l).h - (g l + #(U.erase i) • (𝔹 l).h)) := by
    rw [← card_erase_add_one n, succ_nsmul, ← add_assoc, add_sub_cancel_left]; exact (𝔹 _).mem i
  have comm w (l : od e' ∣ Φ w) T : (Window.koszul (𝔹 k) _ _ (Ψ (Φ w)) T).1 = Submodule.mkQ _ (Window.koszul (𝔹 k) V (g k + #· • (𝔹 k).h) (w ⟨·, k⟩) T) := by
    rw [Window.koszul_apply, Window.koszul_apply, map_sum, Submodule.coe_sum]
    exact sum_congr rfl fun i n => by rw [Generic.Part.act_mod (deg n)]; exact congrArg (_ • Submodule.mapQ _ _ _ (Z.keeps (deg n)) ·) (ψ w l _)
  refine (Rk.mono_left (X' := (QuaternionForms.img (od z)).map Ψ ⊔ _) fun v cycle => ?_).trans ((Rk.sup_self ..).trans_le ((Rk.anti_right bot_le).trans ((Rk.map_bot ..).trans_le
    ((Rk.anti_right bot_le).trans (by simp)))))
  choose u top lift using fun T => (v T).2
  let w (l : Finset (Fin (r + 1)) × ν) := Pi.single (M := fun k => ∀ T : Finset (Fin (r + 1)), V.obj (g k + #T • (𝔹 k).h)) k u l.2 l.1
  have dvd : od e' ∣ Φ w := o'.2 fun ⟨T, l⟩ => by obtain rfl | n := eq_or_ne l k; exacts [by simpa [w] using top T, by simp [w, n]]
  obtain rfl : Ψ (Φ w) = v := funext fun T => Subtype.ext ((ψ w dvd T).trans (by simpa only [w, Pi.single_eq_same] using! lift T))
  obtain ⟨y, q⟩ := id dvd
  obtain ⟨s, t, eq⟩ := key y (by
    rw [map_mul, mul_assoc, ← q, ← step, o]
    rintro ⟨T, l⟩; obtain rfl | n := eq_or_ne l k
    exacts [(Submodule.Quotient.mk_eq_zero _).1 ((comm w dvd T).symm.trans (congrArg (· T |>.1) cycle)), by simp [w, n, ← Pi.zero_def]])
  choose pre val using Φ.surjective
  rw [q, eq, map_mul, mul_assoc, ← val (od e * s), ← val (od e' * t), ← step, map_add, map_add, add_comm _ (Ψ (od z * y)), show Ψ (Φ (pre (od e * s))) = 0 from funext fun T => Subtype.ext
    ((ψ _ ((map_dvd od le).trans ⟨s, val _⟩) T).trans ((Submodule.Quotient.mk_eq_zero _).2 (o.1 ⟨s, val _⟩ (T, k)))), zero_add]
  refine Submodule.add_mem_sup ⟨_, QuaternionForms.mem_img.2 (dvd_mul_right ..), rfl⟩ ⟨_, funext fun T => Subtype.ext ((comm _ ⟨t, val _⟩ T).trans
    (ψ (fun l => Window.koszul (𝔹 l.2) V (g l.2 + #· • (𝔹 l.2).h) (pre (od e' * t) ⟨·, l.2⟩) l.1) (o'.2 fun l => ?_) T).symm)⟩
  rw [Window.koszul_apply]
  exact sum_mem fun i n => zsmul_mem (Submodule.mem_comap.1 <| Z'.keeps (deg n) (o'.1 ⟨t, val _⟩ (l.1.erase i, l.2))) _

namespace Inner.Folding
variable {𝔹} {R : Inner Y H A} {h : B.SplitsAt tripleUltrafilter} {g : ν → Deg H} {F : R.Folding fun l : Finset (Fin (r + 1)) × ν => g l.2 + #l.1 • (𝔹 l.2).h} {p : R.Poles h} {c : B.Cell tripleUltrafilter} {m : ℕ}
  {e e' : Op (c.Λ m).L} {x : ν → Fin (r + 1) → Subring.center Y.Ring} (mem : ∀ k i, (x k i).1 ∈ Y.all.sec (𝔹 k).h) (val : ∀ k i, Y.all.value ((𝔹 k).x i) = x k i)

theorem hide_on {D : blocks Y fun l : Finset (Fin (r + 1)) × ν => g l.2 + #l.1 • (𝔹 l.2).h} (l : Lies ∅ D.1) : R.hide (F.on h c m D) = od (F.on h c m D) := R.hide_eq (Weak.lies_of_spare (B.countable.mono Set.subset_union_left) fun g f =>
  ((F.fold_mem h D).1.loc_smul g).symm.trans (congrArg (c.loc m) ((A.ι.lies_iff.2 (F.lies_fold l)).fixed (by simpa using f))))

include val

set_option maxHeartbeats 600000 in
theorem equiv_koszul (w) : F.equiv h c m (fun l => Window.koszul (𝔹 l.2) (R.module h c m) (g l.2 + #· • (𝔹 l.2).h) (w ⟨·, l.2⟩) l.1) =
    od (F.on h c m (blocks.koszul g (𝔹 · |>.h) x mem)) * F.equiv h c m w := by
  let D := blocks.koszul g (𝔹 · |>.h) x mem
  rw [← hide_on (blocks.lies_koszul g (𝔹 · |>.h) x mem)]
  have all (i j : Finset (Fin (r + 1)) × ν) : (koszulBlocks x).map Subtype.val i j ∈ Y.all.sec ↑(g i.2 + #i.1 • (𝔹 i.2).h - (g j.2 + #j.1 • (𝔹 j.2).h)) := D.2 i j 0
  rw [show blocks.koszul g (𝔹 · |>.h) x mem = steady (deg := fun l : Finset (Fin (r + 1)) × ν => g l.2 + #l.1 • (𝔹 l.2).h) all from rfl, ← F.equiv_step]
  refine congrArg (F.equiv h c m) (funext fun l => ?_)
  obtain ⟨U, k⟩ := l
  apply (R.cone h c m).val_injective (F.isConvex (U, k))
  simp only [Window.koszul_apply, map_sum, map_zsmul, (R.cone h c m).val_step (F.isConvex _), Matrix.map_apply, koszulBlocks, Matrix.blockDiagonal_apply, LinearMap.toMatrix'_apply, RamanujanBound.Koszul.d_apply]
  refine sum_of_injOn (U.erase ·, k) (fun i n j _ e => (U.erase_inj n).1 (congrArg (·.1) e)) (by simp) (fun ⟨T, l⟩ _ n => ?_) fun i n => ?_
  · rw [ite_eq_right_iff.2 fun e => sum_eq_zero fun i m => by simp [show U.erase i ≠ T from fun q => n ⟨i, m, Prod.ext q e⟩]]
    exact (congrArg (Matrix.mulVec · _) ((R.cone h c m).act_zero (F.isConvex (T, l)) (F.isConvex (U, k)))).trans (Matrix.zero_mulVec _)
  have o : (𝔹 k).x i ∈ Y.all.deg H (g k + #U • (𝔹 k).h - (g k + #(U.erase i) • (𝔹 k).h)) := by rw [← card_erase_add_one n, succ_nsmul, ← add_assoc, add_sub_cancel_left]; exact (𝔹 _).mem i
  rw [ite_eq_left rfl, sum_eq_single_of_mem i n fun j m q => by simp [U.erase_inj m, q], (R.cone h c m).act_eq o, Pi.single_eq_same, smul_eq_mul, mul_one]
  refine (congrArg _ ((R.cone h c m).val_step (F.isConvex (U.erase i, k)) _ (Tests.Filtration.value_mem o) _)).trans ((Matrix.smul_mulVec ..).symm.trans (congrArg (Matrix.mulVec · _) ?_))
  rw [val]
  exact ((AddMonoidHom.mk' (fun s : Y.all.sec _ => (R.cone h c m).act _ _ s) fun s t => (R.cone h c m).add (F.isConvex (U.erase i, k)) (F.isConvex (U, k)) s.2 t.2).map_zsmul _
    ⟨x k i, val k i ▸ Tests.Filtration.value_mem o⟩).symm

set_option maxHeartbeats 600000 in
theorem koszul_le (o : F.IsKept p c m e) (o' : F.IsKept p c m e') (idem : e' * e' = e') (le : e' ∣ e) {k 𝔸} (eq : 𝔹 k = .of 𝔸) : Generic.koszul 𝔸 ((F.whole p e').mod (F.whole p e)) (g k) ≤
    (r + 2) • ENNReal.ofReal (homology (F.on h c m (blocks.koszul g (𝔹 · |>.h) x mem)) e.range e'.range) := by
  refine (sum_le_card_nsmul _ _ _ fun q _ => (homol_le 𝔸 _ _ q).trans ?_).trans_eq (by rw [card_range])
  suffices ∀ W, W = 𝔹 k → Rk (W.koszul ((F.whole p e').mod (F.whole p e)) (g k + #· • W.h)).ker (W.koszul _ _).range ≤
      .ofReal (homology (F.on h c m (blocks.koszul g (𝔹 · |>.h) x mem)) e.range e'.range) by rw [← Window.koszul_of]; exact this _ eq.symm
  rintro _ rfl
  obtain ⟨z, small, key⟩ := exists_homology (F.on h c m (blocks.koszul g (𝔹 · |>.h) x mem)) e e'
  exact (Rk_koszul_le 𝔹 (V := R.module h c m) (g := g) (F.whole p e) (F.whole p e') (F.equiv h c m) o.mem_iff o'.mem_iff idem le (equiv_koszul mem val) (key od) k).trans (ENNReal.ofReal_le_ofReal small)

end Inner.Folding

end FormsAsCovers.Summit.Prime
