import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Edge.RayToGrid

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Rays.Edge
open CategoryTheory RamanujanBound Generic QuaternionForms Finset
open Transport.Frame (gauge_eq)
open scoped ENNReal

variable {P K : Type} [Grand.Limit.Divisors P] [GaussianFoundations.Laurent.OpField K] {d n A : ℕ} {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex}
  {V : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {U X Y X' Y' : Generic.Part V} {a b c e g h q v w x : Deg H} {s t : 𝕐.all.Alg H} {u ξ ζ : Subring.center (𝕐.all.Alg H)}
  {𝓡 : Set (Deg H)} {𝔸 : Axes (𝕐.all.deg H) d} {η : ℝ≥0∞} {M M' : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {k i : ℕ}
open Products.Rough (hom_act)

variable (X Y) in
def cls (a : Deg H) : Y.row a →ₗ[Kᵐᵒᵖ] (Y.mod X).obj a := (X.proj.app a).hom.submoduleMap (Y.row a)

theorem cls_onto : Function.Surjective (cls X Y a) := LinearMap.submoduleMap_surjective (X.proj.app a).hom (Y.row a)

theorem cls_zero {z} : cls X Y a z = 0 ↔ z.1 ∈ X.row a := Subtype.ext_iff.trans (Submodule.Quotient.mk_eq_zero (X.row a))

theorem act_cls (m : s ∈ 𝕐.all.deg H (b - a)) (z) : ((Y.mod X).act a b s).hom (cls X Y a z) = cls X Y b ⟨(V.act a b s).hom z, Y.keeps m z.2⟩ :=
  Subtype.ext ((hom_act (Y.map X.proj).ι s (cls X Y a z)).trans (hom_act X.proj s z.1).symm)

theorem exists_cls (p : X.row a ≤ X'.row a) (q : Y.row a ≤ Y'.row a) : ∃ f : (Y.mod X).obj a ⟶ (Y'.mod X').obj a, ∀ z, f.hom (cls X Y a z) = cls X' Y' a ⟨z, q z.2⟩ :=
  ⟨ModuleCat.ofHom (((X.row a).mapQ (X'.row a) .id p).restrict (by rintro _ ⟨z, i, rfl⟩; exact ⟨z, q i, rfl⟩)), fun _ => rfl⟩

attribute [irreducible] cls

theorem rk_mod {S T : Submodule Kᵐᵒᵖ ((Y.mod X).obj a)} {S' T' : Submodule Kᵐᵒᵖ (V.obj a)} (l : Rk S' T' ≤ η) (p : ∀ z, cls X Y a z ∈ S → z.1 ∈ S') (q : ∀ z, z.1 ∈ T' → cls X Y a z ∈ T) :
    Rk S T ≤ η := (Rk.comap_eq cls_onto S T).ge.trans (((Rk.comap_le (Y.row a).subtype S' T').trans l).trans' (Rk.mono (by exact p) (by exact q)))

variable (e ζ A η) in
def Carries (f : Shadow M M' 𝓡) : Prop := ∀ c : 𝓡, ∀ j ≤ A, ∀ ⦃b⦄, c + j • e = b → letI φ := (f.app c ≫ M'.act c b (ζ.1 ^ j)).hom; Rk φ.ker ⊥ ≤ η ∧ Rk ⊤ φ.range ≤ η

theorem near_of {A B M N : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup M] [AddCommGroup N] [Module Kᵐᵒᵖ A] [Module Kᵐᵒᵖ B] [Module Kᵐᵒᵖ M] [Module Kᵐᵒᵖ N] {X Y : Submodule Kᵐᵒᵖ A}
    {X' Y' : Submodule Kᵐᵒᵖ B} {ψ : A →ₗ[Kᵐᵒᵖ] B} (l : Rk (Y ⊓ X'.comap ψ) X ≤ η ∧ Rk Y' (Y.map ψ ⊔ X') ≤ η) (π : Y →ₗ[Kᵐᵒᵖ] M) (π' : Y' →ₗ[Kᵐᵒᵖ] N) (φ : M →ₗ[Kᵐᵒᵖ] N)
    (onto : Function.Surjective π ∧ Function.Surjective π') (ker : ∀ z, π z = 0 ↔ z.1 ∈ X) (ker' : ∀ z, π' z = 0 ↔ z.1 ∈ X') (key : ∀ z, ∃ y, φ (π z) = π' y ∧ y.1 = ψ z) :
    Rk φ.ker ⊥ ≤ η ∧ Rk ⊤ φ.range ≤ η := by
  choose y val same using key
  refine ⟨(Rk.comap_eq onto.1 _ _).ge.trans (((Rk.comap_le Y.subtype ..).trans l.1).trans' (Rk.mono (fun z i => ?_) fun z => (ker z).2)),
    (Rk.comap_eq onto.2 _ _).ge.trans (((Rk.comap_le Y'.subtype ..).trans l.2).trans' (Rk.mono (fun z _ => z.2) fun z i => ?_))⟩
  · exact ⟨z.2, Set.mem_of_eq_of_mem (s := (X' : Set B)) (same z).symm ((ker' _).1 ((val z).symm.trans i))⟩
  obtain ⟨_, ⟨v, mem, rfl⟩, r, o, sum⟩ := Submodule.mem_sup.1 i
  refine ⟨π ⟨v, mem⟩, ?_⟩
  rw [val, eq_comm, ← sub_eq_zero, ← map_sub, ker', Submodule.coe_sub, same]; exact Set.mem_of_eq_of_mem (sub_eq_of_eq_add' sum.symm) o

theorem Spreads.carries_of (k : Spreads A X Y X' Y' e h x ξ ζ 𝓡 η) (π : ∀ a, Y.row a →ₗ[Kᵐᵒᵖ] M.obj a) (π' : ∀ a, Y'.row a →ₗ[Kᵐᵒᵖ] M'.obj a)
    (onto : ∀ a, Function.Surjective (π a) ∧ Function.Surjective (π' a)) (ker : ∀ {a z}, π a z = 0 ↔ z.1 ∈ X.row a) (ker' : ∀ {a z}, π' a z = 0 ↔ z.1 ∈ X'.row a)
    (act : ∀ {a b s} (m : s ∈ 𝕐.all.deg H (b - a)) (z : Y.row a), (M.act a b s).hom (π a z) = π b ⟨(V.act a b s).hom z, Y.keeps m z.2⟩)
    (act' : ∀ {a b s} (m : s ∈ 𝕐.all.deg H (b - a)) (z : Y'.row a), (M'.act a b s).hom (π' a z) = π' b ⟨(V.act a b s).hom z, Y'.keeps m z.2⟩)
    (maps : ∀ c : 𝓡, ∃ f : M.obj c ⟶ M'.obj c, ∀ z, f.hom (π c z) = π' c ⟨z, (k.le c c.2).2 z.2⟩) : ∃ f : Shadow M M' 𝓡, Carries A e ζ η f := by
  choose f val using maps
  refine ⟨⟨f, fun a b s m => ModuleCat.hom_ext (LinearMap.ext ((onto a).1.forall.2 fun z => ?_))⟩, fun c j l b same => ?_⟩
  · exact (congrArg (f b).hom (act m z)).trans ((val b _).trans ((congrArg (M'.act a b s).hom (val a z)).trans (act' m ⟨z.1, (k.le a a.2).2 z.2⟩)).symm)
  have m : ζ.1 ^ j ∈ 𝕐.all.deg H (b - c) := by rw [← same, add_sub_cancel_left]; exact SetLike.pow_mem_graded j k.mem
  exact near_of (k.near c c.2 j l same) (π c) (π' b) (f c ≫ M'.act c b (ζ.1 ^ j)).hom ⟨(onto c).1, (onto b).2⟩ (@ker c) (@ker' b) fun z =>
    ⟨_, (congrArg (M'.act c b (ζ.1 ^ j)).hom (val c z)).trans (act' m ⟨z.1, (k.le c c.2).2 z.2⟩), rfl⟩

theorem Spreads.carries (k : Spreads A X Y X' Y' e h x ξ ζ 𝓡 η) : ∃ f : Shadow (Y.mod X) (Y'.mod X') 𝓡, Carries A e ζ η f :=
  k.carries_of (cls X Y) (cls X' Y') (fun _ => ⟨cls_onto, cls_onto⟩) cls_zero cls_zero act_cls act_cls fun c => exists_cls (k.le c c.2).1 (k.le c c.2).2

theorem Spreads.isClear {δ} (k : Spreads A X Y X' Y' e h x ξ ζ 𝓡 η) (le : η ≤ .ofReal δ) (p : Nef a) (q : Nef (b - a)) (l : Nef (A • (h + e) - b)) : Clear (Y'.mod X') a b δ := by
  refine (k.clear p q l).imp fun s ⟨deg, l⟩ => ⟨deg, rk_mod (l.trans le) (fun z m => (Submodule.mem_iInf _).2 fun j => ?_) fun _ => cls_zero.2⟩
  exact cls_zero.1 ((act_cls (deg j) z).symm.trans ((Submodule.mem_iInf _).1 m j))

theorem Spreads.zero (k : Spreads A X Y X' Y' e h x ξ ζ 𝓡 η) (m : ξ.1 ∈ 𝕐.all.deg H (a + x - a)) : (Y'.mod X').act a (a + x) ξ = 0 :=
  ModuleCat.hom_ext (LinearMap.ext (cls_onto.forall.2 fun z => (act_cls m z).trans ((cls_zero (X := X')).2 (k.kills a z.2))))

theorem zero_shadow (f : Shadow M M' 𝓡) (onto : ∀ a, Function.Surjective (f.app a)) (p : a ∈ 𝓡) (q : b ∈ 𝓡) (m : s ∈ 𝕐.all.deg H (b - a)) (z : M.act a b s = 0) : M'.act a b s = 0 :=
  have := (ModuleCat.epi_iff_surjective _).2 (onto ⟨a, p⟩)
  Limits.zero_of_epi_comp (f.app ⟨a, p⟩) ((f.comm ⟨a, p⟩ ⟨b, q⟩ m).symm.trans ((congrArg (· ≫ _) z).trans Limits.zero_comp))

variable {f : Shadow M M' 𝓡}

theorem Carries.kos_le (k : Carries A e ζ η f) (mem : ζ.1 ∈ 𝕐.all.deg H e) (rows : ∀ T : Finset (Fin (d + 1)), a + #T • 𝔸.h ∈ 𝓡) (l : n + (d + 1) ≤ A) (small : koszul 𝔸 M a ≤ η) :
    Robustness.Link.kos Rk M' (ζ * 𝔸.cen ·) (𝔸.h + e) (a + n • e) ≤ (2 * 2 ^ (d + 1) + 1) * η := by
  have near (T : Finset (Fin (d + 1))) := k ⟨_, rows T⟩ (n + #T) (by have := T.card_le_univ; rw [Fintype.card_fin] at this; omega) (b := a + n • e + #T • (𝔸.h + e)) (by dsimp only; module)
  let φ := LinearMap.piMap fun T : Finset (Fin (d + 1)) => (f.app ⟨_, rows T⟩ ≫ M'.act _ (a + n • e + #T • (𝔸.h + e)) (ζ.1 ^ (n + #T))).hom
  refine (Robustness.Link.homology_near Rk φ (D := Products.Whole.diff M 𝔸.cen 𝔸.h a) (E := Products.Whole.diff M' _ _ _) fun w => funext fun T => ?_).trans ?_; swap
  · refine (add_le_add (le_trans ?_ ((Rk.pi ..).trans_le (sum_le_sum fun T _ => (near T).2))) (add_le_add (le_trans ?_ ((Rk.pi ..).trans_le (sum_le_sum fun T _ => (near T).1)))
      (by rwa [← Submodule.map_top, koszul_whole] : _ ≤ η))).trans_eq (by simp; ring)
    · exact Rk.mono (by simp) fun w m => ⟨fun T => (m T trivial).choose, funext fun T => (m T trivial).choose_spec⟩
    exact Rk.mono (fun w m T _ => congrFun m T) (by simp)
  change (f.app ⟨_, rows T⟩ ≫ M'.act _ _ _).hom (Products.Whole.diff M 𝔸.cen 𝔸.h a w T) = _
  rw [Products.Whole.diff_apply, Products.Whole.diff_apply, map_sum]
  refine sum_congr rfl fun i m => (map_zsmul ..).trans (congrArg _ ?_)
  have card := card_erase_add_one m
  have deg : (𝔸.cen i).1 ∈ 𝕐.all.deg H (a + #T • 𝔸.h - (a + #(T.erase i) • 𝔸.h)) := by convert 𝔸.mem i using 2; rw [← card]; module
  suffices M.act _ _ (𝔸.cen i) ≫ f.app ⟨_, rows T⟩ ≫ M'.act _ (a + n • e + #T • (𝔸.h + e)) (ζ.1 ^ (n + #T)) = f.app ⟨_, rows (T.erase i)⟩ ≫
    M'.act _ (a + n • e + #(T.erase i) • (𝔸.h + e)) (ζ.1 ^ (n + #(T.erase i))) ≫ M'.act _ _ (ζ * 𝔸.cen i).1 from congr($this (w (T.erase i)))
  rw [← Category.assoc, f.comm ⟨_, rows (T.erase i)⟩ ⟨_, rows T⟩ deg, Category.assoc, ← act_comp M' deg, ← act_comp M' (by convert SetLike.pow_mem_graded _ mem using 2; dsimp only; module)]
  exact congrArg (_ ≫ M'.act _ _ ·.1) (show ζ ^ (n + #T) * 𝔸.cen i = ζ * 𝔸.cen i * ζ ^ (n + #(T.erase i)) by rw [← card]; ring)

variable (k v e i) in
def OnGrid (b : Deg H) : Prop := ∃ y j : ℕ, (k ≤ y ∧ y ≤ i * k ∧ j ≤ i) ∧ y • v + j • e = b

theorem onGrid_stop {q N} (m : q ∈ routes d k ((k + (d + 2)) • v) e) (l : n ∈ Set.Icc 1 N) : OnGrid e v (k + (d + 2)) (N + (k + (2 * d + 3))) (n • q.1 + q.2) := by
  obtain ⟨s, -, y, z, rfl, ⟨-, a, b⟩, c, p, q⟩ := routes_eq m
  exact ⟨n * s.1 + y, n * s.2 + z, ⟨by grw [← l.1, one_mul, c], by grw [l.2, a, p]; ring_nf; omega, by grw [l.2, b, q, mul_one]⟩, by module⟩

variable (k v A) in
abbrev fine : Set (Deg H) := (· • v) '' Set.Icc k (A * k)

theorem Carries.koszul_le [NeZero d] {f : Shadow M M' (fine A v k)} (near : Carries A e ζ η f) (mem : ζ.1 ∈ 𝕐.all.deg H e) (eq : 𝔸.h = k • v) (nef : Nef v ∧ Nef e)
    (small : ∀ c ∈ fine A v k, koszul 𝔸 M c ≤ η) {y j : ℕ} (am : Transport.IsAmple (𝕐.all.rich H) (y • v + j • e)) (le : y ≤ k ∧ j ≤ 1) (on : OnGrid e v k i b)
    (l : i + IsPole.stepCount d + (d + 1) ≤ A) : koszul am.axes M' b ≤ ((d + 2) * 2 ^ IsPole.stepCount d * (2 * 2 ^ (d + 1) + 1) : ℕ) * η := by
  have deg i : (ζ * 𝔸.cen i).1 ∈ 𝕐.all.deg H (𝔸.h + e) := add_comm e _ ▸ SetLike.mul_mem_graded mem (𝔸.mem i)
  push_cast; rw [mul_assoc, mul_assoc]
  refine (Robustness.Link.Wide.koszul_le_kos ..).trans (mul_le_mul_right ?_ _)
  refine Robustness.Link.kos_product Rk (z := am.axes.cen) (m := d + 1) (Ω := fun n => {b | ∃ i, i + n + (d + 1) ≤ A ∧ OnGrid e v k i b}) deg deg am.axes.mem
    (fun p q => Set.mem_of_eq_of_mem (congrArg Subtype.val (mul_pow (ζ * 𝔸.cen p) (ζ * 𝔸.cen q) _)) (Ideal.mul_mem_left _ _ (Transport.mem_span (𝔸' := am.axes) (A := 𝕐.all.rich H) am.nef
      (show Nef ((d + 1) • (𝔸.h + e) - (d + 1) • (y • v + j • e)) from eq ▸ (((nef.1.gap k y).add (nef.2.gap 1 j)).times (d + 1)).of) (SetLike.pow_mem_graded (d + 1) (deg q)))))
    ⟨fun _ _ _ _ ⟨j, _, e⟩ => ⟨j, by omega, e⟩, ?_⟩ ?_ (n := IsPole.stepCount d) rfl _ ⟨i, l, on⟩
  · rintro g m n _ ⟨i, _, p, q, _, rfl⟩
    obtain rfl | rfl : g = k • v + e ∨ g = y • v + j • e := by simpa [eq] using m
    exacts [⟨i + 1, by omega, p + k, q + 1, by rw [add_one_mul]; omega, by module⟩, ⟨i + 1, by omega, p + y, q + j, by rw [add_one_mul]; omega, by module⟩]
  rintro _ ⟨i, l, p, q, r, rfl⟩
  have top {t} (u : t ≤ d + 1) : p + t * k ∈ Set.Icc k (A * k) := ⟨by omega, by grw [← l, r.2.1, u, ← add_mul]; rfl⟩
  exact and_self_iff.2 (near.kos_le mem (fun T => ⟨_, top (t := #T) (by simpa using T.card_le_univ), by rw [eq]; module⟩) (by omega) (small _ ⟨_, top zero_le, by simp⟩))

theorem Carries.length_add_smul_le_of_carries (k : Carries A e ζ η f) (c : 𝓡) (l : n ≤ A) : elen (M'.obj (c + n • e)) ≤ η + elen (M.obj c) := by
  grw [← imageLength_le_src (f.app c ≫ M'.act c (c + n • e) (ζ.1 ^ n)), ← (k c n l rfl).2, elen_eq_top_bot, erank_gauge, gauge_eq, gauge_eq]; exact Rk.triangle ..

theorem error_near {A B : ModuleCat.{0} Kᵐᵒᵖ} (f : A ⟶ B) (fin : elen A ≠ ⊤) {δ} (pos : 0 ≤ δ) (l : Rk f.hom.ker ⊥ ≤ .ofReal δ ∧ Rk ⊤ f.hom.range ≤ .ofReal δ) : error f ≤ 3 * δ := by
  have : elen B ≤ .ofReal δ + elen A := by grw [← imageLength_le_src f, ← l.2, elen_eq_top_bot, erank_gauge, gauge_eq, gauge_eq]; exact Rk.triangle ..
  exact error_le f fin pos l.1 (by linarith only [ENNReal.toReal_le_add this ENNReal.ofReal_ne_top fin, ENNReal.toReal_ofReal pos])

theorem Carries.casts [NeZero d] {𝕋 : Summit.Near.EvenSiteBaseChange 𝕐} {M M' F : GrMod (𝕐.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {f : Shadow M M' 𝓡} {𝓢 δ ε} (near : Carries A e ζ (.ofReal δ) f)
    (mem : ζ.1 ∈ 𝕐.all.deg H e) (g : Shadow M' F 𝓢) (onto : ∀ a, Function.Surjective (g.app a) ∧ Grand.ParametrisedFamilies.gauge _ (g.app a).hom.ker ⊥ ≤ .ofReal ε) (δ0 : 0 ≤ δ) (ε0 : 0 ≤ ε) (le : k ≤ A)
    (rows : ∀ j ∈ Set.Icc 1 n, j • h ∈ 𝓡 ∧ j • h + k • e ∈ 𝓢) (finite : ∀ c ∈ 𝓡, elen (M.obj c) ≠ ⊤) : Casts M (F.twist (k • e)) (bare 𝕐 H) h n (3 * δ + 2 * ε) := by
  have both (a : window (bare 𝕐 H) h n) : a.1 ∈ 𝓡 ∧ a.1 + k • e ∈ 𝓢 := by obtain ⟨_, j, i, rfl | ⟨_, ⟨⟨⟩, -⟩, -⟩⟩ := a; exact rows j (mem_Icc.1 i)
  refine ⟨fun m => finite _ (both ⟨_, m⟩).1, ⟨fun a => (f.app ⟨_, (both a).1⟩ ≫ M'.act a (a + k • e) (ζ.1 ^ k)) ≫ g.app ⟨_, (both a).2⟩, fun a b s m => ?_⟩, fun j i => ?_⟩
  · have lies : s ∈ 𝕐.all.deg H (b + k • e - (a + k • e)) := by rwa [add_sub_add_right_eq_sub]
    refine ModuleCat.hom_ext (LinearMap.ext fun z => .trans (congrArg (g.app ⟨_, (both b).2⟩).hom ?_) congr($(g.comm ⟨_, (both a).2⟩ ⟨_, (both b).2⟩ lies) _))
    exact (congrArg (M'.act b (b + k • e) (ζ.1 ^ k)).hom congr($(f.comm ⟨_, (both a).1⟩ ⟨_, (both b).1⟩ m) z)).trans (act_central (ζ ^ k) (SetLike.pow_mem_graded k mem) m rfl _)
  have m := (both (rung i)).1
  exact (error_comp _ _ (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, finite _ m⟩) (near.length_add_smul_le_of_carries ⟨_, m⟩ le)) ε0 (onto ⟨_, (both (rung i)).2⟩)).trans
    (add_le_add (error_near _ (finite _ m) δ0 (near ⟨_, m⟩ k le rfl)) le_rfl)

open Robustness.Values (Bed Hall Covers)

theorem odd_grown {𝕋 : Summit.Near.EvenSiteBaseChange 𝕐} (Γ : Bed H 𝕋) {V ι} (of : Γ.R.IsRowMatrixModel V ι) {Y : Generic.Part V} (odd : ∀ c ∈ 𝓡, Γ.G c ∧ Weak.Invariant ((Y.row c).map (ι c))) (good : Γ.G a) :
    Weak.Invariant (((grown Y 𝓡).row a).map (ι a)) := by
  intro t
  let T : Submodule 𝕋.base.Cᵐᵒᵖ (V.obj a) := ⟨⟨⟨{v | GaussianFoundations.TestsBoundedBy.spare t • ι a v ∈ ((grown Y 𝓡).row a).map (ι a)}, fun p q => by
    simpa only [Set.mem_ofPred, map_add, smul_add] using Submodule.add_mem _ p q⟩, by simp only [Set.mem_ofPred, map_zero, smul_zero, zero_mem]⟩, fun x v p =>
      Set.mem_of_eq_of_mem (s := SetLike.coe (((grown Y 𝓡).row a).map (ι a))) (show GaussianFoundations.TestsBoundedBy.spare t • ι a (x • v) = MulOpposite.op (GaussianFoundations.TestsBoundedBy.spare t • x.unop) • GaussianFoundations.TestsBoundedBy.spare t • ι a v by
        rw [map_smul]; exact funext fun _ => smul_mul' ..) (Submodule.smul_mem _ _ p)⟩
  suffices (grown Y 𝓡).row a ≤ T from Set.forall_mem_image.2 this
  refine iSup₂_le fun c i => iSup₂_le fun s m => Submodule.map_le_iff_le_comap.2 fun v k => ?_
  obtain ⟨⟨s, mem, rfl⟩, w, l, e⟩ := And.intro (Tests.Filtration.exists_of m) ((odd c i).2 t _ ⟨v, k, rfl⟩)
  refine ⟨_, (grown Y 𝓡).keeps (b := a) (Tests.Filtration.of_mem _ (t • s)) (le_grown i l), ?_⟩
  refine (of.comm (odd c i).1 good (𝕐.hasSwaps.copy t mem) w).symm.trans (.trans ?_ (congrArg _ (of.comm (odd c i).1 good mem v)))
  rw [e, Γ.smul t mem]; ext; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_sum, smul_mul']; rfl

variable (d) in
set_option maxHeartbeats 1600000 in
theorem exists_wide [NeZero d] (k n : ℕ) : ∃ A > 0, ∃ C ≥ (1 : ℝ), ∀ {P : Type} [Grand.Limit.Divisors P] {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H} {𝕋 : Summit.Near.EvenSiteBaseChange 𝕐} (Γ : Bed H 𝕋) {V ι}
    {X Y X' : Generic.Part V} {𝔸 : Axes (𝕐.all.deg H) d} {v e x W : Deg H} {ζ δ ℓ}, letI 𝓡 := fine A v (k + (d + 2)); Γ.R.IsRowMatrixModel V ι → (∀ a, Nef a → Weak.Invariant ((Y.row a).map (ι a)) ∧
      elen (V.obj a) ≠ ⊤ ∧ (Nef (a + W) → V.act a (a + W) (𝕐.all.of W 1) = 0)) → Spreads A X Y X' (grown Y 𝓡) e 𝔸.h x (𝕐.all.cen x 1) ζ 𝓡 (.ofReal δ) → 𝔸.h = (k + (d + 2)) • v →
    Transport.IsAmple (𝕐.all.rich H) v → Nef x → Nef (e - x) → Nef (𝔸.h + W) → Transport.AreSmall 𝕐 {W.1, x.1} ((n : ℝ)⁻¹ • (𝔸.h + e)) → 0 ≤ δ → 0 ≤ ℓ →
    (∀ c ∈ 𝓡, koszul 𝔸 (Y.mod X) c ≤ .ofReal δ ∧ elen ((Y.mod X).obj c) ≤ .ofReal ℓ) → ∃ (Δ : Bed H 𝕋) (F : _) (fin : FormsAsCovers.Rate.Fast.HasRows F),
      (∀ a, Δ.R.dim a ≤ Γ.R.dim a ∧ ∀ v ω, Hall Γ.R a v ω → Hall Δ.R a v ω) ∧ IsWide 𝔸.h e W n (C * δ) (δ + ℓ + C * δ) (spaces fin) k ∧
      Covers Δ {W.1, x.1} (𝔸.h + e) n (C * δ) (spaces fin) ∧ Casts (Y.mod X) (F.twist ((k + (2 * d + 3)) • e)) (bare 𝕐 H) 𝔸.h n ((3 + C) * δ) := by
  obtain ⟨C, C1, eC⟩ : ∃ C ≥ 1, (d + 2) * 2 ^ IsPole.stepCount d * (2 * 2 ^ (d + 1) + 1) = C := ⟨_, Nat.succ_le_of_lt (by positivity), rfl⟩
  obtain ⟨I, eI⟩ := exists_eq' (a' := n + (d + 2) + (k + (2 * d + 3)))
  obtain ⟨A, eA⟩ := exists_eq' (a' := I + IsPole.stepCount d + (d + 1) + height d * I)
  have much : 2 * (d + 4) ≤ subquotientRuleConstant d := by grw [subquotientRuleConstant, ← one_le_pow₀ one_le_two, ← sub_nonneg]; ring_nf; positivity
  refine ⟨A, by omega, subquotientRuleConstant d * C, one_le_mul_of_one_le_of_one_le (much.trans' (by norm_cast; omega)) (mod_cast C1), ?_⟩
  intro P _ 𝕏 𝕐 H 𝕋 Γ V ι X Y X' 𝔸 v e x W ζ δ ℓ of rows spreads eq am cx less dom small δ0 ℓ0 reg
  obtain ⟨f, near⟩ := spreads.carries
  have cv : Nef v := am.nef; have ce : Nef e := (cx.add less).of
  have ah : Transport.IsAmple (𝕐.all.rich H) 𝔸.h := eq ▸ Robustness.Values.ample_nsmul am (by omega)
  have ch : Nef 𝔸.h := ah.nef; have cg := ch.add ce; have pos : 0 ≤ C * δ := by positivity
  have more := ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left δ0 (Nat.one_le_cast.2 C1))
  have runs (q) (m : q ∈ routes d k 𝔸.h e) : Runs (𝕋 := 𝕋) ((grown Y (fine A v (k + (d + 2)))).mod X') (n + (d + 2)) (C * δ) (δ + ℓ) q := by
    have on {j} := onGrid_stop (n := j) (N := n + (d + 2)) (eq ▸ m); have aq := (isAmple_and_nef_of_mem_routes ah ce m).1
    obtain ⟨s, -, y, z, rfl, ⟨-, le⟩, -⟩ := routes_eq (eq ▸ m)
    rw [eI] at on
    refine ⟨aq.axes, rfl, fun j i => ⟨(near.koszul_le spreads.mem eq ⟨cv, ce⟩ (reg · · |>.1) aq le (on i) (by omega)).trans_eq (by rw [eC, ENNReal.ofReal_mul' δ0, ENNReal.ofReal_natCast]), ?_⟩⟩
    obtain ⟨y, j, l, same⟩ := on i
    have mem : y • v ∈ fine A v (k + (d + 2)) := ⟨y, ⟨l.1, l.2.1.trans (Nat.mul_le_mul_right _ (by omega))⟩, rfl⟩
    rw [← same, ENNReal.ofReal_add δ0 ℓ0]; exact (near.length_add_smul_le_of_carries ⟨_, mem⟩ (by omega)).trans (add_le_add le_rfl (reg _ mem).2)
  obtain ⟨Δ, F, fin, stands⟩ := exists_stands Γ X' (grown Y (fine A v (k + (d + 2)))) (stops ((𝔸.h + e, x) :: routes d k 𝔸.h e) (n + (d + 2))) W pos
  have late {b} (p : Nef (b - 𝔸.h)) : Weak.ample H b ∧ Nef (b + W) := ⟨add_sub_cancel 𝔸.h b ▸ (Weak.ample H).add ah p, (p.add dom).of⟩
  have top := late (b := I • (𝔸.h + e)) ((cg.gap I 1).add ce).of
  specialize stands ⟨⟨ι, of, fun a p => odd_grown Γ of (Set.forall_mem_image.2 fun y i => ⟨Γ.good (Robustness.Values.ample_nsmul am (by have := i.1; omega)), (rows _ (cv.times y)).1⟩) (Γ.good p)⟩,
    (rows · · |>.2.1), (rows · · |>.2.2), _, top.1, top.2, spreads.isClear more (cg.times I) ((cg.times I).gap (height d) 1 (height_pos ..)).of (cg.gap A (height d * I)).of, fun b m => by
      suffices Nef (b - 𝔸.h) ∧ Nef (I • (𝔸.h + e) - b) from ⟨late this.1, this.2, spreads.isClear more (this.1.add ch).of this.2 (cg.gap A I)⟩
      obtain ⟨q, m, j, i, rfl⟩ := m
      obtain rfl | m := List.mem_cons.1 m
      · obtain ⟨_, _⟩ := i; exact ⟨(((cg.gap j 1).add ce).add cx).of, (((cg.gap I (j + 1)).add less).add ch).of⟩
      obtain ⟨y, z, l, same⟩ := eI ▸ onGrid_stop (eq ▸ m) i
      rw [← same, eq]; exact ⟨((cv.gap y (k + (d + 2))).add (ce.times z)).of, ((cv.gap (I * (k + (d + 2))) y).add (ce.gap I z)).of⟩⟩
  have covers := (stands.covers fin (.tail _ (.head _)) (runs _ (.head _)) le_rfl pos (by positivity) (D := ∅) nofun (by simp)).1
  have wide {j} (i : j ∈ Set.Icc 1 n) : j ∈ Set.Icc 1 (n + (d + 2)) := ⟨i.1, i.2.trans le_self_add⟩
  obtain ⟨g, onto⟩ := stands.near
  rw [mul_assoc]
  refine ⟨Δ, F, fin, stands.less, ⟨ah, ce, fun _ _ => zero_spaces _ (stands.kills ..), fun q m => stands.rows fin (.tail _ m) (runs q m) le_rfl pos (by positivity)⟩,
    ⟨covers.onto, covers.flaw, small, fun y m j i => zero_spaces _ ?_⟩, ?_⟩
  · obtain rfl | rfl : y = W ∨ y = x := m.imp Subtype.ext Subtype.ext; · exact stands.kills ..
    have m : 𝕐.all.of y 1 ∈ 𝕐.all.deg H (j • (𝔸.h + e) + y - j • (𝔸.h + e)) := by rw [add_sub_cancel_left]; exact Tests.Filtration.of_mem ..
    exact zero_shadow g (onto · |>.1) ⟨(𝔸.h + e, 0), .tail _ (.head _), j, wide i, add_zero _⟩ ⟨_, .head _, j, wide i, rfl⟩ m (spreads.zero m)
  exact casts_less (near.casts spreads.mem g onto δ0 (by positivity) (by omega) (fun j l => ⟨⟨j * (k + (d + 2)), ⟨Nat.le_mul_of_pos_left _ l.1, Nat.mul_le_mul_right _ (l.2.trans (by omega))⟩,
    (mul_smul ..).trans (congrArg _ eq.symm)⟩, (𝔸.h, (k + (2 * d + 3)) • e), .tail _ (.tail _ (.head _)), j, wide l, rfl⟩) fun c i => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (reg c i).2) le_rfl
    (by linarith only [mul_le_mul_of_nonneg_right much pos])

end FormsAsCovers.Summit.Prime.Rays.Edge
