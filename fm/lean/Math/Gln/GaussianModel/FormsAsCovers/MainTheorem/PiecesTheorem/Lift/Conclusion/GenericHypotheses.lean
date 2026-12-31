import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Rounding.RowsInBall
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Quotients.QuotientAndInterior
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.WeakModules

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Filter Generic Finset Robustness.Ranks Tests.Filtration
open GaussianFoundations.Laurent (Op)
open QuaternionForms (Rk)
open Grand.Limit (Divisors)
open FormsAsCovers.Summit.Diagonal.PartialClassEmbedding (groundMap)
open FormsAsCovers.Summit.Far.Lift (numbers huge)
open Split (nef_of)

local notation "Cvx" => Grand.Limit.IsConvex

variable {B : Ground} {P ρ I : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {z W Φ g h : Deg H}

theorem Fits.suits (k : Fits X z W h) {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {t : Generic.Test (X.self.all.axes H)} {ε} (test : k.support.IsTest (R := R) (ε * t ·)) (pos : 0 ≤ W.1)
    (moves : Rate.Moves (X.self.all.deg H) .univ) {b K : ℕ} (small : (kind X.self z (b • W)).Small (X.self.all.rich H) ((K : ℝ)⁻¹ • h)) (wide : Cvx (h - z).1) :
    First.Suits ⟨⟨X.self.all.rich H, ⟨R⟩⟩, moves, h, k.ample, kind X.self z (b • W)⟩ K (lengthOf h t ε ·) := by
  have has {E : (X.self.all.axes H).Mod R} (n : First.IsNil h (kind X.self z W) ((X.self.all.cox H).form W) E) : k.support.Has E :=
    ⟨n.1.thick, fun _ m => Set.mem_singleton_iff.1 m ▸ n.1.unit _ rfl, nofun, fun _ m => Set.mem_singleton_iff.1 m ▸ Grand.GradedComplexes.nil_iff.2 n.2⟩
  refine ⟨small, fun _ m => m ▸ wide, fun _ => First.Adds.isFirm (y := (X.self.all.cox H).form W) (fun _ _ _ e x y => ?_) (First.form_nsmul pos b).symm fun E x y _ => ?_⟩
  · simp only [lengthOf, test.1 e (has x) (has y) (has (x.third e y)), Far.Lift.charge, show ∀ a, Large.chi _ a = _ from fun a => (X.self.all.axes H).chi_additive R a e,
      Complex.ofReal_add, mul_add, sum_add_distrib, Complex.add_re]
    ring
  grw [abs_div, abs_of_pos Far.Lift.huge_pos, add_zero, div_le_iff₀' Far.Lift.huge_pos, abs_add_le,
    (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Far.Lift.le_huge (r := d) (n := 0)])).trans (test.2 (has ⟨x, _, y⟩))]
  exact First.charge_le moves k.ample

structure IsCentre (S : Inner Y H A) (t v : Deg H) (o T q K : ℕ) (x : Bool → Fin (d + 1) → Subring.center Y.Ring) (g p c : Deg H) (Ξ : Finset (Deg H)) (δ : ℝ) : Prop where
  ample : IsAmple (Y.all.rich H) p
  le : Cvx (p - g).1
  start : Cvx (c - o • p + t + v).1
  ray : ∀ n ∈ Icc 1 T, letI a := n • p + (c - o • p + t + v); Interior.IsRound S p a δ ∧ Tight S a (a + q • p) δ
  window : ∀ n ≤ reach d, n • p ∈ Ξ
  ball : ∀ a ∈ Ξ, Dom (Y.all.rich H) (K • p) a
  tight : ∀ a ∈ Ξ, ∀ n ∈ ({0, steps d false, steps d true} : Finset ℕ), letI b := n • g + (a + c) + t; Tight S (b + v) (b + v + q • p) δ ∧ Loses S b (b + v) δ
  spans : ∀ a ∈ Ξ, ∀ s, Spanned S (a + c + t) (steps d s • g + (a + c) + t) (x s) δ
  rows : ∀ a ∈ Ξ, Cvx (a + c).1
  nonneg : 0 ≤ v.1

structure Depths (X : Summit.Model P d) (z W Φ g : Deg H) (N : ℕ) where
  (n n' w : ℕ → ℕ)
  le (m : ℕ) : n m ≤ n' m
  nef : Cvx g.1
  wide (m : ℕ) : d ≤ w m
  fits (m : ℕ) : Fits X z W (g + (w m + 1) • Φ)
  ne (m : ℕ) : g + (w m + 1) • Φ ≠ 0
  small (m : ℕ) : ∀ b ∈ [n m, n' m], Dom (X.self.all.rich H) ((N : ℝ)⁻¹ • (g + (w m + 1) • Φ)) (b • W)
  big : Cvx (Φ - z).1

theorem Depths.cvx {N} (D : Depths X z W Φ g N) : Cvx Φ.1 := nef_of (A := X.self.all.rich H) (b := Φ) (a := Φ - z + z) (D.big.add (D.fits 0).nef)

abbrev Depths.stage {N} (D : Depths X z W Φ g N) (moves : Rate.Moves (X.self.all.deg H) .univ) (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (m : ℕ) : Stage d :=
  ⟨⟨X.self.all.rich H, ⟨R⟩⟩, moves, g + (D.w m + 1) • Φ, (D.fits m).ample, kind X.self z (D.n' m • W)⟩

theorem pole_nsmul {R : Inner Y H A} {split y} {p : R.Poles split} (k : p.Mem z y) : ∀ n : ℕ, p.Mem (n • z) (y ^ n)
  | 0 => by simpa only [zero_nsmul, pow_zero] using p.one
  | n + 1 => by simpa only [succ_nsmul, pow_succ'] using p.mul (pole_nsmul k n) k

set_option maxHeartbeats 400000 in
theorem isTwist {R : Inner Y H A} {split : B.SplitsAt tripleUltrafilter} {a : Deg H} (cv : Cvx a.1) : IsTwist split (R.twist cv) R a := fun c m => by
  let Γ := R.cone split c m
  let Δ := (R.twist cv).cone split c m
  have each (b : {b : Deg H | Cvx b.1}) : ∃ e : Δ.Row b ≃ₗ[(Op (c.Λ m).L)ᵐᵒᵖ] Γ.Row (b + a), ∀ v, Γ.val (b.2.out.add cv) (e v) = Δ.val b.2 v :=
    ⟨LinearEquiv.ofInjective _ (Δ.val_injective b.2) ≪≫ₗ .ofEq _ _ ((Δ.range_val b.2).trans (Γ.range_val (a := b.1 + a) (b.2.out.add cv)).symm) ≪≫ₗ
      (LinearEquiv.ofInjective _ (Γ.val_injective (a := b.1 + a) (b.2.out.add cv))).symm, fun _ =>
        LinearEquiv.ofInjective_symm_apply (h := Γ.val_injective (a := b.1 + a) (b.2.out.add cv)) ..⟩
  choose e eq using each
  refine ⟨⟨fun b => (e b).toModuleIso.hom, fun x y s n => ?_⟩, fun b => (e b).toModuleIso.isIso_hom⟩
  have k : s ∈ Y.all.deg H (y + a - (x + a)) := by simpa using n
  refine (Δ.act_eq n =≫ _).trans (.trans (ModuleCat.hom_ext (LinearMap.ext fun v => Γ.val_injective (a := y.1 + a) (y.2.out.add cv) ?_)) (_ ≫= Γ.act_eq k).symm)
  exact (eq y _).trans ((Δ.val_step x.2 y.2 (value_mem n) v).trans ((Γ.val_step (x.2.out.add cv) _ (value_mem k) _).trans (congrArg _ (eq x v))).symm)

theorem matrix_ground {K α β : Type} [Ring K] [Fintype α] (V : GrMod (Y.all.deg H) (ModuleCat.{0} K)) {a : α → Deg H} {b : β → Deg H} {s} (m : ∀ i j, s i j ∈ X.self.all.deg H (b j - a i)) :
    Generic.matrix ((groundMap Y H).res V) a b s = Generic.matrix V a b fun i j => Y.all.of (b j - a i) (Diagonal.PartialClassEmbedding.ground Y (X.self.all.value (s i j))) :=
  congrArg LinearMap.pi (funext fun j => sum_congr rfl fun i _ => congrArg (ModuleCat.Hom.hom · ∘ₗ _) ((congrArg _ (of_value (m i j)).symm).trans ((groundMap Y H).res_act V (value_mem (m i j)))))

theorem isOnto_ground {R : Inner Y H A} {split c m} {p : R.Poles split} (k : p.Mem z 1) (pos : 0 ≤ z.1) (U : Generic.Part (R.module split c m)) (e K) :
    IsOnto (((groundMap Y H).res U.quot).twist e) (kind X.self z W) h K := by
  rintro n - _ rfl
  suffices ∀ a b, a + z = b → Epi (((groundMap Y H).res U.quot).act a b ((X.self.all.cox H).form z).x) from this (n • h - z + e) _ (by abel)
  rintro a _ rfl
  rw [show ((X.self.all.cox H).form z).x = X.self.all.of (a + z - a) 1 from (ite_eq_left pos).trans (by rw [add_sub_cancel_left]; rfl),
    (groundMap Y H).res_act _ (Model.Over.mem_step (X.self.all.one pos) a), map_one, ModuleCat.epi_iff_surjective]
  intro v
  obtain ⟨v, rfl⟩ := (Submodule.mkQ_surjective _).comp (Inner.Poles.bijective c m k a).2 v
  exact ⟨U.proj.app a v, congr($(U.proj.comm a (a + z) _) v).symm.trans (congrArg (U.proj.app _) congr($((R.cone split c m).mul_eq (Model.Over.mem_step (p.sec k) a)) v))⟩

def scaled (x : Bool → Fin (d + 1) → Subring.center Y.Ring) (y : Subring.center Y.Ring) (w : ℕ) (s l) := x s l * y ^ (steps d s * w)

theorem Fits.row_eq (k : Fits X z W h) (s) : k.row s = steps d s • h := by cases s <;> rfl

theorem scaled_mem {R : Inner Y H A} {split y} {p : R.Poles split} (pole : p.Mem Φ y) {x : Bool → Fin (d + 1) → Subring.center Y.Ring} (sec : ∀ s l, (x s l).1 ∈ Y.all.sec ↑(steps d s • g))
    {w : ℕ} (k : Fits X z W (g + w • Φ)) (s l) : (scaled x y w s l).1 ∈ Y.all.sec (k.row s) := by
  rw [k.row_eq, smul_add, smul_smul]; exact Y.all.mul (sec s l) (p.sec (pole_nsmul pole _))

set_option maxHeartbeats 400000 in
theorem eventually_missed {R R' : Inner Y H A} {split y} {p : R.Poles split} {u : R'.Map R} (pole : p.Mem Φ y) (cg : g ∈ (Y.all.rich H).nef) (full : IsFull u)
    {x : Bool → Fin (d + 1) → Subring.center Y.Ring} (sec : ∀ s l, (x s l).1 ∈ Y.all.sec ↑(steps d s • g)) {a δ η} (ca : a ∈ (Y.all.rich H).nef) (lt : δ < η)
    (spans : ∀ s, Spanned R a (steps d s • g + a) (x s) δ) (c) : ∀ᶠ m : ℕ in hyperfilter ℕ, ∀ {w : ℕ} (k : Fits X z W (g + w • Φ)), g + w • Φ ≠ 0 → ∀ i : ℕ,
      missed c m k u.toHom (k.scalars (scaled x y w)) (a + i • Φ) ≤ η + η := by
  filter_upwards [eventually_all.2 fun s => (spans s).eventually split (fun l => joins_central ca (nsmul_mem cg _ :) (sec s l) (add_comm ..)) ca (add_mem (nsmul_mem cg _) ca :) lt p c]
    with m spans w k ne i
  have cz : Φ ∈ (Y.all.rich H).nef := p.isConvex pole
  have cv := add_mem ca (nsmul_mem cz i)
  have joins (s l) : Joins (a + i • Φ) (k.row s + (a + i • Φ)) fun _ => (scaled x y w s l).1 := joins_central cv (by cases s; exacts [k.rows.1, k.rows.2.1]) (scaled_mem pole sec k s l) (add_comm ..)
  refine missed_le split full (fun (e : (d + 1) • (g + w • Φ) = (numbers d).b • (g + w • Φ)) => ?_) joins cv fun s =>
    spans s (pole_nsmul pole i) (pole_nsmul pole (steps d s * w + i)) rfl (by rw [k.row_eq]; module)
      (fun l => congrArg Subtype.val (show x s l * y ^ (steps d s * w) * y ^ i = y ^ (steps d s * w + i) * x s l by ring)) (joins s)
  have := (numbers d).wide
  have := Nat.cast_injective (smul_left_injective ℝ ne ((Nat.cast_smul_eq_nsmul ..).trans (e.trans (Nat.cast_smul_eq_nsmul ..).symm)))
  omega

variable (Y) in
abbrev withExtraUnit (z W Φ : Deg H) (y : Subring.center Y.Ring) : Kind (Y.all.deg H) :=
  { kind Y z W with unit := insert ⟨Φ, Y.all.of Φ y, of_mem .., fun x => (Subring.mem_center_iff.1 (Y.all.cen Φ y).2 x).symm⟩ (kind Y z W).unit }

theorem Depths.dom {N} (D : Depths X z W Φ g N) {m b p} (mem : b ∈ [D.n m, D.n' m]) {J : ℕ} (l : 0 < J ∧ J ≤ N) (le : p - g ∈ (Y.all.rich H).nef) :
    Dom (Y.all.rich H) ((J : ℝ)⁻¹ • (p + (D.w m + 1) • Φ)) (b • W) :=
  (Dom.of_le (A := Y.all.rich H) (D.fits m).ample.nef ⟨(D.small m b mem).1, (D.small m b mem).2⟩ (inv_anti₀ (mod_cast l.1) (Nat.cast_le.2 l.2))).mono
    (nef_of ((Y.all.rich H).nef.smul_mem (r := (J : ℝ)⁻¹) (by positivity) le))

variable (d) in
set_option maxHeartbeats 1600000 in
theorem eventually_centred (K : ℕ) : ∃ (o T q N : ℕ) (C : ℝ), K ≤ o ∧ K < N ∧ 0 < C ∧ ∀ {B : Ground} {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}
    {A : B.Tame tripleUltrafilter} {z W Φ g p e t v : Deg H} (D : Depths X z W Φ g N) (moves : Rate.Moves (Y.all.deg H) .univ) {R : Inner Y H A} {split x y Ξ δ} (c : B.Cell tripleUltrafilter)
    [∀ m, Algebra ℚ (Op (c.Λ m).L)], (∀ m (a : Deg H), Cvx a.1 → IsWeak (Y.all.rich H) (withExtraUnit Y z (D.n m • W) Φ y) a (R.module split c m)) → 0 < δ →
    IsCentre R t v o T q K x g p (o • p + e) Ξ δ → Cvx t.1 → ∀ᶠ m : ℕ in hyperfilter ℕ, ∀ am,
      IsCentred ⟨⟨Y.all.rich H, ⟨(Op (c.Λ m).L)ᵐᵒᵖ⟩⟩, moves, p + (D.w m + 1) • Φ, am, withExtraUnit Y z (D.n m • W) Φ y⟩ (R.module split c m) Φ (e + t) o (2 * K)
        {b | ∃ a ∈ Ξ, ∃ n ∈ ({0, steps d false, steps d true} : Finset ℕ), n • g + (a + o • p) = b} (C * δ) := by
  obtain ⟨o, T, q, C, low, C0, centred⟩ := Lift.exists_through d (2 * K)
  obtain ⟨N, centred, large⟩ := (centred.and (eventually_gt_atTop K)).exists
  refine ⟨o, T, q, N, C * 2, by omega, large, by positivity, ?_⟩
  intro B P _ X Y H A z W Φ g p e t v D moves R split x y Ξ δ c _ weak pos k (ct : t ∈ (Y.all.rich H).nef)
  obtain ⟨am, (le : p - g ∈ (Y.all.rich H).nef), ce, ray, -, ball, tight, -, rows, eff⟩ := k
  rw [add_sub_cancel_left] at ce ray
  replace ce : e + t + v ∈ (Y.all.rich H).nef := ce
  have cg : g ∈ (Y.all.rich H).nef := D.nef; have cz : Φ ∈ (Y.all.rich H).nef := D.cvx; have cp := am.nef; have lt := lt_two_mul_self pos
  simp only [show ∀ (n : ℕ) a, n • g + (a + (o • p + e)) + t = n • g + (a + o • p) + (e + t) from fun _ _ => by abel] at tight
  have up {a} (m : a ∈ Ξ) (n : ℕ) : n • g + (a + o • p) ∈ (Y.all.rich H).nef := add_mem (nsmul_mem cg n) (nef_of (add_mem (ball a m).1 (nef_sub cp (show K ≤ o by omega))))
  have lo {a} (m : a ∈ Ξ) (n : ℕ) : n • g + (a + o • p) + (e + t) ∈ (Y.all.rich H).nef :=
    nef_of (add_mem (add_mem (nsmul_mem cg n) (show a + (o • p + e) ∈ (Y.all.rich H).nef from rows a m)) ct)
  have hi {a} (m : a ∈ Ξ) (n : ℕ) : n • g + (a + o • p) + (e + t) + v ∈ (Y.all.rich H).nef := (add_assoc ..).symm.subst (add_mem (up m n) ce)
  have inj {a} (m : a ∈ (Y.all.rich H).nef) (k : Tight R a (a + q • p) δ) := k.eventually split c m (add_mem m (nsmul_mem cp q) :) lt
  filter_upwards [(Finset.eventually_all _).2 fun n m => (Interior.IsRound.eventually (𝔹 := am.axes) split c (ray n m).1 (add_mem (nsmul_mem cp n) ce :) cp lt).and
      (inj (add_mem (nsmul_mem cp n) ce) (ray n m).2),
    (Finset.eventually_all _).2 fun a m => (Finset.eventually_all _).2 fun n l => (inj (hi m n) (tight a m n l).1).and ((tight a m n l).2.eventually split c (lo m n) (hi m n) eff lt)]
    with m ray tight am'
  rw [mul_assoc]
  refine centred ⟨⟨Y.all.rich H, ⟨(Op (c.Λ m).L)ᵐᵒᵖ⟩⟩, moves, _, am', withExtraUnit Y z (D.n m • W) Φ y⟩ (V := R.module split c m) am.axes ((Y.all.cox H).form v) _ (w := D.w m) (p := p) (v := v) (z := Φ)
    (e := e + t) rfl rfl (by rfl) (weak m _ am'.nef) ⟨Set.mem_insert .., by rintro _ (rfl | rfl); exacts [(sub_self Φ).symm ▸ zero_mem _, D.big]⟩
    ⟨fun _ e => e ▸ D.dom (.head _) (by omega) le, by rintro _ (rfl | rfl); exacts [cz, (D.fits 0).nef]⟩ ce cp rfl (by positivity) ray ?_
  rintro _ ⟨a, l, n, i, rfl⟩; exact ⟨up l n, lo l n, tight a l n i⟩

theorem thin_less {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : (Y.all.axes H).Mod R} {v} (nef : h ∈ (Y.all.rich H).nef) (c : Cvx (g - v).1) (dom : Dom (Y.all.rich H) ((1 : ℝ) • h) (g - v)) :
    thin (injective Y H) h v E ≤ (1 + cost d 1) * thin (injective Y H) h g E :=
  let ⟨z, m, u⟩ := Y.exists_central c
  have i : Y.all.of (g - v) z ∈ injective Y H := ⟨_, _, m, u, rfl⟩
  thin_mono nef dom (Tests.Filtration.of_mem ..) (fun _ j => ⟨mul_mem_injective i j, mul_mem_injective j i⟩) (by module) E

theorem shrinks {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {moves ample} (am : IsAmple (X.self.all.rich H) h) : Shrinks ⟨⟨X.self.all.rich H, ⟨R⟩⟩, moves, g, ample, kind X.self z W⟩ h := by
  have := cost_twist_constant_pos d 1
  refine ⟨cost d 1 * (1 + cost d 1), by positivity, fun L _ _ _ p cv E => ⟨First.has_any am cv, fun le θ ⟨lo, hi⟩ => ?_⟩⟩
  have dom : Dom (X.self.all.rich H) ((1 : ℝ) • h) p := ((Dom.refl cv).mono le).congr (one_smul ..).symm rfl
  have rest := (X.self.all.rich H).nef.smul_mem lo le
  have := size_nonneg h E
  refine (add_le_add ((Transport.thin_le am.nef dom ..).trans (mul_le_mul_of_nonneg_left (thin_less (Y := X.self) (E := E) (g := θ • h) am.nef (nef_of (b := θ • h - θ • p) rest)
    ((((Dom.refl le).mono (show h - (h - p) ∈ _ from nef_of cv)).smul lo).of_le am.nef hi |>.congr rfl (smul_sub ..))) (by positivity))) (mul_le_mul_of_nonneg_left (size_le am.nef dom E) lo)).trans ?_
  change _ ≤ _ * (thin (injective X.self H) h (θ • h) E + θ * size h E)
  linarith only [show 0 ≤ cost d 1 * cost d 1 * (θ * size h E) by positivity]

variable (d) in
def AreSizes (K o T q N : ℕ) : Prop := ∃ C > (0 : ℝ), ∀ {B : Ground} {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {A : B.Tame tripleUltrafilter} {z W Φ g p a t v : Deg H}
  (D : Depths X z W Φ g N), Rate.Moves (Y.all.deg H) .univ → ∀ {R : Inner Y H A} (cv : Cvx t.1) {split x y Ξ δ} (c : B.Cell tripleUltrafilter) [Algebra ℚ (Op A.L)] [∀ m, Algebra ℚ (Op (c.Λ m).L)],
    (∀ m (a : Deg H), Cvx a.1 → Generic.IsWeak (Y.all.rich H) (withExtraUnit Y z (D.n m • W) Φ y) a (R.module split c m)) → 0 < δ → IsCentre R t v o T q K x g p a Ξ δ →
      ∀ᶠ m in hyperfilter ℕ, letI h := p + (D.w m + 1) • Φ; ∃ E : (Y.all.axes H).Mod (Op (c.Λ m).L)ᵐᵒᵖ, (withExtraUnit Y z (D.n m • W) Φ y).Has h E ∧
        ∀ {l e b : Deg H}, Cvx l.1 → (∀ n ≤ reach d, n • l + e ∈ Ξ) → e + a = b → letI h := l + (D.w m + 1) • Φ; (∀ n ∈ Icc 1 (reach d), Transport.Frame.irreg E (n • h + b) ≤ C * δ) ∧
          ∀ κ : Robustness.Ranks.Kind (Y.all.deg H), (∀ y ∈ κ.unit, y.g ∈ (Y.all.rich H).nef ∧ h - y.g ∈ (Y.all.rich H).nef) →
            Generic.Casts (((R.twist cv).module split c m).twist b) ((Transport.Frame.rowModuleFunctor _ _).obj ((Language.Thick.coh 0 E).twist b)) κ h (reach d) (C * δ)

variable (d) in
set_option maxHeartbeats 2400000 in
theorem eventually_reads : ∀ᶠ K : ℕ in atTop, ∃ (o T q N : ℕ) (C : ℝ), (AreSizes d K o T q N ∧ K ≤ N) ∧
    ∀ {B : Ground} {P ρ : Type} [Divisors P] [Fintype ρ] [DecidableEq ρ] {X : Summit.Model P d} {Y : X.Over}
    {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {z W Φ g p c₀ c₁ v : Deg H} (D : Depths X z W Φ g N) (moves) (_ : Rate.Moves (Y.all.deg H) .univ) {t ε} (_ : CanLift D.fits t ε)
    {R R' : Inner Y H A} (cv : Cvx c₁.1) {split} {deg : ρ → Deg H} {F : R'.Folding deg} {p' : R'.Poles split} {poles : (R.twist cv).Poles split} {u : R'.Map (R.twist cv)}
    {x : Bool → Fin (d + 1) → Subring.center Y.Ring} {y Ξ δ} (c c' : B.Cell tripleUltrafilter) [∀ m, Algebra ℚ (Op (c.Λ m).L)] [∀ m, Algebra ℚ (Op (c'.Λ m).L)], poles.Mem Φ y → IsFull u →
    (∀ s l, (x s l).1 ∈ Y.all.sec ↑(steps d s • g)) → (∀ m (a : Deg H), Cvx a.1 → IsWeak (Y.all.rich H) (withExtraUnit Y z (D.n m • W) Φ y) a (R.module split c m)) → 0 < δ →
    IsCentre R c₁ v o T q K x g p c₀ Ξ δ → ∀ᶠ m in hyperfilter ℕ, ∀ {S : CountableRowsSections (Deg H) (X.self.all.Alg H) → Type} [∀ j, Ring (S j)] [∀ j, Algebra ℚ (S j)] [∀ j, BigLength (S j)]
      {τ : Halves (X.self.all.deg H)} {Λ : ∀ j, Lifter τ (kind X.self z (D.n' m • W)) (g + (D.w m + 1) • Φ) (numbers d).N (lengthOf (g + (D.w m + 1) • Φ) t ε ·) (S j)}
      {Z : CountableRowsSections _ _ → _} {U : CountableRowsSections _ _ → _}, (∀ j, Image F p' (scaled x y (D.w m + 1)) (D.fits m) u c c' m (Z j) (Λ j) (U j) j.1.1 j.1.2) →
      Reads (D.stage moves (Op (c.Λ m).L)ᵐᵒᵖ m) τ (kind X.self z (D.n m • W)) (lengthOf (g + (D.w m + 1) • Φ) t ε ·) (fun j => (groundMap Y H).res (U j).quot)
        ((groundMap Y H).res ((R.twist cv).module split c m)) (p + (D.w m + 1) • Φ) ((D.w m + 1) • Φ) c₀ Ξ K (2 * (d + 1)) (C * δ) := by
  obtain ⟨C₁, reads⟩ := exists_centre d
  filter_upwards [reads, eventually_gt_atTop (reach d)] with K reads big
  obtain ⟨o, T, q, N, C, low, large, C0, centred⟩ := eventually_centred d K
  refine ⟨o, T, q, N, C₁ * (6 * C + 4), ⟨⟨C, C0, ?_⟩, large.le⟩, ?_⟩
  · intro B P _ X Y H A z W Φ g p c₀ c₁ _ D moves R cv split x y Ξ δ c _ _ weak pos k
    obtain ⟨e, rfl⟩ : ∃ e, c₀ = o • p + e := ⟨_, (add_sub_cancel ..).symm⟩
    have cg : g ∈ (Y.all.rich H).nef := D.nef; have cz : Φ ∈ (Y.all.rich H).nef := D.cvx
    filter_upwards [centred D moves c weak pos k cv] with m centred
    have am := k.ample.add (nsmul_mem cz (D.w m + 1))
    obtain ⟨_, iso⟩ := isTwist (split := split) (R := R) cv c m
    obtain ⟨Q, top, v, both, near⟩ := (centred am).shift _ iso
    refine ⟨Q, both, fun {l x b} (nef : l ∈ (Y.all.rich H).nef) rows eq => ?_⟩
    have start : b ∈ (Y.all.rich H).nef := nef_of (A := Y.all.rich H) (a := 0 • l + x + (o • p + e)) (k.rows _ (rows 0 (by omega))) (by simp [eq])
    have step := add_mem nef (nsmul_mem cz (D.w m + 1))
    have key (n) (i : n ∈ Icc 1 (reach d)) : letI b := n • (l + (D.w m + 1) • Φ) + b; Transport.Frame.irreg Q b ≤ C * δ ∧ ∃ l, Generic.error (v.app ⟨b, l⟩) ≤ C * δ := by
      have mem := rows n (mem_Icc.1 i).2
      obtain ⟨x, dom, -⟩ := mem_ball (A := Y.all.rich H) (e := e) (w := D.w m + 1) (n := 0) k.ample.nef cg cz k.le (k.ball _ mem) low
        (Nat.mul_le_mul_right (D.w m + 1) ((mem_Icc.1 i).2.trans big.le)) (by omega)
      obtain ⟨x, -, l⟩ := near _ x _ dom (n • (l + (D.w m + 1) • Φ) + b) (by rw [← eq]; module)
      exact ⟨x, l (add_mem (nsmul_mem step n) start) _ ⟨_, mem, 0, by simp, rfl⟩ (n * (D.w m + 1)) (by module)⟩
    exact ⟨(key · · |>.1), fun κ tiny => v.casts (A := Y.all.rich H) (fun a x b p l => ⟨p, nef_trans (A := Y.all.rich H) (b := a) x.2 l⟩)
      (fun b l => (length_cone_module ((R.twist cv).cone split c m) l).trans_ne ENNReal.ofReal_ne_top) start step tiny (key · · |>.2) le_rfl⟩
  intro B P ρ _ _ _ X Y H A z W Φ g p c₀ c₁ _ D moves moves' t ε can R R' cv split deg F p' poles u x y Ξ δ c c' _ _ pole full sec weak pos k
  obtain ⟨e, rfl⟩ : ∃ e, c₀ = o • p + e := ⟨_, (add_sub_cancel ..).symm⟩
  have cg : g ∈ (Y.all.rich H).nef := D.nef; have cz : Φ ∈ (Y.all.rich H).nef := D.cvx; have more : Φ - z ∈ (Y.all.rich H).nef := D.big
  filter_upwards [centred D moves' c weak pos k cv, (Finset.eventually_all _).2 fun a m =>
    eventually_missed (z := z) (W := W) pole cg full sec (k.rows a m) (lt_two_mul_self pos) (k.spans a m) c] with m centred spans S _ _ _ τ Λ Z U image
  have am := k.ample.add (nsmul_mem cz (D.w m + 1))
  obtain ⟨_, iso⟩ := isTwist (split := split) (R := R) cv c m
  obtain ⟨Q, top, v, both, near⟩ := (centred am).shift _ iso
  obtain ⟨E, has, w, has₀, period, same, error, cast⟩ := exists_casts (Γ := (R.twist cv).cone split c m) (Δ := groundCone (R.twist cv) split c m) (f := (R.twist cv).hide) (D.fits m)
    (fun _ _ _ => rfl) can.1.1 can.1.2 (D.le m) am
    ⟨both.1, both.2, fun y m => both.3 y (.inr m)⟩ v
  obtain ⟨period⟩ := (away_period both.inverts (Set.mem_insert ..) (o * (D.w m + 1))).elim (period _)
  choose f cast using fun j => cast (image j).sketch
  have zero := mul_pos C0 pos
  have card : ((Fintype.card (Bool × Fin (d + 1)) : NNReal) : ℝ) = 2 * (d + 1) := by simp
  have fin {n} (Γ : Weak.Cone (Op (c'.Λ m).L) Y n) {b : Deg H} (l : Cvx b.1) : elen (Γ.module.obj b) ≤ (n b : NNReal) :=
    (length_cone_module Γ l).trans_le (by simpa using QuaternionForms.Mx.rk_mul_le_left (1 : Matrix (Fin (n b)) _ _) (Γ.act b b 1))
  rw [mul_assoc, ← card]
  refine reads (D.stage moves (Op (c.Λ m).L)ᵐᵒᵖ m) Λ has (fun j => (image j).u.ground) f w (y := (X.self.all.cox H).form z) (z := Φ) (g := g) (η := C * δ) period cz rfl
    ((D.fits m).suits (can.test m (Op (c.Λ m).L)ᵐᵒᵖ) can.1.2 moves ⟨fun _ e => e ▸ D.dom (.tail _ (.head _)) (by omega) (by simp), fun _ e => e ▸ (D.fits m).nef⟩
      (nef_of (b := g + (D.w m + 1) • Φ - z) (add_mem (add_mem cg more) (nsmul_mem cz (D.w m))))) am ⟨cg, k.le, k.rows⟩ low has₀ (First.has_any (D.fits m).ample am.nef has)
    (shrinks am) ⟨rfl, Split.spares (y := (X.self.all.cox H).form z) (D.fits m).nef
      (nef_of (b := p + (D.w m + 1) • Φ - (d + 1) • z) (add_mem (add_mem k.ample.nef (nsmul_mem more (d + 1))) (nef_sub cz (D.wide m))))⟩
    (Nat.one_le_cast.2 Fintype.card_pos) zero (by linarith only [pos]) ⟨fun _ _ _ p _ => p, fun a x b p l => ⟨p, fun g m => nef_trans (A := X.self.all.rich H) (b := g + a) (x.2 g m)
      (by rwa [add_sub_add_left_eq_sub])⟩, fun a x b p l => ⟨p, nef_trans (A := X.self.all.rich H) (b := a) x.2 l⟩⟩ k.window (fun a l => ⟨(k.ball a l).1, (k.ball a l).2⟩)
    (fun b l => (length_cone_module ((R.twist cv).cone split c m) l).trans_ne ENNReal.ofReal_ne_top) (fun j a l i => ⟨(k.rows a l).add (nsmul_mem cz i), ?_⟩)
    ⟨fun b l => ⟨(R'.n b : ℕ) + ((R.twist cv).n (Lift.low (D.fits m).support + b) + (R.twist cv).n (high (D.fits m).support + b) : ℕ), fun j =>
      ENNReal.coe_add .. ▸ ⟨le_add_right ((moduleLength_le_of_surjective _ (Submodule.mkQ_surjective _)).trans (fin (R'.cone split c' m) l)), le_add_left (fin (image j).Γ l)⟩⟩,
      fun j _ => (image j).sketch.finite, fun j _ _ _ _ _ _ _ x y n s => ?_⟩ (fun a p j dom b e => ?_)
    fun j a p x y => cast j p (fun n l => (same _).1.ge.trans (x n l)) (List.forall_mem_cons.2 ⟨(y false).imp fun _ => (error _).ge.trans, List.forall_mem_singleton.2 ((y true).imp fun _ => (error _).ge.trans)⟩)
  · rw [le_div_iff₀' (by rw [card]; positivity)]
    exact ((image j).miss _ _).trans ((spans a l (D.fits m) (D.ne m) i).trans (by linarith only [zero]))
  · have := (image j).rank (x · |>.1) (y · |>.1) (fun i j => value_mem (n i j)) ⟨(x · |>.2), (y · |>.2), fun i j => ⟨_, s i j, rfl⟩⟩
    simp only [of_value (n _ _), ← gauge_eq] at this
    rw [matrix_ground _ n]; exact this
  obtain ⟨x, y, k⟩ := near a p j ⟨dom.1, dom.2⟩ b e
  exact ⟨(same _).1.trans_le x, fun i l => ((same _).2 i).trans (y i l), fun p _ l _ s i e => (k p _ ⟨_, l, _, s, rfl⟩ i e).imp fun _ => (error _).trans_le⟩

end FormsAsCovers.Summit.Prime.Lift
