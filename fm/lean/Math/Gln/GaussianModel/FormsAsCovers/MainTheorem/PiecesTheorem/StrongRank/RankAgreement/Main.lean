import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.TameField
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.GoodSubmodules

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand RamanujanBound Generic Filter Topology Finset
open FormsAsCovers.Summit.Strong.Defect (twists slots home)
open Grand.Limit (Divisors)
open scoped NNReal ENNReal
local notation "Cvx" => Grand.Limit.IsConvex

section
variable {P K₀ : Type} [OpField K₀] {𝓡 : Subring K₀} [Divisors P] {d N w : ℕ} [NeZero d] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {D : Scale ℕ (𝕐.all.rich H)} {K : ℕ → Type}
  [∀ m, OpField (K m)] [∀ m, Algebra ℚ (K m)] {M : Generic.Weak N D.𝒰 fun m => D.stage (K m)ᵐᵒᵖ m}

variable (w) in
structure Rules (ρ : M.FiniteModuleReading (reach d)) (l L ε : ℝ) (odd : M.Parts → Prop) (σ : ℤˣ → M.Parts → M.Parts → ℝ) : Prop where
  add (s : ℤˣ) {X Y Z : M.Parts} : M.Steady X → M.Steady Y → M.Steady Z → X ≤ Y → Y ≤ Z → σ s Z X ≤ σ s Y X + σ s Z Y
  zero (s : ℤˣ) (X : M.Parts) : σ s X X = 0
  near (s : ℤˣ) {X Y X' Y' : M.Parts} {η : ℝ} : M.Steady X → M.Steady Y → M.Steady X' → M.Steady Y' → X ≤ X' → Y ≤ Y' →
    (∀ᶠ i in D.𝒰, ∀ n ∈ Icc 1 w, letI a := n • (M.𝔹 i).h; gap (Y i) (X i) a + gap (Y' i) (X' i) a - 2 * gap (Y i) (X' i) a ≤ η) → |σ s Y X - σ s Y' X'| ≤ η
  close {X Y : M.Parts} {η m : ℝ} : odd X → odd Y → M.Steady X → M.Steady Y → X ≤ Y → 0 < η →
    (∀ᶠ i in D.𝒰, ∀ n ∈ Icc 1 w, letI a := n • (M.𝔹 i).h; koszul (M.𝔹 i) ((Y i).mod (X i)) a ≤ .ofReal η ∧ ε * gap (Y i) (X i) a ≤ m) →
      |σ 1 Y X + σ (-1) Y X| ≤ η + m ∧ ∀ s, σ s Y X ≤ l * D.bracket (R := fun m => (K m)ᵐᵒᵖ) s (ρ.mod Y X) + L * η + m

theorem _root_.FormsAsCovers.Summit.Generic.Weak.nef_window (M : Generic.Weak N D.𝒰 fun m => D.stage (K m)ᵐᵒᵖ m) (i) {a} : a ∈ window (D.κ i) (D.h i) w → Cvx a.1 := by
  rintro ⟨n, m, rfl | ⟨y, o, rfl⟩⟩
  exacts [nsmul_mem (D.ample i).nef n, Robustness.Ranks.nef_trans (one_nsmul (D.h i) ▸ Robustness.Ranks.nef_sub (D.ample i).nef (mem_Icc.1 m).1 :) (M.tiny i y o)]

variable {n : Deg H → ℕ} {S : Acts 𝓡 𝕐 n} {r : ℝ≥0} {𝓣 : Subring K₀} (F : Fibre (K := K) 𝓣 S D.𝒰 M.V r) (splits : Splits 𝓡) {W} (J : Chart S 𝓡.subtype W) {𝔹 : Axes (𝕐.all.deg H) d}

theorem Fibre.tendsto_real (Y X : Generic.Part W) (tame : J.IsTame splits 𝓣 Y ∧ J.IsTame splits 𝓣 X) {a : Deg H} (p : Cvx a.1) :
    Tendsto (fun m => gap (l := D.stage (K m)ᵐᵒᵖ m) (F.parts splits J Y m) (F.parts splits J X m) a) D.𝒰 (𝓝 (r * (ParametrisedFamilies.gauge K₀ᵐᵒᵖ (Y.row a) (X.row a)).toReal)) := by
  have := (ENNReal.tendsto_toReal (ENNReal.mul_ne_top ENNReal.coe_ne_top ((Rk.map_eq (J.inj p) ..).symm.trans_ne (Rk.ne_top _ _)))).comp (F.tendsto_gap splits J Y X tame p)
  simpa only [gap, gauge_eq, ENNReal.toReal_mul] using! this

theorem Fibre.eventually_koszul {Y X : Generic.Part W} (tame : J.IsTame splits 𝓣 Y ∧ J.IsTame splits 𝓣 X)
    (c : Cvx 𝔹.h.1) {η δ : ℝ} {t : ℕ} (one : 1 ≤ t) (pos : 0 ≤ η) (lt : r * η < δ) (h : koszul 𝔹 (Y.mod X) (t • 𝔹.h) ≤ .ofReal η) :
    ∀ᶠ m in D.𝒰, koszul 𝔹 ((F.parts splits J Y m).mod (F.parts splits J X m)) (t • 𝔹.h) ≤ .ofReal δ :=
  (F.tendsto_koszul splits J Y X tame c (by simpa only [one_nsmul] using! Robustness.Ranks.nef_sub (A := 𝕐.all.rich H) (h := 𝔹.h) c one)).eventually_le_const <| by
    grw [h, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul r.coe_nonneg]; exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 lt

variable {K₁ : Type} [OpField K₁] {e : K₁ →+* K₀} {U} (B : Base S U e) (φ : Fresh S) {X Y : Generic.Part U} {Φ : Pole 𝕐.all H}

theorem Fibre.steady_odd (above : Φ.Inverts W) (inv : Φ.Inverts U) (poles : ∀ m, ∀ y ∈ insert (M.y m) (D.κ m).unit, (IsPole S y ∧ IsPole B.T y) ∧ Φ.Divides y) (k : Shuts Φ X) :
    M.Steady (F.parts splits J (φ.part splits J (B.up J X))) := fun m =>
  have top := above.steady_lift (κ := (withUnit (D.stage (K m)ᵐᵒᵖ m) (M.y m)).κ) (poles m · · |>.2) ⊤ fun _ _ _ _ => trivial
  F.steady splits J (M.weak m) (poles m · · |>.1.1) (φ.isSteady splits J (poles m · · |>.imp And.left And.left)
    (B.isSteady J (poles m · · |>.1.2) (inv.steady_lift (poles m · · |>.2) _ k) top) top)

theorem Fibre.koszul_odd (F : Fibre (K := K) e.range S D.𝒰 M.V r) (full : J.IsFull) (keeps : ∀ x ∈ e.range, φ.e x ∈ e.range)
    (cen : ∀ i, ∃ z : Subring.center 𝕐.Ring, 𝕐.all.value (𝔹.x i) = z) (cv : Cvx 𝔹.h.1) {η : ℝ} {t : ℕ} (one : 1 ≤ t) (pos : 0 < r * η)
    (h : koszul 𝔹 (Y.mod X) (t • 𝔹.h) ≤ .ofReal η) : letI p (Z) := F.parts splits J (φ.part splits J (B.up J Z))
    ∀ᶠ m in D.𝒰, koszul 𝔹 ((p Y m).mod (p X m)) (t • 𝔹.h) ≤ .ofReal (2 * (r * η)) :=
  have c : Cvx (t • 𝔹.h - 𝔹.h).1 := by simpa only [one_nsmul] using! Robustness.Ranks.nef_sub (A := 𝕐.all.rich H) (h := 𝔹.h) cv one
  have tame (Z) := φ.isTame splits full keeps (B.isTame (X := Z) splits full)
  F.eventually_koszul splits J ⟨tame Y, tame X⟩ cv one (pos_of_mul_pos_right pos r.2).le (lt_two_mul_self pos)
    (((φ.koszul_eq splits full cen cv c).trans ((B.same full).2 cv c)).trans_le h)

end

section
variable {P K₀ K₁ : Type} [OpField K₀] [OpField K₁] {𝓡 : Subring K₀} (splits : Splits 𝓡) [Divisors P] {d N : ℕ} [NeZero d] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex}
  {D : Scale ℕ (𝕐.all.rich H)} {K : Bool → ℕ → Type} [∀ b m, OpField (K b m)] [∀ b m, Algebra ℚ (K b m)] {M : ∀ b, Generic.Weak N D.𝒰 fun m => D.stage (K b m)ᵐᵒᵖ m}
  {n : Deg H → ℕ} {S : Acts 𝓡 𝕐 n} {V W} (J : Chart S 𝓡.subtype V) {e : K₁ →+* K₀} (B : Base S W e) {r : ℝ≥0} (F : ∀ b, Fibre (K := K b) e.range S D.𝒰 (M b).V (cond b r 1))
  (ρ : ∀ b, (M b).FiniteModuleReading (reach d)) (𝔹 : Axes (𝕐.all.deg H) d) (good : Generic.Part W → Prop) (w : ℕ) (ε l : ℝ)

def Round (o : Generic.Part V → Generic.Part V) (u L : ℝ) (ν : ℤˣ → Generic.Part W → Generic.Part W → ℝ) : Prop := ∀ ⦃X Y : Generic.Part W⦄ ⦃η m : ℝ⦄,
  letI p (b Z) : (M b).Parts := (F b).parts splits J (o (B.up J Z))
  good X → good Y → X ≤ Y → 0 < η → 0 ≤ m → IsSlim 𝔹 w ε Y X η m →
  (∀ b, (M b).Steady (p b X) ∧ (M b).Steady (p b Y) ∧ 0 < 2 * ((cond b r 1 : ℝ≥0) * η) ∧ (M b).KoszulHomologyLE (p b Y) (p b X) (2 * ((cond b r 1 : ℝ≥0) * η))) → ∀ s,
    letI t (b s) := D.bracket (R := fun m => (K b m)ᵐᵒᵖ) s ((ρ b).mod (p b Y) (p b X))
    l * (t true s + r * (u * t false (-s))) + r * ν s Y X ≤ r * (L * η + m)

variable {splits J B F ρ 𝔹 good w ε l} in
theorem Round.mono {o u L ν v} (h : Round splits J B F ρ 𝔹 good w ε l o u L ν) (le : w ≤ v) : Round splits J B F ρ 𝔹 good v ε l o u L ν :=
  fun _ _ _ _ a b c x y slim => h a b c x y (slim · <| Icc_subset_Icc_right le ·)

set_option maxHeartbeats 1600000 in
theorem round_of_ranks [HasStandard (𝕐.all.axes H)] (o) {a : ℕ → ℝ≥0} (l0 : 0 ≤ l) (r0 : 0 < (r : ℝ)) (lim : Tendsto (fun m => (a m : ℝ)) D.𝒰 (𝓝 r))
    (ranks : ∀ᶠ m in D.𝒰, a m ≤ 1 ∧ ∀ {α β : Type} [Fintype α] [Fintype β] (T : Matrix β α 𝓡), ((F true).ρ m).rank T = a m * ((F false).ρ m).rank T) :
    Round splits J B F ρ 𝔹 good w ε l o 1 (l * ((Scale.slack d + 6 * reach d ^ 2) * N * 3 + 12 * reach d ^ 2 * N)) 0 := fun X Y η m _ _ _ η0 m0 _ reg s => by
  have close := D.close (R := fun m => (K false m)ᵐᵒᵖ) (ρ false) (reg _).1 (reg _).2.1 (reg _).2.2.1 (reg _).2.2.2
  have alike := D.alike (R := fun b m => (K b m)ᵐᵒᵖ) ρ (c := fun b => cond b 1 a) (x := fun b => cond b 1 r) (η := 3 * (r * η)) reg (Bool.rec lim tendsto_const_nhds) (by
    filter_upwards [ranks, lim.eventually_le_const (show (r : ℝ) < 3 / 2 * r by linarith)] with i k l
    exact Bool.rec ⟨k.1, by simp; grw [l]; linarith⟩ ⟨le_rfl, by simp; linarith [mul_pos r0 η0]⟩) (ranks.mono fun i k α β _ _ x y t m => by
    have cv (x : window (D.κ i) (D.h i) (reach d)) : Cvx x.1.1 := (M true).nef_window i x.2
    obtain ⟨T, -, e⟩ := J.exists_matrix splits (o (B.up J Y)) (o (B.up J X)) (cv <| x ·) (cv <| y ·) m
    replace e (b) := e ((F b).ρ i) ((F b).I i) ((F b).full i)
    simp only [gauge_eq]
    exact ⟨_, ((F true).ρ i).rank_ne_top T, Bool.rec ((congrArg _ (e false)).trans (k.2 T).symm) ((one_mul _).trans (e true))⟩) s
  have both {f : ℤˣ → ℝ} : f s + f (-s) = f 1 + f (-1) := by obtain rfl | rfl := Int.units_eq_one_or s; exacts [rfl, add_comm ..]
  rw [← both (f := (D.bracket (R := fun m => (K false m)ᵐᵒᵖ) · _))] at close
  simp only [Bool.cond_true, Bool.cond_false, NNReal.coe_one, one_mul, Pi.zero_apply] at alike close ⊢
  linarith only [mul_le_mul_of_nonneg_left (le_of_abs_le alike) l0, mul_nonneg r0.le m0, mul_le_mul_of_nonneg_left (le_of_abs_le close) (mul_nonneg l0 r0.le)]

end

set_option maxHeartbeats 1600000 in
theorem exists_agree {d N w j : ℕ} [NeZero d] {P K₀ K₁ : Type} [Divisors P] [OpField K₀] [OpField K₁] {𝓡 : Subring K₀} (splits : Splits 𝓡) {𝕏 : Model P d} {𝕐 : 𝕏.Over}
    {H : (convex P).Convex} {n : Deg H → ℕ} {S : Acts 𝓡 𝕐 n} {V W} (J : Chart S 𝓡.subtype V) {e : K₁ →+* K₀} (B : Base S W e) (φ : Fresh S) {Φ : Pole 𝕐.all H}
    {𝔹 : Axes (𝕐.all.deg H) d} (am : Transport.IsAmple (𝕐.all.rich H) 𝔹.h) {good} {X Y : Generic.Part W} {δ ε u : ℝ} (yields : Yields 𝔹 j good (N + w + 1) ε Y X δ) (l L L' : ℝ)
    (u0 : 0 ≤ u) (u1 : u ≤ 1) (above : Φ.Inverts V) (keeps : ∀ x ∈ e.range, φ.e x ∈ e.range) (inv : Φ.Inverts W) (shuts : ∀ {k Z}, good k Z → Shuts Φ Z) (full : J.IsFull)
    (fixX : φ.IsFixed J (B.up J X)) (fixY : φ.IsFixed J (B.up J Y)) (cen : ∀ i, ∃ z : Subring.center 𝕐.Ring, 𝕐.all.value (𝔹.x i) = z) :
    ∃ k, letI cv (i) : Cvx (slots 𝔹.h j k i).1 := (convex P).Convex.nsmul_mem am.nef i.1.1; letI J' := J.sum cv
    ∀ {D : Scale ℕ (𝕐.all.rich H)} {K : Bool → ℕ → Type} [∀ b m, OpField (K b m)] [∀ b m, Algebra ℚ (K b m)] {M : ∀ b, Generic.Weak N D.𝒰 fun m => D.stage (K b m)ᵐᵒᵖ m}
      {ρ : ∀ b, (M b).FiniteModuleReading (reach d)} {σ : ∀ b, ℤˣ → (M b).Parts → (M b).Parts → ℝ} {r : ℝ≥0}
      {ν} (F : ∀ b, Fibre (K := K b) e.range (S.sum (slots 𝔹.h j k)) D.𝒰 (M b).V (cond b r 1)),
      (∀ b, Rules w (ρ b) l L ε ((F b).IsOdd φ.hom) (σ b)) → (∀ b m, (M b).𝔹 m = 𝔹 ∧ ∀ y ∈ insert ((M b).y m) (D.κ m).unit, (IsPole S y ∧ IsPole B.T y) ∧ Φ.Divides y) →
      0 < r → IsMeasure 𝔹 (good k) w ε ν → Round splits J' (B.sum cv) F ρ 𝔹 (good k) w ε l ((φ.sum cv).part splits J') u L' ν → ∀ s,
      letI v (b s) := σ b s ((F b).parts splits J' (home 𝔹.h j k (B.up J Y))) ((F b).parts splits J' (home 𝔹.h j k (B.up J X)))
      |v true s + r * (u * v false (-s) + ν s (home 𝔹.h j k Y) (home 𝔹.h j k X))| ≤ δ * (8 * r) := by
  obtain ⟨k, defect⟩ := yields ((L' + (1 + u) * (2 * L + 1)) / 8)
  refine ⟨k, fun {D K} _ _ M ρ σ r ν F rules axes r0 other round s => ?_⟩
  have cv (i) : Cvx (slots 𝔹.h j k i).1 := (convex P).Convex.nsmul_mem am.nef i.1.1
  have back {Z} (h : φ.IsFixed J (B.up J Z)) (b) : (F b).parts splits (J.sum cv) (home 𝔹.h j k (B.up J Z)) =
      (F b).parts splits (J.sum cv) ((φ.sum cv).part splits (J.sum cv) ((B.sum cv).up (J.sum cv) (home 𝔹.h j k Z))) :=
    funext fun _ => (Fresh.IsFixed.special splits (Chart.IsFull.sum full cv) (Fresh.IsFixed.home h cv) ..).symm.trans <| congrArg _ <| by
      have (a : Deg H) (p : Cvx a.1) : (J.sum cv).proj splits ((B.sum cv).up (J.sum cv) (home 𝔹.h j k Z)) p = (J.sum cv).proj splits (home 𝔹.h j k (B.up J Z)) p :=
        congrArg (fun U => (splits (.map ((J.sum cv).ι p) U)).choose) (B.row_up_groundPart cv p)
      simp only [Fresh.part, this]
  beta_reduce; rw [back fixX true, back fixX false, back fixY true, back fixY false]
  replace full : (J.sum cv).IsFull := Chart.IsFull.sum full cv
  change ∀ b, Rules w (ρ b) l L ε ((F b).IsOdd (φ.sum cv).hom) (σ b) at rules
  change ∀ x ∈ e.range, (φ.sum cv).e x ∈ e.range at keeps
  have pole (b m y i) : (IsPole (S.sum (slots 𝔹.h j k)) y ∧ IsPole (B.sum cv).T y) ∧ Φ.Divides y := ((axes b m).2 y i).imp_left (.imp (·.sum cv) (·.sum cv))
  clear back; generalize J.sum cv = J', φ.sum cv = ψ, B.sum cv = B' at full rules keeps pole round
  let o (Z) := ψ.part splits J' (B'.up J' Z)
  let p (b Z) : (M b).Parts := (F b).parts splits J' (o Z)
  have tame (Z) : J'.IsTame splits e.range (o Z) := ψ.isTame splits full keeps (B'.isTame splits full)
  have steady (b) {Z} (z : good k Z) : (M b).Steady (p b Z) := (F b).steady_odd splits J' B' ψ (above.twists _) (inv.twists _) (pole b) (shuts z)
  have mono (b) {X Y} (l : X ≤ Y) : p b X ≤ p b Y := fun _ => J'.special_mono splits _ _ (ψ.mono splits J' (B'.I.special_mono _ _ _ l))
  have odd (b Z) : (F b).IsOdd ψ.hom (p b Z) := fun c => ⟨_, (J'.proj_spec splits (B'.up J' Z) c).1, fun _ => ψ.row_special splits full _ _ c⟩
  have ray (t : ℕ) : Cvx (t • 𝔹.h).1 := (convex P).Convex.nsmul_mem am.nef t
  have len (b Y X t) := (F b).tendsto_real splits J' (o Y) (o X) ⟨tame Y, tame X⟩ (ray t)
  simp only [o, fun Y X t => ψ.gap_eq (Y := Y) (X := X) splits full (ray t), fun Y X t => (B'.same (Y := Y) (X := X) full).1 (ray t)] at len
  have pos (b) : (0 : ℝ) < (cond b r 1 : ℝ≥0) := by cases b; exacts [one_pos, r0]
  have eight : (0 : ℝ) < 8 * r := mul_pos (by simp) r0
  have sub : Icc 1 w ⊆ Icc 1 (N + w + 1) := Icc_subset_Icc_right (by omega)
  obtain ⟨Δ, eq⟩ : ∃ Δ : ℤˣ → _ → _ → ℝ, ∀ s Y X, Δ s Y X = (σ true s (p true Y) (p true X) + r * (u * σ false (-s) (p false Y) (p false X) + ν s Y X)) / (8 * r) := ⟨_, fun _ _ _ => rfl⟩
  suffices key : ∀ ⦃X Y η m⦄, good k X → good k Y → X ≤ Y → 0 < η → 0 ≤ m → IsSlim 𝔹 (N + w + 1) ε Y X η m →
      |Δ 1 Y X + Δ (-1) Y X| ≤ η + m ∧ ∀ s, Δ s Y X ≤ (L' + (1 + u) * (2 * L + 1)) / 8 * η + m by
    suffices IsMeasure 𝔹 (good k) (N + w + 1) ε Δ by
      have := defect this (fun _ _ _ _ a b c x y z => (key a b c x y z).2) s
      rwa [eq, abs_div, abs_of_pos eight, div_le_iff₀ eight] at this
    refine ⟨fun s X Y Z a c e x y => ?_, fun _ X x => by simp [eq, (rules _).zero, other.zero _ x], fun s X Y X' Y' η a c a' c' le le' x y η0 small => ?_,
      fun a b c x y z => (key a b c x y z).1⟩
    · have k (b s) := (rules b).add s (steady b a) (steady b c) (steady b e) (mono b x) (mono b y)
      rw [eq, eq, eq, ← add_div]; grw [k true, k false, other.add _ a c e x y]; exact le_of_eq (by ring)
    have k (b s) : |σ b s (p b Y) (p b X) - σ b s (p b Y') (p b X')| ≤ (cond b r 1 : ℝ≥0) * η := le_of_forall_gt_imp_ge_of_dense fun e lt =>
      (rules b).near s (steady b a) (steady b c) (steady b a') (steady b c') (mono b x) (mono b y) <| (eventually_all_finset _).2 fun t i => by
        simpa only [(axes b _).1] using! (((len b Y X t).add (len b Y' X' t)).sub ((len b Y X' t).const_mul 2)).eventually_le_const
          (lt.trans_le' (le_of_eq_of_le (by beta_reduce; ring) (mul_le_mul_of_nonneg_left (small t (sub i)) (pos b).le)))
    rw [eq, eq, ← sub_div, abs_div, abs_of_pos eight, div_le_iff₀ eight, add_sub_add_comm, ← mul_sub, add_sub_add_comm, ← mul_sub]
    grw [abs_add_le, abs_mul, abs_add_le, abs_mul, k, k, other.near s a c a' c' le le' x y η0 (small · <| sub ·), abs_of_nonneg u0, u1]
    simp; linarith [mul_nonneg r.coe_nonneg η0]
  intro X Y η m a c le η0 m0 small
  have flaw (b) := (eventually_all_finset (Icc 1 (N + w + 1))).2 fun t i =>
    Fibre.koszul_odd splits J' B' ψ (F b) full keeps cen am.nef (mem_Icc.1 i).1 (mul_pos (pos b) η0) (small t i).1.1
  have e0 (b) := mul_pos two_pos (mul_pos (pos b) η0)
  have flawed (b) : (M b).KoszulHomologyLE (p b Y) (p b X) (2 * ((cond b r 1 : ℝ≥0) * η)) := (flaw b).mono fun m k t i => by rw [(axes b m).1]; exact k t (Icc_subset_Icc_right (by omega) i)
  have k (b) := (rules b).close (m := (cond b r 1 : ℝ≥0) * (m + η)) (odd b X) (odd b Y) (steady b a) (steady b c) (mono b le) (e0 b) <| (eventually_all_finset _).2 fun t i => by
    simpa only [(axes b _).1] using! ((flaw b).mono fun _ k => k t (sub i)).and (((len b Y X t).const_mul ε).eventually_le_const
      ((mul_left_comm ..).trans_lt (mul_lt_mul_of_pos_left (lt_add_of_le_of_pos (small t (sub i)).1.2 η0) (pos b))))
  have slim : IsSlim 𝔹 w ε Y X η m := (small · <| sub ·)
  replace round := round a c le η0 m0 slim fun b => ⟨steady b a, steady b c, e0 b, flawed b⟩
  obtain ⟨⟨x, first⟩, y, second⟩ := And.intro (k true) (k false)
  simp only [Bool.cond_true, Bool.cond_false, NNReal.coe_one, one_mul] at x y first second
  refine ⟨?_, fun s => ?_⟩
  · rw [eq, eq, ← add_div, abs_div, abs_of_pos eight, div_le_iff₀ eight, add_add_add_comm, ← mul_add, add_add_add_comm (u * _), ← mul_add, neg_neg, add_comm (σ false (-1) _ _)]
    grw [abs_add_le, abs_mul, x, abs_add_le, abs_mul, y, other.close a c le η0 m0 slim, NNReal.abs_eq, abs_of_nonneg u0, u1]
    linarith only [mul_nonneg r.coe_nonneg m0, mul_pos eight η0]
  rw [eq, div_le_iff₀ eight]
  linarith! only [first s, mul_le_mul_of_nonneg_left (second (-s)) (mul_nonneg r.coe_nonneg u0), round s, mul_nonneg r.coe_nonneg m0,
    mul_le_mul_of_nonneg_left u1 (mul_nonneg r.coe_nonneg m0)]

end FormsAsCovers.Summit.Prime.Strong
