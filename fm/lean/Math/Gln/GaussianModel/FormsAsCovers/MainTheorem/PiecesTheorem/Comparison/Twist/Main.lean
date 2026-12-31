import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Twist.Values
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.RoundScale
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand RamanujanBound Ram Generic Filter Topology Finset
open Grand.Limit (Divisors)
open scoped NNReal ENNReal

local notation "Cvx" => Grand.Limit.IsConvex
variable {P K₀ : Type} [OpField K₀] {𝓡 : Subring K₀} (splits : Splits 𝓡) [Divisors P] {d N k : ℕ} [NeZero d] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex}
  {D : Scale ℕ (𝕐.all.rich H)} {n : Deg H → ℕ} {S : Acts 𝓡 𝕐 n} {V : GrMod (𝕐.all.deg H) (ModuleCat.{0} K₀ᵐᵒᵖ)} (J : Chart S 𝓡.subtype V) {η : ℝ}

structure Trails (𝓣 : Subring K₀) (𝔹 : Axes (𝕐.all.deg H) d) (k top : ℕ) (X Z : Generic.Part V) (η : ℝ) : Prop where
  tame : J.IsTame splits 𝓣 X ∧ J.IsTame splits 𝓣 Z
  flaw : ∀ t ∈ Icc 1 top, koszul 𝔹 (X.mod ⊥) (t • 𝔹.h) ≤ .ofReal η
  late : ∀ t ∈ Ioc k top, letI a := t • 𝔹.h; koszul 𝔹 (Z.mod ⊥) a ≤ .ofReal η ∧ Rk (X.row a) (Z.row a) ≤ .ofReal η ∧ Rk (Z.row a) (X.row a) ≤ .ofReal η

variable {𝔹 : Axes (𝕐.all.deg H) d}

omit [NeZero d] in
theorem Chart.proj_nil {a : Deg H} (p : Cvx a.1) : J.proj splits ⊥ p = 0 :=
  (Matrix.one_mul _).symm.trans ((J.mul_proj splits p).2 fun v (e : v = 0) => by rw [e, map_zero, Matrix.mulVec_zero])

theorem koszul_nil {K : Type} [OpField K] {W : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (Z : Generic.Part W) {O : Generic.Part W} (nil : ∀ a : Deg H, Cvx a.1 → O.row a = ⊥)
    (nef : Cvx 𝔹.h.1) {a} (p : Cvx (a - 𝔹.h).1) : koszul 𝔹 (Z.mod O) a = koszul 𝔹 (Z.mod ⊥) a := by
  let f : Z.mod ⊥ ⟶ Z.mod O := Generic.Part.hom le_rfl fun _ => bot_le
  have null {c : Deg H} (q : Cvx c.1) : Summit.Strong.Defect.IsNull f c := by
    refine ⟨Rk.eq_zero ?_, Rk.eq_zero ?_⟩ <;> rintro ⟨_, v, m, rfl⟩ e
    exacts [Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 ((nil _ q).le ((Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val e)))), ⟨⟨_, v, m, rfl⟩, rfl⟩]
  refine (Summit.Strong.Defect.koszul_eq f fun j l => null ?_).symm
  obtain ⟨i, rfl⟩ := Int.le.dest l
  rw [show a + (-1 + i : ℤ) • 𝔹.h = a - 𝔹.h + i • 𝔹.h by module]; exact p.add ((convex P).Convex.nsmul_mem nef i)

set_option maxHeartbeats 800000 in
theorem Fibre.trails {K : ℕ → Type} [∀ m, OpField (K m)] [∀ m, Algebra ℚ (K m)] {M : Generic.Weak N D.𝒰 fun m => D.stage (K m)ᵐᵒᵖ m} {𝓣 r} (F : Fibre (K := K) 𝓣 S D.𝒰 M.V r)
    (one : r = 1) (plain : ∀ m, (F.ρ m).bot = ⊥) (same : ∀ m, M.𝔹 m = 𝔹) {X Z} (h : Trails splits J 𝓣 𝔹 k (k + d + N) X Z η) (pos : 0 < η)
    (x : M.Steady (F.parts splits J X)) (z : M.Steady (F.parts splits J Z)) : M.Trails k (F.parts splits J X) (F.parts splits J Z) (2 * η) := by
  subst one
  have nef : Cvx 𝔹.h.1 := same 0 ▸ M.nef 0
  have bot : J.IsTame splits 𝓣 ⊥ := fun _ p => ⟨0, by rw [J.proj_nil, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)]; exact ⟨mul_zero _, mul_zero _⟩⟩
  have flaw {Y t} (tame : J.IsTame splits 𝓣 Y) (p : 1 ≤ t) (l : koszul 𝔹 (Y.mod ⊥) (t • 𝔹.h) ≤ .ofReal η) :
      ∀ᶠ m in D.𝒰, koszul (M.𝔹 m) ((F.parts splits J Y m).mod ⊥) (t • (M.𝔹 m).h) ≤ .ofReal (2 * η) :=
    (F.eventually_koszul splits J ⟨tame, bot⟩ nef (δ := 2 * η) p pos.le (by simp; linarith) l).mono fun m l => by
      rw [same]
      refine (koszul_nil _ (O := F.parts splits J ⊥ m) (fun a p => eq_bot_iff.2 fun v mem => (F.I m).inj p ?_) nef
        (by simpa only [one_nsmul] using! Robustness.Ranks.nef_sub (A := 𝕐.all.rich H) (h := 𝔹.h) nef p)).ge.trans l
      rw [Fibre.parts, J.row_special splits _ _ p, J.proj_nil] at mem
      simpa [plain, power] using mem.2
  have gaps {Y Y' t} (tame : J.IsTame splits 𝓣 Y ∧ J.IsTame splits 𝓣 Y') (l : Rk (Y.row ((t : ℕ) • 𝔹.h)) (Y'.row _) ≤ .ofReal η) :
      ∀ᶠ m in D.𝒰, gap (l := D.stage (K m)ᵐᵒᵖ m) (F.parts splits J Y m) (F.parts splits J Y' m) (t • (M.𝔹 m).h) ≤ 2 * η := by
    simp only [same]
    refine (F.tendsto_real splits J Y Y' tame (a := t • 𝔹.h) ((convex P).Convex.nsmul_mem nef t)).eventually_le_const ?_
    rw [NNReal.coe_one, one_mul, gauge_eq]; exact (ENNReal.toReal_le_of_le_ofReal pos.le l).trans_lt (by linarith)
  exact ⟨⟨x, z⟩, (eventually_all_finset _).2 fun t m => flaw h.tame.1 (mem_Icc.1 m).1 (h.flaw t (Icc_subset_Icc_right le_add_self m)), (eventually_all_finset _).2 fun t m =>
    have l := h.late t m; (flaw h.tame.2 (Nat.one_le_of_lt (mem_Ioc.1 m).1) l.1).and ((gaps h.tame l.2.1).and (gaps h.tame.symm l.2.2))⟩

variable (d N k) in
def roundCostBracketConst (C L : ℝ) : ℝ := 4 * C * (2 * twistCostConstant d k N + 6 * reach d ^ 2 * N + (∑ j, |twistWeights d k j|) * (L * N))

variable {K₁ : Type} [OpField K₁] {K : Bool → ℕ → Type} [∀ b m, OpField (K b m)] [∀ b m, Algebra ℚ (K b m)] {M : ∀ b, Generic.Weak N D.𝒰 fun m => D.stage (K b m)ᵐᵒᵖ m}
  {W : GrMod (𝕐.all.deg H) (ModuleCat.{0} K₁ᵐᵒᵖ)} {e : K₁ →+* K₀} (B : Base S W e) (F : ∀ b, Fibre (K := K b) e.range S D.𝒰 (M b).V (cond b 1 1)) (ρ : ∀ b, (M b).FiniteModuleReading (reach d))

set_option maxHeartbeats 1600000 in
theorem round_of_twists [HasStandard (𝕐.all.axes H)] (long : IsLong d k N) (poly : D.IsPoly) (plain : ∀ b m, ((F b).ρ m).bot = ⊥) (same : ∀ b m, (M b).𝔹 m = 𝔹) {good}
    {o : Generic.Part V → Generic.Part V} {w : ℕ}
    {ε l C L : ℝ} (mono : Monotone o) (l0 : 0 ≤ l) (one : 1 ≤ C) (h : ∀ ⦃X η⦄, good X → 0 < η → (∀ t ∈ Icc 1 w, koszul 𝔹 (Generic.Part.mod X ⊥) (t • 𝔹.h) ≤ .ofReal η) →
      ∃ Z, Trails splits J e.range 𝔹 k (k + d + N) (o (B.up J X)) Z (C * η) ∧ (∀ b, (M b).Steady ((F b).parts splits J Z)) ∧ ∀ j ∈ Icc k (k + d), ∀ δ ≥ C * η, ∀ x : Bool → ℕ → ℝ,
        (∀ b, D.HasValues (R := fun m => (K b m)ᵐᵒᵖ) δ (fun m => (((F b).parts splits J Z m).mod ⊥).twist (j • 𝔹.h)) (x b)) → ∀ᶠ m in D.𝒰, |x true m - x false m| ≤ L * δ) :
    Round splits J B F ρ 𝔹 good w ε l o 1 (l * roundCostBracketConst d N k C L) 0 := fun X Y η m gx gy le η0 m0 slim reg s => by
  have p : 0 < C * η := by positivity
  have pos : 0 < 2 * (C * η) := by positivity
  have each {X} (g : good X) (k' : ∀ t ∈ Icc 1 w, koszul 𝔹 (X.mod ⊥) (t • 𝔹.h) ≤ .ofReal η) (steady : ∀ b, (M b).Steady ((F b).parts splits J (o (B.up J X)))) :
      ∃ (Z : _) (x : Bool → Fin (d + 1) → ℕ → ℝ), (∀ b, (M b).Trails k ((F b).parts splits J (o (B.up J X))) ((F b).parts splits J Z) (2 * (C * η))) ∧
        (∀ b j, D.HasValues (R := fun m => (K b m)ᵐᵒᵖ) (N * (2 * (C * η))) ((M b).polarisationTwist (R := fun m => (K b m)ᵐᵒᵖ) ((F b).parts splits J Z) (k + j.1)) (x b j)) ∧
        ∀ᶠ m in D.𝒰, |∑ j, twistWeights d k j * (x true j m - x false j m)| ≤ (∑ j, |twistWeights d k j|) * (L * (N * (2 * (C * η)))) := by
    obtain ⟨Z, trails, z, agree⟩ := h g η0 k'
    replace trails (b) := (F b).trails splits J (by cases b <;> rfl) (plain b) (same b) trails p (steady b) (z b)
    choose x values using fun b => (trails b).exists_values (R := fun m => (K b m)ᵐᵒᵖ) long pos
    have N1 : (1 : ℝ) ≤ N := mod_cast (reach_pos d).trans_le long.le
    refine ⟨Z, x, trails, values, (eventually_all.2 fun j : Fin (d + 1) => agree (k + j) (by have := j.2; simp; omega) (N * (2 * (C * η))) (by nlinarith) (x · j)
      fun b => (congrArg (fun U => D.HasValues (R := fun m => (K b m)ᵐᵒᵖ) (N * (2 * (C * η))) U (x b j)) (funext fun m =>
        congrArg (fun 𝔹 : Axes (𝕐.all.deg H) d => (((F b).parts splits J Z m).mod ⊥).twist ((k + j) • 𝔹.h)) (same b m))).mp (values b j)).mono fun m l => ?_⟩
    rw [sum_mul]; exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (l j) (abs_nonneg _)))
  obtain ⟨Z, x, a, low, u⟩ := each gx (slim · · |>.2.2) (reg · |>.1)
  obtain ⟨Z', y, a', high, v⟩ := each gy (slim · · |>.2.1) (reg · |>.2.1)
  have near (b) := (a b).bracket_mod (R := fun m => (K b m)ᵐᵒᵖ) long pos (a' b) poly (fun _ => J.special_mono splits _ _ (mono (B.I.special_mono _ _ _ le)))
    (Eventually.mono (reg b).2.2.2 fun _ l n m => (l n m).trans (ENNReal.ofReal_le_ofReal (by simp; nlinarith))) (low b) (high b) (ρ b)
  obtain ⟨i, u, v, p, q⟩ := (u.and (v.and ((near true s).and (near false (-s))))).exists
  simp only [NNReal.coe_one, one_mul, Pi.zero_apply, add_zero, mul_assoc]
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ l0) m0
  simp only [mul_sub, sum_sub_distrib, abs_le, Units.val_neg, Int.cast_neg] at u v p q
  rw [roundCostBracketConst]
  obtain e | e : ((s : ℤ) : ℝ) = 1 ∨ ((s : ℤ) : ℝ) = -1 := by obtain rfl | rfl := Int.units_eq_one_or s <;> simp
  all_goals rw [e] at p q; linarith only [u.1, u.2, v.1, v.2, p.2, q.2]

end FormsAsCovers.Summit.Prime.Strong
