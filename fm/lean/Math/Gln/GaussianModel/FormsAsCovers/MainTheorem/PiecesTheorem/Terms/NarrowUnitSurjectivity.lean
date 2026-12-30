import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.DeepBoxModulus
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.UnequalLegDegrees
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.BoundedDegreeGeneration

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Matrix NearSectionPair
open Grand.Limit (Divisors)

local notation "Cv" => Grand.Limit.IsConvex

variable {P F ρ ι : Type} [Divisors P] [OpField F] [Fintype ρ] [DecidableEq ρ] {d p q : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {B : Ground} {A : B.Tame tripleUltrafilter} {ε t : ℝ}

section
open Generic (IsPencil Reach HasModulus)
variable {M : Y.Mod H} {u v a : Deg H} {C : ℝ} {ω : ℝ → ℝ} [NeZero d]

theorem reach_box (h : Generic.IsPencil Y u) (k : Generic.IsPencil Y v) (reg : IsRegular M) (c : Cv (a - (u + v)).1) (m n : ℕ) : Generic.Reach a (a + (m • u + n • v)) M ((n + 1) * (m + 1)) :=
  add_assoc a _ _ ▸ (h.reach reg (Near.Second.convex_of c k.1 zero_le_one (by module)) m).trans (k.reach reg (Near.Second.convex_of c h.1 m.cast_add_one_pos.le (by module)) n)

theorem vol_add_smul_le_mul (eff : 0 ≤ (u + v).1) (flat : Generic.IsPencil Y.flat u ∧ Generic.IsPencil Y.flat v) (c : Cv a.1) (m n : ℕ) :
    X.vol ↑(a + (m • u + n • v)) ≤ (n + 1) * (m + 1) * X.vol ↑(a + (u + v)) := by
  have w : Cv (u + v).1 := flat.1.1.add flat.2.1
  have k : Cv (m • u + n • v).1 := Divisors.add_mem ((convex P).Convex.nsmul_mem flat.1.1 m) ((convex P).Convex.nsmul_mem flat.2.1 n)
  obtain ⟨O, size⟩ : ∃ O : Y.flat.Sheaf H, ∀ a : Deg H, Cv a.1 → dim O.M a = X.vol a := ⟨Free.sheaf Y one_pos H, fun _ c => (Free.dim_module c).trans (one_mul _)⟩
  have l := (reach_box (a := a + (u + v)) flat.1 flat.2 O.regular (by simpa using c) m n).dim_le (O.finite _)
  rw [size _ ((c.add w).add k), size _ (c.add w)] at l
  exact (Free.vol_mono X (c.add k) ((c.add w).add k) (add_le_add (le_add_of_nonneg_right eff) le_rfl : a.1 + (m • u + n • v).1 ≤ _)).trans (l.trans_eq (by simp))

omit [NeZero d] in
set_option maxHeartbeats 1200000 in
theorem rank_range_unit_le_at_twist (d : ℕ) [NeZero d] (V : ℝ) (C0 : 0 ≤ C) (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (pos : 0 < ε) : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ t > (0 : ℝ),
    ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {u v a Q : Deg H} {U : ℝ} (E : Y.Sheaf H), 0 < U → Generic.IsPencil Y u → Generic.IsPencil Y v →
      Generic.IsPencil Y.flat u ∧ Generic.IsPencil Y.flat v → X.IsBig Q → 0 ≤ u.1 ∧ 0 ≤ v.1 →
      Cv (C • Q - (u + v)).1 → Cv (a - (u + v)).1 → dim E.M a ≤ V * U → HasModulus E.M Q a (ω · * U) → ∀ θ ∈ Set.Ioo 0 t, ∀ n k n' k' : ℕ, k ≤ t * n → k' ≤ t * n' → ∀ b c, b = a + δ • Q + (n • u + n' • v) →
        c = b + θ • Q + (k • u + k' • v) → ∀ s ∈ Y.all.sec ↑(c - b), IsUnit s → Rk ⊤ (mul E.M b c s).hom.range ≤ .ofReal (ε * U * ((n' + 1) * (n + 1))) := by
  obtain ⟨η, η0, tiny⟩ := exists_pos_mul_lt (show 0 < ε / 16 by positivity) (V + ε / 16)
  obtain ⟨D, (p : 0 < D), fine⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((lim.eventually_le_const (show 0 < ε / 16 by positivity)).and (Ioc_mem_nhdsGT one_pos))
  filter_upwards [Ioo_mem_nhdsGT (half_pos p)] with δ ⟨δ0, lt⟩
  obtain ⟨l, ⟨l0, l1⟩, small⟩ := (Eventually.and (Ioo_mem_nhdsGT one_pos) (nhdsWithin_le_nhds ((show ContinuousAt (fun l : ℝ => ((1 + l) ^ d - 1) * (1 + C / δ) ^ d) 0 by
    fun_prop).eventually_le_const (u := η * η) (by simp only [add_zero, one_pow, sub_self, zero_mul]; positivity)))).exists
  refine ⟨min l (l * δ), by positivity, fun {P} _ X Y H u v a Q U E U0 hu hv flat big eff dom c size near θ ⟨θ0, low⟩ n k n' k' few few' b e eb ec s mem unit => ?_⟩
  have w : Cv (u + v).1 := hu.1.add hv.1
  have cv {x : ℝ} (p : 0 < x) (n n' : ℕ) : Cv (x • Q + (n • u + n' • v)).1 := (big.smul p).1.add 
    (Divisors.add_mem ((convex P).Convex.nsmul_mem hu.1 n) ((convex P).Convex.nsmul_mem hv.1 n'))
  have m0 := dim_nonneg (M := E.M) (a := a)
  have vol : 0 < X.vol (δ • Q).1 := (big.smul δ0).3
  replace tiny : (dim E.M a + ε * U / 16) * η < ε * U / 16 := by grw [size]; linarith only [mul_lt_mul_of_pos_right tiny U0]
  replace fine {x} (m : x ∈ Set.Ioo 0 D) : ω x * U ≤ ε * U / 16 ∧ x ∈ Set.Ioc 0 1 := (fine m).imp_left fun l => by linarith only [mul_le_mul_of_nonneg_right l U0.le]
  replace pos := mul_pos pos U0
  generalize ε * U = ε at pos tiny fine ⊢
  replace small : ((1 + l) ^ d - 1) * X.vol ↑(δ • Q + (u + v)) ≤ η * (X.vol (δ • Q).1 * η) := by
    have : X.vol ↑(δ • Q + (u + v)) ≤ (1 + C / δ) ^ d * X.vol (δ • Q).1 := by
      rw [← Free.vol_smul X (D := (δ • Q).1) (big.smul δ0).1 (by positivity)]
      exact Effective.vol_le (.of_convex (Eq.subst (motive := Cv) (by push_cast; match_scalars <;> field_simp <;> ring) dom)) ((big.smul δ0).1.add w) (Divisors.smul_mem (by positivity) (big.smul δ0).1)
    linarith only [mul_le_mul_of_nonneg_left this (sub_nonneg.2 (one_le_pow₀ (n := d) (le_add_of_nonneg_right l0.le))), mul_le_mul_of_nonneg_right small vol.le]
  replace low : θ ≤ l * δ := low.le.trans (min_le_right ..)
  replace few : k ≤ l * n := by grw [few, min_le_left]
  replace few' : k' ≤ l * n' := by grw [few', min_le_left]
  have y0 := add_pos δ0 θ0
  obtain rfl : e = a + ((δ + θ) • Q + ((n + k) • u + (n' + k') • v)) := by rw [ec, eb]; module
  obtain rfl := eb.trans (add_assoc ..)
  have thin := have k : ω (δ + θ) * U ≤ ε / 16 ∧ δ + θ ∈ Set.Ioc 0 1 := @fine (δ + θ) ⟨y0, by nlinarith only [lt, low, l1, δ0]⟩; (near _ k.2).imp (·.trans k.1) (·.mono k.1)
  refine ((add_assoc a _ _ ▸ reach_box (a := a + (δ + θ) • Q) hu hv E.regular (add_sub_right_comm a .. ▸ c.add (big.smul y0).1) (n + k) (n' + k')).coker_le (k := η * ((n' + 1) * (n + 1)))
    (big.smul y0).1 (cv δ0 n n') (cv y0 _ _) (big.smul y0).3 η0 (by positivity) (by positivity) thin (by rwa [add_sub_add_left_eq_sub] at mem) unit ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · have le : X.vol ↑((δ + θ) • Q + ((n + k) • u + (n' + k') • v)) ≤ (1 + l) ^ d * X.vol ↑(δ • Q + (n • u + n' • v)) := by
      rw [← Free.vol_smul X (cv δ0 n n') (by positivity)]
      refine Free.vol_mono X (cv y0 _ _) (Divisors.smul_mem (by positivity) (cv δ0 n n')) fun p => ?_
      change (δ + θ) * Q.1 p + ((n + k) • u.1 p + (n' + k') • v.1 p) ≤ (1 + l) * (δ * Q.1 p + (n • u.1 p + n' • v.1 p))
      simp only [nsmul_eq_mul, Nat.cast_add]; linarith only [mul_le_mul_of_nonneg_right low (big.nonneg p), mul_le_mul_of_nonneg_right few (eff.1 p), mul_le_mul_of_nonneg_right few' (eff.2 p)]
    have := mul_le_mul_of_nonneg_left (vol_add_smul_le_mul (add_nonneg eff.1 eff.2) flat (a := δ • Q) (big.smul δ0).1 n n') (sub_nonneg.2 (one_le_pow₀ (n := d) (le_add_of_nonneg_right l0.le)))
    grw [le, ← show X.vol (δ • Q).1 ≤ X.vol ((δ + θ) • Q).1 from Free.vol_mono X (big.smul δ0).1 (big.smul y0).1 (smul_le_smul_of_nonneg_right (by linarith) big.nonneg)]
    linarith only [this, mul_le_mul_of_nonneg_right small (show (0 : ℝ) ≤ (n' + 1) * (n + 1) by positivity)]
  push_cast
  grw [show dim E.M (a + (δ + θ) • Q) ≤ dim E.M a + ε / 16 by linarith [(abs_le.1 thin.1).1], show (n + k + 1 : ℝ) ≤ 2 * (n + 1) by grw [few, l1]; linarith,
    show (n' + k' + 1 : ℝ) ≤ 2 * (n' + 1) by grw [few', l1]; linarith,
    show dim E.M a * η ≤ ε / 16 by nlinarith]
  linarith only [mul_le_mul_of_nonneg_right tiny.le (show (0 : ℝ) ≤ (n' + 1) * (n + 1) by positivity), show 0 ≤ ε * ((n' + 1) * (n + 1)) by positivity]

end

variable (Y) in
structure AreLong (K : ℝ) (G u v : Deg H) : Prop where
  pencil : Generic.IsPencil Y u ∧ Generic.IsPencil Y v
  flat : Generic.IsPencil Y.flat u ∧ Generic.IsPencil Y.flat v
  twice (i : ℕ) : Ends.IsPencil Y (2 ^ i • u) ∧ Ends.IsPencil Y (2 ^ i • v)
  big : X.IsBig G
  le : Cv (K • G - (u + v)).1

section
variable [NeZero d] {𝔉 : Products.Lat.Frame ι X H} (W : Products.Lat.Stage 𝔉) {μ : ℝ} (pos : μ ∈ Set.Ioc 0 1) (K : ℝ)
include pos

theorem exists_oblique : ∃ S ∈ 𝔉.𝒰, ∀ ε > (0 : ℝ), ∃ t > (0 : ℝ), ∀ n ∈ S, ∀ {u v a : Deg H}, 0 ≤ u.1 ∧ 0 ≤ v.1 →
    AreLong (W.Y n) K (𝔉.deg 1 n) u v → Cv (a - (u + v) - (3 * μ) • 𝔉.deg 1 n).1 → Cv ((3 * K) • 𝔉.deg 1 n - a).1 →
    ∀ θ ∈ Set.Ioo 0 t, ∀ j k j' k' : ℕ, k ≤ t * j → k' ≤ t * j' → ∀ b c, b = a + (j • u + j' • v) → c = b + θ • μ • 𝔉.deg 1 n + (k • u + k' • v) → ∀ s ∈ (W.Y n).all.sec ↑(c - b), IsUnit s →
      Rk ⊤ (Over.mul (W.M n) b c s).hom.range ≤ .ofReal (ε * W.unit n * ((j' + 1) * (j + 1))) := by
  obtain ⟨⟨m, κ, κ0, loss⟩, V, -, size⟩ := And.intro (Ends.exists_modulus W pos (3 * K)) (exists_dim W (3 * K))
  refine ⟨_, loss.and size, fun ε ε0 => ?_⟩
  obtain ⟨δ, ⟨δ0, δ1⟩, t, t0, slim⟩ := (Eventually.and (Ioc_mem_nhdsGT one_pos) (rank_range_unit_le_at_twist (ω := (m * · ^ κ)) (C := |K| / μ) d V (div_nonneg (abs_nonneg _) pos.1.le)
    (((continuous_const.mul (Real.continuous_rpow_const κ0.le)).tendsto' 0 0 (by simp [κ0.ne'])).mono_left nhdsWithin_le_nhds) ε0)).exists
  refine ⟨t, t0, fun n ⟨loss, size⟩ u v a eff legs lo hi θ i j k j' k' few few' b c x y => ?_⟩
  have μ0 := pos.1
  have add {x y : Deg H} {t : ℝ} (c : Cv x.1) (p : 0 ≤ t) (e : y = x + t • 𝔉.deg 1 n) : Cv y.1 := Near.Second.convex_of c (𝔉.convex_deg 1 n) p e
  have low : Cv (a - (u + v) - (3 * μ) • 𝔉.deg 1 n + (u + v)).1 := lo.add (legs.pencil.1.1.add legs.pencil.2.1)
  have high : Cv ((3 * K) • 𝔉.deg 1 n - (a - δ • μ • 𝔉.deg 1 n)).1 := add hi (mul_pos δ0 μ0).le (by module)
  have fin a := ((W.isTame.plain n).isOver a).finite
  refine slim (a := a - δ • μ • 𝔉.deg 1 n) (Q := μ • 𝔉.deg 1 n) ⟨W.M n, W.isTame.plain n, W.isTame.regular n, (W.isTame.regular n).thick fin (W.isTame.thick n)⟩ (W.pos n)
    legs.pencil.1 legs.pencil.2 legs.flat (legs.big.smul μ0) eff (add legs.le (sub_nonneg.2 (le_abs_self K)) (by rw [smul_smul, div_mul_cancel₀ _ μ0.ne']; module))
    (add lo (t := (3 - δ) * μ) (by nlinarith) (by module)) (size _ (add low (t := (3 - δ) * μ) (by nlinarith) (by module)) high) (fun x i => ?_) θ i j k j' k' few few' b c (by rw [x]; abel) y
  have cv : Cv (x • μ • 𝔉.deg 1 n).1 := ((legs.big.smul μ0).smul i.1).1
  specialize loss x i _ (a - δ • μ • 𝔉.deg 1 n + x • μ • 𝔉.deg 1 n) (add low (t := (1 - δ) * μ) (by nlinarith) (by module)) high
  rw [add_sub_cancel_left, sub_self] at loss
  obtain ⟨z, mem, unit, -⟩ := Free.exists_scalar (Y := W.Y n) cv
  exact ⟨(Ends.abs_dim_le fin).trans (loss cv .zero z mem unit), fun s mem unit => le_of_loss ((W.isTame.plain n)) (loss cv .zero s mem unit)⟩

end

variable [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {M : Y.Mod H} {L : Flat fun _ => M} {a b : Deg H} {Ω : Type} [OpField Ω] {φ : F →ₒ Ω} {W : Plane S φ T.reserved}

theorem le_twice {K V : Type} [OpField K] {_ : AddCommGroup V} {_ : Module Kᵐᵒᵖ V} {A B Z : Submodule Kᵐᵒᵖ V} {c} (a : Rk A Z ≤ c) (b : Rk B Z ≤ c) 
    (h : ∀ y, ∃ x ∈ A, ∃ z ∈ B, x + z = y) : Rk ⊤ Z ≤ 2 * c :=
  (Rk.mono_left fun y _ => Submodule.mem_sup.2 (h y)).trans ((Rk_sup_le ..).trans ((add_le_add a b).trans (two_mul c).ge))

variable (T L a) in
def NearSectionPair.Spells : Prop := ∀ p > (0 : ℕ), ∀ q > (0 : ℕ), ∀ ε > 0, ∃ (r : ℕ) (e : Fin r → T.Letter M a), Rk ⊤ ((T.letters L a).image S.toTwin e (p, q)) < .ofReal ε

set_option maxHeartbeats 800000 in
theorem NearSectionPair.Ample.spells (h : T.Ample L a) (pencils : W.HasPencils) : T.Spells L a := fun p p0 q q0 ε ε0 => by
  obtain ⟨r, e, plain, small⟩ := (show T.Generates L a by simpa using h.generates le_rfl).exists_letters (ε := ε / (2 ^ p * 2 ^ q)) one_pos (by positivity)
  let c (v) := Rk ⊤ ((T.letters L a).image S.toTwin e v)
  have kept {u z} (k : W.Commutes .univ u z) (v) : ((T.letters L a).image S.toTwin e v).map (PermutationTwist.map S.γ (Free.act L (a + T.deg v) (a + T.deg (v + u)) (up T.ι z))) ≤
      (T.letters L a).image S.toTwin e (v + u) := by
    rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩
    have mem (g) : z • S.Θ (x g) ∈ S.O (v + u) := by simpa [add_comm] using k.poly.mem (S.Θ_mem (m g trivial))
    refine ⟨fun g => S.Θ (z • S.Θ (x g)), fun g _ => S.Θ_mem (mem g), ?_⟩
    rw [Letters.sum_apply, Letters.sum_apply]
    refine (Finset.sum_congr rfl fun g _ => ?_).trans (map_sum (PermutationTwist.map S.γ (Free.act L (a + T.deg v) (a + T.deg (v + u)) (up T.ι z))) ..).symm
    refine ((e g).val_ψ L (S.Θ_mem (mem g))).trans (.trans ?_ (congrArg (Free.act L (a + T.deg v) _ (up T.ι z)) ((e g).val_ψ L (m g trivial))).symm)
    obtain ⟨ξ, good, eq⟩ := plain g
    simp only [S.Θ_Θ (mem g), ← eq, π_plain]; exact T.π_act L good (T.poly_mem k.1 k.poly) le_rfl (S.Θ_mem (m g trivial)) (mem g)
  have step {u v w} (k : W.Pencil u) (le : u ≤ v) (eq : v + u = w) : c w ≤ 2 * c v := by
    obtain ⟨rfl, n, narrow, val⟩ := And.intro eq k.dvd
    have each {z} (k : W.Commutes .univ u z) := (Rk.anti_right (kept k v)).trans 
      (Rk.map_le (PermutationTwist.map S.γ (Free.act L (a + T.deg v) (a + T.deg (v + u)) (up T.ι z))) ⊤ _)
    refine le_twice (each (W.commutes_one k.commutes.1)) (each k.commutes) fun y => ?_
    have top := h.onto (b := a + T.deg (v + u)) k.divides k.commutes.1 le (by rw [map_add, add_assoc])
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨x', rfl⟩, sum⟩ := Submodule.mem_sup.1 (top.ge.trans (iSup_le (Fin.forall_fin_two.2 ⟨le_sup_left, le_sup_right⟩)) (Submodule.mem_top (R := Y.flat.Cᵐᵒᵖ) (M := L.mod.obj (a + T.deg (v + u))) (x := y)))
    simp only [Matrix.cons_val, Subring.coe_one, map_one, ← val] at sum
    refine ⟨_, ⟨(PermutationTwist.val S.γ).symm x, trivial, rfl⟩, _, ⟨(PermutationTwist.val S.γ).symm (Free.act L _ (a + T.deg v) n x'), trivial, rfl⟩, Eq.trans (α := L.mod.obj (a + T.deg (v + u))) ?_ sum⟩
    exact congrArg₂ (· + ·) (congrArg (Free.act L _ (a + T.deg (v + u)) · x) (map_one (up T.ι))) (Ends.wideMul_wideMul_apply L.wide (a := a + T.deg v) (b := a + T.deg v) (c := a + T.deg (v + u)) (s := n) (by rwa [sub_self])
      (by rw [map_add, add_sub_add_left_eq_sub, add_sub_cancel_left]; exact T.poly_mem k.commutes.1 k.commutes.poly) x')
  obtain ⟨x, y⟩ := pencils one_pos
  have all : c (p, q) ≤ 2 ^ p * 2 ^ q * c (1, 1) := by
    clear * - step x y p0 q0; clear_value c
    induction q, q0 using Nat.le_induction with
    | succ q l ih => grw [step (v := (p, q)) y (by simpa) (by simp), ih]; exact le_of_eq (by ring)
    | base => induction p, p0 using Nat.le_induction with
      | succ p l ih => grw [step (v := (p, (1 : ℕ))) x (by simpa) (by simp), ih]; exact le_of_eq (by ring)
      | base => simpa using le_mul_of_one_le_left' (a := c (1, 1)) (b := 2 * 2) (by norm_num)
  refine ⟨r, e, all.trans_lt (ENNReal.mul_lt_of_lt_div' ?_)⟩
  replace small : c ((1 : ℚ), (1 : ℚ)) < _ := small 1 le_rfl
  clear * - small; clear_value c
  rw [Rat.cast_one, area_diag zero_le_one, one_pow, _root_.mul_one, ENNReal.ofReal_div_of_pos (by positivity)] at small
  simpa using small

open Link in
theorem HasSmallSampleLoss.onto {N : Link A S.toTwin} {u δ} (h : HasSmallSampleLoss S.toTwin N.Φ u δ) (z : 0 < t) {k l m i j : ℕ} (le : l * δ < ε / 2 - t) (U : T.Frame L N.order a k) (V : T.Frame L N.order b l)
    (spells : T.Spells L a) (c : B.Cell tripleUltrafilter) (f : T.Maps M a b) (pos : 0 < i ∧ 0 < j) (low : i ≤ u.1 * (m + 1) ∧ j ≤ u.2 * (m + 1)) (box : ∀ x, ‖c.ρ m x‖ = B.rank tripleUltrafilter m x)
    (onto : Rk ⊤ (f.lim L (i, j)).range ≤ .ofReal (t / 2 * (i * j))) : Mx.rk V.P ≤ Mx.rk (N.on c m (NearSectionPair.mat U V f)) + ε := by
  let good (v) := ∀ z, S.IsSample v z → ∃ a : B.seqs (ℕ × ℕ × ℕ), N.Φ z = UltraPower.mk tripleUltrafilter a.1 ∧ ‖z‖ ≤ B.rank tripleUltrafilter m a + δ
  obtain ⟨i0, j0⟩ := pos
  have one : good ((1 : ℚ), (1 : ℚ)) := by
    simpa only [Nat.cast_one, Rat.cast_one] using! h m 1 1 one_pos one_pos ((Nat.cast_le.2 i0).trans low.1) ((Nat.cast_le.2 j0).trans low.2)
  have narrow {v} (h : good v) (q : Matrix (Fin l) (Fin l) (Up F)) (all : ∀ a b, S.IsSample v (q a b)) (large : l - t ≤ Mx.rk q) : l - ε / 2 ≤ Mx.rk (N.on c m q) := by
    obtain rfl | _ := eq_zero_or_neZero l
    · exact le_trans (by push_cast at le ⊢; linarith) (Mx.rk_nonneg _)
    obtain ⟨V, y, sq, x, s⟩ := N.exists_folded (.of fun i j => ⟨_, N.mem_ring.2 (N.sample (all i j)).1⟩)
    obtain ⟨a, eq, deep⟩ := h y (s _ all)
    replace large : l - t ≤ l * ‖y.1‖ := large.trans ((rk_folded N.ring.subtype sq x).trans (by simp)).le
    refine le_trans ?_ ((rk_folded (N.hom c m) sq x).trans (congrArg (_ * ‖·‖) ((congrArg (c.loc m) eq).trans (N.splits.loc_mk a)))).ge
    rw [Fintype.card_fin, box]
    linarith only [le, large, mul_le_mul_of_nonneg_left deep l.cast_nonneg]
  have ar : area (i, j) = i * j := by simp [area]
  have step {v} (h : good v) {α : Type} [Fintype α] {y : Matrix (Fin l) (Fin l) (Up F)} {z : Matrix (Fin l) α (Up F)} (a : N.Local y) (b : N.Local z) (f : S.Frac v t y z) :
      Mx.rk (N.on c m y) ≤ Mx.rk (N.on c m z) + ε / 2 := by
    obtain ⟨q, p, i, j, e, large⟩ := f
    have := Mx.rk_sylvester (N.on c m y) (N.on c m q)
    rw [← on_mul c m a fun _ _ => N.mem_ring.2 (N.sample (i ..)).1, e, on_mul c m b fun _ _ => N.mem_ring.2 (N.sample (j ..)).1, Fintype.card_fin] at this
    linarith [Mx.rk_mul_le_left (N.on c m z) (N.on c m p), narrow h q i (by simpa using large)]
  have const (c) : emb (Up Y.C) (Up F) c ∈ N.ring := N.mem_ring.2 (N.isLocal (N.order.const _))
  obtain ⟨⟨_, e, small⟩, _, e', -, -, first⟩ := And.intro (spells i i0 j j0 (t / 2 * (i * j)) (by positivity)) (V.narrow one_pos z)
  obtain ⟨w, -, u, C, int, -, -, eq⟩ := V.coords.exists_frame (k := l) (T.isRow L b) N.order e' (by simpa using Mx.rk_le_rows (mx V.G e'))
  have loc := (local_G V e').mul (y := w) fun i j => let ⟨_, _, e⟩ := C i j; e ▸ const _
  replace first := step one (y := V.one) (fun _ _ => const _) (local_G V _) first
  have second := step (h m i j i0 j0 low.1 low.2) loc (local_G V fun i => NearSectionPair.Letter.map (e i) f) <| V.coords.obeys.frac (T.isRow L b) (C · · |>.poly) e' <| by
    refine (NearSectionPair.Rk_map_le f e _).trans_lt ((ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top onto) onto small).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul, add_halves, ar]
  rw [← NearSectionPair.mat_mul_matrix U, on_mul c m (local_mat U V f) (local_G U e)] at second
  rw [← eq, on_mul c m loc fun _ _ => N.mem_ring.2 (N.isLocal (int ..)), rk_const] at first
  linarith [Mx.rk_mul_le_left (N.on c m (mx V.G e' * w)) (N.on c m u), Mx.rk_mul_le_left (N.on c m (NearSectionPair.mat U V f)) (N.on c m (mx U.G e))]

end FormsAsCovers.Summit.Prime.Yoneda
