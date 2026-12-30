import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.Poles.GenericPoints
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.Poles.InertDegree

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong.Cancel
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over
open Weak (ample isConvex_of_ample)
open Products.Lat (Divides)

local notation "I" => ℕ × ℕ × ℕ
local notation "Cvx" => Grand.Limit.IsConvex
local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {B : Ground} {P : Type} [Limit.Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {a f g o Z : Deg H} {𝓑 : ∀ n, Submodule ℚ (X.E n)}
  {ε : ℝ} {u F F' : P → ℝ} {G : ℕ → P → ℝ} {𝒰 : Submodule ℚ (P → ℝ)}

local notation "𝐡" => Tests.Space.polar H

theorem effective_nsmul (h : X.Effective F) : ∀ j : ℕ, X.Effective (j • F)
  | 0 => .of_nonneg (by simp)
  | j + 1 => succ_nsmul F j ▸ (effective_nsmul h j).add h

theorem HasNarrowDenominator.mono (k : HasNarrowDenominator X F G) (pos : 0 ≤ F) (t : ℝ) (le : F' ≤ t • F) : HasNarrowDenominator X F' G := fun δ δ0 => by
  obtain ⟨j, l⟩ := exists_nat_gt (t ⊔ 0)
  obtain ⟨l, j0⟩ := sup_lt_iff.1 l
  obtain ⟨i, n, eff⟩ := k _ (div_pos δ0 j0)
  refine ⟨i, j * n, (effective_nsmul eff j).mono fun p => ?_⟩
  have : F' p ≤ j * F p := (le p).trans (mul_le_mul_of_nonneg_right l.le (pos p))
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.posPart_apply, smul_eq_mul]; simp only [nsmul_eq_mul, posPart_def]
  grw [this, mul_sub, mul_max_of_nonneg _ _ j0.le, ← mul_assoc, mul_div_cancel₀ _ j0.ne', mul_sub, Nat.cast_mul, mul_assoc, mul_zero]

theorem HasNarrowDenominator.add (k : HasNarrowDenominator X F G) (l : HasNarrowDenominator X F' G) (mono : Monotone G) : HasNarrowDenominator X (F + F') G := fun δ pos => by
  obtain ⟨⟨i, m, x⟩, j, n, y⟩ := And.intro (k _ (half_pos pos)) (l _ (half_pos pos))
  refine ⟨i ⊔ j, m + n, (x.add y).mono ?_⟩
  rw [sub_add_sub_comm, ← add_smul, add_halves, add_nsmul, add_sub_add_comm]
  exact sub_le_sub_left (sup_le (by grw [← le_posPart, ← le_posPart, mono (le_max_left i j), mono (le_max_right i j)]) (add_nonneg (posPart_nonneg _) (posPart_nonneg _))) _

theorem fades_of_le {i n : ℕ} (le : F ≤ n • G i) : HasNarrowDenominator X F G := fun _ pos =>
  ⟨i, n, .of_nonneg (by rw [posPart_eq_zero.2 (sub_nonpos.2 le), sub_zero]; exact fun p => (mul_pos pos (Limit.majorant_pos p)).le)⟩

def IsMax (𝒰 : Set (P → ℝ)) (S : P → ℝ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (v : ι → P → ℝ), (∀ i, v i ∈ 𝒰) ∧ ∀ p, IsGreatest (.range (v · p)) (S p)

def HasFurther (𝓑 : ∀ n, Submodule ℚ (X.E n)) (𝒰 : Submodule ℚ (P → ℝ)) : Prop := ∀ u ∈ 𝒰, ∀ᶠ n in atTop, ∃ φ ∈ 𝓑 n, ∀ p, X.val n p φ = u p

theorem hasFurther_bot : HasFurther 𝓑 ⊥ := fun _ m => .of_forall fun _ => ⟨0, zero_mem _, by simp [(Submodule.mem_bot ℚ).1 m]⟩

theorem HasFurther.onBase (k : HasFurther 𝓑 𝒰) (large : ∃ δ > (0 : ℝ), δ • Limit.majorant ≤ H.1) (top : IsMax 𝒰 Z.1) (cv : Cvx Z.1) (pos : 0 ≤ Z.1) :
    Robustness.Link.Wide.OnBase 𝓑 Z := fun b b0 θ θ0 => by
  obtain ⟨⟨ι, _, v, mem, top⟩, ⟨δ, δ0, large⟩, m, size⟩ := And.intro top (And.intro large cv.exists_size)
  obtain ⟨n, each⟩ := (eventually_all.2 fun i => k _ (mem i)).exists
  choose φ mem val using each
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt (mul_pos θ0 δ0) m
  obtain ⟨q, low, high⟩ := exists_rat_btwn (lt_add_of_pos_right b η0)
  have _ : Nonempty ι := (top (Limit.Divisors.nonempty P).some).1.nonempty; have q0 := b0.trans low.le
  have e := (Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos (Fintype.card_pos (α := ι))).symm).symm
  refine ⟨n, _, fun j => q • φ (e j), (q : ℝ) • Z, ⟨fun _ => Submodule.smul_mem _ q (mem _), fun p => ?_, smul_nonneg q0 pos⟩, fun p => ?_⟩
  · simp only [Val.map_rat, val]
    exact ⟨(top p).1.elim fun i k => ⟨e.symm i, by simp [k]⟩, Set.forall_mem_range.2 fun _ => mul_le_mul_of_nonneg_left ((top p).2 ⟨_, rfl⟩) q0⟩
  have x : δ * Limit.majorant p ≤ H.1 p := large p
  dsimp; grw [← sub_mul, abs_mul, abs_of_pos (sub_pos.2 low), sub_le_iff_le_add'.2 high.le, show |Z.1 p| ≤ _ from size p, ← x]; nlinarith only [small, Limit.majorant_pos p]

def Cancels (X : Model P d) (𝒰 : Submodule ℚ (P → ℝ)) (G : ℕ → P → ℝ) (u : P → ℝ) (H : (convex P).Convex) (Z : P → ℝ) : Prop := ∀ n : ℕ, ∀ θ > (0 : ℝ), ∃ (U : P → ℝ) (f S : Deg H),
  Cvx (U + S.1 - n • Z) ∧ (IsMax 𝒰 S.1 ∧ Cvx S.1 ∧ 0 ≤ S.1) ∧ (ample H (θ • Tests.Space.polar H + f + (d + 1 : ℝ) • S) ∧ 0 ≤ f.1 ∧ (d + 1) • U ≤ θ • H.1 + f) ∧
    (∀ k : ℕ, f.1 ⊓ k • u⁺ ∈ Deg H) ∧ HasNarrowDenominator X (f.1 ⊓ u⁺) G ∧ HasNarrowDenominator X (U⁻ ⊓ u⁺) G

theorem Cancels.mono (k : Cancels X 𝒰 G u H F) (cv : Cvx F) {t : ℝ} (le : Cvx (t • F - F')) : Cancels X 𝒰 G u H F' := fun n θ pos =>
  (k ⌈n * t⌉₊ θ pos).imp fun _ => .imp fun _ => .imp fun _ => .imp_left fun k =>
    ((k.add (cv.const_mul (sub_nonneg.2 (Nat.le_ceil (n * t))))).add (le.const_mul n.cast_nonneg)).congr fun _ => by simp; ring

section
variable {R : Inner Y H A} (h : B.SplitsAt tripleUltrafilter) (c : B.Cell tripleUltrafilter) (m : ℕ)

set_option quotPrecheck false
local notation "𝐂" => R.bare h c m

include h in
theorem Opens.nsmul (k : Opens R g) : ∀ n : ℕ, Opens R (n • g)
  | 0 => by rw [zero_smul]; exact ⟨⟨.zero, le_rfl⟩, fun _ _ _ _ => by rw [add_zero]; exact ⟨le_rfl, le_rfl⟩⟩
  | n + 1 => by
    obtain ⟨⟨cv, pos⟩, first⟩ := k.nsmul n
    rw [succ_nsmul]
    refine ⟨⟨cv.add k.1.1, add_nonneg pos k.1.2⟩, fun c m a p => ?_⟩
    have q : Cvx (a + n • g).1 := p.add cv; have one := mem_step (Y.all.one pos) a; have two := mem_step (Y.all.one k.1.2) (a + n • g)
    have x := ((R.bare h c m).rk_mul (c := a + n • g + g) p q one (q.add k.1.1) two).2.2
    rw [one_mul] at x
    change Mx.rk (R.on c m _ _ 1) + Mx.rk (R.on c m _ _ 1) ≤ Mx.rk (R.on c m _ _ 1) + Mx.rk (R.on c m _ _ 1) at x
    rw [← add_assoc]; constructor <;> linarith only [x, (first c m p).1, (first c m p).2, (k.2 c m q).1, (k.2 c m q).2]

variable (R) in
structure IsBand (u : P → ℝ) : Prop where
  flat : Cvx u ∧ Cvx (-u)
  poles : ∃ g : Deg H, g.1 = u⁻ ∧ Opens R g
  zeros (c : B.Cell tripleUltrafilter) (m : ℕ) : ∃ (k : ℕ) (g : Deg H), 0 < k ∧ g.1 = k • u⁺ ∧ ∀ a : Deg H, Cvx a.1 → R.on c m a (a + g) 1 = 0

variable (k : IsLoose 𝓑 R G) (band : IsBand R u) (further : HasFurther 𝓑 𝒰) (cancels : Cancels X 𝒰 G u H Z) (cZ : Cvx Z.1)
include k band further cancels cZ

set_option maxHeartbeats 1600000 in
theorem exists_injective (n : ℕ) (p : Cvx a.1) (pos : 0 < ε) : ∃ (b : Deg H) (D s : _), (Cvx b.1 ∧ Cvx D) ∧ s ∈ Y.all.sec (D + n • Z.1) ∧ D + n • Z.1 ≤ (b - a).1 ∧
    (𝐂).dim a ≤ Mx.rk ((𝐂).act a b s) + ε := by
  obtain ⟨θ, θ0, x₁⟩ := (eventually_mem_nhdsWithin.and (k.thick h c m p (half_pos pos))).exists
  obtain ⟨⟨U, f, S, cU, ⟨own, cS, S0⟩, ⟨am, f0, le⟩, mem, above, below⟩, j, g, j0, eg, kills⟩ := And.intro (cancels n θ θ0) (band.zeros c m)
  have cS' : Cvx ((d + 1 : ℝ) • S).1 := cS.const_mul (by positivity)
  obtain ⟨o, t, eo, co, ⟨mt, least⟩, x₂⟩ : ∃ (o : Deg H) (t : Subring.center Y.Ring), o.1 = (d + 1 : ℝ) • S.1 + ((d + 2) * j) • u⁻ ∧ Cvx o.1 ∧
      (t.1 ∈ Y.all.sec o ∧ t.1 ∈ Y.all.sec ((d + 1 : ℝ) • S.1)) ∧
      ∀ {a : Deg H}, Cvx a.1 → (𝐂).dim (a + o) ≤ Mx.rk ((𝐂).act a (a + o) t) := by
    have on := (further.onBase k.large own cS S0).smul (d.cast_add_one_pos (α := ℝ)).le
    obtain ⟨⟨t, mt, first⟩, v, ev, loose⟩ := And.intro (k.lean.exists_bijective h c on cS') band.poles
    obtain ⟨⟨co, o0⟩, second⟩ := loose.nsmul h ((d + 2) * j)
    refine ⟨(d + 1 : ℝ) • S + ((d + 2) * j) • v, t, by rw [← ev]; rfl, cS'.add co, ⟨Y.sec_le (le_add_of_nonneg_right o0) mt, mt⟩, fun {a} p => ?_⟩
    have q : Cvx (a + (d + 1 : ℝ) • S).1 := p.add cS'
    have x := ((𝐂).rk_mul (c := a + (d + 1 : ℝ) • S + ((d + 2) * j) • v) p q (mem_step mt a) (q.add co) (mem_step (Y.all.one o0) _)).2.2
    have y : (𝐂).dim _ ≤ Mx.rk ((𝐂).act _ _ 1) := (second c m q).2
    rw [one_mul] at x; rw [← add_assoc]; linarith only [x, y, first m p, k.lean.dim_eq h c m on cS' p]
  have big := k.lean.big.smul θ0; have j1 : (1 : ℝ) ≤ j := mod_cast j0
  have poles : Cvx u⁻ := Limit.Divisors.sup_mem band.flat.2 Limit.IsConvex.zero
  have rest : Cvx (a + (o - (d + 1 : ℝ) • S - g)).1 := p.add <| ((poles.const_mul (c := (d + 1) * j) (by positivity)).add
    (band.flat.2.const_mul j.cast_nonneg)).congr fun x => by simp [eo, eg]; linear_combination (j : ℝ) * posPart_sub_negPart (u x)
  have x₃ := k.dim_le_rank_act_band h c m (a := θ • 𝐡 + (a + (o - g))) (f := f) (g := g) (w := ⟨_, mem j⟩)
    ((ample H).add ⟨θ, θ0, by rw [Over.lower, sub_self]; exact .zero⟩ ((rest.add cS').congr fun _ => by dsimp; ring)) (by convert (ample H).add am rest using 1; abel)
    f0 (eg ▸ ⟨nsmul_mem (S := (convex P).Convex) (Limit.Divisors.sup_mem band.flat.1 Limit.IsConvex.zero) j,
      nsmul_nonneg (posPart_nonneg u) j⟩) kills (by rw [eg]) fun t t0 => above.mono (le_inf f0 (posPart_nonneg u)) (t * j) fun x => by
        change t * min (f.1 x) (j • u⁺ x) ≤ t * j * min (f.1 x) (u⁺ x)
        rw [mul_assoc, mul_min_of_nonneg _ _ j.cast_nonneg, nsmul_eq_mul]; gcongr; exact le_mul_of_one_le_left (f0 x) j1
  rw [show θ • 𝐡 + (a + (o - g)) + g = a + θ • 𝐡 + o by abel] at x₃
  have more : Cvx (θ • 𝐡 + f + o).1 := ((isConvex_of_ample am).add (poles.const_mul ((d + 2) * j).cast_nonneg)).congr fun _ => by simp [eo]; ring
  have x₀ := k.dim_le h c m p more; have p₃ : Cvx (a + (θ • 𝐡 + f + o)).1 := p.add more
  rw [show a + (θ • 𝐡 + f + o) = a + θ • 𝐡 + o + f by abel] at x₀ p₃
  obtain ⟨e, s, ⟨ce, e0⟩, sec, broad, -, x₄, -⟩ := k.exists_broad h c m (below.mono (le_inf (negPart_nonneg U) (posPart_nonneg u)) ((d + 1) * j) le_rfl) p p₃ (half_pos pos)
  have p₁ : Cvx (a + θ • 𝐡).1 := p.add big.convex; have p₂ : Cvx (a + θ • 𝐡 + o).1 := p₁.add co; have p₄ : Cvx (a + θ • 𝐡 + o + f + e).1 := p₃.add ce
  have l₁ := mem_step (u := θ • 𝐡) (Y.all.one big.nonneg) a
  have l₂ : t.1 ∈ Y.all.sec ↑(a + θ • 𝐡 + o - a) := Y.sec_le (by rw [add_assoc, add_sub_cancel_left]; exact le_add_of_nonneg_left big.nonneg) mt
  have y₂ := ((𝐂).rk_mul p p₁ l₁ p₂ (mem_step mt _)).2.2; have y₃ := ((𝐂).rk_mul p p₂ l₂ p₃ (mem_step (Y.all.one f0) _)).2.2
  have y₄ := ((𝐂).rk_mul p p₃ (Y.sec_le (sub_le_sub_right (le_add_of_nonneg_right f0) _) l₂) p₄ (mem_step sec _)).2.2
  rw [mul_one] at y₂; rw [one_mul] at y₃; rw [Subring.mem_center_iff.1 t.2] at y₄
  specialize x₂ p₁
  obtain ⟨v, cv, cU, ev⟩ : ∃ v, Cvx v ∧ Cvx (U + v - n • Z.1) ∧ ∀ x, e.1 x = (d + 1) * (v x - S.1 x) := have cv := ce.const_mul (c := (d + 1)⁻¹) (by positivity)
    ⟨_, cv.add cS, (cU.add cv).congr fun _ => by dsimp; ring, fun _ => by rw [add_sub_cancel_right, mul_inv_cancel_left₀ (by positivity)]⟩
  have first : Cvx (U + v) := (cU.add (cZ.const_mul n.cast_nonneg)).congr (by simp); have second : Cvx ((j : ℝ) • -u + v) := (band.flat.2.const_mul j.cast_nonneg).add cv
  obtain ⟨x, mx, y, my, sum⟩ := exists_skoda first second (broad.mem (nsmul_mem (S := (convex P).Convex) (Limit.Divisors.sup_mem first second) _) (fun x => by
    have : -(j * min (U x)⁻ (u x)⁺) ≤ max (U x) (j * -u x) := by
      rw [mul_min_of_nonneg _ _ j.cast_nonneg, ← max_neg_neg, mul_neg]
      exact max_le_max (neg_le.1 ((neg_le_negPart _).trans (le_mul_of_one_le_left (negPart_nonneg _) j1))) (by gcongr; exact le_posPart _)
    simp only [← sup_add, ← Nat.cast_smul_eq_nsmul ℝ]; dsimp; rw [ev]; push_cast; linarith only [mul_le_mul_of_nonneg_left this (d.cast_add_one_pos (α := ℝ)).le]) least)
  rw [← sum] at y₄
  have most (x) : letI M := max (U x) (j * -u x); (d + 1) * M ≤ θ * H.1 x + f.1 x + (d + 1) * (j * (u x)⁻) ∧ d * M ≤ θ * H.1 x + f.1 x + (d + 1) * (j * (u x)⁻) := by
    have zero : 0 ≤ θ * H.1 x + f.1 x := add_nonneg (big.nonneg x) (f0 x)
    have key : (d + 1) * max (U x) (j * (u x)⁻) ≤ θ * H.1 x + f.1 x + (d + 1) * (j * (u x)⁻) := (mul_max_of_nonneg _ _ (by positivity)).trans_le
      (max_le (le_add_of_le_of_nonneg (by simpa using le x) (by positivity)) (le_add_of_nonneg_left zero))
    constructor <;> grw [← key, neg_le_negPart]; gcongr; simp
  have top (x) : (a + θ • 𝐡 + o + f + e - a).1 x = θ * H.1 x + (d + 2) * j * (u x)⁻ + f.1 x + (d + 1) * v x := by simp [eo, ev, Tests.Space.polar]; ring
  have inside : U + v + d • ((U + v) ⊔ ((j : ℝ) • -u + v)) ≤ (a + θ • 𝐡 + o + f + e - a).1 := fun x => by
    rw [top, ← sup_add, ← Nat.cast_smul_eq_nsmul ℝ]; dsimp; linarith only [(most x).1, le_max_left (U x) (j * -u x), show 0 ≤ j * (u x)⁻ by positivity]
  generalize a + θ • 𝐡 + o + f + e = b at top inside p₄ x₄ y₄
  replace my : y ∈ Y.all.sec ↑(b - (a + g)) := Y.sec_le (fun x => by
    rw [← sub_sub, Submodule.coe_sub, Pi.sub_apply, top, eg, ← sup_add]; simp only [← Nat.cast_smul_eq_nsmul ℝ]; dsimp
    linarith only [(most x).2, congr(j * $(posPart_sub_negPart (u x)))]) my
  have step := mem_step (Y.all.one ((nsmul_nonneg (posPart_nonneg u) j).trans eg.ge)) a
  have zero := (𝐂).mul (b := a + g) p ((p.add ((band.flat.1.max .zero).const_mul j.cast_nonneg)).congr fun _ => by simp [eg, posPart_def]) p₄ step my
  rw [show (𝐂).act a (a + g) 1 = 0 from kills a p, Matrix.mul_zero, mul_one] at zero
  refine ⟨b, _ - n • Z.1, x, ⟨p₄, (cU.add ((first.max second).const_mul d.cast_nonneg)).congr fun _ => ?_⟩, (sub_add_cancel _ (n • Z.1)).symm ▸ mx, (sub_add_cancel ..).trans_le inside, ?_⟩
  · simp; ring
  rw [(𝐂).add p p₄ (Y.sec_le inside mx) (Y.sec_le (le_of_eq (by push_cast; abel)) (mul_one y ▸ Y.all.mul my step)), ← zero, add_zero] at y₄
  linarith only [x₀, x₁ 1 (Y.all.one big.nonneg) isUnit_one, x₂, x₃, x₄, y₂, y₃, y₄]

theorem separates {z : Fin (d + 1) → _} (div : Divides Y z Z (d • Z.1)) (p : Cvx a.1) : (𝐂).Separates (z · |>.1) Z a := by
  refine (Robustness.Link.Wide.Cone.separates_iff p cZ div.mem).2 (le_of_forall_pos_le_add fun ε pos => ?_)
  obtain ⟨b, D, s, ⟨q, cD⟩, mem, le, l⟩ := exists_injective h c m k band further cancels cZ (d + 1) p pos
  obtain ⟨t, sec, rfl⟩ := div.out cD s (Y.sec_le (le_of_eq (by module)) mem)
  have jt j : Joins (a + Z) b fun _ : I => t j := ⟨p.add cZ, q, fun _ => Y.sec_le (by rw [← sub_sub]; exact le_sub_iff_add_le.2 (le_of_eq_of_le (by module) le)) (sec j)⟩
  have jz j : Joins a (a + Z) fun _ : I => (z j).1 := ⟨p, p.add cZ, fun _ => mem_step (div.mem j) a⟩
  clear mem
  refine l.trans (add_le_add (le_trans (le_of_eq (congrArg Mx.rk ?_))
    (Mx.rk_mul_le_right (Matrix.of fun i (j : Σ _ : Fin (d + 1), Fin (R.n (a + Z))) => R.on c m (a + Z) b (fun _ => t j.1) i j.2) _)) le_rfl)
  refine .trans (b := ∑ j, R.on c m (a + Z) b (fun _ => t j) ⬝ R.on c m a (a + Z) fun _ => z j) ?_ (Matrix.ext fun _ _ => by rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_sigma]; rfl)
  simp only [← Subring.mem_center_iff.1 (z _).2]
  induction (Finset.univ : Finset (Fin (d + 1))) using Finset.induction_on with
  | empty => simpa using (𝐂).add p q (zero_mem _) (zero_mem _)
  | insert j S out ih =>
    rw [Finset.sum_insert out, Finset.sum_insert out, ← ih, R.on_mul h c m (jz j) (jt j)]
    exact (𝐂).add p q (((jt j).mul (jz j)).mem 0) (sum_mem fun j _ => ((jt j).mul (jz j)).mem 0)

end

open Yoneda Yoneda.Sites
variable [NeZero d] {K : Type} [OpField K] [Consts Y.C K] [Serves Y.C K] {E : Y.Sheaf H} {S : Exchange Y.C K} {T : NearSectionPair H S} {L : Flat fun _ => E.M} {N : Sites T A} {n : Deg H → ℕ}
  {R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → N.Row L (a + o) (n a)}

omit [NeZero d] in
theorem opens_of (k : Sites.IsOpen g R) : Opens (Sites.inner R) g := ⟨⟨k.1, k.2⟩, k.3⟩

omit [NeZero d] in
theorem isLoose (lean : (Sites.inner R).IsLean 𝓑) (large : ∃ δ > (0 : ℝ), δ • Limit.majorant ≤ H.1) (each : ∀ k, ∃ g : Deg H, g.1 = G k ∧ Sites.IsOpen g R) :
    IsLoose 𝓑 (Sites.inner R) G := ⟨lean, large, fun k j => (each k).elim fun g e => ⟨j • g, congrArg (j • ·) e.1, (opens_of e.2).nsmul N.splits j⟩⟩

omit [NeZero d] in
theorem exists_further (mono : ∀ u ∈ 𝒰, ∃ (n : ℕ) (ζ : X.E n), (X.val n · ζ) = u ∧ ∃ x, T.IsMonomial ζ x) :
    ∃ 𝓑 : ∀ n, Submodule ℚ (X.E n), HasFurther 𝓑 𝒰 ∧ ∀ n, ∀ φ ∈ 𝓑 n, ∃ x, T.IsMonomial φ x := by
  refine ⟨fun n => 𝒰.comap (AddMonoidHom.pi (X.val n)).toRatLinearMap, fun u m => ?_, fun n φ m => let ⟨_, _, e, x, k⟩ := mono _ m; ⟨x, k.1, k.2, (e ▸ k.3 :)⟩⟩
  obtain ⟨n, ζ, rfl, -⟩ := mono u m
  exact (eventually_ge_atTop n).mono fun _ l => (X.mono l).elim fun f k => ⟨f ζ, Set.mem_of_eq_of_mem (s := 𝒰) (funext fun p => congr($(k.2 p) ζ)) m, fun p => congr($(k.2 p) ζ)⟩

variable (bed : IsBaseLattice R)
include bed

theorem isBand (k : IsPositive N u) : IsBand (Sites.inner R) u := by
  have flat := Limit.Divisors.unit_mem k.unit
  obtain ⟨β, β0, deep⟩ := k.deep
  refine ⟨⟨flat, Limit.Divisors.unit_mem (neg_mem k.unit)⟩, ⟨_, rfl, opens_of (k.isOpen bed)⟩, fun c m => ?_⟩
  exact ⟨β * (m + 1), (β * (m + 1)) • ⟨_, k.mem.1⟩, by positivity, rfl, kills_of bed (f := (β * (m + 1)) • ⟨_, k.mem.1⟩) (deep c m)
    (nsmul_mem (S := (convex P).Convex) (Limit.Divisors.sup_mem flat Limit.IsConvex.zero) _) (nsmul_nonneg (a := u ⊔ 0) le_sup_right _)⟩

variable (k : IsLoose 𝓑 (Sites.inner R) G) (cZ : Cvx Z.1 ∧ 0 ≤ Z.1) {r : ℕ} (low : ∀ θ > (0 : ℝ), X.Effective (θ • H.1 + ↑(r • T.deg 1 - Z)))
include k cZ low

set_option maxHeartbeats 1600000 in
theorem rk_low (c : B.Cell tripleUltrafilter) (p : Cvx a.1) : Mx.rk ((Sites.inner R).act (a + Z) (a + Z) 1) ≤ Mx.rk ((Sites.inner R).act a a 1) := by
  have thick {a : Deg H} (p : Cvx a.1) {ε} (pos : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ ∧ Mx.rk ((Sites.inner R).act (a + θ • 𝐡) (a + θ • 𝐡) 1) ≤ Mx.rk ((Sites.inner R).act a a 1) + ε := by
    filter_upwards [k.thick N.splits c 0 p pos, self_mem_nhdsWithin] with θ l z
    have big := k.lean.big.smul z; have q : Cvx (a + θ • 𝐡).1 := p.add big.convex
    rw [← k.lean.size c 0 p, ← k.lean.size c 0 q]
    exact ⟨z, (l 1 (Y.all.one big.nonneg) isUnit_one).trans (add_le_add (((Sites.inner R).bare N.splits c 0).rk_le p q (mem_step (u := θ • 𝐡) (Y.all.one big.nonneg) a)).1 le_rfl)⟩
  suffices key : ∀ {a}, ample H a → Mx.rk ((Sites.inner R).act (a + Z) (a + Z) 1) ≤ Mx.rk ((Sites.inner R).act a a 1) from le_of_forall_pos_le_add fun ε pos => by
    obtain ⟨θ, z, l⟩ := (thick p pos).exists
    refine (Inner.rk_mono (a := a + Z) (g := θ • 𝐡) k.lean.regular (p.add cZ.1) (k.lean.big.smul z).convex).trans ?_
    rw [add_right_comm]; exact (key ⟨θ, z, by rwa [Over.lower, add_sub_cancel_right]⟩).trans l
  refine fun {a} am => le_of_forall_pos_le_add fun ε pos => ?_
  have p := isConvex_of_ample am; have q : Cvx (a + Z).1 := p.add cZ.1
  obtain ⟨θ, ⟨z, x⟩, y⟩ := ((thick p (half_pos pos)).and (bed.eventually c q (half_pos pos))).exists
  obtain ⟨m, y, late⟩ := (y.and ((tendsto_natCast_atTop_atTop.const_mul_atTop z).eventually_ge_atTop r)).exists
  have big := k.lean.big.smul z
  obtain ⟨s, unit, broad⟩ := (low θ z).mono (w := (θ • 𝐡 + r • T.deg 1).1 - (a + Z - a).1) (le_of_eq (by simp [Tests.Space.polar]; abel)) Y
  have cv : Cvx (θ • 𝐡 + r • T.deg 1).1 := big.convex.add (nsmul_mem (S := (convex P).Convex) (T.isConvex zero_le_one) r)
  have mem := one_mul s ▸ broad.mem cv (by rw [zero_add, add_sub_cancel_left]; exact sub_le_self _ cZ.2) (Y.all.one le_rfl)
  have le : a.1 ≤ (a + Z).1 := le_add_of_nonneg_right cZ.2
  have top : Cvx (a + (θ • 𝐡 + r • T.deg 1)).1 := p.add cv; have mid : Cvx (a + θ • 𝐡).1 := p.add big.convex
  replace y := y r late _ (fun _ => s) (add_assoc ..).symm ⟨q, q.add cv, fun _ => mem_step mem _⟩ ((unit.map (Pi.constRingHom ..)).map _)
  have w := ((k.rk_broad N.splits c m am ((ample H).add am cZ.1) le cv mem broad).trans (((Sites.inner R).bare N.splits c m).rk_le (b := a + Z + (θ • 𝐡 + r • T.deg 1)) top (q.add cv)
    (mem_shift (Y.all.one (sub_nonneg.2 le)) _)).1).trans_eq ((k.lean.size c m top).trans ((rk_one R top).trans ((rk_base R c mid top r (add_assoc ..).symm).symm.trans (rk_one R mid).symm)))
  replace y := y.trans (add_le_add (w.trans x) le_rfl)
  linarith only [y, k.lean.size c m q]

theorem isInert (positive : IsPositive N u) (further : HasFurther 𝓑 𝒰) (cancels : Cancels X 𝒰 G u H Z) : IsInert (Sites.inner R) N.splits Z :=
  ⟨fun c m a p => le_antisymm (((k.lean.size c m (a := a + Z) (p.add cZ.1)).trans_le (rk_low bed k cZ low c p)).trans (k.lean.size c m p).ge) (k.dim_le _ c m p cZ.1),
    fun c m _ _ => separates _ c m k (isBand bed positive) further cancels cZ.1⟩

end FormsAsCovers.Summit.Prime.Strong.Cancel
