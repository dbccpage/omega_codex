import Gln.GaussianModel.SteinbergForms.Canonical.Forms.SpanLimit
import Gln.GaussianModel.SteinbergForms.Canonical.Forms.EqualLengths
import Gln.GaussianModel.SteinbergForms.Canonical.Forms.SideIdeals

noncomputable section
namespace SteinbergForms.Canonical.Forms
open GaussianFoundations RankTwoForms Filter Topology Finset
open GaussianFoundations.Laurent (Lies lies_pi)
open SteinbergRankThree (Bop)

set_option linter.unusedSectionVars false

theorem central {A : Type} [Ring A] [Sited A] {x : A} (h : ∀ g : Laurent.Sym, g • x = x) (y) : Commute x y := Sited.commute (.of_fixed h)

theorem ChartWithDepth.cls_low {m τ} (C : ChartWithDepth m τ) {f : C.seq} (h : ∀ k, ∀ᶠ y in C.mean.ae, Low C.θ (f.1 k y)) : C.cls f = 0 :=
  C.eq_zero <| nonpos_of_mul_nonpos_left (le_of_tendsto' (C.tendsto_norm f) fun k =>
    (C.mean.congr_ae (g := fun _ => 0) ((h k).mono fun _ h => ValuedField.len_of_le (inf_le_left.trans h.1))).trans_le (by simp)) C.pos

namespace Setting
variable {m : ℕ} [NeZero m] {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] (X : Setting m ι) {t : ℝ}

theorem le_mean {f : ι → ℝ} (h : ∀ p, 0 ≤ f p) (p) : f p ≤ Fintype.card ι * univ.expect f := by
  rw [Fintype.card_mul_expect]; exact single_le_sum (fun p _ => h p) (mem_univ p)

theorem part (p) : (lenAt (X.slab · |>.Form) p).Part := ⟨Fintype.card ι, fun m z => by
  simpa only [Len.null, expect_sub_distrib, Fintype.expect_const] using! le_mean (fun p => sub_nonneg.2 ((lenAt (X.slab · |>.Form) p).le_null m z)) p⟩

theorem norm_le (f : X.near) (p q) : ChartWithDepth.norm _ (X.toFn f p) ≤ ChartWithDepth.norm _ (X.toFn f q) := by
  obtain ⟨z, u, low⟩ := X.exists_integral f
  have i := ChartWithDepth.norm_mul _ (u p).unit⁻¹.1 (X.toFn z p * X.toFn f p) 1; have j := ChartWithDepth.norm_mul _ (X.toFn z q) (X.toFn f q) 1
  rw [mul_one] at i j; rw [← mul_assoc, IsUnit.val_inv_mul, one_mul] at i
  refine i.trans (j.trans' (le_of_forall_pos_le_add fun ε e => le_of_mul_le_mul_right ?_ X.pos))
  rw [add_mul, mul_comm ε]
  exact le_of_tendsto_of_tendsto (ChartWithDepth.tendsto_norm _ (X.toSeq p (z * f))) ((ChartWithDepth.tendsto_norm _ (X.toSeq q (z * f))).add_const _)
    ((low.and ((z * f).2.2 ε e)).mono fun _ h => X.Q.size_le h.2.1 h.1 p q _ X.τ.2)

theorem lenAt_len_le (p q) {a b : Type} [Fintype a] [Fintype b] {r : Matrix a b X.A} {Q : a → _} {e : b → _} {w : b → _} (k : ∀ i j, r i j ∈ ratio (e j) (Q i))
    (h : ∀ j, IsLine (e j) (w j)) : (lenAt _ q).len w r ≤ (lenAt _ p).len w r := by
  refine len_le_len_of_mem_ratio₂ (X.part p) (X.part q) (fun {u w x} n => ⟨γ (x p), γ_nonneg _, fun v => ⟨Space.row_le v (n.2 p),
    (mul_le_mul_of_nonneg_left ?_ (vol_nonneg ..)).trans (Space.le_row v (x q))⟩⟩) k h
  obtain ⟨f, e⟩ : ∃ f, X.toFn f = u⁻¹.1 * emb x * 1 := n.1
  have : emb x = u.1 * X.toFn f * 1 := by rw [e, mul_one, mul_one, u.mul_inv_cancel_left]
  exact ((congrArg _ (congrFun this p)).trans_le (ChartWithDepth.norm_mul ..)).trans ((X.norm_le f p q).trans ((congrArg _ (congrFun e q)).trans_le (ChartWithDepth.norm_mul ..)))

def factor (p : ι) : Factor X.A (X.slab p).Form where
  π := Pi.evalRingHom _ p
  σ := Pi.single (M := fun p => (X.slab p).Form) p
  ker h := by rw [← Pi.single_mul_right]; simpa using h
  π_σ := by simp
  π_smul _ _ := rfl
  σ_smul _ _ := funext fun q => by obtain rfl | n := eq_or_ne q p <;> simp [*]
  π_mem h := h p
  σ_mem h q := by obtain rfl | n := eq_or_ne q p <;> simp [*]
  fair k h := (le_expect univ_nonempty fun q _ => X.lenAt_len_le q p k h).antisymm (expect_le univ_nonempty fun q _ => X.lenAt_len_le p q k h)

def scalar (t : ℝ) : X.A := X.constant fun _ => X.power t

theorem scalar_fixed (t) (g : Laurent.Sym) : g • X.scalar t = X.scalar t :=
  (X.constant_smul ..).symm.trans (congrArg _ (funext fun _ => Subtype.ext ((Bop.on_power ∅ _).fixed (by simp))))

theorem scalar_low {c : X.integers} (h : ∀ p, Low X.θ (X.op p c)) : (X.constant fun _ => c) = 0 :=
  funext fun p => Subtype.ext (ChartWithDepth.cls_low _ fun _ => .of_forall fun _ => h p)

theorem γ_scalar (h : 0 ≤ t) : (X.θ - t) / X.θ ≤ γ (X.scalar t) :=
  le_expect univ_nonempty fun p _ => (div_le_iff₀ X.pos).2 (ge_of_tendsto' (ChartWithDepth.tendsto_norm ..) fun _ => X.size_power p h)

structure SeparatedRationalCut (Z : ∀ p, (X.C p).Pt → Bool) (t : ℝ) where
  pos : 0 < t
  le : t ≤ X.θ
  near (b) : ∀ ε > 0, X.Q.Near ε fun p y => if Z p y = b then 1 else 0
  s (b : Bool) (p) : (X.slab p).strict
  low (b p) : ∀ᶠ y in (X.C p).mean.ae, Z p y = b → Low t ((s b p).1 y)
  unit (p) : X.θ ≤ (X.C p).size X.θ (s true p + s false p).1

namespace SeparatedRationalCut
variable {X} {Z : ∀ p, (X.C p).Pt → Bool} (P : X.SeparatedRationalCut Z t) {b : Bool} {p : ι}

def side (b : Bool) : X.near := ⟨fun _ p y => if Z p y = b then 1 else 0, .of_fixed fun g => by ext1; ext1; ext1; simp,
  fun ε z => .of_forall fun _ => ⟨P.near b ε z, fun _ _ => by dsimp only; split; exacts [.one, .zero]⟩⟩

def test (b : Bool) (p) : (X.slab p).Fn := X.scalar (X.θ - t) p * X.toFn (P.side b) p

theorem fixed (g : Laurent.Sym) : g • P.test b p = P.test b p := (smul_mul' ..).trans <| congrArg₂ _ congr(($(X.scalar_fixed (X.θ - t) g) p).1) <|
  congrArg (X.toFn · p) (a₁ := g • P.side b) (Subtype.ext (by ext1; ext1; ext1; simp [side]))

theorem test_add : P.test true p + P.test false p = X.scalar (X.θ - t) p := by
  rw [test, test, ← mul_add, ← Pi.add_apply, ← map_add, show P.side true + P.side false = 1 from Subtype.ext (by ext1; ext1 p; ext1 y; cases e : Z p y <;> simp [side, e])]; simp

theorem test_low {s : (X.slab p).strict} (h : ∀ᶠ y in (X.C p).mean.ae, Z p y = b → Low t (s.1 y)) : P.test b p * (X.slab p).ofStrict s = 0 :=
  ChartWithDepth.cls_low _ fun _ => h.mono fun y h => by
    change Low X.θ ((X.op p (X.power (X.θ - t)) * if Z p y = b then 1 else 0) * s.1 y)
    split_ifs with e
    exacts [by simpa using (X.low_power p (sub_nonneg.2 P.le)).mul (h e), by simp [Low.zero]]

def eqn (b : Bool) : X.A := X.scalar (X.θ - t) * fun p => (X.slab p).ofStrict (P.s (!b) p)

theorem exists_unit (p) : ∃ u, IsUnit u ∧ ∀ b, (P.eqn b p).1 = u * P.test b p := by
  refine ⟨(X.slab p).ofStrict (P.s true p + P.s false p), ChartWithDepth.unit_of _ tendsto_const_nhds fun _ => (sub_zero _).trans_le (P.unit p), fun b => ?_⟩
  rw [← (central P.fixed _).eq, eqn, Pi.mul_apply, Subring.coe_mul, ← P.test_add]
  cases b <;> simp [mul_add, add_mul, P.test_low (P.low _ p)]

theorem eqn_iff {x} : P.eqn b p * x = 0 ↔ P.test b p * x.1 = 0 := by
  obtain ⟨u, h, e⟩ := P.exists_unit p
  rw [Subtype.ext_iff, Subring.coe_mul, e, mul_assoc]; exact h.mul_right_eq_zero

def cut : Cut X.A where
  ϖ := X.scalar t
  ϖ' := X.scalar (X.θ - t)
  const := ⟨_, rfl⟩
  fixed := X.scalar_fixed t
  nil := have ⟨k, l⟩ := Archimedean.arch X.θ P.pos
    ⟨k, (map_pow ..).symm.trans (X.scalar_low (c := X.power t ^ k) fun p => by rw [map_pow]; exact ((X.low_power p P.pos.le).pow k).mono l)⟩
  kills := by
    rw [scalar, scalar, ← map_mul, Pi.mul_def]; exact X.scalar_low fun p => by simpa using (X.low_power p (sub_nonneg.2 P.le)).mul (X.low_power p P.pos.le)
  exact := by grw [← X.γ_scalar P.pos.le, ← X.γ_scalar (sub_nonneg.2 P.le), ← add_div, one_le_div X.pos]; linarith
  eqn := P.eqn
  rat b := by
    choose u h e using P.exists_unit
    obtain ⟨q, k⟩ : IsUnit (M := R X.A) u := Pi.isUnit_iff.2 h
    have : emb (P.eqn b) = q.1 * X.toFn (⟨_, X.near_const fun _ => X.power (X.θ - t)⟩ * P.side b) := k ▸ funext (e · b)
    exact ⟨q, mem_ratio.2 (by rw [this, q.inv_mul_cancel_left, Units.val_one, mul_one]; exact ⟨_, rfl⟩)⟩
  stable {b x} y g h := funext fun p => (P.eqn_iff (x := y p * g • x p)).2 <| by
    have := congr(g • $((P.eqn_iff (x := x p)).1 (congrFun h p)))
    rw [smul_mul', P.fixed, smul_zero] at this
    rw [Subring.coe_mul, (central P.fixed _).left_comm, val_smul, this, mul_zero]
  cover {x y} h k := funext fun p => Subtype.ext <| by
    simp only [Pi.mul_apply, Subring.coe_mul, ← P.test_add]
    rw [add_mul, ← mul_assoc, P.eqn_iff.1 (congrFun h p), (central P.fixed _).left_comm, P.eqn_iff.1 (congrFun k p)]; simp

end SeparatedRationalCut
end Setting
end SteinbergForms.Canonical.Forms
