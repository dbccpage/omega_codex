import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.Regular
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.HallGenerators

noncomputable section

namespace FormsAsCovers.Summit.Weak
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over Matrix Set Summit.Near
open GaussianFoundations.TestsBoundedBy (even odd spare halves)
open Submodule (span)
open Free (κ pad vec FreeAmbientModule rows)
open EvenSiteBaseChange (op_smul_mulVec pad_eq span_pad value)

local notation "I" => ℕ × ℕ × ℕ

variable {P α : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {G : Degrees H} {𝕋 : EvenSiteBaseChange Y} {a b u v : Deg H} {θ : ℝ} {F : Type} [OpField F] [Consts Y.C F]

local notation "𝐡" => Tests.Space.polar H

def quarter : Site ↪ Site := halves.symm.toEmbedding.trans (.trans (.sumMap even (.refl _)) halves.toEmbedding)

@[simp] theorem quarter_even (t) : quarter (even t) = even (even t) := by simp [quarter, even]

@[simp] theorem quarter_odd (t) : quarter (odd t) = odd t := by simp [quarter, odd]

variable (Y F) in
structure Conversion extends EvenSiteBaseChange Y where
  mean : F →+* base.C
  isCopy : IsCopy change.j mean

instance : Nonempty (Conversion Y F) := let ⟨𝕋, f, e⟩ := exists_copier (emb Y.C F); ⟨𝕋, f.toRingHom, fun _ => f.map_smul' _, fun c => e c ▸ map_ev f _⟩

class Conversion.Fits (C : Conversion Y F) (A : Action G (emb Y.C F)) : Prop where
  out {a : Deg H} {ε : ℝ} : G a → 0 < ε → ∃ᶠ θ in 𝓝[>] 0, (A.map C.isCopy).Generates (Over.lower a θ) (θ • 𝐡) ε

theorem exists_conversion [HasPoints Y.C F] : ∃ C : Conversion Y F, IsMean C.change.j C.mean ∧ ∀ {H : (convex P).Convex} {G : Degrees H} (A : Action G (emb Y.C F)), C.Fits A :=
  let ⟨𝕋, _, t⟩ := exists_isMean Y F
  ⟨⟨𝕋, _, t.1⟩, t, fun {H _} A => ⟨fun g p => (((A.lower g p).and eventually_mem_nhdsWithin).mono fun _ h => A.generates t h.1.2 (Divisors.smul_mem (le_of_lt h.2) H.2)).frequently⟩⟩

namespace Conversion
variable (C : Conversion Y F) (A : Action G (emb Y.C F)) [C.Fits A] (big : X.IsBig H)

abbrev Y' : X.Over := C.base.flat

def copy : F →+* C.base.C := (MulSemiringAction.toRingHom 𝔖 _ regroup).comp ((moveHom quarter).comp C.mean)

def values : F →+* C.Y'.C := (mk₃.comp (Pi.constRingHom ..)).comp C.copy

abbrev ready : Ready G C.toEvenSiteBaseChange := ⟨A.map C.isCopy, fun g p => (Fits.out (C := C) (A := A) g p).mono fun _ h => ⟨_, h.spans⟩⟩

def rows : Rows C.Y'.C G A.n C.Y'.all.sec := ((C.ready A).action big).map (MulSemiringAction.toRingHom 𝔖 _ regroup)

def wideMatrixRows : Rows C.Y'.C G A.n Y.wide.sec :=
  ⟨fun a b s => ((C.ready A).wideMat big).act a b (ev s), fun m k => (congrArg _ (map_add ev ..)).trans (Rows.add _ (ev_mem_wide m) (ev_mem_wide k)),
    fun g m k => (Rows.mul _ g (ev_mem_wide m) (ev_mem_wide k)).trans (congrArg _ (map_mul ev ..).symm), fun _ => Rows.off _ _, Y.wide.one_mem_sub⟩

def wide := (C.wideMatrixRows A big).map (MulSemiringAction.toRingHom 𝔖 _ regroup)

theorem lies_mean {x : F} (o : Lies (range odd) x) : Lies (range odd) (C.mean x) := by
  simpa using lies_of_spare (x := C.mean x) countable_empty fun g _ => by rw [← C.isCopy.smul, o.fixed (by simp)]

theorem values_odd {x : F} (o : Lies (range odd) x) : C.values x = regroup • mk₃ fun _ => C.mean x :=
  .trans (congrArg (fun x : C.base.C => mk₃ fun _ => regroup • x) (Mean.move_self (J := quarter) (C.lies_mean o) (by simp))) (smul_mk₃ ..).symm

theorem lies_values {x : F} (o : Lies (range odd) x) : Lies (range odd) (C.values x) :=
  C.values_odd o ▸ lies_regroup (((UltraPower.diag late).comp (twice _)).lies_iff.2 (C.lies_mean o))

theorem map_odd {α β : Type} {U : Matrix α β F} (o : ∀ i j, Lies (range odd) (U i j)) :
    U.map C.values = (limitMatrix fun _ => U.map C.mean).map (MulSemiringAction.toRingHom 𝔖 _ regroup) := Matrix.ext fun i j => C.values_odd (o i j)

theorem wide_seq {β : I → Y.Ring} (m : ∀ᶠ q in tripleUltrafilter, β q ∈ Y.all.sec ↑(b - a)) : (C.wide A big).act a b (Y.seq β) = limitMatrix fun q => (A.R.act a b (β q)).map C.copy := by
  rw [wide, Rows.map_act, wideMatrixRows]; dsimp only
  rw [ev_seq, (C.ready A).wideMat_seq big (m.mono fun _ => toEven_mem)]
  refine .trans (b := limitMatrix fun q => regroup • (C.ready A).R.act a b (Y.toEven (β q))) (Matrix.ext fun _ _ => smul_mk₃ ..) (limitMatrix_congr (m.mono fun q m => ?_))
  obtain ⟨S, -, c, l⟩ := (Nominal.lies (β q)).exists_countable
  obtain ⟨g, e⟩ := Site.exists_extend c even.injective.injOn
  rw [show Y.toEven (β q) = g • β q from funext fun n => move_eq _ (l.apply n) e, (C.ready A).smul g m]
  exact Matrix.ext fun i j => congrArg (regroup • ·) (move_eq (g := spare g) quarter ((C.ready A).lies m l i j) (by rintro _ (⟨s, rfl⟩ | ⟨s, m, rfl⟩); exacts [by simp, by simp [e s m]])).symm

theorem wide_steady {s : Y.Ring} (m : s ∈ Y.all.sec ↑(b - a)) : (C.wide A big).act a b (Y.seq fun _ => s) = (A.R.act a b s).map C.values := C.wide_seq A big (.of_forall fun _ => m)

theorem slow {Q x D s} {β : I → Y.Ring} (slow : C.IsSlow Q x) (near : X.Near D Q) (m : s ∈ C.Y'.all.sec D) (e : C.Y'.fn s = mk₃ x)
    (same : ∀ᶠ q in tripleUltrafilter, x q = C.change.hom (Y.fn (β q))) (w : Y.seq β ∈ Y.wideSec D) (l : a.1 + D ≤ b.1) : (C.rows A big).act a b s = (C.wide A big).act a b (Y.seq β) :=
  congrArg (Matrix.map · _) ((C.ready A).action_eq_wide big slow near m e same w l)

theorem unit {n} {φ : X.E n} (l : ∀ p, a.1 p + X.val n p φ ≤ b.1 p) :
    (C.rows A big).act a b (fun _ => (C.Y'.variety n).unit φ) = (A.R.act a b fun _ => (Y.variety n).unit φ).map C.values := by
  have m : _ ∈ Y.all.sec ↑(b - a) := Y.sec_le (fun p => le_sub_iff_add_le'.2 (l p))
    (Y.mem_of_chart (Q := fun G : Val _ => G φ) ⟨{φ}, by simp, by simp⟩ ((Y.variety n).unit_mem fun _ => le_rfl))
  refine .trans (congrArg (Matrix.map · _) (((C.ready A).action_unit big l).trans (((C.ready A).wideMat_seq big (.of_forall fun _ => m)).symm.trans (congrArg _ ?_)))) (C.wide_steady A big m)
  exact (Ready.ev_central fun _ => Subring.mem_center_iff.2 fun s => funext fun _ => ((Y.variety n).commute_unit φ _).symm).symm

theorem one (l : a.1 ≤ b.1) : (C.rows A big).act a b 1 = (A.R.act a b 1).map C.values :=
  (congrArg _ (EvenSiteBaseChange.unit_zero _).symm).trans ((C.unit A big (n := 0) (φ := 0) fun p => by simpa using l p).trans (congrArg (fun s => (A.R.act a b s).map _) (EvenSiteBaseChange.unit_zero Y)))

theorem const (c) : (C.rows A big).act a a (C.Y'.const c) = ev (UltraPower.mk late c) • (C.rows A big).act a a 1 := by
  rw [Conversion.rows, Rows.map_act, Rows.map_act]
  rw [Ready.action_const, Ready.action_one _ big le_rfl]
  exact Matrix.ext fun _ _ => (smul_mul' ..).trans (congrArg (· * _) (regroup_smul _).1)

theorem map (B : Action G (emb Y.C F)) [C.Fits B] {t : Deg H} {U : ∀ a, Matrix (Fin (B.n (a + t))) (Fin (A.n a)) F} (o : ∀ a i j, Lies (range odd) (U a i j))
    (shift : ∀ {a}, G a → G (a + t)) (ga : G a) (gb : G b)
    (h : ∀ {a b : Deg H} {s}, G a → G b → s ∈ Y.all.sec ↑(b - a) → U b * A.R.act a b s = B.R.act (a + t) (b + t) s * U a) {s} (m : s ∈ C.Y'.all.sec ↑(b - a)) :
    (U b).map C.values * (C.rows A big).act a b s = (C.rows B big).act (a + t) (b + t) s * (U a).map C.values := by
  rw [C.map_odd (o a), C.map_odd (o b)]
  exact Matrix.map_mul.symm.trans ((congrArg (Matrix.map · _) ((C.ready A).action_map big (C.ready B) (u := fun a => (U a).map C.mean) (fun a i j => C.lies_mean (o a i j))
    shift ga gb (fun p q m => by simpa only [Matrix.map_mul] using! congrArg (Matrix.map · C.mean) (h p q m)) m)).trans Matrix.map_mul)

section
variable {A} {m : Deg H → ℕ} {W : ∀ a, Matrix (Fin (A.n a)) (Fin (m a)) F} (o : ∀ a i j, Lies (range odd) (W a i j))
include o

theorem keeps (h : A.R.Keeps (Mx.img <| W ·)) (right : ∀ ⦃b : Deg H⦄, IsConvex b.1 → G b → ∀ ε > 0, ∃ᶠ θ : ℝ in 𝓝[>] 0, Mx.rk (W (b + θ • 𝐡)) ≤ Mx.rk (W b) + ε) :
    (C.rows A big).Keeps (fun a => Mx.img ((W a).map C.values)) ∧ (C.wide A big).Keeps fun a => Mx.img ((W a).map C.values) := by
  simp only [fun a => C.map_odd (o a)]
  have k := Ready.keeps_wide (A := C.ready A) big (h.change C.mean) (by simpa only [Action.rk_map] using right)
  refine ⟨?_, Rows.Keeps.change (R := C.wideMatrixRows A big) (W := fun a => limitMatrix fun _ => (W a).map C.mean) ⟨fun c m => (congrArg (((C.ready A).wideMat big).act _ _ · *ᵥ _) (map_one ev)).trans (k.one c m), fun p q m => k.mem p q (ev_mem_wide m)⟩ _⟩
  exact Rows.Keeps.change (R := (C.ready A).action big) ⟨fun c m => (congrArg (· *ᵥ _) ((C.ready A).action_one big le_rfl)).trans (Ready.proj_piece (A := C.ready A) (h.change C.mean) c _ m),
    fun p q m => Ready.action_mem (A := C.ready A) big (h.change C.mean) (by simpa only [Action.rk_map] using right) (fun a i j => C.lies_mean (o a i j)) p q m _⟩ _

end

theorem dim_eq (a) : (C.rows A big).dim a = A.R.dim a := by rw [Rows.dim, C.one A big le_rfl, Action.rk_map]; rfl

theorem kernels {B ω} (g : G a) (k : IsConvex u.1) (ample : ∃ δ > (0 : ℝ), δ • H.1 ≤ u) (p : 0 < θ) (one : θ ≤ 1) (pos : 0 < B) (size : (A.n a + 1) ^ 2 * A.R.dim a ≤ B)
    (thin : (A.map C.isCopy).Generates a ((θ + θ ^ 3) • u) ω) :
    (C.rows A big).Kernels (a + θ • u) (θ ^ 3 • u) (A.R.dim (a + θ • u) - A.R.dim a + ω + 3 ^ d * θ * B) := fun s m unit => by
  obtain ⟨δ, z, l⟩ := ample
  have hu : X.IsBig u := ⟨k, (big.smul z).nonneg.trans l, (big.smul z).pos.trans_le (Free.vol_mono X (big.smul z).convex k l)⟩
  have U := hu.smul (half_pos p)
  have vol := U.pos
  have key := (C.ready A).le_rk_action big (h := a) (a := a + θ • u) (v := θ ^ 3 • u) (r := B / θ / X.vol ((θ / 2) • u.1)) g (G.add g (hu.smul p).convex)
    ((by module : (θ + θ ^ 3) • u = a + θ • u + θ ^ 3 • u - a) ▸ thin.spans)
    ⟨θ / 2 * δ, by positivity, by grw [mul_smul, l, ← add_smul, add_halves, add_sub_cancel_left]; rfl⟩ U.convex U.pos (by positivity)
    (hu.smul (pow_pos p 3)).convex (hu.smul (pow_pos p 3)).nonneg m unit
  rw [dim_eq, Conversion.rows, Rows.map_act, Action.rk_map]
  generalize Mx.rk (((C.ready A).action big).act _ _ s) = ρ at key ⊢
  rw [A.dim_map C.isCopy, show (θ ^ 3 • u).1 + (θ / 2) • u.1 = (1 + 2 * θ ^ 2) • (θ / 2) • u.1 by rw [Submodule.coe_smul]; module, X.vol_smul U.convex (by positivity), ← sub_one_mul,
    mul_left_comm, div_mul_cancel₀ _ vol.ne'] at key
  have pow (n : ℕ) : (1 + 2 * θ ^ 2) ^ n ≤ 1 + (3 ^ n - 1) * θ ^ 2 := by
    have := (convexOn_pow n).2 (mem_Ici.2 (zero_le_one (α := ℝ))) (mem_Ici.2 zero_le_three) (sub_nonneg.2 (pow_le_one₀ (n := 2) p.le one)) (sq_nonneg θ) (sub_add_cancel ..)
    simp only [smul_eq_mul, one_pow] at this; convert this using 1 <;> ring
  have x : ((1 + 2 * θ ^ 2) ^ d - 1) * (B / θ) ≤ (3 ^ d - 1) * θ * B := by grw [pow]; exact le_of_eq (by field_simp; ring)
  have := A.R.dim_nonneg a
  have la := (le_mul_of_one_le_left this (one_le_pow₀ (by simp))).trans size
  have y : A.R.dim a * ((A.n a + 1) ^ 2 * A.R.dim a / (B / θ)) ≤ θ * B := by grw [size, la]; exact le_of_eq (by field_simp)
  linarith

variable (A : Action (H := H) ⊤ (emb Y.C F)) [C.Fits A] (big : X.IsBig H)

abbrev matrices : Matrices C.Y'.all C.Y'.C A.n := (C.rows A big).matrices

theorem isPlain : IsPlain (Y := C.Y') (C.matrices A big).module := ⟨fun _ => IsLat.of_fg (Mx.fg_img _), fun a => ⟨_, Submodule.subtype _, ((C.matrices A big).of_module.shows a).ker, fun c v => by
  rw [← (C.matrices A big).of_module.comm (const_mem_sub c a), show (C.matrices A big).act a a _ = _ from C.const A big c, smul_mulVec]
  exact congrArg _ (((C.matrices A big).of_module.shows a).fix v)⟩⟩

variable {A} in
theorem piece [NeZero d] {m : Deg H → ℕ} {W : ∀ a, Matrix (Fin (A.n a)) (Fin (m a)) F} (o : ∀ a i j, Lies (range odd) (W a i j))
    (h : IsPiece A.R.matrices (Mx.img <| W ·)) : IsPiece (C.matrices A big) fun a => Mx.img ((W a).map C.values) := by
  simp only [fun a => C.map_odd (o a)]
  exact ((C.ready A).isPiece big (h.map C.mean) fun a i j => C.lies_mean (o a i j)).map (MulSemiringAction.toRingHom 𝔖 C.Y'.C regroup)

theorem isRegular [NeZero d] (h : ∀ g : Deg H, IsConvex g.1 → (Y.all.axes H).Good A.R.matrices.module g) : Over.IsRegular (Y := C.Y') (C.matrices A big).module := by
  have one a : ∀ v ∈ Mx.img (A.R.act a a 1), A.R.act a a 1 *ᵥ v = v := by rintro _ ⟨v, rfl⟩; simp [A.R.mul_one (A.R.one a)]
  have mem (a b : Deg H) s (m : s ∈ Y.all.sec ↑(b - a)) v (_ : v ∈ Mx.img (A.R.act a a 1)) : A.R.act a b s *ᵥ v ∈ Mx.img (A.R.act b b 1) :=
    ⟨A.R.act a b s *ᵥ v, by simp [A.R.one_mul m]⟩
  have := C.piece big (fun a => A.odd_one (A.R.one a)) ⟨⟨fun _ => one _ _, fun _ _ m => mem _ _ _ m _⟩, (exactOn_iff (R := A.R.matrices) one mem).2 h⟩
  exact (isPiece_iff _).1 (by simpa only [C.one A big le_rfl] using this)

end Conversion

end FormsAsCovers.Summit.Weak
