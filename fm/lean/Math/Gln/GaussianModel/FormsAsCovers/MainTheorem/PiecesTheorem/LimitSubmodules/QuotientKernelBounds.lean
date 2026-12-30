import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.TameQuotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.ApproximateSectionSystemsQuery

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Ends
open QuaternionForms hiding len
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Model Model.Over
open Grand.Limit (Divisors)
open Yoneda (Rk_finite Scaled Sites NearSectionPair)
open Products (GradedSubmodules Shifted)
open scoped ENNReal

variable {P ι : Type} [Divisors P] {d k : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b u v w e : Deg H} {N : GradedSubmodules M} {E : Set (Deg H)} {s : Y.Ring} {η : ℝ}

local notation "𝐡" => Tests.Space.polar H
local notation "Cvx" => Grand.Limit.IsConvex

variable (Y u) in
def IsPencil : Prop := Cvx u.1 ∧ ∃ (z : Fin 2 → _) (δ : Deg H), Products.Lat.Divides Y z u δ

def IsTied (N : GradedSubmodules M) (k : ℕ) (E : Set (Deg H)) : Prop :=
  ∀ a b x r, (∀ e ∈ E, kernel (⊥ : GradedSubmodules M) (a + e) (b + e) x + defect (⊤ : GradedSubmodules M) (a + e) (b + e) x ≤ r) → kernel N a b x ≤ k * r

theorem IsTied.comap (h : IsTied N k {x | e + x ∈ E}) (u : Shifted M e) : IsTied (u.comap N) k E := fun a b x r l =>
  le_trans (le_trans (Rk.mono_left fun v m => by exact (congrArg (· ∈ N.1 (b + e)) (u.comm (a := a) (b := b) rfl rfl x v)).mp m) (Rk.comap_le (u.app a (a + e)) ..))
    (h (a + e) (b + e) x r fun _ m => by rw [add_assoc, add_assoc]; exact l _ m)

theorem IsTied.inf {N : ι → GradedSubmodules M} (h : ∀ i, IsTied (N i) k E) (s : Finset ι) : IsTied (s.inf N) (s.card * k) E := fun a b x r l => by
  induction s using Finset.cons_induction with
  | empty => exact (Rk.eq_zero le_top).trans_le zero_le
  | cons i s _ ih =>
    rw [Finset.inf_cons, Finset.card_cons]
    exact (Rk.inf_inf (((N i).1 b).comap (M.act a b x).hom) (((s.inf N).1 b).comap (M.act a b x).hom) ((N i).1 a) ((s.inf N).1 a)).trans
      ((add_le_add (h i a b x r l) ih).trans_eq (by push_cast; ring))

theorem isTied_images {e : ι → Deg H} (u : ∀ i, Shifted M (e i)) (zero : 0 ∈ E) (mem : ∀ i, -e i ∈ E) (s : Finset ι) : IsTied (s.sup fun i => (u i).map ⊤) (s.card + 1) E := by
  intro a b x r l
  have : defect (s.sup fun i => (u i).map ⊤) a b x ≤ s.card * r := by
    induction s using Finset.cons_induction with
    | empty => exact (Rk.eq_zero bot_le).trans_le zero_le
    | cons i s _ ih =>
      rw [Finset.sup_cons, Finset.card_cons, Nat.cast_succ, add_one_mul, add_comm]
      refine (Rk.anti_right (Submodule.map_sup ..).ge).trans ((Rk.sup_sup ..).trans (add_le_add (le_trans ?_ (le_add_self.trans (l _ (mem i)))) ih))
      rw [← sub_eq_add_neg, ← sub_eq_add_neg]
      refine le_trans (Rk.anti_right ?_) (Rk.map_le ((u i).app (b - e i) b) ..)
      rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩; exact ⟨_, ⟨v, m, rfl⟩, ((u i).comm (sub_add_cancel ..) (sub_add_cancel ..) x v).symm⟩
  generalize (s.sup fun i => (u i).map ⊤) = N at this
  specialize l 0 zero; rw [add_zero, add_zero] at l
  rw [Nat.cast_succ, add_one_mul]
  refine (Rk.triangle _ (((N.1 a).map (M.act a b x).hom).comap (M.act a b x).hom) _).trans (add_le_add ((Rk.comap_le ..).trans this) (le_trans ?_ (le_self_add.trans l)))
  rw [Submodule.comap_map_eq, Rk.self_sup]; exact Rk.anti_right bot_le

theorem abs_dim_le (fin : ∀ a, RamanujanBound.elen (M.obj a) ≠ ∞) : |dim M a - dim M b| ≤ loss M a b s := by
  rw [loss_eq (fin a) (fin b), abs_le]; constructor <;> linarith [reach_le_left (b := b) (s := s) (fin a), reach_le_right (a := a) (s := s) (fin b)]

section
variable (h : IsTaut M)
include h

theorem ofReal_loss (a b s) : .ofReal (loss M a b s) = kernel (⊥ : GradedSubmodules M) a b (Y.all.of (b - a) s) + defect (⊤ : GradedSubmodules M) a b (Y.all.of (b - a) s) := by
  have := h.space
  rw [loss, ← ENNReal.toReal_add (Rk_finite _ _) (Rk_finite _ _), ENNReal.ofReal_toReal (by simp [Rk_finite]), mul, ← Submodule.map_top]; rfl

theorem IsTied.loss_le (t : IsTied N k E) (zero : 0 ∈ E) (l : ∀ e ∈ E, loss M (a + e) (b + e) s ≤ η) : loss (Y := Y) (GradedSubmodules.quot N) a b s ≤ (k + 1) * η := by
  have z := l 0 zero; rw [add_zero, add_zero] at z
  have p : 0 ≤ η := le_trans (by unfold loss; positivity) z
  rw [add_one_mul]
  refine add_le_add (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_) (ENNReal.toReal_le_of_le_ofReal p ?_) <;> refine (Rk.comap_eq (Submodule.mkQ_surjective _) ..).ge.trans ?_
  · rw [ENNReal.ofReal_mul' p, ENNReal.ofReal_natCast]
    exact le_trans (Rk.mono (by exact fun _ => (Submodule.Quotient.mk_eq_zero _).1) (Submodule.ker_mkQ _).ge) <| t a b (Y.all.of (b - a) s) _ fun e m => by
      rw [← add_sub_add_right_eq_sub b a e, ← ofReal_loss h]; exact ENNReal.ofReal_le_ofReal (l e m)
  refine le_trans ?_ (le_add_self.trans ((ofReal_loss h a b s).ge.trans (ENNReal.ofReal_le_ofReal z)))
  exact Rk.mono le_top (by rintro _ ⟨v, -, rfl⟩; exact ⟨Submodule.Quotient.mk v, rfl⟩)

theorem _root_.FormsAsCovers.Summit.Model.Over.IsTaut.eventually_loss (e : Deg H) (p : 0 < η) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ a b s, a = e ∨ b = e → b = a + θ • 𝐡 → s ∈ Y.all.sec ↑(b - a) → IsUnit s → loss M a b s ≤ η := by
  obtain ⟨δ, z, k⟩ := hasBasis_slight.eventually_iff.1 ((h.slight e).eventually_le_const p)
  filter_upwards [Ioo_mem_nhdsGT z] with θ i a b s side eq m u
  have key {x y : ℝ} (p : a - e = x • 𝐡) (q : b - e = y • 𝐡) (i : |x| ≤ δ ∧ |y| ≤ δ) : loss M a b s ≤ η := by
    simpa using @k (a - e, b - e, s) ⟨p ▸ slight_smul (by grind), q ▸ slight_smul (by grind), by simpa using! m, by simpa [isUnit_iff_rank.1 (u.map Y.fn)] using z.le⟩
  subst eq; obtain rfl | rfl := side
  exacts [@key 0 θ (by module) (by module) (by grind), @key (-θ) 0 (by module) (by module) (by grind)]

theorem _root_.FormsAsCovers.Summit.Model.Over.IsTaut.eventually_onto (L : Flat fun _ => M) (e : Deg H) {ε : ℝ} (p : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ a b s, a = e ∨ b = e → b = a + θ • 𝐡 →
    (∀ q, s q ∈ Y.all.sec ↑(b - a)) → IsUnit (Y.seq s) → Rk ⊤ (Free.act L a b (Y.seq s)).range ≤ .ofReal ε := by
  filter_upwards [h.eventually_loss e (half_pos p), self_mem_nhdsWithin] with θ small z a b s side eq m u
  have v : Cvx (θ • 𝐡).1 := Divisors.smul_mem (le_of_lt z) H.2
  have same := sub_eq_of_eq_add' eq
  obtain ⟨c, mem, unit⟩ := Y.exists_central v
  have near := (abs_dim_le (h.isOver · |>.finite)).trans (small a b c side eq (same ▸ mem) unit)
  have k : Kernels M a (θ • 𝐡) (ε / 2) := fun s m u => by
    have := small a b s side eq (same ▸ m) u
    rw [h.loss_eq] at this; rw [← eq]; linarith [reach_le_right (a := a) (s := s) (h.isOver b).finite]
  have := h.space a
  have l := Free.le_Rk_of_lim L (ρ := dim M a - ε / 2) (W := (Free.act L a b (Y.seq s)).range) (fun q => Submodule.fg_range (mul M a b (s q)).hom)
    (fun y h => by choose x e using h; exact ⟨_, (Free.act_lim L m (Free.seq_mem m (same ▸ v)) x).trans (congrArg _ (funext e))⟩) fun x l =>
      ((((tendsto_mk₃ (Y.fn <| s ·)).const_mul (dim M a)).sub_const (ε / 2)).eventually_const_le (by rwa [← seq_apply, isUnit_iff_rank.1 u, _root_.mul_one])).mono fun q l =>
        l.trans (sub_le_iff_le_add.2 (eq ▸ k.le (h.isOver a) v (same ▸ m q)))
  have e := congrArg ENNReal.toReal (Rk.add_of_le (le_top (a := (Free.act L a b (Y.seq s)).range)) bot_le)
  have fin {U V : Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj b)} : Rk U V ≠ ⊤ := ne_top_of_le_ne_top (Rk_ne_top Module.Finite.fg_top V) (Rk.mono_left le_top)
  rw [ENNReal.toReal_add fin fin] at e
  replace e := e.trans (tendsto_nhds_unique (L.tendsto_dim _) tendsto_const_nhds)
  rw [ENNReal.le_ofReal_iff_toReal_le fin p.le]; linarith [(abs_le.1 near).1]

variable (reg : IsRegular M)
include reg

theorem loss_double (p : IsPencil Y u) (x : Cvx a.1) (y : Cvx b.1) : loss M (a + u + u) (b + u + u) s ≤ 2 * loss M (a + u) (b + u) s + loss M a b s := by
  obtain ⟨c, z, δ, div⟩ := p
  have := h.space
  have fin a := (h.isOver a).finite
  have le : Rk ⊤ (mul M (a + u + u) (b + u + u) s).hom.range ≤ ∑ _ : Fin 2, Rk ⊤ (mul M (a + u) (b + u) s).hom.range := by
    rw [← Yoneda.isFed reg div (a := b + u) (by rwa [add_sub_cancel_right]) c rfl]
    refine (Rk.iSup_le_sum ..).trans (Finset.sum_le_sum fun j _ => ?_)
    let f := Shifted.central M u (Y.all.cen u (z j))
    refine le_trans (Rk.mono (Submodule.map_top _).ge ?_) (Rk.map_le (f.app (b + u) (b + u + u)) ..)
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨f.app _ _ v, by rw [mul, add_sub_add_right_eq_sub]; exact (f.comm rfl rfl _ v).symm⟩
  replace le := ENNReal.toReal_mono (by simp [ENNReal.mul_ne_top, Rk_finite]) le
  rw [ENNReal.toReal_sum fun _ _ => Rk_finite _ _, Fin.sum_univ_two, coker_eq (fin _), coker_eq (fin _)] at le
  simp only [h.loss_eq]
  linarith [div.pencil reg x c, div.pencil reg y c, reach_le_left (b := b) (s := s) (fin a)]

theorem loss_pow (p : ∀ i, IsPencil Y (2 ^ i • u)) (x : Cvx a.1) (y : Cvx b.1) (l : ∀ e ∈ [0, u], loss M (a + e) (b + e) s ≤ η) (i) :
    loss M (a + 2 ^ i • u) (b + 2 ^ i • u) s ≤ 2 * 2 ^ i * η := by
  have z : loss M a b s ≤ η := by simpa using l 0
  refine le_trans ?_ (sub_le_self _ (le_trans (by unfold loss; positivity) z))
  induction i with
  | zero => rw [pow_zero, one_smul]; linarith [l u (by simp)]
  | succ i ih => rw [pow_succ, mul_two, add_smul, ← add_assoc, ← add_assoc, pow_succ]; linarith [loss_double (s := s) h reg (p i) x y]

theorem IsTied.generic (t : IsTied N k E) (zero : 0 ∈ E) (p : ∀ i, IsPencil Y (2 ^ i • u)) (q : ∀ i, IsPencil Y (2 ^ i • w)) (c : ∀ e ∈ E, Cvx (a + e).1) (cv : Cvx (b - a).1)
    (l : ∀ e ∈ E, ∀ x ∈ [0, u], ∀ y ∈ [0, w], loss M (a + (e + x + y)) (b + (e + x + y)) s ≤ η) (i) :
    loss (Y := Y) (GradedSubmodules.quot N) (a + 2 ^ i • (u + w)) (b + 2 ^ i • (u + w)) s ≤ (2 ^ i) ^ 2 * (4 * (k + 1) * η) := by
  refine (t.loss_le h (η := 2 * 2 ^ i * (2 * 2 ^ i * η)) zero fun e m => ?_).trans_eq (by ring)
  have up : Cvx (b + e).1 := (show b - a + (a + e) = b + e by abel) ▸ cv.add (c e m)
  have eq a : a + 2 ^ i • (u + w) + e = a + e + 2 ^ i • w + 2 ^ i • u := by module
  rw [eq, eq]
  refine loss_pow h reg p ((c e m).add (q i).1) (up.add (q i).1) (fun x n => ?_) i
  have : Cvx x.1 := by simp at n; obtain rfl | rfl := n; exacts [(convex P).Convex.zero_mem, by simpa using (p 0).1]
  rw [add_right_comm (a + e), add_right_comm (b + e)]
  exact loss_pow h reg q ((c e m).add this) (up.add this) (by simpa only [add_assoc] using l e m x n) i

theorem IsTied.isThick {F : Type} [OpField F] [Consts Y.C F] [Serves Y.C F] {S : Yoneda.Exchange Y.C F} {T : NearSectionPair H S} {B : Ground} {A : B.Tame tripleUltrafilter}
    {Z : Sites T A} {o} {Q : Y.Mod H} {L : Flat fun _ => Q} {w : ℝ} (t : IsTied N k E) (zero : 0 ∈ E) (fin : E.Finite) (pencils : T.HasPencils) (big : X.IsBig H) (far : Cvx (o - T.deg 1).1)
    (cv : ∀ e ∈ E, Cvx (o + e).1) (pos : 0 < w) (taut : IsTaut Q) (same : ∀ a, dim Q a = w * dim (GradedSubmodules.quot N) a)
    (R : ∀ a : Deg H, Cvx a.1 → Z.Row L (a + o) ⌈T.limit Q (a + o)⌉₊) : (Sites.inner R).IsThick := by
  refine Sites.isThick R (r := (T.limit Q <| · + o)) (fun a c => ((R a c).generates.limit_eq _).symm) (fun _ => rfl) (fun c _ ε p => ?_) fun c _ ε p => taut.eventually_onto L c p
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt p (w * (4 * (k + 1)))
  filter_upwards [self_mem_nhdsWithin, fin.eventually_all.2 fun e _ => (List.finite_toSet [0, T.deg (1, 0)]).eventually_all.2 fun x _ =>
    (List.finite_toSet [0, T.deg (0, 1)]).eventually_all.2 fun y _ => h.eventually_loss (c + (o + (e + x + y))) q] with θ (z : 0 < θ) l a b side eq x
  have y : Cvx (b - a).1 := sub_eq_of_eq_add' eq ▸ Divisors.smul_mem z.le H.2
  obtain ⟨s, mem, unit⟩ := Y.exists_central y
  have lim a (c : Cvx (Subtype.val a)) := (((R a c).generates.tendsto_dim (R a c).1.1).mono_right (congrArg nhds ((R a c).generates.limit_eq _)).ge).comp
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have each (i : ℕ) : IsPencil Y (2 ^ i • T.deg (1, 0)) ∧ IsPencil Y (2 ^ i • T.deg (0, 1)) := by
    have key {v v'} (p : T.HasPencil v) (e : v' = v) (z : 0 ≤ v') : IsPencil Y (T.deg v') := ⟨T.isConvex z, let ⟨x, δ, _, k, _⟩ := p; ⟨![1, x], δ, e ▸ k⟩⟩
    simp only [← map_nsmul]
    exact (pencils (t := 2 ^ i) (by positivity)).imp (key · (by simp) (by simp [Prod.le_def])) (key · (by simp) (by simp [Prod.le_def]))
  refine le_of_tendsto' ((lim a x).sub (lim b (sub_add_cancel b a ▸ y.add x))).abs fun i => le_trans ?_ small.le
  have := t.generic (a := a + o) (b := b + o) (s := s) h reg zero (each · |>.1) (each · |>.2) (fun e m => add_assoc a o e ▸ x.add (cv e m)) (by simpa using y) (fun e m x i y j => by
    rw [add_assoc a, add_assoc b]; exact l e m x i y j _ _ _ (side.imp (congrArg (· + _)) (congrArg (· + _))) (by rw [eq]; abel) (by simpa using mem) unit) i
  rw [← map_add, ← map_nsmul, show 2 ^ i • (((1, 0) : ℝ × ℝ) + (0, 1)) = (((2 ^ i : ℕ) : ℝ), ((2 ^ i : ℕ) : ℝ)) by simp] at this
  rw [Function.comp, Function.comp, ← sub_div, abs_div, abs_sq, div_le_iff₀ (by positivity), same, same, ← mul_sub, abs_mul, abs_of_pos pos]
  grw [abs_dim_le (s := s) fun a => ((h.isOver a).quot (GradedSubmodules.proj N) (Rk.eq_zero (N.1 a).range_mkQ.ge)).finite, this]; push_cast; linarith

end

open Products.Lat Products.Generic

variable {F : Products.Lat.Frame ι X H} {W : Stage F}

def shifts (r : Presented W) (s t : ℚ≥0) (n : ι) : Set (Deg H) := letI c := F.deg (Dir.two.by t) n + (F.deg (Dir.one.by s) n + (r.u none).shift n)
  insert 0 (insert c (.range fun i => c - (r.u (some i)).shift n))

theorem finite_shifts (r : Presented W) (s t n) : (shifts r s t n).Finite := ((Set.finite_range _).insert _).insert _

theorem isTied_relations (r : Presented W) (s t n) : IsTied (relations r s t n) ((F.r₂ + 1) * ((F.r₁ + 1) * (r.k + 1))) (shifts r s t n) := by
  have step (x : F.Axis) (t) {N : W.Sub} {k E} (h : IsTied (N n) k {e | F.deg (x.i.by t) n + e ∈ E}) : IsTied (divide x t N n) ((x.r + 1) * k) E := by
    simpa only [divide, Finset.inf_apply, Finset.card_fin] using! IsTied.inf (fun j => h.comap ((W.vertex x t j).endo.u n)) .univ
  refine step F.second t (step F.first s (IsTied.comap ?_ ((r.u none).u n)))
  simpa only [Presented.base, Finset.sup_apply, Finset.card_fin] using! isTied_images (fun i => (r.u (some i)).u n)
    (E := {e | F.deg (Dir.two.by t) n + (F.deg (Dir.one.by s) n + ((r.u none).shift n + e)) ∈ shifts r s t n}) (.inr (.inl (by simp))) (fun i => .inr (.inr ⟨i, by abel_nf⟩)) .univ

theorem exists_modulus [NeZero d] (W : Stage F) {μ : ℝ} (pos : μ ∈ Set.Ioc 0 1) (K : ℝ) : ∃ m : ℝ, ∃ κ > (0 : ℝ), ∀ᶠ n in F.𝒰, ∀ θ ∈ Set.Ioc (0 : ℝ) 1, ∀ a b : Deg H,
    Cvx (a - (2 * μ) • F.deg 1 n).1 → Cvx (K • F.deg 1 n - a).1 → Cvx (b - a).1 → Cvx (θ • μ • F.deg 1 n - (b - a)).1 →
    ∀ s ∈ (W.Y n).all.sec ↑(b - a), IsUnit s → loss (W.M n) a b s ≤ m * θ ^ κ * W.unit n := by
  obtain ⟨C, C0, coker⟩ := Near.Second.exists_cokernels X H (K / μ)
  obtain ⟨κ, ⟨k0, k1⟩, tame⟩ := (Eventually.and (Ioc_mem_nhdsGT one_pos) (W.eventually_kernels (|K| + 1))).exists
  obtain ⟨m, m0, tame⟩ := ((eventually_ge_atTop 0).and tame).exists
  refine ⟨m + 2 * C * m, κ, k0, tame.mono fun n h θ i a b lo hi cv short s mem unit => ?_⟩
  have U := F.convex_deg 1 n; have u0 := W.pos n; have ⟨μ0, μ1⟩ := pos; have θ0 := i.1
  have fin a := ((W.isTame.plain n).isOver a).finite
  have add {x y : Deg H} {t : ℝ} (c : Cvx x.1) (p : 0 ≤ t) (e : y = x + t • F.deg 1 n) : Cvx y.1 := Near.Second.convex_of c U p e
  have zero : Cvx (0 : Deg H).1 := (convex P).Convex.zero_mem
  have K0 := le_abs_self K
  have ker := (h a (add lo (t := 2 * μ) (by positivity) (by module)) (add hi (t := |K| + 1 - K) (by linarith) (by module))).2 θ θ0 (b - a)
    (add short (t := θ * (1 - μ)) (by bound) (by module)) s mem unit
  obtain ⟨c, o, inv⟩ := (W.Y n).exists_central short
  have scale (x : ℝ) : (K / μ + x) • μ • F.deg 1 n = (K + x * μ) • F.deg 1 n := by rw [smul_smul, add_mul, div_mul_cancel₀ _ μ0.ne']
  have := coker (Near.Second.sheafAt W n) (a := b - θ • μ • F.deg 1 n) (u := μ • F.deg 1 n) (B := m * W.unit n) (Divisors.smul_mem μ0.le U)
    (add (x := b - a + (a - (2 * μ) • F.deg 1 n)) (cv.add lo) (t := μ * (1 - θ)) (by have := i.2; bound) (by module))
    (add (x := K • F.deg 1 n - a + (θ • μ • F.deg 1 n - (b - a))) (hi.add short) le_rfl (by rw [← add_zero (K / μ), scale]; module)) i (by positivity)
    (fun x p q => (h x p (add q (t := |K| + 1 - K - μ) (by linarith) (by rw [scale]; module))).1)
    ((h (μ • F.deg 1 n) (Divisors.smul_mem μ0.le U) (add zero (t := |K| + 1 - μ) (by linarith [abs_nonneg K]) (by module))).2 θ θ0 _ (add zero (t := θ * (1 - μ)) (by bound) (by module)))
    (s * c) (by simpa using (W.Y n).all.mul mem o) (unit.mul inv)
  rw [Near.Second.coker, sub_add_cancel] at this; rw [add_sub_cancel] at ker
  have le : reach (W.M n) (b - θ • μ • F.deg 1 n) b (s * c) ≤ reach (W.M n) a b s := by
    refine ENNReal.toReal_mono (Rk_row_ne_top (fin b) _ _) (Rk.mono_left ?_)
    rintro _ ⟨v, rfl⟩
    exact ⟨_, congr($(FormsAsCovers.Tests.Filtration.act_of (W.M n) (a := b - θ • μ • F.deg 1 n) (b := a) (by convert o using 2; dsimp; abel) mem) v)⟩
  rw [loss_eq (fin a) (fin b)]
  linear_combination ker + this + le + C * m * W.unit n * Real.self_le_rpow_of_le_one θ0.le i.2 k1

end FormsAsCovers.Summit.Prime.Ends
