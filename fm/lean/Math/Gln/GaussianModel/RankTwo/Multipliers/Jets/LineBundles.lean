import Gln.GaussianModel.RankTwo.Multipliers.Jets.EvenRoots
import Gln.GaussianModel.RankTwo.Multipliers.Jets.BaseChangeHulls

noncomputable section
namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology RankTwoForms

variable {I : Type} {Ω Ω' : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] [∀ n, Tensor (Ω' n)] [∀ n, Complete (Ω' n)]
  {𝓕 : Varieties Ω (Fin 2)} {𝓖 : Varieties Ω' (Fin 2)} {X Y : ∀ n, Sys (Ω n)} {a : Fin 2 → ℝ} {Λ : ℝ}

omit [∀ n, Complete (Ω n)] in
private theorem hull_of_eventuallyEq (e : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : 𝓕.hull X Λ = 𝓕.hull Y Λ :=
  iInf_congr fun _ => 𝓕.lim_congr (e.mono fun _ h => by rw [h])

private theorem swallows_of_eventuallyEq {κ} (h : 𝓕.Swallows X κ) (e : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : 𝓕.Swallows Y κ :=
  have ⟨k, B, z, b, h⟩ := h
  ⟨k, B, z, b, fun Λ l => (hullIn_congr (e.mono fun n => congrArg (· * B n)) (.of_forall fun _ => rfl)).ge.trans (h Λ l)⟩

variable (𝓕) in
def Line (X : ∀ n, Sys (Ω n)) : Prop := ∃ F a b, 𝓕.Box F a ∧ ∀ l : ℕ, 0 < l →
  ∃ V E, 𝓕.Even V ((l : ℝ)⁻¹ • b) ∧ 𝓕.Even E 0 ∧ ∀ᶠ n in 𝓕.𝒰, V n ^ l * E n * F n = X n

theorem Box.line (x : 𝓕.Box X a) : 𝓕.Line X := ⟨X, a, 0, x, fun _ _ => ⟨1, 1, by simpa using .one, .one, by simp⟩⟩

theorem Growth.HasRoots.line (x : Growth.HasRoots 𝓕 X a) : 𝓕.Line X := ⟨1, 0, a, .one, fun l p => by
  obtain ⟨V, E, v, e, rfl⟩ := x l p
  exact ⟨V, E, v, e, by simp⟩⟩

theorem Rational.slow_line (x : 𝓕.Rational X) : ∀ᶠ k in 𝓕.slow, (𝓕.scale k).Line fun n => X n ^ k n :=
  (Growth.slow_roots x).mono fun _ h => h.line

theorem Rational.fixed_line {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω (Fin 2)} {X : Sys Ω} {u k : ℕ → ℕ} {t : ℝ} (x : V.family.Rational fun _ => X)
    (top : Tendsto u (hyperfilter ℕ) atTop) (h : Tendsto (fun n => (k n / u n : ℝ)) (hyperfilter ℕ) (𝓝 t)) : (V.family.scale u).Line fun n => X ^ k n :=
  (Growth.hasRoots_of_ray (𝓕 := V.family.scale u) (tendsto_natCast_atTop_atTop.comp top) (fun _ _ => x.fixed_ray top) h).line

namespace Line

theorem one : 𝓕.Line 1 := Box.one.line

theorem congr (x : 𝓕.Line X) (e : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : 𝓕.Line Y := by
  obtain ⟨F, a, b, f, h⟩ := x
  exact ⟨F, a, b, f, fun l p => (h l p).imp fun _ => .imp fun _ h => ⟨h.1, h.2.1, by filter_upwards [h.2.2, e] with _ using Eq.trans⟩⟩

theorem mul (x : 𝓕.Line X) (y : 𝓕.Line Y) : 𝓕.Line (X * Y) := by
  obtain ⟨F, a, b, f, x⟩ := x
  obtain ⟨F', a', b', f', y⟩ := y
  refine ⟨_, _, b + b', f.mul f', fun l p => ?_⟩
  obtain ⟨V, E, v, e, x⟩ := x l p
  obtain ⟨V', E', v', e', y⟩ := y l p
  refine ⟨V * V', E * E', by simpa using v.mul v', by simpa using e.mul e', ?_⟩
  filter_upwards [x, y] with n x y
  simp only [Pi.mul_apply, ← x, ← y, mul_pow]; ac_rfl

theorem pow (x : 𝓕.Line X) (m : ℕ) : 𝓕.Line (X ^ m) := by
  induction m with
  | zero => simpa using one
  | succ m h => simpa [pow_succ] using h.mul x

theorem exists_roots (x : 𝓕.Line X) : ∃ P F a b, Growth.HasRoots 𝓕 P b ∧ 𝓕.Box F a ∧ ∀ᶠ n in 𝓕.𝒰, (P * F) n = X n := by
  obtain ⟨F, a, b, f, x⟩ := x
  obtain ⟨P, p, e⟩ := Growth.exists_compatible x
  exact ⟨P, F, a, b, p, f, e⟩

theorem even (x : 𝓕.Line X) : 𝓕.Even X (𝓕.deg X) := by
  obtain ⟨P, F, a, b, p, f, e⟩ := x.exists_roots
  have := (p.even.mul f.even).congr e
  rwa [this.deg_eq]

theorem rational (x : 𝓕.Line X) : 𝓕.Rational X := x.even.rational

theorem «over» (x : 𝓕.Line X) : 𝓕.Over X := x.even.over

theorem map (x : 𝓕.Line X) (e : Changes 𝓕 𝓖) : 𝓖.Line (e.sys X) := by
  obtain ⟨F, a, b, f, x⟩ := x
  refine ⟨_, a, b, e.box f, fun l p => ?_⟩
  obtain ⟨V, E, v, z, x⟩ := x l p
  refine ⟨_, _, e.even v, e.even z, e.filter_eq ▸ ?_⟩
  filter_upwards [x, v.over, z.over, f.even.over] with n x v z f
  have le := (𝓕.term n).le
  simp only [Changes.sys, Change.sys, ← x, Sys.map_mul _ le ((v.pow l).mul z) f, Sys.map_mul _ le (v.pow l) z, Sys.map_pow _ le v]

theorem hull_eq (x : 𝓕.Line X) (l : 0 ≤ Λ) : 𝓕.hull X Λ = min (𝓕.vol (𝓕.cls X)) Λ := by
  obtain ⟨P, F, a, b, p, f, e⟩ := x.exists_roots
  rw [← cls_congr e, ← p.hull_mul_box f l, hull_of_eventuallyEq e]

end Line

variable (𝓕) in
structure Frame where
  sys : ∀ n, Sys (Ω n)
  κ : I → ℝ
  isPad : 𝓕.IsPad sys κ 1
  swallows : 𝓕.Swallows sys κ
  «over» (n) : (sys n).Over (𝓕.const n) (𝓕.field n)
  split : ∀ δ > 0, ∃ (T F : _) (t : ℝ), t ≤ δ ∧ 𝓕.IsPad T κ (fun _ => t) ∧ 𝓕.Box F (fun _ => 1 - t) ∧ ∀ᶠ n in 𝓕.𝒰, T n * F n = sys n

namespace Frame
variable (T : 𝓕.Frame)

theorem line : 𝓕.Line T.sys := T.isPad.box.line

structure Counts (X : ∀ n, Sys (Ω n)) : Prop where
  line : 𝓕.Line X
  hull {Λ : ℝ} : 0 ≤ Λ → 𝓕.hullIn (T.sys * X) T.κ Λ = min (𝓕.vol (𝓕.cls (T.sys * X))) Λ

@[simps] def map (e : Changes 𝓕 𝓖) : 𝓖.Frame where
  sys := e.sys T.sys
  κ := T.κ
  isPad := e.isPad T.isPad T.swallows
  swallows := e.absorbs_baseChange T.line.over T.isPad.unit_pos T.swallows
  «over» n := (T.over n).map (e.term n).toPartialFieldEmb (𝓕.term n).le (fun _ => (e.term n).const) fun _ => (e.term n).field
  split δ d := by
    obtain ⟨P, F, t, l, p, f, h⟩ := T.split δ d
    refine ⟨_, _, t, l, e.isPad p (.of_mul (swallows_of_eventuallyEq T.swallows (h.mono fun _ => .symm)) p.box.even.over f.even.over p.unit_pos), e.box f, ?_⟩
    filter_upwards [e.sys_mul p.box.even.over f.even.over, e.filter_eq ▸ h] with n a b using a.symm.trans (congrArg (e.term n).sys b)

def Computes (X : ∀ n, Sys (Ω n)) : Prop := ∀ Λ ≥ 0, 𝓕.hullIn (T.sys * X) T.κ Λ = 𝓕.hull (T.sys * X) Λ

variable {T}

theorem Computes.counts (h : T.Computes X) (x : 𝓕.Line X) : T.Counts X := ⟨x, fun l => (h _ l).trans ((T.line.mul x).hull_eq l)⟩

theorem Counts.computes (h : T.Counts X) : T.Computes X := fun _ l => (h.hull l).trans ((T.line.mul h.line).hull_eq l).symm

theorem computes_iff (e : ∀ᶠ n in 𝓕.𝒰, (T.sys * X) n = Y n) : T.Computes X ↔ ∀ Λ ≥ 0, 𝓕.hullIn Y T.κ Λ = 𝓕.hull Y Λ := by
  simp only [Computes, hullIn_congr e (.of_forall fun _ => rfl), hull_of_eventuallyEq e]

theorem Computes.congr (h : T.Computes X) (e : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : T.Computes Y :=
  (computes_iff (Y := T.sys * Y) (e.mono fun n => congrArg (T.sys n * ·))).1 h

theorem Counts.congr (h : T.Counts X) (e : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : T.Counts Y := (h.computes.congr e).counts (h.line.congr e)

theorem computes_map (e : Changes 𝓕 𝓖) (x : 𝓕.Over X) : (T.map e).Computes (e.sys X) ↔ T.Computes X :=
  (computes_iff ((e.sys_mul T.line.over x).mono fun _ h => h.symm)).trans <| forall₂_congr fun _ l => by
    rw [show (T.map e).κ = T.κ from rfl, e.hullIn (T.line.over.mul x) T.isPad.unit_pos l, e.hull (T.line.over.mul x) l]

theorem counts_map (e : Changes 𝓕 𝓖) (x : 𝓕.Line X) : (T.map e).Counts (e.sys X) ↔ T.Counts X :=
  ⟨fun h => ((computes_map e x.over).1 h.computes).counts x, fun h => ((computes_map e x.over).2 h.computes).counts (x.map e)⟩

end Frame

variable {α : Type} [Countable α]

theorem exists_computes_map (e : Changes 𝓕 𝓖) {X : α → ∀ n, Sys (Ω' n)} (x : ∀ j, 𝓖.Over (X j)) : ∃ T : 𝓕.Frame, ∀ j, (T.map e).Computes (X j) := by
  classical
  choose B b root using Stable.exists_roots 𝓕 (a := fun _ => 1) fun _ => one_pos
  have w (j) := (b j).even.over
  obtain ⟨Z, z, s⟩ := exists_swallows (Over.one (𝓕 := 𝓕))
  obtain ⟨O, κ, o, pos, ab, h⟩ := Jets.exists_base_map e (B := Option.elim' (B 0 * Z) B) (X := Sum.elim (e.sys <| B ·) (e.sys (B 0) * X ·))
    (Sum.rec (fun j => e.over (w j)) fun j => (e.over (w 0)).mul (x j)) (Option.rec ((w 0).mul z) w)
  have pad (j) : 𝓕.IsPad (O * B j) κ fun _ => 1 / 2 ^ j := by
    have l : 0 ≤ ∏ _i : Fin 2, (1 / 2 ^ j : ℝ) := by positivity
    refine ⟨fun _ => by positivity, pos, by simpa using o.mul (b j), ?_, ab (some j)⟩
    rw [← e.hullIn (o.even.over.mul (w j)) pos l, hullIn_congr (e.sys_mul o.even.over (w j)) (.of_forall fun _ => rfl)]
    exact (h (.inl j) _ l).trans (((e.box (b j)).hull_eq l).trans (min_self _))
  obtain ⟨T, t, eq⟩ : ∃ T : ∀ n, Sys (Ω n), (∀ n, (T n).Over (𝓕.const n) (𝓕.field n)) ∧ ∀ᶠ n in 𝓕.𝒰, (O * B 0) n = T n :=
    ⟨fun n => if ((O * B 0) n).Over (𝓕.const n) (𝓕.field n) then (O * B 0) n else 1, fun n => by dsimp only; split_ifs with h; exacts [h, .one],
      Eventually.mono (o.even.over.mul (w 0)) fun _ h => by simp only [h, ↓reduceIte]⟩
  have p : 𝓕.IsPad (O * B 0) κ 1 := by simpa [Pi.one_def] using pad 0
  refine ⟨⟨T, κ, ⟨p.pos, pos, p.box.congr eq, (hullIn_congr eq (.of_forall fun _ => rfl)).symm.trans p.full, fun ε h => ?_⟩,
    swallows_of_eventuallyEq (s p (by simpa [mul_assoc] using ab none)) (by rwa [mul_one]), t, fun δ d => ?_⟩, fun j => ?_⟩
  · filter_upwards [p.absorbed ε h, eq] with n h e using e ▸ h
  · obtain ⟨j, l⟩ := exists_pow_lt_of_lt_one d one_half_lt_one
    refine ⟨_, B j ^ (2 ^ j - 1), _, by simpa using l.le, pad j, ?_, ?_⟩
    · convert Stable.box_pow (b j) _ using 2
      simp; field_simp
    · filter_upwards [root j, eq] with n r e
      simp only [← e, Pi.mul_apply, Pi.pow_apply, r]
      rw [mul_assoc, mul_pow_sub_one (by positivity)]
  · refine (Frame.computes_iff (Y := e.sys O * (e.sys (B 0) * X j)) ?_).2 fun Λ l => (h (.inr j) Λ l).trans ?_
    · filter_upwards [e.sys_mul o.even.over (w 0), e.filter_eq ▸ eq] with n a b
      exact (congrArg (· * X j n) ((congrArg (e.term n).sys b).symm.trans a)).trans (mul_assoc ..)
    · have y := (e.over (w 0)).mul (x j)
      have z := (e.box o).even
      rw [Sum.elim_inr, mul_comm (e.sys O), ← hullOver_univ y l, ← hullOver_univ (y.mul z.over) l, hullOver_mul_eq y z.rational (fun i _ => congrFun z.deg_eq i) l]

theorem exists_computes {X : α → ∀ n, Sys (Ω n)} (x : ∀ j, 𝓕.Over (X j)) : ∃ T : 𝓕.Frame, ∀ j, T.Computes (X j) := by
  let e : Changes 𝓕 𝓕 := { term _ := .refl _ }
  exact (exists_computes_map e fun j => e.over (x j)).imp fun _ h j => (Frame.computes_map e (x j)).1 (h j)

theorem exists_frame {α : Type} [Countable α] {X : α → ∀ n, Sys (Ω n)} (x : ∀ j, 𝓕.Line (X j)) : ∃ T : 𝓕.Frame, ∀ j, T.Counts (X j) :=
  (exists_computes fun j => (x j).over).imp fun _ h j => (h j).counts (x j)

theorem exists_frame_map (e : Changes 𝓕 𝓖) {α : Type} [Countable α] {X : α → ∀ n, Sys (Ω' n)} (x : ∀ j, 𝓖.Line (X j)) :
    ∃ T : 𝓕.Frame, ∀ j, (T.map e).Counts (X j) := (exists_computes_map e fun j => (x j).over).imp fun _ h j => (h j).counts (x j)

end Maass.Varieties
