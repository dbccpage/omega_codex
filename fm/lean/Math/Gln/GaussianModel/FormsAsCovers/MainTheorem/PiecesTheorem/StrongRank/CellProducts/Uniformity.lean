import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.CellProducts.HallCondition
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.CellProducts.ModelRestriction

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Set
open Weak (ample isConvex_of_ample)
open Robustness.Values (Bed IsUniform)

variable {B : Ground} {P : Type} [Limit.Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {a b u : Deg H} {θ ω D : ℝ} {m : ℕ}

local notation "𝐡" => Tests.Space.polar H

structure CellChoice (f : Y.C →ₒ B.E) (c : B.Cell tripleUltrafilter) where
  V : c.Cover
  [consts (m : ℕ) : Consts Y.C (Op (c.Λ m).L)]
  plain (m : ℕ) : V.cell.IsEven f m
  C (m : ℕ) : Weak.Conversion Y (Op (c.Λ m).L)

variable {f : Y.C →ₒ B.E} {c : B.Cell tripleUltrafilter} (O : CellChoice f c)

theorem CellChoice.nonempty (mem : ∀ x, f x ∈ B.consts) : Nonempty (CellChoice f c) := by
  obtain ⟨V⟩ : Nonempty c.Cover := inferInstance
  choose i k using fun m => V.cell.exists_even m mem
  exact ⟨V, k, fun _ => Classical.arbitrary _⟩

abbrev CellChoice.𝕋 (m) := let _ := O.consts m; (O.C m).copier

abbrev CellChoice.φ (m) : Op (c.Λ m).L →+* (O.𝕋 m).base.C := let _ := O.consts m; (O.C m).into

abbrev CellChoice.χ (m) := let _ := O.consts m; (O.C m).χ

namespace Inner
variable (R : Inner Y H A)

abbrev length (a : Deg H) := Mx.rk (R.act a a 1)

def Loses (c : B.Cell tripleUltrafilter) (m : ℕ) (a u : Deg H) (ω : ℝ) : Prop := ∀ s, Joins a (a + u) s → IsUnit (Y.seq s) → R.length a ≤ Mx.rk (R.on c m a (a + u) s) + ω

structure IsSound (f : Y.C →ₒ B.E) : Prop where
  big : X.IsBig H
  thick : R.IsThick
  based : R.IsBased f
  size : ∃ C ≥ (0 : ℝ), ∀ a : Deg H, Limit.IsConvex a.1 → R.n a ≤ C * (R.length a + 1)

variable (h : B.SplitsAt tripleUltrafilter)

def IsAction (c : B.Cell tripleUltrafilter) (m) [Consts Y.C (Op (c.Λ m).L)] : Prop := ∃ x y z w, (Weak.Action.mk (j := emb Y.C (Op (c.Λ m).L)) R.n (R.rows h c m) x y z w).n = R.n

variable {R h} in
abbrev IsAction.get [Consts Y.C (Op (c.Λ m).L)] (k : R.IsAction h c m) : Weak.Action (ample H) (emb Y.C (Op (c.Λ m).L)) :=
  ⟨R.n, R.rows h c m, k.fst, k.snd.fst, k.snd.snd.fst, k.snd.snd.snd.fst⟩

structure Source (f : Y.C →ₒ B.E) (L : B.Cell tripleUltrafilter → ℕ → Deg H → Deg H → ℝ → Prop) : Prop where
  big : X.IsBig H
  size : ∃ C ≥ (0 : ℝ), ∀ a : Deg H, Limit.IsConvex a.1 → R.n a ≤ C * (R.length a + 1)
  thin (c : B.Cell tripleUltrafilter) (e : Deg H) {ε : ℝ} : 0 < ε → ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ a, ample H a → a + θ • 𝐡 = e → ∀ m, L c m a (θ • 𝐡) ε
  cut {c : B.Cell tripleUltrafilter} (V : c.Cover) {m : ℕ} [Consts Y.C (Op (c.Λ m).L)] : V.cell.IsEven f m → R.IsAction h c m ∧ ∃ k : R.IsAction h V.cell m,
    Weak.Cut k.get ((V.piece m).map od) (moveHom inward) (R.rows h c m) ∧ ∀ {a u : Deg H} {r ω}, ample H a → Limit.IsConvex u.1 → L V.cell m a u r → 0 ≤ ω →
      (r < ω → k.get.Generates a u ω) ∧ (R.length (a + u) ≤ R.length a + ω → (R.rows h c m).Kernels a u (V.k * (3 * r + ω)))

def IsFed (f : Y.C →ₒ B.E) : Prop := ∃ L, ∀ h, R.Source h f L

variable {R} {L : B.Cell tripleUltrafilter → ℕ → Deg H → Deg H → ℝ → Prop}

theorem IsSound.source (S : R.IsSound f) : R.Source h f R.Loses := ⟨S.big, S.size, fun c e _ p => (S.thick.eventually h c e p).mono fun _ k a g o => (k a g (.inr o)).2, fun {c} V m _ plain =>
  let W := action (c := c) h S.thick S.based (V.isEven plain); let U := action (c := V.cell) h S.thick S.based plain
  ⟨⟨W.smul, W.const, W.upper, W.lower, rfl⟩, ⟨U.smul, U.const, U.upper, U.lower, rfl⟩, cut h S.thick S.based V plain, fun g cv k z =>
    ⟨fun l => generates (c := V.cell) h S.thick S.based plain (V.diffuse m) g cv l k z, le_rk_of_box h S.thick S.based V plain V.cell (V.diffuse m).rank g cv z k⟩⟩⟩

instance : Coe (R.IsSound f) (R.IsFed f) := ⟨fun S => ⟨_, (S.source ·)⟩⟩

variable {h} in
theorem Source.under {Z : X.Over} (u : CompatibleModelChange Z Y) (S : R.Source h f L) (mem : ∀ x, f x ∈ B.consts) : (R.under u).Source h (f.comp u.j) L := by
  have len a : (R.under u).length a = R.length a := congrArg Mx.rk (R.under_one u)
  refine ⟨S.big, by simpa only [len] using S.size, S.thin, fun {c} V m _ plain => ?_⟩
  obtain ⟨_, even⟩ := V.cell.exists_even m mem
  let U : Weak.Under (Op (c.Λ m).L) Z Y := ⟨u.c, u.same, fun x => sub_eq_zero.1 (norm_eq_zero.1 ((norm_hom ev _).symm.trans (norm_eq_zero.2 ((map_sub ..).trans (sub_eq_zero.2
    ((plain x ⟨_, B.mem_seqs.2 fun _ => B.le (mem (u.j x))⟩ rfl).symm.trans (even (u.j x) _ rfl)))))))⟩
  obtain ⟨x, y, cut, all⟩ := S.cut V even
  let W := x.get.restrict U; let T := y.get.restrict U
  exact ⟨⟨W.smul, W.const, W.upper, W.lower, rfl⟩, ⟨T.smul, T.const, T.upper, T.lower, rfl⟩, cut.restrict U, fun g cv k z =>
    (all g cv k z).imp (fun k l => (k l).restrict U) fun k l => (k (by rwa [len, len] at l)).under U⟩

section
variable (S : R.Source h f L)

abbrev Source.low (m) := let _ := O.consts m; (S.cut O.V (O.plain m)).1.get

abbrev Source.high (m) := let _ := O.consts m; (S.cut O.V (O.plain m)).2.fst.get

variable {h} in
include S in
theorem Source.exists_bound (V : ℝ) : ∃ D > 0, ∀ a, ample H a → R.length a ≤ V → (R.n a + 1) ^ 2 * R.length a ≤ D := let ⟨C, z, k⟩ := S.size
  ⟨(C * (|V| + 1) + 1) ^ 2 * (|V| + 1), by positivity, fun a g l => by
    have := Mx.rk_nonneg (R.act a a 1); replace l := l.trans (le_abs_self V); grw [k a (isConvex_of_ample g), l]; exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)⟩

theorem fits_self (m) : let _ := O.consts m; (O.C m).Fits (S.high O h m) := let _ := O.consts m; ⟨fun {a ε} g p => Eventually.frequently <| by
  filter_upwards [S.thin O.V.cell a (half_pos p), (ample H).down g, self_mem_nhdsWithin] with θ k low z
  exact (((S.cut O.V (O.plain m)).2.snd.2 low (u := θ • 𝐡) (Limit.Divisors.smul_mem (le_of_lt z) H.2) (k _ low (sub_add_cancel ..) m) p.le).1 (half_lt_self p)).map _⟩

def newRows (m) : Weak.Rows (O.𝕋 m).base.C (ample H) R.n (O.𝕋 m).base.all.sec :=
  let _ := O.consts m; have := fits_self O h S m; (S.cut O.V (O.plain m)).2.snd.1.rows (O.C m) S.big

theorem kernels_new (g : ample H a) (cv : Limit.IsConvex u.1) (dom : ∃ δ > (0 : ℝ), δ • H.1 ≤ u) (p : θ ∈ Ioc 0 1) (pos : 0 < D) (size : (R.n a + 1) ^ 2 * R.length a ≤ D) (ω0 : 0 < ω)
    (small : 3 ^ d * θ * D ≤ ω) (thin : L O.V.cell m a ((θ + θ ^ 3) • u) ω) (e : a + θ • u = b) (first : R.length b ≤ R.length a + ω) (next : R.length (b + θ ^ 3 • u) ≤ R.length b + ω) :
    (newRows O h S m).Kernels b (θ ^ 3 • u) (O.V.k * (13 * ω)) := by
  subst e
  let _ := O.consts m; have := fits_self O h S m; have z := p.1
  have up := (ample H).add (v := θ • u) g (Limit.Divisors.smul_mem z.le cv)
  simp only [length, ← R.dim_rows h O.V.cell m g, ← R.dim_rows h O.V.cell m up,
    ← R.dim_rows h O.V.cell m ((ample H).add (v := θ ^ 3 • u) up (Limit.Divisors.smul_mem (by positivity) cv))] at size first next
  refine fun s n unit => ((S.cut O.V (O.plain m)).2.snd.1.kernels (O.C m) S.big ((O.C m).kernels _ S.big g cv dom z p.2 pos size ((((S.cut O.V (O.plain m)).2.snd.2
    (u := (θ + θ ^ 3) • u) g (Limit.Divisors.smul_mem (by positivity) cv) thin (by positivity : 0 ≤ 2 * ω)).1 (lt_two_mul_self ω0)).map _)) ω0.le next s n unit).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by dsimp only; linarith) (by positivity))

theorem hall {r} (g : ample H a) (cv : Limit.IsConvex u.1) (old : (R.rows h c m).Kernels a u r) (new : (newRows O h S m).Kernels a u r) (lt : r < ω) :
    Weak.StrongHallCondition (O.χ m) ((R.rows h c m).map (O.φ m)) a u ω :=
  let _ := O.consts m; have := fits_self O h S m
  (S.cut O.V (O.plain m)).2.snd.1.hall (O.C m) S.big (S.low O h m) rfl g cv (fun s n u => (old s n u).trans (by gcongr)) new lt

theorem tendsto_pos {φ : ℝ → ℝ} (k : Continuous φ) (z : φ 0 = 0) (p : ∀ x > 0, 0 < φ x) : Tendsto φ (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨(k.tendsto' _ _ z).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall p⟩

end

theorem IsFed.exists_uniform_strongHallCondition (S : R.IsFed f) (m) (g : ample H a) (p : 0 < ω) :
    ∃ δ > (0 : ℝ), ∀ x ∈ Icc (-δ) δ, ∀ θ ∈ Ioc 0 δ, Weak.StrongHallCondition (O.χ m) ((R.rows h c m).map (O.φ m)) (a + x • 𝐡) (θ • 𝐡) ω := by
  replace S := S.choose_spec h
  let _ := O.consts m; let W := S.low O h m
  obtain ⟨⟨ε, z, lt⟩, D, pos, size⟩ := And.intro (exists_pos_mul_lt p (7 * (O.V.k * 26 + 1))) (S.exists_bound (R.length a + ω))
  have le : ε ≤ (O.V.k * 26 + 1) * ε := le_mul_of_one_le_left z.le (by simp)
  obtain ⟨γ, γ0, near⟩ := Metric.eventually_nhds_iff.1 (W.tendsto_dim S.big g z)
  obtain ⟨θ, one, low, high, thin, few, small⟩ := (Eventually.and (Ioc_mem_nhdsGT one_pos) <| ((tendsto_pos (φ := (· ^ 3)) (by fun_prop) (by simp) fun _ _ => by positivity).eventually (W.lower g z)).and <|
    ((tendsto_pos (φ := (2 * · ^ 3)) (by fun_prop) (by simp) fun _ _ => by positivity).eventually (W.upper g z)).and <|
    have t := tendsto_pos (φ := fun x => x + x ^ 3) (by fun_prop) (by simp) fun _ _ => by positivity
    (t.eventually (S.thin O.V.cell a (mul_pos two_pos z))).and <| (t.eventually (Ioo_mem_nhdsGT γ0)).and <|
    (tendsto_pos (φ := (3 ^ d * · * D)) (by fun_prop) (by simp) fun _ _ => by positivity).eventually (Ioc_mem_nhdsGT (mul_pos two_pos z))).exists
  have θ0 := one.1; have δ0 := pow_pos θ0 3
  replace near {x} (l : -(θ + θ ^ 3) ≤ x) (k : x ≤ θ ^ 3) := @near x (by rw [Real.dist_0_eq_abs, abs_lt]; constructor <;> linarith [few.2])
  obtain ⟨⟨g₁, l₁⟩, g₂, l₂⟩ := And.intro (near le_rfl (by linarith)) (near (x := -θ ^ 3) (by linarith) (by linarith))
  simp only [W, R.dim_rows h c m g, R.dim_rows h c m g₁, R.dim_rows h c m g₂, abs_le] at l₁ l₂
  have new := kernels_new (m := m) (u := 𝐡) (b := a + (-θ ^ 3) • 𝐡) O h S g₁ H.2 ⟨1, one_pos, (one_smul ..).le⟩ one pos (size _ g₁ (by unfold length; linarith [l₁.2])) (mul_pos two_pos z) small.2
    (thin _ g₁ (by module) m) (by module) (by unfold length; linarith [l₁.1, l₂.2]) (by rw [show a + (-θ ^ 3) • 𝐡 + θ ^ 3 • 𝐡 = a by module]; unfold length; linarith [l₂.1])
  have := fits_self O h S m
  have same {a b : Deg H} (l : a.1 ≤ b.1) : Mx.rk ((newRows O h S m).act a b 1) = Mx.rk ((R.rows h c m).act a b 1) :=
    (congrArg Mx.rk ((S.cut O.V (O.plain m)).2.snd.1.one (O.C m) S.big l)).trans (Weak.Action.rk_map ..)
  have z2 := (S.big.smul (mul_pos two_pos δ0)).nonneg
  replace high := (high.2 1 (Y.all.one z2) isUnit_one).trans (add_le_add le_rfl le)
  have len x (i : x ∈ Icc (-θ ^ 3) (θ ^ 3)) := (near (by linarith [i.1]) i.2).2.trans le
  rw [show Over.lower a (θ ^ 3) = a + (-θ ^ 3) • 𝐡 by unfold Model.Over.lower; module] at low
  exact ⟨_, δ0, fun x i t j => hall O h S (near (by linarith [i.1]) i.2).1 (S.big.smul j.1).convex
    (Weak.Rows.Kernels.near S.big (fun s n u => (low.2 s n u).trans (add_le_add le_rfl le)) g₂ high len i j)
    (Weak.Rows.Kernels.near S.big (fun s n u => (new s n u).trans (add_le_add le_rfl (by linarith))) g₂
      (by rwa [Weak.Rows.dim, same le_rfl, same (le_add_of_nonneg_right z2)]) (by simpa only [Weak.Rows.dim, same le_rfl] using len) i j) (by linarith)⟩

abbrev bed (S : R.IsFed f) (m) : Bed H (O.𝕋 m) :=
  let _ := O.consts m; let W := ((S.choose_spec h).low O h m).map (O.C m).isCopy_into
  { R := (R.rows h c m).map (O.φ m), smul := W.smul, const := W.const, hall := fun _ g _ p => (S.exists_uniform_strongHallCondition O h m g p).imp fun _ => .imp_right fun k x i θ j => (k x i θ j).hall }

theorem Source.isFirm (S : R.Source h f L) {𝒰 : Ultrafilter ℕ} {p : ℕ → Deg H} {N : ℕ} {V : ℝ} (am : ∀ m, ample H (p m) ∧ ∃ δ > (0 : ℝ), δ • H.1 ≤ p m)
    (size : ∀ᶠ m in 𝒰, ∀ x ∈ Icc (1 / 2 : ℝ) N, R.length (x • p m) ≤ V)
    (deep : ∀ ω > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ᶠ m in 𝒰, ∀ x ∈ Icc (1 / 2 : ℝ) N,
      R.length (x • p m + θ • p m) ≤ R.length (x • p m) + ω ∧ L O.V.cell m (x • p m) (θ • p m) ω) :
    ∀ ω > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ᶠ m in 𝒰, ∀ x ∈ Icc (1 : ℝ) N, letI T := (R.rows h c m).map (O.φ m); T.dim (x • p m) ≤ V ∧ Weak.StrongHallCondition (O.χ m) T (x • p m) (θ • p m) ω := by
  intro ω z
  obtain ⟨⟨ε, z, lt⟩, D, pos, bound⟩ := And.intro (exists_pos_mul_lt z (O.V.k * 13)) (S.exists_bound V)
  suffices ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ᶠ m in 𝒰, ∀ x ∈ Icc (1 : ℝ) N, (bed O h ⟨L, fun _ => S⟩ m).R.dim (x • p m) ≤ V ∧ Weak.StrongHallCondition (O.χ m) (bed O h ⟨L, fun _ => S⟩ m).R (x • p m) (θ ^ 3 • p m) ω by
    filter_upwards [(tendsto_pos (φ := (· ^ ((3 : ℕ) : ℝ)⁻¹)) (Real.continuous_rpow_const (by simp)) (by simp) fun _ _ => by positivity).eventually this, self_mem_nhdsWithin] with θ k z
    rwa [Real.rpow_inv_natCast_pow (le_of_lt z) three_ne_zero] at k
  filter_upwards [Ioc_mem_nhdsGT one_half_pos, deep ε z, (tendsto_pos (φ := (· ^ 3)) (by fun_prop) (by simp) fun _ _ => by positivity).eventually (deep ε z),
    (tendsto_pos (φ := fun x => x + x ^ 3) (by fun_prop) (by simp) fun _ _ => by positivity).eventually (deep ε z),
    (tendsto_pos (φ := (3 ^ d * · * D)) (by fun_prop) (by simp) fun _ _ => by positivity).eventually (Ioc_mem_nhdsGT z)] with θ ⟨θ0, half⟩ k₁ k₂ k₃ small
  filter_upwards [size, k₁, k₂, k₃] with m size k₁ k₂ k₃ x ⟨lo, hi⟩
  have i : x ∈ Icc (1 / 2 : ℝ) N := ⟨by linarith, hi⟩; have j : x - θ ∈ Icc (1 / 2 : ℝ) N := ⟨by linarith, by linarith⟩
  have cv := isConvex_of_ample (am m).1; have cv' : Limit.IsConvex (θ ^ 3 • p m).1 := Limit.Divisors.smul_mem (by positivity) cv
  have g {x : ℝ} (z : 0 < x) : ample H (x • p m) := let ⟨t, q, k⟩ := (am m).1
    ⟨x * t, mul_pos z q, (by unfold Model.Over.lower; module : x • Over.lower (p m) t = Over.lower (x • p m) (x * t)) ▸ Limit.Divisors.smul_mem z.le k⟩
  exact ⟨((Weak.Action.rk_map ..).trans (R.dim_rows h c m (g (by linarith)))).trans_le (size x i), hall O h S (g (by linarith)) cv'
    (let _ := O.consts m; fun s n u => (((S.cut O.V (O.plain m)).2.snd.2 (g (x := x) (by linarith)) cv' (k₂ x i).2 z.le).2 (k₂ x i).1 s n u).trans (by gcongr; linarith))
    (kernels_new O h S (g (x := x - θ) (by linarith)) cv (am m).2 ⟨θ0, by linarith⟩ pos (bound _ (g (by linarith)) (size _ j)) z small.2 (k₃ _ j).2 (by module)
      (by simpa only [← add_smul, sub_add_cancel] using (k₁ _ j).1) (k₂ x i).1) (by linarith)⟩

theorem Source.isUniform (S : R.Source h f L) {𝒰 : Ultrafilter ℕ} {p : ℕ → Deg H} {N : ℕ} {V : ℝ} (am : ∀ m, ample H (p m) ∧ ∃ δ > (0 : ℝ), δ • H.1 ≤ p m)
    (size : ∀ᶠ m in 𝒰, ∀ x ∈ Icc (1 / 2 : ℝ) N, R.length (x • p m) ≤ V)
    (deep : ∀ ω > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ᶠ m in 𝒰, ∀ x ∈ Icc (1 / 2 : ℝ) N,
      R.length (x • p m + θ • p m) ≤ R.length (x • p m) + ω ∧ L O.V.cell m (x • p m) (θ • p m) ω) : IsUniform 𝒰 p N (bed O h ⟨L, fun _ => S⟩) :=
  ⟨V, fun ω z => (S.isFirm O h am size deep ω z).mono fun _ k => k.mono fun _ k x i => (k x i).imp_right Weak.StrongHallCondition.hall⟩

theorem isUniform (S : R.IsSound f) {𝒰 : Ultrafilter ℕ} {p : ℕ → Deg H} {N : ℕ} {V : ℝ} (am : ∀ m, ample H (p m) ∧ ∃ δ > (0 : ℝ), δ • H.1 ≤ p m)
    (size : ∀ᶠ m in 𝒰, ∀ x ∈ Icc (1 / 2 : ℝ) N, R.length (x • p m) ≤ V)
    (deep : ∀ ω > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ᶠ m in 𝒰, ∀ x ∈ Icc (1 / 2 : ℝ) N,
      R.length (x • p m + θ • p m) ≤ R.length (x • p m) + ω ∧ R.Loses O.V.cell m (x • p m) (θ • p m) ω) : IsUniform 𝒰 p N (bed O h (S : R.IsFed f)) :=
  (S.source h).isUniform O h am size deep

end Inner

end FormsAsCovers.Summit.Prime
