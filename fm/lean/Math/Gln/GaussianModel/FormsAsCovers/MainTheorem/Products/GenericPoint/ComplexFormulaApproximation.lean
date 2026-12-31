import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.GenericLengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.QuotientComplex
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.Defs

noncomputable section

namespace FormsAsCovers.Summit.Products.Generic

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage Finset Steps Rough.Remote

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W : Lat.Stage F} {g e w : Lat.Point} {r x : ℝ}
  {L : Leg ι} {T : ℕ → W.Sub} {Z : W.Sub} {n : ι} {q : ℕ}

theorem _root_.FormsAsCovers.Summit.Products.Steps.Scales.abs {u} (h : Scales W u r) : Scales W (|u ·|) |r| :=
  (Tendsto.abs h).congr fun n => by rw [abs_div, abs_of_pos (W.pos n)]

theorem excess_pull_le (z : W.Scalar e) (g) (N A : W.Sub) : exc g ↓(z.endo.pull N) ↓(z.endo.pull A) ≤ exc (g + e) ↓N ↓A :=
  (IsSharp.exc (u := z.endo) rfl ..).ge.trans (excess_mono₂ (down_mono (z.endo.gc_push.l_u_le N)) le_rfl _)

theorem pull_apply (z : W.Scalar e) (N : W.Sub) {a b} (h : a + F.deg e n = b) :
    (z.endo.pull N n).1 a = ((N n).1 b).comap ((W.M n).act a b ((W.Y n).all.of (F.deg e n) (z.1 n))).hom := (z.endo.u n).comap_apply h _

theorem Rate.term {u} {f : ℕ → ι → ℝ} (h : Rate atTop u r) (l : r < x) (s : ∀ K, Scales W (f K) (u K)) : ∀ᶠ K : ℕ in atTop, ∀ᶠ n in F.𝒰, f K n ≤ K * (x * W.unit n) := by
  obtain ⟨y, a, b⟩ := exists_between l
  filter_upwards [h y a, eventually_gt_atTop 0] with K k p
  exact (Tendsto.eventually_le_const (u := x * K) (k.trans_lt (by gcongr)) (s K)).mono fun n l => ((div_le_iff₀ (W.pos n)).1 l).trans_eq (by ring)

abbrev form (z : W.Scalar e) (n) : Axes.Form ((W.Y n).all.deg H) :=
  ⟨F.deg e n, ((W.Y n).all.cen (F.deg e n) (z.1 n)).1, Tests.Filtration.of_mem .., fun y => (Subring.mem_center_iff.1 ((W.Y n).all.cen _ _).2 y).symm⟩

theorem noZero_form {z : Fin 2 → W.Scalar e} {c : Deg H} (h : Divides (W.Y n) (fun j => (z j).1 n) (F.deg e n) c) : ((W.Y n).all.axes H).NoZero {(form (z 0) n).x, (form (z 1) n).x} := by
  convert h.noZero using 1; ext; simp [Fin.exists_fin_two, eq_comm, Tests.Filtration.cen]

theorem Grows.colength (h : Grows L T) (A : GradedSubmodules (W.M n)) (slow : g .slow = 1) {K} (K0 : 0 < K) (t : ℚ≥0)
    (lt : xs ⊤ ((T K n ⊓ A).1 (F.deg (g + L.up K + Dir.slow.by t) n)) < x * (K * (1 + t))) :
    ∀ᶠ i in atTop, xs ⊤ ((T (2 ^ i) n ⊓ A).1 (F.deg (g + L.up (2 ^ i) + Dir.slow.by (2 ^ i)) n)) ≤ x * 4 ^ i := by
  have := eventually_colength (α := Unit) (x := x) L (fun i a => .pi .univ fun l => (T i n ⊓ A).1 (a l)) (fun e i j z k a b e => Submodule.map_le_iff_le_comap.2 fun v m l t =>
    ⟨k h n _ ((z.endo.u n).app_mem (e l) (m l t).1), GradedSubmodules.act_mem A (m l t).2 _ _⟩) (o := fun _ => g) (fun _ => slow) one_pos K0 t
  simp only [← Submodule.pi_top .univ, relLength_pi₂, Fintype.sum_unique, NNRat.cast_one] at this; exact this ((div_lt_iff₀ (by positivity)).2 lt)

theorem eventually_quadrant {u v : Deg H → ℝ} {a f h : Deg H} {s δ C : ℝ} (C0 : 0 ≤ C) (δ0 : 0 < δ) (k l : ℕ) {A B : ℕ} (A0 : 0 < A) (B0 : 0 < B)
    (le : ∀ (i j : ℕ) b, a + k • f + l • h + i • f + j • h = b → u b + |v b - i * j * s| ≤ i * j * (3 * δ) + C * (i + j + 1)) :
    ∀ᶠ t in atTop, ∀ b, a + (A * 2 ^ t) • f + (B * 2 ^ t) • h = b → u b + |v b - A * B * s * 4 ^ t| ≤ A * B * (4 * δ) * 4 ^ t := by
  have big := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ))
  filter_upwards [big.eventually_ge_atTop k, big.eventually_ge_atTop l,
    eventually_square (show A * B * (3 * δ) < A * B * (4 * δ) by gcongr; norm_num) (C * (A + B + 1) + (k * B + A * l) * |s|)] with t p q small
  rintro _ rfl
  obtain ⟨i, p⟩ := Nat.exists_eq_add_of_le (p.trans (Nat.le_mul_of_pos_left _ A0)); obtain ⟨j, q⟩ := Nat.exists_eq_add_of_le (q.trans (Nat.le_mul_of_pos_left _ B0))
  replace le := le i j (a + (A * 2 ^ t) • f + (B * 2 ^ t) • h) (by rw [p, q]; module)
  have x : (i : ℝ) ≤ A * 2 ^ t ∧ (j : ℝ) ≤ B * 2 ^ t := by norm_cast; omega
  rify at p q; have four : (4 : ℝ) ^ t = 2 ^ t * 2 ^ t := by norm_num [← mul_pow]
  have : |i * j * s - A * B * s * 4 ^ t| = (k * (B * 2 ^ t) + i * l) * |s| := by
    rw [abs_sub_comm, show _ - _ = (k * (B * 2 ^ t) + i * l) * s by rw [four]; linear_combination s * (B * 2 ^ t * p + i * q), abs_mul, abs_of_nonneg (by positivity)]
  grw [abs_sub_le _ (i * j * s), ← add_assoc, le, this, x.1, x.2, ← small, four]
  linear_combination C * one_le_pow₀ (n := t) (one_le_two (α := ℝ))

set_option maxHeartbeats 800000 in
theorem IsFamily.eventually_near (h : IsFamily L g T) (slow : g .slow = 1) (q0 : 0 < q) {k : ℕ} (k0 : 0 < k) (a : ℕ) (r0 : 0 ≤ r) (lt : 2 * ((k + 1) * r) < x)
    (near : ∀ j ≤ (1 : ℕ), Rate atTop (fun K => gap (g + L.up K + tick .slow q (a + j)) ↓Z ↓(T K)) r) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ n in F.𝒰, ∀ (Q : (W.Y n).Cx H) (p : W.M n ⟶ Transport.Frame.rowsOf Q),
      (∀ i ≤ 1, ∀ j ≤ 1, letI b := F.deg (g + L.up ((k + i) * K) + tick .slow q (a + j)) n; Agrees p b ((Z n).1 b) (K * (x * W.unit n))) →
      (∀ A > 0, ∀ B > (0 : ℕ), ∀ᶠ i in atTop, missed p (F.deg (g + L.up (A * 2 ^ i) + Dir.slow.by (B * 2 ^ i)) n) ≤ A * B * (400 * q * x) * (4 ^ i * W.unit n)) ∧
      ∀ᶠ i in atTop, letI V := (T (2 ^ i) n).1 (F.deg (g + L.up (2 ^ i) + Dir.slow.by (2 ^ i)) n)
        xs V (p.app _).hom.ker + xs (p.app _).hom.ker V ≤ 400 * q * x * (4 ^ i * W.unit n) := by
  have x0 : 0 < x := lt.trans_le' (by positivity)
  let ρ (i j K : ℕ) := g + L.up ((k + i) * K) + tick .slow q (a + j)
  let u := W.vertex F.slowAxis (q : ℚ≥0)⁻¹
  have gaps i (li : i ≤ 1) j lj : Rate atTop (fun K => gap (ρ i j K) ↓Z ↓(T ((k + i) * K))) ((k + 1) * r) :=
    ((near j lj).multiple (Nat.add_pos_left k0 i)).mono (fun _ => le_rfl) (by gcongr; norm_cast; omega)
  have next i K : ρ i 0 K + Dir.slow.by (q : ℚ≥0)⁻¹ = ρ i 1 K := by ext1 c; cases c <;> simp [ρ]; ring
  have f₁ := (eventually_all_finset (Iic (1, 1))).2 fun y m => have l := Prod.le_def.1 (mem_Iic.1 m); letI i := y.1; letI j := y.2
    ((gaps i l.1 j l.2).term (x := x) (by linarith) fun K => (scales ..).add (scales ..)).and <|
      (Rate.of_tendsto (u := fun K => |exc (g + L.up K + tick .slow q (a + j)) ↓⊤ ↓(T K) - excess L g (fun _ => ⊤) T * (K * (1 + (a + j : ℕ) / q))|) (r := 0) (by
        have := ((((Grows.const ⊤).tendsto h.2 g).sub_const (excess L g (fun _ => ⊤) T)).const_mul (1 + (a + j : ℕ) / q : ℝ)).abs
        rw [sub_self, mul_zero, abs_zero] at this
        refine this.congr' ((eventually_gt_atTop 0).mono fun K p => ?_)
        beta_reduce; rw [(IsLinear.top (h.3.pos.add _)).excess_add_slow_of_isLinear (isLinear (h.1 K)), eq_div_iff (by positivity), ← Nat.abs_cast K, ← abs_mul]
        congr 1; simp [Leg.up, slow]; field_simp)).multiple (Nat.add_pos_left k0 i) |>.term (x := x) (by simpa) fun K => ((scales ..).add (Scales.const _).neg).abs
  have f₂ := (eventually_all_finset (Iic 1)).2 fun i m => (((gaps i (mem_Iic.1 m) 1 le_rfl).add (gaps i (mem_Iic.1 m) 0 zero_le_one)).mono
    (v := fun K => exc (ρ i 0 K) ↓((u 0).endo.pull Z) ↓Z) fun K => (excess_triangle₃ ..).trans (add_le_add
      ((excess_pull_le (u 0) ..).trans (next i K ▸ excess_le_gap₂ ..)) ((excess_triangle₃ ..).trans (add_le_of_nonpos_of_le
        (excess_pull_slowAxis_nonpos (k := q - 1 + a) ((isLinear (h.1 _)).add _) (by rw [add_right_comm, Nat.sub_add_cancel q0]; simp [Leg.up, slow]; field_simp))
          (excess_swap_le_gap ..))))).term ((two_mul _).symm.trans_lt lt) fun K => scales ..
  have f₃ := ((rate_gaps L (Z ⊔ (u 0).endo.push ⊤) (g + tick .slow q (a + 1)) k0).1.mono fun K => (congrArg (exc · _ _) (add_right_comm g (L.up _) _)).trans_le
    (excess_swap_le_gap ..)).term x0 fun K => scales ..
  filter_upwards [f₁, f₂, f₃, eventually_gt_atTop 0] with K f₁ f₂ f₃ K0
  filter_upwards [(eventually_all_finset _).2 fun i m => (f₁ i m).1.and (f₁ i m).2, (eventually_all_finset _).2 f₂, f₃,
    eventually_curry_iff.1 (((IsFamily.const (.top h.3.pos)).tendsto h).eventually_const_le (sub_lt_self _ x0))] with n f₁ f₂ f₃ low Q p agrees
  generalize excess L g (fun _ => ⊤) T = D at f₁ low; simp only [← sub_eq_add_neg] at f₁
  have unit := W.pos n; have δ0 := mul_pos x0 unit
  have row i j : F.deg (ρ i j K) n = F.deg (ρ 0 0 K) n + i • F.deg (L.up K) n + j • F.deg (Dir.slow.by (q : ℚ≥0)⁻¹) n := by
    simp only [ρ, F.deg_add, L.deg_up, F.deg_by]; push_cast; module
  have all (i : ℕ) (li : i ≤ 1) (j : ℕ) (lj : j ≤ 1) b (e : F.deg (ρ 0 0 K) n + i • F.deg (L.up K) n + j • F.deg (Dir.slow.by (q : ℚ≥0)⁻¹) n = b) :
      Agrees p b ((Z n).1 b) (K * (x * W.unit n)) ∧ |xs ⊤ ((Z n).1 b) - D * ((k + i) * K * (1 + (a + j) / q)) * W.unit n| ≤ 2 * (K * (x * W.unit n)) := by
    obtain rfl := (row i j).trans e
    obtain ⟨s, t⟩ := f₁ (i, j) (mem_Iic.2 ⟨li, lj⟩)
    simp only [Pi.top_apply, GradedSubmodules.top_apply] at t
    have y := relLength_triangle₂ ⊤ ((Z n).1 (F.deg (ρ i j K) n)) ((T ((k + i) * K) n).1 _); have z := relLength_triangle₂ ⊤ ((T ((k + i) * K) n).1 _) ((Z n).1 (F.deg (ρ i j K) n))
    grw [(le_add_of_nonneg_right (relLength_nonneg ..)).trans s] at y; grw [(le_add_of_nonneg_left (relLength_nonneg ..)).trans s] at z
    push_cast at t; rw [abs_le] at t ⊢; exact ⟨agrees i li j lj, by linarith only [t.1, y], by linarith only [t.2, z]⟩
  have into i (l : i ≤ 1) b (e : F.deg (ρ i 0 K) n = b) := e ▸ f₂ i (mem_Iic.2 l)
  simp only [pull_apply (u 0) Z rfl] at into
  have c₁ := all 0 zero_le_one 0 zero_le_one (F.deg (ρ 0 0 K) n) (by module); have c₂ := all 0 zero_le_one 1 le_rfl _ (by rw [zero_smul, add_zero, one_smul])
  have c₃ := all 1 le_rfl 0 zero_le_one _ (by rw [zero_smul, add_zero, one_smul]); have c₄ := all 1 le_rfl 1 le_rfl _ (by rw [one_smul, one_smul])
  have no := noZero_form (z := u) (divides_vertex F.slowAxis _ n)
  obtain ⟨C, far⟩ := exists_remote (p := p) (Z := Z n) (a := F.deg (ρ 0 0 K) n) (noZero_form (z := (pole W L · K)) (divides_vertex F.fastAxis _ n)) rfl no rfl
    (List.forall_mem_cons.2 ⟨⟨c₁.1, c₂.1, into 0 zero_le_one _ rfl⟩, List.forall_mem_singleton.2 ⟨c₃.1, c₄.1, into 1 le_rfl _ ((row 1 0).trans (by simp))⟩⟩) (by
      rw [show F.deg (g + L.up (k * K) + tick .slow q (a + 1)) n = _ from (row 0 1).trans (by rw [zero_smul, add_zero, one_smul]),
        pull_apply _ _ (add_right_comm ..)] at f₃
      simp only [Pi.sup_apply, GradedSubmodules.sup_apply, (u 0).push_apply ⊤ rfl, Pi.top_apply, GradedSubmodules.top_apply, Submodule.map_top] at f₃
      exact f₃.trans (le_mul_of_one_le_left (by positivity) (by norm_num)))
  obtain ⟨C, C0, far⟩ := exists_between (p := p) (a := F.deg (ρ 0 0 K) n) (δ := 88 * (x * W.unit n)) (s := D * W.unit n / q) (C := C)
    (noZero_form (z := W.vertex F.fastAxis L.f) (divides_vertex F.fastAxis _ n)) rfl no rfl K0 (by positivity) fun i j b e => by
      dsimp only at e; rw [← L.deg_up] at e; subst e
      refine (add_le_add le_rfl (abs_sub_le _ _ _)).trans ((add_assoc ..).ge.trans ((add_le_add (far i j) (?_ : _ ≤ i * j * (8 * (K * (x * W.unit n))))).trans_eq (by ring)))
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      change |xs _ _ - xs _ _ - (xs _ _ - xs _ _) - _| ≤ _
      rw [abs_le]; constructor <;> linarith only [abs_le.1 c₁.2, abs_le.1 c₂.2, abs_le.1 c₃.2, abs_le.1 c₄.2, show (K * (D * W.unit n / q) : ℝ) =
        D * ((k + (1 : ℕ)) * K * (1 + (a + (1 : ℕ)) / q)) * W.unit n - D * ((k + (1 : ℕ)) * K * (1 + (a + (0 : ℕ)) / q)) * W.unit n -
          (D * ((k + (0 : ℕ)) * K * (1 + (a + (1 : ℕ)) / q)) * W.unit n - D * ((k + (0 : ℕ)) * K * (1 + (a + (0 : ℕ)) / q)) * W.unit n) by push_cast; ring]
  have deg (i j : ℕ) {t} (e : t = (j / q : ℚ≥0)) : F.deg g n + i • F.deg (Dir.fast.by L.f) n + j • F.deg (Dir.slow.by (q : ℚ≥0)⁻¹) n = F.deg (g + L.up i + Dir.slow.by t) n := by
    simp only [e, F.deg_add, L.deg_up, F.deg_by]; push_cast; module
  rw [← deg _ _ rfl] at far
  replace far {A B : ℕ} (A0 : 0 < A) (B0 : 0 < B) := eventually_quadrant (u := missed p) (v := fun b => xs ⊤ (p.app b).hom.ker) C0 (by positivity) _ _ A0 (Nat.mul_pos B0 q0) far
  replace far {A B : ℕ} A0 B0 := (@far A B A0 B0).mono fun t h => h _ (deg _ _ (t := B * 2 ^ t) (by push_cast; field_simp))
  refine ⟨fun A A0 B B0 => (far A0 B0).mono fun i l => ((le_add_of_nonneg_right (abs_nonneg _)).trans l).trans (by
    push_cast; linarith only [show 0 ≤ A * B * q * x * W.unit n * 4 ^ i by positivity]), ?_⟩
  filter_upwards [far one_pos one_pos, low, h.2.colength (x := (D + 4 * x) * W.unit n) (Rough.pre p ⊥) slow (Nat.mul_pos k0 K0) (a / q) (by
    obtain ⟨s, t⟩ := f₁ (0, 0) (by simp)
    have one : K * (x * W.unit n) * (1 * 1) ≤ K * (x * W.unit n) * (k * (1 + a / q)) := by gcongr; exacts [mod_cast k0, le_add_of_nonneg_right (by positivity)]
    refine ((relLength_triangle₂ ..).trans (add_le_add (sub_le_iff_le_add.1 (abs_le.1 t).2) (((relLength_inf_le₂ ..).trans (add_le_of_nonpos_left (relLength_eq_zero_of_le le_rfl).le)).trans ((relLength_triangle₂ ..).trans
      (add_le_add ((le_add_of_nonneg_left (relLength_nonneg ..)).trans s) (agrees 0 zero_le_one 0 zero_le_one).low))))).trans_lt ?_
    push_cast [add_zero]; linarith only [one, show 0 < K * (x * W.unit n) by positivity])] with i far low both
  rw [one_mul (2 ^ i), Nat.cast_one (R := ℚ≥0), one_mul (2 ^ i)] at far; rw [slow, NNRat.cast_one, div_one, le_div_iff₀ (by positivity)] at low
  replace far := (abs_le.1 ((le_add_of_nonneg_left (add_nonneg (Transport.Frame.irreg_nonneg ..) (Rough.ex_nonneg ..))).trans far)).1
  rw [show ((1 : ℕ) * (1 * q : ℕ) * (D * W.unit n / q) : ℝ) = D * W.unit n by simp; field_simp] at far
  rw [Pi.top_apply, GradedSubmodules.top_apply] at low; rw [GradedSubmodules.inf_apply, show (Rough.pre p ⊥).1 _ = (p.app _).hom.ker from rfl] at both
  rw [relLength_of_le₂ le_top] at far low both; rw [relLength_eq_sub_inf ((T _ n).1 _), relLength_eq_sub_inf (LinearMap.ker _) ((T _ n).1 _), inf_comm (LinearMap.ker _)]; push_cast at far
  linarith only [far, low, both, mul_pos δ0 (pow_pos four_pos i), le_mul_of_one_le_left (b := x * W.unit n * 4 ^ i) (by positivity) (Nat.one_le_cast.2 q0)]

end FormsAsCovers.Summit.Products.Generic
