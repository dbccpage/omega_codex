import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.InnerMatrices

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Interior
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Filter Finset Model Model.Over
open Grand.Limit (Divisors)
open Products (GradedSubmodules Shifted)
open Products.Rough (ex dm HasLengths ex_eq dim_map_eq_sub_dim_inf_ker dim_submodule_mono convex_of convex_add convex_smul convex_nsmul)
open Transport (IsAmple)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b c e o : Deg H} {s t : Y.Ring}

local notation "𝐡" => Tests.Space.polar H
local notation "Cvx" => Grand.Limit.IsConvex

open Topology
open Split (row whole)
open FormsAsCovers.Summit.Products.Lat (Stage Dir grid Margins)
open FormsAsCovers.Summit.Products.Generic (Site)

section
variable [HasLengths M] {k : ℕ} {δ : ℝ} {U : GradedSubmodules M}

theorem dim_le_dim_iInf_ker_add {V W : Type} [AddCommGroup V] [Module Y.Cᵐᵒᵖ V] [AddCommGroup W] [Module Y.Cᵐᵒᵖ W] [Products.Rough.Finite' Y.C V] [Products.Rough.Finite' Y.C W] (f : Fin k → V →ₗ[Y.Cᵐᵒᵖ] W)
    {A : Submodule Y.Cᵐᵒᵖ V} {B} (h : ∀ j, A.map (f j) ≤ B) : dm A ≤ dm (⨅ j, (f j).ker) + k * dm B := by
  have key (s : Finset (Fin k)) : dm A ≤ dm (A ⊓ s.inf (f · |>.ker)) + #s * dm B := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s _ ih =>
      have := (dim_map_eq_sub_dim_inf_ker (f j) (A ⊓ s.inf (f · |>.ker))).ge.trans (dim_submodule_mono ((Submodule.map_mono inf_le_left).trans (h j)))
      rw [inf_cons, inf_comm (f j).ker, ← inf_assoc, card_cons]; push_cast; linarith
  exact (key univ).trans (add_le_add (dim_submodule_mono (inf_le_right.trans (inf_univ_eq_iInf _).le)) (by simp))

theorem dim_iInf_ker_le_interiorKoszulLength {z : Fin k → Subring.center _} (m : ∀ i, (z i).1 ∈ Y.all.deg H e) (p : a + 0 • e = b) (q : a + 1 • e = c) :
    dm (⨅ j, (M.act b c (z j)).hom.ker) ≤ Products.Rough.submoduleKoszulLength z e (⊤ : GradedSubmodules M) a := by
  subst p q
  let D := Products.Whole.diff M z e a; let π := LinearMap.proj (R := Y.Cᵐᵒᵖ) (φ := fun T : Finset (Fin k) => M.obj (a + #T • e)) ∅
  have val v T : D v T = ∑ V, M.act _ _ (RamanujanBound.Koszul.coef z T V).1 (v V) := by simp [D, Products.Whole.diff, Model.block]
  have zero a b v : M.act a b 0 v = 0 := by simp
  have one : dm (⨅ j, (M.act (a + 0 • e) (a + 1 • e) (z j)).hom.ker) ≤ dm (D.ker.map π) := dim_submodule_mono fun v h => ⟨Pi.single ∅ v, funext fun T => by
    rw [val, Fintype.sum_eq_single ∅ fun _ n => by simp [n], Pi.single_eq_same]
    by_cases c : #T = 1; swap; · rw [RamanujanBound.Koszul.coef_eq_zero (s := z) (U := T) (T := ∅) c]; exact zero ..
    obtain ⟨j, rfl⟩ := card_eq_one.1 c
    simpa [RamanujanBound.Koszul.coef, RamanujanBound.Koszul.sign, filter_singleton] using! Submodule.mem_iInf _ |>.1 h j, Pi.single_eq_same (M := fun T : Finset (Fin k) => M.obj (a + #T • e)) ∅ v⟩
  have two : dm D.range ≤ dm (D.ker ⊓ π.ker) := dim_submodule_mono <| by
    rintro _ ⟨v, rfl⟩; exact ⟨Products.Rough.diff_diff m v, (val v ∅).trans (sum_eq_zero fun _ _ => zero ..)⟩
  rw [Products.Rough.submoduleKoszulLength, Products.Rough.homol, Split.chains_top, Submodule.map_top]; linarith [dim_map_eq_sub_dim_inf_ker π D.ker, Products.Rough.dim_range_eq_sub_dim_ker D]

theorem iInf_ker_mul_le_pow_mul {z : Fin k → Subring.center Y.Ring} (m : ∀ i, (z i).1 ∈ Y.all.sec e) (pos : 0 ≤ δ) {t : ℕ} {x : Fin (d + 1) → _} (div : Products.Lat.Divides Y x ↑(t • e) (d • (t • e).1))
    (h : ∀ n < (d + 1) * t, Products.Rough.submoduleKoszulLength (Y.all.cen e <| z ·) e (⊤ : GradedSubmodules M) (a + n • e) ≤ δ) :
    dm (⨅ i, (mul M a (a + t • e) (x i)).hom.ker) ≤ (k + 1) ^ ((d + 1) * t) * δ := by
  let b := a + ((d + 1) * t) • e
  let K c := ⨅ s ∈ Y.all.sec ↑(b - c), (mul M c b s).hom.ker
  have mem {c v} : v ∈ K c ↔ ∀ s ∈ Y.all.sec ↑(b - c), mul M c b s v = 0 := by simp only [K, Submodule.mem_iInf, LinearMap.mem_ker]
  have key (j : ℕ) : ∀ n c, n + j = (d + 1) * t → a + n • e = c → dm (K c) ≤ (k + 1) ^ j * δ := by
    induction j with
    | zero => rintro n _ (rfl : n = _) rfl; exact (dim_submodule_mono (U' := ⊥) fun v m => (mul_self v).symm.trans (mem.1 m 1 (Y.all.one_mem_sub b))).trans (by simpa [dm, ex_eq])
    | succ j ih =>
      intro n c sum eq
      refine (dim_le_dim_iInf_ker_add (fun i => (M.act c (c + e) (Y.all.cen e (z i))).hom) (B := K (c + e)) fun i => Submodule.map_le_iff_le_comap.2 fun v p => mem.2 fun s q => ?_).trans ?_
      · have r : (z i).1 ∈ Y.all.sec ↑(c + e - c) := by simpa using m i
        simpa only [Over.mul.eq_def M c (c + e), add_sub_cancel_left] using! (mul_mul r q v).trans (mem.1 p _ (Y.all.mul_mem_sub r q))
      grw [dim_iInf_ker_le_interiorKoszulLength (z := (Y.all.cen e <| z ·)) (e := e) (a := a + n • e) (fun _ => FormsAsCovers.Tests.Filtration.of_mem ..) (by simpa) (by simpa), h n (by omega),
        ih (n + 1) _ (by omega) (by rw [← eq]; module)]
      linear_combination δ * one_le_pow₀ (M₀ := ℝ) (a := k + 1) (n := j) (by simp)
  refine (dim_submodule_mono fun v p => mem.2 fun s q => ?_).trans (key _ 0 a (zero_add _) (by simp))
  obtain ⟨y, r, rfl⟩ := div.out (convex P).Convex.zero_mem s (Y.sec_le (congrArg Subtype.val (show b - a = 0 + d • t • e + t • e by simp only [b]; module)).le q)
  replace r j := Y.sec_le (congrArg Subtype.val (show 0 + d • t • e = b - (a + t • e) by simp only [b]; module)).le (r j)
  have step j : (x j).1 ∈ Y.all.sec ↑(a + t • e - a) := by simpa using div.mem j
  refine (sum_induction _ (fun s => s ∈ Y.all.sec ↑(b - a) ∧ mul M a b s v = 0) (fun _ _ p q => ⟨add_mem p.1 q.1, ?_⟩) ⟨zero_mem _, by rw [mul, show Y.all.of (b - a) 0 = 0 by simpa using (Y.all.of_add (g := b - a) (zero_mem _) (zero_mem _)), map_zero]; rfl⟩ fun j _ => ?_).2
  · rw [mul, Y.all.of_add p.1 q.1, map_add]; exact (congrArg₂ (· + ·) p.2 q.2).trans (add_zero _)
  rw [← Subring.mem_center_iff.1 (x j).2, ← mul_mul (step j) (r j), show mul M _ _ _ v = 0 from Submodule.mem_iInf _ |>.1 p j]
  exact ⟨Y.all.mul_mem_sub (step j) (r j), map_zero _⟩

theorem dim_le_dim_add_nsmul {z : Fin k → Subring.center Y.Ring} (m : ∀ i, (z i).1 ∈ Y.all.sec e) (cv : Cvx e.1) (pos : 0 ≤ δ) {t : ℕ}
    (h : ∀ n < (d + 1) * t, Products.Rough.submoduleKoszulLength (Y.all.cen e <| z ·) e (⊤ : GradedSubmodules M) (a + n • e) ≤ δ) : dim M a ≤ (k + 1) ^ ((d + 1) * t) * δ + (d + 1) * dim M (a + t • e) :=
  let ⟨x, div⟩ := Products.Lat.exists_divides (Y := Y) (convex_nsmul cv t)
  (dim_le_dim_iInf_ker_add (fun i => (mul M a (a + t • e) (x i)).hom) (A := ⊤) fun _ => le_top).trans (add_le_add (iInf_ker_mul_le_pow_mul m pos div h) (by rw [Nat.cast_succ]; rfl))

theorem row_le_earlier (reg : IsRegular M) (cv : Cvx e.1) (far : Cvx (a - d • e).1) (n : ℕ) : row U (a + n • e) ≤ (d + 1) ^ n * row U a := by
  obtain ⟨z, div⟩ := Products.Lat.exists_divides (Y := Y) cv
  induction n with
  | zero => rw [zero_nsmul, add_zero, pow_zero, one_mul]
  | succ n ih =>
    grw [pow_succ', mul_assoc, ← ih]
    have fin := Rk_row_ne_top (‹HasLengths M› (a + n • e)).1 ⊤ (U.1 _)
    refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun (_ : Fin (d + 1)) (_ : _ ∈ univ) => fin) ?_).trans_eq
      (by rw [ENNReal.toReal_sum fun _ _ => fin, Fin.sum_const, nsmul_eq_mul, Nat.cast_succ]; rfl)
    exact (Rk.mono_left (Products.Lat.Divides.spans (δ := d • e) (a := a + n • e) (b := a + (n + 1) • e) div reg (convex_add far (convex_nsmul cv n)) cv (by module)).ge).trans
      ((Rk.iSup_le_sum ..).trans (sum_le_sum fun j _ => (Rk.mono (Submodule.map_top _).ge (Submodule.map_le_iff_le_comap.2 (U.2 ..))).trans (Rk.map_le ..)))

end

variable [NeZero d] {F : Products.Lat.Frame ι X H} {W : Stage F} {S : Site W}

theorem large {M : Margins} {m} (h : S.IsSmooth M m) {a b q : ℕ} (m0 : 0 < m) (η0 : 0 ≤ M.η) (far : M.q' ≤ q * a ∧ M.q' ≤ q * b)
    (room : (d + 2) * a + F.r₁ < M.q' ∧ (d + 2) * b + F.r₂ + 1 < M.q') (tiny : (d + 2) * (F.r₁ + F.r₂ + 2) ^ M.q' * M.η ≤ 1 / 4) :
    ∀ᶠ n in F.𝒰, ∀ᶠ i in atTop, m * S.unit n i ≤ 4 * (d + 1) ^ (d * q + 2) * row (S.N n) (F.deg (grid M.q' a b 0) n + F.deg (S.far i) n) := by
  obtain ⟨x, lx, y, ly, big⟩ := h.large
  filter_upwards [big, (Set.finite_Iic (M.q' - (F.r₁ + 1))).eventually_all.2 fun a (l : a ≤ _) => h.first y ly a 1 one_pos (by omega),
    (Set.finite_Iic M.q').eventually_all.2 fun a l => (Set.finite_Iio (M.q' - (F.r₂ + 1))).eventually_all.2 fun b (k : b < _) => h.second a l b 1 one_pos (by omega)] with n big one two
  filter_upwards [big, (Set.finite_Iic _).eventually_all.2 one, (Set.finite_Iic _).eventually_all.2 fun a l => (Set.finite_Iio _).eventually_all.2 (two a l)] with i big one two
  have u : 0 < S.unit n i := mul_pos (by positivity) (W.pos n)
  obtain ⟨g, eq⟩ : ∃ g : ℕ → ℕ → Deg H, ∀ a b, F.deg (grid M.q' a b 0) n + F.deg (S.far i) n = g a b := ⟨_, fun _ _ => rfl⟩
  have shift a b : F.deg ((S.add (grid M.q' a b 0)).far i) n = g a b := by rw [← eq, ← F.deg_add]; congr 1; simp only [Site.far]; abel
  simp only [fault_eq, shift] at one two
  replace big : _ ≤ row (S.N n) (g x y) := big.trans_eq (congrArg (row (S.N n)) (shift x y))
  obtain ⟨δ, δ0, err⟩ : ∃ δ ≥ 0, (F.r₁ + F.r₂ + 2) ^ M.q' * (M.η * m * S.unit n i) = δ := ⟨_, by positivity, rfl⟩
  have key (A : F.Axis) θ (g : ℕ → Deg H) {a x} (r : A.r ≤ F.r₁ + F.r₂) (room : (d + 2) * a ≤ M.q') (le : x ≤ M.q') (step : ∀ k, g x + k • F.deg (A.i.by θ) n = g (x + k))
      (small : ∀ k < (d + 2) * a, Products.Rough.submoduleKoszulLength (fun j => (W.Y n).all.cen (F.deg (A.i.by θ) n) ((W.vertex A θ j).1 n)) (F.deg (A.i.by θ) n) (whole (S.N n)) (g k) ≤
        M.η * m * S.unit n i) : ∃ z, a + z ≤ M.q' ∧ row (S.N n) (g x) ≤ δ + (d + 1) * row (S.N n) (g (a + z)) := by
    obtain l | l := le_or_gt a x
    · obtain ⟨z, rfl⟩ := exists_add_of_le l; exact ⟨z, le, le_add_of_nonneg_of_le δ0 (le_mul_of_one_le_left ENNReal.toReal_nonneg (by simp))⟩
    refine ⟨x, by nlinarith, ?_⟩
    rw [← Split.dim_top_quot_eq_row, ← Split.dim_top_quot_eq_row, add_comm a, ← step, ← err]
    refine (dim_le_dim_add_nsmul (Y := W.Y n) (M := GradedSubmodules.quot (S.N n)) (t := a) (fun j => (W.vertex A θ j).2 n) (F.convex_deg ..) (by positivity) fun k p =>
      step k ▸ small (x + k) (by linarith)).trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity)) le_rfl)
    exact_mod_cast (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (n := F.r₁ + F.r₂ + 2) (by simp) (show (d + 1) * a ≤ M.q' by nlinarith))
  obtain ⟨x, lx, one⟩ := key F.first ((1 : ℕ) / M.q') (g · y) (a := a) le_self_add (by omega) lx
    (fun k => by simp only [← eq, grid, F.deg_add, F.deg_by]; push_cast; module) fun k l => one k (by rw [Set.mem_Iic]; omega)
  obtain ⟨y, ly, two⟩ := key F.second ((1 : ℕ) / (2 * M.q')) (g (a + x)) (a := b) le_add_self (by omega) ly.le
    (fun k => by simp only [← eq, grid, F.deg_add, F.deg_by]; push_cast; module) fun k l => two _ lx k (by rw [Set.mem_Iio]; omega)
  have q0 : q ≠ 0 := by rintro rfl; omega
  have d0 := NeZero.ne d
  obtain ⟨⟨x', ex⟩, y', ey⟩ := And.intro (exists_add_of_le (show x ≤ q * a by omega)) (exists_add_of_le (show y ≤ q * b by omega))
  rify at ex ey; rw [mul_comm, ← eq_div_iff (by simpa)] at ex ey
  have three := row_le_earlier (U := S.N n) (a := g a b) (W.isTame.regular n) (F.convex_deg (grid (M.q' * (d * q)) x y 0) n)
    (convex_add (F.convex_deg (grid (M.q' * q) x' y' 0) n) (F.convex_deg (S.far i) n) (by
      rw [← eq]; generalize F.deg (S.far i) n = o; simp only [grid, F.deg_add, F.deg_by]; push_cast; rw [ex, ey]; match_scalars <;> field_simp <;> ring)) (d * q)
  rw [show g a b + (d * q) • F.deg (grid (M.q' * (d * q)) x y 0) n = g (a + x) (b + y) by
    rw [← eq, ← eq]; generalize F.deg (S.far i) n = o; simp only [grid, F.deg_add, F.deg_by]; push_cast; match_scalars <;> field_simp <;> ring] at three
  rw [eq]; linear_combination 4 * (big + one + (d + 1) * two + (d + 1) ^ 2 * three - (d + 2) * err + m * S.unit n i * tiny)

end FormsAsCovers.Summit.Prime.Interior
