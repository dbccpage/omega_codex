import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SaturatedChains.StepEmbedding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.SmallTwist

noncomputable section

namespace FormsAsCovers.Summit.Products.Generic.Site

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage Finset Steps

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W : Lat.Stage F} {S : Site W} {M : Margins} {q t i : ℕ} {n : ι} {h : Deg H}

theorem act_of {a b c e f : Deg H} {φ ψ : X.E F.n₀} (x : ∀ p, X.val _ p φ ≤ e.1 p) (y : ∀ p, X.val _ p ψ ≤ f.1 p) (k : e + a = b) (l : f + e = h) (v) :
    (W.M n).act b c ((W.Y n).all.of f (Lat.unit (W.Y n) ψ).1) ((W.M n).act a b ((W.Y n).all.of e (Lat.unit (W.Y n) φ).1) v) = (W.M n).act a c ((W.Y n).all.of h (Lat.unit (W.Y n) (ψ + φ)).1) v := by
  rw [unit_add, Subring.coe_mul, Tests.Filtration.of_mul (unit_mem _ y) (unit_mem _ x) l, (W.M n).act_mul c _ (Tests.Filtration.of_mem ..) k]; rfl

theorem val_zero (pos : 0 ≤ h.1) (a : ℕ) (p) : X.val F.n₀ p 0 ≤ (a • h).1 p := (map_zero _).trans_le (nsmul_nonneg pos a p)

abbrev corners (W : Lat.Stage F) (q : ℕ) (h : Deg H) (n : ι) (j : Fin (F.r₁ + 1)) := (W.Y n).all.cen h ((W.vertex F.first (1 / q) j).1 n)

variable (S) in
structure Ray (q : ℕ) (h : Deg H) (n : ι) (i : ℕ) where
  Z (a : ℕ) : Submodule (W.Y n).Cᵐᵒᵖ ((W.M n).obj (F.deg (S.far i) n + a • h))
  rel {a : ℕ} : a ≤ q → (S.N n).1 _ ≤ Z a
  keeps {a b : ℕ} (φ : X.E F.n₀) : a + b ≤ q → (∀ p, X.val _ p φ ≤ (b • h).1 p) → Z a ≤ (Z (a + b)).comap ((W.M n).act _ _ ((W.Y n).all.of (b • h) (Lat.unit (W.Y n) φ).1)).hom

namespace Ray

variable (R : S.Ray q h n i)

def gap (a : ℕ) (T : W.Sub) : ℝ := xs (R.Z a) ((T n).1 _) + xs ((T n).1 _) (R.Z a)

def growth (l : ℝ) : ℝ := xs (R.Z q) ((S.N n).1 _) - l * xs (R.Z 0) ((S.N n).1 _)

def fault {k} (z : Fin k → Subring.center ((W.Y n).all.Alg H)) (a : ℕ) : ℝ := letI A := Submodule.pi .univ fun U : Finset (Fin k) => R.Z (a + #U)
  xs A (.pi .univ fun _ => (S.N n).1 _) - 2 * xs (A.map (diff W n z _)) (.pi .univ fun _ => (S.N n).1 _)

theorem fault_le {k a} (z : Fin k → _) (l : a + k ≤ q) (e : letI D := diff W n z fun U => F.deg (S.far i) n + (a + #U) • h; D.range ≤ D.ker) :
    R.fault z a ≤ defect n z (fun U => R.Z (a + #U)) + defect n z fun U => (S.N n).1 (F.deg (S.far i) n + (a + #U) • h) := by
  have le := Submodule.pi_mono (s := .univ) fun (U : Finset (Fin k)) _ => R.rel (a := a + #U) (by have := U.card_le_univ; simp at this; omega)
  rw [fault, defect, defect]; generalize diff W n z _ = D, Submodule.pi .univ (fun U : Finset (Fin k) => R.Z (a + #U)) = A at le e
  generalize Submodule.pi .univ (fun U : Finset (Fin k) => (S.N n).1 (F.deg (S.far i) n + (a + #U) • h)) = B at le
  have x := (relLength_triangle₂ D.range (A.map D) B).trans (add_le_add ((Submodule.map_top D ▸ relLength_map_left D ⊤ (A.map D)).trans_le
    (relLength_mono₂ le_rfl (sup_le (e.trans (LinearMap.ker_le_comap D)) (A.le_comap_map D)))) le_rfl)
  linarith [relLength_of_le₂ le, excess_eq_sup_bot_sub_bot D.range B, relLength_of_le₂ (le_top (a := A)), relLength_of_le₂ (le_top (a := B)), relLength_of_le₂ (le_top (a := D.range ⊔ B))]

theorem exists_tuple {ν : Deg H} (pos : 0 ≤ ν.1) (t0 : 0 < t) (deg : h = F.deg (tick .one M.q t) n + ν) :
    ∃ V : S.Tuple M n i, ∀ a ≤ q, V.Z (t * a) = (R.Z a).comap ((W.M n).act _ _ ((W.Y n).all.of (a • ν) (Lat.unit (W.Y n) (0 : X.E F.n₀)).1)).hom := by
  let τ j := F.deg (tick .one M.q j) n
  have row j : F.deg ((S.row M j).far i) n = F.deg (S.far i) n + τ j := by simp only [τ, far, F.deg_add]; abel
  have mul (a : ℕ) : τ (t * a) = a • τ t := by simp only [τ, F.deg_by]; push_cast; module
  have add a b : τ (a + b) = τ a + τ b := by simp only [τ, F.deg_by]; push_cast; module
  have zero := val_zero (F := F) pos
  have more {φ : X.E F.n₀} {e : Deg H} (l : ∀ p, X.val _ p φ ≤ e.1 p) (a : ℕ) p : X.val _ p φ ≤ (e + a • ν).1 p := le_add_of_le_of_nonneg (l p) ((map_zero _).ge.trans (zero a p))
  refine ⟨⟨fun j => ⨅ (a) (_ : a ≤ q ∧ j ≤ t * a) (φ : X.E F.n₀) (_ : ∀ p, X.val _ p φ ≤ (τ (t * a) - τ j).1 p),
    (R.Z a).comap ((W.M n).act _ _ ((W.Y n).all.of (τ (t * a) - τ j + a • ν) (Lat.unit (W.Y n) φ).1)).hom,
    fun _ => le_iInf₂ fun a l => le_iInf₂ fun _ _ _ m => R.rel l.1 (GradedSubmodules.act_mem (S.N n) m _ _), fun {j k} φ _ x v m => ?_⟩, fun a l =>
      le_antisymm (iInf₂_le_of_le a ⟨l, le_rfl⟩ (iInf₂_le_of_le 0 (by simp) (by rw [sub_self, zero_add]))) (le_iInf₂ fun b k => le_iInf₂ fun φ x v m => ?_)⟩
  · simp only [Submodule.mem_comap, Submodule.mem_iInf] at m ⊢
    exact fun a l ψ y => Set.mem_of_eq_of_mem (act_of (e := τ k) x (more y a) (by simp only [row, add]; abel) (by rw [add]; abel) v)
      (m a ⟨l.1, by omega⟩ (ψ + φ) fun p => (map_add ..).trans_le ((add_le_add (y p) (x p)).trans_eq (by rw [add]; simp [τ]; ring)))
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_mul_le_mul_left k.2 t0)
  replace x := more x c; rw [show τ (t * (a + c)) - τ (t * a) + c • ν = c • h by rw [mul, mul, deg]; module] at x
  have := R.keeps φ k.1 x m
  erw [Submodule.mem_comap, act_of (h := τ (t * (a + c)) - τ (t * a) + (a + c) • ν) (zero a) x (by rw [row, mul, deg]; module) (by rw [mul, mul, deg]; module), add_zero] at this
  exact this

end Ray

variable [NeZero d]

set_option maxHeartbeats 800000 in
theorem IsStable.exists_ample {𝒯 𝒟 m v} {ν : ι → Deg H} (st : S.IsStable M 𝒯 𝒟 m v) (slow : S.g .slow = 1) (one : 1 ≤ M.C) (l0 : 0 ≤ M.l) (δ0 : 0 < M.δ * m) (t0 : 0 < t)
    (eq : t * q = M.q) (tiny : F.Tiny ν) (cv : ∀ n, IsConvex (ν n).1) (pos : ∀ n, 0 ≤ (ν n).1) {h : ι → Deg H}
    (deg : ∀ n, h n = F.deg (tick .one q 1) n + ν n) (s : Query 𝒟 S.p S.L M.q M.c) :
    ∃ γ T w, -(M.C * M.ε * m) ≤ γ ∧ (∀ τ ∈ 𝒯, -(M.δ * m) ≤ γ + M.ε * (v τ - w τ)) ∧ S.IsModel M 𝒯 T w (M.C * (γ + M.C * M.ε * m)) ∧
      (0 ≤ M.ζ * m → ∀ᶠ n in F.𝒰, ∀ᶠ i in atTop, ∀ a ∈ Set.Icc 1 M.q, xs ⊤ ((S.row M a).space (T a) n i) ≤ M.C ^ 2 * (1 + M.ε) * m * S.unit n i) ∧
      (∀ᶠ n in F.𝒰, ∀ᶠ i in atTop, ∀ a ≤ q, |xs ⊤ ((T (t * a) (2 ^ i) n).1 (F.deg (S.far i) n + a • h n)) - xs ⊤ ((S.row M (t * a)).space (T (t * a)) n i)| ≤ M.δ * m / 2 * S.unit n i) ∧
      ∀ᶠ n in F.𝒰, ∀ᶠ i in atTop, ∀ R : S.Ray q (h n) n i, R.gap 0 (s.solve S.N ⊔ S.N) ≤ M.ζ * m * S.unit n i →
        letI y := M.C * (R.growth M.l + (M.C * M.ε + 2 * M.δ) * m * S.unit n i); (γ - 2 * M.δ * m) * S.unit n i ≤ R.growth M.l ∧ (∀ a ≤ q, R.gap a (T (t * a) (2 ^ i)) ≤ y) ∧
        ∀ a, a + (F.r₁ + 1) ≤ q → R.fault (corners W q (h n) n) a ≤ 2 ^ (F.r₁ + 5) * (y + M.η * m * S.unit n i) := by
  obtain ⟨γ, T, w, γ₁, γ₂, model, all⟩ := st.model s
  refine ⟨γ, T, w, γ₁, γ₂, model, fun ζ0 => ?_, ?_⟩
  · filter_upwards [all, st.size _ le_rfl] with n all size
    filter_upwards [all, size] with i all size a mem
    let U (a : ℕ) : GradedSubmodules (W.M n) := if a = 0 then (s.solve S.N ⊔ S.N) n else ⊤
    have top {a} (p : 1 ≤ a) : U a = ⊤ := ite_eq_right_iff.2 (by omega)
    have low (a b) : U a ≤ U (a + b) := by cases b; exacts [le_rfl, le_top.trans (top (by omega)).ge]
    replace all := (all ⟨fun a => (U a).1 _, fun {a} _ => (le_sup_right.trans ((low 0 a).trans_eq (congrArg U (zero_add a))) : S.N n ≤ U a) _,
      fun {a b} _ _ _ => (low a b _).trans ((U (a + b)).2 ..)⟩ (le_trans (by simp [Tuple.gap, U, space, xs, Rk.eq_zero]) (mul_nonneg ζ0 (S.unit_pos n i).le))).2 a mem.2
    simp only [Tuple.gap, growth, top mem.1, top (mem.1.trans mem.2)] at all
    refine ((le_add_of_nonneg_right ENNReal.toReal_nonneg).trans all).trans ((mul_le_mul_of_nonneg_left
      (add_le_add ((sub_le_self _ (mul_nonneg l0 ENNReal.toReal_nonneg)).trans size) le_rfl) (zero_le_one.trans one)).trans_eq (by ring))
  have step n : h n = F.deg (tick .one M.q t) n + ν n := by rw [deg, ← eq, tick, tick, Nat.cast_mul, div_mul_cancel_left₀ (by positivity), Nat.cast_one, one_div]
  have row (a : ℕ) n i : (a • ν) n + F.deg ((S.row M (t * a)).far i) n = F.deg (S.far i) n + a • h n := by
    simp only [step, far, F.deg_add, F.deg_by, Pi.smul_apply]; push_cast; module
  have flat a : (S.row M a).g .slow = 1 := by simp [slow]
  have e0 : 0 < M.δ * m / 4 := by positivity
  have fam {T v x} (h : S.IsModel M 𝒯 T v x) {a} (l : a ∈ Iic q) := h.family (t * a) (eq ▸ Nat.mul_le_mul_left t (mem_Iic.1 l))
  have same {T v x} (k : S.IsModel M 𝒯 T v x) a (l : a ∈ Iic q) : S.GenericLengthLe (fun n i =>
      |xs ⊤ ((T (t * a) (2 ^ i) n).1 (F.deg (S.far i) n + a • h n)) - xs ⊤ ((S.row M (t * a)).space (T (t * a)) n i)|) (M.δ * m / 2) := by
    have top := IsFamily.const (W := W) (L := S.L) (.top (fam k l).3.pos)
    filter_upwards [length_near _ (flat _) top (fam k l) (tiny.nsmul a) (row a) e0, length _ top (fam k l) (flat _) e0] with n x y
    filter_upwards [x, y] with i x y
    exact ((abs_sub_le ..).trans (add_le_add x ((abs_sub_comm ..).trans_le y))).trans_eq (by simp only [unit]; ring)
  have every {p : ℕ → ι → ℕ → Prop} {s : Finset ℕ} (h : ∀ a ∈ s, ∀ᶠ n in F.𝒰, ∀ᶠ i in atTop, p a n i) := ((eventually_all_finset s).2 h).mono fun _ => (eventually_all_finset s).2
  have faults {T v x} (h : S.IsModel M 𝒯 T v x) := every (s := {a ∈ Iic q | a + (F.r₁ + 1) ≤ q}) fun a k => h.fault (t * a) t t0 (by nlinarith only [(mem_filter.1 k).2, eq, t0])
  have one' n := val_zero (F := F) (pos n)
  refine ⟨by simpa only [mem_Iic] using every (same model), ?_⟩
  filter_upwards [all, every (same model), same st.whole q (by simp), faults model, faults st.whole, every fun a l => coker_le _ (flat (t * a)) (fam model l).3.pos (tiny.nsmul a)
    (fun n => Rough.convex_nsmul (cv n) a) (fun n => unit_mem _ (one' n a)) (by simp) (row a) e0, every (same st.whole)] with n a b c x y u z
  filter_upwards [a, b, c, x, y, u, z] with i all same last f₁ f₂ onto same' R near
  obtain ⟨V, hV⟩ := R.exists_tuple (pos n) t0 (step n)
  let f (a : ℕ) := ((W.M n).act (F.deg ((S.row M (t * a)).far i) n) (F.deg (S.far i) n + a • h n) ((W.Y n).all.of (a • ν n) (Lat.unit (W.Y n) (0 : X.E F.n₀)).1)).hom
  have pull a (l : a ≤ q) A : xs ⊤ (.comap (f a) A) ≤ xs ⊤ A ∧ xs ⊤ A ≤ M.δ * m / 4 * S.unit n i + xs ⊤ (.comap (f a) A) := by
    rw [← relLength_map_left, Submodule.map_top]; exact ⟨relLength_mono₂ le_top le_rfl, (relLength_triangle₂ ..).trans (add_le_add (onto a (mem_Iic.2 l)) le_rfl)⟩
  have zero (N : W.Sub) : xs (V.Z 0) ((N n).1 _) = xs (R.Z 0) ((N n).1 _) ∧ xs ((N n).1 _) (V.Z 0) = xs ((N n).1 _) (R.Z 0) := by
    have (a b) (e : a = b) (A) B (k : B = Submodule.comap ((W.M n).act a b 1).hom A) : xs B ((N n).1 a) = xs A ((N n).1 b) ∧ xs ((N n).1 a) B = xs ((N n).1 b) A := by subst e; simp [k]
    exact this _ _ (by simpa using row 0 n i) _ _ (by simpa [Tests.Filtration.of_one] using hV 0 q.zero_le)
  obtain ⟨low, gaps⟩ := all V ((congrArg₂ _ (zero _).1 (zero _).2).trans_le near)
  have U := mul_pos δ0 (S.unit_pos n i)
  have up : S.growth M n i V.Z ≤ R.growth M.l + 3 / 4 * (M.δ * m * S.unit n i) := by
    rw [growth, Ray.growth, ← (zero _).1, ← eq]
    have x := (pull q le_rfl (R.Z q)).2; have y := (abs_le.1 last).1
    rw [← hV q le_rfl] at x; simp only [relLength_of_le₂ (V.rel eq.le), relLength_of_le₂ (R.rel le_rfl)]
    rw [relLength_of_le₂ le_top, relLength_of_le₂ (le_top (a := V.Z _))] at x; rw [relLength_of_le₂ le_top, relLength_of_le₂ (le_top (a := space ..))] at y
    simp only [space] at y ⊢; linarith only [x, y, U]
  replace gaps a (l : a ≤ q) : R.gap a (T (t * a) (2 ^ i)) ≤ M.C * (R.growth M.l + (M.C * M.ε + 2 * M.δ) * m * S.unit n i) := by
    have form {c} (A B : Submodule (W.Y n).Cᵐᵒᵖ ((W.M n).obj c)) : xs A B + xs B A = 2 * xs ⊤ (A ⊓ B) - xs ⊤ A - xs ⊤ B := by
      linarith [relLength_eq_sub_inf A B, inf_comm B A ▸ relLength_eq_sub_inf B A, relLength_of_le₂ (le_top (a := A)), relLength_of_le₂ (le_top (a := B)), relLength_of_le₂ (le_top (a := A ⊓ B))]
    have k := gaps (t * a) (eq ▸ Nat.mul_le_mul_left t l); grw [up, Tuple.gap, form, hV a l] at k
    have x := (pull a l (R.Z a ⊓ (T (t * a) (2 ^ i) n).1 _)).2.trans (add_le_add le_rfl (relLength_mono₂ le_rfl (inf_le_inf_left ((R.Z a).comap _) ((T (t * a) (2 ^ i) n).2 _ _ _))))
    have y := (abs_le.1 (same a (mem_Iic.2 l))).1
    rw [Ray.gap, form]; simp only [space] at k y; linarith only [k, x, y, (pull a l (R.Z a)).1, mul_le_mul_of_nonneg_right one U.le, U]
  refine ⟨by linarith only [low, up, U], gaps, fun a l => ?_⟩
  have fit (U : Finset (Fin (F.r₁ + 1))) : a + #U ≤ q := by have := U.card_le_univ; simp at this; omega
  have move {T : ℕ → ℕ → W.Sub} {x} (k : (S.row M (t * a)).fault F.first (t / M.q) (T <| t * a + · * t) n i ≤ x)
      (same : ∀ a ∈ Iic q, |xs ⊤ ((T (t * a) (2 ^ i) n).1 (F.deg (S.far i) n + a • h n)) - xs ⊤ ((S.row M (t * a)).space (T (t * a)) n i)| ≤ M.δ * m / 2 * S.unit n i) :
      defect n (corners W q (h n) n) (fun U => (T (t * (a + #U)) (2 ^ i) n).1 (F.deg (S.far i) n + (a + #U) • h n)) ≤ x + 2 ^ (F.r₁ + 1) * (M.δ * m * S.unit n i) := by
    rw [show (t / M.q : ℚ≥0) = 1 / q by rw [← eq, Nat.cast_mul, div_mul_cancel_left₀ (by positivity), one_div]] at k; simp only [mul_comm _ t, ← mul_add] at k
    refine (defect_map (z := corners W q (F.deg (Dir.one.by (1 / q)) n) n) (A := fun U => (S.row M (t * (a + #U))).space (T (t * (a + #U))) n i) (fun U => f (a + #U))
      (fun U j m v => ?_) (fun _ => (T _ _ n).2 _ _ _) fun U => ?_).trans (add_le_add (le_of_eq_of_le (congrArg (fun b : Finset _ → _ => defect n _ fun U =>
        (T (t * (a + #U)) (2 ^ i) n).1 (b U)) (funext fun U => congrArg (F.deg · n) (by ext1 c; cases c <;> simp [far, Leg.up, ← eq]; field_simp; ring))) k) le_rfl)
    · obtain ⟨φ, x, e⟩ := isMonomial_vertex (W := W) F.first (1 / q) j n
      have d : h n = F.deg (Dir.one.by (1 / q)) n + ν n := by rw [deg, tick, Nat.cast_one]
      have c := card_erase_add_one m; have r := row (a + #(U.erase j)) n i; have r' := row (a + #U) n i
      simp only [corners, ← e]; rw [Pi.smul_apply] at r r'
      refine (act_of (one' n _) (f := h n) (fun p => d ▸ le_add_of_le_of_nonneg (x p) (pos n p)) r rfl v).trans (.symm ?_)
      rw [add_comm φ]; exact act_of x (one' n _) (by nth_rw 1 [← c] at r'; nth_rw 2 [← c] at r'; linear_combination (norm := module) r - r' - d) (by rw [← c, d]; module) v
    have x : xs ⊤ (f (a + #U)).range ≤ M.δ * m / 4 * S.unit n i := onto _ (mem_Iic.2 (fit U))
    linarith only [x, (abs_le.1 (same _ (mem_Iic.2 (fit U)))).1]
  have k : a ∈ {a ∈ Iic q | a + (F.r₁ + 1) ≤ q} := by simp; omega
  refine (R.fault_le _ l (range_diff (e := h n) (c := F.deg (S.far i) n + a • h n) (fun _ => Tests.Filtration.of_mem ..) fun _ => by module)).trans
    ((add_le_add ((Generic.defect_le ..).trans (add_le_add (move (f₁ a k) same) (sum_le_card_nsmul _ _ _ fun U _ =>
      (add_comm ..).trans_le (gaps _ (fit U))))) (move (T := fun _ => S.rel) (f₂ a k) same')).trans ?_)
  simp only [card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]; push_cast
  have x := mul_pos model.pos (S.unit_pos n i); have y := mul_pos st.whole.pos (S.unit_pos n i)
  have big : M.C * (γ + M.C * M.ε * m) * S.unit n i + M.δ * m * S.unit n i / 4 ≤ M.C * (R.growth M.l + (M.C * M.ε + 2 * M.δ) * m * S.unit n i) := by
    linear_combination M.C * (low + up) + M.δ * m * S.unit n i / 4 * one
  generalize M.C * (R.growth M.l + _) = z at big
  rw [pow_add 2 _ 5, pow_succ]; nlinarith only [big, x, y, U, one_le_pow₀ (n := F.r₁) (one_le_two (α := ℝ))]

end FormsAsCovers.Summit.Products.Generic.Site
