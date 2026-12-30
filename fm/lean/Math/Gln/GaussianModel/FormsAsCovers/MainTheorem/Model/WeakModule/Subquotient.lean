import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.Closure
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.TermwiseAction

noncomputable section

namespace FormsAsCovers.Summit.Weak
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over Matrix
open GaussianFoundations.TestsBoundedBy (odd spare)

variable {P F L S α β γ : Type} [Divisors P] [OpField F] [OpField L] [Ring S] [Fintype β] {d k : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {a b v : Deg H}
  {G : Degrees H} {n : Deg H → ℕ} {sec : (P → ℝ) → AddSubgroup S}

local notation "𝐡" => Tests.Space.polar H

local notation "⟪" x "⟫" => Matrix.diagonal fun _ => x

local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable (F k) in
structure Piece where
  (p q : Fin k → F)
  (w e e₀ : F)
  units (i j : Fin k) : q i * p j = if i = j then w else 0
  total : ∑ i, p i * q i = 1
  mem (i : Fin k) : e ∣ q i
  kill (i : Fin k) : p i * e₀ = 0
  rest : e₀ ∣ (1 - w) * e

namespace Piece
variable (π : Piece F k) {x y z : F}

@[simps] def map (φ : F →+* L) : Piece L k := ⟨(φ <| π.p ·), (φ <| π.q ·), φ π.w, φ π.e, φ π.e₀, fun _ _ => by rw [← _root_.map_mul, π.units, apply_ite φ, φ.map_zero],
  by simpa using congrArg φ π.total, fun _ => map_dvd φ (π.mem _), fun i => by simpa using congrArg φ (π.kill i), by simpa using map_dvd φ π.rest⟩

def Keeps (x : F) : Prop := π.e ∣ x * π.e ∧ π.e₀ ∣ x * π.e₀

def sum : F →+ F := .mk' (fun x => ∑ i, π.p i * x * π.q i) fun _ _ => by simp only [mul_add, add_mul, Finset.sum_add_distrib]

theorem sum_apply (x) : π.sum x = ∑ i, π.p i * x * π.q i := rfl

theorem map_sum (φ : F →+* L) (x) : (π.map φ).sum (φ x) = φ (π.sum x) := by simp [sum_apply]

variable {π}

theorem Keeps.dvd (h : π.Keeps x) (m : π.e ∣ z) : π.e ∣ x * z := h.1.trans (mul_dvd_mul_left x m)

theorem Keeps.comm (h : π.Keeps x) (m : π.e ∣ z) (i) : π.sum x * (π.p i * z) = π.p i * (x * z) := by
  obtain ⟨u, e⟩ := h.2.trans (mul_dvd_mul_left x (π.rest.trans (mul_dvd_mul_left _ m)))
  have := congrArg (π.p i * ·) e
  simp only [← mul_assoc _ π.e₀, π.kill, zero_mul, one_sub_mul, mul_sub, sub_eq_zero] at this
  rw [this, sum_apply, Finset.sum_mul]; simp [mul_assoc, ← mul_assoc (π.q _), π.units]

theorem Keeps.mul (h : π.Keeps x) (l : π.Keeps y) : π.sum (x * y) = π.sum x * π.sum y := by
  rw [π.sum_apply y, Finset.mul_sum, π.sum_apply (x * y)]; exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc (π.p i) y, h.comm (l.dvd (π.mem i))]; simp only [mul_assoc]

theorem map_eq [Fintype α] [DecidableEq α] [DecidableEq β] (M : Matrix α β F) : M.map π.sum = ∑ i, ⟪π.p i⟫ ⬝ M ⬝ ⟪π.q i⟫ := by ext; simp [sum_apply, Matrix.sum_apply]

end Piece

theorem exists_factor [Fintype α] [DecidableEq α] {e : F} {M : Matrix α γ F} (h : ∀ i j, e ∣ M i j) : ∃ N : Matrix α γ F, M = ⟪e⟫ ⬝ N := by
  choose N e using h; exact ⟨.of N, by ext; simp [e]⟩

theorem rk_mul_add_sum [Fintype α] {T : Matrix α β F} {M : Matrix β α F} {E : Fin k → Matrix α α F} {r} (h : ∀ i, Mx.rk (E i) ≤ r) : Mx.rk (T * M + ∑ i, E i) ≤ Mx.rk M + k * r :=
  (Mx.rk_add_le ..).trans (add_le_add (Mx.rk_mul_le_right ..) ((Finset.le_sum_of_subadditive (Mx.rk : Matrix α α F → ℝ) Mx.rk_zero.le Mx.rk_add_le _ _).trans
    (by simpa using Finset.sum_le_card_nsmul .univ _ r fun i _ => h i)))

namespace Rows
variable (R : Rows F G n sec) (π : Piece F k)

def All (p : F → Prop) : Prop := ∀ ⦃a b : Deg H⦄ ⦃s⦄, s ∈ sec ↑(b - a) → ∀ i j, p (R.act a b s i j)

@[simps] def cut (h : R.All π.Keeps) : Rows F G n sec :=
  ⟨fun a b s => (R.act a b s).map π.sum, fun m k => by rw [R.add m k, Matrix.map_add _ (map_add π.sum)],
    fun g m k => by rw [← R.mul g m k]; ext; simp [mul_apply, (h k _ _).mul (h m _ _)], fun s g => by simp [R.off s g], R.one⟩

theorem keeps_iff (cv : ∀ {a}, G a → IsConvex a.1) {e : F} (c : ∀ a, R.act a a 1 ⬝ ⟪e⟫ = ⟪e⟫ ⬝ R.act a a 1) : R.Keeps (fun a => Mx.img (R.act a a 1 ⬝ ⟪e⟫)) ↔ R.All (e ∣ · * e) := by
  refine ⟨fun h a b s m i j => ?_, fun h => ⟨by rintro a _ - ⟨v, rfl⟩; rw [Mx.lin_apply, mulVec_mulVec, ← mul_assoc, R.mul_one (R.one a)], ?_⟩⟩
  · by_cases g : G a ∧ G b; swap; simp [R.off s g]
    obtain ⟨u, q⟩ := h.mem (cv g.1) (cv g.2) m ⟨Pi.single j 1, rfl⟩
    rw [Mx.lin_apply, Mx.lin_apply, mulVec_mulVec, ← Matrix.mul_assoc, R.mul_one m, c, ← mulVec_mulVec, mulVec_single_one] at q
    exact ⟨(R.act b b 1 *ᵥ u) i, by simpa [mulVec_diagonal, -mulVec_mulVec] using (congrFun q i).symm⟩
  rintro a b s _ - - m ⟨v, rfl⟩
  obtain ⟨N, q⟩ := exists_factor (e := e) (M := R.act a b s ⬝ ⟪e⟫) (by simpa using h m)
  exact ⟨N *ᵥ v, by simp only [Mx.lin_apply, mulVec_mulVec]; rw [Matrix.mul_assoc, ← q, ← Matrix.mul_assoc, ← Matrix.mul_assoc, R.one_mul m, R.mul_one m]⟩

theorem rk_apart {e : F} (h : e ⫫ R.act a a 1) : R.act a a 1 ⬝ ⟪e⟫ = ⟪e⟫ ⬝ R.act a a 1 ∧ Mx.rk (R.act a a 1 ⬝ ⟪e⟫) = ‖e‖ * R.dim a := by
  have : R.act a a 1 ⬝ ⟪e⟫ = e • R.act a a 1 := Matrix.ext fun i j => (mul_diagonal ..).trans (h.symm.of fun _ e => congrFun₂ e i j).commute
  exact this ▸ ⟨smul_eq_diagonal_mul .., Mx.rk_smul h⟩

variable {R π} in
theorem Kernels.cut {r Δ : ℝ} (ker : R.Kernels a v r) (h : R.All π.Keeps) (l : Mx.rk (R.act (a + v) (a + v) 1 ⬝ ⟪π.e₀⟫) ≤ Mx.rk (R.act a a 1 ⬝ ⟪π.e₀⟫) + Δ) :
    (R.cut π h).Kernels a v (k * (3 * r + Δ)) := fun s m u => by
  specialize ker s m u
  rw [← add_sub_cancel_left a v] at m
  obtain ⟨⟨N, n⟩, N', n'⟩ := And.intro (exists_factor (e := π.e₀) (M := R.act a (a + v) s ⬝ ⟪π.e₀⟫) (by simpa using (h m · · |>.2)))
    (exists_factor (e := π.e₀) (M := R.act a a 1 ⬝ ⟪π.e₀⟫) (by simpa using (h (R.one a) · · |>.2)))
  choose E q using fun i => exists_factor (e := π.e₀) (M := ⟪1 - π.w⟫ ⬝ (R.act a (a + v) s ⬝ ⟪π.q i⟫)) fun x y => by
    simpa using π.rest.trans (mul_dvd_mul_left _ ((h m x y).dvd (π.mem i)))
  have x := R.mul_one m; have y := R.one_mul m; have z := R.mul_one (R.one a); have w := R.mul_one (R.one (a + v))
  simp only [Rows.dim, cut_act] at ker ⊢
  generalize R.act a (a + v) s = M, R.act a a 1 = U, R.act (a + v) (a + v) 1 = V at *
  obtain ⟨T, reg, left, right⟩ : ∃ T : Matrix _ _ F, M * T * M = M ∧ U * T = T ∧ T * V = T := let ⟨B, e, _⟩ := Mx.regular M
    ⟨U * B * V, by simp only [← Matrix.mul_assoc, x]; rw [Matrix.mul_assoc _ V, y, e], by simp only [← Matrix.mul_assoc, z], by rw [Matrix.mul_assoc, w]⟩
  have d := rk_frobenius M U (U - T * M)
  rw [x, Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, left, reg, x, z, sub_self, Mx.rk_zero] at d
  have each i : Mx.rk (⟪π.p i⟫ ⬝ (U - T * M) ⬝ ⟪π.q i⟫ + ⟪π.p i⟫ ⬝ T ⬝ ⟪π.e₀⟫ ⬝ E i) ≤ 3 * r + Δ := by
    have f := rk_frobenius (⟪π.p i⟫ ⬝ T) (V ⬝ ⟪π.e₀⟫) N
    have g := rk_frobenius M U ⟪π.e₀⟫
    have o : Mx.rk (⟪π.p i⟫ ⬝ (U - T * M) ⬝ ⟪π.e₀⟫) ≤ _ := (Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_right ..)
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, n', ← Matrix.mul_assoc, diagonal_mul_diagonal, π.kill, diagonal_zero, Matrix.zero_mul, zero_sub, Mx.rk_neg] at o
    simp only [Matrix.mul_assoc, ← n, ← Matrix.mul_assoc T V, right, ← Matrix.mul_assoc V M, y] at f o
    grw [Mx.rk_add_le, Mx.rk_mul_le_left _ (E i), Mx.rk_mul_le_left _ ⟪π.q i⟫, Mx.rk_mul_le_right ⟪π.p i⟫, Matrix.mul_assoc]
    rw [x] at g; linarith
  rw [show U.map π.sum = T.map π.sum * M.map π.sum + ∑ i, (⟪π.p i⟫ ⬝ (U - T * M) ⬝ ⟪π.q i⟫ + ⟪π.p i⟫ ⬝ T ⬝ ⟪π.e₀⟫ ⬝ E i) by
    simp only [Piece.map_eq, Matrix.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_sum, Matrix.mul_assoc, ← q, ← Matrix.mul_assoc ⟪π.q i⟫, diagonal_mul_diagonal, π.units]
    rw [Fintype.sum_eq_single i fun j n => by simp [n.symm], ← diagonal_sub]; simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, -diagonal_sub]]
  exact rk_mul_add_sum each

theorem Keeps.mem_of_right {R : Rows F G n Y.all.sec} {m : Deg H → ℕ} {W : ∀ a, Matrix (Fin (n a)) (Fin (m a)) F} (h : R.Keeps (Mx.img <| W ·)) (big : X.IsBig H) (c : IsConvex a.1)
    (right : ∀ ε > 0, ∃ᶠ θ : ℝ in 𝓝[>] 0, Mx.rk (W (a + θ • 𝐡)) ≤ Mx.rk (W a) + ε ∧ R.Kernels a (θ • 𝐡) ε) {v} (fix : R.act a a 1 *ᵥ v = v)
    (l : ∀ θ > (0 : ℝ), R.act a _ 1 *ᵥ v ∈ Mx.img (W (a + θ • 𝐡))) : v ∈ Mx.img (W a) := by
  obtain ⟨U, e⟩ := Mx.exists_eq_img ((Mx.fg_img (W a)).sup (Submodule.fg_span_singleton v))
  have le {Z} (p : Mx.img (W a) ≤ Z) (q : v ∈ Z) : Mx.img U ≤ Z := e ▸ sup_le p ((Submodule.span_singleton_le_iff_mem ..).2 q)
  refine ((saturated_iff_fg.2 (Mx.fg_img _)).eq_of_le (le_sup_left.trans e.le) bot_le ?_ (Rk.ne_top _ _)).ge (e.le (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))
  rw [Mx.Rk_img, Mx.Rk_img]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε p => ?_)
  obtain ⟨θ, ⟨near, thin⟩, pos⟩ := ((right _ (half_pos p)).and_eventually self_mem_nhdsWithin).exists
  have o := Y.all.one (big.smul pos).nonneg
  have f := rk_frobenius (R.act a (a + θ • 𝐡) 1) (R.act a a 1) U
  rw [R.mul_one (mem_step (u := θ • 𝐡) o a), ← Rows.dim, show R.act a a 1 * U = U from mulVec_ext fun w => (mulVec_mulVec ..).symm.trans
    (le (Z := (Mx.lin (R.act a a 1)).eqLocus .id) (fun _ => h.one c) fix ⟨w, rfl⟩)] at f
  linarith [thin 1 o isUnit_one, Mx.rk_le_of_le_map (b := R.act a (a + θ • 𝐡) 1 * U) (a := W (a + θ • 𝐡)) .id (by
    rw [Submodule.map_id, Mx.img_mul, Submodule.map_le_iff_le_comap]; exact le (fun _ => h.mem c (isConvex_add c (le_of_lt pos) rfl) (mem_step (u := θ • 𝐡) o a)) (l θ pos))]

end Rows

variable [Consts Y.C F] (A : Action G (emb Y.C F)) (π : Piece F k) (ψ : L →+* F) (R : Rows L G A.n Y.all.sec)

structure Cut : Prop where
  isConvex {a : Deg H} : G a → IsConvex a.1
  lies : (∀ i, Lies (.range odd) (π.p i)) ∧ Lies (.range odd) π.e ∧ Lies (.range odd) π.e₀
  apart (a : Deg H) : π.e ⫫ A.R.act a a 1 ∧ π.e₀ ⫫ A.R.act a a 1
  all : A.R.All π.Keeps
  eq {a b : Deg H} {s : Y.Ring} : s ∈ Y.all.sec ↑(b - a) → (A.R.act a b s).map π.sum = (R.act a b s).map ψ
  comm (i j : Fin k) (x : L) : Commute (π.p i * π.q j) (ψ x)
  odd {x : L} : Lies (.range odd) x → Lies (.range odd) (ψ x)

namespace Cut
variable {A π ψ R} (h : Cut A π ψ R) (C : Conversion Y F) [C.Fits A] (big : X.IsBig H)
include h

omit h in
theorem growth {R : Rows F G n sec} {e : F} (l : ∀ a, e ⫫ R.act a a 1) {Δ} (p : 0 ≤ Δ) (g : R.dim b ≤ R.dim a + Δ) : Mx.rk (R.act b b 1 ⬝ ⟪e⟫) ≤ Mx.rk (R.act a a 1 ⬝ ⟪e⟫) + Δ := by
  rw [(R.rk_apart (l a)).2, (R.rk_apart (l b)).2]; nlinarith [norm_nonneg e, Laurent.rank_le_one e]

omit h in
theorem one_eq (e : F) (a) : (C.rows A big).act a a 1 ⬝ ⟪C.values e⟫ = (A.R.act a a 1 ⬝ ⟪e⟫).map C.values := by rw [C.one A big le_rfl, Matrix.map_mul, diagonal_map C.values.map_zero]

theorem all_true : (C.rows A big).All (π.map C.values).Keeps ∧ (C.wide A big).All (π.map C.values).Keeps := by
  have key {e} (o : Lies (.range TestsBoundedBy.odd) e) (l : ∀ a, e ⫫ A.R.act a a 1) (old : A.R.All (e ∣ · * e)) :
      (C.rows A big).All (C.values e ∣ · * C.values e) ∧ (C.wide A big).All (C.values e ∣ · * C.values e) := by
    have c a := (A.R.rk_apart (l a)).1
    have one a : (C.wide A big).act a a 1 = (C.rows A big).act a a 1 := (map_one Y.seq ▸ C.wide_steady A big (A.R.one a)).trans (C.one A big le_rfl).symm
    have c' a : (C.rows A big).act a a 1 ⬝ ⟪C.values e⟫ = ⟪C.values e⟫ ⬝ (C.rows A big).act a a 1 := by
      rw [one_eq, c, C.one A big le_rfl, Matrix.map_mul, diagonal_map C.values.map_zero]
    rw [← Rows.keeps_iff _ h.isConvex c', ← Rows.keeps_iff _ h.isConvex (by simpa only [one] using c')]
    simp only [one, one_eq]
    exact C.keeps big (fun a i j => by rw [mul_diagonal]; exact (lying F _).mul_mem (A.odd_one (A.R.one a) i j) o) ((A.R.keeps_iff h.isConvex c).2 old)
      fun _ _ g _ p => ((A.upper g p).mono fun _ k => growth l p.le k.1).frequently
  have x := key h.lies.2.1 (h.apart · |>.1) fun _ _ _ m i j => (h.all m i j).1
  have y := key h.lies.2.2 (h.apart · |>.2) fun _ _ _ m i j => (h.all m i j).2
  exact ⟨fun _ _ _ m i j => ⟨x.1 m i j, y.1 m i j⟩, fun _ _ _ m i j => ⟨x.2 m i j, y.2 m i j⟩⟩

def rows := (C.rows A big).cut _ (h.all_true C big).1

def wide := (C.wide A big).cut _ (h.all_true C big).2

variable {s : Y.Ring}

theorem steady (m : s ∈ Y.all.sec ↑(b - a)) : (h.wide C big).act a b (Y.seq fun _ => s) = (R.act a b s).map (C.values.comp ψ) := by
  rw [wide, Rows.cut_act, C.wide_steady A big m]; exact Matrix.ext fun i j => (π.map_sum ..).trans (congrArg C.values (congrFun₂ (h.eq m) i j))

theorem seq {t : _ → Y.Ring} (m : ∀ q, t q ∈ Y.all.sec ↑(b - a)) : (h.wide C big).act a b (Y.seq t) = limitMatrix fun q => (R.act a b (t q)).map (C.copy.comp ψ) := by
  rw [wide, Rows.cut_act, C.wide_seq A big (.of_forall m)]
  refine Matrix.ext fun i j => ?_
  change ∑ l, mk₃ (fun _ => C.copy (π.p l)) * mk₃ (fun q => C.copy (A.R.act a b (t q) i j)) * mk₃ (fun _ => C.copy (π.q l)) = mk₃ _
  simp only [← _root_.map_mul, ← _root_.map_sum]
  exact congrArg _ (funext fun q => .trans (by simp [Piece.sum_apply]) (congrArg C.copy (congrFun₂ (h.eq (m q)) i j)))

theorem terms (m : s ∈ Y.all.sec ↑(b - a)) : (h.rows C big).act a b (spread C.extend s) = (h.wide C big).act a b (Y.flat.fn (spread (Conversion.toFlat Y) s)) :=
  congrArg (Matrix.map · _) (C.terms A big m)

theorem fixed {f : Y.F} (m : (fun _ => UltraPower.diag late f) ∈ Y.all.sec ↑(b - a)) :
    (h.rows C big).act a b (spread C.extend fun _ => UltraPower.diag late f) = (R.act a b fun _ => UltraPower.diag late f).map (C.values.comp ψ) := by
  rw [rows, Rows.cut_act, C.fixed A big m]; exact Matrix.ext fun i j => (π.map_sum ..).trans (congrArg C.values (congrFun₂ (h.eq m) i j))

theorem one (l : a.1 ≤ b.1) : (h.rows C big).act a b 1 = (R.act a b 1).map (C.values.comp ψ) := by
  rw [rows, Rows.cut_act, C.one A big l]; exact Matrix.ext fun i j => (π.map_sum ..).trans (congrArg C.values (congrFun₂ (h.eq (Y.all.one (sub_nonneg.2 l))) i j))

theorem const (c) : (h.rows C big).act a a (C.Y'.const c) = ev (UltraPower.mk late c) • (h.rows C big).act a a 1 := by
  rw [rows, Rows.cut_act, Rows.cut_act, C.const]
  exact Matrix.ext fun i j => (Finset.sum_congr rfl fun l _ => (congrArg (· * _) (((lies_ev _).apart (C.lies_values (h.lies.1 l)) disjoint_halves).commute.symm.left_comm _)).trans
    (mul_assoc ..)).trans (Finset.mul_sum .univ (fun l => C.values (π.p l) * (C.rows A big).act a a 1 i j * C.values (π.q l)) _).symm

theorem kernels {r Δ} (ker : (C.rows A big).Kernels a v r) (p : 0 ≤ Δ) (g : A.R.dim (a + v) ≤ A.R.dim a + Δ) : (h.rows C big).Kernels a v (k * (3 * r + Δ)) :=
  ker.cut _ (by simpa only [Piece.map_e₀, one_eq, Action.rk_map] using growth (h.apart · |>.2) p g)

set_option maxHeartbeats 800000 in
theorem keeps {m : Deg H → ℕ} {W : ∀ a, Matrix (Fin (A.n a)) (Fin (m a)) L} (o : ∀ a i j, Lies (.range TestsBoundedBy.odd) (W a i j)) (old : R.Keeps (Mx.img <| W ·))
    (right : ∀ ⦃b : Deg H⦄, IsConvex b.1 → G b → ∀ ε > 0, ∃ᶠ θ : ℝ in 𝓝[>] 0, Mx.rk (W (b + θ • 𝐡)) ≤ Mx.rk (W b) + ε) :
    (h.rows C big).Keeps (fun a => Mx.img ((W a).map (C.values.comp ψ))) ∧ (h.wide C big).Keeps fun a => Mx.img ((W a).map (C.values.comp ψ)) := by
  replace old : (A.R.cut π h.all).Keeps fun a => Mx.img ((W a).map ψ) :=
    ⟨fun c => by rw [Rows.cut_act, h.eq (R.one _)]; exact (old.change ψ).one c, fun p q m => by rw [Rows.cut_act, h.eq m]; exact (old.change ψ).mem p q m⟩
  obtain ⟨Z, sat, iff⟩ : ∃ Z : ∀ a, Submodule Fᵐᵒᵖ (Fin (A.n a) → F), (∀ a, Saturated (Z a)) ∧
      ∀ {a z}, z ∈ Z a ↔ z ∈ Mx.img (A.R.act a a 1 ⬝ ⟪π.e⟫) ∧ ∀ i, ⟪π.p i⟫ *ᵥ z ∈ Mx.img ((W a).map ψ) :=
    ⟨fun a => Mx.img (A.R.act a a 1 ⬝ ⟪π.e⟫) ⊓ ⨅ i, (Mx.img ((W a).map ψ)).comap (Mx.lin ⟪π.p i⟫),
      fun _ => (saturated_iff_fg.2 (Mx.fg_img _)).inf (.iInf fun _ => (saturated_iff_fg.2 (Mx.fg_img _)).comap _), and_congr .rfl (Submodule.mem_iInf _)⟩
  have c a := (A.R.rk_apart (h.apart a).1).1
  have top := (A.R.keeps_iff h.isConvex c).2 fun _ _ _ m i j => (h.all m i j).1
  have dvd {a z} : z ∈ Mx.img (A.R.act a a 1 ⬝ ⟪π.e⟫) → ∀ j, π.e ∣ z j := by rintro ⟨u, rfl⟩ j; rw [c, Mx.lin_apply, ← mulVec_mulVec, mulVec_diagonal]; exact dvd_mul_right ..
  have comm {a b : Deg H} {s z} (m : s ∈ Y.all.sec ↑(b - a)) (l : ∀ j, π.e ∣ z j) i : ⟪π.p i⟫ *ᵥ A.R.act a b s *ᵥ z = (A.R.cut π h.all).act a b s *ᵥ ⟪π.p i⟫ *ᵥ z := funext fun x => by
    rw [mulVec_diagonal, funext (mulVec_diagonal _ z)]; simp [mulVec, dotProduct, Finset.mul_sum, (h.all m _ _).comm (l _)]
  have sub : A.R.Keeps Z := ⟨fun c m => top.one c (iff.1 m).1, fun p q m l => iff.2 ⟨top.mem p q m (iff.1 l).1, fun i => comm m (dvd (iff.1 l).1) i ▸ old.mem p q m ((iff.1 l).2 i)⟩⟩
  have diag {n : ℕ} {x : F} (l : Lies (.range TestsBoundedBy.odd) x) (i j : Fin n) : Lies (.range TestsBoundedBy.odd) (⟪x⟫ i j) := by rw [diagonal_apply]; split; exacts [l, (lying F _).zero_mem]
  choose Q e using fun a => exists_odd_img (sat a) fun g z l => iff.2 ⟨let ⟨u, q⟩ := (iff.1 l).1
    ⟨_, (spare_mulVec g (fun i j => by rw [mul_diagonal]; exact (lying F _).mul_mem (A.odd_one (A.R.one a) i j) h.lies.2.1) u).trans (congrArg _ q)⟩, fun i => let ⟨u, q⟩ := (iff.1 l).2 i
    ⟨_, ((spare_mulVec g (M := (W a).map ψ) (fun i j => h.odd (o a i j)) u).trans (congrArg _ q)).trans (spare_mulVec g (diag (h.lies.1 i)) z).symm⟩⟩
  have thin {a} (g : G a) ε (q : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0, (A.R.cut π h.all).Kernels a (θ • 𝐡) ε := by
    obtain ⟨η, z, small⟩ := exists_pos_mul_lt q (4 * k)
    filter_upwards [A.upper g z] with θ l s m u
    linarith [l.2.cut h.all (growth (R := A.R) (e := π.e₀) (h.apart · |>.2) z.le l.1) s m u]
  have closed (a : Deg H) (p : IsConvex a.1) : A.plus Z a ≤ Z a := fun z l => by
    have fix := (Action.keeps_plus sub big).one p l
    by_cases g : G a; swap; rw [← fix, A.R.off _ (g ·.1), zero_mulVec]; exact zero_mem _
    have up (θ : ℝ) (q : θ > 0) := iff.1 ((sat (a + θ • 𝐡)).closure_eq.le (Action.plus_le sub big p q rfl l))
    have m := top.mem_of_right big p (fun _ q => ((A.upper g q).mono fun _ k => ⟨growth (R := A.R) (e := π.e) (h.apart · |>.1) q.le k.1, k.2⟩).frequently) fix fun θ q => (up θ q).1
    refine iff.2 ⟨m, fun i => old.mem_of_right big p (fun ε q => ?_) ?_ fun θ q => ?_⟩
    · simpa only [Action.rk_map] using (right p g ε q).and_eventually (thin g ε q)
    · rw [← comm (R.one a) (dvd m), fix]
    · rw [← comm (Action.one_mem big q rfl) (dvd m)]; exact (up θ q).2 i
  have new := (C.keeps (A := A) (W := fun a => (Q a).map od) big (fun a i j => lies_range_odd_oddEmbedding (Q a i j)) (by simpa only [e] using sub)
    (Action.right_of_plus (W := fun a => (Q a).map od) sub big fun a p => (e a).trans ((Action.le_plus sub big p).antisymm (closed a p))))
  suffices ∀ {S : Type} [Ring S] {sec : _ → AddSubgroup S} {N : Rows C.Y'.C G A.n sec} (all : N.All (π.map C.values).Keeps), (∀ a, N.act a a 1 = (A.R.act a a 1).map C.values) →
      N.Keeps (fun a => Mx.img (((Q a).map od).map C.values)) → (N.cut _ all).Keeps fun a => Mx.img ((W a).map (C.values.comp ψ)) from
    ⟨this _ (fun _ => C.one A big le_rfl) new.1, this _ (fun a => map_one Y.seq ▸ C.wide_steady A big (A.R.one a)) new.2⟩
  clear new; intro S _ sec N all one new
  refine ⟨fun {a _} p l => ?_, ?_⟩
  · have := (old.change C.values).one p l
    rw [Rows.map_act, Rows.cut_act, h.eq (R.one a)] at this
    exact (congrArg (· *ᵥ _) (Matrix.ext fun i j => (congrArg _ (congrFun₂ (one a) i j)).trans ((π.map_sum ..).trans (congrArg C.values (congrFun₂ (h.eq (R.one a)) i j))))).trans this
  rintro a b s _ p q m ⟨v, rfl⟩
  rw [Rows.cut_act, Piece.map_eq, sum_mulVec]
  refine sum_mem fun i _ => ?_
  obtain ⟨D, x⟩ := Mx.img_le_img.1 (show Mx.img (A.R.act a a 1 * (⟪π.q i⟫ ⬝ (W a).map ψ)) ≤ Mx.img ((Q a).map od) by
    rintro _ ⟨u, rfl⟩
    obtain ⟨t, f⟩ := π.mem i
    refine (e a).ge (iff.2 ⟨⟨(⟪t⟫ ⬝ (W a).map ψ) *ᵥ u, by simp only [f, Mx.lin_apply, mulVec_mulVec, ← diagonal_mul_diagonal, Matrix.mul_assoc]⟩, fun j => ?_⟩)
    rw [Mx.lin_apply, ← mulVec_mulVec, ← mulVec_mulVec, comm (R.one a) fun _ => by rw [mulVec_diagonal]; exact (π.mem i).mul_right _]
    refine old.mem p p (R.one a) ⟨(π.p j * π.q i) • u, funext fun x => ?_⟩
    rw [mulVec_diagonal, mulVec_diagonal, ← mul_assoc]; simp [mulVec, dotProduct, Finset.mul_sum, (h.comm j i _).left_comm])
  obtain ⟨E, y⟩ := Mx.img_le_img.1 (show Mx.img (⟪π.p i⟫ ⬝ (Q b).map od) ≤ Mx.img ((W b).map ψ) by
    rintro _ ⟨u, rfl⟩; rw [Mx.lin_apply, ← mulVec_mulVec]; exact (iff.1 ((e b).le ⟨u, rfl⟩)).2 i)
  obtain ⟨u, z⟩ := new.mem p q m ⟨D.map C.values *ᵥ v, rfl⟩
  replace x := congrArg (Matrix.map · C.values) x; replace y := congrArg (Matrix.map · C.values) y
  simp only [Matrix.map_mul, diagonal_map C.values.map_zero, ← one] at x y
  simp only [Mx.lin_apply, mulVec_mulVec, ← x, ← Matrix.mul_assoc, Rows.mul_one _ m] at z
  refine ⟨E.map C.values *ᵥ u, (mulVec_mulVec ..).trans ((congrArg (· *ᵥ u) y.symm).trans ?_)⟩
  rw [← mulVec_mulVec, z]; simp only [← mulVec_mulVec]; rfl

end Cut

end FormsAsCovers.Summit.Weak
