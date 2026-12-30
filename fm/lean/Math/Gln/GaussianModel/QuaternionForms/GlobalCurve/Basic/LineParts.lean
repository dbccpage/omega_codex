import Gln.GaussianModel.QuaternionForms.GlobalCurve.Basic.Defs

noncomputable section
namespace QuaternionForms.Global
open GaussianFoundations.Laurent Function Finset
open scoped PowerSeries
open PowerSeries (coeff)
variable {k R L : Type} [OpField k] [NRing R] [HasConst R] [CField L] {γ : Type*} [MulAction 𝔖 γ] [Nominal γ] {n : ℕ} {s t : k} {f g : k⟦X⟧}
  {u : ℕ → ℕ → k}

namespace Nil

structure Shift (n : ℕ) (s : k) (u : ℕ → ℕ → k) : Prop where
  mul {i j j' l} : j < n → u i j * u j' l = if j = j' then u i l else 0
  sum : ∑ i ∈ range n, u i i = 1
  step (i j) : s * u i j = u (i + 1) j
  zero {i j} : n ≤ i → u i j = 0

theorem exists_shift (n) (z : γ) : ∃ (s : k) (u : _), Shift (n + 1) s u ∧ s ⫫ z ∧ u ⫫ z := by
  obtain ⟨e, m, o, -⟩ := exists_matrix_units k (Fin (n + 1))
  let u (i j : ℕ) : k := if h : i < n + 1 ∧ j < n + 1 then e ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
  have mul {i j j' l} (h : j < n + 1) : u i j * u j' l = if j = j' then u i l else 0 := by simp only [u]; split_ifs <;> simp_all
  have zero {i j} (h : n + 1 ≤ i) : u i j = 0 := dite_eq_right (by omega)
  have step i j : (∑ l ∈ range (n + 1), u (l + 1) l) * u i j = u (i + 1) j := by
    rw [sum_mul, sum_congr rfl fun l h => mul (mem_range.1 h), sum_ite_eq', ite_eq_left_iff]
    exact fun h => (zero (by grind)).symm
  have sum : ∑ i ∈ range (n + 1), u i i = 1 := by rw [sum_range, ← o]; exact sum_congr rfl fun i _ => dite_eq_left ⟨i.2, i.2⟩
  obtain ⟨g, a⟩ := exists_apart_copy (∑ l ∈ range (n + 1), u (l + 1) l, u) z
  exact ⟨_, g • u, ⟨fun h => by simp [← smul_mul', mul h], by simp [← smul_sum, sum], by simp [← smul_mul', step], fun h => by simp [zero h]⟩, prod_apart.1 a⟩

namespace Shift
variable (h : Shift n s u)
include h

theorem pow (m i j) : s ^ m * u i j = u (i + m) j := by induction m <;> simp [pow_succ', mul_assoc, h.step, add_assoc, *]
theorem ext {a b : k} (e : ∀ i, a * u i i = b * u i i) : a = b := by simpa [← mul_sum, h.sum] using sum_congr (s₁ := range n) rfl fun i _ => e i
theorem nil : s ^ n = 0 := h.ext fun i => by simp [h.pow, h.zero]

end Shift

def ev (n : ℕ) (s : k) (f : k⟦X⟧) : k := ∑ j ∈ range n, coeff j f * s ^ j

theorem ev_add : ev n s (f + g) = ev n s f + ev n s g := by simp [ev, add_mul, sum_add_distrib]
theorem ev_one : ev (n + 1) s 1 = 1 := by simp [ev, PowerSeries.coeff_one]
theorem smul_ev (g : 𝔖) : g • ev n s f = ev n (g • s) (g • f) := by simp [ev, smul_sum, smul_pow']

theorem ev_mul (z : s ^ n = 0) (a : s ⫫ g) : ev n s (f * g) = ev n s f * ev n s g := by
  trans ∑ j ∈ range n, ∑ i ∈ range (j + 1), coeff i f * coeff (j - i) g * s ^ (i + (j - i))
  · refine sum_congr rfl fun j _ => ?_
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_mul]
    exact sum_congr rfl fun i m => by rw [Nat.add_sub_cancel' (mem_range_succ_iff.1 m)]
  rw [sum_range_diag_flip n fun i j => coeff i f * coeff j g * s ^ (i + j), ev, ev, sum_mul_sum]
  refine sum_congr rfl fun i _ => (sum_subset (range_mono (n.sub_le i)) fun j _ m => ?_).trans (sum_congr rfl fun j _ => ?_)
  · rw [pow_eq_zero_of_le (by grind) z, mul_zero]
  · rw [pow_add]; exact (Apart.comm (by apart)).mul_mul_mul_comm ..

theorem Shift.coeff_eq (h : Shift n s u) (a : u ⫫ f) (b : u ⫫ g) (e : ev n s f = ev n s g) {j} (l : j < n) : coeff j f = coeff j g := by
  have {f} (a : u ⫫ f) (i) : u i j * ev n s f * u 0 i = coeff j f * u i i := by
    have c m : Commute (u i j) (coeff m f) := (Series.coeff_apart₁ ((a.apply i).apply j).symm).symm.comm
    simp [ev, mul_sum, sum_mul, mul_assoc, (c _).left_comm, h.pow, h.mul l, l]
  exact h.ext fun i => by rw [← this a, e, this b]

def IsLevel (ρ : Act R k⟦X⟧) (n : ℕ) (s : k) (τ : Act R k) : Prop := s ^ n = 0 ∧ ∀ a, a ⫫ (ρ, s) → a ⫫ τ → τ a = ev n s (ρ a)

omit [HasConst R] in
theorem exists_level {ρ : Act R k⟦X⟧} {δ : Type*} [MulAction 𝔖 δ] {z : δ} (o : s ^ n = 0) (a : s ⫫ ρ) (p : (ρ, s) ⫫ z) : ∃ τ, IsLevel ρ n s τ ∧ τ ⫫ z :=
  let ⟨τ, a, _, e, _⟩ := Act.exists_of_partial (fun a => ev n s (ρ a)) p
    (fun g e a _ => by simp only [Prod.smul_mk, Prod.mk.injEq, Act.smul_eq_iff] at e; simp [smul_ev, e]) (by simp [ev_add])
    fun _ _ _ _ => by rw [map_mul, ev_mul o (by apart!)]
  ⟨τ, ⟨o, e⟩, a⟩

theorem ev_eq {l} (z : s ^ l = 0) (h : l ≤ n) : ev n s f = ev l s f :=
  (sum_subset (range_mono h) fun j _ m => by rw [pow_eq_zero_of_le (by simpa using m) z, mul_zero]).symm

omit [HasConst R] in
theorem IsLevel.one {ρ : Act R k⟦X⟧} [ρ.Unital] {τ} (h : IsLevel ρ n s τ) : τ 1 = 1 := by
  rw [h.2 1 (by simp) (by simp), ρ.map_one, ← ev_eq h.1 n.le_succ, ev_one]

theorem exists_event_level (ρ : Act R k⟦X⟧) [ρ.Unital] {V} (m : MeasurableSet V) (n) : ∃ (e : k⟦X⟧) (z : Frame),
    ∀ t, t ⫫ z → ∀ l ≤ n + 1, ∀ τ, IsLevel ρ l t τ → ev l t e = τ.event V := by
  obtain ⟨s, u, h, a, b⟩ := exists_shift (k := k) n ρ
  obtain ⟨π, x, -⟩ := exists_level h.nil a apart_unit
  obtain ⟨z, o⟩ := exists_frame (ρ, u)
  refine ⟨.mk fun j => ∑ i ∈ range (n + 1), u i j * π.event V * u 0 i, z, fun t c l le τ' y' => ?_⟩
  obtain ⟨c, d⟩ := apart_prod.1 (o.of_frame c)
  obtain ⟨τ, y, p⟩ := exists_level y'.1 c (b.symm.prod d)
  rw [show τ'.event V = τ.event V from Act.event_comap (φ := .id R) (z := (ρ, t, τ, τ'))
    (fun a _ => (y'.2 a (by apart!) (by apart!)).trans (y.2 a (by apart!) (by apart!)).symm) m, ← ev_eq y.1 le]
  obtain ⟨w, e⟩ : ∃ w, w = ∑ j ∈ range (n + 1), t ^ j * u 0 j := ⟨_, rfl⟩
  have wu j i : w * u j i = t ^ j * u 0 i := by
    rw [e, sum_mul, sum_congr rfl fun l m => by rw [mul_assoc, h.mul (mem_range.1 m)]]
    simp only [mul_ite, mul_zero, sum_ite_eq', ite_eq_left_iff]
    exact fun _ => by rw [pow_eq_zero_of_le (by grind) y.1, zero_mul]
  have ws : SemiconjBy w s t := h.ext fun i => by simp [mul_assoc, h.step, wu, pow_succ']
  have maps {f} (a : t ⫫ f) (b : u ⫫ f) : ev l t f * w = w * ev (n + 1) s f := by
    have c j : Commute w (coeff j f) := Apart.comm <| .symm <| Series.coeff_apart₁ <| .symm <|
      e ▸ sum_apart fun j _ => mul_apart (pow_apart a) ((b.apply 0).apply j)
    rw [← ev_eq y.1 le]; simp [ev, mul_sum, sum_mul, (c _).left_comm, (ws.pow_right _).eq, mul_assoc]
  have maps a (_ : a ⫫ (ρ, s, t, u, π, τ)) : τ a * w = w * π a := by
    rw [x.2 a (by apart!) (by apart!), y.2 a (by apart!) (by apart!), maps (by apart!) (by apart!)]
  have q := (Act.Maps.of _ (by rw [y.one, one_mul]) maps).mul_event m
  have r := τ.event_apart m p
  have ct i j : Commute t (u i j) := ((d.symm.apply i).apply j).symm.comm
  have cp : Commute t (π.event V) := (Act.Maps.of (ρ := π) (τ := π) (ρ, s, t, π) (by rw [x.one, one_mul]) fun a _ => by
    rw [x.2 a (by apart!) (by apart!)]
    exact Commute.sum_left _ _ _ fun j _ => .mul_left (Apart.comm (by apart!)) <| .pow_left (h.ext fun i => by
      rw [mul_assoc, ct, ← mul_assoc, mul_assoc t, h.step, ct]) _).mul_event m
  have this i : ∑ j ∈ range (n + 1), u i j * π.event V * u 0 i * t ^ j = τ.event V * u i i := by
    trans u i 0 * (w * π.event V) * u 0 i
    · simp only [e, mul_sum, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [← (((ct i j).mul_right cp).mul_right (ct 0 i)).pow_left]
      simp only [mul_assoc, ← ((ct i 0).pow_left j).left_comm]
      simp [← mul_assoc (u i 0), h.mul]
    · rw [q, ← mul_assoc, ((r.symm.apply i).apply 0).comm, mul_assoc, wu, mul_assoc]; simp [h.mul]
  simp only [ev, PowerSeries.coeff_mk, sum_mul]
  rw [sum_comm, sum_congr rfl fun i _ => this i, ← mul_sum, h.sum, mul_one]

theorem ext_levels (ρ : Act R k⟦X⟧) (z : γ) {j} (h : ∀ t τ, t ⫫ z → IsLevel ρ (j + 1) t τ → ev (j + 1) t f = ev (j + 1) t g) : coeff j f = coeff j g := by
  obtain ⟨s, u, x, a, b⟩ := exists_shift (k := k) j (z, ρ, f, g)
  obtain ⟨τ, y, -⟩ := exists_level (ρ := ρ) x.nil (by apart!) apart_unit
  exact x.coeff_eq (by apart!) (by apart!) (h s τ (by apart!) y) j.lt_succ_self

theorem exists_event (ρ : Act R k⟦X⟧) [ρ.Unital] {V} (m : MeasurableSet V) : ∃ (e : k⟦X⟧) (z : Frame),
    ∀ t, t ⫫ z → ∀ n τ, IsLevel ρ (n + 1) t τ → ev (n + 1) t e = τ.event V := by
  choose e z h using exists_event_level ρ m
  obtain ⟨w, o⟩ := exists_frame z
  refine ⟨.mk fun j => coeff j (e j), w, fun t a n τ y => .trans (sum_congr rfl fun j l => ?_) (h n t ((o.of_frame a).symm.apply n).symm _ le_rfl τ y)⟩
  rw [PowerSeries.coeff_mk, ext_levels ρ (z j, z n) fun t τ a y =>
    (h j t (by apart!) _ le_rfl τ y).trans (h n t (by apart!) _ (mem_range.1 l) τ y).symm]

end Nil

open Nil in
theorem Line.nonempty_parts (T : Line L) : Nonempty T.Parts := by
  classical
  choose! e z h using fun V => exists_event T.act (V := V)
  refine ⟨fun V => if MeasurableSet V then e V else 0, ?_, @fun V W m n => ?_, @fun V W m n d => ?_, @fun V m => ?_, fun V g o => ?_, fun V a p => ?_⟩
  · rw [ite_eq_left .univ]
    exact PowerSeries.ext fun j => ext_levels T.act (z .univ) fun t τ a y => by rw [h _ .univ t a _ τ y, ev_one, τ.event_univ, y.one]
  · simp only [m, n, m.inter n, ite_true]
    exact PowerSeries.ext fun j => ext_levels T.act (z V, z W, z (V ∩ W), e W) fun t τ a y => by
      rw [ev_mul y.1 (by apart!), h _ m t (by apart!) _ τ y, h _ n t (by apart!) _ τ y, h _ (m.inter n) t (by apart!) _ τ y, τ.event_mul m n]
  · simp only [m, n, m.union n, ite_true]
    exact PowerSeries.ext fun j => ext_levels T.act (z V, z W, z (V ∪ W)) fun t τ a y => by
      rw [ev_add, h _ m t (by apart!) _ τ y, h _ n t (by apart!) _ τ y, h _ (m.union n) t (by apart!) _ τ y, τ.event_add m n d]
  · simpa [m, ev] using h V m 0 (by simp) 0 T.fibre (by simp [IsLevel, ev])
  · split_ifs with m; swap; simp
    refine PowerSeries.ext fun j => ext_levels T.act (z V, g • z V) fun t τ a y => ?_
    have q : g⁻¹ • T.act = T.act := inv_smul_eq_iff.2 o.symm
    have := h V m (g⁻¹ • t) (by simpa using (apart_prod.1 a).2.smul g⁻¹) j (g⁻¹ • τ) ⟨by simp [← smul_pow', y.1], fun b c d => by
      rw [Act.smul_apply, inv_inv, y.2 _ (by simpa [o] using c.smul g) (by simpa using d.smul g), smul_ev, Act.smul_eq_iff.1 o, inv_smul_smul]⟩
    rw [h V m t (by apart!) _ τ y]
    simpa [smul_ev, Act.smul_event m] using congrArg (g • ·) this
  · split_ifs with m; swap; simp
    refine PowerSeries.ext fun j => ext_levels T.act (z V, e V, T.act, a) fun t τ b y => ?_
    rw [ev_mul y.1 (by apart!), ev_mul y.1 (by apart!), h V m t (by apart!) _ τ y]
    refine ((Act.Maps.of (T.act, t, τ, a) (by rw [y.one, one_mul]) fun c _ => ?_).mul_event m).symm
    rw [y.2 c (by apart!) (by apart!), ← ev_mul y.1 (by apart!), ← ev_mul y.1 (by apart!), ← map_mul, ← map_mul, Apart.comm (a := c) (by apart!)]

end QuaternionForms.Global
