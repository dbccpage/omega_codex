import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.MixtureChain
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit
open Finset Matrix Filter Topology
variable {ι : Type} {φ ψ : (Bool → Matrix ι ι ℝ) → ℝ}

variable (ι) in
structure Sample where
  Ω : Type
  [fintype : Fintype Ω]
  w : Ω → ℝ
  N : Ω → Numbers ι
  nonneg (o) : 0 ≤ w o
  total : ∑ o, w o * Fintype.card (N o).Idx = 1
  symm (o a f) : ((N o).M a f).IsSymm
attribute [instance] Sample.fintype

namespace Sample
variable (X : Sample ι)

def sum (u : ∀ o, Fin (X.N o).n → ℝ) : ℝ := ∑ o, X.w o * ∑ i, u o i

def before : ((Bool → Matrix ι ι ℝ) → ℝ) →ₗ[ℝ] ℝ := ∑ o, X.w o • ∑ a, .proj fun f => ((X.N o).M a f).map (↑)

def after : ((Bool → Matrix ι ι ℝ) → ℝ) →ₗ[ℝ] ℝ := ∑ o, X.w o • ∑ i, (X.N o).r i • .proj ((X.N o).g i)

theorem before_apply : X.before φ = ∑ o, X.w o * (X.N o).before φ := by simp [before, Numbers.before]

theorem after_apply : X.after φ = ∑ o, X.w o * (X.N o).after φ := by simp [after, Numbers.after]

theorem sum_r : X.sum (fun o => (X.N o).r) = 1 := by simp only [sum, Numbers.sum_r, X.total]

theorem before_one : X.before 1 = 1 := by simp [before_apply, Numbers.before, X.total]

theorem after_one : X.after 1 = 1 := by simp [after_apply, Numbers.after, Numbers.sum_r, X.total]

theorem before_mono (h : ∀ g, (∀ f, (g f).IsSymm) → φ g ≤ ψ g) : X.before φ ≤ X.before ψ := by
  simp only [before_apply, Numbers.before]
  gcongr with o _ a
  exacts [X.nonneg o, h _ fun f => (X.symm o a f).map _]

theorem after_mono (h : ∀ g, (∀ f, (g f).IsSymm) → φ g ≤ ψ g) : X.after φ ≤ X.after ψ := by
  simp only [after_apply, Numbers.after]
  gcongr with o _ i
  exacts [X.nonneg o, (X.N o).r_nonneg i, h _ ((X.N o).symm i)]

variable [Fintype ι] (𝒮 : Finset (ι → ℤ)) (T : ℝ)

def error : ℝ := ∑ o, X.w o * (X.N o).error 𝒮 T

theorem error_eq : X.error 𝒮 T = X.before (fun g => min (size g ^ 3 / T) (size g ^ 2)) + X.after (fun g => min (size g ^ 3 / T) (size g ^ 2)) +
    T * (1 + ∑ f, ∑ s ∈ 𝒮, X.sum fun o i => (X.N o).e i f s) := by
  have : ∑ f, ∑ s ∈ 𝒮, (X.sum fun o i => (X.N o).e i f s) = X.sum fun o i => ∑ f, ∑ s ∈ 𝒮, (X.N o).e i f s := by
    simp only [sum, ← sum_product' univ 𝒮]
    rw [sum_comm]; exact sum_congr rfl fun _ _ => by rw [← mul_sum, sum_comm]
  rw [this, ← X.total, before_apply, after_apply, sum, ← sum_add_distrib, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by rw [Numbers.error]; ring

theorem error_nonneg {T : ℝ} (p : 0 ≤ T) : 0 ≤ X.error 𝒮 T := sum_nonneg fun o _ => mul_nonneg (X.nonneg o) <| by
  have h (g : Bool → Matrix ι ι ℝ) : 0 ≤ min (size g ^ 3 / T) (size g ^ 2) := by unfold size; positivity
  exact add_nonneg (add_nonneg (sum_nonneg fun _ _ => h _) (sum_nonneg fun i _ => mul_nonneg ((X.N o).r_nonneg i) (h _))) <| mul_nonneg p <|
    add_nonneg (Nat.cast_nonneg _) <| sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => (X.N o).e_nonneg _ _ _

end Sample

variable {X : ℕ → Sample ι} {D : ℕ → ℝ} {β a b : ℝ}

variable (X D) in
def Raises (φ : (Bool → Matrix ι ι ℝ) → ℝ) (a : ℝ) : Prop := Tendsto (fun n => ((X n).after φ - (X n).before φ) / D n ^ 2) atTop (𝓝 a)

theorem Raises.add (h : Raises X D φ a) (k : Raises X D ψ b) : Raises X D (φ + ψ) (a + b) :=
  (Tendsto.add h k).congr fun n => by simp only [map_add]; ring

theorem Raises.smul (h : Raises X D φ a) (c : ℝ) : Raises X D (c • φ) (c * a) :=
  (Tendsto.const_mul c h).congr fun n => by simp only [map_smul, smul_eq_mul]; ring

theorem Raises.congr (h : Raises X D φ a) (e : ∀ g, (∀ f, (g f).IsSymm) → φ g = ψ g) (k : a = b) : Raises X D ψ b :=
  k ▸ Tendsto.congr (fun n => by
    rw [((X n).after_mono fun g s => (e g s).le).antisymm ((X n).after_mono fun g s => (e g s).ge),
      ((X n).before_mono fun g s => (e g s).le).antisymm ((X n).before_mono fun g s => (e g s).ge)]) h

variable [Fintype ι]

def overshoot (f : Bool) (s : ι → ℤ) (L : ℝ) (g : Bool → Matrix ι ι ℝ) : ℝ := max (|entry (g f) s s| - L) 0 ^ 2

variable (X D β) in
structure EnsembleLimitConditions : Prop where
  pos (n) : 0 < D n
  large : Tendsto D atTop atTop
  e (f s) : Tendsto (fun n => (X n).sum (fun o i => ((X n).N o).e i f s) / D n) atTop (𝓝 0)
  tail (f s) {ε : ℝ} : 0 < ε → ∀ᶠ L in atTop, ∀ᶠ n in atTop,
    (X n).before (overshoot f s (L * D n)) + (X n).after (overshoot f s (L * D n)) ≤ ε * D n ^ 2
  form (f f' s t) : Raises X D (fun g => entry (g f) s s * entry (g f') t t) (if f = f' then 0 else β * (s ⬝ᵥ t : ℤ) ^ 2)

theorem entry_polar {g : Matrix ι ι ℝ} (h : g.IsSymm) (s t) : entry g s t = (entry g (s + t) (s + t) - entry g (s - t) (s - t)) / 4 := by
  have a : entry g t s = entry g s t := sum_comm.trans <| sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [h.apply j k]; ring
  have b : entry g (s + t) (s + t) - entry g (s - t) (s - t) = 2 * (entry g s t + entry g t s) := by
    simp only [entry, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp; ring
  linarith

theorem entry_singles [DecidableEq ι] (g : Matrix ι ι ℝ) (j k) : entry g (Pi.single j 1) (Pi.single k 1) = g j k := by simp [entry, Pi.single_apply]

variable (ι) in
theorem exists_le_overshoot : ∃ (c : ℝ) (s : ι × ι → ι → ℤ), 0 ≤ c ∧ ∀ {T L : ℝ}, 0 < T → 0 ≤ L → ∀ g : Bool → Matrix ι ι ℝ, (∀ f, (g f).IsSymm) →
    min (size g ^ 3 / T) (size g ^ 2) ≤ (c * L) ^ 3 / T + c ^ 2 * ∑ p : Bool × ι × ι, overshoot p.1 (s p.2) L g := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : ι × ι → ι → ℤ, ∀ j k, s (j, k) = Pi.single j 1 + Pi.single k 1 := ⟨fun p => Pi.single p.1 1 + Pi.single p.2 1, fun _ _ => rfl⟩
  refine ⟨4 * Fintype.card ι ^ 2, s, by positivity, fun {T L} t l g h => ?_⟩
  have pos : ∀ p ∈ (univ : Finset (Bool × ι × ι)), 0 ≤ overshoot p.1 (s p.2) L g := fun _ _ => by unfold overshoot; positivity
  have S0 := sum_nonneg pos
  have le (p) := single_le_sum pos (mem_univ p)
  generalize ∑ p : Bool × ι × ι, overshoot p.1 (s p.2) L g = S at *
  have a (f j k) : |g f j j + 2 * g f j k + g f k k| ≤ L + √S := by
    have e : entry (g f) (s (j, k)) (s (j, k)) = g f j j + 2 * g f j k + g f k k := by
      simp [entry, hs, Pi.single_apply, add_mul, mul_add, sum_add_distrib, (h f).apply j k]; ring
    have := le (f, j, k)
    simp only [overshoot, e] at this
    linarith [(le_max_left _ _).trans (Real.le_sqrt_of_sq_le this)]
  have b (f j k) : |g f j k| ≤ 2 * max L √S := by
    have x := abs_le.1 (a f j k); have y := abs_le.1 (a f j j); have z := abs_le.1 (a f k k)
    have := le_max_left L √S; have := le_max_right L √S
    exact abs_le.2 ⟨by linarith [x.1, y.1, y.2, z.2], by linarith [x.2, y.1, y.2, z.1]⟩
  have c : size g ≤ 4 * Fintype.card ι ^ 2 * max L √S :=
    (sum_le_sum fun f _ => sum_le_sum fun j _ => sum_le_sum fun k _ => b f j k).trans_eq (by simp; ring)
  have p : 0 ≤ size g := by unfold size; positivity
  obtain k | k := max_choice L √S <;> rw [k] at c
  · exact (min_le_left _ _).trans (le_add_of_le_of_nonneg (by gcongr) (by positivity))
  · exact (min_le_right _ _).trans (le_add_of_nonneg_of_le (by positivity) ((pow_le_pow_left₀ p c 2).trans_eq (by rw [mul_pow, Real.sq_sqrt S0])))

namespace EnsembleLimitConditions
variable (F : EnsembleLimitConditions X D β)
include F

theorem polar (f f' s t s' t') : Raises X D (fun g => entry (g f) s t * entry (g f') s' t')
    (if f = f' then 0 else β / 2 * (s ⬝ᵥ s' * t ⬝ᵥ t' + s ⬝ᵥ t' * t ⬝ᵥ s' : ℤ)) := by
  refine ((((F.form f f' (s + t) (s' + t')).add (F.form f f' (s - t) (s' - t'))).add
    (((F.form f f' (s + t) (s' - t')).add (F.form f f' (s - t) (s' + t'))).smul (-1))).smul (1 / 16)).congr (fun g h => ?_) ?_
  · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; rw [entry_polar (h f) s t, entry_polar (h f') s' t']; ring
  · split_ifs
    · simp
    · simp only [add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]; push_cast; ring

theorem det (q : Pair ι) : Raises X D q.det (if q.f = q.f' then 0 else β * (q.s ⬝ᵥ q.t : ℤ) ^ 2) := by
  by_cases h : q.f = q.f'
  · exact ((F.form q.f q.f' q.s q.t).add ((F.polar q.f q.f q.s q.t q.s q.t).smul (-1))).congr (fun g _ => by simp [Pair.det, h]; ring) (by simp)
  · exact (F.form q.f q.f' q.s q.t).congr (fun g _ => by simp [Pair.det, h]) rfl

theorem bell (e : Bool ↪ ι) : Raises X D (bellForm e) (2 * β) := by
  classical
  have k (c f i j f' i' j') := (F.polar f f' (Pi.single (e i) 1) (Pi.single (e j) 1) (Pi.single (e i') 1) (Pi.single (e j') 1)).smul c
  have a (c i j) := (((k 3 true i j false false false).add (k (-1) true i j false true true)).add (k 4 true i j false true false)).smul c
  have b (f) := ((k (-64) true f f false (!f) (!f)).add (k 7 f true false f true false)).add (k (-7) f f f f (!f) (!f))
  refine (((((a 3 true true).add (a (-1) false false)).add (a 4 true false)).add (b true)).add (b false)).congr (fun g _ => ?_) ?_
  · simp [bellForm, entry_singles]; ring
  · simp; ring

theorem error {ε : ℝ} (p : 0 < ε) : ∀ᶠ x in atTop, ∀ 𝒮 y, ∀ᶠ n in atTop, ∀ T, x * D n ≤ T → T ≤ y * D n → (X n).error 𝒮 T ≤ ε * D n ^ 2 := by
  obtain ⟨c, s, c0, h⟩ := exists_le_overshoot ι
  have p : 0 < ε / 3 := by positivity
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt p (c ^ 2 * Fintype.card (Bool × ι × ι))
  obtain ⟨L, L0, tail⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun q : Bool × ι × ι => F.tail q.1 (s q.2) δ0)).exists
  filter_upwards [eventually_gt_atTop 0, (tendsto_id.const_div_atTop (2 * (c * L) ^ 3)).eventually_lt_const p] with x x0 big 𝒮 y
  have lim := (F.large.inv_tendsto_atTop.add (tendsto_finsetSum univ fun f _ => tendsto_finsetSum 𝒮 fun s _ => F.e f s)).const_mul y
  simp only [sum_const_zero, add_zero, mul_zero, ← sum_div, Pi.inv_apply] at lim
  filter_upwards [eventually_all.2 tail, lim.eventually_lt_const p] with n tail lim T lo hi
  have d := F.pos n
  have T0 : 0 < T := (mul_pos x0 d).trans_le lo
  have le (g) (k) : min (size g ^ 3 / T) (size g ^ 2) ≤
      (((c * (L * D n)) ^ 3 / T) • 1 + c ^ 2 • ∑ q : Bool × ι × ι, overshoot q.1 (s q.2) (L * D n) : (Bool → Matrix ι ι ℝ) → ℝ) g :=
    (h T0 (mul_nonneg L0 d.le) g k).trans_eq (by simp)
  have u := add_le_add ((X n).before_mono le) ((X n).after_mono le)
  change _ ≤ (X n).before (_ + _) + (X n).after (_ + _) at u
  simp only [map_add, map_smul, map_sum, Sample.before_one, Sample.after_one, smul_eq_mul] at u
  have v := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun q _ => tail q) (sq_nonneg c)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at v
  have w : (c * (L * D n)) ^ 3 / T ≤ 2 * (c * L) ^ 3 / x * D n ^ 2 / 2 :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) lo).trans_eq (by field_simp)
  rw [Sample.error_eq]
  have E0 : 0 ≤ ∑ f, ∑ s ∈ 𝒮, (X n).sum fun o i => ((X n).N o).e i f s := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun o _ => mul_nonneg ((X n).nonneg o) (sum_nonneg fun _ _ => Numbers.e_nonneg _ _ _ _)
  generalize (∑ f, ∑ s ∈ 𝒮, (X n).sum fun o i => ((X n).N o).e i f s) = E at *
  have z : T * (1 + E) ≤ y * ((D n)⁻¹ + E / D n) * D n ^ 2 := (mul_le_mul_of_nonneg_right hi (by positivity)).trans_eq (by field_simp)
  have := mul_le_mul_of_nonneg_right (add_le_add (add_le_add small.le big.le) lim.le) (sq_nonneg (D n))
  simp only [id] at this; linarith

end EnsembleLimitConditions
