import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.HermiteInterpolation
import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.Diagonal

noncomputable section
namespace RankTwoForms.Integers.Jensen
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Finset Filter Topology
open GaussianFoundations.Motives (Qbar)

variable {p : RayPrime} {i j : ℕ} {a b : Fld}

theorem abv_sub_le (h : p.abv a ≤ 1) (h' : p.abv b ≤ 1) : p.abv (a - b) ≤ 1 := sub_eq_add_neg a b ▸ (p.isNonarchimedean_abv ..).trans (by simp [*])

theorem logb_max (j : ℕ) (h : p.abv a ≤ 1) (h' : p.abv b ≤ 1) : Real.logb p (max (p.abv (a - b)) ((p : ℝ) ^ j)⁻¹) = -close p j a b := by
  have one : (1 : ℝ) < p := mod_cast p.2.one_lt
  induction j with
  | zero => rw [max_eq_right (by simpa using abv_sub_le h h')]; simp [close]
  | succ j ih =>
    rw [close, sum_range_succ, ← close, neg_add, ← ih]; split <;> rename_i c
    · rw [max_eq_right (cong_iff.1 c), max_eq_right (le_of_lt c)]; simp [Real.logb_pow, one, add_comm]
    · rw [max_eq_left (not_le.1 (cong_iff.not.1 c)).le, max_eq_left (not_lt.1 c)]; simp

theorem exists_root (j : ℕ) (b : Fld) (h : p.abv a ≤ 1) :
    ∃ b', ¬Cong p j a b' ∧ (¬Cong p j a b → b' = b) ∧ (p.abv b ≤ 1 → p.abv b' ≤ 1) ∧ ∀ c, close p j c b' = close p j c b := by
  by_cases c : Cong p j a b; swap; exact ⟨b, c, by simp⟩
  have e : p.abv (p.1 ^ j) = ((p : ℝ) ^ j)⁻¹ := by simp [p.abv_apply]
  have : (1 : ℝ) < p := mod_cast p.2.one_lt
  refine ⟨a - p.1 ^ j, by simp [Cong, e, -map_pow, -AbsoluteValue.map_pow], (absurd c ·), fun _ => abv_sub_le h (e ▸ by bound), fun x => sum_congr rfl fun i m => ?_⟩
  have lt := mem_range.1 m
  have k : Cong p i b (a - p.1 ^ j) := (c.symm.mono lt.le).trans (by rw [Cong, sub_sub_cancel, e]; gcongr)
  exact if_congr ⟨(·.trans k.symm), (·.trans k)⟩ rfl rfl

variable {τ : Scale} {Q Q' : Width τ} {K : Lin} [Tensor K] [ValuedField K] {𝒜 : Acts Q Adm K} {abs : AbsoluteValue Qbar ℝ} {S T : Set Site} {ε v : ℝ}

theorem IsAdic.interpolates [Q.Linear] (h : IsAdic 𝒜 p abs S) (emb : ∀ x, abs (datum.emb x) = p.abv x) {κ : Type} [Finite κ] (pos : 0 < Q.scale) (ε0 : 0 < ε) (fit : v / Q.scale ≤ Nat.card κ) :
    Interpolates p S ε v (ball 0) (𝒜.polys κ (v / Q.scale)) fun a => 𝒜.kernel κ (Nat.card κ) (datum.emb a) (ε / Q.scale) := by
  rintro j a B w U int far ⟨α, s, b, μ, l, c₀, ok, mass, eq⟩ deg
  let b' := Sum.elim b id; let μ' := Sum.elim μ fun _ : Fld => ε; let l' := Sum.elim l fun _ : Fld => j
  replace ok : ∀ k ∈ s.disjSum B, p.abv (b' k) ≤ 1 ∧ 0 ≤ μ' k ∧ l' k ≤ j := by
    rintro (k | k) m; exacts [ok k (by simpa using m), ⟨(far k (by simpa using m)).1, ε0.le, le_rfl⟩]
  choose r off same int' close_eq using fun k => exists_root (l' k) (b' k) int
  have cast : (p : ℝ) ^ (-(j + 1 : ℕ) : ℝ) = ((p : ℝ) ^ (j + 1))⁻¹ := by rw [Real.rpow_neg p.1.cast_nonneg, Real.rpow_natCast]
  obtain ⟨H, lies, le, zero, onto, small⟩ := h.exists_hermite p.2.one_lt (s := s.disjSum B) (b := (datum.emb <| r ·)) (μ := (μ' · / Q.scale)) (a := datum.emb a) (ε := ε / Q.scale)
    (j + 1).cast_nonneg (by positivity) (by rwa [emb]) (fun k m => div_nonneg (ok k m).2.1 pos.le)
    (fun k m => by rw [← map_sub, emb, cast, ← not_le, ← cong_iff]; exact fun c => off k (c.mono (ok k m).2.2))
    (by rw [← sum_div, ← mul_div_assoc, ← add_div]; gcongr; simp [μ']; linarith) fit
  refine ⟨H, lies, le, fun x m => by simpa [same (.inr x) (far x m).2, b'] using zero (.inr x) (by simpa) le_rfl, onto, fun c i => ?_⟩
  rw [twist_ball]; refine small _ _ (by rwa [emb]) ?_
  simp only [div_mul_eq_mul_div, ← mul_div_assoc, ← sum_div, ← sub_div, mul_div_cancel_right₀ _ pos.ne']
  refine lt_of_lt_of_le ?_ (sub_le_sub_right (sum_le_sum (f := fun k => μ' k * (close p (l' k) c (b' k) - close p (l' k) a (b' k))) fun k m => ?_) _)
  · simp [μ', l', b', eq, mul_sub, ← mul_sum]; nlinarith [j.cast_nonneg (α := ℝ)]
  obtain ⟨i', μ0, le⟩ := ok k m
  simp only [← map_sub, emb, cast, logb_max _ i (int' k i'), logb_max _ int (int' k i'), ← close_eq, neg_sub_neg]
  have sub : range (l' k) ⊆ range (j + 1) := by grind
  gcongr
  · exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity
  · exact (sum_subset sub fun i _ n => ite_eq_right fun c : Cong p i a (r k) => off k (c.mono (by simpa using n))).ge

theorem Interpolates.mul {C X V} (h : Interpolates (K := K) p S ε v (ball 0) X V) (on : ∀ a, On S (V a)) (off : Lies Sᶜ C) (lies : Lies T (C : K.Mod Unit))
    (le : S ⊆ T) : Interpolates p T ε v C X V := fun j a B w U i far u deg => by
  obtain ⟨H, l, x, zero, one, small⟩ := h j a B w U i far u deg
  have inside {X} (h : H ≤ sub X) : C * H ≤ sub X := (smul_le_span C H).trans (sub_le_sub_iff_le.2 (span_le_iff.2 h))
  have mul {Y Y' : K.Mod Unit} {a} (l : Lies S Y) (l' : Lies S Y') (h : Y ≤ Y' ⊔ sub (V a)) : C * Y ≤ C * Y' ⊔ sub (V a) :=
    have := on a
    (mul_le_mul_of_apart le_rfl h).trans (le_of_eq_of_le mul_sup_eq (sup_le_sup_left (by simp) _))
  exact ⟨C * H, by sites, inside x, fun b m => inside (zero b m), by simpa using mul (by simp) l one, fun c i => by simpa using mul l (by simp) (small c i)⟩

theorem Paired.absorbs [Q.Linear] [Q'.Linear] {ℬ : Acts Q' Adm K} (h : Paired 𝒜 ℬ) {θ} (pos : 0 < Q.scale) (pos' : 0 < Q'.scale) (ε0 : 0 ≤ ε)
    (θ0 : θ ∈ Set.Icc 0 1) (fit : v < Q.scale) (off : ∀ w, On Sᶜ (ℬ.polys Unit w)) :
    Absorbs S ε v (fun w => 𝒜.polys Unit (w / Q.scale)) (fun a => 𝒜.kernel Unit 1 (datum.emb a) (ε / Q.scale)) Q'.scale fun a => ℬ.kernel Unit 1 (datum.emb a) θ := by
  have ratio {Q : Width τ} [Q.Linear] (pos : 0 < Q.scale) {n t} (h : (Width.N τ).Ratio n t) : Q.Ratio n (t / Q.scale) :=
    (h.div Q.ratio_scale pos.ne').congr fun i => div_div_div_cancel_right₀ (Nat.cast_pos.2 (τ.N_pos i)).ne' ..
  refine ⟨ℬ.polys Unit (θ + ε / Q'.scale), off _, fun a => ?_, fun w s w0 le => ?_⟩
  · rw [ℬ.rk_kernel (by simp) θ0.1 θ0.2 (by simp), ℬ.rk_polys_eq_min (add_nonneg θ0.1 (by positivity))]; simp
  simpa only [add_div] using h.polys_le (w := w / Q.scale) (ε := ε / Q.scale) (ratio pos Q'.ratio_scale) (by positivity)
    (by rw [← add_div, div_lt_one pos]; linarith) (by positivity) θ0.1
    (ratio pos' (t := ε) (by simpa only [div_mul_cancel₀ _ pos.ne'] using Q.ratio_N (Q.ratio_len (div_nonneg ε0 pos.le)))) s datum.emb

end RankTwoForms.Integers.Jensen
