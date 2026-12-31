import Gln.GaussianModel.QuaternionForms.Completion.Basic
import Gln.GaussianModel.QuaternionForms.Completion.Twist.ChangeOfVariable

noncomputable section
namespace QuaternionForms.Twist
open GaussianFoundations.Laurent Set Function Global Translations PowerSeries
open GaussianFoundations (Flow)
variable {L : Type} [CField L] {Z : Flow} {α : Translations L Z} {o : α.Place} (A : o.Germ) {a b : Entire L} {r s : ℝ}
  {τ : Act (Entire L) (Const A.F)⟦X⟧}

theorem rks_zero (a : Entire L) : rks 0 (A.ι a) = ‖o.z a‖ := by
  rw [← add_sub_cancel (A.ι (o.z a)) (A.ι a), rks_add_of_rks_eq_zero (A.value (by simp))]
  exact A.base.rks_field _ le_rfl

theorem exists_fraction {x : L} (h : 0 ≤ v (A.ι x)) : ∃ a q : Entire L, Within 0 0 (A.ι q) ∧ x * q = a := by
  obtain ⟨q, m, u, n⟩ := o.z.exists_fraction (A.finite.1 h)
  exact ⟨.mk _ n, .mk q m, within_iff_rks.2 ⟨(A.y _).v_nonneg, (rks_zero A _).trans (isUnit_iff_rank.1 u)⟩, rfl⟩

theorem exists_approx (x : 𝒪 A.F) (s : ℝ) : ∃ a, 0 ≤ v (A.ι a) ∧ s ≤ v (x - A.ι a) := by
  obtain ⟨a, h⟩ := A.dense x (max s 0)
  exact ⟨a, by simpa using le_v_sub x.v_nonneg (le_v_of_le h (le_max_right ..)), le_v_of_le h (le_max_left ..)⟩

theorem exists_entire {x : 𝒪 A.F} (w : Within r s (x : A.F)) : ∃ a u, IsUnit u ∧ A.y a = x * u := by
  obtain ⟨y, i, near⟩ := exists_approx A x (s + 1)
  obtain ⟨a, q, u, e⟩ := exists_fraction A i
  obtain ⟨x', inv, -, l⟩ := Valued.Basic.exists_inv w
  have := (within_one_sub (lt_of_lt_of_le (by simp) (le_v_mul_of_le (r := 1) l near (by simp)))).mul u
  rw [add_zero] at this
  exact ⟨a, .mk _ (within_iff_rks.1 this).1, 𝒪.isUnit_iff_within.2 this, 𝒪.ext <|
    show A.ι a = x * (_ * _) by simp [← e, ← mul_assoc, mul_one_sub, inv]⟩

structure Seed (τ : Act (Entire L) (Const A.F)⟦X⟧) : Prop where
  const {q} : q ⫫ τ → τ ((entire L).ofConst q) = C (A.const q) * τ 1
  seriesRank_eq_length {a : Entire L} {s} : Within 0 s (A.ι a) → SRk ⊤ (img (τ.pad a)) = len (A.ι a)

variable {A}

def padHom (τ : Act (Entire L) (Const A.F)⟦X⟧) : Entire L →* (Const A.F)⟦X⟧ := ⟨⟨τ.pad, Act.pad_one⟩, fun _ _ => Act.pad_mul⟩

theorem pad_pow (n : ℕ) : τ.pad (a ^ n) = τ.pad a ^ n := map_pow (padHom τ) ..

namespace Seed

theorem of_fresh {γ : Type*} [MulAction 𝔖 γ] [Nominal γ] (z : γ) (c : ∀ q, q ⫫ z → τ ((entire L).ofConst q) = C (A.const q) * τ 1)
    (h : ∀ (a : Entire L) s, a ⫫ z → Within 0 s (A.ι a) → SRk ⊤ (img (τ.pad a)) = len (A.ι a)) : Seed A τ where
  const {q} p := by
    obtain ⟨g, f, p⟩ := p.exists_away z
    refine smul_left_cancel g ?_
    simpa [← Act.smul_eq_iff.1 f] using c _ p
  seriesRank_eq_length {a s} w := by
    obtain ⟨g, -, p⟩ := (apart_unit (z := a)).exists_away z
    exact (seriesRank_map_smul (padHom τ) g a).symm.trans ((h _ s p (by simpa using w.smul g)).trans (by simp))

variable (h : Seed A τ)
include h

theorem isUnit (w : Within 0 0 (A.ι a)) : IsUnit (τ.pad a) := isUnit_of_seriesRank_eq_zero ((h.seriesRank_eq_length w).trans (by simpa using w.len_le))

theorem dvd (w : Within r s (A.ι a)) (l : s ≤ v (A.ι b)) : τ.pad a ∣ τ.pad b := by
  have u : IsUnit (a : L) := isUnit_iff_rank.2 ((A.ι.rank_map _).symm.trans (isUnit_iff_rank.1 (rks_eq_one_iff.1 (w.rks_eq_one le_rfl)).1))
  obtain ⟨x, e⟩ := u.dvd (a := (b : L))
  obtain ⟨y, i, d⟩ := w.divides l
  obtain rfl : A.ι x = y := (u.map A.ι).mul_left_cancel (by rw [← d, e, map_mul])
  obtain ⟨c, q, w, f⟩ := exists_fraction A i
  exact (h.isUnit w).dvd_mul_right.1 ⟨τ.pad c, by simp only [← Act.pad_mul]; congr 1; ext; simp [e, ← f, mul_assoc]⟩

theorem exists_cofinal : ∃ ρ, Seed A ρ ∧ ρ.Unital ∧ ∃ ξ : Entire L, ξ ⫫ ρ ∧ Within (2 / 3) (4 / 3) (A.ι ξ) ∧ X ∣ ρ ξ ^ 2 ∧ ρ ξ ∣ X ^ 2 := by
  obtain ⟨ξ, p, w, one⟩ : ∃ ξ : Entire L, ξ ⫫ τ ∧ Within (2 / 3) (4 / 3) (A.ι ξ) ∧ len (A.ι ξ) = 1 := by
    obtain ⟨x, w, m⟩ := exists_within_mean A.F (show 2 / 3 < 1 by norm_num) (show 1 < 4 / 3 by norm_num)
    have i : 0 ≤ v x := le_v_of_le (r := 0) (within_iff_rks.1 w).1 (by norm_num)
    obtain ⟨a, u, k, e⟩ := exists_entire A (x := .mk x i) w
    replace e : A.ι a = x * u := congrArg 𝒪.val e
    obtain ⟨g, -, p⟩ := (apart_unit (z := a)).exists_away τ
    refine ⟨_, p, by simpa [e] using (w.mul (𝒪.isUnit_iff_within.1 k)).smul g, ?_⟩
    rwa [CSubring.Ty.coe_smul, map_smul, len_smul, e, len_mul i u.v_nonneg, 𝒪.len_eq_zero.2 k, add_zero, ← ENNReal.toReal_eq_one_iff, ← mean_eq_len i]
  have deep (n : ℕ) {s : ℝ} (l : s ≤ n * (2 / 3)) : s ≤ v (A.ι (ξ ^ n : Entire L)) := by simpa using le_v_of_le (within_iff_rks.1 (w.pow n)).1 l
  obtain ⟨E⟩ := nonempty_expansion ((h.seriesRank_eq_length (w.mono (by norm_num) le_rfl)).trans one)
  have pad (a) : E.Φ (τ.pad a * E.ι) = E.Φ (τ a * E.ι) := by
    have (n : ℕ) : τ.pad ξ ^ n * (1 - τ 1) = 1 - τ 1 := by rw [← pad_pow]; simp [-map_pow, Act.pad, mul_sub, add_mul, sub_mul]
    have : E.Φ ((1 - τ 1) * E.ι) = 0 := eq_of_dvd fun n => by rw [← this n, mul_assoc, E.shift_pow]; simp
    simp only [Act.pad.eq_1 τ a, add_mul, map_add, this, add_zero]
  have comm {a} (q : a ⫫ ξ) : Commute (τ.pad a) (τ.pad ξ) := q.comm.map (padHom τ)
  obtain ⟨ρ, -, unit, e, -⟩ := Act.exists_of_partial (w := (τ, ξ, E.ι)) (fun a => E.Φ (τ.pad a * E.ι)) apart_unit
    (fun g f a _ => by
      simp only [Prod.smul_mk, Prod.mk.injEq] at f
      have k (a) : τ.pad (g • a) = g • τ.pad a := by rw [← Act.smul_pad, f.1]
      simpa [k, f.2.2] using E.ext (F := fun m => E.Φ (g • m)) (G := fun m => g • E.Φ m) (fun c m => by simp [-map_add, ← k, f.2, E.step, mul_sub]) (τ.pad a * E.ι))
    (by simp [pad, add_mul]) fun a b q _ => by rw [Act.pad_mul, mul_assoc, E.mul (comm (by apart!))]
  have : ρ.Unital := ⟨by simpa [E.base] using unit⟩
  refine ⟨ρ, of_fresh ((τ, ξ, E.ι), ρ) (fun q p => ?_) fun a s p w => ?_, this, ?_⟩
  · rw [e _ (by apart!) (by apart!), pad, h.const (by apart!), mul_assoc, (by apart! : C (A.const q) ⫫ τ 1 * E.ι).comm.eq, E.linear, ← pad]
    simp [E.base]
  · obtain ⟨n, l⟩ := exists_nat_ge (s * (3 / 2))
    rw [Act.pad_eq, e _ (by apart!) (by apart!), E.seriesRank_changeOfVariable (comm (by apart!)) ((h.dvd w (deep n (by linarith))).trans (pad_pow n).dvd), h.seriesRank_eq_length w]
  · obtain ⟨g, -, p⟩ := (apart_unit (z := ξ)).exists_away ((τ, ξ, E.ι), ρ)
    have w' : Within (2 / 3) (4 / 3) (A.ι (g • ξ : Entire L)) := by simpa using w.smul g
    generalize g • ξ = η at p w'
    refine ⟨η, by apart!, w', ?_, ?_⟩
    · obtain ⟨x, d⟩ := h.dvd (b := η ^ 2) w (by simpa using le_v_of_le (r := 4 / 3) (within_iff_rks.1 (w'.pow 2)).1 (by norm_num))
      rw [← act_pow, e _ (by apart!) (by apart!), d, mul_assoc, E.shift]; simp
    · rw [e _ (by apart!) (by apart!)]
      exact E.dvd_pow (comm (by apart!)) ((h.dvd w' (deep 2 (by norm_num))).trans (pad_pow 2).dvd)

theorem exists_extension [τ.Unital] (w : Within r s (A.ι b)) (d : X ∣ τ b) : ∃ ρ : Act (𝒪 A.F) (Const A.F)⟦X⟧,
    (∀ a, ρ (A.y a) = τ a) ∧ ∀ g : 𝔖, g • τ = τ → g • ρ = ρ := by
  have unit {q : Entire L} (w : Within 0 0 (A.ι q)) : IsUnit (τ q) := by simpa using h.isUnit w
  obtain ⟨φ, ext, -⟩ := o.z.exists_ringHom τ.toRingHom fun q u => unit (within_iff_rks.2 ⟨(A.y _).v_nonneg, (rks_zero A _).trans (isUnit_iff_rank.1 u)⟩)
  have frac {x : o.z.finite.Ty} {a q : Entire L} (e : (x : L) * q = a) : φ x * τ q = τ a := by
    change _ * τ.toRingHom q = τ.toRingHom a; rw [← ext, ← ext, ← map_mul]; exact congrArg φ (CSubring.Ty.ext e)
  have small (n : ℕ) (x : o.z.finite.Ty) (l : (n * s : ℝ) ≤ v (A.ι x)) : X ^ n ∣ φ x := by
    obtain ⟨a, q, u, e⟩ := exists_fraction A (A.finite.2 x.mem)
    rw [← (unit u).dvd_mul_right, frac e]
    obtain ⟨c, d⟩ := d
    refine Dvd.dvd.trans ⟨_, (commute_X c).symm.mul_pow n⟩ ?_
    simpa [d, act_pow] using h.dvd (a := b ^ n) (b := a) (by simpa using w.pow n) (by rw [← e, map_mul]; exact l.trans (v_le_mul_right (A.y q).v_nonneg _))
  have pos : 0 ≤ s := by exact_mod_cast (A.y b).v_nonneg.trans w.v_le
  let Near (n : ℕ) (x : 𝒪 A.F) (a : o.z.finite.Ty) := (n * s : ℝ) ≤ v (x - A.ι a)
  have (x : 𝒪 A.F) (n : ℕ) : ∃ a, Near n x a := let ⟨a, i, l⟩ := exists_approx A x (n * s); ⟨.mk a (A.finite.1 i), l⟩
  choose a near using this
  let F (x : 𝒪 A.F) : (Const A.F)⟦X⟧ := .mk fun n => coeff n (φ (a x (n + 1)))
  have spec {n x b} (l : Near n x b) : X ^ n ∣ F x - φ b := X_pow_dvd_iff.2 fun m lt => by
    have := le_v_sub (le_v_of_le l (by gcongr; exact lt)) (near x (m + 1))
    simpa [F] using X_pow_dvd_iff.1 (small (m + 1) (a x (m + 1) - b) (by simpa using this)) m m.lt_succ_self
  have eq {x f} (k : ∀ n, ∃ b, Near n x b ∧ X ^ n ∣ f - φ b) : F x = f := eq_of_dvd fun n => let ⟨_, l, d⟩ := k n; by simpa using (spec l).sub d
  have smul (g : 𝔖) (f : g • τ = τ) (x) : F (g • x) = g • F x := eq fun n => by
    obtain ⟨c, q, u, e⟩ := exists_fraction A (A.finite.2 (a x n).mem)
    have : φ (g • a x n) = g • φ (a x n) := (unit (q := g • q) (by simpa using u.smul g)).mul_right_cancel <| by
      rw [frac (a := g • c) (by simp [← e])]; simp [Act.smul_eq_iff.1 f, ← frac e]
    obtain ⟨y, d⟩ := spec (near x n)
    exact ⟨g • a x n, by simpa [Near, ← smul_sub] using near x n, g • y, by simp [this, ← smul_sub, d]⟩
  refine ⟨.of τ F (fun x y => eq fun n => ⟨a x n + a y n, ?_, ?_⟩) (fun x y => eq fun n => ⟨a x n * a y n, ?_, ?_⟩) smul,
    fun a => eq fun n => ⟨.mk (a : L) (by simp), by simp [Near], by simp [ext]⟩, fun g f => Act.smul_eq_iff.2 (smul g f)⟩
  · simpa [Near, sub_add_sub_comm] using le_v_add (near x n) (near y n)
  · simpa [sub_add_sub_comm] using (spec (near x n)).add (spec (near y n))
  · simpa [Near, mul_sub, sub_mul] using
      le_v_add ((near x n).trans (v_le_mul_right y.v_nonneg _)) ((near y n).trans (v_le_mul_left (A.finite.2 (a x n).mem) _))
  · obtain ⟨c, d⟩ := spec (near y n)
    have : X ^ n ∣ φ (a x n) * (F y - φ (a y n)) := ⟨φ (a x n) * c, by rw [d, (commute_X_pow ..).left_comm]⟩
    simpa [mul_sub, sub_mul] using ((spec (near x n)).mul_right (F y)).add this

theorem nonempty_seriesSpace : Nonempty (SeriesSpace A.F) := by
  obtain ⟨τ, h, _, ξ, p, w, low, high⟩ := h.exists_cofinal
  obtain ⟨ρ, e, fixed⟩ := h.exists_extension (b := ξ ^ 2) (by simpa using w.pow 2) (by rwa [act_pow])
  have : ρ.Unital := ⟨by simpa using e 1⟩
  obtain ⟨f, l⟩ := exists_frame ρ
  obtain ⟨g, k, q⟩ := p.exists_away f
  refine ⟨{ frame := f, act := ρ, lies := l, const := fun {c} p => ?_, rk_eq := fun {x} _ ⟨s, w⟩ => ?_, cofinal := ?_ }⟩
  · refine Act.agrees_of_apart (ρ := ρ.comp (𝒪.ofConst _).toAct) (τ := (Series.constHom Unit _).toAct) τ (fun c p => ?_)
      (by have := (l.of_frame p).symm; apart) (by apart)
    obtain ⟨c, rfl⟩ := A.surjective_const c
    exact (e ((entire L).ofConst c)).trans ((h.const ((NHom.apart_iff (φ := A.const.toNHom) A.const.injective).1 p)).trans (by simp; rfl))
  · obtain ⟨a, u, k, d⟩ := exists_entire A w
    rw [← img_mul_unit (show IsUnit (ρ u) from k.map ρ.toRingHom), ← map_mul, ← Len_top_img, ← img_mul_unit (a := x) k, ← d, e, Len_top_img, ← τ.pad_eq]
    exact h.seriesRank_eq_length (s := s) (by simpa [← A.coe_y, d] using w.mul (𝒪.isUnit_iff_within.1 k))
  · refine ⟨A.y (g • ξ), 2 / 3, 4 / 3, 2, NHom.apart _ q, by norm_num, by simpa using w.smul g, ?_⟩
    simpa [-map_smul, e, Act.smul_eq_iff.1 k] using
      And.intro (map_dvd (MulSemiringAction.toRingHom 𝔖 _ g) low) (map_dvd (MulSemiringAction.toRingHom 𝔖 _ g) high)

end Seed
end QuaternionForms.Twist
