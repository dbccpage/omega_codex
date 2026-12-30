import Gln.GaussianModel.Foundations.Motives.PolynomialValues.CountingPolynomials

noncomputable section
namespace GaussianFoundations.Motives.Values
open Filter Topology MeasureTheory Places Set Sheaf Lin.Sub

theorem telescope {f : ℝ → ℝ} {l b η c : ℝ} (p : 0 < η) (q : 0 ≤ c) (h : ∀ x ∈ Icc l b, ∀ y ∈ Icc l b, x ≤ y → y - x ≤ η → f x - f y ≤ c)
    {x y} (hx : x ∈ Icc l b) (hy : y ∈ Icc l b) (le : x ≤ y) : f x - f y ≤ c * ((b - l) / η + 1) := by
  have k (n : ℕ) : ∀ y ∈ Icc x b, y - x ≤ n * η → f x - f y ≤ c * n := by
    induction n with
    | zero => exact fun y m e => by simp [show y = x by push_cast at e; linarith [m.1]]
    | succ n ih =>
      intro y m e
      have m' : max x (y - η) ≤ y := max_le m.1 (by linarith)
      have h1 := ih _ ⟨le_max_left .., m'.trans m.2⟩ (by
        rw [sub_le_iff_le_add]; exact max_le (le_add_of_nonneg_left (by positivity)) (by push_cast at e; linarith))
      have h2 := h _ ⟨hx.1.trans (le_max_left ..), m'.trans m.2⟩ y ⟨hx.1.trans m.1, m.2⟩ m' (by linarith [le_max_right x (y - η)])
      push_cast; linarith
  refine (k ⌈(b - l) / η⌉₊ y ⟨le, hy.2⟩ ?_).trans (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (div_nonneg (by linarith [hx.1, hx.2]) p.le)).le q)
  linarith [(div_le_iff₀ p).1 (Nat.le_ceil ((b - l) / η)), hx.1, hy.2]

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {U M : Set Nat.Primes} {ι : Type*} [Fintype ι]
  {K : ι → L.Sub Unit} {S : L.Sub Unit} {Q X : ℝ → L.Sub Unit} {w s R ε δ l b τ τ' : ℝ}

def gauge (J : L.Place → ℝ) (S V : L.Sub Unit) : ℝ := -ht V - lenMod J (sheaf V ⊔ sheaf S)

theorem lenTo_sup_le {K V X : L.Sub Unit} {v a} (bK : Bdl K) (bV : Bdl V) (l : K ≤ V) (p : 0 ≤ a) (h : lenTo (sheaf X ⊔ sheaf K) v a ≤ rk K * a) :
    lenTo (sheaf X ⊔ sheaf V) v a ≤ rk V * a := by
  have := lenTo_sup_sub_le (sheaf_mono bV l) (sheaf X) v a
  rw [lenTo_sheaf bV v p, lenTo_sheaf bK v p, sup_comm, sup_comm (sheaf K)] at this
  linarith

theorem _root_.GaussianFoundations.Motives.Vanishes.liouville {K V X : L.Sub Unit} {J d} (z : Vanishes D U d X K) (j : IsDepth D M J) (dis : Disjoint U M)
    (bV : Bdl V) (l : K ≤ V) :
    ht (X ⊓ V) - ht X + d * exc X V + (rk (X ⊔ V) * (∫ v, J v) - lenMod J (sheaf X ⊔ sheaf V)) ≤ ht V - ht (X ⊔ V) := by
  obtain ⟨I, i, e, a⟩ := z.3
  have h1 := ht_add_le_height (J := fun v => I v + J v) (i.2.add j.2) (sheaf X ⊔ sheaf V)
  rw [Hom.map_sup, sat_sheaf z.1, sat_sheaf bV, height_sheaf_sup z.1 bV, integral_add i.2 j.2, i.lenMod_add j dis] at h1
  have h2 := i.lenMod_le (a.mono fun v => lenTo_sup_le z.2 bV l (i.1 v))
  have h3 := mul_le_mul_of_nonneg_right e (exc_nonneg X V)
  unfold exc at *; linarith

theorem le_gauge {K V X : L.Sub Unit} {J d} (z : Vanishes D U d X K) (j : IsDepth D M J) (dis : Disjoint U M) (bS : Bdl S) (s : X ≤ S)
    (bV : Bdl V) (l : K ≤ V) : ht (X ⊓ V) - ht X + d * exc X V ≤ gauge J S (X ⊔ V) - gauge J S V := by
  have b := Bdl.sup z.1 bV
  have := lenMod_sup_sub_le j.2 (sup_le (sheaf_mono b le_sup_left) (sheaf_mono b le_sup_right)) (sheaf S)
  rw [lenMod_sheaf j.ae_nonneg b, sup_right_comm, sup_eq_right.2 (sheaf_mono bS s), sup_comm (sheaf S)] at this
  unfold gauge; linarith [z.liouville j dis bV l]

variable (D U K S Q X w s R ε l b) in
structure Ladder : Prop where
  jets : Jets K (w * s) R ε
  pos : 0 < w
  wide : b - l ≤ w
  antitone : AntitoneOn Q (Icc l b)
  ht_le : ∀ τ ∈ Icc l b, ht (Q τ) ≤ ε * (w * s * R)
  le_rk : ∀ τ ∈ Icc l b, b - τ ≤ w * rk (Q τ)
  deep : ∀ τ ∈ Icc l b, ∀ g, Vanishes D U ((w - b + τ - ε * w) * s) (Q τ) (K g)
  le : ∀ τ ∈ Icc l b, X τ ≤ S ⊓ Q τ
  trimmed : ∀ τ ∈ Icc l b, Trimmed (ε * (w * s * R)) (X τ)
  rk_le : ∀ τ ∈ Icc l b, rk (S ⊓ Q τ) ≤ rk (X τ) + ε

namespace Ladder
variable (h : Ladder D U K S Q X w s R ε l b)
include h

theorem scale_pos : 0 < s := pos_of_mul_pos_right h.jets.slope_pos h.pos.le

theorem vanishes (m : τ ∈ Icc l b) (g) : Vanishes D U ((w - b + τ - ε * w) * s) (X τ) (K g) :=
  (h.deep τ m g).of_le (h.trimmed τ m).1 ((h.le τ m).trans inf_le_right)

theorem rk_sup_le (m : τ ∈ Icc l b) (m' : τ' ∈ Icc l b) (le : τ ≤ τ') :
    w * rk (X τ ⊔ Q τ') ≤ b - τ' + (τ' - τ) * ((∑ g, exc (X τ) (K g)) / R) + 5 * ε * w := by
  have ⟨hs, hR, hw, he⟩ := And.intro h.scale_pos (And.intro h.jets.rank_pos (And.intro h.pos h.jets.error_pos))
  have k := h.jets.count_sup (h.vanishes m) (h.deep τ' m') (h.deep τ m) ((h.le τ m).trans inf_le_right) (h.antitone m m' le) (by gcongr)
    (by nlinarith [m'.2])
  rw [← div_mul_cancel₀ (∑ g, _) hR.ne'] at k
  refine le_of_mul_le_mul_left ?_ (mul_pos hs hR)
  linarith [h.ht_le τ' m', (h.trimmed τ m).ht_le (by positivity)]

theorem increment (m : τ ∈ Icc l b) (m' : τ' ∈ Icc l b) (le : τ ≤ τ') :
    w * rk (X τ) - w * rk (X τ') ≤ (τ' - τ) * ((∑ g, exc (X τ) (K g)) / R) + 6 * ε * w := by
  have k : rk (X τ) + rk (Q τ') ≤ rk (X τ ⊔ Q τ') + rk (X τ') + ε := by
    linarith [rk_sup_add_inf (X τ) (Q τ'), rk_mono (inf_le_inf_right (Q τ') ((h.le τ m).trans inf_le_left)), h.rk_le τ' m']
  linarith [mul_le_mul_of_nonneg_left k h.pos.le, h.rk_sup_le m m' le, h.le_rk τ' m']

theorem rk_last (le : l ≤ b) : w * rk (X b) ≤ 5 * ε * w := by
  linarith [h.rk_sup_le ⟨le, le_rfl⟩ ⟨le, le_rfl⟩ le_rfl, mul_le_mul_of_nonneg_left (rk_mono (le_sup_left (a := X b) (b := Q b))) h.pos.le]

theorem le_rk' (m : τ ∈ Icc l b) : b - τ - w * (1 - rk S) - ε * w ≤ w * rk (X τ) := by
  have k : rk S + rk (Q τ) ≤ 1 + rk (X τ) + ε := by linarith [rk_sup_add_inf S (Q τ), rk_le_one (S ⊔ Q τ), h.rk_le τ m]
  linarith [mul_le_mul_of_nonneg_left k h.pos.le, h.le_rk τ m]

theorem drop (k : ℝ → ℝ) {c : ℝ} (p : 0 < δ) (q : 0 ≤ c)
    (H : ∀ τ ∈ Icc l b, ∀ τ' ∈ Icc l b, τ ≤ τ' → τ' - τ ≤ δ * w → (τ' - τ) * ((∑ g, exc (X τ) (K g)) / R) ≤ k τ - k τ' + c * w)
    (m : τ ∈ Icc l b) (m' : τ' ∈ Icc l b) (le : τ ≤ τ') : w * rk (X τ) - w * rk (X τ') ≤ k τ - k τ' + (c + 6 * ε) * (δ⁻¹ + 1) * w := by
  have ⟨hw, he⟩ := And.intro h.pos h.jets.error_pos
  have t := telescope (f := fun τ => w * rk (X τ) - k τ) (c := (c + 6 * ε) * w) (mul_pos p hw) (by positivity)
    (fun x m y m' le e => by linarith [h.increment m m' le, H x m y m' le e]) m m' le
  have : (b - l) / (δ * w) ≤ δ⁻¹ := by rw [div_le_iff₀ (mul_pos p hw), inv_mul_cancel_left₀ p.ne']; exact h.wide
  grw [this] at t; linarith

theorem optimal {m ρ : ℝ} {Y : L.Sub Unit} (bS : Bdl S) (dis : Disjoint U M) (hm : m ∈ Icc 0 (b - l))
    (red : ∀ g, Reduces D M (m * s) (1 - ρ * (1 - rk (K g))) (sheaf S ⊔ sheaf (K g))) (loss : w * (1 - rk S) ≤ m * ρ + ε * w)
    (hδ : δ ∈ Ioc 0 1) (e : ε ≤ δ ^ 2) (t : τ ∈ Icc l b) (sY : Y ≤ S) (z : ∀ g, Vanishes D U ((w - b + τ - ε * w) * s) Y (K g))
    (hY : ht Y ≤ ε * (w * s * R)) : rk Y ≤ rk (X τ) + 20 * δ := by
  have ⟨hs, hR, hw, he⟩ := And.intro h.scale_pos (And.intro h.jets.rank_pos (And.intro h.pos h.jets.error_pos))
  have ⟨δ0, δ1⟩ := hδ
  have sR := mul_pos hs hR
  choose J j eJ a using fun g => (red g).exact (mul_nonneg hm.1 hs.le)
  let T := {V : ι → L.Sub Unit // ∀ g, Bdl (V g) ∧ K g ≤ V g}
  have : Nonempty T := ⟨⟨K, fun g => ⟨h.jets.bdl g, le_rfl⟩⟩⟩
  let F (t : ℝ) (V : T) := ∑ g, (gauge (J g) S (V.1 g) - gauge (J g) S (K g) - (w - b + t - (2 * ε + δ) * w) * s * (rk (V.1 g) - rk (K g)))
  have up {t} (lt : l ≤ t) V : F t V ≤ (b - l - m * ρ + (3 * ε + δ) * w) * (s * R) := by
    have : F t V ≤ ∑ g, (ht (K g) - (m * ρ + (w - b + l - (2 * ε + δ) * w)) * s * (1 - rk (K g))) := Finset.sum_le_sum fun g _ => by
      have h1 := (j g).lenMod_le (a g)
      have h2 := lenMod_mono (j g).2 (le_sup_left (a := sheaf (V.1 g)) (b := sheaf S))
      rw [lenMod_sheaf (j g).ae_nonneg (V.2 g).1] at h2
      rw [eJ] at h1 h2
      have h3 := h.jets.slopes g (V.2 g).1 (V.2 g).2
      have h4 := mul_nonneg (mul_nonneg (sub_nonneg.2 lt) hs.le) (sub_nonneg.2 (rk_mono (V.2 g).2))
      have h5 := mul_nonneg (mul_nonneg (add_nonneg (sub_nonneg.2 hm.2) (by positivity : 0 ≤ (ε + δ) * w)) hs.le) (sub_nonneg.2 (rk_le_one (V.1 g)))
      rw [gauge, gauge, sup_comm (sheaf (K g))]; linarith
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h.jets.sum_eq] at this
    linarith [h.jets.ht_le]
  have le {t} (lt : l ≤ t) V : F t V ≤ ⨆ V, F t V := le_ciSup ⟨_, forall_mem_range.2 (up lt)⟩ V
  have d := h.drop (fun t => (⨆ V, F t V) / (s * R)) δ0 le_rfl (fun x mx y _ xy near => by
    rw [zero_mul, add_zero, ← sub_div, le_div_iff₀ sR, le_sub_comm]
    refine ciSup_le fun V => le_sub_iff_add_le.2 (le_trans ?_
      (le mx.1 ⟨(X x ⊔ V.1 ·), fun g => ⟨Bdl.sup (h.trimmed x mx).1 (V.2 g).1, le_sup_of_le_right (V.2 g).2⟩⟩))
    rw [show (y - x) * ((∑ g, exc (X x) (K g)) / R) * (s * R) = (y - x) * s * ∑ g, exc (X x) (K g) by field_simp, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    have h1 := le_gauge (h.vanishes mx g) (j g) dis bS ((h.le x mx).trans inf_le_left) (V.2 g).1 (V.2 g).2
    have h2 := ((h.trimmed x mx).mono (H' := ε * (w * s * 1)) (by gcongr; exact h.jets.rank_le.trans h.jets.le_one)).ht_sub_ht_inf_le_mul_exc (V.2 g).1
    have h3 := mul_nonneg (mul_nonneg (sub_nonneg.2 near) hs.le) (exc_nonneg (X x) (V.1 g))
    have h4 := mul_le_mul_of_nonneg_left (rk_mono (sup_le_sup_left (V.2 g).2 (X x))) (mul_nonneg (sub_nonneg.2 xy) hs.le)
    unfold exc at *; linarith) ⟨le_rfl, t.1.trans t.2⟩ t t.1
  have c1 : w * rk Y - 2 * ε * w ≤ (⨆ V, F τ V) / (s * R) := by
    obtain ⟨V, v, c⟩ := h.jets.count (z h.jets.nonempty.some).1
    have : ∑ g, (ht (V g ⊓ K g) - ht (V g)) ≤ _ := le_trans (Finset.sum_le_sum fun g _ => by
      have h1 := le_gauge ((z g).of_le (v g).1 (v g).2) (j g) dis bS ((v g).2.trans sY) (h.jets.bdl g) le_rfl
      have h2 := mul_nonneg (by positivity : 0 ≤ (ε + δ) * w * s) (exc_nonneg (V g) (K g))
      unfold exc at *; dsimp only; linarith) (le t.1 ⟨fun g => V g ⊔ K g, fun g => ⟨Bdl.sup (v g).1 (h.jets.bdl g), le_sup_right⟩⟩)
    rw [le_div_iff₀ sR]; linarith
  have c2 := (div_le_iff₀ sR).2 (ciSup_le (up le_rfl))
  have c3 : (0 + 6 * ε) * (δ⁻¹ + 1) + 7 * ε + δ ≤ 20 * δ := by grw [e]; field_simp; linarith [pow_le_pow_of_le_one δ0.le δ1 (Nat.le_succ 2)]
  refine le_of_mul_le_mul_left ?_ hw
  linarith [h.le_rk' ⟨le_rfl, t.1.trans t.2⟩, mul_le_mul_of_nonneg_left c3 hw.le]

end Ladder
end GaussianFoundations.Motives.Values
