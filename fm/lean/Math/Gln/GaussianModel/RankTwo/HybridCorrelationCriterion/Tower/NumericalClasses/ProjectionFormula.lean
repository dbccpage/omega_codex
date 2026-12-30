import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.NumericalClasses.Basic
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.ProjectionFormula

noncomputable section
namespace RankTwoForms.Hybrid.NS
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Cycles Filter Topology
open Cyc (Moving)
open scoped Nat
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type} [Fintype ι] [Nonempty ι] {𝓕 : Varieties (fun _ : ℕ => Ω) ι} {s : Finset ι} {m l : ℕ}
  {Y Y' Z Z' : NS 𝓕}

theorem Nef.vol_le (z : Z.Nef) : Z.vol ≤ ∏ i, degree i Z := by
  obtain ⟨a, p, t⟩ := z.exists_tendsto
  exact le_of_tendsto_of_tendsto' (tendsto_vol (.of_forall fun m => nef_mk (p m)) t)
    (tendsto_finsetProd _ fun i _ => ((continuous_degree i).tendsto _).comp t) fun m => by simpa using (p m).vol_le

theorem ruzsa (y : Y.Nef) (y' : Y'.Nef) (z : Z.Nef) : (Y + Y').vol * Z.vol ≤ (Z + Y).vol * (Z + Y').vol := by
  obtain ⟨⟨a, p, s⟩, ⟨b, q, t⟩, c, r, v⟩ := And.intro y.exists_tendsto (And.intro y'.exists_tendsto z.exists_tendsto)
  have ⟨p', q', r'⟩ := And.intro (nef_mk <| p ·) (And.intro (nef_mk <| q ·) (nef_mk <| r ·))
  refine le_of_tendsto_of_tendsto' ((tendsto_vol (.of_forall fun m => (p' m).add (q' m)) (s.add t)).mul (tendsto_vol (.of_forall r') v))
    ((tendsto_vol (.of_forall fun m => (r' m).add (p' m)) (v.add s)).mul (tendsto_vol (.of_forall fun m => (r' m).add (q' m)) (v.add t))) fun m => ?_
  simpa only [← map_add, vol_mk] using vol_ruzsa (p m) (q m) (r m)

theorem vol_add (Z Y : NS 𝓕) : (Z + Y).vol =
    ∑ m ∈ .range (Fintype.card ι + 1), Cyc.deg 𝓕 (Z ^ m * Y ^ (Fintype.card ι - m)) / (m ! * (Fintype.card ι - m)!) := by
  obtain ⟨⟨Z, rfl⟩, Y, rfl⟩ := And.intro (mk_surjective Z) (mk_surjective Y)
  simp only [← map_add, vol_mk, Varieties.vol_add, coe_mk, ← map_pow, ← map_mul, Cyc.deg_mk]

theorem deg_of_ne (h : m + l ≠ Fintype.card ι) (Z Y : NS 𝓕) : Cyc.deg 𝓕 (Z ^ m * Y ^ l) = 0 := by
  obtain ⟨⟨Z, rfl⟩, Y, rfl⟩ := And.intro (mk_surjective Z) (mk_surjective Y)
  simp only [coe_mk, ← map_pow, ← map_mul, Cyc.deg_mk, Split.inter_of_ne h]

theorem rulings_pow (s : Finset ι) : (∑ i ∈ s, ruling 𝓕 i).cyc ^ s.card = (s.card ! : ℝ) • ∏ i ∈ s, (ruling 𝓕 i).cyc := by
  rw [coe_sum, (sum_pow_card s NS.ruling_sq).1, Algebra.smul_def, map_natCast]

structure Along (s : Finset ι) (Z : NS 𝓕) : Prop where
  nef : Z.Nef
  zero : ∀ i ∉ s, degree i Z = 0

namespace Along

theorem add (z : Along s Z) (w : Along s Z') : Along s (Z + Z') := ⟨z.nef.add w.nef, fun i n => by simp [z.zero i n, w.zero i n]⟩

theorem smul {c : ℝ} (z : Along s Z) (p : 0 ≤ c) : Along s (c • Z) := ⟨z.nef.smul p, fun i n => by simp [z.zero i n]⟩

theorem rulings (𝓕 : Varieties (fun _ : ℕ => Ω) ι) (s) : Along s (∑ i ∈ s, ruling 𝓕 i) :=
  ⟨.sum (by simp), fun i n => by rw [← map_sum, degree_mk, (Split.along_rulings 𝓕 s).zero i n]⟩

theorem deg_of_lt (z : Along s Z) (y : Y.Nef) (h : s.card < m) : Cyc.deg 𝓕 (Z ^ m * Y ^ l) = 0 := by
  classical
  obtain e | e := ne_or_eq (m + l) (Fintype.card ι)
  · exact deg_of_ne e ..
  obtain ⟨k, c⟩ := Nat.exists_eq_add_of_lt (show l < sᶜ.card by have := s.card_add_card_compl; omega)
  refine le_antisymm (Degree.le_of_small (fun ε => ε ^ (k + 1) * ((Fintype.card ι)! * ((∏ i ∈ s, (degree i Z + ε * degree i Y)) * ∏ i ∈ sᶜ, degree i Y)))
    fun ε p => le_of_mul_le_mul_left ?_ (pow_pos p l)) (((Moving.of z.nef).pow m).mul ((Moving.of y).pow l)).deg_nonneg
  have w := y.smul p.le
  have n := z.nef.add w
  have a := Cyc.deg_pow_mul_mono z.nef n (le_add_of_nonneg_right w.nonneg) m ((Moving.of w).pow l)
  have b := Cyc.deg_pow_mul_mono w n (le_add_of_nonneg_left z.nef.nonneg) l ((Moving.of n).pow m)
  rw [← pow_add, add_comm l, e, mul_comm] at b
  have := (a.trans b).trans ((div_le_iff₀' (by positivity)).1 n.vol_le)
  rw [← s.prod_mul_prod_compl, Finset.prod_congr (s₁ := sᶜ) (g := fun i => ε * degree i Y) rfl fun i n => by simp [z.zero i (by simpa using n)]] at this
  simp [smul_pow, Finset.prod_mul_distrib, c] at this
  linear_combination this

theorem exists_lead [DecidableEq ι] (z : Along s Z) (y : Y.Nef) : ∃ g : ℝ → ℝ, Continuous g ∧
    g 0 = Cyc.deg 𝓕 (Z ^ s.card * Y ^ sᶜ.card) / (s.card ! * sᶜ.card !) ∧ ∀ ε, (Z + ε • Y).vol = ε ^ sᶜ.card * g ε := by
  let a m := Cyc.deg 𝓕 (Z.cyc ^ m * Y.cyc ^ (Fintype.card ι - m)) / (m ! * (Fintype.card ι - m)!)
  have e := s.card_add_card_compl
  refine ⟨fun ε => ∑ m ∈ .range (Fintype.card ι + 1), ε ^ (s.card - m) * a m, by fun_prop, ?_, fun ε => ?_⟩
  · refine (Finset.sum_eq_single_of_mem s.card (by simp; omega) fun m _ n => ?_).trans (by simp [a, Finset.card_compl])
    obtain l | l := n.lt_or_gt
    exacts [by rw [zero_pow (by omega), zero_mul], by simp [a, z.deg_of_lt y l]]
  rw [NS.vol_add, Finset.mul_sum]; congr! 1 with m
  obtain l | l := lt_or_ge s.card m
  · simp [a, smul_pow, z.deg_of_lt y l]
  · rw [← mul_assoc, ← pow_add, show sᶜ.card + (s.card - m) = Fintype.card ι - m by omega]; simp [a, smul_pow, mul_div]

theorem exchange [DecidableEq ι] (z : Along s Z) (z' : Along s Z') (y : Y.Nef) (y' : Y'.Nef) : letI f (Z Y : NS 𝓕) := Cyc.deg 𝓕 (Z ^ s.card * Y ^ sᶜ.card)
    f Z Y * f Z' Y' ≤ f Z Y' * f Z' Y := by
  have lim {f g : ℝ → ℝ} (h : ∀ ε > 0, ε ^ sᶜ.card * f ε ≤ ε ^ sᶜ.card * g ε) (a : Continuous f) (b : Continuous g) : f 0 ≤ g 0 :=
    sub_nonneg.1 (Degree.le_of_small (g - f) (fun ε e => sub_nonneg.2 (le_of_mul_le_mul_left (h ε e) (by positivity))) rfl (b.sub a))
  refine Degree.le_of_small (fun δ => Cyc.deg 𝓕 ((Z.cyc + δ • Z'.cyc) ^ s.card * Y' ^ sᶜ.card) * Cyc.deg 𝓕 (Z' ^ s.card * Y ^ sᶜ.card)) fun δ d => ?_
  have w := z'.smul d.le
  obtain ⟨f, _, f0, ef⟩ := exists_lead z y
  obtain ⟨f', _, f0', ef'⟩ := exists_lead w y'
  obtain ⟨g, _, g0, eg⟩ := exists_lead w y
  obtain ⟨g', _, g0', eg'⟩ := exists_lead (z.add w) y'
  have : f 0 * f' 0 ≤ g' 0 * g 0 := by
    refine lim (f := (f · * f' 0)) (g := (g' 0 * g ·)) (fun ε e => ?_) (by fun_prop) (by fun_prop)
    have := lim (f := ((Z + ε • Y).vol * f' ·)) (g := fun γ => g' γ * (δ • Z' + ε • Y + γ • Y').vol) (fun γ c => by
      have := ruzsa z.nef (y.smul e.le) (w.nef.add (y'.smul c.le))
      rw [ef', add_comm _ Z, ← add_assoc, eg', add_right_comm] at this; linear_combination this) (by fun_prop) (.mul ‹_› (continuous_vol_line ..))
    simp only [zero_smul, add_zero, ef, eg] at this; linear_combination this
  rw [f0, f0', g0, g0', div_mul_div_comm, div_mul_div_comm, div_le_div_iff_of_pos_right (by positivity)] at this
  simp [smul_pow] at this
  exact le_of_mul_le_mul_left (by linear_combination this) (pow_pos d s.card)

theorem _root_.RankTwoForms.Hybrid.Cyc.ext_pow {a b : Cyc 𝓕} (h : ∀ Y : NS 𝓕, Y.Nef → ∀ l : ℕ, Cyc.deg 𝓕 (a * Y ^ l) = Cyc.deg 𝓕 (b * Y ^ l)) : a = b :=
  Cyc.ext <| Cyc.mk_surjective.forall.2 <| pow_induction (fun Y y l => by simpa only [map_pow, coe_mk] using h _ (nef_mk y) l)
    (by simp +contextual [mul_add]) (by simp +contextual)

theorem pow_eq_zero (z : Along s Z) (h : s.card < m) : Z.cyc ^ m = 0 := Cyc.ext_pow fun _ y _ => by simp [z.deg_of_lt y h]

theorem pow_card [DecidableEq ι] (z : Along s Z) :
    Z.cyc ^ s.card = Cyc.deg 𝓕 (Z ^ s.card * ∏ i ∈ sᶜ, (ruling 𝓕 i).cyc) • ∏ i ∈ s, (ruling 𝓕 i).cyc := Cyc.ext_pow fun Y y l => by
  have p := rulings 𝓕 s
  have q := (rulings 𝓕 sᶜ).nef
  rw [smul_mul_assoc, map_smul, smul_eq_mul]
  obtain rfl | n := eq_or_ne l sᶜ.card
  · have := (exchange z p y q).antisymm (exchange z p q y)
    simp only [rulings_pow, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, Finset.prod_mul_prod_compl, deg_prod_ruling] at this
    exact mul_left_cancel₀ (a := (s.card ! * sᶜ.card ! : ℝ)) (by positivity) (by linear_combination this)
  · have n : s.card + l ≠ Fintype.card ι := by have := s.card_add_card_compl; omega
    have := deg_of_ne n (∑ i ∈ s, ruling 𝓕 i) Y
    rw [rulings_pow, smul_mul_assoc, map_smul] at this
    rw [deg_of_ne n, (mul_eq_zero.1 this).resolve_left (by positivity), mul_zero]

end Along
end RankTwoForms.Hybrid.NS
