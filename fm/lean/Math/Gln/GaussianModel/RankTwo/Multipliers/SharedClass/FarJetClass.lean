import Gln.GaussianModel.RankTwo.Multipliers.SharedClass.Covering
import Gln.GaussianModel.RankTwo.Multipliers.SharedClass.Corank
import Gln.GaussianModel.RankTwo.Multipliers.SharedClass.SlowGrowthUnits
import Gln.GaussianModel.RankTwo.Multipliers.SharedClass.BoundedPower

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X Y Z L R Ξ P : ∀ n, Sys (Ω n)}
  {b : Fin 2 → ℝ} {c u s η δ ε θ τ : ℝ}

theorem Close.upper_le (h : 𝓕.Close c X Y) (i) (u0 : 0 ≤ u) (l : u ≤ τ) (x : 𝓕.lower X i u ≤ 0) (y : 𝓕.lower Y i u ≤ 0) : 𝓕.upper Y i τ ≤ 𝓕.upper X i τ + u * c := by
  have r := h.incl.rational h.over h.rational
  have t := u0.trans l
  linear_combination h.rational.upper_le_sub i t + h.deg_le i u0 + h.incl.tilt_le h.over h.rational.over i t + r.sub_le_upper_add_lower i t + r.lower_anti i u0 l + x + y

theorem length_le_of_vol {h a ξ x : 𝓕.Cl} (nh : Nef h) (na : Nef a) (nξ : Nef ξ) (nx : Nef x) (s0 : 0 < s) (b1 : ∀ i, 1 ≤ b i) (e0 : 0 ≤ η) (e1 : η ≤ 1) (d0 : 0 ≤ δ)
    (small : letI r := 20 * (b 0 + b 1) * η; ((2 * b 0 + 2 * b 1 + 2) * r) ^ 2 + 2 * (2 * b 0 + 2 * b 1 + 1) * r ≤ δ ^ 2 ∧ r ≤ δ)
    (deg : ∀ i, 𝓕.degree i h ≤ (b i + η) * s ∧ 𝓕.degree i a ≤ η * s ∧ 𝓕.degree i ξ ≤ (b i + η) * s ∧ 𝓕.degree i x ≤ (b i + η) * s)
    (vx : (4 * b 0 * b 1 - η) * s ^ 2 ≤ 𝓕.vol (x + ξ)) (vh : (4 * b 0 * b 1 - η) * s ^ 2 ≤ 𝓕.vol ((1 + 6 * η) • h + (6 : ℝ) • a + ξ)) : ‖h - x‖ ≤ 3 * δ * s := by
  have ⟨p, q⟩ := And.intro (b1 0) (b1 1)
  have sum : ∀ i, b i + 1 ≤ b 0 + b 1 := Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩
  have box {ρ : 𝓕.Cl} (n : Nef ρ) (v : (4 * b 0 * b 1 - η) * s ^ 2 ≤ 𝓕.vol (ρ + ξ)) (d : ∀ i, 𝓕.degree i ρ ≤ (b i + (6 * b i + 13) * η) * s) :
      𝓕.HasNearMaximalVolume (fun i => 2 * b i) (20 * (b 0 + b 1) * η) (s⁻¹ • (ρ + ξ)) := by
    refine ⟨(n.add nξ).smul (by positivity), fun i => ?_, ?_⟩
    · rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ s0, map_add]
      linear_combination d i + (deg i).2.2.1 + η * s * (20 * sum i + 14 * b1 i + 20 * zero_le_one' ℝ)
    · rw [vol_smul, Fintype.card_fin, inv_pow, le_inv_mul_iff₀ (by positivity)]
      linear_combination v + η * s ^ 2 * (20 * (p + q) + 39 * zero_le_one' ℝ)
  have near := (box ((nh.smul (by positivity)).add (na.smul (by positivity))) vh fun i => by
    simp only [map_add, map_smul, smul_eq_mul]; linear_combination (1 + 6 * η) * (deg i).1 + 6 * (deg i).2.1 + 6 * η * s * e1).length_le
    (box nx vx fun i => by linear_combination (deg i).2.2.2 + η * s * (6 * b1 i + 18 * zero_le_one' ℝ)) (fun i => by linarith [b1 i]) (by positivity) d0 small.1
  rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg s0.le, inv_mul_le_iff₀ s0] at near
  have rest := ((nh.smul (t := 6 * η) (by positivity)).add (na.smul (t := 6) (by positivity))).length_le
  simp only [map_add, map_smul, smul_eq_mul, dot_rulings] at rest
  refine le_trans (le_of_eq (congrArg _ (by module))) ((norm_sub_le_of_le near rest).trans ?_)
  linear_combination 6 * η * ((deg 0).1 + (deg 1).1) + 6 * ((deg 0).2.1 + (deg 1).2.1) + s * small.2 + η * s * (12 * e1 + 14 * (p + q) + 4 * zero_le_one' ℝ)

variable {Φ : Type*} (l : Filter Φ) (J : Φ → (∀ n, Sys (Ω n)) → ∀ n, Sys (Ω n))

variable (𝓕) in
def Steady (θ τ : ℝ) (b : Fin 2 → ℝ) (X : ∀ n, Sys (Ω n)) : Prop := ∀ ⦃R⦄, 𝓕.Tight θ X R →
  ∀ᶠ T in l, 𝓕.Rational (J T R) ∧ (∀ i, 𝓕.deg (J T R) i ≤ b i) ∧ ‖𝓕.cls (J T R) - 𝓕.cls (J T X)‖ ≤ τ

variable (𝓕) in
def Keeps (ε δ : ℝ) (P : ∀ n, Sys (Ω n)) : Prop := ∀ ⦃X L U : ∀ n, Sys (Ω n)⦄ ⦃Q : ∀ n, (Ω n).Sub Unit⦄, 𝓕.Line X → 𝓕.Line L →
  (∀ᶠ n in 𝓕.𝒰, (U n).IsSub (𝓕.const n) (P n) ∧ (U n).rank = (P n).rank ∧ (U n).size ≤ 2 * (U n).rank) → (∀ᶠ n in 𝓕.𝒰, 𝓕.const n (Q n) ∧ Q n ≠ ⊥) →
    (∀ᶠ n in 𝓕.𝒰, Sys.Inside (𝓕.const n) ε (X n) (U n * sys (Q n) ⊥) (L n)) →
      ∀ᶠ T in l, ∀ᶠ n in 𝓕.𝒰, Sys.Inside (𝓕.const n) δ (J T X n) (U n * sys (Q n) ⊥) (J T L n)

theorem box_of_const {Q : ∀ n, (Ω n).Sub Unit} (h : ∀ᶠ n in 𝓕.𝒰, 𝓕.const n (Q n) ∧ Q n ≠ ⊥) : 𝓕.Box (fun n => sys (Q n) ⊥) 0 := by
  have ⟨r, _, d, _⟩ := (Rational.one (𝓕 := 𝓕)).of_alike (X := fun n => sys (Q n) ⊥) (h.mono fun _ h => Sys.over_const h.1 h.2)
    (h.mono fun n h => by simpa using Sys.alike_mul_const (F := 𝓕.field n) (𝓕.term n).rich .one h.1 h.2)
  exact (r.even_zero (by simp [d])).box (i := 0) (by simp)

variable {l J}

theorem Seed.length_jets_le {q : ℕ} {d : ℝ} (seed : 𝓕.Seed L Ξ P q (20 * (b 0 + b 1) * s) ((4 * b 0 * b 1 - η) * s ^ 2) d ε) (mem : d ∈ Set.Ioc 0 1)
    (mono : ∀ ⦃L R⦄, 𝓕.Line L → 𝓕.Line R → 𝓕.Incl L R → ∀ᶠ T in l, 𝓕.Over (J T L) ∧ 𝓕.Incl (J T L) (J T R))
    (p : 𝓕.Rational P) (keeps : 𝓕.Keeps l J ε (η * d) P) (line : 𝓕.Line L) (ξ : 𝓕.Rational Ξ) (incl : 𝓕.Incl (L ^ (q + 1)) R) (tight : 𝓕.Tight (θ / 2) X R)
    (t0 : 0 < θ) (big : 𝓕.Steady l J θ τ (fun i => (b i + η) * s) X) (little : 𝓕.Steady l J θ τ (fun _ => η * s) L) (s0 : 0 < s) (b1 : ∀ i, 1 ≤ b i)
    (e0 : 0 ≤ η) (e1 : η ≤ 1 / 8) (d0 : 0 ≤ δ)
    (small : letI r := 20 * (b 0 + b 1) * η; ((2 * b 0 + 2 * b 1 + 2) * r) ^ 2 + 2 * (2 * b 0 + 2 * b 1 + 1) * r ≤ δ ^ 2 ∧ r ≤ δ)
    (deg : ∀ i, 𝓕.deg Ξ i ≤ (b i + η) * s ∧ 𝓕.deg X i ≤ (b i + η) * s) (vol : (4 * b 0 * b 1 - η) * s ^ 2 ≤ 𝓕.vol (𝓕.cls X + 𝓕.cls Ξ)) :
    ∀ᶠ T in l, ‖𝓕.cls (J T X) - 𝓕.cls X‖ ≤ τ + 3 * δ * s := by
  obtain ⟨U, sub, enters, robust⟩ := seed
  obtain ⟨T, h, thin⟩ := (Eventually.and enters (eventually_width_le_of_mem .univ (half_pos t0))).exists
  obtain ⟨Q, h⟩ := Filter.skolem.1 h
  obtain ⟨Q', h⟩ := Filter.skolem.1 h
  have c := box_of_const (h.mono fun _ h => h.2.1)
  have hub := (tight.mul (T.box.mul c) (ε := θ / 2) (by simpa using thin)).mono (add_halves θ).le
  have frame := (line.tight.mul T.box (ε := θ / 2) (by simpa using thin)).mono (θ := θ) (by linarith)
  rw [mul_comm L] at frame
  have up : 𝓕.Incl (T.sys * L * L ^ q * fun n => sys (Q' n) ⊥) (R * (T.sys * fun n => sys (Q' n) ⊥)) := by
    convert incl.mul_right (T.box.mul c).even.over using 1; rw [pow_succ']; ac_rfl
  have whole := (frame.right.mul (line.pow q)).mul c.line
  filter_upwards [big hub, little frame, mono whole hub.right up, keeps frame.right whole sub (h.mono fun _ h => h.1) (h.mono fun _ h => h.2.2)]
    with F ⟨r, dr, near⟩ ⟨a, da, _⟩ ⟨o, up⟩ inside
  have u : 𝓕.Over U := (sub.and p.over).mono fun _ h => h.1.1.over h.2 (h.1.2.1 ▸ h.2.pos)
  have le : η * d ≤ η := mul_le_of_le_one_right e0 mem.2
  obtain ⟨Z, z, covers, below⟩ := exists_covers_of_inside a (up.rational o r) (u.mul (box_of_const (h.mono fun _ h => h.1)).even.over)
    (sub.mono fun n h => by
      have := rk_nonneg (Q n)
      simp only [Pi.mul_apply, Sys.size_mul, Sys.rank_mul, Sys.size_sys, Sys.rank_sys, excess_bot₂]; linear_combination rk (Q n) * (h.2.2 + (U n).rank_nonneg))
    inside (mul_nonneg e0 mem.1.le) (by linarith)
  replace below := below.trans (add_le_add (smul_le_smul (a₂ := 1 + 6 * η) (by linarith) (up.cls_le o r) (by have := mem.1; positivity) (Nef.cls _).nonneg) le_rfl)
  simp only [← degree_cls r, ← degree_cls a, ← degree_cls ξ, ← degree_cls tight.left.rational] at dr da deg
  have large := robust Z z (fun i => by
    have sum : ∀ i, b i + 1 ≤ b 0 + b 1 := Fin.forall_fin_two.2 ⟨by linarith [b1 1], by linarith [b1 0]⟩
    have := degree_mono i below
    simp only [map_add, map_smul, smul_eq_mul] at this
    rw [← degree_cls (z.mul ξ), cls_mul z ξ, map_add]
    have := b1 i
    linear_combination ‹𝓕.degree i (𝓕.cls Z) ≤ _› + (1 + 6 * η) * dr i + 6 * da i + (deg i).1 + s * (20 * sum i + (6 * b i + 6 * η + 35 / 4) * e1 + 69 / 4 * b1 i) + 1157 / 32 * s0) <| by
    filter_upwards [covers, h, u] with n c h u
    exact (c.trans (Sys.covers_mul (𝓕.term n).rich u (Sys.over_const (F := ⊤) h.1.1 h.1.2))).mono (by nlinarith [mem.1])
  rw [cls_mul z ξ] at large
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add ((norm_sub_rev ..).trans_le near) (length_le_of_vol (.cls _) (.cls _) (.cls _) (.cls _) s0 b1 e0
    (by linarith) d0 small (fun i => ⟨dr i, da i, deg i⟩) vol (large.le.trans (Nef.vol_mono (.add (.cls _) (.cls _))
      (.add (.add (.smul (by positivity) (.cls _)) (.smul (by positivity) (.cls _))) (.cls _)) (add_le_add below le_rfl)))))

end Maass.Varieties
