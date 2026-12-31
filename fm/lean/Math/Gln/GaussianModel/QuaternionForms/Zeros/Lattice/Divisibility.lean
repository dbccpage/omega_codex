import Gln.GaussianModel.QuaternionForms.Zeros.Defs
import Gln.GaussianModel.QuaternionForms.Zeros.Lattice.IndependentFactors
import Gln.GaussianModel.QuaternionForms.Spectral.Main
import Gln.GaussianModel.QuaternionForms.ValuedField.Main
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Theorems

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function MvPowerSeries Resultant

variable {E B B' R R' ι ι' : Type} [VField E] [NRing B] [NRing B'] [NRing R] [NRing R'] [Fintype ι] [Fintype ι']

namespace Resultant
variable {f g h k : MvPowerSeries ι (𝒪 E)} {n : ℕ}

def Small (n : ℕ) (f : MvPowerSeries ι (𝒪 E)) : Prop := ∀ d : ι →₀ ℕ, d.degree < n → (n : ℝ) ≤ v (coeff d f : 𝒪 E).val

theorem le_v_coe_sum {α : Type*} {s : Finset α} {f : α → 𝒪 E} {t : EReal} (h : ∀ i ∈ s, t ≤ v (f i : E)) : t ≤ v (∑ i ∈ s, f i : 𝒪 E).val := by
  rw [← 𝒪.incl_apply, map_sum]; exact le_v_sum h

theorem Small.add (p : Small n f) (q : Small n g) : Small n (f + g) := fun d l => by simpa using le_v_add (p d l) (q d l)

open Classical in
theorem Small.mul_right (p : Small n f) (g) : Small n (f * g) := fun d l => by
  rw [coeff_mul]
  refine le_v_coe_sum fun x m => (p x.1 ?_).trans (v_le_mul_right (𝒪.v_nonneg _) _)
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 m, map_add] at l; omega

open Classical in
theorem Small.mul_left (p : Small n f) (g) : Small n (g * f) := fun d l => by
  rw [coeff_mul]
  refine le_v_coe_sum fun x m => (p x.2 ?_).trans (v_le_mul_left (𝒪.v_nonneg _) _)
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 m, map_add] at l; omega

def Nearly (f g : MvPowerSeries ι (𝒪 E)) : Prop := ∀ n, ∃ c, Small n (g - f * c)

namespace Nearly

theorem of_dvd : f ∣ g → Nearly f g := fun ⟨c, e⟩ _ => ⟨c, by simp [e, Small]⟩

theorem smul (p : Nearly f g) (σ : 𝔖) : Nearly (σ • f) (σ • g) := fun n =>
  let ⟨c, s⟩ := p n
  ⟨σ • c, by simpa only [Small, ← smul_mul', ← smul_sub, Series.coeff_copy, 𝒪.coe_smul, v_smul] using s⟩

theorem trans (p : Nearly f g) (q : Nearly g h) : Nearly f h := fun n => by
  obtain ⟨c, s⟩ := p n; obtain ⟨d, t⟩ := q n
  exact ⟨c * d, by simpa [sub_mul, mul_assoc] using t.add (s.mul_right d)⟩

theorem mul_left (p : Nearly f g) (h) : Nearly (h * f) (h * g) := fun n => (p n).imp fun _ s => by simpa [mul_sub, mul_assoc] using s.mul_left h

theorem rename (p : Nearly f g) (e : ι ↪ ι') : Nearly (Series.rename e f) (Series.rename e g) := fun n => by
  obtain ⟨c, s⟩ := p n
  refine ⟨Series.rename e c, fun d l => ?_⟩
  rw [← map_mul, ← map_sub]
  by_cases! h : ∃ m, d = Finsupp.embDomain e m
  · obtain ⟨m, rfl⟩ := h
    rw [Series.coeff_rename]; exact s m (by simpa [Finsupp.embDomain_eq_mapDomain] using l)
  · rw [Series.coeff_rename_eq_zero _ _ h]; simp

end Nearly
end Resultant

namespace Variety
variable {Z : Variety B R ι} {y : Pt B} {a b c d : R} {N : ℕ}

theorem Divides.nearly (h : Z.Divides y a b) (p : a ⫫ b) (q : a ⫫ Z.act) (r : b ⫫ Z.act) {φ : B →ᵣ 𝒪 E} (e : φ.pt = y) :
    Nearly (φ.series (Z.act a)) (φ.series (Z.act b)) := by
  obtain ⟨g, g', s, t, u, h⟩ := h
  obtain ⟨k, f, i, j⟩ := exists_perm₂ p s (q.prod r) (t.prod u)
  simpa [← i, ← j, Act.smul_eq_iff.1 f] using Nearly.smul (h E φ e) k⁻¹

theorem Divides.of_dvd (h : a ⫫ b) (p : a ⫫ Z.act) (q : b ⫫ Z.act) (d : Z.act a ∣ Z.act b) : Z.Divides y a b :=
  ⟨1, 1, by simpa, by simpa, by simpa, fun _ _ φ _ => Nearly.of_dvd (map_dvd _ (by simpa))⟩

theorem Divides.of_isUnit (u : IsUnit a) : Z.Divides y a b :=
  let ⟨g, h, p, q, r⟩ := exists_pair a b Z.act
  ⟨g, h, p, q, r, fun _ _ φ _ => Nearly.of_dvd (map_dvd _ (map_dvd _ (isUnit_copy_iff.2 u).dvd))⟩

theorem Divides.alg {c d : B} {s s' : ℝ} (w : Within s s' (y c)) (l : s' ≤ v (y d)) : Z.Divides y (Z.alg c) (Z.alg d) := by
  obtain ⟨g, h, p, q, r⟩ := exists_pair c d Z.act
  use g, h; simp only [← map_smul]
  refine ⟨by apart, by apart, by apart, fun E _ φ e => Nearly.of_dvd ?_⟩
  subst e
  simp only [Z.act_alg q, Z.act_alg r, NHom.series_C]
  exact map_dvd C (𝒪.coe_divides.1 (Within.divides (by simpa using ((Pt.within_pt φ).1 w).smul g) (by simpa using l)))

theorem Divides.smul (h : Z.Divides y a b) (g g' : 𝔖) : Z.Divides y (g • a) (g' • b) :=
  let ⟨k, k', h⟩ := h
  ⟨k * g⁻¹, k' * g'⁻¹, by simpa only [mul_smul, inv_smul_smul] using h⟩

theorem Divides.trans (h : Z.Divides y a b) (k : Z.Divides y b c) : Z.Divides y a c := by
  obtain ⟨g, g', p, q, r⟩ := exists_pair a c Z.act
  obtain ⟨j, s⟩ := exists_apart_copy b (g • a, g' • c, Z.act)
  simp only [apart_prod] at s
  exact ⟨g, g', p, q, r, fun E _ φ e => ((h.smul g j).nearly s.1.symm q s.2.2 e).trans ((k.smul j g').nearly s.2.1 s.2.2 r e)⟩

theorem Divides.mul (h : Z.Divides y a b) (k : Z.Divides y c d) (p : a ⫫ c) (q : b ⫫ d) : Z.Divides y (a * c) (b * d) := by
  obtain ⟨g, j, r⟩ := exists_pair (a, c) (b, d) Z.act
  simp only [Prod.smul_mk, apart_prod, prod_apart] at r; casesm* _ ∧ _
  use g, j; simp only [smul_mul']
  refine ⟨by apart, by apart, by apart, fun E _ φ e => ?_⟩
  have s := ((k.smul g j).nearly ‹_› ‹_› ‹_› e).mul_left (φ.series (Z.act (g • a)))
  have t := ((h.smul g j).nearly ‹_› ‹_› ‹_› e).mul_left (φ.series (Z.act (j • d)))
  simp only [← map_mul] at s t
  rw [← (q.smul j).comm, ← ‹g • a ⫫ j • d›.comm] at t
  exact s.trans t

theorem Divides.isPow (h : Z.Divides y a b) (p : IsPow a N c) (q : IsPow b N d) : Z.Divides y c d := by
  induction p generalizing d with
  | zero => exact .of_isUnit isUnit_one
  | succ g _ r i => cases q with | succ j q s => exact (i q).mul (h.smul g j) r s

theorem Divides.scale (h : Z.Divides y a b) {r : ℝ} (p : 0 < r) : Z.Divides (y.scale r) a b := by
  obtain ⟨g, j, s, t, u, h⟩ := h
  refine ⟨g, j, s, t, u, fun E _ φ e n => ?_⟩
  have S := Rescale.scales E (inv_pos.2 p)
  obtain ⟨m, l⟩ := exists_nat_ge (max (n : ℝ) (n / r))
  obtain ⟨c, k⟩ := h _ ((Rescale.int E r⁻¹).comp φ) (by
    ext s a
    have := congrArg (·.lenTo (s * r) a) e
    simp only [NHom.lenTo_pt] at this
    simp [S.lenTo_map, this, Pt.lenTo_scale p, p.ne']) m
  refine ⟨(Rescale.intOut E r⁻¹).series c, fun d q => ?_⟩
  rw [max_le_iff, Nat.cast_le, div_le_iff₀ p] at l
  specialize k d (q.trans_le l.1)
  rw [show c = (Rescale.int E r⁻¹).series ((Rescale.intOut E r⁻¹).series c) from rfl] at k
  simp only [← NHom.series_series, ← map_mul, ← map_sub] at k
  rw [NHom.coeff_series, Rescale.coe_int, S.le_v_iff] at k
  exact le_v_of_le k (by simpa using l.2)

theorem Hom.divides {P : Variety B' R' ι'} (π : Z.Hom P) {y' : Pt B'} (h : Z.Divides (y'.comap π.base) a b) :
    P.Divides y' (π.ring a) (π.ring b) := by
  obtain ⟨k, z, e⟩ := π.act_ring
  obtain ⟨g, j, p, q, r⟩ := exists_pair a b (z, k • Z.act, P.act)
  simp only [apart_prod] at q r
  use g, j; simp only [← map_smul]
  refine ⟨by apart, π.ring.apart q.2.2, π.ring.apart r.2.2, fun E _ φ f => ?_⟩
  have := (((h.smul g j).smul k⁻¹ k⁻¹).nearly (p.smul _) (inv_apart_iff.2 q.2.1) (inv_apart_iff.2 r.2.1) (φ := φ.comp π.base) (by simp [← f])).smul k
  change Nearly _ _
  rw [e _ q.1, e _ r.1]
  simpa only [NHom.series_rename, NHom.series_series, Act.smul_apply, map_smul] using this.rename π.line

end Variety
end QuaternionForms
