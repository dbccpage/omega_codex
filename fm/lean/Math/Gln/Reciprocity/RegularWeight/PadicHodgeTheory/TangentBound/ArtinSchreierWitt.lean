import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.InitTail
import Mathlib.RingTheory.WittVector.Teichmuller
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
section

namespace PeriodModule
namespace WittArtinSchreier
noncomputable section
open WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [CharP R p]

variable (p R) in
abbrev frW : WittVector p R →+* WittVector p R := WittVector.map (frobenius R p)

omit [Fact p.Prime] [CharP R p] in
theorem ci (n i : ℕ) (x : WittVector p R) : (init n x).coeff i = if i < n then x.coeff i else 0 := by
  unfold init select; rw [coeff_mk]; split_ifs <;> rfl

theorem wittFrobenius_verschiebung_iterate (n : ℕ) (y : WittVector p R) :
    frW p R (verschiebung^[n] y) = verschiebung^[n] (frW p R y) := by
  induction n generalizing y with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_verschiebung, ih]

theorem init_wittFrobenius (n : ℕ) (x : WittVector p R) : init n (frW p R x) = init n (frW p R (init n x)) := by
  ext i
  simp only [ci, map_coeff]
  split_ifs <;> simp

theorem init_err {n : ℕ} {x y : WittVector p R} (h : init n x = init n y) :
    init n (frW p R x - x - 1) = init n (frW p R y - y - 1) := by
  rw [init_sub, init_sub (frW p R x), init_wittFrobenius n x, h, init_sub (frW p R y - y), init_sub (frW p R y),
    init_wittFrobenius n y]

omit [CharP R p] in
theorem init_V {n : ℕ} (y : WittVector p R) : init n (verschiebung^[n] y) = 0 := by
  ext i
  simp only [ci, zero_coeff]
  split_ifs with h
  · exact iterate_verschiebung_coeff_eq_zero y h
  · rfl

theorem step (hAS : ∀ c : R, ∃ s, s ^ p - s = c) (β : WittVector p R) (n : ℕ)
    (h : ∀ i < n, (frW p R β - β - 1).coeff i = 0) :
    ∃ β', (∀ i < n + 1, (frW p R β' - β' - 1).coeff i = 0) ∧ ∀ i < n, β'.coeff i = β.coeff i := by
  set r := frW p R β - β - 1 with hr
  have hr' : r = verschiebung^[n] (r.shift n) := eq_iterate_verschiebung h
  obtain ⟨s, hs⟩ := hAS (-(r.shift n).coeff 0)
  refine ⟨β + verschiebung^[n] (teichmuller p s), fun i hi => ?_, fun i hi => ?_⟩
  · have e : frW p R (β + verschiebung^[n] (teichmuller p s)) - (β + verschiebung^[n] (teichmuller p s)) - 1 =
        verschiebung^[n] (r.shift n + teichmuller p (s ^ p) - teichmuller p s) := by
      rw [iterate_map_sub, iterate_map_add, ← hr', map_add, wittFrobenius_verschiebung_iterate, map_teichmuller, frobenius_def, hr]
      ring
    rw [e]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · exact iterate_verschiebung_coeff_eq_zero _ hi
    · have := iterate_verschiebung_coeff (r.shift n + teichmuller p (s ^ p) - teichmuller p s) n 0
      rw [zero_add] at this
      rw [hi, this]
      change constantCoeff (r.shift n + teichmuller p (s ^ p) - teichmuller p s) = 0
      rw [map_sub, map_add, constantCoeff_apply, constantCoeff_apply, constantCoeff_apply,
        teichmuller_coeff_zero, teichmuller_coeff_zero]
      linear_combination hs
  · have : init n (β + verschiebung^[n] (teichmuller p s)) = init n β := by
      rw [init_add, init_V, add_zero, init_init]
    have := congrArg (fun z => z.coeff i) this
    simpa only [ci, if_pos hi] using this

def sq (hAS : ∀ c : R, ∃ s, s ^ p - s = c) : (n : ℕ) → {β : WittVector p R // ∀ i < n, (frW p R β - β - 1).coeff i = 0}
  | 0 => ⟨0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => ⟨Classical.choose (step hAS (sq hAS n).1 n (sq hAS n).2),
      (Classical.choose_spec (step hAS (sq hAS n).1 n (sq hAS n).2)).1⟩

theorem sq_succ (hAS : ∀ c : R, ∃ s, s ^ p - s = c) (n : ℕ) :
    ∀ i < n, (sq hAS (n + 1)).1.coeff i = (sq hAS n).1.coeff i :=
  (Classical.choose_spec (step hAS (sq hAS n).1 n (sq hAS n).2)).2

theorem sq_stab (hAS : ∀ c : R, ∃ s, s ^ p - s = c) (i : ℕ) :
    ∀ m, i + 1 ≤ m → (sq hAS m).1.coeff i = (sq hAS (i + 1)).1.coeff i := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [sq_succ hAS m i (by omega), ih]

theorem exists_artinSchreierWitt_solution (hAS : ∀ c : R, ∃ s, s ^ p - s = c) : ∃ β : WittVector p R, frW p R β = β + 1 := by
  let β := WittVector.mk p fun i => (sq hAS (i + 1)).1.coeff i
  suffices key : frW p R β - β - 1 = 0 from ⟨β, by linear_combination key⟩
  ext i
  have hi : init (i + 1) β = init (i + 1) (sq hAS (i + 1)).1 := by
    ext j
    simp only [ci]
    split_ifs with hj
    · exact (sq_stab hAS j (i + 1) hj).symm
    · rfl
  have := congrArg (fun z => z.coeff i) (init_err hi)
  simp only [ci, if_pos (Nat.lt_succ_self i)] at this
  rw [zero_coeff, this]
  exact (sq hAS (i + 1)).2 i (Nat.lt_succ_self i)

end
end WittArtinSchreier
end PeriodModule
end
section

open PadicHodge Polynomial

namespace PeriodModule
namespace UnramifiedAdditiveCharacter
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable (p) in
def Kb : Subring (Fl p) where
  carrier := {x | IsFrobeniusPeriodic x}
  zero_mem' := ⟨1, one_pos, by simp [(Fact.out : p.Prime).ne_zero]⟩
  one_mem' := ⟨1, one_pos, by simp⟩
  add_mem' := IsFrobeniusPeriodic.add
  mul_mem' := IsFrobeniusPeriodic.mul
  neg_mem' {x} hx := by
    have h1 : IsFrobeniusPeriodic (-1 : Fl p) := ⟨1, one_pos, by rw [pow_one]; exact neg_one_pow_char (Fl p) p⟩
    simpa using IsFrobeniusPeriodic.mul h1 hx

instance : CharP (Kb p) p := inferInstance

theorem iter_add {R : Type} [CommRing R] [CharP R p] (f : ℕ) (s t : R) (hs : s ^ p ^ f = s + t)
    (ht : t ^ p ^ f = t) (k : ℕ) : s ^ p ^ (f * k) = s + k • t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : ((k : R)) ^ p ^ f = k := by
      have h0 := congrArg (ZMod.castHom (dvd_refl p) R) (ZMod.pow_card_pow (n := f) (x := (k : ZMod p)))
      rwa [map_pow, map_natCast] at h0
    rw [mul_add, mul_one, pow_add, pow_mul, ih, add_pow_char_pow, hs, nsmul_eq_mul, mul_pow, ht, hk,
      succ_nsmul, nsmul_eq_mul]
    ring

theorem exists_artinSchreier_root₂ (c : Fl p) : ∃ s : Fl p, s ^ p - s = c := by
  have hp := (Fact.out : p.Prime).one_lt
  have hd : (X + C c : (Fl p)[X]).natDegree < (X ^ p : (Fl p)[X]).natDegree := by
    rw [natDegree_X_add_C, natDegree_X_pow]; exact hp
  have mo : (X ^ p - (X + C c) : (Fl p)[X]).Monic := (monic_X_pow p).sub_of_left (degree_lt_degree hd)
  have nd : 0 < (X ^ p - (X + C c) : (Fl p)[X]).natDegree := by
    rw [natDegree_sub_eq_left_of_natDegree_lt hd, natDegree_X_pow]; omega
  obtain ⟨s, hs⟩ := fl1.root _ mo nd
  refine ⟨s, ?_⟩
  have := hs.eq_zero
  simp only [eval_sub, eval_pow, eval_X, eval_add, eval_C] at this
  linear_combination this

theorem exists_artinSchreier_pow_sub_eq (c : Kb p) : ∃ s : Kb p, s ^ p - s = c := by
  obtain ⟨s, hs⟩ := exists_artinSchreier_root₂ (c : Fl p)
  obtain ⟨f, hf, hc⟩ := c.2
  have e : s ^ p = s + c := by linear_combination hs
  have ht : (s ^ p ^ f - s) ^ p = s ^ p ^ f - s := by
    rw [sub_pow_char, ← pow_mul, mul_comm, pow_mul, e, add_pow_char_pow, hc]; ring
  have ht' : ∀ n, (s ^ p ^ f - s) ^ p ^ n = s ^ p ^ f - s := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, ih, ht]
  have h1 := iter_add f s (s ^ p ^ f - s) (by ring) (ht' f) p
  rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, add_zero] at h1
  refine ⟨⟨s, f * p, Nat.mul_pos hf (Fact.out : p.Prime).pos, h1⟩, Subtype.ext ?_⟩
  simpa using hs

end
end UnramifiedAdditiveCharacter
end PeriodModule

namespace PeriodModule
namespace UnramifiedAdditiveCharacter
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem fix_in {g : Γ p} (hg : Deg g 0 0) {x : Fl p} (hx : IsFrobeniusPeriodic x) : σF g x = x := by
  refine IsFrobeniusPeriodic.eq (IsFrobeniusPeriodic.σ hx g) hx ((tiltNorm_sub_lt_one_iff_untilt _ _).2 ?_)
  obtain ⟨q, hq⟩ := exists_padicAlgClosure_norm_sub_lt (x.untilt : ℂ_[p]) one_pos
  have h1 : ‖(x.untilt : ℂ_[p])‖ ≤ 1 := tiltNorm_le_one₃ _
  rw [untilt_σF]
  change ‖σC g (x.untilt : ℂ_[p]) - _‖ < 1
  generalize (x.untilt : ℂ_[p]) = c at *
  have U := fun {a b : ℂ_[p]} (c : ‖a‖ < 1) (d : ‖b‖ < 1) =>
    (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt c d)
  have h2 : ‖q‖ ≤ 1 := by
    have := (IsUltrametricDist.norm_add_le_max c (-(c - q))).trans (max_le h1 (by rw [norm_neg]; exact hq.le))
    rwa [show c + -(c - (q : ℂ_[p])) = q by ring, PadicComplex.norm_extends] at this
  have h3 := hg q h2
  simp only [pow_zero, pow_one] at h3
  rw [← PadicComplex.norm_extends, PadicComplex.coe_eq, map_sub, ← PadicComplex.coe_eq,
    ← PadicComplex.coe_eq, ← σC_coe] at h3
  have n1 : ‖σC g c - σC g (q : ℂ_[p])‖ < 1 := by rw [← map_sub, norm_σC]; exact hq
  have := U (U n1 h3) (show ‖(q : ℂ_[p]) - c‖ < 1 by rw [norm_sub_rev]; exact hq)
  rwa [show σC g c - σC g (q : ℂ_[p]) + (σC g (q : ℂ_[p]) - (q : ℂ_[p])) + ((q : ℂ_[p]) - c) =
    σC g c - c by ring] at this

variable (p) in
def bz : Ainf p := WittVector.map (Kb p).subtype (Classical.choose (WittArtinSchreier.exists_artinSchreierWitt_solution (p := p) exists_artinSchreier_pow_sub_eq))

theorem frobenius_bz_eq_add_one : φA (bz p) = bz p + 1 := by
  have h := Classical.choose_spec (WittArtinSchreier.exists_artinSchreierWitt_solution (p := p) exists_artinSchreier_pow_sub_eq)
  have : φA (bz p) = WittVector.map (Kb p).subtype
      (WittArtinSchreier.frW p (Kb p) (Classical.choose (WittArtinSchreier.exists_artinSchreierWitt_solution (p := p) exists_artinSchreier_pow_sub_eq))) := by
    ext n
    simp [bz, φA, WittVector.map_coeff, frobenius_def]
  rw [this, h, map_add, map_one]; rfl

theorem galois_bz_eq_of_deg_zero {g : Γ p} (hg : Deg g 0 0) : σA g (bz p) = bz p := by
  ext n
  change σF g ((bz p).coeff n) = (bz p).coeff n
  simp only [bz, WittVector.map_coeff]
  exact fix_in hg (Subtype.prop _)

end
end UnramifiedAdditiveCharacter
end PeriodModule

namespace PeriodModule
namespace UnramifiedAdditiveCharacter
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem one_notMem_ainf_ideal_pow_one : (1 : Ainf p) ∉ J0 p ^ (0 + 1) := by
  rw [zero_add, pow_one, mem_J, map_one, fl1.dvd, tiltNorm_pFlat₄]
  have := norm_p_lt (p := p)
  have h1 : nF (1 : Fl p) = 1 := by
    have := fl1.mul (1 : Fl p) 1
    rw [mul_one] at this
    have h0 : nF (1 : Fl p) ≠ 0 := fun h => one_ne_zero ((fl1.zero 1).1 h)
    exact (mul_eq_left₀ h0).1 this.symm
  rw [h1]; linarith

theorem alg_inj : Function.Injective (algebraMap ℤ_[p] (Ainf p)) := by
  change Function.Injective ((WittVector.map (ZMod.castHom (dvd_refl p) (Fl p))).comp (WittVector.fromPadicInt p))
  exact (WittVector.map_injective _ (ZMod.castHom (dvd_refl p) (Fl p)).injective).comp
    (WittVector.equiv p).symm.injective

theorem φσ (g : Γ p) (a : Ainf p) : φA (σA g a) = σA g (φA a) := by
  ext n
  simp [φA, σA, WittVector.map_coeff, frobenius_def]

theorem exists_galois_sub_eq_algebraMap_padicInt (g : Γ p) : ∃ z : ℤ_[p], σA g (bz p) - bz p = algebraMap _ _ z :=
  ai.fix _ (by rw [map_sub, φσ, frobenius_bz_eq_add_one, map_add, map_one]; ring)

def nu (g : Γ p) : ℤ_[p] := Classical.choose (exists_galois_sub_eq_algebraMap_padicInt g)

theorem nu_spec (g : Γ p) : σA g (bz p) = bz p + algebraMap _ _ (nu g) := by
  rw [nu, ← Classical.choose_spec (exists_galois_sub_eq_algebraMap_padicInt g)]; ring

theorem nu_mul (a c : Γ p) : nu (a * c) = nu a + nu c := by
  apply alg_inj
  have h := nu_spec (a * c)
  rw [σA_mul, nu_spec c, map_add, AlgHom.commutes, nu_spec a] at h
  rw [map_add]
  linear_combination -h

theorem nu_in {g : Γ p} (hg : Deg g 0 0) : nu g = 0 := by
  apply alg_inj
  have h := nu_spec g
  rw [galois_bz_eq_of_deg_zero hg] at h
  rw [map_zero]
  linear_combination -h

theorem exists_open_subgroup_pow_dvd_nu (k : ℕ) : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, (p : ℤ_[p]) ^ k ∣ nu g := by
  obtain ⟨U, hU, h⟩ := ai.cont (bz p) k
  refine ⟨U, hU, fun g hg => p_pow_dvd_of_mul_mem_ainfIdeal_pow one_notMem_ainf_ideal_pow_one k _ ?_⟩
  rw [one_mul, add_zero, ← add_sub_cancel_left (bz p) (algebraMap _ _ (nu g)), ← nu_spec]
  exact h g hg

end
end UnramifiedAdditiveCharacter
end PeriodModule
end
