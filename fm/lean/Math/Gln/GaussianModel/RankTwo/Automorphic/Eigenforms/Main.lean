import Gln.GaussianModel.RankTwo.Automorphic.Eigenforms.RationalMatrices
import Gln.GaussianModel.RankTwo.Automorphic.Eigenforms.Smoothing

noncomputable section
namespace Automorphic.Forms
open NumberField RankTwoForms RankTwoForms.Lattices RankTwoForms.Statement
open GaussianFoundations.Ideles hiding Adele
open Matrix.GeneralLinearGroup (map upperRightHom)
variable {f : Eigenform Fld} {ε : Option (Fin datum.k) → Circle} {φ : GA Fld → ℂ} {g : G}

theorem exists_basis (Λ : Lattices.Lat) : ∃ g ∈ IdentityComponent, g = Λ := ⟨_, (exists_mul_mem_identityComponent (basis Λ)).choose_spec, by simp⟩

def onLat (φ : GA Fld → ℂ) (Λ : Lattices.Lat) : ℂ := φ (archGL (infinite (exists_basis Λ).choose)⁻¹)

theorem snd_entry (m : g ∈ IdentityComponent) (i j) : (g i j).2 = ((1 : G) i j).2 := congrArg (·.1 i j) ((mem_identityComponent_iff_atLevel_eq_one.1 m).trans (mem_identityComponent_iff_atLevel_eq_one.1 (one_mem _)).symm)

section
variable (O : AtkinLehnerOldform f datum.aux ε .univ φ) (d : f.level ∣ datum.N) (e : f.ω (archIdele (rootUnit .mu)) * ∏ i, ε i = 1)
include O d e

theorem onLat_mk (m : g ∈ IdentityComponent) : onLat φ g = φ (archGL (infinite g)⁻¹) := by
  obtain ⟨k, q⟩ := (exists_basis g).choose_spec
  obtain ⟨A, l, K⟩ := exists_lifts e (QuotientGroup.eq.1 q.symm)
  have := l.apply O d (snd_entry (mul_mem (inv_mem m) k)) (map_one _) (by simp) (by simpa only [map_one, inv_one, one_mul]) g
  rwa [mul_inv_cancel_left, mul_one, Circle.coe_one, one_mul] at this

theorem hecke_onLat (p Λ) : hecke p (onLat φ) Λ = phase f ε p.leg.log * (f.α p.ideal + f.β p.ideal) * √p.1 * onLat φ Λ := by
  classical
  obtain ⟨g, m, rfl⟩ := exists_basis Λ
  have n := norm_gen p p.ideal
  rw [ite_eq_left rfl, auxPow, count_outside fun _ => plain p _, add_zero, zpow_neg_one] at n
  obtain ⟨P, q⟩ : IsUnit (p.gen : Fld) := by simp
  have o : ¬p.ideal.asIdeal ∣ f.level := fun k => p.asIdeal.one_notMem <| by
    rw [show (1 : FldInt) = p.gen - (p.gen - 1) by ring]; exact Ideal.sub_mem _ p.gen_mem (Ideal.le_of_dvd (k.trans d) (datum.dvd_gen _))
  obtain ⟨A, l, K⟩ := exists_lifts_diagonalGL_mul (f := f) (ε := ε) p q
  have key {h t B u} (l : Lifts f ε h (t * B) u) (K : ∀ v, Plain v → loc v B ∈ localLevel v ⊤) (T : ∀ v ≠ p.ideal, Plain v → loc v t ∈ localLevel v ⊤) :
      onLat φ (g * h : G) = u * φ (archGL (infinite g)⁻¹ * localGL p.ideal (loc _ t)) := by
    obtain ⟨γ, k⟩ := exists_mul_mem_identityComponent h
    obtain ⟨C, r, L⟩ := exists_lifts e (ofInt_mem γ)
    rw [← mul_one u, ← (l.mul r).apply O d (snd_entry k) (arch_localGL _) (fun v a => ev_localGL_ne (by rintro rfl; exact a.elim (· (plain p)) o) _) fun v a => ?_,
      ← onLat_mk O d e (mul_mem m k)]
    · simp [← mul_assoc]
    rw [mul_assoc, map_mul, map_mul, ← mul_assoc]
    refine mul_mem ?_ (mul_mem (K v a) (L v a))
    obtain rfl | n := eq_or_ne v p.ideal
    · simp
    · simpa [n] using T v n a
  have D v (n : v ≠ p.ideal) (a : Plain v) : loc v (diagonalGL 1 P) ∈ localLevel v ⊤ ∧ loc v (diagonalGL P 1) ∈ localLevel v ⊤ := by
    have := norm_gen p v
    rw [ite_eq_right n.symm, auxPow, count_outside fun _ => a _, ← q] at this
    rw [loc]; generalize algebraMap Fld (v.adicCompletion Fld) = t at this
    constructor <;> apply mem_localLevel_of_det <;> simp [this, -Valued.toNormedField.norm_le_one_iff]
  have r {x y} : Ideal.Quotient.mk p.ideal.asIdeal x = Ideal.Quotient.mk _ y ↔ p.residue x = p.residue y := by
    rw [Ideal.Quotient.eq, ← p.ideal_split, p.split.mem_ideal, map_sub, sub_eq_zero]; rfl
  have := O.hecke (fun i _ => plain p i) (hecke_rational f o (q ▸ n) (r := fun i : Fin p => (i : ℕ))
    ⟨fun i j e => Fin.ext (CharP.natCast_injOn_Iio (ZMod p.1) p.1 i.2 j.2 (by simpa using r.1 e)),
      Ideal.Quotient.mk_surjective.forall.2 fun x => ⟨⟨_, (p.residue x).val_lt⟩, r.2 (by rw [map_natCast]; simp)⟩⟩) (archGL (infinite g)⁻¹)
  rw [pnorm, p.absNorm_ideal, ← onLat_mk O d e m, mul_comm (√p.1 : ℂ)] at this
  rw [mul_assoc _ (_ + _), mul_assoc _ (_ * _), ← this, hecke_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc g, ← one_mul (phase f ε _)]
  cases i with
  | none =>
    refine key (B := mirror * A) ?_ (fun v a => map_mul (loc v) .. ▸ mul_mem (mirror_mem a) (K v a)) fun v n a => (D v n a).1
    convert (lifts_fricke e).mul l using 1; rfl
    rw [← mul_assoc, ← mul_assoc]; congr 1; simp [Units.ext_iff, mirror]; exact mul_comm ..
  | some i =>
    refine key (B := A) ?_ K fun v n a => ?_
    · convert (lifts_ofSL (γ := upper (i : ℕ)) (by simp [mem_Γ₀])).mul l using 1; rfl
      rw [← mul_assoc, Option.elim]; congr 2; ext a b; fin_cases a <;> fin_cases b <;> simp
    · rw [Option.elim, map_mul, map_upper]; exact mul_mem (upper_mem_localLevel (absAt_top (v := v) ▸ norm_int_le v _)) (D v n a).2

end

theorem exists_form (N : Normalised f) (d : f.level ∣ datum.N) :
    ∃ (φ : Form) (θ : AddChar LogLeg Circle), Continuous θ ∧ ∀ p : RayPrime, (φ.a p : ℂ) * θ p.leg.log = (f.α + f.β) p.ideal := by
  obtain ⟨ε, φ, O, e, y, n⟩ := exists_fixed N datum.aux_injective datum.span_mu auxMu_ne_zero (Ideal.le_of_dvd d datum.mu_mem) (r := rootUnit .mu)
    (by rw [coe_rootUnit, ← map_mul, ← Prod.fst_mul, Leg.root_mul_self, Leg.val_mu]; exact toMixed_toArch _)
  obtain ⟨y, rfl⟩ := toMixed_surjective y
  have c : Continuous fun g => (infinite g).1 := continuous_matrix fun i j => continuous_toMixed.comp (continuous_entry i j).fst
  have c : Continuous infinite := Units.continuous_iff.2 ⟨c, (c.comp continuous_inv).congr fun g => by rw [← map_inv infinite]; rfl⟩
  have c : ContinuousOn (fun g : G => onLat φ g) IdentityComponent := (O.continuous.comp (continuous_archGL.comp c.inv)).continuousOn.congr fun _ => onLat_mk O d e
  have u : infinite (upper (-y, 0)) = upperRightHom (-toMixed y) := Units.ext (Matrix.ext (by simp [infinite_apply]))
  obtain ⟨ψ, h⟩ := form_of_complex (ψ := onLat φ) (continuous_iff_continuousAt.2 fun Λ => by
      obtain ⟨g, m, rfl⟩ := exists_basis Λ
      exact QuotientGroup.isOpenQuotientMap_mk.continuousAt_comp_iff.1 (c.continuousAt (isClopen_identityComponent.2.mem_nhds m)))
    (fun _ => O.bounded.choose_spec _) (Λ := (upper (-y, 0) : G)) (Λ' := (1 : G))
    (by rwa [onLat_mk O d e (one_mem _), onLat_mk O d e (mem_identityComponent_iff_atLevel_eq_one.2 (by entries [])), u, AddChar.map_neg_eq_inv, inv_inv, map_one, inv_one, map_one])
    (hecke_onLat O d e)
  refine ⟨ψ, (phase f ε)⁻¹, continuous_phase.comp continuous_neg, fun p => ?_⟩
  rw [h, mul_right_comm, AddChar.inv_apply', ← Circle.coe_mul]; simp

end Automorphic.Forms
