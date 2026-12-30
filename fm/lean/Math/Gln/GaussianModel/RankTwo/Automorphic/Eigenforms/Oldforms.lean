import Gln.GaussianModel.RankTwo.Automorphic.Eigenforms.NormalisedForms
import Gln.GaussianModel.RankTwo.Automorphic.Eigenforms.IwahoriNormaliser
import Gln.GaussianModel.RankTwo.Automorphic.WiltonBound.WhittakerModel

noncomputable section
namespace Automorphic.Forms
open NumberField RankTwoForms.Statement GaussianFoundations.Ideles MeasureTheory Whittaker
open Matrix.GeneralLinearGroup (map upperRightHom)
variable {F ι : Type} [Field F] [NumberField F]

structure AtkinLehnerOldform (f : Eigenform F) (𝔠 : ι → Place F) (ε : ι → Circle) (S : Finset ι) (φ : GA F → ℂ) : Prop where
  continuous : Continuous φ
  bounded : ∃ C, ∀ g, ‖φ g‖ ≤ C
  left (γ : GL (Fin 2) F) (g) : φ (map (algebraMap F _) γ * g) = φ g
  central (z g) : φ (diagonalGL z z * g) = f.ω z * φ g
  right (g) {k : GA F} {c : ι → ℤ} : map arch k = 1 → (∀ i ∈ S, Shift (c i) (map (ev (𝔠 i)) k)) →
    (∀ v, (∀ i ∈ S, 𝔠 i ≠ v) → map (ev v) k ∈ localLevel v f.level) → φ (g * k) = (∏ i ∈ S, ε i ^ c i : Circle) * φ g
  hecke {v} {κ : Type} [Fintype κ] {t : κ → GAt v} {a} : (∀ i ∈ S, 𝔠 i ≠ v) → (∀ g, ∑ j, f.φ (g * localGL v (t j)) = a * f.φ g) →
    ∀ g, ∑ j, φ (g * localGL v (t j)) = a * φ g

variable {f : Eigenform F} {𝔠 : ι → Place F} {ε : ι → Circle} {S : Finset ι} {φ : GA F → ℂ} {v : Place F}

namespace AtkinLehnerOldform
variable (h : AtkinLehnerOldform f 𝔠 ε S φ)
include h

theorem spherical (o : ∀ i ∈ S, 𝔠 i ≠ v) (n : ¬v.asIdeal ∣ f.level) {k} (m : k ∈ localLevel v ⊤) (g) : φ (g * localGL v k) = φ g := by
  have := mem_congruence.1 (localGL_mem (localLevel_eq_top (absAt_eq_one n) ▸ m : k ∈ localLevel v f.level))
  simpa using h.right g (c := 0) this.1 (fun i s => by simpa [o i s] using shift_one) fun w _ => this.2 w

theorem step [DecidableEq ι] {j} (o : ∀ i ∈ S, 𝔠 i ≠ 𝔠 j) (n : ¬(𝔠 j).asIdeal ∣ f.level) (e : ε j ^ 2 = f.ω (primeIdele (𝔠 j))) {w : GAt (𝔠 j)}
    (s : Shift 1 w) (q : localGL _ (w * w) = diagonalGL (primeIdele (𝔠 j)) (primeIdele (𝔠 j))) :
    AtkinLehnerOldform f 𝔠 ε (insert j S) fun g => ε j * φ g + φ (g * localGL _ w) where
  continuous := (h.continuous.const_mul _).add (h.continuous.comp (continuous_mul_const (localGL (𝔠 j) w)))
  bounded := h.bounded.elim fun C b => ⟨C + C, fun g => norm_add_le_of_le (by simpa using b g) (b _)⟩
  left γ g := by simp only [mul_assoc, h.left]
  central z g := by simp only [mul_assoc, h.central]; ring
  hecke {v} _ _ t a u r g := by
    rw [Finset.forall_mem_insert] at u
    simp only [mul_assoc g, localGL_comm (ev_localGL_ne u.1.symm w)]
    simp only [← mul_assoc g, Finset.sum_add_distrib, ← Finset.mul_sum, h.hecke u.2 r]; ring
  right g k c a b d := by
    rw [Finset.forall_mem_insert] at b
    let u g := ε j * φ g + φ (g * localGL _ w)
    have one g : u (g * localGL _ w) = ε j * u g := by
      simp only [u]; rw [mul_assoc g, ← map_mul, q, ← diagonalGL_comm, h.central, ← e]; push_cast; ring
    have key (c : ℤ) : ∀ g (k : GAt (𝔠 j)), Shift c k → u (g * localGL _ k) = (ε j ^ c : Circle) * u g := by
      induction c with intro g k m
      | zero =>
        have := h.spherical o n ((s.inv.mul m).mul s).mem (g * localGL _ w)
        simpa [u, h.spherical o n m.mem, mul_assoc] using this
      | succ c i =>
        rw [← inv_mul_cancel_right k w, map_mul, ← mul_assoc, one, i _ _ (by simpa using m.mul s.inv), zpow_add_one]; push_cast; ring
      | pred c i =>
        have := i g _ (by simpa using m.mul s)
        rw [map_mul, ← mul_assoc, one, ← eq_inv_mul_iff_mul_eq₀ (by simp)] at this
        rw [this, zpow_sub_one]; push_cast; ring
    obtain ⟨l, t, z⟩ : ∃ l, map (ev (𝔠 j)) l = 1 ∧ l = k * localGL _ (map (ev (𝔠 j)) k)⁻¹ := ⟨_, by simp, rfl⟩
    have r g := h.right g (k := l) (c := c) (by simp [z, a]) (fun i m => by simpa [z, o i m] using b.2 i m) fun v m => by
      obtain rfl | n := eq_or_ne (𝔠 j) v
      · simp [t]
      · simpa [z, n.symm] using d v (Finset.forall_mem_insert .. |>.2 ⟨n, m⟩)
    refine .trans (by simp [u, z, mul_assoc]) ((key _ (g * l) _ b.1).trans ?_)
    simp only [u]
    rw [Finset.prod_insert fun m => o j m rfl, mul_assoc g, ← localGL_comm t, ← mul_assoc g, r, r, Circle.coe_mul]; ring

theorem upper_out (z : Adele F) (g) : φ (upperRightHom (z : Solenoid F).out * g) = φ (upperRightHom z * g) := by
  obtain ⟨⟨_, a, rfl⟩, e⟩ := QuotientAddGroup.mk_out_eq_add (AdeleRing.principalSubgroup (𝓞 F) F) z
  rw [e, add_comm, AddChar.map_add_eq_mul, mul_assoc, ← h.left (upperRightHom a) (upperRightHom z * g), map_upper]

variable [MeasurableSpace (Solenoid F)] [BorelSpace (Solenoid F)] (μ : Measure (Solenoid F)) [μ.IsAddHaarMeasure] {ψ : AddChar (Solenoid F) Circle}

theorem integrable (c : Continuous ψ) (g) : Integrable (fun x => φ (upperRightHom x.out * g) * ψ x) μ := by
  refine (Continuous.mul ((QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 ?_) (continuous_subtype_val.comp c)).integrable_of_hasCompactSupport
    (.of_compactSpace _)
  simp only [Function.comp_def, h.upper_out]
  exact h.continuous.comp (f := fun z : Adele F => upperRightHom z * g) (Matrix.GeneralLinearGroup.continuous_upperRightHom.mul_const g)

theorem integral_eq_zero {z : Adele F} {g} (n : ψ z ≠ 1) (e : ∀ x, φ (upperRightHom (x + z) * g) = φ (upperRightHom x * g)) :
    ∫ x, φ (upperRightHom x.out * g) * ψ x ∂μ = 0 := by
  refine eq_zero_of_mul_eq_self_right (mt Circle.coe_eq_one.1 n) ?_
  rw [← integral_mul_const, ← integral_add_right_eq_self (fun x => φ (upperRightHom x.out * g) * ψ x) (z : Solenoid F)]
  refine congrArg _ (funext (QuotientAddGroup.forall_mk.2 fun x => ?_))
  rw [ψ.map_add_eq_mul, ← QuotientAddGroup.mk_add, h.upper_out, h.upper_out, e, mul_assoc]; rfl

end AtkinLehnerOldform

theorem exists_atkinLehnerOldform (N : Normalised f) (i : 𝔠.Injective) (o : ∀ i, ¬(𝔠 i).asIdeal ∣ f.level) (e : ∀ i, ε i ^ 2 = f.ω (primeIdele (𝔠 i))) [Nonempty ι] (S) :
    ∃ φ, AtkinLehnerOldform f 𝔠 ε S φ ∧ ∃ y, φ (archGL (upperRightHom y)) ≠ φ 1 := by
  classical
  obtain ⟨_, _, μ, _, ψ, c, n, u⟩ := N
  have : ∃ φ, AtkinLehnerOldform f 𝔠 ε S φ ∧ ∫ x, φ (upperRightHom x.out * 1) * ψ x ∂μ ≠ 0 := by
    induction S using Finset.induction with
    | empty => exact ⟨f.φ, ⟨f.continuous, f.bounded, f.left, f.central,
        fun g _ _ a _ b => by simpa using f.invariant g (mem_congruence.2 ⟨a, by simpa using b⟩), fun _ => id⟩, by simpa only [mul_one]⟩
    | insert j S m h =>
      obtain ⟨φ, h, n⟩ := h
      obtain ⟨w, s, q, r⟩ := exists_shift (𝔠 j)
      obtain ⟨x, l, u⟩ := u _ (o j)
      obtain ⟨k, l, r⟩ := r x l
      replace m k (s : k ∈ S) : 𝔠 k ≠ 𝔠 j := i.ne (ne_of_mem_of_not_mem s m)
      refine ⟨_, h.step m (o j) (e j) s q, ?_⟩
      simp only [add_mul, mul_assoc]
      rw [integral_add ((h.integrable μ c _).const_mul _) (h.integrable μ c _), integral_const_mul, h.integral_eq_zero μ (g := _ * _) u fun y => ?_, add_zero]
      · exact mul_ne_zero (by simp) n
      rw [one_mul, AddChar.map_add_eq_mul, ← localGL_upper, mul_assoc, ← map_mul, r, map_mul, ← mul_assoc, h.spherical m (o j) l]
  refine this.imp fun φ ⟨h, n⟩ => ⟨h, ?_⟩
  contrapose! n
  have e z : φ (upperRightHom z * 1) = φ 1 := by
    obtain ⟨a, l⟩ := exists_sub_le_absAt z f.level_ne_bot
    have := h.right (archGL (upperRightHom (arch (z - algebraMap F _ a)))) (k := upperRightHom (withArch 0 (z - algebraMap F _ a))) (c := 0)
      (by rw [map_upper, arch_withArch, AddChar.map_zero_eq_one]) (fun i _ => by rw [map_upper]; exact shift_upper ((l _).trans (absAt_le_one ..)))
      fun v _ => by rw [map_upper]; exact upper_mem_localLevel (l v)
    rw [n, ← h.left (upperRightHom a), map_upper, archGL_upper, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul] at this
    refine .trans ?_ (this.trans (by simp))
    rw [mul_one]; congr 2; apply Adele.ext <;> simp
  obtain ⟨x, -, u⟩ := u _ (o (Classical.arbitrary _))
  exact h.integral_eq_zero μ u fun _ => by rw [e, e]

end Automorphic.Forms
