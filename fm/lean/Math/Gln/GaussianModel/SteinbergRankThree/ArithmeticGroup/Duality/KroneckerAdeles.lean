import Gln.GaussianModel.Foundations.Hecke.CompactDual
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.FourierSeries

namespace SteinbergRankThree.Kronecker

open NumberField GaussianFoundations.Ideles MeasureTheory _root_.Automorphic.Tate

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι]

theorem exists_eq_psi (χ : AddChar (Adele F) Circle) (c : Continuous χ) (t : ∀ a : F, χ (algebraMap F _ a) = 1) :
    ∃ b : F, ∀ z, χ z = psi (algebraMap F _ b * z) := by
  obtain ⟨b, n⟩ : ∃ b, mode (fun x => (χ x : ℂ)) b ≠ 0 := by
    by_contra! h
    exact (χ 0).coe_ne_zero (Periodic.eq_zero (f := fun x => (χ x : ℂ)) (fun a x => by simp [AddChar.map_add_eq_mul, t]) (by fun_prop) h 0)
  refine ⟨b, fun z => ?_⟩
  let f (x : Adele F) : ℂ := χ x * psi (-(algebraMap F _ b * x))
  have m (x y) : f (x + y) = f x * f y := by simp only [f, mul_add, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul]; ring
  have e := Periodic.integral_add (f := f) (fun a x => by rw [m]; simp [f, t, ← map_mul, AddChar.map_neg_eq_inv]) z
  simp only [m, integral_mul_const] at e
  have := (mul_right_eq_self₀.1 e).resolve_right n
  exact Circle.ext (by simpa [f, AddChar.map_neg_eq_inv, mul_inv_eq_one₀] using this)

theorem exists_eq_psi_dot (χ : AddChar (ι → Adele F) Circle) (c : Continuous χ) (t : ∀ a, χ (rat a) = 1) :
    ∃ b : ι → F, ∀ z, χ z = psi (rat b ⬝ᵥ z) := by
  classical
  choose b e using fun i => exists_eq_psi (χ.compAddMonoidHom (.single (fun _ => Adele F) i)) (c.comp (continuous_single (A := fun _ => Adele F) i))
    fun a => (congrArg χ (funext fun j => by by_cases e : j = i <;> simp [e])).trans (t (Pi.single i a))
  refine ⟨b, fun z => ?_⟩
  induction z using Pi.single_induction with
  | zero => simp
  | add x y p q => simp [AddChar.map_add_eq_mul, p, q]
  | single i x => simpa using e i x

theorem mem_closure {H : AddSubgroup (ι → Adele F)} (r : ∀ a, rat a ∈ H) {x}
    (h : ∀ b, (∀ y ∈ H, psi (rat b ⬝ᵥ y) = 1) → psi (rat b ⬝ᵥ x) = 1) : x ∈ closure (H : Set (ι → Adele F)) := by
  let C := H.topologicalClosure
  have : IsClosed (C : Set (ι → Adele F)) := isClosed_closure
  have k {y} (m : y ∈ H) : (y : _ ⧸ C) = 0 := (QuotientAddGroup.eq_zero_iff _).2 (subset_closure m)
  have : CompactSpace (_ ⧸ C) := by
    obtain ⟨s, -, h⟩ := exists_domain_subset F
    refine ⟨((isCompact_univ_pi fun _ => isCompact_cube (r := s)).image QuotientAddGroup.continuous_mk).of_isClosed_subset isClosed_univ ?_⟩
    rintro ⟨x⟩ -
    obtain ⟨v, m, -⟩ := existsUnique_rat x
    exact ⟨_, fun i k => h (m i k), by rw [QuotientAddGroup.mk_add, k (r v), zero_add]; rfl⟩
  have : T2Space (Multiplicative (_ ⧸ C)) := inferInstanceAs (T2Space (_ ⧸ C))
  by_contra n
  obtain ⟨χ, n⟩ := GaussianFoundations.HeckeCharacters₂.exists_char (a := Multiplicative.ofAdd (x : _ ⧸ C)) fun e => n ((QuotientAddGroup.eq_zero_iff (N := C) x).1 e)
  let ψ : AddChar (ι → Adele F) Circle := ⟨fun y => χ (.ofAdd (y : _ ⧸ C)), map_one χ, fun _ _ => by simp⟩
  have t {y} (m : y ∈ H) : ψ y = 1 := by simp [ψ, k m]
  obtain ⟨b, e⟩ := exists_eq_psi_dot ψ (χ.continuous.comp (continuous_ofAdd.comp QuotientAddGroup.continuous_mk)) fun a => t (r a)
  exact n ((e x).trans (h b fun y m => e y ▸ t m))

theorem eq_zero_of_psi {z : Adele F} (h : ∀ r, psi (r * z) = 1) : z = 0 := by
  obtain ⟨b, rfl⟩ := exists_eq_of_psi fun _ => h _
  obtain ⟨r, n⟩ := exists_psi_ne F
  by_contra k
  have k : b ≠ 0 := fun e => k (by simp [e])
  exact n (by simpa [mul_assoc, ← map_mul, k] using h (r * algebraMap F _ b⁻¹))

theorem denseRange {X : Type*} [AddCommGroup X] [TopologicalSpace X] (φ : (ι → Adele F) →+ X) (c : Continuous φ) (d : DenseRange φ)
    (h : ∀ b, (∀ y, (∀ r : Adele F, φ (r • y) = 0) → rat b ⬝ᵥ y = 0) → b = 0) : DenseRange fun a => φ (rat a) := by
  refine (d.dense_image c fun x => mem_closure (H := (φ.comp rat).range.comap φ) (fun a => ⟨a, rfl⟩) fun b k => ?_).mono (Set.image_preimage_subset ..)
  obtain rfl := h b fun y z => eq_zero_of_psi fun r => by simpa using k (r • y) ⟨0, by simp [z]⟩
  simp

end SteinbergRankThree.Kronecker
