import Gln.GaussianModel.SteinbergForms.Definite.FarClasses.MeanProduct

noncomputable section
namespace SteinbergForms.Definite.Far
open GaussianFoundations Filter Topology Matrix Crossing

theorem eventually_forall {I V V' : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V'] [Module ℂ V'] (𝓕 : Filter I) (l : I → V →ₗ[ℂ] V') (y : I → V') :
    ∀ᶠ w in 𝓕, ∀ x (c : ℂ), (∀ᶠ w in 𝓕, l w x = c • y w) → l w x = c • y w := by
  obtain ⟨κ, t, -, span, i⟩ := exists_linearIndependent' ℂ fun z : {z : V × ℂ // ∀ᶠ w in 𝓕, l w z.1 = z.2 • y w} => z.1
  have := i.finite
  filter_upwards [eventually_all.2 fun k => (t k).2] with w h x c e
  exact LinearMap.eqOn_span (f := l w ∘ₗ .fst ℂ V ℂ) (g := (LinearMap.snd ..).smulRight (y w)) (Set.forall_mem_range.2 h) (span.ge (Submodule.subset_span ⟨⟨(x, c), e⟩, rfl⟩))

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} {U : Wide} {H : Classes U C} {𝓘 : Pool U} {e : LeafGroup → ℝ} {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
  {P : SplitPrime D p} {P' : SplitPrime D p'} {z z' : C.Z}

variable (𝓘 e) in
def Pool.gram (x y : 𝓘.I) : ℂ := corr (𝓘.φ x) (act e (𝓘.φ y)) 1 1

variable (𝓘 e) in
structure Pool.Seen : Prop where
  isForm (y) : IsForm (𝓘.a y) (act e (𝓘.φ y))
  act_smul (h : U.group) (y g) : act e (𝓘.φ (h • y)) g = act e (𝓘.φ y) (g * h)
  ne : ∃ x y, 𝓘.gram e x y ≠ 0

variable (H 𝓘) in
structure Vectors where
  Z : 𝓘.I → Fin H.r → ℂ
  l : 𝓘.I → (Fin H.r → ℂ) →ₗ[ℂ] ℂ
  fixed {u : pairs U C} (x) : u.1.1 = 1 → H.ρ u *ᵥ Z x = Z (toGroup u • x)

def Vectors.val (V : Vectors H 𝓘) (x y : 𝓘.I) (u : pairs U C) : ℂ := V.l x (H.ρ u *ᵥ V.Z ((toGroup u)⁻¹ • y))

theorem Vectors.val_eq (V : Vectors H 𝓘) {x y} {u v : pairs U C} (h : u.1.1 = v.1.1) : V.val x y u = V.val x y v := by
  obtain ⟨k, rfl⟩ := mul_left_surjective v u
  rw [val, map_mul, ← mulVec_mulVec, V.fixed _ (u := k) (by simpa using h), smul_smul]; simp [val]

namespace FarClasses
variable (seen : 𝓘.Seen e) {A : FarClasses H 𝓘 e P z} {B : FarClasses H 𝓘 e P' z'} {j : Fin 2} {u : pairs U C}
include seen

variable (A) in
include A in
theorem formMeanProduct_eq_gram (eq : u.1.1 = (z ^ j.1)⁻¹) (x y) : corr (𝓘.φ x) (act e (𝓘.φ y)) (offset P j) (offset P j) = 𝓘.gram e (toGroup u • x) (toGroup u • y) := by
  have m : (u.1.1, offset P j) ∈ C.pairs := by simpa [eq, offset] using pow_mem A.artin j.1
  rw [meanProduct_eq_of_det_eq (𝓘.isForm x) (seen.isForm y) (h := offset P j) (h' := u.1.2) ((C.W.artin _).unique m u.2.1)]
  simp [Pool.gram, corr, 𝓘.φ_smul, seen.act_smul]

variable (agree : A.Agree (B.far · 0))
include agree

theorem exists_factor (eq : u.1.1 = (z ^ j.1)⁻¹) : ∃ t > (0 : ℝ), t ^ 2 * B.κ = (p ^ j.1) ^ m * A.κ ∧
    ∀ᶠ w in atTop, ∀ x, H.ρ u *ᵥ A.far w j x = (t : ℂ) • B.far w 0 (toGroup u • x) := by
  obtain ⟨t, pos, h⟩ := agree j u eq
  refine ⟨t, pos, ?_, eventually_all.2 h⟩
  obtain ⟨w, h, a, b⟩ := ((eventually_all.2 h).and (A.gram.and B.gram)).exists
  obtain ⟨x, y, ne⟩ := seen.ne
  have := H.dot_act u (A.far w j ((toGroup u)⁻¹ • x)) (A.far w j ((toGroup u)⁻¹ • y))
  rw [h, h, a, A.formMeanProduct_eq_gram seen eq, map_smulₛₗ, map_smulₛₗ, LinearMap.smul_apply, b, B.formMeanProduct_eq_gram seen (j := 0) (u := 1) (by simp)] at this
  simp only [map_one, one_smul, smul_inv_smul, cross_self, Complex.conj_ofReal, RingHom.id_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, Fin.val_zero, pow_zero, one_pow, mul_one] at this
  exact mul_right_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.2 n_ne_zero) ne) (by linear_combination this)

theorem eventually_fixed (eq : u.1.1 = 1) (x) : ∀ᶠ w in atTop, H.ρ u *ᵥ B.far w 0 x = B.far w 0 (toGroup u • x) := by
  obtain ⟨s, ps, es, a⟩ := exists_factor seen agree (j := 0) (u := 1) (by simp)
  obtain ⟨t, pt, et, b⟩ := exists_factor seen agree (j := 0) (u := u) (by simpa)
  obtain rfl : s = t := (sq_eq_sq₀ ps.le pt.le).1 (Complex.ofReal_injective (by simpa using mul_right_cancel₀ B.κ_ne (es.trans et.symm)))
  filter_upwards [a, b] with w a b
  simp only [map_one, one_mulVec, one_smul] at a
  exact smul_right_injective _ (Complex.ofReal_ne_zero.2 ps.ne') (by simpa only [a, mulVec_smul] using b x)

theorem eventually_dot (eq : u.1.1 = z⁻¹) {x y b c} (hx : HasTrace P c (𝓘.φ x)) (hy : HasTrace P b (act e (𝓘.φ y))) :
    ∀ᶠ w in atTop, H.dot (B.far w 0 (toGroup u • x)) (H.ρ u *ᵥ B.far w 0 y) = b * 𝓘.gram e (toGroup u • x) (toGroup u • y) * B.κ := by
  replace eq : u.1.1 = (z ^ (1 : Fin 2).1)⁻¹ := by simpa
  obtain ⟨s, ps, es, a⟩ := exists_factor seen agree (j := 0) (u := 1) (by simp)
  obtain ⟨t, pt, et, k⟩ := exists_factor seen agree eq
  have root : 0 < √p := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos p))
  obtain rfl : t = √p ^ m * s := (sq_eq_sq₀ pt.le (by positivity)).1 <| Complex.ofReal_injective <| mul_right_cancel₀ B.κ_ne <| by
    rw [mul_pow, pow_right_comm, Real.sq_sqrt p.cast_nonneg]; simp [mul_assoc, es, et]
  filter_upwards [a, k, A.gram] with w a k g
  simp only [map_one, one_mulVec, one_smul] at a
  have := H.dot_act u (A.far w 1 x) (A.far w 0 y)
  rw [g, k, a, mulVec_smul, map_smulₛₗ, map_smulₛₗ, LinearMap.smul_apply, show offset P (0 : Fin 2) = 1 by simp [offset]] at this
  rw [← A.formMeanProduct_eq_gram seen eq]
  simp only [Complex.conj_ofReal, RingHom.id_apply, smul_eq_mul, Fin.val_one, Fin.val_zero] at this ⊢
  refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (mul_pos ps pt).ne') ?_
  simp only [Fin.val_zero, pow_zero, one_pow, one_mul] at es
  rw [mul_assoc A.κ, meanProduct_offset_of_hasTrace (𝓘.isForm x) (seen.isForm y) hx hy, ← es] at this
  push_cast at this ⊢; linear_combination this

theorem exists_vectors : ∃ V : Vectors H 𝓘, ∀ {p} [Fact p.Prime] {P : SplitPrime D p} {z} {A : FarClasses H 𝓘 e P z}, A.Agree (B.far · 0) →
    (∀ x, HasTrace P (𝓘.a x P.place) (𝓘.φ x) ∧ HasTrace P (𝓘.a x P.place) (act e (𝓘.φ x))) → ∀ x y {u : pairs U C}, u.1.1 = z⁻¹ → V.val x y u = 𝓘.a y P.place * 𝓘.gram e x y := by
  let l (w y) := (mulVecBilin ℂ ℂ (m := Fin H.r)).flip (B.far w 0 y)
  obtain ⟨w, h⟩ := (eventually_all.2 fun x => eventually_all.2 fun y => (eventually_forall atTop (l · x) (B.far · 0 y)).and
    (eventually_forall atTop (fun w => H.dot (B.far w 0 x) ∘ₗ l w y) fun _ => B.κ)).exists
  refine ⟨⟨B.far w 0, fun x => B.κ⁻¹ • H.dot (B.far w 0 x), fun {u} x eq => ((h x _).1 (H.ρ u) 1 ?_).trans (one_smul ..)⟩, fun agree trace x y u eq => ?_⟩
  · simpa only [one_smul] using! eventually_fixed seen agree eq x
  refine (inv_mul_eq_iff_eq_mul₀ B.κ_ne).2 (((h x _).2 (H.ρ u) _ ?_).trans (mul_comm ..))
  simpa only [smul_inv_smul, ← 𝓘.a_smul (toGroup u)⁻¹ y] using! eventually_dot seen agree eq (trace ((toGroup u)⁻¹ • x)).1 (trace ((toGroup u)⁻¹ • y)).2

end FarClasses
end SteinbergForms.Definite.Far
