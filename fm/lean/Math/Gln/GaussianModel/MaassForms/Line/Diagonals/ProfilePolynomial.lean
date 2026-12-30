import Gln.GaussianModel.MaassForms.Line.Diagonals.ProductReduction
import Gln.GaussianModel.MaassForms.Line.Diagonals.Groups

noncomputable section
namespace Maass.Line.Diagonals
open GaussianFoundations Adic Filter Topology Polynomial Module Function Quadratic
variable {ℓ : ℕ} [Fact ℓ.Prime] {σ : Scale} {r : σ → ℤ} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E] {F : Quadratic ℓ E}

section
variable {R : Type} [CommRing R] [Algebra E R] {x y z p : R} {m n n' : (Fin 2 → ℚ) →₀ ℕ} {a b c : Fin 2 → ℚ} {u v : E}

variable (F) in
def point (x y : R) (a b : Fin 2 → ℚ) : Ideal R := .span {x - algebraMap E R (F.pos a), y - algebraMap E R (F.pos b)}

theorem mem_span_zeros (h : ∀ a b, n a ≠ 0 → n' b ≠ 0 → p ∈ point F x y a b ^ (n a + n' b)) :
    p ∈ Ideal.span {aeval x (F.zeros n), aeval y (F.zeros n')} := by
  have s {x q : R} {n : (Fin 2 → ℚ) →₀ ℕ} (h : ∀ a, n a ≠ 0 → p ∈ Ideal.span {q, aeval x ((X - C (F.pos a)) ^ n a)}) :
      p ∈ Ideal.span {aeval x (F.zeros n), q} := by
    rw [zeros, map_finsuppProd]
    exact mem_span_prod (fun a _ b _ h => (pairwise_coprime_X_sub_C F.pos_injective h).pow.map (aeval x : E[X] →ₐ[E] R).toRingHom)
      fun a m => Ideal.span_pair_comm.le (h a (by simpa using m))
  refine s fun a i => s fun b j => ?_
  have := h a b i j
  rw [point, Ideal.span_insert] at this
  simpa [Ideal.span_insert, Ideal.span_singleton_pow] using Ideal.sup_pow_add_le_pow_sup_pow this

theorem zeros_mem_point (e : z = u • x + v • y) (h : F.pos c = u * F.pos a + v * F.pos b) : aeval z (F.zeros m) ∈ point F x y a b ^ m c := by
  refine Ideal.mem_of_dvd _ (_root_.map_dvd _ (F.zeros_dvd_iff.1 dvd_rfl c)) ?_
  rw [map_pow]
  exact Ideal.pow_mem_pow (Ideal.mem_span_pair.2 ⟨algebraMap E R u, algebraMap E R v, by simp [e, h, Algebra.smul_def]; ring⟩) _

theorem zeros_mem_span (u v : E) (e : z = u • x + v • y)
    (h : ∀ a b, n a ≠ 0 → n' b ≠ 0 → ∃ c, F.pos c = u * F.pos a + v * F.pos b ∧ n a + n' b ≤ m c) :
    aeval z (F.zeros m) ∈ Ideal.span {aeval x (F.zeros n), aeval y (F.zeros n')} :=
  mem_span_zeros fun a b i j => let ⟨_, h, l⟩ := h a b i j; Ideal.pow_le_pow_right l (zeros_mem_point e h)
end

variable {k : Lin} [Tensor k] [Complete k] {𝒜 : Adic σ E k} {T T' : Frame k (Shift ℓ) (Plane ℓ)} {A B D D' : Div ℓ} {α : Profile (Shift ℓ)}

theorem form_ne_zero (f : E) {g : E[X]} (h : g ≠ 0) : aeval (ζ E - f • ζ' E) g ≠ 0 := fun e => by
  replace e := congrArg ((aeval (0 : E[X]) : E[X][X] →ₐ[E[X]] E[X]).restrictScalars E) e
  rw [← aeval_algHom_apply] at e; simp [ζ, ζ', h] at e

namespace Pair
variable (P : Pair r F 𝒜 T T')

abbrev lines (f : F.Circle) (α : Profile (Shift ℓ)) : σ → E[X] :=
  eqn r F (fun i => shift (shift.symm (P.g i) - f • shift.symm (P.g' i))) (α.about 0)

theorem margin (h : Margin α A B) (i) :
    aeval (ζ E) (eqn r F P.g B i) ∈ Ideal.span {aeval (ζ E - (1 : F.Circle).mult • ζ' E) (P.lines 1 α i), aeval (ζ' E) (eqn r F P.g' A i)} := by
  refine zeros_mem_span 1 1 (by simp) fun a b m n => ⟨a + b, by simp, ?_⟩
  replace m := of_orders_ne_zero m
  replace n := of_orders_ne_zero n
  rw [orders_of_mem (add_mem m.1 n.1)]; apply Nat.le_floor
  grw [Nat.cast_add, orders_le, orders_le, ← add_mul]; gcongr
  obtain ⟨u, e⟩ := shift.surjective (P.g i)
  obtain ⟨v, e'⟩ := shift.surjective (P.g' i)
  simp only [← e, ← e', Homeomorph.symm_apply_apply, one_smul, shift_smul_apply, about_apply] at m n ⊢
  convert h _ _ m.2 n.2 using 2; simp; abel

structure Cuts (ψ : Profile F.Affine) (π : σ → E[X][X]) (n : σ → ℕ) : Prop where
  ne_zero (i) : π i ≠ 0
  total (i) : π i ∈ total E (ζ E) (ζ' E) (n i)
  mass : HasMass ℓ r n ψ.mass
  order : ∃ c : ℝ, ∀ i, ∀ a ∈ disc ℓ (r i), ∀ b ∈ disc ℓ (r i), ∃ j : ℕ,
    ψ.about ((P.g' i)⁻¹ • addr ℓ b) ((P.g i)⁻¹ • addr ℓ a) * σ.N i ≤ j + c ∧ π i ∈ point F (ζ E) (ζ' E) a b ^ j

theorem cuts_lines (f : F.Circle) (α) :
    P.Cuts (extend f α) (fun i => aeval (ζ E - f.mult • ζ' E) (P.lines f α i)) fun i => (P.lines f α i).natDegree := by
  refine ⟨fun i => form_ne_zero _ monic_eqn.ne_zero, fun i => aeval_mem_total (form_mem_total _) _,
    by simpa using HasMass.eqn F P.level _ (α.about 0), 1, fun i a m b n =>
      ⟨_, ?_, zeros_mem_point (u := 1) (v := -f.mult) (c := a - f • b) (by module) (by rw [map_sub, f.pos_smul]; ring)⟩⟩
  rw [orders_of_mem (sub_mem m (by simpa))]
  obtain ⟨u, e⟩ := shift.surjective (P.g i)
  obtain ⟨v, e'⟩ := shift.surjective (P.g' i)
  refine le_of_eq_of_le ?_ (Nat.lt_floor_add_one _).le
  simp only [← e, ← e', Homeomorph.symm_apply_apply, shift_smul_apply, about_apply, about_extend_apply, shift_inv, shift_smul, map_sub, f.addr_smul,
    smul_add, smul_neg]
  congr 3; abel

theorem exists_cuts (ψ) : ∃ π n, P.Cuts ψ π n := by
  rw [← sum_extend_slice ψ (finite_slice ψ).coe_toFinset.ge]
  refine Finset.sum_induction _ (∃ π n, P.Cuts · π n) ?_ ?_ fun f _ => ⟨_, _, P.cuts_lines f _⟩
  · rintro ψ φ ⟨π, n, a, b, c, d, h⟩ ⟨π', n', a', b', c', d', h'⟩
    refine ⟨π * π', n + n', fun i => mul_ne_zero (a i) (a' i), fun i => mul_mem_total (b i) (b' i), ψ.mass_add φ ▸ c.add c', d + d', fun i a m b n => ?_⟩
    obtain ⟨j, l, h⟩ := h i a m b n
    obtain ⟨j', l', h'⟩ := h' i a m b n
    exact ⟨j + j', by rw [Divisor.about_add, Divisor.add_apply, Nat.cast_add]; linarith, by rw [pow_add]; exact Ideal.mul_mem_mul h h'⟩
  · rw [← (extend (1 : F.Circle) 0).mass_eq_zero.1 (by simp)]; exact ⟨_, _, P.cuts_lines ..⟩

end Pair
end Maass.Line.Diagonals
