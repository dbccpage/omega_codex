import Gln.GaussianModel.MaassForms.Adelic.AdeleRing

noncomputable section
namespace Maass.Adelic
open Filter Topology Matrix Set
open scoped MatrixGroups Pointwise
attribute [-simp] Padic.eq_padicNorm
variable {p : ℕ} [Fact p.Prime]

theorem norm_div_prime_le_one {x : ℚ_[p]} : ‖x / p‖ ≤ 1 ↔ ‖x‖ < 1 := by
  rw [norm_div, div_le_one (norm_pos_iff.2 (NeZero.ne _))]; simpa using Padic.norm_le_pow_iff_norm_lt_pow_add_one x (-1)

theorem existsUnique_row {w a b c d : ℚ_[p]} (u : ‖w‖ = 1) (h : ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖c‖ ≤ 1 ∧ ‖d‖ ≤ 1) (e : ‖a * d - b * c‖ < 1)
    (n : ¬(‖a‖ < 1 ∧ ‖b‖ < 1 ∧ ‖c‖ < 1 ∧ ‖d‖ < 1)) :
    ∃! i : Option (Fin p), i.elim (‖c‖ < 1 ∧ ‖d‖ < 1) fun j => ‖a - w * j.1 * c‖ < 1 ∧ ‖b - w * j.1 * d‖ < 1 := by
  have l {x : ℚ_[p]} (h : ‖x‖ ≤ 1) : ∃ y : ℤ_[p], y = x := ⟨⟨x, h⟩, rfl⟩
  obtain ⟨⟨w, rfl⟩, ⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩, d, rfl⟩ := And.intro (l u.le) (h.imp l (And.imp l (And.imp l l)))
  have k (x : ℤ_[p]) : ‖(x : ℚ_[p])‖ < 1 ↔ x.toZMod = 0 := by rw [← RingHom.mem_ker, PadicInt.ker_toZMod]; exact PadicInt.mem_nonunits.symm
  replace u := u.not_lt
  simp only [← PadicInt.coe_natCast, ← PadicInt.coe_mul, ← PadicInt.coe_sub, k, map_sub, map_mul, map_natCast] at u e n ⊢
  generalize w.toZMod = w, a.toZMod = a, b.toZMod = b, c.toZMod = c, d.toZMod = d at u e n
  clear h k l
  by_cases z : c = 0 ∧ d = 0
  · exact ⟨none, z, by rintro (_ | j) <;> simp_all⟩
  obtain ⟨x, h⟩ : ∃ x, a - w * x * c = 0 ∧ b - w * x * d = 0 := by
    obtain z | z := not_and_or.1 z
    exacts [⟨a / (w * c), by grind⟩, ⟨b / (w * d), by grind⟩]
  refine ⟨some ⟨x.val, x.val_lt⟩, by simpa using h, ?_⟩
  rintro (_ | j) ⟨s, t⟩
  · exact (z ⟨s, t⟩).elim
  · obtain rfl : x = j.1 := by generalize (j.1 : ZMod p) = y at s t; grind
    simp [Nat.mod_eq_of_lt]

end Maass.Adelic
