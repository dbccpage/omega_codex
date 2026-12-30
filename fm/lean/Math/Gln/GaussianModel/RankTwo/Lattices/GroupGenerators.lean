import Gln.GaussianModel.RankTwo.Lattices.Overgroups.RationalSlopes

namespace RankTwoForms.Lattices
open Overgroups
variable {S : Submonoid G}

theorem mem_of_upper (u : ∀ x, upper x ∈ S) (q : quarter ∈ S) (g) : g ∈ S := by
  have l x : lower x ∈ S := by convert mul_mem (mul_mem (mul_mem (mul_mem q (u (-x))) q) q) q using 1; entries []
  obtain ⟨a, b, c, d, rfl⟩ := exists_elementary g
  exact mul_mem (mul_mem (mul_mem (l a) (u b)) (l c)) (u d)

def Alien (h : G) : Prop := ((∃ i j, (h i j).1 ∉ Set.range toArch) ∧ ∃ i j, ((h * fricke) i j).1 ∉ Set.range toArch) ∨
  (h ≠ 1 ∧ ∀ i j, (h i j).1 = ((1 : G) i j).1)

theorem alien_iff {h : G} : Alien h ↔ (∀ γ, h * ofInt γ ∉ rational) ∨ (h ≠ 1 ∧ ∀ i j, (h i j).1 = ((1 : G) i j).1) := by
  simp only [Alien, ← not_forall, ← mem_rational]
  refine or_congr_left ⟨fun ⟨a, b⟩ γ m => ?_, fun k => ⟨by simpa using k 1, k .fricke⟩⟩
  obtain ⟨δ, k, e | e⟩ := mem_Γ.1 (ofInt_mem γ⁻¹)
  · exact a (by simpa [e] using mul_mem m (ofSL_mem_rational δ))
  · exact b (by simpa [eq_mul_inv_of_mul_eq e, fricke_inv] using mul_mem m (ofSL_mem_rational (-δ)))

theorem Alien.inv {h : G} : Alien h → Alien h⁻¹ := by
  simp only [Alien, ← not_forall, ← mem_rational, inv_mem_iff, inv_ne_one]
  refine .imp (.imp_right (mt fun m => ?_)) (by simp only [inv_entries, Fin.forall_fin_two]; simp; tauto)
  simpa [fricke_inv, ← mul_assoc] using mul_mem (conj_mem_rational (inv_mem m)) (ofSL_mem_rational (-1))

theorem exists_finite_meeting_proper_oversemigroups : ∃ X : Finset G, (∀ h ∈ X, Alien h) ∧
    ∀ S : Submonoid G, IsClosed (S : Set G) → (∀ γ, ofInt γ ∈ S) → (∀ h ∈ X, h ∉ S) → ∀ h ∈ S, h ∈ Set.range ofInt := by
  obtain ⟨t, o, r⟩ : ∃ t : ℝ, 2 < t ∧ algebraMap ℝ Arch t ^ 2 ∉ Set.range toArch := by
    obtain ⟨v⟩ : Nonempty (NumberField.InfinitePlace Fld) := inferInstance
    have : Countable Fld := Finsupp.Countable.of_moduleFinite (R := ℚ)
    obtain ⟨t, n, o⟩ := ((Set.countable_range fun x => √‖toArch x v‖).dense_compl ℝ).exists_gt 2
    exact ⟨t, o, fun ⟨x, e⟩ => n ⟨x, by simp only [e]; simpa using Real.sqrt_sq (by linarith)⟩⟩
  set z := algebraMap ℝ Arch t
  have k : ∀ Λ ∈ ((↑) '' (normaliser : Set G) : Set Lat) \ {((1 : G) : Lat)}, ∃ h, Alien h ∧ Λ = h := by
    rintro _ ⟨⟨h, m, rfl⟩, n⟩
    by_cases! r : ∃ γ, h * ofInt γ ∈ rational
    · obtain ⟨δ, r⟩ := r
      obtain ⟨γ, e⟩ := exists_level (mul_mem m (Γ_le (ofInt_mem δ))) r
      exact ⟨_, .inr ⟨fun k => n (by simp [← k]), e⟩, by simp⟩
    · exact ⟨h, alien_iff.2 (.inl r), rfl⟩
  choose! f a e using k
  refine ⟨((finite_arch fun j k => Set.finite_singleton (!![z⁻¹, 0; 0, z] j k)).union ((finite_normaliser.sdiff (t := {((1 : G) : Lat)})).image f)).toFinset, ?_⟩
  simp only [Set.Finite.mem_toFinset]
  refine ⟨?_, fun S c i n h m => by_contra fun u => ?_⟩
  · rintro h (m | ⟨Λ, m, rfl⟩)
    swap; exact a Λ m
    have d : (h 1 1).1 = z := m 1 1
    refine .inl ⟨⟨1, 1, fun ⟨x, e⟩ => r ⟨x ^ 2, by rw [map_pow, e, d]⟩⟩, 1, 0, fun ⟨x, e⟩ => r ⟨x ^ 2 * (auxMu : Fld)⁻¹, ?_⟩⟩
    rw [map_mul, map_pow, e, mul_entry]; simp [d, mul_pow, root_sq, mul_assoc, ← map_mul]
  have s h (m : h ∈ S) : Slope h := by_contra fun s =>
    have ⟨g, m, e⟩ := exists_diagonal i m s c (z := z) (fun _ => by simpa [z] using o.le.trans (le_abs_self t)) r
    n g (.inl e) m
  have k : ↑h ∈ ((↑) '' (normaliser : Set G) : Set Lat) \ {((1 : G) : Lat)} :=
    ⟨⟨h, mem_normaliser c i s m, rfl⟩, fun e => u (by simpa using mk_eq_mk.1 (Eq.symm e))⟩
  obtain ⟨γ, e⟩ := mk_eq_mk.1 (e _ k)
  exact n _ (.inr ⟨_, k, e.symm⟩) (mul_mem m (i γ))

end RankTwoForms.Lattices
