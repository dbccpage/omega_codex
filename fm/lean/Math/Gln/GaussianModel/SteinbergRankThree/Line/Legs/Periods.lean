import Gln.GaussianModel.SteinbergRankThree.Shimura.WeilGroup.Defs
import Gln.GaussianModel.MaassForms.TwoLegs.Square.Interpolation

noncomputable section
namespace SteinbergRankThree.Line.Frozen
open GaussianFoundations Filter Topology
open GaussianFoundations.Ideles (Place pnorm atFin)

variable {Z : Flow} {G U P : Subgroup Z} {F : Type} [Field F] [NumberField F] {v : Place F}

theorem pos_atFin (x) : Ideles.pos (atFin v x : Ideles.Class F) = -Real.log ‖x.1‖ := by
  rw [Ideles.pos_mk, Ideles.inorm_eq, Ideles.arch_eq_one_iff.2 fun _ => Ideles.inf_atFin _,
    finprod_eq_single _ v fun w h => by rw [← Ideles.fin_eq_ev, Ideles.fin_ne h, Units.val_one, norm_one],
    ← Ideles.fin_eq_ev, Ideles.fin_self, map_one, one_mul]

theorem exists_pos_atFin (x) : ∃ m : ℤ, Ideles.pos (atFin v x : Ideles.Class F) = m * Real.log (pnorm v) :=
  (Ideles.exists_norm_eq_zpow x.ne_zero).elim fun n e => ⟨-n, by simp [pos_atFin, e]⟩

theorem prime_eq {p q n : ℕ} {m : ℤ} (a : p.Prime) (b : q.Prime) (z : n ≠ 0) (e : n * Real.log p = m * Real.log q) : p = q := by
  lift m to ℕ using Int.cast_nonneg_iff.1 (nonneg_of_mul_nonneg_left (e ▸ by positivity) (Real.log_pos (x := q) (mod_cast b.one_lt)))
  have : (p : ℝ) ^ n = q ^ m := Real.log_injOn_pos (by simp [a.pos]) (by simp [b.pos]) (by simpa using e)
  exact (Nat.prime_dvd_prime_iff_eq a b).1 (a.dvd_of_dvd_pow (n := m) ((dvd_pow_self p z).trans (dvd_of_eq (mod_cast this))))

theorem real_mem (o : IsOpen (G : Set Z)) (t : ℝ) : Z.real t ∈ G :=
  ((IsClopen.preimage ⟨G.isClosed_of_isOpen o, o⟩ Z.continuous_real).eq_univ ⟨0, by simp⟩).ge (Set.mem_univ t)

theorem exists_pow_mem (o : IsOpen (G : Set Z)) (u : Z) : ∃ n : ℕ, n ≠ 0 ∧ u ^ n ∈ G := by
  obtain ⟨n, m, z⟩ := (((Maass.Legs.Square.recurrent u).frequently (o.mem_nhds G.one_mem)).and_eventually (eventually_ne_atTop 0)).exists
  exact ⟨n, z, (G.mul_mem_cancel_left (real_mem o _)).1 (Z.phase_apply (u ^ n) ▸ m)⟩

theorem conj_inertia {l : ℝ} (len : Z.HasLength P l) (le : P ≤ U) (n : G.relIndex U ≠ 0) (h : ∀ u ∈ P, u ∈ G → ∃ m : ℤ, Z.pos u = m * (G.relIndex U * l))
    {s g} (ms : s ∈ U) (mg : g ∈ P) (z : Z.pos g = 0) : ∃ a ∈ G, ∃ b ∈ P, b ∈ G ∧ Z.pos b = 0 ∧ s * g * s⁻¹ = a * b * a⁻¹ := by
  obtain ⟨u, mu : u ∈ P, rfl⟩ := len.mem
  have same {i j : ℕ} (a : i < G.relIndex U) (b : j < G.relIndex U) {w} (p : w ∈ P) (m : w ∈ G) (e : Z.pos w = (j - i) * Z.pos u) : i = j := by
    obtain ⟨k, d⟩ := h w p m
    have : (j - i : ℝ) = G.relIndex U * k := mul_right_cancel₀ len.pos.ne' (by linarith)
    exact (Nat.modEq_iff_dvd.2 ⟨k, mod_cast this⟩).eq_of_lt_of_lt a b
  have : (G.subgroupOf U).FiniteIndex := ⟨n⟩
  have onto := (Function.Injective.bijective_of_nat_card_le (f := fun j : Fin (G.relIndex U) => ((⟨u, le mu⟩ ^ j.1 : U) : U ⧸ G.subgroupOf U))
    (fun i j e => Fin.ext (same i.2 j.2 (mul_mem (inv_mem (pow_mem mu i)) (pow_mem mu j)) (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 e)) (by simp; ring)))
    (Nat.card_fin _).ge).2
  have coset {s} (m : s ∈ U) : ∃ j < G.relIndex U, (u ^ j)⁻¹ * s ∈ G :=
    (onto (⟨s, m⟩ : U)).elim fun j e => ⟨j, j.2, Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 e)⟩
  have inside {g} (m : g ∈ P) (z : Z.pos g = 0) : g ∈ G := by
    obtain ⟨j, lt, k⟩ := coset (le m)
    simpa [same lt (Nat.pos_of_ne_zero n) (mul_mem (inv_mem (pow_mem mu j)) m) k (by simp [z])] using k
  obtain ⟨j, -, k⟩ := coset (inv_mem ms)
  have p := mul_mem (mul_mem (inv_mem (pow_mem mu j)) mg) (pow_mem mu j)
  exact ⟨_, inv_mem k, _, p, inside p (by simp [z]), by simp [z], by group⟩

end SteinbergRankThree.Line.Frozen
