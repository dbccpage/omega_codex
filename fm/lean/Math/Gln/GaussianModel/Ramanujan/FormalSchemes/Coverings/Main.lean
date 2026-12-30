import Gln.GaussianModel.Ramanujan.FormalSchemes.Coverings.Germs
import Gln.GaussianModel.Ramanujan.FormalSchemes.FrobeniusRoots.Main
import Gln.GaussianModel.Ramanujan.Laminations.Symbols.Defs

namespace RamanujanBound.Formal

open Filter TensorProduct Variety Space

variable {k : Type} [Field k] {p : ℕ} {𝔛 : Space k p} {Γ : Type} [Group Γ]

namespace Cover

variable {M : 𝔛.Model} (C : M.X.Covering Γ) {Λ : Type} [Ring Λ] (ρ : Γ →* Λ) (e : C.I = M.I)

noncomputable def system : 𝔛.LocalSystem Λ where
  move x y := ρ.toHomUnits (link C (M.pt x) (M.pt y))
  move_mul x := ((M.continuous_pt.tendsto x).eventually (link_mul C _)).mono fun y h =>
    ((M.continuous_pt.tendsto y).eventually h).mono fun z h => by rw [← map_mul, h (e.le.trans (pt_mem M z))]

variable [Fact p.Prime] [CharP k p] [IsAlgClosed k] [Algebra k Λ]

theorem nonempty_factorisation {g : M.X.G} {c : M.X.Form} (h : (system C ρ e).Factors (M.weight g) (M.weight (c.deg - g)) (M.ring c.val)) :
    Nonempty (C.Factorisation ρ c) := by
  obtain ⟨n, ψ, φ, hψ, hφ, h⟩ := h
  let Ψ (i) : Sections M Γ Λ := fun y γ => .C (ρ γ) * ψ i y
  let Φ (i) : Sections M Γ Λ := fun y γ => φ i y * .C (ρ γ⁻¹)
  have hΨ (i) : IsSection C g (Ψ i) := fun x γ => by
    simpa [Ψ, system, mul_assoc] using (IsGermOver.const (ρ γ)).mul (hψ i x) (zero_add _)
  have hΦ (i) : IsSection C (c.deg - g) (Φ i) := fun x γ => by
    simpa [Φ, system, mul_assoc, ← map_inv] using (hφ i x).mul (.const (ρ γ⁻¹)) (add_zero _)
  choose f hf u using fun i => (hΨ i).exists_matches e
  choose f' hf' v using fun i => (hΦ i).exists_matches e
  have const (r : Λ) := Matches.const (C := C) (tmul_mem_constDeg M.X.one_mem r)
  refine ⟨n, g, f, f', hf, hf', fun δ i => ((u i).shift δ).unique ((const _).mul (u i) (zero_add _)) e fun y γ => ?_,
    fun δ i => ((v i).shift δ).unique ((v i).mul (const _) (add_zero _)) e fun y γ => ?_,
    (Matches.sum (fun i => (u i).mul (v i) (add_sub_cancel ..)) _).unique (.const (tmul_mem_constDeg c.mem 1)) e fun y γ => ?_⟩
  · simp only [mul_apply, toSections_apply]; simp [Ψ, mul_assoc]
  · simp only [mul_apply, toSections_apply]; simp [Φ, mul_assoc]
  · have (i : Fin n) : (Ψ i * Φ i) y γ = .C (ρ γ) * (ψ i y * φ i y * .C (ρ γ⁻¹)) := by rw [mul_apply]; simp [Ψ, Φ, mul_assoc]
    rw [sum_apply, Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum, ← Finset.sum_mul, h, ← scalar_left_comm, ← map_mul, ← map_mul]
    simp

end Cover

namespace Space

open Cover

variable [Fact p.Prime] [CharP k p] [IsAlgClosed k] [IsLocallyFinite k p]

theorem Full.lefschetz (full : 𝔛.Full) (M : 𝔛.GoodModel) (C : M.X.Covering Γ) (e : C.I = M.I) : C.Lefschetz := by
  refine ⟨fun {R Λ} _ _ _ _ f ρ hp ξ z => ?_⟩
  rw [ringChar.eq k p] at hp
  obtain ⟨x, l⟩ := exists_le_pt M.toModel (e.ge.trans z)
  obtain ⟨g, pos⟩ := M.exists_pos
  obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le pos.le
  obtain ⟨a, b, c, hc, ne, n, ψ, φ, hψ, hφ, h⟩ := full.exists_factors hp f (system C ρ e) x (K := K) (by omega)
  obtain ⟨s, hs, t, ht, eq⟩ := exists_algebraic M.toModel M.weakLef (g := a • g + b • g) (c := c) (by simpa [hK] using hc) x
  refine ⟨⟨_, t, ht⟩, mt (@l _) ?_, nonempty_factorisation C (f.toMonoidHom.comp ρ) e (g := a • g + s.deg)
    ⟨n, fun i y => ψ i y * 𝔛.scalar Λ (M.taylor y s.val), φ, fun i => ?_, fun i => ?_, fun y => ?_⟩⟩
  · simpa [M.mem_pt_iff ht, M.mem_pt, ← eq, ne] using hs
  · exact (hψ i).mul_right (fun _ => (IsGerm.taylor (M.ring_mem s.mem)).scalar) (by simp [hK])
  · rw [show M.weight _ = b * K by simp [hK]; ring]; exact hφ i
  · simp only [mul_assoc, ← scalar_left_comm, ← Finset.mul_sum, h, ← eq, map_mul]; rfl

theorem Full.isCarrier (full : 𝔛.Full) (M : 𝔛.GoodModel) (C : M.X.Covering Γ) (e : C.I = M.I) (small : C.Small) : C.IsCarrier :=
  ⟨M.projective, M.integral, e ▸ M.smooth, by convert M.weakLef, small, full.lefschetz M C e⟩

end Space

end RamanujanBound.Formal
