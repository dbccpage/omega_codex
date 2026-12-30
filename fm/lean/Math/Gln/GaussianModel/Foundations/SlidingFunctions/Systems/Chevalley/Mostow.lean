import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Chevalley.Main

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Chevalley
open Matrix MvPolynomial

theorem mostow {G : Type} [Group G] {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℂ) (h : IsSemisimple ρ) :
    ∃ x : (Matrix (Fin n) (Fin n) ℂ)ˣ, ∀ p : MvPolynomial (Fin n × Fin n) ℂ, (∀ g, p.eval (fun i => (x.val * ρ g * x⁻¹.val) i.1 i.2) = 0) →
      ∀ g, p.eval (fun i => (x.val * ρ g * x⁻¹.val)ᴴ i.1 i.2) = 0 := by
  let ev (p : MvPolynomial (Fin n × Fin n) ℂ) (z : Matrix (Fin n) (Fin n) ℂ) := p.eval fun i => z i.1 i.2
  obtain ⟨F, sub, span⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian (Ideal.span {p | ∀ g, ev p (ρ g) = 0}))
  obtain ⟨ι, _, _, T, ⟨adj, bal⟩, c⟩ := exists_coef (G := Matrix (Fin n) (Fin n) ℂ)
    (fun T => (∀ z, (T z)ᴴ = T zᴴ) ∧ ∀ (S : Finset G) (g : S → _), Balanced g → Balanced fun s => T (g s)) ⟨by simp, fun _ _ _ => .one⟩
    (fun a b => ⟨⟨by simp [fromBlocks_conjTranspose, a.1, b.1], fun S g h => (a.2 S g h).blocks (b.2 S g h)⟩,
      by simp [conjTranspose_kronecker, a.1, b.1], fun S g h => (a.2 S g h).kronecker (b.2 S g h)⟩)
    (X := .range fun (i : Fin n × Fin n) z => z i.1 i.2) (by rintro _ ⟨i, rfl⟩; exact ⟨n, .id _, by simp, .entry i.1 i.2⟩)
    (F.finite_toSet.image ev) (by
      rintro _ ⟨p, -, rfl⟩
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨p, funext fun z => comp_aeval_apply _ (Pi.evalAlgHom ℂ (fun _ => ℂ) z) p⟩)
  obtain ⟨S, ⟨x, y, i, b⟩, a⟩ := ((Semisimple.harmonic h).and (eventually_adjoint fun g => T (ρ g))).exists
  have j := mul_eq_one_comm.1 i
  have cancel {a b : Matrix (Fin n) (Fin n) ℂ} (h : a * b = 1) (c : Matrix (Fin n) (Fin n) ℂ) : a * (b * c) = c := by rw [← mul_assoc, h, one_mul]
  have key (g) : Ideal.span F ≤ RingHom.ker (eval fun i : Fin n × Fin n => (y * (x * ρ g * y)ᴴ * x) i.1 i.2) := Ideal.span_le.2 fun p m => by
    obtain ⟨w, u, e⟩ := c _ ⟨p, m, rfl⟩
    obtain ⟨W, mem⟩ : ∃ W : Submodule ℂ (ι → ℂ), ∀ v, v ∈ W ↔ ∀ g, w ⬝ᵥ T (ρ g * y) *ᵥ v = 0 :=
      ⟨⨅ g, LinearMap.ker (dotProductBilin ℂ ℂ w ∘ₗ (T (ρ g * y)).mulVecLin), fun _ => Submodule.mem_iInf _⟩
    specialize a (T x) (T y)
    simp only [← map_mul, adj] at a
    have := (mem _).1 (a (bal _ _ b) W (fun g v m => (mem _).2 fun k => ?_) g (T x *ᵥ u) ((mem _).2 fun k => ?_)) 1
    · exact (e _).trans (by simpa [mul_assoc] using this)
    · simpa only [mulVec_mulVec, ← T.map_mul, ρ.map_mul, mul_assoc, cancel i] using (mem v).1 m (k * g)
    · simpa only [mulVec_mulVec, ← T.map_mul, mul_assoc, i, mul_one, e] using sub m k
  refine ⟨⟨x, y, j, i⟩, fun p z g => ?_⟩
  obtain ⟨q, e⟩ : ∃ q, ∀ z, ev q z = ev p (x * z * y) :=
    ⟨bind₁ (fun i => ∑ b, (∑ a, C (x i.1 a) * X (a, b)) * C (y b i.2)) p, fun z => (aeval_bind₁ _ _ p).trans (by simp [ev, mul_apply])⟩
  have : ev q _ = 0 := key g (span.le (Ideal.subset_span fun g => (e _).trans (z g)))
  rwa [e, mul_assoc y, cancel j, mul_assoc _ x, j, mul_one] at this

end GaussianFoundations.SlidingFunctions.Chevalley
