import Gln.GaussianModel.RationalPoints.SquareVolumes.RankAndHeight
import Gln.GaussianModel.RationalPoints.SquareVolumes.CurveIndependence
import Gln.GaussianModel.RationalPoints.SquareVolumes.ProductVolumes
import Gln.GaussianModel.RationalPoints.SharpPoints.Subrepresentation
import Gln.GaussianModel.RationalPoints.Duality.CompactOperators

noncomputable section
namespace GaussianFoundations.Points.Square
open Filter Topology Point Sum ComplexConjugate
open scoped InnerProductSpace
variable {k : Type} [Field k] [Ground k] {L L' : Lin} [World L] [World L'] [Module k L.M] [Scalars k L] [Module k L'.M] [Scalars k L'] {Z : Flow}

theorem hodge [Sheaves L] [Places L] {c : Curve L Z} [c.C.toClass.HasScalars k] [c.Spectral] [c.spectrum.Growth] (Λ : Flat c L') [Λ.emb.KeepsScalars k]
    {X : Type*} (R : X → Point k L') (s : ∀ x, (R x).Sharp) (t : ∀ x, Λ.Continuous (R x)) (move : ∀ z x, ∃ y, R y = Λ.move (.const z) (R x)) :
    (Λ.rep k).Hodge c.spectrum (fun x => Λ.cls (R x)) fun a b c d => Ω Λ (R a) (R b) (R c) (R d) := by
  have h (x) : SharpOver Λ (R x) := ⟨s x, (t x).mem _⟩
  refine ⟨fun P Q B ψ m pos => ?_, fun _ _ _ _ => Ω_swap (h _) (h _) (h _) (h _), fun _ _ _ _ => Ω_symm (h _) (h _) (h _) (h _), fun z P P' Q Q' => ?_,
    fun a b c d a' b' c' d' => Ω_mul (R := fun i j => R (![![a, b], ![c, d], ![a', b'], ![c', d']] i j)) fun _ _ => h _⟩
  · have b := Zeros.flowTestFunctions.isBdd m
    refine (defect_nonneg (fun j => t (P j)) (fun j => t (Q j)) ⟨.of_mem (Zeros.Spectrum.Growth.lie c.spectrum) m, pos⟩ b.compact (fun _ => s _) (fun _ => s _) B).trans_eq ?_
    simp only [defect, cross, index, c.spectrum.energy_eq_traceSq b, UnitaryFlowRepresentation.op_inner _ b, Λ.pairing_move _ (t _).toOver (t _), Λ.inner_cls (s _).isBundleLine (t _),
      Finset.sum_add_distrib, Complex.add_re, add_assoc, Flow.Seq.lim_const, Complex.real_smul, Complex.ofReal_mul, mul_assoc, mul_left_comm (ψ _ : ℂ)]
  · obtain ⟨T, e⟩ := move z Q
    obtain ⟨T', e'⟩ := move z Q'
    refine ⟨T, T', ?_⟩
    rw [e, e']
    exact ⟨Λ.cls_move _ (t _).toOver, Λ.cls_move _ (t _).toOver, Ω_tr (h _) (h _) (h _) (h _) _⟩

variable [Integers.Large L] {Θ : Integers.Theta L} {N : Integers.Cover Θ Z} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (h : H1 k N H)
  (C : CurveOf k N) (Λ : Flat C.c L') [Λ.emb.KeepsScalars k]

theorem isCup {ω : H →ₗ[ℂ] H →ₗ[ℂ] ℂ} {ε : ℝ} (sign : ε = 1 ∨ ε = -1) (alternating : ∀ v, ω v v = 0)
    (eq : ∀ (R : Fin 4 → Point k L') (u : Fin 4 → H), (∀ j, (R j).Sharp ∧ Λ.Continuous (R j) ∧ Λ.cls (R j) = h.embed C Λ (u j)) →
      Ω Λ (R 0) (R 1) (R 2) (R 3) = ε * conj (ω (u 0) (u 1)) * ω (u 2) (u 3)) : h.IsCup ω ε := by
  refine ⟨sign, alternating, fun C' e S g n P Q u v s sub dis p q => ?_⟩
  obtain ⟨K, _, ⟨Γ⟩⟩ := Limit.exists_power C'.L'
  obtain ⟨_, _, _⟩ := Γ.exists_scalars k
  let Λ' : Flat C'.c K := ⟨Γ⟩
  have : Λ'.emb.KeepsScalars k := inferInstanceAs (Γ.emb.KeepsScalars k)
  let R r := Sum.elim (P r) (Q r)
  have sharp : ∀ j, h.Sharp (R · j) (Sum.elim u v j) := Sum.forall.2 ⟨p.sharp, q.sharp⟩
  choose U t a using fun j => (sharp j).exists_limit C Λ
  choose U' t' a' using fun j => (sharp j).exists_limit C' Λ'
  have i (j l) : (U j).pairing (U l) = ⟪Sum.elim u v j, Sum.elim u v l⟫_ℂ := by rw [← Λ.inner_cls (a j).1.isBundleLine (a l).2.1, (a j).2.2, (a l).2.2, LinearIsometry.inner_map_map]
  have i' (j l) : (U' j).pairing (U' l) = ⟪Sum.elim u v j, Sum.elim u v l⟫_ℂ := by
    rw [← Λ'.inner_cls (a' j).1.isBundleLine (a' l).2.1, (a' j).2.2, (a' l).2.2, LinearIsometry.inner_map_map]
  have alg (C : CurveOf k N) (r j) : C.c.Alg ((R r j).hom C.φ.toHom line) := by rw [hom_apply]; exact C.alg (((sharp j).mem r).mem _)
  have far {P : Fin n → Point k L} (d : OnDistinctSites P) : OnDistinctSites fun j => (P j).hom C'.φ.toHom := fun _ _ n => (d n).imp fun _ o => by simpa using o
  obtain ⟨w₀, lim⟩ := exists_tendsto (Λ := Λ') e s sub dis (alg C') (fun r => by simpa [R] using ⟨p.on r, q.on r⟩) (fun r => ⟨far (p.indep r), far (q.indep r)⟩)
    (fun j => (sharp j).seq_hom C') t'
  obtain ⟨T, x⟩ := exists_transfer Λ' Λ
  obtain ⟨T', x'⟩ := exists_transfer Λ Λ'
  have y (a : k) : Λ.To (fun _ => C.φ (scalar L a)) (scalar _ a) := by simpa using Λ.to_scalar a
  have y' (a : k) : Λ'.To (fun _ => C'.φ (scalar L a)) (scalar _ a) := by simpa using Λ'.to_scalar a
  have m (j) : SharpOver Λ (U j) := ⟨(a j).1, _, t j, (alg C · j)⟩
  have m' (j) : SharpOver Λ' (U' j) := ⟨(a' j).1, _, t' j, (alg C' · j)⟩
  simp only [hom_apply] at t t'
  have same (j l j' l') := (Transfer.Ω_eq (fun a => x (y a) (y' a)) T' (fun a => x' (y' a) (y a)) m' m (fun j => x (t j) (t' j)) (fun j => x' (t' j) (t j))
    (fun j => by rw [i, i']) j l j' l').trans (eq _ _ fun b => a (![j, l, j', l'] b))
  refine ⟨w₀, fun w l w' l' => ⟨_, fun r => Set.ext fun _ => mem_unpacked e.f, ?_⟩⟩
  have norm (u : H) : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
  have := lim w l w' l'
  simp only [same, i', norm, hom_apply] at this
  exact this

end GaussianFoundations.Points.Square
