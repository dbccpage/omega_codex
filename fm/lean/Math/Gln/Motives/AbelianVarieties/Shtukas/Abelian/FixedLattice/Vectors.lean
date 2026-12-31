import Gln.Motives.AbelianVarieties.Shtukas.Abelian.FixedLattice.IntegralOperators
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.FixedLattice.Tensors
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Frames.Operators

set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Abelian.Fixed
open Filter Shtuka Speed TensorProduct Matrix _root_.ShtukaTheory.Abelian.Order Reference

variable {ℓ : ℕ} [Fact ℓ.Prime] {I : Index} [StateTheory] [ElementFunctorNoiseTheory] [HeightAverageLaws] {W : HeightedPlaceSystem} [W.HasShtukas] [W.HasSpeed]

section Abstract
variable {E O : Type} [Ring E] [Algebra ℤ_[ℓ] E] [Module.Free ℤ_[ℓ] E] [Module.Finite ℤ_[ℓ] E] [Ring O] [Algebra ℤ_[ℓ] O]
  {U : I → GalRep ℤ_[ℓ] E} {v : I → AlgebraicPrime} {tr : E →ₗ[ℤ_[ℓ]] ℤ_[ℓ]} {d : E →ₗ[ℤ_[ℓ]] E} {N : I → Submodule ℤ_[ℓ] E}
  {h : ℕ} {c₀ b c : ℝ} {T : Traced ℓ O} {H : Frames h c₀} {w : I → Weil h c₀} {F : I → O}
  (Θ : I → Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) O ≃ₐ[ℤ_[ℓ]] E)

def carry (P : I → Module.End ℤ_[ℓ] (Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) O)) (i : I) : Module.End ℤ_[ℓ] E :=
  (Θ i).toLinearMap ∘ₗ P i ∘ₗ (Θ i).symm.toLinearMap

@[simp] theorem carry_apply (P i z) : carry Θ P i z = Θ i (P i ((Θ i).symm z)) := rfl

theorem calculus (s : Shtuka.Small U tr) : Calculus fun P => Bounded W U v (carry Θ P) where
  mono h le := h.cast (fun _ _ => rfl) le
  add h k := (h.add k).cast (by simp) le_rfl
  mul h k := (h.mul s k).cast (by simp) le_rfl
  int h := (Bounded.int s h).cast (by simp) le_rfl

variable {Θ} (mem : ∀ i x, Θ i x ∈ N i ↔ Linear (H.D (w i)).F (F i) x) (form : ∀ i x y, tr (Θ i x * Θ i y) = T.form x y)
  (root : ∀ i, IsRoot (w i) (F i) (T.dag (F i)))
include mem form root

theorem ops (s : Shtuka.Small U tr) (g : Good U fun i => (v i).p) (hb : I.HasSize (fun i => (w i).p) b)
    (vec : ∀ y ∈ [fun i => intMat O (H.D (w i)).F, fun i => intMat O (H.V (w i)),
      fun i => scalar (HomologyBasisIndex (8 * h)) (F i), fun i => scalar (HomologyBasisIndex (8 * h)) (T.dag (F i))], VecAt W U v (b / 2) fun i => Θ i (y i)) :
    (IsSelfAdjointIntegralMap W U v tr N (carry Θ fun i => H.av T (w i) (F i)) (4 * h * b) ∧
      ∀ i, ∀ z ∈ N i, ∃ y, carry Θ (fun i => H.av T (w i) (F i)) i y = z) ∧
    ∃ P m s, IsSelfAdjointIntegralMap W U v tr N P s ∧ I.IntSize m s ∧ ∀ i, ∀ z ∈ N i, P i z = m i • z := by
  obtain ⟨into, k⟩ := operators T H w F root
  obtain ⟨e, m, t, hm, he, k⟩ := k b hb
  obtain ⟨b₁, b₂⟩ := k _ (calculus (W := W) (v := v) Θ s) fun y hy =>
    ((vec y hy).bounded s g).imp (·.cast (by simp) le_rfl) (·.cast (by simp) le_rfl)
  have op {P c} (l : ∀ i, IntoLinear T (H.D (w i)).F (F i) (P i)) (b : Bounded W U v (carry Θ P) c) :
      IsSelfAdjointIntegralMap W U v tr N (carry Θ P) c :=
    ⟨fun i z => (mem i _).2 ((l i).linear _), fun i y z => by
      simpa [← form i] using (l i).symm ((Θ i).symm y) ((Θ i).symm z), b⟩
  have lin {i z} (m : z ∈ N i) : Linear (H.D (w i)).F (F i) ((Θ i).symm z) := (mem i _).1 (by simpa)
  refine ⟨⟨op into b₁, fun i z m => ?_⟩, _, m, t, op (fun i => (he i).1) b₂,
    hm.congr (hm.pos.mono fun i p => (abs_of_pos p).symm), fun i z m => by simp [(he i).2 _ (lin m)]⟩
  obtain ⟨y, e⟩ := H.averageSection (ℓ := ℓ) 0 (x := (Θ i).symm z) (root i) ⟨0, by rw [(lin m).1, sub_self, smul_zero]⟩
    ⟨0, by rw [(lin m).2, sub_self, smul_zero]⟩
  rw [zero_smul, sub_eq_zero] at e
  exact ⟨Θ i (intMat O (H.u (w i) 0) * (Θ i).symm z * intMat O (H.u (w i) 1)), by
    rw [carry_apply, AlgEquiv.symm_apply_apply, Frames.av, e, AlgEquiv.apply_symm_apply]⟩

set_option maxHeartbeats 800000 in
theorem vectors {n : ℕ} {x : Fin n → I → E} {τ G} (L : Lattice W U v tr d N x τ G) (S : Setting W U v tr d N c)
    (pos : ∀ᶠ i in I.𝒰, Nonneg (G i)) (av : IsSelfAdjointIntegralMap W U v tr N (carry Θ fun i => H.av T (w i) (F i)) b)
    (dag : ∀ i x, Θ i (T.dagger (H.D (w i)).ψ x) = d (Θ i x)) (mod : I.Moderate fun i => (w i).p) {Λ : Set _}
    (hΛ : ∀ y, y ∈ Λ ↔ (∀ᶠ i in I.𝒰, Linear (H.D (w i)).F (F i) (y i)) ∧ ∃ c, VecAt W U v c fun i => Θ i (y i))
    (traces : ∀ d : List (I → O), d ≠ [] → (∀ y ∈ d, ∃ x ∈ Λ, ∃ j k, y = fun i => x i j k) →
      ∃ u m, Equals ℓ (fun i => T.tr (d.prod i)) u m) :
    Order.Vectors T H w F Λ ∧ ∀ {y u m c}, y ∈ Λ → Equals ℓ (fun i => T.form (T.dagger (H.D (w i)).ψ (y i)) (y i)) u m →
      I.SizeLE (fun i => u i) c → VecAt W U v (c / 2) fun i => Θ i (y i) := by
  have near {z c} (h : IsVectorAtAnchoredPlaces W U v z c) : VecAt W U v c z := Eventually.of_forall fun _ _ A => h A (.const 1)
  have out {y} (hy : y ∈ Λ) : (∀ᶠ i in I.𝒰, Θ i (y i) ∈ N i) ∧ ∃ c, IsVectorAtAnchoredPlaces W U v (fun i => Θ i (y i)) c := by
    obtain ⟨l, c, h⟩ := (hΛ y).1 hy
    obtain ⟨σ, ω, A, h⟩ := S.exists_place h
    have l := l.mono fun i => (mem i _).2
    exact ⟨l, c, L.spread S A l h⟩
  have into {y z c} (e : ∀ i, Θ i (y i) = z i) (l : ∀ᶠ i in I.𝒰, z i ∈ N i) (h : IsVectorAtAnchoredPlaces W U v z c) : y ∈ Λ := by
    obtain rfl := funext e
    exact (hΛ y).2 ⟨l.mono fun i => (mem i _).1, c, near h⟩
  have norm {y : I → _} {u m} (e : Equals ℓ (fun i => T.form (T.dagger (H.D (w i)).ψ (y i)) (y i)) u m) :
      I.Null ℤ_[ℓ] fun i => m i * tr (d (Θ i (y i)) * Θ i (y i)) - u i := by
    simp only [← dag, form]; exact e.2.2
  have smul {z : I → E} {m : I → ℤ} {a b} (h : IsVectorAtAnchoredPlaces W U v z a) (hm : I.SizeLE (fun i => m i) b) :
      IsVectorAtAnchoredPlaces W U v (fun i => m i • z i) (a + b) := fun σ ω Δ A n => by
    simpa only [map_zsmul] using (h A n).zsmul (isLattice S.weight.small A Δ) hm
  refine ⟨⟨mod, root, fun hy => ((hΛ _).1 hy).1, ?_, fun {y z} hy hz => ?_, fun {y m} ⟨_, hm⟩ hy => ?_, fun {y} hy => ?_,
    fun {y z} a b c d hy hz => ?_, fun {y z t} a b c d e f hy hz ht => ?_, ?_, fun hy e => ?_⟩, fun hy e s => ?_⟩
  · exact into (z := fun _ => 0) (c := 0) (fun i => map_zero (Θ i)) (.of_forall fun _ => zero_mem _) fun _ _ _ _ _ => by
      simp only [map_zero]; exact Fibre.Vec.zero
  · obtain ⟨l, a, h⟩ := out hy
    obtain ⟨l', b, k⟩ := out hz
    refine into (c := max a b) (fun i => map_add (Θ i) (y i) (z i)) ((l.and l').mono fun _ l => add_mem l.1 l.2) fun _ _ _ A n => ?_
    simpa only [map_add] using ((h A n).mono (le_max_left a b)).add ((k A n).mono (le_max_right a b))
  · obtain ⟨l, a, h⟩ := out hy
    exact into (fun i => map_zsmul (Θ i) (m i) (y i)) (l.mono fun _ l => zsmul_mem l _) (smul h hm)
  · obtain ⟨l, a, h⟩ := out hy
    exact into (fun i => dag i (y i)) (l.mono fun i => S.d_mem i _) (S.vect_apply_d h)
  · simpa using traces [fun i => y i a b, fun i => z i c d] (by simp) <|
      List.forall_iff_forall_mem.1 ⟨⟨y, hy, a, b, rfl⟩, z, hz, c, d, rfl⟩
  · simpa [mul_assoc] using traces [fun i => y i a b, fun i => z i c d, fun i => t i e f] (by simp) <|
      List.forall_iff_forall_mem.1 ⟨⟨y, hy, a, b, rfl⟩, ⟨z, hz, c, d, rfl⟩, t, ht, e, f, rfl⟩
  · obtain ⟨m, z, hm, hz, e⟩ := L.duals S av
    refine ⟨n, fun j i => (Θ i).symm (z j i), fun j i => (Θ i).symm (m i • x j i), fun i => m i * m i,
      ⟨by exact_mod_cast Index.Negligible.mul hm.int_sizeLE hm.int_sizeLE, hm.int_ne.mono fun _ => mul_self_pos.2⟩,
      fun j => ⟨into (fun i => (Θ i).apply_symm_apply (z j i)) (hz j).1 (hz j).2, ?_⟩,
      fun y => Index.Null.zero.congr (e.mono fun i e => (sub_eq_zero.2 ((Θ i).injective ?_)).symm)⟩
    · exact into (fun i => (Θ i).apply_symm_apply (m i • x j i)) ((L.mem j).mono fun _ l => zsmul_mem l _)
        (smul (L.vec j) hm.int_sizeLE)
    · have e := e (Θ i (y i))
      rw [carry_apply, AlgEquiv.symm_apply_apply] at e
      simp only [mul_smul, map_zsmul, e, map_sum, map_smul, ← form i, AlgEquiv.apply_symm_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [smul_comm, S.weight.small.comm]
  · obtain ⟨l, a, h⟩ := out hy
    exact (L.positive S pos l h e.1.1 e.1.2 (norm e) e.2.1).imp_left fun k =>
      (k.map fun i => (Θ i).symm.toLinearMap).of_eq fun _ => AlgEquiv.symm_apply_apply _ _
  · obtain ⟨l, a, h⟩ := out hy
    exact near (L.short S pos l h e.1.1 e.1.2 (norm e) s)

end Abstract

variable [Chebotarev] {M : Moduli ℓ} {V : WeightOne ℓ} {e : Qbar →+* ℂ} (D : Data M V e)

theorem form_change {g : ℕ} (Q : GL (HomologyBasisIndex g) ℤ_[ℓ]) (x y) :
    Reference.trace V g (change V.O Q x * change V.O Q y) = V.traced.form x y := by
  rw [← map_mul, trace_change]; rfl

theorem setting (a : I → D.primes) {b : ℝ} (hb : I.HasSize (fun i => (D.v (a i)).p) b) :
    Setting W (fun i => (D.A (a i)).rep) (fun i => D.v (a i)) (Reference.trace V _) (dagger V _) (fun i => summand D (a i))
      (4 * D.h * b) ∧
    IsSelfAdjointIntegralMap W (fun i => (D.A (a i)).rep) (fun i => D.v (a i)) (Reference.trace V _) (fun i => summand D (a i))
      (carry (fun i => change V.O (D.toTateModule (a i))) fun i => D.frames.av V.traced (D.w (a i)) (V.rep (D.v (a i)).frob))
      (4 * D.h * b) := by
  have A := D.along a hb.moderate
  have g : Good (fun i => (D.A (a i)).rep) fun i => (D.v (a i)).p :=
    ⟨.of_forall fun _ => D.isPrime _, .of_forall fun _ => D.good _, hb.moderate⟩
  have c (i : I) (σ : GalQ) := dagger_conj (σ := σ) (D.A (a i))
  obtain ⟨f₁, f₂⟩ := vecAt_frob (W := W) (v := fun i => D.v (a i)) A.product ⟨g.1, g.2, g.3⟩ ⟨g.1, g.2, g.3⟩ hb.sizeLE
  obtain ⟨av, proj⟩ := ops (W := W) (v := fun i => D.v (a i)) (N := fun i => summand D (a i)) (H := D.frames) (T := V.traced)
    (w := fun i => D.w (a i)) (b := b) (Θ := fun i => change V.O (D.toTateModule (a i))) (fun i _ => change_mem D (a i))
    (fun _ => form_change _) (fun _ => D.root _) A.rep.small g (by simpa only [D.w_p] using hb) <| by
      simp only [List.forall_mem_cons, change_intMat, change_scalar, toTateModule_F, toTateModule_V]
      have d₁ := f₁.dagger A.rep c
      have d₂ := f₂.dagger A.rep c
      simp only [dagger_tmul, adjoint_one, tensor_dagger_one] at d₁ d₂
      exact ⟨f₂, d₂, f₁, d₁, by simp⟩
  refine ⟨⟨A.rep, g, fun _ => D.frob _, dagger_dagger, c, fun _ _ => commute_summand D _, fun _ _ => dagger_summand D _,
    fun i t z n h => ?_, HeightedPlaceSystem.HasSpeed.still A.product (D.limit a hb.moderate) (.of_forall fun _ => D.ordinary _),
    ⟨_, av⟩, proj⟩, av.1⟩
  simpa only [summand, mem_linear, mul_smul_comm, smul_mul_assoc, smul_right_inj n] using h

theorem fixed_of_positiveAt (hM : M.Pairing)
    (p : ∀ a, PositiveAt W (Reference.trace V _) (dagger V _) (D.A a).rep (D.v a)) {a : I → D.primes}
    (ha : I.HasSize (fun i => (D.v (a i)).p) 1) (t : D.Traces W a) : D.Fixed W a := by
  obtain ⟨n, x, τ, G, L, pos⟩ := Lattice.nonneg (W := W) (U := fun a => (D.A a).rep) (v := D.v) (N := summand D)
    (K := 4 * D.h) (by positivity) (fun _ a _ h => (setting D a h).1) D.isPrime p ha
  obtain ⟨S, av⟩ := setting (W := W) D a ha
  have iff (y c) : D.IsVector W a y c ↔ VecAt W (fun i => (D.A (a i)).rep) (fun i => D.v (a i)) c
      fun i => change V.O (D.toTateModule (a i)) (y i) := by simp only [← toTensor_eq]; rfl
  obtain ⟨h, k⟩ := vectors (Λ := D.Λ W a) (fun i _ => change_mem D (a i)) (fun _ => form_change _) (fun _ => D.root _) L S pos av
    (fun _ => change_dagger' D _ hM) (by simpa only [D.w_p] using ha.moderate)
    (fun y => and_congr_right' (exists_congr (iff y))) t
  exact ⟨h, fun a b c => (iff _ _).2 (k a b c)⟩

end ShtukaTheory.Abelian.Fixed
