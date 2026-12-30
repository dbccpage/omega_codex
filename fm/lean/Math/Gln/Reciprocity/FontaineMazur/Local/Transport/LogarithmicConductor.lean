import Gln.Reciprocity.FontaineMazur.Local.Transport.FarBoxesRealDigits
import Gln.Reciprocity.FontaineMazur.Local.Transport.Multiplicity
import Gln.Reciprocity.FontaineMazur.Local.Transport.Eigenvalue

noncomputable section

open Real NumberField Filter Topology MeasureTheory Matrix

namespace FontaineMazurTheory.Local

open Transport

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] {w r q n μ : ℕ} {𝔔 : Ideal (𝓞 Ω)} {φ : Gal(Ω/ℚ)}

theorem Transport.exists_split_kernel {A N : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [AddCommGroup N] [Module A N]
    [Module.IsTorsionFree A N] (f : (Fin r → A) →ₗ[A] N) :
    ∃ (a : ℕ) (V : Matrix (Fin r) (Fin a) A) (V' : Matrix (Fin a) (Fin r) A), V' * V = 1 ∧ ∀ x, (∃ y, V *ᵥ y = x) ↔ f x = 0 := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict .id f.surjective_rangeRestrict
  let p := (LinearMap.id - s ∘ₗ f.rangeRestrict).codRestrict (LinearMap.ker f) fun x => by
    simpa [sub_eq_zero] using (congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict x))).symm
  have hp (x : LinearMap.ker f) : p x = x := Subtype.ext (by simp [p, show f.rangeRestrict x = 0 from Subtype.ext x.2])
  obtain ⟨a, ⟨e⟩⟩ : ∃ a, Nonempty (LinearMap.ker f ≃ₗ[A] Fin a → A) := ⟨_, ⟨(Module.finBasis A _).equivFun⟩⟩
  refine ⟨a, LinearMap.toMatrix' (Submodule.subtype _ ∘ₗ e.symm.toLinearMap), LinearMap.toMatrix' (e.toLinearMap ∘ₗ p), ?_, fun x => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]; exact congrArg _ (LinearMap.ext (by simp [hp]))
  · simp only [LinearMap.toMatrix'_mulVec]
    exact ⟨by rintro ⟨y, rfl⟩; exact (e.symm y).2, fun h => ⟨e ⟨x, h⟩, by simp⟩⟩

theorem IsFrobeniusPow.mulVec_invariant {A : Type} [CommRing A] {R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) A} (frob : IsFrobeniusPow 𝔔 q 1 φ)
    {x} (h : ∀ ι ∈ 𝔔.inertia Gal(Ω/ℚ), R ι *ᵥ x = x) : ∀ ι ∈ 𝔔.inertia Gal(Ω/ℚ), R ι *ᵥ R φ *ᵥ x = R φ *ᵥ x := fun ι mem => by
  conv_rhs => rw [← h _ (frob.inv_mul_mem_inertia ((isFrobeniusPow_zero.2 mem).mul frob))]
  simp only [mulVec_mulVec, ← map_mul, mul_inv_cancel_left]

def localEigenspace (κ : Measure (Pt K)) (q : ℕ) (U : K → Matrix (Fin r) (Fin r) ℂ) (ω : ℂ) : Submodule ℂ (Fin r → ℂ) where
  carrier := {x | ∀ g ∈ localSet κ, g.u = log q → U g.sheet *ᵥ x = ω • x}
  zero_mem' := by simp
  add_mem' a b g mem one := by rw [mulVec_add, a g mem one, b g mem one, smul_add]
  smul_mem' c _ a g mem one := by rw [mulVec_smul, a g mem one, smul_comm]

variable [IsGalois ℚ Ω] [IsAlgClosed Ω] {Λ : DepthSpace} {G : Ground Λ} [Registers G] {T : Tower K Ω G} {ℓ : ℕ} [Fact ℓ.Prime]
  {bad : Finset ℕ} {σ : PadicAlgCl ℓ →+* ℂ} {U : K → Matrix (Fin r) (Fin r) ℂ} {ω : ℂ}

namespace IsIntegralForm

variable [NeZero r] {B : Character.AdicBase ℓ} {R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) B.Adic} (h : IsIntegralForm B bad w R)
  (hU : T.Realises σ ⊤ w (fun g => B.toCl (R g).trace) U) (conductor : T.LogConductor) {τ} (emb : B.embedding τ = σ.comp B.j)
  (hq : q.Prime) {a : 𝓞 B.E} (value : σ (B.j a) = (√q : ℝ) ^ w * ω) (one_le : 1 ≤ ‖ω‖)

include h hU conductor emb hq value one_le

theorem ae_le_finrank {C : ℕ → Type} [∀ k, AddCommGroup (C k)] [∀ k, Finite (C k)] [∀ k, Module B.Adic (C k)]
    [∀ s : Situation T.toSites q, s.scale.Moderate C] {Φ : ∀ k, Module.End B.Adic (C k)} (period : HasPeriod T q R Φ)
    (nil : ∀ k, (Φ k - algebraMap _ B.Adic a • 1) ^ n = 0) (big : ∀ k : ℕ, μ * r * B.unit * k ≤ log (Nat.card (C k))) :
    ∀ᵐ v, T.prime v = q → μ ≤ Module.finrank ℂ (localEigenspace (T.kernel v) q U ω) := by
  obtain ⟨F⟩ := h.nonempty_far_real hU conductor emb
  filter_upwards [FarBoxes.ae_le_finrank _ hq conductor (F.hasRealDigits (R := R) (w := w) q rfl rfl rfl trivial)
    (fun _ => hU.unitary trivial) period (fun k => pow_eq_zero_of_le n.le_succ (nil k)) (ν := μ * r) (by simpa using big)
    (by rw [exp_half_mul hq, Complex.ofReal_pow, ← value, B.emb_apply, emb]; rfl) one_le] with v le hv
  exact Nat.le_of_mul_le_mul_left (mul_comm μ r ▸ le hv (localEigenspace (T.kernel v) q U ω) fun _ => id) (NeZero.pos r)

theorem ae_le_finrank_of_invariant (max : 𝔔.IsMaximal) (mem : (q : 𝓞 Ω) ∈ 𝔔) (frob : IsFrobeniusPow 𝔔 q 1 φ)
    {x : Fin μ → Fin r → B.Adic} (indep : LinearIndependent B.Adic x) (fixed : ∀ i, ∀ ι ∈ 𝔔.inertia Gal(Ω/ℚ), R ι *ᵥ x i = x i)
    (nil : ∀ i, ((R φ - algebraMap _ B.Adic a • 1) ^ n) *ᵥ x i = 0) :
    ∀ᵐ v, T.prime v = q → μ ≤ Module.finrank ℂ (localEigenspace (T.kernel v) q U ω) := by
  set α := algebraMap _ B.Adic a with hα
  obtain ⟨b, V, V', split, range⟩ := exists_split_kernel
    ((LinearMap.pi fun ι : 𝔔.inertia Gal(Ω/ℚ) => (R ι).mulVecLin - .id).prod ((R φ - α • 1) ^ n).mulVecLin)
  replace range (x : Fin r → B.Adic) : (∃ y, V *ᵥ y = x) ↔ (∀ ι ∈ 𝔔.inertia Gal(Ω/ℚ), R ι *ᵥ x = x) ∧ ((R φ - α • 1) ^ n) *ᵥ x = 0 :=
    (range x).trans <| Prod.ext_iff.trans <| and_congr_left' <| funext_iff.trans <| Subtype.forall.trans <| forall₂_congr fun _ _ => sub_eq_zero
  have col (y : Fin b → B.Adic) := (range _).1 ⟨y, rfl⟩
  obtain ⟨Φ, eq⟩ : ∃ Φ, R φ * V = V * Φ := ⟨V' * R φ * V, ext_iff_mulVec.2 fun y => by
    obtain ⟨z, hz⟩ := (range (R φ *ᵥ V *ᵥ y)).2 ⟨frob.mulVec_invariant (col y).1, by
      rw [mulVec_mulVec, (((Commute.refl (R φ)).sub_left ((Commute.one_left _).smul_left α)).pow_left n).eq, ← mulVec_mulVec, (col y).2, mulVec_zero]⟩
    simp only [← mulVec_mulVec, ← hz]
    rw [mulVec_mulVec z V', split, one_mulVec]⟩
  have pow (m : ℕ) : V * (Φ - α • 1) ^ m = (R φ - α • 1) ^ m * V := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← Matrix.mul_assoc, ih, pow_succ, Matrix.mul_assoc, Matrix.mul_assoc]; simp [Matrix.mul_sub, Matrix.sub_mul, eq]
  have zero : (Φ - α • 1) ^ n = 0 := ext_iff_mulVec.2 fun y => by
    rw [← one_mul (_ ^ n)]
    nth_rw 1 [← split]
    rw [Matrix.mul_assoc, pow, ← mulVec_mulVec, ← mulVec_mulVec, (col y).2, mulVec_zero, zero_mulVec]
  choose y hy using fun i => (range (x i)).2 ⟨fixed i, nil i⟩
  have le : μ ≤ b := by
    simpa using (LinearIndependent.of_comp (v := y) V.mulVecLin (by simpa [Function.comp_def, hy] using indep)).fintype_card_le_finrank
  refine h.ae_le_finrank hU conductor emb hq value one_le (n := n) (hasPeriod_of_invariant T hq max mem frob split
    (fun ι h => ext_iff_mulVec.2 fun y => by rw [← mulVec_mulVec, (col y).1 ι h]) eq) (fun k => ?_) fun k => ?_
  · simpa only [map_pow, map_sub, map_smul, map_one, map_zero] using congrArg (leftMulHom r k) zero
  · have := B.unit_pos
    rw [log_card_constants]; gcongr

end IsIntegralForm

theorem Tower.ae_le_finrank_of_invariant (conductor : T.LogConductor) (ρ : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) (PadicAlgCl ℓ))
    (hρ : Continuous ρ) (span : Submodule.span (PadicAlgCl ℓ) (Set.range ρ) = ⊤)
    (ar : Character.IsArithmetic bad ⊤ w fun g => (ρ g).trace) (hU : T.Realises σ ⊤ w (fun g => (ρ g).trace) U)
    (hq : q.Prime) (ne : q ≠ ℓ) (max : 𝔔.IsMaximal) (mem : (q : 𝓞 Ω) ∈ 𝔔) (frob : IsFrobeniusPow 𝔔 q 1 φ)
    {α : PadicAlgCl ℓ} (value : σ α = (√q : ℝ) ^ w * ω) (one_le : 1 ≤ ‖ω‖) {x : Fin μ → Fin r → PadicAlgCl ℓ}
    (indep : LinearIndependent (PadicAlgCl ℓ) x) (fixed : ∀ i, ∀ ι ∈ 𝔔.inertia Gal(Ω/ℚ), ρ ι *ᵥ x i = x i)
    (nil : ∀ i, ((ρ φ - α • 1) ^ n) *ᵥ x i = 0) :
    ∀ᵐ v, T.prime v = q → μ ≤ Module.finrank ℂ (localEigenspace (T.kernel v) q U ω) := by
  obtain rfl | _ := eq_zero_or_neZero μ
  · simp
  have : NeZero r := ⟨by rintro rfl; exact indep.ne_zero 0 (Subsingleton.elim ..)⟩
  have integral : IsIntegral ℤ α := by
    suffices ∀ (n : ℕ), ∀ x ≠ 0, (∀ ι ∈ 𝔔.inertia Gal(Ω/ℚ), ρ ι *ᵥ x = x) → ((ρ φ - α • 1) ^ n) *ᵥ x = 0 → IsIntegral ℤ α from
      this n _ (indep.ne_zero 0) (fixed 0) (nil 0)
    intro n
    induction n with
    | zero => simp +contextual
    | succ n ih =>
      intro x x0 fixed nil
      by_cases e : ρ φ *ᵥ x = α • x
      · exact (eigenvalueBound Ω ℓ ρ hρ span ar hq ne max mem (by simpa [IsFrobeniusPow] using frob) x0 fixed e).1
      · rw [pow_succ, ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec] at nil
        exact ih _ (sub_ne_zero.2 e) (fun ι h => by rw [mulVec_sub, frob.mulVec_invariant fixed ι h, mulVec_smul, fixed ι h]) nil
  obtain ⟨P, forms⟩ := exists_isIntegralForm ρ hρ span ar
  obtain ⟨c, c0, small⟩ : ∃ c : PadicAlgCl ℓ, c ≠ 0 ∧ ∀ i l, ‖c * (P.val *ᵥ x i) l‖ ≤ 1 :=
    (eventually_mem_nhdsWithin (s := {0}ᶜ) (a := 0) |>.and <| eventually_all.2 fun i => eventually_all.2 fun l =>
      nhdsWithin_le_nhds (((continuous_mul_const ((P.val *ᵥ x i) l)).norm.tendsto 0).eventually_le_const (by simp))).exists
  obtain ⟨B, ⟨τ, emb⟩, ⟨R, form, conj⟩, ⟨a, rfl⟩, lifts⟩ := ((frequently_embedding σ).and_eventually <| forms.and <|
    (eventually_mem_range integral.tower_top).and <| eventually_all.2 fun i => eventually_all.2 fun l => eventually_integer (small i l)).exists
  obtain ⟨a, rfl⟩ : ∃ b : 𝓞 B.E, (b : B.E) = a := ⟨⟨a, (isIntegral_algHom_iff B.j.toIntAlgHom B.j.injective).1 integral⟩, rfl⟩
  choose y hy using lifts
  replace hy (i : Fin μ) : B.toCl ∘ y i = c • P.val *ᵥ x i := funext (hy i)
  have read {A : Matrix (Fin r) (Fin r) B.Adic} {A'} (e : SemiconjBy P.val A' (B.toCl.mapMatrix A)) (i) :
      B.toCl ∘ (A *ᵥ y i) = c • P.val *ᵥ A' *ᵥ x i := by
    rw [mulVec_mulVec, e.eq, ← mulVec_mulVec, ← mulVec_smul, ← hy]; exact funext (B.toCl.map_mulVec A _)
  have semi (g : Gal(Ω/ℚ)) : SemiconjBy P.val (ρ g) (B.toCl.mapMatrix (R g)) := by
    rw [RingHom.mapMatrix_apply, conj]; exact P.mk_semiconjBy _
  refine form.ae_le_finrank_of_invariant (n := n) (x := y) ?_ conductor emb hq value one_le max mem frob
    (Fintype.linearIndependent_iff.2 fun t zero i => (map_eq_zero_iff _ B.toCl_injective).1 ?_)
    (fun i ι h => B.toCl_injective.comp_left ((read (semi ι) i).trans (by rw [fixed i ι h, ← hy])))
    fun i => B.toCl_injective.comp_left ((read (A' := (ρ φ - B.j a • 1) ^ n) ?_ i).trans (by ext; simp [nil]))
  · simpa only [AddMonoidHom.map_trace B.toCl, conj, trace_units_conj] using hU
  · refine Fintype.linearIndependent_iff.1 indep (B.toCl ∘ t) (mulVec_injective_of_isUnit P.isUnit (smul_right_injective _ c0 ?_)) i
    simp only [mulVec_sum, mulVec_smul, Finset.smul_sum, smul_comm c, ← hy, mulVec_zero, smul_zero]
    ext l; simpa using congrArg (fun z => B.toCl (z l)) zero
  · rw [map_pow, map_sub, show B.toCl.mapMatrix (algebraMap _ B.Adic a • (1 : Matrix (Fin r) (Fin r) _)) = B.j a • 1 by
      simp only [smul_one_eq_diagonal, RingHom.mapMatrix_apply, diagonal_map (map_zero _), B.toCl_algebraMap]]
    exact ((semi φ).sub_right ((Commute.one_right _).smul_right _)).pow_right n

end FontaineMazurTheory.Local
