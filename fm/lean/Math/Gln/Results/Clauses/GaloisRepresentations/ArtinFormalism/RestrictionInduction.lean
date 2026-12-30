import Gln.Results.Clauses.GaloisRepresentations.ArtinFormalism.FrobeniusClasses
import Gln.Results.Clauses.EtaleCohomology.Automorphy.CommonIsobaricSum
import Gln.Results.Clauses.AutomorphicForms.Transfer.FormalProperties

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Topology
open Matrix.GeneralLinearGroup (det)

noncomputable section
namespace MainClauses.ArithmeticGeometry.Formal
open AutomorphicRepresentationsGL LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob dualI twI satI)

variable {k : Fld} [NumberField k] {n : ℕ} {ρ : Rep k n} {A B : Isob k}

omit [NumberField k] in
theorem continuous_of_adic {ℓ : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} (h : ∀ᶠ g in 𝓝 1, adicRepOfComplex ρ σ g = 1) : Continuous ρ :=
  continuous_of_near (h.mono fun g e => Units.ext (by
    rw [← adic_val σ, e]
    exact Matrix.map_one _ (map_zero _) (map_one _)))

theorem Corresponds.pE (c : Corresponds ρ A) (τ) : BaseChangeAndInduction.pE A τ = Multiset.replicate n (0, 0) := by
  obtain ⟨r, h, -, c⟩ := c
  obtain ⟨D, B⟩ := Deligne.exists_base
  have cA := (localGlobal.2 D B.laws).1
  obtain ⟨R, o, att⟩ := (Artin.iff_param Artin.s_roots B cA h).1 c
  exact Artin.pE_eq_replicate_zero B (Tr.matches_of B o (cA k A n R att)) τ

theorem artinType_of (h : ∀ π ∈ A, ∀ τ, ∀ x ∈ π.f.parameterAtEmbedding τ, x = (0, 0)) : Artin.IsArtinType A := fun π mem τ => by
  rw [Inf.inf_eq, Multiset.eq_replicate.2 ⟨ReciprocityAllWeights.GaloisAwayFromEll.card_archimedeanParameter π.f τ, h π mem τ⟩]
  simp [pz]

theorem near_adic {G E : Type} [Group G] [TopologicalSpace G] [Field E] [TopologicalSpace E] [T1Space E] {τ : G →* GL (Fin n) E} (c : Continuous τ) (h : (Set.range τ).Finite) :
    ∀ᶠ g in 𝓝 1, τ g = 1 :=
  have : T1Space (Matrix (Fin n) (Fin n) E) := inferInstanceAs (T1Space (Fin n → Fin n → E))
  have : T1Space (GL (Fin n) E) := t1Space_of_injective_of_continuous Units.val_injective Units.continuous_val
  near_of_finite c h

theorem isInduced_map {H G E E' : Type} [Group H] [Group G] [Field E] [Field E'] {r m : ℕ} {res : H →* G} {a : H →* GL (Fin r) E} {b : G →* GL (Fin m) E} (s : E →+* E')
    (h : IsInduced res a b) : IsInduced res ((GeneralLinearGroup.map s).comp a) ((GeneralLinearGroup.map s).comp b) := h.imp fun _ e g x y p q =>
  (congrArg s (e g x y p q)).trans ((Function.apply_extend s ..).trans (congrArg (Function.extend _ _ · _) (funext fun _ => map_zero s)))

local instance instT1SpacePadicAlgCl (ℓ : ℕ) [Fact ℓ.Prime] : T1Space (PadicAlgCl ℓ) := T2Space.t1Space

variable (fin : Inputs)
include fin

theorem adic_main : ArtinAdicComplexComparison := fun k _ i ℓ n _ σ A => by
  refine ⟨fun ρ => iff_adic i fin σ, fun τ c => ?_⟩
  obtain ⟨ρ, rfl⟩ := exists_complex σ τ
  have up (h : ∀ᶠ g in 𝓝 1, adicRepOfComplex ρ σ g = 1) : ∃ ρ', adicRepOfComplex ρ σ = adicRepOfComplex ρ' σ ∧ Corresponds ρ' A := ⟨ρ, rfl, (iff_adic i fin σ (continuous_of_adic h)).2 c⟩
  tfae_have 1 → 2 := fun ⟨u, t⟩ => by
    obtain rfl := c.exact.choose_spec.rank
    obtain ⟨ρ₀, d⟩ := exists_rep u t
    have d' := d.adic i fin σ
    obtain ⟨T, e⟩ := ((isobaricReciprocity.2 k i ℓ σ).representation_unique _ _ _ A d'.geometric.1 d'.semisimple c.geometric.1 c.semisimple d'.weak).1 c.weak
    exact up (d.near.mono fun g z => by rw [e, adicRepOfComplex, MonoidHom.comp_apply, z, map_one, mul_one, mul_inv_cancel])
  tfae_have 2 → 3 := fun ⟨ρ', e, d⟩ => by
    rw [e, adicRepOfComplex, MonoidHom.coe_comp, Set.range_comp]
    exact (fin.1 k _ n ρ' d.continuous).2.1.image _
  tfae_have 3 → 2 := fun f => up (near_adic c.geometric.1 f)
  tfae_have 2 → 4 := fun ⟨ρ', _, d⟩ e => (FunctorialOperations.st_weights k i ℓ n σ _ A c e _).2 (by simp [d.pE])
  tfae_have 4 → 1 := fun w => by
    obtain ⟨wt, x⟩ := c.exact
    obtain ⟨D, B⟩ := Deligne.exists_base
    have all (π) (mem : π ∈ A) (τ) : ∀ y ∈ π.f.parameterAtEmbedding τ, y = (wt π, -(wt π : ℂ) / 2) := by
      obtain ⟨e, rfl⟩ := Lift.exists_over B τ
      obtain ⟨a, z, p⟩ := (x.weights (σ.symm.toRingHom.comp e)).2 _ (w _)
      rw [show along e 1 k = σ.toRingHom.comp ((σ.symm.toRingHom.comp e).comp (algebraMap k Qb)) from RingHom.ext fun _ => (σ.apply_symm_apply _).symm, p π mem]
      intro y m
      obtain ⟨b, m', rfl⟩ := Multiset.mem_map.1 m
      obtain rfl : b = 0 := Multiset.eq_of_mem_replicate (Multiset.mem_of_le z.ge (Multiset.mem_bind.2 ⟨π, mem, m'⟩))
      rw [mul_zero, sub_zero]
    have zero (π) (mem : π ∈ A) : wt π = 0 := by
      obtain ⟨τ⟩ : Nonempty (k →+* ℂ) := inferInstance
      obtain ⟨y, m⟩ := Multiset.card_pos_iff_exists_mem.1 (π.2.trans_eq (ReciprocityAllWeights.GaloisAwayFromEll.card_archimedeanParameter π.f τ).symm)
      have a := congrArg Prod.fst (all π mem τ y m)
      have b := congrArg Prod.fst (all π mem (ComplexEmbedding.conjugate τ) _ (Multiset.mem_of_le (AutomorphicRepresentationsGL.GaloisRepresentationBasics.embeddingParam_conj π.f τ).ge (Multiset.mem_map_of_mem _ m)))
      simp only at a b
      omega
    refine ⟨fun π mem => ?_, artinType_of fun π mem τ y m => by simp [all π mem τ y m, zero π mem]⟩
    obtain ⟨π₀, u, e, -⟩ := x.tempered π mem
    rw [zero π mem, show (mulFn fun g => (abI (adelicDet g) : ℂ) ^ (((0 : ℤ) : ℂ) / 2)) = LinearMap.id from LinearMap.ext fun f => funext fun g => by simp [mulFn], Submodule.map_id] at e
    exact (Subtype.ext e : π₀ = π.f) ▸ u.2
  tfae_finish

theorem unramified_iff (c : Corresponds ρ A) (i v) : AutomorphicTensorProduct.SphI A v ↔ ∀ g : Gal k, (g : GQ) ∈ WeilDeligneTheory.LocalInertiaGroup k (WeilDeligneTheory.ptV k v).P → ρ (transport i g) = 1 := by
  obtain ⟨B, r, h, a, e, d⟩ := exists_form i fin c.continuous
  obtain rfl := (Corresponds.weak ⟨r, h, ⟨i, a, e⟩, d⟩).unique c.weak
  refine ((artin_correspondence_holds.2.2.2.2.1 k n r h B d).2 v).1.trans (forall_congr' fun g => imp_congr_right fun _ => ?_)
  rw [e, Units.val_eq_one, mul_inv_eq_one, mul_eq_left]

variable (X : FunctorialOperations.ExactOperations)
include X

theorem operations (L : FunctorialOperations.ForPairs FunctorialOperations.Composite) : ForPairs Operations := fun k _ n ρ A c => by
  obtain ⟨i⟩ := nonempty_move k
  obtain ⟨σ⟩ := Etale.nonempty_ringEquiv 2
  have near {m} (f : GL (Fin n) ℂ →* GL (Fin m) ℂ) : Continuous (f.comp ρ) := continuous_of_near (c.near.mono fun g e => (congrArg f e).trans f.map_one)
  refine ⟨fun m τ B d => ?_, fun m τ B d => ?_, ?_, fun m r alg => ⟨near r, fun Y => ?_⟩, fun γ => ?_⟩
  · obtain ⟨t, val⟩ : ∃ t : Rep k (n + m), ∀ g, (t g).val = reindex finSumFinEquiv finSumFinEquiv (fromBlocks (ρ g).val 0 0 (τ g).val) :=
      ⟨(Artin.directSumRep₃ ((Units.coeHom _).comp ρ) ((Units.coeHom _).comp τ)).toHomUnits, fun _ => rfl⟩
    refine ⟨t, val, (iff_weak fin (continuous_of_near ((c.near.and d.near).mono fun g e => Units.ext (by simp [val, e.1, e.2])))).2 ?_⟩
    filter_upwards [c.weak, d.weak] with v a b 𝔓 p q g s
    rw [val, charpoly_reindex, charpoly_fromBlocks_zero₁₂, Polynomial.roots_mul ((charpoly_monic _).mul (charpoly_monic _)).ne_zero, a 𝔓 p q g s, b 𝔓 p q g s]
    exact (Multiset.add_bind ..).symm
  · obtain ⟨⟨T, t⟩, all⟩ := X.2.2.2.2.2.2.1 k i 2 n σ _ A (c.adic i fin σ) m _ B (d.adic i fin σ)
    obtain ⟨T, rfl⟩ := exists_complex σ T
    have t' : IsTensor ρ τ T := fun g => Matrix.ext fun a b => σ.symm.injective ((congrFun₂ (t g) a b).trans (map_mul σ.symm _ _).symm)
    have cont : Continuous T := continuous_of_near ((c.near.and d.near).mono fun g e => Units.ext (by simp [t' g, e.1, e.2]))
    exact ⟨T, t', cont, fun Y => (iff_adic i fin σ cont).trans ((all _ t).1 Y)⟩
  · exact (iff_adic i fin σ (near _)).2 (X.2.2.2.2.2.2.2.1 k i 2 n σ _ A (c.adic i fin σ)).1
  · obtain ⟨τ, e, all, -⟩ := L k i 2 n σ _ A (c.adic i fin σ) m r alg
    obtain ⟨τ, rfl⟩ := exists_complex σ τ
    obtain rfl : τ = r.comp ρ := MonoidHom.ext fun g => (Units.ext (adic_val σ g)).symm.trans ((e g).trans (congrArg r (Units.ext (adic_val σ g))))
    exact (iff_adic i fin σ (near r)).trans (all Y)
  · obtain ⟨B, d⟩ := exists_sum fin (near (GeneralLinearGroup.map γ.toRingHom))
    have un (v) : AutomorphicTensorProduct.SphI B v ↔ AutomorphicTensorProduct.SphI A v := (unramified_iff fin d i v).trans (.trans (forall_congr' fun g => imp_congr_right fun _ =>
      map_eq_one_iff (GeneralLinearGroup.map γ.toRingHom) (x := ρ (transport i g)) fun a b e => Units.ext (Matrix.ext fun x y => γ.injective (congrArg (fun z : GL (Fin n) ℂ => z.val x y) e))) (unramified_iff fin c i v).symm)
    refine ⟨B, d, fun v => ⟨un v, fun s => ?_⟩⟩
    obtain ⟨Φ⟩ := ArtinSatoTate.sanFrob k (AlgebraicClosure k) v
    have := v.isMaximal
    have := Φ.prime
    have := Φ.lies
    have max := Ideal.IsMaximal.of_liesOver_isMaximal Φ.P v.asIdeal
    rw [← c.frobenius v s Φ.P max Φ.lies _ Φ.frob, ← d.frobenius v ((un v).2 s) Φ.P max Φ.lies _ Φ.frob]
    exact (congrArg Polynomial.roots (charpoly_map _ γ.toRingHom)).trans
      (Polynomial.roots_map_of_injective_of_card_eq_natDegree γ.toRingHom.injective IsAlgClosed.card_roots_eq_natDegree).symm

theorem restriction : ForPairs Restriction := fun k _ n ρ A c K _ h => by
  obtain ⟨i⟩ := nonempty_move k
  obtain ⟨j⟩ := nonempty_move K
  obtain ⟨σ⟩ := Etale.nonempty_ringEquiv 2
  obtain ⟨ex, all⟩ := X.2.2.2.2.2.2.2.2.2.1 k i 2 n σ _ A (c.adic i fin σ) K j h
  refine ⟨ex, fun res t => ?_⟩
  obtain ⟨B, b, -⟩ := (X.2.2.2.2.1 k K h A).1
  have cont : Continuous (ρ.comp res) := continuous_of_adic (σ := σ) (near_adic (((all res t).1 B).2 b).geometric.1
    (((fin.1 k _ n ρ c.continuous).2.1.image (GeneralLinearGroup.map σ.symm.toRingHom)).subset fun _ ⟨g, e⟩ => ⟨_, ⟨res g, rfl⟩, e⟩))
  exact ⟨cont, fun Y => (iff_adic j fin σ cont).trans ((all res t).1 Y)⟩

theorem induction (P : ForPairs Pair) (O : ForPairs Operations) (T : Transfer.InductivityOfLAndEpsilon) (T' : Transfer.Formal) : ForPairs Induction := fun k _ n ρ A c F _ h => by
  obtain ⟨i⟩ := nonempty_move k
  obtain ⟨j⟩ := nonempty_move F
  obtain ⟨σ⟩ := Etale.nonempty_ringEquiv 2
  obtain ⟨ex, all⟩ := X.2.2.2.2.2.2.2.2.2.2 k i 2 n σ _ A (c.adic i fin σ) F j h
  refine ⟨ex, fun res t => ⟨?_, fun m τ s => ?_⟩⟩
  · obtain ⟨m, τ, s⟩ := (all res t).1
    exact ⟨m, _, (MonoidHom.ext fun g => Units.ext (adic_val σ g) : (GeneralLinearGroup.map σ.toRingHom).comp (adicRepOfComplex ρ σ) = ρ) ▸ isInduced_map σ.toRingHom s⟩
  have iff := ((all res t).2 m _ (isInduced_map σ.symm.toRingHom s)).2.1
  obtain ⟨⟨B, b, -⟩, u⟩ := X.2.2.2.2.2.1 F k h A
  have d := (iff B).2 b
  have ty : AutomorphicTensorProduct.Unit B ∧ Artin.IsArtinType B := ⟨((u B).2 b).2 c.type.1, artinType_of fun π mem e y z => by
    have : y ∈ BaseChangeAndInduction.pE B e := Multiset.mem_bind.2 ⟨π, mem, z⟩
    rw [b.complex, Finset.sum_congr rfl fun e' _ => c.pE e', Finset.sum_const, Multiset.nsmul_replicate] at this
    exact Multiset.eq_of_mem_replicate this⟩
  have four := (adic_main fin F j 2 m σ B).2 _ d
  have f := four.out 1 3
  have cont : Continuous τ := continuous_of_adic (σ := σ) (near_adic d.geometric.1 (f.1 ty))
  refine ⟨cont, fun Y => (iff_adic j fin σ cont).trans (iff Y), fun Λ => ?_⟩
  have key {k : Fld} [NumberField k] {n : ℕ} {ρ : Rep k n} {A : Isob k} (c : Corresponds ρ A) {T Ξ} (x : IsEntireCompletedLFunction (dualI A) 0 T Ξ) :
      ArtinSatoTate.IsArtinLFunction ρ Λ ↔ ∀ s : ℂ, 1 < s.re → Λ s = Ξ s * inverseArchimedeanLFactor (dualI A) s / polar T (s + (0 : ℝ)) := by
    have e := (P k n _ _ (O k n ρ A c).dual).euler
    rw [show dual (dual ρ) = ρ from rfl] at e
    have y (s : ℂ) (a : 1 < s.re) := (x.2.2 s (by simpa using a)).2
    refine ⟨fun l s a => ?_, fun l Φ s a => ?_⟩
    · have := l (fun v => (ArtinSatoTate.sanFrob k _ v).some) s a
      simp only [← e] at this
      exact this.unique (y s a)
    · simp only [← e, l s a]
      exact y s a
  obtain ⟨-, -, inf, -, z⟩ := T F k h _ _ ((T' F k h B B A A).2.1 b).1
  obtain ⟨p, ⟨Ξ, x, y⟩, -⟩ := z (O k n ρ A c).dual.type.1
  rw [key ((iff_adic j fin σ cont).2 d) x, key c y, inf, p]

end MainClauses.ArithmeticGeometry.Formal
