import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.BrauerNesbitt
import Gln.Results.Clauses.AutomorphicForms.Transfer.MackeyCriterion
import Gln.Results.Clauses.GaloisRepresentations.Artin.Conductor
import Gln.Results.Clauses.GaloisRepresentations.Artin.RootsOfUnity
import Gln.Results.Clauses.GaloisRepresentations.Artin.DirectSums

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Param
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob cf)
open Transfer (Grp)

theorem eq_one_of_finite {G H : Type} [Group G] [Group H] (f : G →* H) (h : (Set.range f).Finite) (w : ℂˣ →* G) (u : ℂˣ) : f (w u) = 1 := by
  have : Finite f.range := h
  obtain ⟨v, e⟩ := IsAlgClosed.exists_pow_nat_eq (u : ℂ) (Nat.card_pos (α := f.range))
  have v0 : v ≠ 0 := fun z => u.ne_zero (by rw [← e, z, zero_pow Nat.card_pos.ne'])
  have : u = Units.mk0 v v0 ^ Nat.card f.range := Units.ext e.symm
  rw [this, map_pow, map_pow]
  exact congrArg Subtype.val (pow_card_eq_one' (G := f.range) (x := ⟨_, w (Units.mk0 v v0), rfl⟩))

theorem finite_range {G H Γ : Type} [Group G] [Group H] [Group Γ] (f : G →* H) (p : G →* Γ) (N : Subgroup Γ) [N.FiniteIndex] (h : ∀ g, p g ∈ N → f g = 1) :
    (Set.range f).Finite := by
  have : (N.comap p).FiniteIndex := ⟨by rw [Subgroup.index_comap]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  have i : f.ker.FiniteIndex := Subgroup.finiteIndex_of_le (H := N.comap p) h
  exact Nat.finite_of_card_ne_zero (α := f.range) (Subgroup.index_ker f ▸ i.index_ne_zero)

variable {D : Datum} (B : Base D) (cA : Compatibility D) {k K : Fld} [NumberField k] [NumberField K] {n : ℕ}
include B cA

theorem attached_conj {σ : k ≃+* K} {x : D.Z} (e : ∀ a, (σ a : Qb) = D.gal x a) {π : CF k} {π' : Cusp K (Fin π.rk)} (c : AutomorphicRepresentationsGL.IsConj σ π.f π') {R : D.Z → LocalLanglandsTheory.Mat n}
    (a : IsAttachedParameter {π} D R) : IsAttachedParameter {cf π' π.2} D fun z => R (x⁻¹ * z * x) := by
  have m (z) (h : D.H (inc K) z) : D.H (inc k) (x⁻¹ * z * x) := fun b => by
    have : D.gal z (σ b : Qb) = (σ b : Qb) := h (σ b)
    rw [e] at this
    rw [map_mul, map_mul, map_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    exact (congrArg _ this).trans ((D.gal x).symm_apply_apply _)
  have i : D.IsRep (inc K) fun z => R (x⁻¹ * z * x) :=
    ⟨(congrArg R (by group)).trans a.2.1.one, fun g h s t => (congrArg R (by group)).trans (a.2.1.mul _ _ (m g s) (m h t)), fun g s => a.2.1.unitary _ (m g s),
      a.2.1.cont.comp ((continuous_const.mul continuous_id).mul continuous_const).continuousOn m⟩
  obtain ⟨A, b⟩ := (B.lawsA K).aut _ _ i
  have tr (Q : Ideal (𝓞 Qb)) (hQ : Q.IsMaximal) (s : SU2) (g) (hg : g ∈ WW K Q) : finiteParameterCharacter A Q g s = finiteParameterCharacter {π} ((D.gal x)⁻¹ • Q) ((D.gal x)⁻¹ * g * D.gal x) s := by
    have hQ' := WeilDeligneTheory.max_smul (D.gal x)⁻¹ hQ
    have p : (ptk K Q hQ).P = D.gal x • (ptk k _ hQ').P := (smul_inv_smul _ Q).symm
    have w : (D.gal x)⁻¹ * g * D.gal x ∈ WW k ((D.gal x)⁻¹ • Q) := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.trW p (AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr.of σ e)).1 hg
    clear p hQ'
    obtain ⟨q, y, rfl⟩ := B.weil.onto Q hQ
    rw [← B.weil.move] at w ⊢
    rw [← (cA K A _ _ b).fin q y s g hg, ← (cA k _ _ _ a).fin q _ s _ w, B.weil.conjugation₂]
  have : A = {cf π' π.2} := Lift.strong_multiplicity_one_unitary B cA (Pairs.unit (Transfer.Cosets.unitary c (a.1 π (Multiset.mem_singleton_self π)))) b.1
    (.of_forall fun v => Transfer.Finite.ext_circle fun t u g hg => by
      obtain ⟨s, d⟩ := (B.circle.1 _).1 u
      exact (AutomorphicRepresentationsGL.CM.Z_eq_Tg_at_base_prime (fun w => finiteParameter (ptV K w) A) t v g).trans ((Transfer.Finite.trF_eq_Tg (cA K A _ _ b).temperedFin u d (ptV K v).max g).symm.trans ((tr _ (ptV K v).max s g hg).trans
        ((Transfer.Finite.trF_eq_Tg (cA k _ _ _ a).temperedFin u d (WeilDeligneTheory.max_smul _ (ptV K v).max) _).trans ((Transfer.Cosets.conj e c (ptV K v).max).symm.trans
          (AutomorphicRepresentationsGL.CM.Z_eq_Tg_at_base_prime (fun w => finiteParameter (ptV K w) ({cf π' π.2} : Isob K)) t v g).symm)))))
  exact this ▸ b

theorem conjugates (key : Key D) : Conjugates D k := fun K _ σ => by
  refine ⟨?_, fun x e n hn π π' ρ τ a b => ?_⟩
  · obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_ext k ((D.e.comp (inc K)).comp σ.toRingHom)
    obtain ⟨p, rfl⟩ := B.weil.embOnto φ
    exact ⟨p, fun a => D.e.injective (hφ a).symm⟩
  have s : (Gal K).comap D.gal = ((Gal k).comap D.gal).comap (MulAut.conj x⁻¹).toMonoidHom := Subgroup.ext fun z => by
    have := AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr.of σ e ((D.gal x)⁻¹ * D.gal z * D.gal x)
    simpa [mul_assoc] using this.symm
  have o : IsUnitaryRepOnSubgroup ((Gal K).comap D.gal) fun z => mat ρ (x⁻¹ * z * x) := by
    rw [s]
    simpa using (on_mat ρ).comp (MulAut.conj x⁻¹).toMonoidHom
  have i (π'') (c : AutomorphicRepresentationsGL.IsConj σ π π'') := eq_iff τ B ((key K _ _ _).1 b) (attached_conj B cA e (π := cf π hn) c ((key k _ _ _).1 a)) o fun _ _ => rfl
  refine ⟨fun c => (i π' c).1 rfl, fun j => ?_⟩
  obtain ⟨π'', c⟩ := Transfer.Cosets.exists_conj σ π
  obtain rfl : π' = π'' := eq_of_heq (Sigma.mk.inj (congrArg Subtype.val (Multiset.singleton_inj.1 ((i π'' c).2 j)))).2
  exact c

theorem galois (key : Key D) : Galois D k := fun n A ρ p => by
  have a := (key k _ _ _).1 p
  have one (m : ℕ) (r : Gal k →* LocalLanglandsTheory.Mat m) (h : IsArtin r) : Artin.Param r A D ↔ Iso (fun z : Grp D k => mat ρ z) fun z => r ⟨D.gal z, z.2⟩ := by
    have o : IsUnitaryRepOnSubgroup ⊤ fun z : Grp D k => r ⟨D.gal z, z.2⟩ :=
      ⟨fun g _ g' _ => (congrArg r (Subtype.ext (map_mul D.gal g.1 g'.1))).trans (map_mul r ⟨_, g.2⟩ ⟨_, g'.2⟩), fun _ _ => h.1 _, fun _ m => (m trivial).elim⟩
    refine .trans ?_ (iso_iff ((on_mat ρ).top (f := fun z : Grp D k => z.1) (fun z => z.2) fun _ _ => rfl) o).symm
    refine ⟨?_, fun t => ?_⟩
    · rintro ⟨R, v, b⟩ z -
      exact (((B.lawsA k).inj _ _ _ _ _ _ a b).1 rfl z ((Transfer.Global.mem B _).2 z.2)).trans (congrArg _ (v z ⟨_, z.2⟩ rfl))
    · obtain ⟨Y, R, v, b⟩ := Artin.exists_param B h
      obtain rfl : A = Y := ((B.lawsA k).inj _ _ _ _ _ _ a b).2 fun z m =>
        (t ⟨z, (Transfer.Global.mem B _).1 m⟩ trivial).trans (congrArg _ (v z ⟨_, (Transfer.Global.mem B _).1 m⟩ rfl).symm)
      exact ⟨R, v, b⟩
  have two (t : Artin.IsArtinType A) : ∃ r : Gal k →* LocalLanglandsTheory.Mat n, IsArtin r ∧ ∀ z : Grp D k, mat ρ z = r ⟨D.gal z, z.2⟩ := by
    obtain ⟨m, r, h, q, -⟩ := Artin.exists_artin Artin.s_roots Artin.s_sums B cA (localGlobal.2 D B.laws).2.2.artinType A a.1 t
    obtain ⟨X, Y, e1, e2, e3⟩ := (one m r h).1 q
    have e (z : Grp D k) : mat ρ z = X * r ⟨D.gal z, z.2⟩ * Y := by
      rw [← Matrix.mul_one (mat ρ z), ← e1, ← Matrix.mul_assoc]
      exact congrArg (· * Y) (e3 z)
    have mul (g g') : X * r (g * g') * Y = X * r g * Y * (X * r g' * Y) := by
      simp only [map_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Y, e2, Matrix.one_mul]
    have unit (g) (j : r g = 1) : X * r g * Y = 1 := by rw [j, Matrix.mul_one, e1]
    refine ⟨⟨⟨fun g => X * r g * Y, unit _ (map_one r)⟩, mul⟩, ⟨fun ⟨g, m⟩ => ?_, h.2.imp fun N j => ⟨j.1, fun g m => unit g (j.2 g m)⟩⟩, e⟩
    obtain ⟨z, rfl⟩ := D.onto g
    have := (on_mat ρ).unitary z m
    rw [e ⟨z, m⟩] at this
    exact this
  have three : (∃ r : Gal k →* LocalLanglandsTheory.Mat n, IsArtin r ∧ ∀ z : Grp D k, mat ρ z = r ⟨D.gal z, z.2⟩) → (Set.range ρ).Finite := fun ⟨r, ⟨_, N, fd, h⟩, e⟩ => by
    have := gal_fi (N := N) fd
    exact finite_range ρ.toMonoidHom (D.gal.comp (Subgroup.subtype _)) (Gal N) fun z m => Subtype.ext ((mat_coe ρ z).symm.trans ((e z).trans (h _ m)))
  have four (f : (Set.range ρ).Finite) (x u) : mat ρ (x⁻¹ * D.ι u * x) = 1 := by
    let w : ℂˣ →* Grp D k := MonoidHom.mk' (fun u => ⟨x⁻¹ * D.ι u * x, by rw [Subgroup.mem_comap, Tr.gal_iota]; exact one_mem _⟩) fun u u' => Subtype.ext (by
      change x⁻¹ * D.ι (u * u') * x = x⁻¹ * D.ι u * x * (x⁻¹ * D.ι u' * x)
      rw [map_mul]
      group)
    exact (mat_coe ρ (w u)).trans (congrArg Subtype.val (eq_one_of_finite ρ.toMonoidHom f w u))
  have five (f : ∀ x u, mat ρ (x⁻¹ * D.ι u * x) = 1) : Artin.IsArtinType A := fun π mem τ => by
    have e : BaseChangeAndInduction.pE A τ = Multiset.replicate n (0, 0) := by
      obtain ⟨x, rfl⟩ := B.weil.embAll k (inc k) τ
      exact Arch.complex_parameter_eq_of_character_eq _ _ fun u => ((cA k A _ _ a).complex x u).symm.trans (by simp [f, chC])
    have : π.f.parameterAtEmbedding τ = Multiset.replicate π.rk (0, 0) := Multiset.eq_replicate.2 ⟨ReciprocityAllWeights.GaloisAwayFromEll.card_archimedeanParameter π.f τ, fun b hb =>
      Multiset.eq_of_mem_replicate (n := n) (by rw [← e]; exact Multiset.mem_bind.2 ⟨π, mem, hb⟩)⟩
    rw [Inf.inf_eq, this]
    simp [pz]
  exact ⟨fun m r h => (Artin.iff_param Artin.s_roots B cA h).trans (one m r h), ⟨three ∘ two, five ∘ four⟩, ⟨four ∘ three ∘ two, five⟩, two, five ∘ four ∘ three⟩

omit B cA in
theorem s_galois : St_galois := fun _ B cA key _ _ => ⟨galois B cA key, conjugates B cA key⟩

end MainClauses.ArithmeticGeometry.Param
