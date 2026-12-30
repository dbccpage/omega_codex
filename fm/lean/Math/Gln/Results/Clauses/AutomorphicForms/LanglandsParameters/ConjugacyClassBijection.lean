import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.WeilSU2Representations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Filter
open scoped Classical Kronecker ComplexConjugate

noncomputable section
namespace MainClauses.ArithmeticGeometry.Param
open LocalLanglandsTheory WeilDeligneTheory AutomorphicRepresentationsGL
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob cf dualI)
open Transfer (Grp)
open Transfer.Global (mem)

variable {D : Datum} {k : Fld} [NumberField k] {n m : ℕ} {A : Isob k}

theorem class_eq (ρ ρ' : Rep D k n) : (Quot.mk _ ρ : Classes D k n) = Quot.mk _ ρ' ↔ ∀ z, (ρ z).val.trace = (ρ' z).val.trace :=
  ⟨fun e => congrFun (congrArg (Quot.lift (fun (r : Rep D k n) z => (r z).val.trace) fun _ _ ⟨a, h⟩ => funext fun z => by rw [h, Lift.trace_conj]) e),
    fun t => Quot.sound (Lift.s_unitary _ n ρ.toMonoidHom ρ'.toMonoidHom t)⟩

theorem class_iso (ρ ρ' : Rep D k n) : (Quot.mk _ ρ : Classes D k n) = Quot.mk _ ρ' ↔ Iso (mat ρ) (mat ρ') :=
  (class_eq ρ ρ').trans (.trans ⟨fun t z m => by rw [mat_coe ρ ⟨z, m⟩, mat_coe ρ' ⟨z, m⟩, t], fun t z => by rw [← mat_coe, ← mat_coe, t _ z.2]⟩
    (iso_iff (on_mat ρ) (on_mat ρ')).symm)

variable (B : Base D)
include B

theorem attached_of_trace_eq {R : D.Z → LocalLanglandsTheory.Mat n} {R' : D.Z → LocalLanglandsTheory.Mat m} (a : IsAttachedParameter A D R) (r : D.IsRep (inc k) R') (t : ∀ z, D.H (inc k) z → (R' z).trace = (R z).trace) : IsAttachedParameter A D R' :=
  ⟨a.1, r, a.2.2.mono fun v h p x σ j c w => (t _ ((B.weil.inW k _ v p x σ _ w).2 c)).trans (h p x σ j c w)⟩

theorem exists_attached_rep₂ (u : AutomorphicTensorProduct.Unit A) : ∃ ρ : Rep D k (AutomorphicTensorProduct.rank A), IsAttachedParameter A D (mat ρ) :=
  let ⟨_, a⟩ := (B.lawsA k).par A u
  (exists_rep B a.2.1).imp fun ρ e => attached_of_trace_eq B a (isRep_mat ρ B) fun z h => congrArg _ (e z h)

theorem key (cA : Compatibility D) (ar : St_archimedean) : Key D := fun k _ n A ρ => by
  refine ⟨fun h => Transfer.Global.attached_of_trace_eq₂ B cA h.unitary (isRep_mat ρ B) fun p x c σ w => ?_, fun a => ?_⟩
  · have hP := (B.weil.max p x).1
    obtain ⟨r, a, d, τ, e, i, j⟩ := h.finite p x hP
    rw [finiteParameterCharacter, dif_pos hP, e]
    exact (j.character (⟨σ, w⟩, c)).trans (character_blocks (x := ptP k inferInstance _ hP) (fun l => (i l).2) (⟨σ, w⟩, c))
  · have c := cA k A n _ a
    refine ⟨a.1, fun p x hP => ?_, fun x => (ar D B k n A ρ c x).1, fun x => (ar D B k n A ρ c x).2⟩
    have W := fun σ : WW k (D.prime p x) => B.weil.inW k (inc k) _ p x σ _ (Transfer.Global.weilAt B σ.2)
    exact exists_blocks (x := ptP k inferInstance _ hP) ((on_mat ρ).top (f := fun g : WW k (D.prime p x) × SU2 => D.loc p x g.1 g.2)
      (fun g => (mem B _).1 ((W g.1).2 g.2)) fun g g' => B.weil.mul p x g.1 g'.1 g.2 g'.2 (W g.1).1 (W g'.1).1) (c.temperedFin _ hP)
      fun g => (c.fin p x g.2 g.1 g.1.2).trans (dif_pos hP)

variable (K : Key D)
include K

theorem bijection (cA : Compatibility D) : Bijection D k n := by
  have L := B.lawsA k
  obtain ⟨e, he⟩ : ∃ e : {A : Isob k // AutomorphicTensorProduct.Unit A ∧ AutomorphicTensorProduct.rank A = n} ≃ Classes D k n, ∀ A ρ, e A = Quot.mk _ ρ ↔ IsAttachedParameter A.1 D (mat ρ) := by
    have ex (A : Isob k) (u : AutomorphicTensorProduct.Unit A) (d) (e : AutomorphicTensorProduct.rank A = d) : ∃ ρ : Rep D k d, IsAttachedParameter A D (mat ρ) := by
      subst e
      exact exists_attached_rep₂ B u
    choose f hf using fun A : {A : Isob k // AutomorphicTensorProduct.Unit A ∧ AutomorphicTensorProduct.rank A = n} => ex A.1 A.2.1 n A.2.2
    have h (A ρ) : (Quot.mk _ (f A) : Classes D k n) = Quot.mk _ ρ ↔ IsAttachedParameter A.1 D (mat ρ) := (class_iso _ _).trans
      ⟨fun i => attached_of_trace_eq B (hf A) (isRep_mat ρ B) fun z _ => (i.character z).symm, fun a => (eq_iff _ B (hf A) a (on_mat ρ) fun _ _ => rfl).1 rfl⟩
    refine ⟨.ofBijective (fun A => Quot.mk _ (f A)) ⟨fun A A' e => Subtype.ext ((L.inj _ _ _ _ _ _ ((h _ _).1 e) (hf A')).2 fun _ _ => rfl), ?_⟩, h⟩
    rintro ⟨ρ⟩
    obtain ⟨A, a⟩ := L.aut n _ (isRep_mat ρ B)
    exact ⟨⟨A, a.1, (L.dim _ _ _ a).symm⟩, (h _ ρ).2 a⟩
  have irr {A} {ρ : Rep D k n} (a : IsAttachedParameter A D (mat ρ)) : A.card = 1 ↔ Irred ((Submonoid.subtype _).comp ρ.toMonoidHom) :=
    (GlobalCorrespondence₂.irr B a).trans (Transfer.Global.irred B (r := ρ.toMonoidHom) (mat_coe ρ))
  refine ⟨⟨e, fun A ρ => (he A ρ).trans (K k n _ ρ).symm⟩, fun hn => ?_, fun A ρ h => (L.dim _ _ _ ((K k n A ρ).1 h)).symm,
    fun ρ ρ' => ⟨⟨fun h => Lift.s_unitary _ n ρ.toMonoidHom ρ'.toMonoidHom ((class_eq ρ ρ').1 h), fun h => Quot.sound h⟩, class_iso ρ ρ'⟩,
    fun A ρ => ⟨(K k n A ρ).trans ⟨fun a => ⟨a.1, cA k A n _ a⟩, fun c => GlobalCorrespondence₂.attached_of_compatible B cA c.1 (isRep_mat ρ B) c.2⟩, K k n A ρ⟩⟩
  let s (π : {π : Cusp k (Fin n) // π.Unitary}) : {A : Isob k // AutomorphicTensorProduct.Unit A ∧ AutomorphicTensorProduct.rank A = n} := ⟨{cf π.1 hn}, Pairs.unit π.2, by simp [AutomorphicTensorProduct.rank]⟩
  refine ⟨.ofBijective (fun π => ⟨e (s π), fun ρ h => (irr ((he _ ρ).1 h)).1 rfl⟩) ⟨fun π π' h => ?_, ?_⟩, fun π ρ => (he (s π) ρ).trans (K k n _ ρ).symm⟩
  · have h' : s π = s π' := e.injective (congrArg Subtype.val h)
    have : cf π.1 hn = cf π'.1 hn := Multiset.singleton_inj.1 (congrArg Subtype.val h')
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val this)).2)
  · rintro ⟨⟨ρ⟩, i⟩
    obtain ⟨A, a⟩ := L.aut n _ (isRep_mat ρ B)
    obtain ⟨⟨⟨d, π⟩, hd⟩, rfl⟩ := Multiset.card_eq_one.1 ((irr a).2 (i ρ rfl))
    obtain rfl : n = d := (L.dim _ _ _ a).trans (by simp [AutomorphicTensorProduct.rank])
    exact ⟨⟨π, a.1 _ (Multiset.mem_singleton_self _)⟩, Subtype.ext ((he _ ρ).2 a)⟩

theorem operations : Operations D k := fun n m l A X Y ρ τ r a x y => by
  have L := B.lawsA k
  have F := B.reps k
  rw [K k] at a x y
  have ca : D.IsChar (inc k) n fun z => (mat ρ z).trace := ⟨_, a.2.1, fun _ _ => rfl⟩
  have cx : D.IsChar (inc k) m fun z => (mat τ z).trace := ⟨_, x.2.1, fun _ _ => rfl⟩
  obtain ⟨S, s, es⟩ := F.add _ _ _ _ ca cx
  obtain ⟨⟨T, t, et⟩, cj, -⟩ := F.inv _ _ ca
  obtain ⟨R, u, eu⟩ := F.mul _ _ _ _ ca cx
  have aS := L.add _ _ _ _ _ S _ _ a x s es
  have aT := L.dual _ _ T _ a t fun g h => (et g h).trans (cj g h)
  obtain ⟨Z, z⟩ := L.aut _ R u
  have w {Y} (h : AutomorphicTensorProduct.Unit Y) : AutomorphicTensorProduct.IsWeakTensorProduct₂ A X Y ↔ Y = Z := (L.ten _ _ _ _ _ R _ _ Y a x u eu h).symm.trans
    ⟨fun b => (L.inj _ _ _ _ _ _ b z).2 fun _ _ => rfl, fun e => e ▸ z⟩
  exact ⟨eq_iff r B y aS ((on_mat ρ).sum (on_mat τ)) fun g h => (es g h).trans (by simp [trace]),
    eq_iff r B y aT (on_mat ρ).dual fun g h => (et g h).trans (trace_transpose _).symm,
    (w y.1).trans (eq_iff r B y z ((on_mat ρ).tensor (on_mat τ)) fun g h => (eu g h).trans (trace_kronecker ..).symm),
    aS.1, aT.1, Z, ⟨z.1, (w z.1).2 rfl⟩, fun Y h => (w h.1).1 h.2⟩

end MainClauses.ArithmeticGeometry.Param
