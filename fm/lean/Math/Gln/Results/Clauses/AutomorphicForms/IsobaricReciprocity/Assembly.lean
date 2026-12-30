import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.Statement
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.AlmostEverywhereMatching
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.HodgeTateWeights
import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.StrongCompatibility

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix Filter FontaineMazurTheory.Automorphy.CMFields

namespace MainClauses.ArithmeticGeometry.IsobaricReciprocityDirectSums

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r k : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {n : Fin k → ℕ}
  {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F)

theorem weight_unique (pos : 0 < r) {R R' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {P : AutomorphicRepresentationsGL.Cusp F (Fin r)} {w w' : ℤ}
    (h : ReciprocityAllWeights.LocalGlobalCompatibility.IsExact σ R P w) (h' : ReciprocityAllWeights.LocalGlobalCompatibility.IsExact σ R' P w') : w = w' := by
  let e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ := (IsAlgClosed.lift (R := ℚ) (S := CharactersWithLocalConditions.Qb) (M := PadicAlgCl ℓ)).toRingHom
  obtain ⟨⟨a, ha, -⟩, pa⟩ := h.weights e
  obtain ⟨⟨b, hb, -⟩, pb⟩ := h'.weights e
  have eq := (pa a ha).symm.trans (pb b hb)
  obtain ⟨_, c, rfl, -⟩ := ha
  have mem : (w - 2 * c ⟨0, pos⟩, -(w : ℂ) / 2) ∈ b.map fun a => (w' - 2 * a, -(w' : ℂ) / 2) := by
    rw [← eq]
    exact Multiset.mem_map.2 ⟨c ⟨0, pos⟩, Multiset.mem_map.2 ⟨⟨0, pos⟩, Finset.mem_univ (⟨0, pos⟩ : Fin r), rfl⟩, rfl⟩
  obtain ⟨d, -, hd⟩ := Multiset.mem_map.1 mem
  have h2 : -(w' : ℂ) / 2 = -(w : ℂ) / 2 := congrArg Prod.snd hd
  have : (w' : ℂ) = w := by linear_combination (-2 : ℂ) * h2
  exact_mod_cast this.symm

theorem exists_split (C : St_charpoly) (aw : St_away) (ab : St_above) {D : Split (PadicAlgCl ℓ) r n}
    {ρs : ∀ j, Gal(AlgebraicClosure F/F) →* GL (Fin (n j)) (PadicAlgCl ℓ)} (rep : D.Rep ρ ρs) (g : IsGeometric ρ) (gs : ∀ j, IsGeometric (ρs j))
    {v V} (hV : ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne (ρ.comp i.autCongr.toMonoidHom) v V) : ∃ (D' : Split (PadicAlgCl ℓ) r n) (Vs : _),
      D'.WD V Vs ∧ ∀ j, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne ((ρs j).comp i.autCongr.toMonoidHom) v (Vs j) := by
  obtain ⟨no, hV⟩ | ⟨mem, hV⟩ := hV
  · obtain ⟨Vs, a, b⟩ := aw F ℓ r k n D _ (fun j => (ρs j).comp i.autCongr.toMonoidHom) (fun g => rep _) v V hV
    exact ⟨D, Vs, a, fun j => .inl ⟨no, b j⟩⟩
  · obtain ⟨D', Vs, a, b⟩ := ab F ℓ r k n D i ρ ρs rep g gs (C _ _ _ _ D).1 v V hV
    exact ⟨D', Vs, a, fun j => .inr ⟨mem, b j⟩⟩

theorem isExact_fam (C : St_charpoly) (aw : St_away) (ab : St_above) (ex : St_exists) (par : St_par) (wts : St_weights)
    {π : Fin k → AutomorphicTensorProduct.CF F} {D : Split (PadicAlgCl ℓ) r fun j => (π j).rk}
    {ρs : ∀ j, Gal(AlgebraicClosure F/F) →* GL (Fin (π j).rk) (PadicAlgCl ℓ)} (rep : D.Rep ρ ρs) (g : IsGeometric ρ) (gs : ∀ j, IsGeometric (ρs j))
    (h : ∀ j, ∃ w, ReciprocityAllWeights.LocalGlobalCompatibility.IsExact σ ((ρs j).comp i.autCongr.toMonoidHom) (π j).f w)
    (τ : ∀ a : AutomorphicTensorProduct.CF F, Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin a.rk) (PadicAlgCl ℓ)) (hτ : ∀ j, IsIrreducible (τ (π j)) ∧ (∃ w, ReciprocityAllWeights.LocalGlobalCompatibility.IsExact σ (τ (π j)) (π j).f w) ∧
      ReciprocityAllWeights.LocalGlobalCompatibility.UnramifiedAway σ (τ (π j)) (π j).f ∧ ReciprocityAllWeights.LocalGlobalCompatibility.CrystallineAbove σ (τ (π j)) (π j).f)
    (char : ∀ j g, (τ (π j) g).val.charpoly = (ρs j (i.autCongr g)).val.charpoly) :
    ∃ wt, IsExact σ (ρ.comp i.autCongr.toMonoidHom) (fam π) wt := by
  let wt (a : AutomorphicTensorProduct.CF F) : ℤ := Classical.epsilon fun w => ∃ R, ReciprocityAllWeights.LocalGlobalCompatibility.IsExact σ R a.f w
  replace h (j) : ReciprocityAllWeights.LocalGlobalCompatibility.IsExact σ ((ρs j).comp i.autCongr.toMonoidHom) (π j).f (wt (π j)) := by
    obtain ⟨w, h⟩ := h j
    obtain ⟨R, h'⟩ := Classical.epsilon_spec (p := fun w => ∃ R, ReciprocityAllWeights.LocalGlobalCompatibility.IsExact σ R (π j).f w) ⟨w, _, h⟩
    obtain rfl : w = wt (π j) := weight_unique (π j).2 h h'
    exact h
  clear_value wt
  refine ⟨wt, (sum_fam π _).trans (C _ _ _ _ D).1, forall_fam.2 fun j => (h j).tempered, fun v => ⟨ex F i ℓ r ρ g v, fun V hV => ?_⟩,
    fun e => ?_, fun v e c place conj => ?_, τ, forall_fam.2 fun j => ⟨(hτ j).1, ?_, (hτ j).2.2⟩, fun g => ?_⟩
  · obtain ⟨D', Vs, a, b⟩ := exists_split i C aw ab rep g gs hV
    refine (par _ _ σ.toRingHom _ _ _ D' V Vs a).trans (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (bind_fam π _).symm)
    exact (b j).elim (fun t => ((h j).away v t.1).2 _ t.2) fun t => ((h j).above v t.1).2 _ t.2
  · choose a ha using fun j => ((h j).weights e).1.exists
    have own := wts F ℓ r k _ D (ρ.comp i.autCongr.toMonoidHom) (fun j => (ρs j).comp i.autCongr.toMonoidHom) e a (C _ _ _ _ D).1 (fun g => rep _) ha
    have key (j) : ((π j).f.parameterAtEmbedding (σ.toRingHom.comp (e.comp (algebraMap F CharactersWithLocalConditions.Qb)))).map (fun x => (wt (π j) - x.1) / 2) = a j := by
      rw [((h j).weights e).2 _ (ha j), Multiset.map_map]
      exact (Multiset.map_congr rfl fun b _ => show (wt (π j) - (wt (π j) - 2 * b)) / 2 = id b by simp).trans (Multiset.map_id _)
    refine ⟨⟨_, own, fun b hb => hb.unique own⟩, fun b hb => ⟨fun p => (p.f.parameterAtEmbedding (σ.toRingHom.comp (e.comp (algebraMap F CharactersWithLocalConditions.Qb)))).map
      fun x => (wt p - x.1) / 2, ?_, forall_fam.2 fun j => ?_⟩⟩
    · rw [hb.unique own, bind_fam]
      exact Finset.sum_congr rfl fun j _ => (key j).symm
    · beta_reduce
      rw [key j]
      exact ((h j).weights e).2 _ (ha j)
  · rw [sum_fam]
    refine (congrArg σ ((C _ _ _ _ D).2 _ _ (rep _)).2).trans ((map_sum σ _ _).trans (Finset.sum_congr rfl fun j _ => ?_))
    exact (h j).sign v e c place conj
  · obtain ⟨w, t⟩ := (hτ j).2.1
    obtain rfl : w = wt (π j) := weight_unique (π j).2 t (h j)
    exact t
  · rw [fam, Multiset.map_map]
    exact ((C _ _ _ _ D).2 _ _ (rep _)).1.trans (Finset.prod_congr rfl fun j _ => (char j g).symm)

omit [NumberField F] in
theorem irreducibleGeometric (g : IsGeometric ρ) (h : IsIrreducible ρ) : ReciprocityAllWeights.GaloisAwayFromEll.IsIrreducibleGeometric ρ := ⟨g.1, h.2, g.2, g.3⟩

theorem glue (rec : ReciprocityAllWeights.GaloisAwayFromEll.Reciprocity) (exact : ReciprocityAllWeights.LocalGlobalCompatibility.Untwisted) (good : ReciprocityAllWeights.LocalGlobalCompatibility.GoodPlaces) (one : ReciprocityAllWeights.FrobeniusSemisimplicity₂.FrobeniusSemisimplicity)
    (dec : St_decompose) (asm : St_assemble) (ss : St_semisimple) (C : St_charpoly) (bn : BrauerNesbittTheorem) (fss : FrobeniusSemisimpleDirectSum) (par : St_par)
    (geo : St_geometric) (wts : St_weights) (ex : St_exists) (aw : St_away) (ab : St_above) : IsobaricReciprocity := by
  refine ⟨rec.1, fun F _ i ℓ _ σ => ?_⟩
  have main (r) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (g : IsGeometric ρ) (s : IsSemisimple ρ) :
      ∃ (k : ℕ) (π : Fin k → AutomorphicTensorProduct.CF F) (D : Split (PadicAlgCl ℓ) r fun j => (π j).rk) (ρs : _), D.Rep ρ ρs ∧ (∀ j, IsIrreducible (ρs j)) ∧
        (∀ j, IsGeometric (ρs j)) ∧ (∀ j, ReciprocityAllWeights.GaloisAwayFromEll.IsLAlgebraic (π j).f) ∧ ∀ j, ReciprocityAllWeights.GaloisAwayFromEll.Matches σ (ρs j) (π j).f := by
    obtain ⟨k, n, D, ρs, rep, irr⟩ := dec _ _ r ρ s
    have gs := (geo F ℓ r k n D ρ ρs rep).1 g
    choose P alg m using fun j => (rec.2 F i ℓ σ (n j) (irr j).1).automorphic (ρs j) (irreducibleGeometric (gs j) (irr j))
    exact ⟨k, fun j => AutomorphicTensorProduct.cf (P j) (irr j).1, D, ρs, rep, irr, gs, alg, m⟩
  refine ⟨fun π => (rec.2 F i ℓ σ _ π.2).components π.f, fun A alg => ?_, fun r ρ g s => ?_, fun r ρ A A₁ => form_unique, fun r ρ A => rank_eq,
    fun r ρ ρ₁ A c s c₁ s₁ h => ⟨fun h₁ => bn dec _ _ r ρ ρ₁ s s₁ (trace_eq c c₁ h h₁), matches_of_isomorphic h⟩,
    fun r ρ A g s h => ?_, fun r ρ g s v V hV => ?_⟩
  · obtain ⟨k, π, rfl⟩ := exists_fam A
    choose ρs g m using fun j : Fin k => (rec.2 F i ℓ σ _ (π j).2).galois (π j).f ((forall_fam (Q := fun a => ReciprocityAllWeights.GaloisAwayFromEll.IsLAlgebraic a.f)).1 alg j)
    obtain ⟨D, ρ, rep⟩ := asm _ _ (AutomorphicTensorProduct.rank (fam π)) k _ ρs (sum_fam π AutomorphicTensorProduct.CF.rk).symm
    exact ⟨ρ, (geo F ℓ _ k _ D ρ ρs rep).2 fun j => ⟨(g j).1, (g j).3, (g j).4⟩, (ss _ _ _ _ _ D ρ ρs rep fun j => ⟨(π j).2, (g j).2⟩).1,
      matches_fam C rep m⟩
  · obtain ⟨k, π, D, ρs, rep, -, -, alg, m⟩ := main r ρ g s
    exact ⟨fam π, forall_fam.2 alg, matches_fam C rep m⟩
  · obtain ⟨k, π, D, ρs, rep, irr, gs, alg, m⟩ := main r ρ g s
    obtain rfl := form_unique (matches_fam C rep m) h
    choose! τ ig mτ using fun a : AutomorphicTensorProduct.CF F => (rec.2 F i ℓ σ _ a.2).galois a.f
    refine ⟨forall_fam.2 alg, (card_fam π).symm ▸ (ss _ _ _ _ _ D ρ ρs rep irr).2, isExact_fam i C aw ab ex par wts rep g gs (fun j =>
      exact rec F i ℓ σ _ (ρs j) (π j).f (π j).2 (irreducibleGeometric (gs j) (irr j)) (m j)) (fun a => (τ a).comp i.autCongr.toMonoidHom)
      (fun j => ⟨⟨(π j).2, fun W st => (ig _ (alg j)).2 W (i.autCongr.surjective.forall.2 st)⟩,
        exact rec F i ℓ σ _ _ _ (π j).2 (ig _ (alg j)) (mτ _ (alg j)), good rec F i ℓ σ _ _ _ (π j).2 (ig _ (alg j)) (mτ _ (alg j))⟩) fun j x => ?_⟩
    obtain ⟨T, hT⟩ := ((rec.2 F i ℓ σ _ (π j).2).representation_unique _ _ _ (ig _ (alg j)) (gs j).1 (mτ _ (alg j))).1 (m j)
    rw [hT, ReciprocityAllWeights.GaloisAwayFromEll.charpoly_conj]
    rfl
  · obtain ⟨k, π, D, ρs, rep, irr, gs, -⟩ := main r ρ g s
    obtain ⟨D', Vs, a, b⟩ := exists_split i C aw ab rep g gs hV
    exact fss _ _ _ _ _ D' V Vs a fun j => one F i ℓ _ (ρs j) (irr j).1 (irreducibleGeometric (gs j) (irr j)) v _ (b j)

theorem independence (h : IsobaricReciprocity) : IsobaricIndependence := by
  intro F _ i ℓ ℓ₁ _ _ σ σ₁ r ρ ρ₁ A g s g₁ s₁ m m₁ v V V₁ hV hV₁
  obtain ⟨-, -, _, e⟩ := (h.2 F i ℓ σ).compatible r ρ A g s m
  obtain ⟨-, -, _, e₁⟩ := (h.2 F i ℓ₁ σ₁).compatible r ρ₁ A g₁ s₁ m₁
  exact (WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1.inj (WeilDeligneTheory.ptV F v) r _ _).2 (ReciprocityAllWeights.FrobeniusSemisimplicity₂.frobeniusSemisimple_map_complex (x := WeilDeligneTheory.ptV F v) ((h.2 F i ℓ σ).frobenius r ρ g s v V hV) _)
    (ReciprocityAllWeights.FrobeniusSemisimplicity₂.frobeniusSemisimple_map_complex (x := WeilDeligneTheory.ptV F v) ((h.2 F i ℓ₁ σ₁).frobenius r ρ₁ g₁ s₁ v V₁ hV₁) _) (((e.finite v).2 V hV).trans ((e₁.finite v).2 V₁ hV₁).symm)

end MainClauses.ArithmeticGeometry.IsobaricReciprocityDirectSums
