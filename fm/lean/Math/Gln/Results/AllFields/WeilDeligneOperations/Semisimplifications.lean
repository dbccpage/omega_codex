import Gln.Results.AllFields.WeilDeligneOperations.Existence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (Isob dualI twI)
open MainClauses.ArithmeticGeometry.FunctorialOperations (ComplexWeilDeligne Rep IsComplexWeilDeligneOf Weights Corresponds IsProduct st_wd st_weights)
open MainClauses.ArithmeticGeometry.FunctorialOperations.Galois

variable {F : Fld} [NumberField F] {i : Qb ≃ₐ[F] AlgebraicClosure F} {ℓ n m : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {ρ ρ₀ : Rep F ℓ n} {A B Y : Isob F}

theorem IsPair.model (p : IsPair i σ ρ A) : ∃ ρ₀ : Rep F ℓ n, (∀ g, (ρ₀ g).val.charpoly = (ρ g).val.charpoly) ∧ (∀ g, (ρ₀ g).val.trace = (ρ g).val.trace) ∧
    Corresponds i σ ρ₀ A ∧ ∀ e h, Weights i ρ e h → Weights i ρ₀ e h :=
  p.semisimplification.1.imp fun ρ₀ s => ⟨s.2, fun g => PureGeometricRepresentations.trace_eq (s.2 g), (p.semisimplification.2 ρ₀ s).1, fun e h => ((p.semisimplification.2 ρ₀ s).2 e h).1⟩

theorem IsPair.par (p : IsPair i σ ρ A) {w} (h : PureOf i σ ρ w) {v V} (hV : IsComplexWeilDeligneOf i σ ρ v V) : V.par = finiteParameter (ptV F v) A := by
  obtain ⟨V, hV, rfl⟩ := hV
  exact (((p.pure w).2 h).1.finite v).2 V hV

theorem IsPair.weights (p : IsPair i σ ρ A) (e h) : Weights i ρ e h ↔
    h.map (Int.cast : ℤ → ℂ) = (BaseChangeAndInduction.pE A (σ.toRingHom.comp (e.comp (algebraMap F Qb)))).map fun a => -(a.2 + (a.1 : ℂ) / 2) := by
  obtain ⟨ρ₀, s⟩ := p.semisimplification.1
  exact ((p.semisimplification.2 ρ₀ s).2 e h).trans (st_weights F i ℓ n σ ρ₀ A (p.semisimplification.2 ρ₀ s).1 e h)

theorem IsPair.pure_iff (p : IsPair i σ ρ A) (v) {w : ℤ} : PureOf i σ ρ w ↔ ∀ a ∈ finiteParameter (ptV F v) A, a.2 = -(w : ℝ) / 2 := by
  rw [(p.pure w).1, Growth.exponents_eq A v]
  exact ⟨fun h a m => h ⟨a, m, rfl⟩, fun h _ ⟨a, m, e⟩ => e ▸ h a m⟩

theorem pure_product {l : ℕ} {ρ' : Rep F ℓ m} {τ : Rep F ℓ l} (p : IsPair i σ ρ A) (p' : IsPair i σ ρ' B) (q : IsPair i σ τ Y) (y : IsProduct A B Y) {w w'}
    (h : PureOf i σ ρ w) (h' : PureOf i σ ρ' w') : PureOf i σ τ (w + w') := by
  obtain ⟨v⟩ := Growth.place F
  refine (q.pure_iff v).2 fun a mem => ?_
  rw [y.fin] at mem
  obtain ⟨b, mb, mem⟩ := Multiset.mem_bind.1 mem
  obtain ⟨c, mc, mem⟩ := Multiset.mem_bind.1 mem
  obtain ⟨d, -, rfl⟩ := Multiset.mem_map.1 mem
  change b.2 + c.2 = _
  rw [(p.pure_iff v).1 h b mb, (p'.pure_iff v).1 h' c mc]
  push_cast
  ring

theorem geometric_sum {ρ' : Rep F ℓ m} {τ} (t : IsSum ρ ρ' τ) (g : IsGeometric ρ) (g' : IsGeometric ρ') : IsGeometric τ := by
  refine geometric_of_coefficient fun a b => ?_
  obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective a <;> obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective b <;>
    simp only [t _, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  · exact ⟨_, ρ, entryLinearMap _ _ a b, g, fun _ => rfl⟩
  · exact ⟨_, ρ, 0, g, fun _ => rfl⟩
  · exact ⟨_, ρ, 0, g, fun _ => rfl⟩
  · exact ⟨_, ρ', entryLinearMap _ _ a b, g', fun _ => rfl⟩

variable [Fact St_character]

theorem pair_iff (g : IsGeometric ρ) (s : IsSemisimplification ρ ρ₀) (Y) : IsPair i σ ρ Y ↔ Corresponds i σ ρ₀ Y :=
  ⟨fun p => (p.semisimplification.2 ρ₀ s).1, fun c => isPair g ((matches_congr s.2).1 c.weak)⟩

theorem sums (p : IsPair i σ ρ A) : ReciprocityDirectSums i σ ρ A := fun n' ρ' B p' => by
  refine ⟨exists_isSum ρ ρ', fun τ t => ⟨geometric_sum t p.geometric p'.geometric, t.charpoly⟩, fun τ g c => ?_⟩
  have q : IsPair i σ τ (A + B) := isPair g (by
    filter_upwards [p.weak, p'.weak] with v a b
    refine ⟨fun π mem => (Multiset.mem_add.1 mem).elim (a.1 π) (b.1 π), fun 𝔓 max lies s frob => ?_⟩
    rw [c, Polynomial.map_mul, Polynomial.roots_mul (mul_ne_zero ((charpoly_monic _).map _).ne_zero ((charpoly_monic _).map _).ne_zero),
      a.2 𝔓 max lies s frob, b.2 𝔓 max lies s frob]
    exact (Multiset.add_bind ..).symm)
  have add (v) : finiteParameter (ptV F v) (A + B) = finiteParameter (ptV F v) A + finiteParameter (ptV F v) B := Multiset.add_bind ..
  refine ⟨q, fun e h h' a b => (q.weights e _).2 ?_, fun w a b => ?_⟩
  · rw [Multiset.map_add, (p.weights e h).1 a, (p'.weights e h').1 b, ← Multiset.map_add]
    exact congrArg (Multiset.map _) (Multiset.add_bind ..).symm
  · have k : PureOf i σ τ w := (q.pure w).1.2 (Growth.exponents_add A B ▸ Set.union_subset ((p.pure w).1.1 a) ((p'.pure w).1.1 b))
    exact ⟨k, fun v V V' U x y z => by rw [q.par k z, p.par a x, p'.par b y, add]⟩

theorem subquotient (p : IsPair i σ ρ A) : Subquotient i σ ρ A := fun m τ sub => by
  obtain ⟨k, l, S, Q, iS, iQ, tr⟩ := exists_complement sub
  obtain ⟨T, t⟩ := exists_isSum S Q
  obtain ⟨U, u⟩ := exists_isSum τ T
  have tr' (g) : (ρ g).val.trace = (U g).val.trace := by rw [tr, u.character, t.character]
  obtain rfl : n = m + (k + l) := by
    have := tr' 1
    simp only [map_one, Units.val_one, trace_one, Fintype.card_fin] at this
    exact_mod_cast this
  obtain ⟨B, q, -⟩ := (existence F i ℓ m σ τ (geometric_image (PureGeometricRepresentations.isImage_of_isSubquotient sub) p.geometric)).1
  obtain ⟨C, q', -⟩ := (existence F i ℓ _ σ T (geometric_sum t (geometric_image iS p.geometric) (geometric_image iQ p.geometric))).1
  obtain rfl : A = B + C := (existence F i ℓ _ σ ρ p.geometric).1.unique p
    ((sums q _ T C q').2.2 ρ p.geometric fun g => (charpoly_of_character σ.toRingHom tr' g).trans (u.charpoly g)).1
  refine ⟨B, le_self_add, q, fun e h h' a b => (Multiset.map_le_map_iff (Int.cast_injective (α := ℂ))).1 ?_, fun w a => ?_⟩
  · rw [(p.weights e h).1 a, (q.weights e h').1 b]
    exact Multiset.map_le_map (le_self_add.trans (Multiset.add_bind ..).ge)
  · have k : PureOf i σ τ w := (q.pure w).1.2 (Set.subset_union_left.trans (Growth.exponents_add B C ▸ (p.pure w).1.1 a))
    refine ⟨k, fun v V U x y => ?_⟩
    rw [q.par k y, p.par a x]
    exact le_self_add.trans (Multiset.add_bind ..).ge

theorem tensor (p : IsPair i σ ρ A) : Tensor i σ ρ A := fun n' ρ' B p' => by
  refine ⟨System.exists_isTensor ρ ρ', fun τ t => ?_⟩
  obtain ⟨ρ₀, -, tr, c, wt⟩ := p.model
  obtain ⟨ρ₁, -, tr', c', wt'⟩ := p'.model
  obtain ⟨⟨τ₀, t₀⟩, all⟩ := exactOperations.2.2.2.2.2.2.2.1 F i ℓ n σ ρ₀ A c n' ρ₁ B c'
  obtain ⟨key, -, wτ⟩ := all τ₀ t₀
  obtain ⟨Y, y, -⟩ := ((exactOperations.2.2.2.1 F A).1 B).1
  have g := System.isGeometric_tensor t p.geometric p'.geometric
  have s : IsSemisimplification τ τ₀ := ⟨((key Y).2 y).semisimple, charpoly_of_character σ.toRingHom fun g => by
    rw [character_tensor t, character_tensor t₀, tr, tr']⟩
  have q := (pair_iff g s Y).2 ((key Y).2 y)
  refine ⟨g, fun Y => (pair_iff g s Y).trans (key Y), fun e h h' a b => weights_congr g (fun t => (s.2 t).symm) (wτ e h h' (wt e h a) (wt' e h' b)),
    fun w w' a b => ⟨pure_product p p' q y a b, fun v V V' U x x' z => ?_⟩⟩
  obtain ⟨T, k, e, -⟩ := st_wd.tensor _ _ _ V V'
  exact ⟨T, k, by rw [q.par (pure_product p p' q y a b) z, y.fin, e, p.par a x, p'.par b x']; rfl⟩

theorem contragredient (p : IsPair i σ ρ A) : DualIsContragredient i σ ρ A := by
  obtain ⟨ρ₀, ch, -, c, wt⟩ := p.model
  obtain ⟨d, -, wτ⟩ := exactOperations.2.2.2.2.2.2.2.2.1 F i ℓ n σ ρ₀ A c
  have g := DualFunctionalEquation.st_geometric F ℓ n ρ p.geometric
  have s : IsSemisimplification (dual ρ) (dual ρ₀) := ⟨d.semisimple, fun g => by
    rw [DualFunctionalEquation.dual_val_eq, DualFunctionalEquation.dual_val_eq, charpoly_transpose, charpoly_transpose, ch]⟩
  have q := (pair_iff g s _).2 d
  refine ⟨q, fun e h a => weights_congr g (fun t => (s.2 t).symm) (wτ e h (wt e h a)), fun w a => ?_⟩
  have k : PureOf i σ (dual ρ) (-w) := by
    obtain ⟨v⟩ := Growth.place F
    refine (q.pure_iff v).2 fun b mem => ?_
    rw [(Grand.dual_par A).1] at mem
    obtain ⟨b', mb, rfl⟩ := Multiset.mem_map.1 mem
    change -b'.2 = _
    rw [(p.pure_iff v).1 a b' mb]
    push_cast
    ring
  refine ⟨k, fun v V U x z => ?_⟩
  obtain ⟨T, t, e, -⟩ := st_wd.dual _ _ V
  exact ⟨T, t, by rw [q.par k z, (Grand.dual_par A).1, e, p.par a x]⟩

theorem twist (p : IsPair i σ ρ A) : Twist i σ ρ A := by
  obtain ⟨ρ₀, -, tr, c, -⟩ := p.model
  obtain ⟨one, two⟩ := exactOperations.2.2.2.2.2.2.2.2.2.1 F i ℓ n σ ρ₀ A c
  have key (χ : Rep F ℓ 1) (geo : IsGeometric χ) (τ₀ : Rep F ℓ n) (val₀ : ∀ g, (τ₀ g).val = (χ g).val 0 0 • (ρ₀ g).val) (Y) (y : Corresponds i σ τ₀ Y) :
      ∃ τ : Rep F ℓ n, (∀ g, (τ g).val = (χ g).val 0 0 • (ρ g).val) ∧ IsPair i σ τ Y := by
    obtain ⟨T, t⟩ := System.exists_isTensor ρ χ
    have mul (a b) : (χ (a * b)).val 0 0 = (χ a).val 0 0 * (χ b).val 0 0 := by simp [Matrix.mul_apply]
    let τ : Rep F ℓ n := MonoidHom.toHomUnits ⟨⟨fun g => (χ g).val 0 0 • (ρ g).val, by simp⟩, fun a b => by
      simp only [mul, map_mul ρ, Units.val_mul, smul_mul_smul_comm]⟩
    have val (g) : (τ g).val = (χ g).val 0 0 • (ρ g).val := rfl
    clear_value τ
    refine ⟨τ, val, (pair_iff (geometric_of_coefficient fun a b => ⟨_, T, entryLinearMap _ _ (finProdFinEquiv (a, 0)) (finProdFinEquiv (b, 0)),
      System.isGeometric_tensor t p.geometric geo, fun g => ?_⟩) ⟨y.semisimple, charpoly_of_character σ.toRingHom fun g => ?_⟩ Y).2 y⟩
    · simp [t g, val, mul_comm]
    · rw [val, val₀, trace_smul, trace_smul, tr]
  refine ⟨fun χ geo => ?_, fun j => ?_⟩
  · obtain ⟨η, cχ, τ₀, val₀, y⟩ := one χ geo
    obtain ⟨τ, val, q⟩ := key χ geo τ₀ val₀ _ y
    exact ⟨η, cχ, τ, val, q, fun w w' => pure_product p (isPair geo cχ.weak) q ((exactOperations.2.2.2.1 F A).2.1 η)⟩
  · obtain ⟨τ₀, val₀, y⟩ := two j
    obtain ⟨B, b, -⟩ := ((exactOperations.2.2.1 F i ℓ σ).2 1 1 geometric_one (MainClauses.ArithmeticGeometry.FunctorialOperations.semisimple_one 1)).1
    obtain ⟨χ, vχ, cχ⟩ := (exactOperations.2.2.2.2.2.2.2.2.2.1 F i ℓ 1 σ 1 B b).2 j
    have e (g) : (χ g).val 0 0 = tateCharacter F ℓ j g := by simp [vχ]
    obtain ⟨τ, val, q⟩ := key χ cχ.geometric τ₀ (fun g => by rw [val₀, e]) _ y
    refine ⟨τ, fun g => by rw [val, e], q, fun w a => ?_⟩
    obtain ⟨v⟩ := Growth.place F
    refine (q.pure_iff v).2 fun b mem => ?_
    rw [show (-j : ℂ) = ((-j : ℝ) : ℂ) by push_cast; rfl, (Grand.shift_twist A _).1] at mem
    obtain ⟨b', mb, rfl⟩ := Multiset.mem_map.1 mem
    change b'.2 + _ = _
    rw [(p.pure_iff v).1 a b' mb]
    push_cast
    ring

theorem restriction (p : IsPair i σ ρ A) : Restriction i σ ρ A := fun K _ j h => by
  refine ⟨System.exists_restriction h, fun res t => ?_⟩
  obtain ⟨ρ₀, ch, -, c, wt⟩ := p.model
  obtain ⟨key, -, wτ⟩ := (exactOperations.2.2.2.2.2.2.2.2.2.2.1 F i ℓ n σ ρ₀ A c K j h).2 res t
  obtain ⟨Y, y, -⟩ := (exactOperations.2.2.2.2.2.1 F K h A).1
  have g := System.isGeometric_restrict t p.geometric
  have s : IsSemisimplification (ρ.comp res) (ρ₀.comp res) := ⟨((key Y).2 y).semisimple, fun g => ch _⟩
  have q := (pair_iff g s Y).2 ((key Y).2 y)
  refine ⟨g, fun Y => (pair_iff g s Y).trans (key Y), fun e h a => weights_congr g (fun t => (s.2 t).symm) (wτ e h (wt e h a)), fun u a => ?_⟩
  have k : PureOf j σ (ρ.comp res) u := by
    obtain ⟨w⟩ := Growth.place K
    refine (q.pure_iff w).2 fun b mem => ?_
    rw [y.fin (AutomorphicTensorProduct.und h w) w (BaseChangeAndInduction.placeUnder_eq_iff_comap₂.1 rfl).symm] at mem
    obtain ⟨b, mb, mem⟩ := Multiset.mem_bind.1 mem
    obtain ⟨d, -, rfl⟩ := Multiset.mem_map.1 mem
    exact (p.pure_iff _).1 a b mb
  refine ⟨k, fun v w V U o x z => ?_⟩
  obtain ⟨T, t, e, -⟩ := st_wd.restriction _ _ _ _ V (AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver o)
  exact ⟨T, t, by rw [q.par k z, y.fin v w o, e, p.par a x]⟩

theorem induction (p : IsPair i σ ρ A) : Induction i σ ρ A := fun k _ j h => by
  refine ⟨System.exists_restriction h, fun res t => ⟨System.exists_induced t ρ, fun m τ ind => ?_⟩⟩
  obtain ⟨ρ₀, -, tr, c, wt⟩ := p.model
  obtain ⟨⟨m₀, τ₀, ind₀⟩, all⟩ := (exactOperations.2.2.2.2.2.2.2.2.2.2.2 F i ℓ n σ ρ₀ A c k j h).2 res t
  obtain rfl : m = m₀ := Fin.equiv_iff_eq.1 ⟨ind.choose.symm.trans ind₀.choose⟩
  obtain ⟨rank, key, -, wτ⟩ := all m τ₀ ind₀
  obtain ⟨Y, y, -⟩ := (exactOperations.2.2.2.2.2.2.1 k F h A).1
  have g : IsGeometric τ := ⟨System.continuous_induced t p.geometric ind, System.ramified_induced t p.geometric ind,
    System.isDeRham_induced t p.geometric.deRham ind⟩
  have := System.Clifford.finiteIndex t.choose_spec.2
  have := Fintype.ofFinite (Gal(AlgebraicClosure k/k) ⧸ res.range)
  have s : IsSemisimplification τ τ₀ := ⟨((key Y).2 y).semisimple, charpoly_of_character σ.toRingHom fun g => by
    rw [character_induced ind, character_induced ind₀, funext tr]⟩
  have q := (pair_iff g s Y).2 ((key Y).2 y)
  refine ⟨rank, g, fun Y => (pair_iff g s Y).trans (key Y), fun e h a => weights_congr g (fun t => (s.2 t).symm) (wτ e h fun t => wt _ _ (a t)), fun u a => ?_⟩
  have pure : PureOf j σ τ u := by
    obtain ⟨v⟩ := Growth.place k
    refine (q.pure_iff v).2 fun b mem => ?_
    rw [y.fin] at mem
    obtain ⟨w, -, mem⟩ := Multiset.mem_sum.1 mem
    obtain ⟨b, mb, mem⟩ := Multiset.mem_bind.1 mem
    obtain ⟨d, -, rfl⟩ := Multiset.mem_map.1 mem
    exact (p.pure_iff _).1 a b mb
  refine ⟨pure, fun v U V x z => ?_⟩
  rw [q.par pure z, y.fin]
  exact congrArg (indFin h · v) (funext fun w => (p.par a (x w)).symm)

end MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
