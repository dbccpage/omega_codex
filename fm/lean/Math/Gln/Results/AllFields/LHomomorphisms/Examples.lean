import Gln.Results.AllFields.LHomomorphisms.ExamplesCriterion

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex Kronecker
open scoped Classical Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Rest.Ex
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory FunctorialOperations LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld Gal GalOver)
open AutomorphicTensorProduct (Isob dualI twI)
open BaseChangeAndInduction (cjI)
open Topology

variable {k K L : Fld} {s m : ℕ} {E : Fin s → Fld} {n : Fin s → ℕ}

def down (h : K ≤ L) : Emb k L → Emb k K := Subgroup.quotientSubgroupOfMapOfLE _ (CharactersWithLocalConditions.Gal_anti h)
theorem down_smul (h : K ≤ L) (g : Gal k) (t : Emb k L) : down h (g • t) = g • down h t := QuotientGroup.induction_on t fun _ => rfl
theorem eq_iff {a b : Gal k} : (a : Emb k K) = b ↔ (a : GQ)⁻¹ * b ∈ Gal K := QuotientGroup.eq
theorem out_mem (a : Gal k) : (a : GQ)⁻¹ * (a : Emb k K).out ∈ Gal K := eq_iff.1 (QuotientGroup.out_eq' _).symm
theorem out_one : (((1 : Gal k) : Emb k K).out : GQ) ∈ Gal K := by simpa only [OneMemClass.coe_one, inv_one, one_mul] using out_mem (K := K) (1 : Gal k)
theorem fix_one {g : Gal k} (h : g.1 ∈ Gal K) : g⁻¹ • ((1 : Gal k) : Emb k K) = (1 : Gal k) := (LGroupRepresentations.smul_one_iff _).2 (inv_mem h)

theorem down_iff (h : k ≤ K) (h' : K ≤ L) (t : Emb k K) (z : Emb k L) : down h' z = t ↔ ∃ y, above h t y = z := by
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
    let y : Gal K := ⟨_, eq_iff.1 ((QuotientGroup.out_eq' t).trans e.symm)⟩
    refine ⟨y, (eq_iff.2 ?_).symm⟩
    have := out_mem (K := L) y
    rw [_root_.mul_inv_rev, inv_inv, mul_assoc] at this
    exact this
  · rintro ⟨y, rfl⟩
    refine ((eq_iff (b := t.out * Subgroup.inclusion (CharactersWithLocalConditions.Gal_anti h) y.out)).2 ?_).symm.trans (QuotientGroup.out_eq' t)
    rw [Subgroup.coe_mul, inv_mul_cancel_left]
    exact y.out.2
theorem above_inj (h : k ≤ K) (t : Emb k K) : Function.Injective (above h t : Emb K L → _) := fun y y' e => by
  have := eq_iff.1 e
  rw [Subgroup.coe_mul, Subgroup.coe_mul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] at this
  exact (QuotientGroup.out_eq' y).symm.trans (((eq_iff (a := y.out) (b := y'.out)).2 this).trans (QuotientGroup.out_eq' y'))

theorem pow_left (a : ComplexLGroup k E n) {i t} (h : a.right⁻¹ • t = t) (j : ℕ) : (a ^ j).left i t = a.left i t ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', pow_succ', mul_left, h, ih]

theorem trace_reindex {X : Type} [Fintype X] (e : X ≃ Fin m) (M : Matrix X X ℂ) : (reindex e e M).trace = M.trace := e.symm.sum_comp fun x => M x x
theorem reindex_mul {X : Type} [Fintype X] (e : X ≃ Fin m) (M N : Matrix X X ℂ) : reindex e e (M * N) = reindex e e M * reindex e e N := (submatrix_mul_equiv ..).symm

variable [NumberField k] [NumberField K] [∀ i, NumberField (E i)] (S : PrimeCharacterConditions)
include S

theorem char_lift {n : ℕ} {r : GL (Fin n) ℂ →* GL (Fin m) ℂ} {A Y : Isob k} (alg : IsAlgebraic r) (rk : AutomorphicTensorProduct.rank A = n) (y : IsLift r A Y) {Q : Ideal (𝓞 Qb)} (hQ : Q.IsMaximal)
    (g : WW k Q × SU2) {a : GL (Fin n) ℂ} (h : ∀ j : ℕ, (a ^ j).val.trace = characterAt A Q (g.1 ^ j) (g.2 ^ j)) : (r a).val.trace = characterAt Y Q g.1 g.2 := by
  have one := (exactLiftsMore.2.2.2.2.2.1 k n m r A Y alg rk y).1
  obtain ⟨dec, ag⟩ := exactLifts.2.2.2.2.2.2.2.1 k
  obtain ⟨s, f, x, u, rfl⟩ := dec A
  obtain ⟨⟨β, st⟩, ag⟩ := ag s n f u (by simpa only [rank_sum, rank_twist] using rk)
  obtain ⟨φ, -, p⟩ := exists_par S (E := fun _ => k) (fun i => ⟨le_rfl, u i⟩) x hQ
  refine (Std.trace_eq st_alg alg (g' := β (φ g)) fun j => ?_).trans (p (((ag m r β alg st).2 x Y).2 y) g)
  rw [h, ← map_pow, ← map_pow]
  exact (p (((ag n (.id _) β SatoTateMaximalCompact.ZariskiClosure.entry_mem st).2 x _).2 one) (g ^ j)).symm

variable (lE : ∀ i, k ≤ E i)
include lE

theorem composite (i) {r : GL (Fin (n i)) ℂ →* GL (Fin m) ℂ} (alg : IsAlgebraic r) {R : (∀ i, Isob (E i)) → Isob (E i) → Prop}
    (key : ∀ B, AutomorphicTensorProduct.rank (B i) = n i → (∃ Y, R B Y) ∧ ∀ Y, R B Y → IsLift r (B i) Y) : Example (k := k) (n := n) (fun a t => (r (a.left i t)).val) R := by
  refine example_of S lE (lE i) (fun a t => (r (a.left i t)).val) (fun a b t => by rw [mul_left, map_mul, Units.val_mul]) (.of_forall fun g t => congrArg Units.val (map_one r))
    (fun t p q => ?_) fun B rk => ⟨(key B (rk i)).1, fun Y w φ g y p o => ?_⟩
  · exact SatoTateMaximalCompact.ZariskiClosure.ind (P := fun φ => (fun a : ComplexDualGroup k E n => φ (a i t)) ∈ Reg k E n) (entry_mem i t) (entry_inv_mem i t) (fun c => algebraMap_mem _ c)
      (fun _ _ => add_mem) (fun _ _ => mul_mem) _ (alg p q)
  · refine char_lift S alg (rk i) ((key B (rk i)).2 Y y) (ptV _ w).max (⟨g.1, (Ind.mem_sub (lE i) (ptV _ w).max _).2 ⟨g.1.2, o⟩⟩, g.2) fun j => ?_
    rw [← pow_left _ (fix_one ((p.right g).symm ▸ o)), ← map_pow]
    exact p.one (g ^ j) i (pow_mem o j)

theorem blocks (le : k ≤ K) {ι : Type} [Fintype ι] [DecidableEq ι] (b : ι → Fin s) (h : ∀ p, E (b p) ≤ K) (e : (Σ p, Fin (n (b p))) ≃ Fin m) {R : (∀ i, Isob (E i)) → Isob K → Prop}
    (key : ∀ B, (∃ Y, R B Y) ∧ ∀ Y, R B Y → ∀ w c, ∀ g ∈ Gal K, ∑ p, characterAt (B (b p)) (ptV K w).P g c = characterAt Y (ptV K w).P g c) :
    Example (k := k) (n := n) (fun a t => reindex e e (blockDiagonal' fun p => (a.left (b p) t).val)) R := by
  refine example_of S lE le (fun a t => reindex e e (blockDiagonal' fun p => (a.left (b p) (down (h p) t)).val)) (fun a c t => ?_)
    (.of_forall fun g t => (congrArg _ blockDiagonal'_one).trans (submatrix_one_equiv _)) (fun t p q => ?_) fun B _ => ⟨(key B).1, fun Y w φ g y p o => ?_⟩
  · simp only [← reindex_mul, ← blockDiagonal'_mul, down_smul]
    rfl
  · simp only [reindex_apply, submatrix_apply, blockDiagonal'_apply]
    split_ifs
    exacts [entry_mem _ _ _ _, zero_mem _]
  · rw [trace_reindex, trace_blockDiagonal', ← (key B).2 Y y w _ _ o]
    exact Finset.sum_congr rfl fun q _ => p.one g _ (CharactersWithLocalConditions.Gal_anti (h q) o)

omit lE

theorem baseChange : BaseChange := fun k _ s E _ lE n i => by
  refine ⟨composite S lE i (r := .id _) SatoTateMaximalCompact.ZariskiClosure.entry_mem fun B rk => ⟨⟨_, rfl⟩, fun Y y => ?_⟩, fun K _ h => ?_⟩
  · obtain ⟨Z, z, -⟩ := (exactLifts.2.2.2.2.2.1 _ _ _ (.id _) _ SatoTateMaximalCompact.ZariskiClosure.entry_mem rk).2.2.2.1
    rw [y]
    exact (exactLiftsMore.2.2.2.2.2.1 _ _ _ (.id _) _ Z SatoTateMaximalCompact.ZariskiClosure.entry_mem rk z).1
  · exact example_of S lE ((lE i).trans h) (fun a t => (a.left i (down h t)).val) (fun a b t => by rw [down_smul]; rfl) (.of_forall fun _ _ => rfl) (fun t => entry_mem i _)
      fun B _ => ⟨(transfers_holds.2.2.1 _ K h _).1.exists, fun Y w φ g y p o => (p.one g i (CharactersWithLocalConditions.Gal_anti h o)).trans (S.res (ptV K w).max y o).symm⟩

theorem induction : Induction := fun k _ s E _ lE n i K _ h h' => by
  refine ⟨⟨Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, LGroupRepresentations.card_emb h', Fintype.card_fin, mul_comm])⟩, fun m e => ?_⟩
  refine example_of S lE h (fun a t => reindex e e (of fun p q => LGroupRepresentations.ind i a (above h t p.1, p.2) (above h (a.right⁻¹ • t) q.1, q.2))) (fun a b t => ?_) ?_ (fun t p q => ?_)
    fun B _ => ⟨(transfers_holds.2.2.2.1 K _ h' _).1.exists, fun Y w φ g y p o => ?_⟩
  · rw [← reindex_mul, map_mul, SemidirectProduct.mul_right, inv_mul_smul]
    refine congrArg _ (Matrix.ext fun p q => .symm (Fintype.sum_of_injective (Prod.map (above h (a.right⁻¹ • t)) id) ((above_inj h _).prodMap Function.injective_id) _ _
      (fun z nz => mul_eq_zero_of_left (ite_eq_right fun c => nz ?_) _) fun _ => rfl))
    obtain ⟨y, ey⟩ := (down_iff h h' (a.right⁻¹ • t) z.1).1 (by rw [eq_inv_smul_iff, ← down_smul, c]; exact (down_iff h h' _ _).2 ⟨_, rfl⟩)
    exact ⟨(y, z.2), Prod.ext ey rfl⟩
  · filter_upwards [ev_fix (K := K), ev_fix (K := E i)] with g x y t
    refine (congrArg (reindex e e) (Matrix.ext (N := 1) fun p q => ?_)).trans (submatrix_one_equiv _)
    show (if g • above h (g⁻¹ • t) q.1 = above h t p.1 then (1 : LocalLanglandsTheory.Mat _) p.2 q.2 else 0) = _
    rw [y, inv_smul_eq_iff.2 (x t).symm]
    simp only [(above_inj h t).eq_iff, one_apply, Prod.ext_iff, ite_and, eq_comm]
  · show (fun a : ComplexDualGroup k E n => if (1 : Gal k) • above h ((1 : Gal k)⁻¹ • t) (e.symm q).1 = above h t (e.symm p).1 then (a i (above h t (e.symm p).1)).val (e.symm p).2 (e.symm q).2 else 0) ∈ _
    split_ifs
    exacts [entry_mem _ _ _ _, zero_mem _]
  · rw [trace_reindex, fix_one ((p.right g).symm ▸ o), S.ind (ptV K w).max y (out_one (k := k)), Matrix.trace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    let t : Gal k := ((1 : Gal k) : Emb k K).out * Subgroup.inclusion (CharactersWithLocalConditions.Gal_anti h) z.out
    have fix := FunctorialityConsequences.fix_iff (Δ := Gal (E i)) (φ g).right t t
    rw [inv_smul_eq_iff, eq_comm, p.right] at fix
    show ∑ b, (if (φ g).right • (t : Emb k (E i)) = t then ((φ g).left i t).val b b else 0) = characterAt _ ((t : GQ)⁻¹ • _) ((t : GQ)⁻¹ * _ * t) _
    split_ifs with c
    · exact p.entry g i t (fix.1 c)
    · exact Finset.sum_const_zero.trans (S.off (S.max _ (ptV K w).max) (mt fix.2 c)).symm

theorem representations : Representations := fun k _ s E _ lE n i => by
  have F := exactLiftsMore.2.2.2.2.2.1 (E i) (n i) (n i) (.id _)
  have ex (m r B alg rk) := (exactLifts.2.2.2.2.2.1 (E i) (n i) m r B alg rk).2.2.2.1.exists
  refine ⟨fun m r alg => composite S lE i alg fun B rk => ⟨ex m r _ alg rk, fun _ => id⟩,
    composite S lE i (r := dual (.id _)) (fun p q => SatoTateMaximalCompact.ZariskiClosure.entry_inv_mem q p) fun B rk => ⟨⟨_, rfl⟩, fun Y y => y ▸ ?_⟩, fun χ op => ?_⟩
  · obtain ⟨Z, z⟩ := ex _ (.id _) _ SatoTateMaximalCompact.ZariskiClosure.entry_mem rk
    exact (F _ _ SatoTateMaximalCompact.ZariskiClosure.entry_mem rk (F _ _ SatoTateMaximalCompact.ZariskiClosure.entry_mem rk z).1).2.2.1
  obtain ⟨N, fd, ker⟩ := LGroupRepresentations.exists_field (op.mem_nhds (one_mem _))
  refine ⟨(S.tw χ N fd ker).1, fun η art => example_of S lE (lE i) (fun a t => (χ (cocycle a.right t) : ℂ) • (a.left i t).val) (fun a b t => ?_) ?_
    (fun t p q => Subalgebra.smul_mem _ (entry_mem i t p q) (χ (cocycle 1 t) : ℂ)) fun B _ => ⟨⟨_, rfl⟩, fun Y w φ g y p o => ?_⟩⟩
  · rw [smul_mul_smul_comm, ← Units.val_mul, ← map_mul]
    refine congrArg (fun z => (χ z : ℂ) • _) (Subtype.ext ?_)
    simp only [cocycle, SemidirectProduct.mul_right, inv_mul_smul, Subgroup.coe_mul, Subgroup.coe_inv]
    group
  · have c (t : Emb k (E i)) : Tendsto (fun g : Gal k => t.out⁻¹ * (g * t.out)) (𝓝 1) (𝓝 1) :=
      Continuous.tendsto' (by fun_prop) _ _ (by rw [one_mul, inv_mul_cancel])
    filter_upwards [ev_fix (K := E i), eventually_all.2 fun t => (c t).eventually (ev_field fd)] with g x y t
    rw [show χ (cocycle g t) = 1 from ker _ (by
      rw [cocycle]
      simp only [inv_smul_eq_iff.2 (x t).symm]
      exact y t)]
    exact one_smul ..
  · have m := (Ind.mem_sub (lE i) (ptV _ w).max _).2 ⟨g.1.2, o⟩
    rw [trace_smul, p.one g i o, y]
    refine .trans ?_ ((S.tw χ N fd ker).2 η _ w _ ⟨_, o⟩ art m).symm
    have e : cocycle (φ g).right ((1 : Gal k) : Emb k (E i)) = ⟨_, out_one (k := k)⟩⁻¹ * (⟨_, o⟩ * ⟨_, out_one (k := k)⟩) := Subtype.ext (by
      simp only [cocycle, fix_one ((p.right g).symm ▸ o), Subgroup.coe_mul, Subgroup.coe_inv, p.right])
    rw [e, map_mul, map_mul, map_inv, inv_mul_cancel_comm_assoc]
    rfl

theorem sumsAndProducts : SumsAndProducts := fun k K _ _ le s n => by
  refine ⟨⟨finSigmaFinEquiv⟩, fun m e => blocks S (E := fun _ => K) (fun _ => le) le id (fun _ => le_rfl) e fun B => ⟨⟨_, rfl⟩, fun Y y w c g _ => y ▸ (characterAt_sum ..).symm⟩, fun i j => ?_⟩
  refine example_of S (E := fun _ => K) (fun _ => le) le (fun a t => reindex finProdFinEquiv finProdFinEquiv ((a.left i t).val ⊗ₖ (a.left j t).val)) (fun a b t => ?_)
    (.of_forall fun g t => (congrArg _ one_kronecker_one).trans (submatrix_one_equiv _)) (fun t p q => ?_)
    fun B _ => ⟨((exactOperations.2.2.2.1 K _).1 _).1.exists, fun Y w φ g y p o => ?_⟩
  · rw [← reindex_mul, ← mul_kronecker_mul]
    rfl
  · simp only [reindex_apply, submatrix_apply, kroneckerMap_apply]
    exact Subalgebra.mul_mem _ (entry_mem (E := fun _ => K) i t _ _) (entry_mem (E := fun _ => K) j t _ _)
  · rw [trace_reindex, trace_kronecker, p.one g i o, p.one g j o, S.mul (ptV K w).max y]

omit S in
theorem products : Products := fun k _ s E _ lE n s' E' _ n' u hu => by
  have o (j) := of_hom (fun _ => (hu j).1) (hu j).2 0
  obtain ⟨w, hw, val⟩ := exists_hom (E' := E') (fun a j t => ((u j a).left 0 t).val) (fun a b j t => by rw [map_mul, mul_left, (hu j).2.1, Units.val_mul])
    (eventually_all.2 fun j => (o j).1) fun j => (o j).2
  refine ⟨w, hw, fun a j => funext fun t => Units.ext (val a j t), fun s₀ E₀ _ f x v B _ _ _ A => ?_⟩
  simp only [IsTransfer, MonoidHom.comp_apply, val]
  refine ⟨fun h j l i t => ?_, fun h l j t => h j l 0 t⟩
  obtain rfl := Subsingleton.elim 0 i
  exact h l j t

theorem levi : TransferFromLevi := fun k _ s E _ lE B => by
  choose c F y u e using fun j => S.members (B j)
  let q : Fin (∑ j, c j) ≃ Σ j, Fin (c j) := finSigmaFinEquiv.symm
  have sum {M : Type} [AddCommMonoid M] (G : (Σ j, Fin (c j)) → M) (j) : ∑ i : {i // (q i).1 = j}, G (q i) = ∑ p, G ⟨j, p⟩ :=
    Fintype.sum_equiv ((q.subtypeEquiv fun _ => .rfl).trans (Equiv.sigmaSubtype j)) _ _ fun ⟨i, h⟩ => by subst h; rfl
  let f (i) : Isob (E (q i).1) := F _ (q i).2
  let x (i) := y _ (q i).2
  have hf (i) : k ≤ E (q i).1 ∧ AutomorphicTensorProduct.Unit (f i) := ⟨lE _, (u _ _).1⟩
  have ex (j) : (Σ i : {i // (q i).1 = j}, Fin (AutomorphicTensorProduct.rank (f i))) ≃ Fin (AutomorphicTensorProduct.rank (B j)) := Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    rw [e j, rank_sum]
    exact (sum (fun z => AutomorphicTensorProduct.rank (F _ z.2)) j).trans (Finset.sum_congr rfl fun _ _ => (rank_twist ..).symm))
  choose v hv val tr using fun j => blocks S (E := fun i => E (q i).1) (n := fun i => AutomorphicTensorProduct.rank (f i)) (fun i => lE _) (lE j) Subtype.val (fun p => (congrArg E p.2).le) (ex j) fun B' => ⟨by
    choose X hX using fun p : {i // (q i).1 = j} => (transfers_holds.2.2.1 _ _ (congrArg E p.2).le (B' p)).1.exists
    exact ⟨∑ p, X p, fun w c g o => (Finset.sum_congr rfl fun p _ => (S.res (ptV _ w).max (hX p) o).symm).trans (characterAt_sum ..).symm⟩, fun _ => id⟩
  obtain ⟨w, hw, val', tr'⟩ := products k _ _ (fun i => (hf i).1) _ s E _ v fun j => ⟨lE j, hv j⟩
  obtain ⟨i₁, i₂⟩ := (lGroupsMore.2.2.1 k _ _ (fun i => (hf i).1) f x fun i => (hf i).2).1
  refine ⟨_, fun i => (q i).1, f, x, w, fun i => ⟨(u _ _).1, (u _ _).2, ?_⟩, hw, (tr' _ _ f x _ _ hf i₁ i₂ B).2 fun j => ((tr j _ _ f x _ _ hf i₁ i₂).2 _).2 fun w c g _ => ?_,
    fun j => ⟨ex j, fun a t => by rw [val', val]⟩⟩
  · rw [e]
    exact Finset.single_le_sum (f := fun p => (F _ p).map (normTwist (y _ p))) (fun _ _ => zero_le) (Finset.mem_univ _)
  · rw [e j, characterAt_sum]
    exact sum (fun z => characterAt ((F _ z.2).map (normTwist (y _ z.2))) _ g c) j

end MainClauses.ArithmeticGeometry.Rest.Ex
