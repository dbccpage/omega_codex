import Gln.Results.AllFields.TensorInduction.Character
import Gln.Results.AllFields.LHomomorphisms.Examples
import Gln.Results.Clauses.GaloisRepresentations.LGroup.CliffordTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex Kronecker
open scoped Classical Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Rest.TensorInduction₂
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory FunctorialOperations LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld Gal GalOver)
open AutomorphicTensorProduct (Isob dualI twI)
open BaseChangeAndInduction (cjI)
open Ex MulAction Function

variable {k K : Fld} [NumberField k] [NumberField K] {s n m : ℕ} {ε : ℤˣ} {B : Isob K} {Y : Isob k}

def HasCharacter (ε : ℤˣ) (B : Isob K) (Y : Isob k) : Prop := ∀ (P : Ideal (𝓞 Qb)) (σ : Gal k) c, P.IsMaximal → (σ : GQ) ∈ WW k P → characterAt Y P σ c = sign K ε σ *
  ∏ᶠ q : Cycles K σ, characterAt B ((q.out.out : GQ)⁻¹ • P) ((q.out.out : GQ)⁻¹ * σ ^ length q * q.out.out) (c ^ length q)

theorem HasCharacter.unique {Y'} (a : HasCharacter ε B Y) (b : HasCharacter ε B Y') : Y = Y' :=
  Ex.ext le_rfl fun w g o => (a _ ⟨_, o⟩ _ (ptV k w).max g.1.2).trans (b _ ⟨_, o⟩ _ (ptV k w).max g.1.2).symm

section
variable {E : Fin s → Fld} [∀ i, NumberField (E i)] {n : Fin s → ℕ} {s₀ : ℕ} {E₀ : Fin s₀ → Fld} [∀ i, NumberField (E₀ i)] {f : ∀ i, Isob (E₀ i)} (hf : ∀ i, k ≤ E₀ i ∧ AutomorphicTensorProduct.Unit (f i)) (x : Fin s₀ → ℝ)
  (lE : ∀ i, k ≤ E i) {v : ComplexLGroup k E₀ (fun i => AutomorphicTensorProduct.rank (f i)) →* ComplexLGroup k E n} (hv : IsLHomomorphism v) {i} {r : ComplexLGroup k E n →* GL (Fin m) ℂ} (as : IsAsai r i ε)
include hf lE hv as

theorem exists_lift : (∃ Y, IsComplexLift f x (r.comp v) Y) ∧ ∀ Y, IsComplexLift f x (r.comp v) Y → AutomorphicTensorProduct.rank Y = n i ^ k.relfinrank (E i) := by
  obtain ⟨e, alg, -⟩ := ((LGroupGaloisRepresentations.representations k s E lE n i).2.2 m r).2 ε as
  obtain ⟨a, -, -, b⟩ := ((exactLifts.2.2.2.2.2.2.1 k s₀ E₀ f hf).2.2.2 x).2 m _ ((LGroupGaloisRepresentations.algebraic k s₀ E₀ (fun i => (hf i).1) _ m _).1 (hv.2 m r alg))
  exact ⟨a.exists, fun Y y => (b Y y).1.trans e⟩

theorem char_of (S : PrimeCharacterConditions) {B} (b : IsTransfer f x v B) (y : IsComplexLift f x (r.comp v) Y) : HasCharacter ε (B i) Y := fun P σ c hP o => by
  obtain ⟨φ, p, q⟩ := exists_par S hf x hP
  replace p := p hv b
  have key (a : ComplexLGroup k E n) (τ) (e : a.right = τ) : (r a).val.trace = sign (E i) ε τ * ∏ᶠ q : Cycles (E i) τ, ((a ^ length q).left i q.out).val.trace :=
    e ▸ character k s E lE n i ε m r as a
  obtain ⟨g, e₁, rfl⟩ : ∃ g : WW k P × SU2, (g.1 : GQ) = σ ∧ g.2 = c := ⟨(⟨σ, o⟩, c), rfl, rfl⟩
  have e₂ : characterAt Y P σ g.2 = (r (v.comp φ g)).val.trace := by
    rw [← e₁]
    exact (q y g).symm
  rw [e₂, key _ σ (Subtype.ext ((p.right g).trans e₁))]
  refine congrArg (_ * ·) (finprod_congr fun z => ?_)
  have e₃ : ((g ^ length z).1 : GQ) = (σ ^ length z : Gal k) := by rw [Prod.pow_fst, SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, e₁]
  have := p.entry (g ^ length z) i z.out.out (by
    rw [e₃]
    refine (FunctorialityConsequences.fix_iff (σ ^ length z) _ _).1 ?_
    rw [QuotientGroup.out_eq', inv_smul_eq_iff]
    exact (pow_smul_eq_iff_minimalPeriod_dvd.2 dvd_rfl).symm)
  rwa [QuotientGroup.out_eq', map_pow, e₃, SubmonoidClass.coe_pow, Prod.pow_snd] at this
end

variable (S : PrimeCharacterConditions) (h : k ≤ K)
include S h

theorem levi_hom {f : Fin s → Isob K} (u : ∀ i, AutomorphicTensorProduct.Unit (f i)) (x : Fin s → ℝ) (e : (Σ i, Fin (AutomorphicTensorProduct.rank (f i))) ≃ Fin n) :
    ∃ β : ComplexLGroup k (fun _ => K) (fun i => AutomorphicTensorProduct.rank (f i)) →* RestrictionOfScalarsLGroup k K n, IsLHomomorphism β ∧ IsTransfer (E := fun _ => K) f x β (fun _ => ∑ i, (f i).map (normTwist (x i))) ∧
      ∀ β' : _ →* RestrictionOfScalarsLGroup k K n, (∀ a, (β' a).right = a.right ∧ ∀ t, ((β' a).left 0 t).val = reindex e e (blockDiagonal' fun i => (a.left i t).val)) ↔ β' = β := by
  obtain ⟨β, hβ, val, tr⟩ := (sumsAndProducts S k K h s _).2.1 n e
  obtain ⟨i₁, i₂⟩ := (lGroupsMore.2.2.1 k s (fun _ => K) (fun _ => h) f x u).1
  replace val (a t) : ((β a).left 0 t).val = reindex e e (blockDiagonal' fun i => (a.left i t).val) := QuotientGroup.induction_on t (val a)
  refine ⟨β, hβ, ((tr s _ f x _ _ (fun i => ⟨h, u i⟩) i₁ i₂).2 _).2 rfl, fun β' => ⟨fun p => MonoidHom.ext fun a => SemidirectProduct.ext (funext₂ fun i t => Units.ext ?_)
    ((p a).1.trans (hβ.1 a).symm), fun p => p ▸ fun a => ⟨hβ.1 a, val a⟩⟩⟩
  obtain rfl := Subsingleton.elim 0 i
  rw [(p a).2, val]

theorem unpack (y : IsTensorInduction k ε B Y) : ∃ (s m : ℕ) (f : Fin s → Isob K) (x : _) (β : _ →* RestrictionOfScalarsLGroup k K (AutomorphicTensorProduct.rank B)) (r : _ →* GL (Fin m) ℂ), (∀ i, k ≤ K ∧ AutomorphicTensorProduct.Unit (f i)) ∧
    IsLHomomorphism β ∧ IsTransfer (E := fun _ => K) f x β (fun _ => B) ∧ IsAsai r 0 ε ∧ IsComplexLift (E := fun _ => K) f x (r.comp β) Y := by
  obtain ⟨s, n, m, f, x, e, β, r, u, rfl, p, as, y⟩ := y
  obtain ⟨β', hβ, tr, q⟩ := levi_hom S h u x e
  obtain rfl := (q β).1 p
  obtain rfl : AutomorphicTensorProduct.rank (∑ i, (f i).map (normTwist (x i))) = n := (((lGroupsMore.2.2.1 k s (fun _ => K) (fun _ => h) f x u).2 1 _ _ β (fun _ => h) hβ).2 _ tr 0).1
  exact ⟨s, m, f, x, β, r, fun i => ⟨h, u i⟩, hβ, tr, as, y⟩

theorem hasCharacter (y : IsTensorInduction k ε B Y) : HasCharacter ε B Y :=
  let ⟨_, _, _, x, _, _, hf, hβ, tr, as, y⟩ := unpack S h y
  char_of (E₀ := fun _ => K) hf x (fun _ => h) hβ as S tr y

theorem iff_character {r : RestrictionOfScalarsLGroup k K n →* GL (Fin m) ℂ} (as : IsAsai r 0 ε) (rk : AutomorphicTensorProduct.rank B = n) :
    (∃ Y, IsTensorInduction k ε B Y) ∧ ∀ Y, IsTensorInduction k ε B Y ↔ HasCharacter ε B Y := by
  obtain ⟨s, f, x, u, e⟩ := Std.decompose B
  let q : (Σ i, Fin (AutomorphicTensorProduct.rank (f i))) ≃ Fin n := finSigmaFinEquiv.trans (finCongr (by simp only [← rk, e, rank_sum, rank_twist]))
  obtain ⟨β, hβ, -, p⟩ := levi_hom S h u x q
  obtain ⟨Z, z⟩ := (exists_lift (E₀ := fun _ => K) (fun i => ⟨h, u i⟩) x (fun _ => h) hβ as).1
  have t : IsTensorInduction k ε B Z := ⟨s, n, m, f, x, q, β, r, u, e, (p β).2 rfl, as, z⟩
  exact ⟨⟨Z, t⟩, fun Y => ⟨hasCharacter S h, fun y => (hasCharacter S h t).unique y ▸ t⟩⟩

omit h in
theorem afterTransfers : AfterTransfers := fun k _ s E _ lE n i ε m r as s₀ E₀ _ f x v B hf hv b Y => by
  let ι : RestrictionOfScalarsLGroup k (E i) (n i) →* ComplexLGroup k E n := .mk' (fun a => ⟨Pi.mulSingle i (a.left 0), a.right⟩) fun a c => SemidirectProduct.ext (funext₂ fun j t => by
    rw [mul_left]
    rcases eq_or_ne j i with rfl | ne
    · simp only [Pi.mulSingle_eq_same]
      rfl
    · simp only [Pi.mulSingle_eq_of_ne ne]
      exact (mul_one _).symm) rfl
  have as' : IsAsai (r.comp ι) 0 ε := as.imp fun e he a p q => (he (ι a) p q).trans (by
    rw [show (ι a).left i = a.left 0 from Pi.mulSingle_eq_same (M := fun i => Emb k (E i) → GL (Fin (n i)) ℂ) i _]
    rfl)
  rw [(iff_character S (lE i) as' (((lGroupsMore.2.2.1 k s₀ E₀ (fun i => (hf i).1) f x fun i => (hf i).2).2 s E n v lE hv).2 B b i).1).2]
  obtain ⟨Z, z⟩ := (exists_lift hf x lE hv as).1
  exact ⟨char_of hf x lE hv as S b, fun y => (char_of hf x lE hv as S b z).unique y ▸ z⟩

theorem asai (u : AutomorphicTensorProduct.Unit B) (x : ℝ) : IsTensorInduction k ε (B.map (normTwist x)) Y ↔ IsAsaiLift k ε B x Y := by
  obtain ⟨i₁, i₂⟩ := (lGroupsMore.2.2.1 k 1 (fun _ => K) (fun _ => h) (fun _ => B) (fun _ => x) fun _ => u).1
  have key (m r as) := afterTransfers S k 1 (fun _ => K) (fun _ => h) _ 0 ε m r as 1 _ _ _ _ _ (fun _ => ⟨h, u⟩) i₁ i₂ Y
  refine ⟨fun y => ?_, fun ⟨m, r, as, y⟩ => (key m r as).1 y⟩
  obtain ⟨m, r, as⟩ : ∃ (m : ℕ) (r : RestrictionOfScalarsLGroup k K (AutomorphicTensorProduct.rank B) →* GL (Fin m) ℂ), IsAsai r 0 ε := by
    obtain ⟨-, m, -, -, -, r, -, -, -, as, -⟩ := unpack S h y
    rw [← rank_twist B x]
    exact ⟨m, r, as⟩
  exact ⟨m, r, as, (key m r as).2 y⟩

omit S in
theorem twist (y : IsTensorInduction k ε B Y) (c : ℝ) : IsTensorInduction k ε (B.map (normTwist c)) (Y.map (normTwist (k.relfinrank K * c : ℝ))) := by
  obtain ⟨s, n, m, f, x, e, β, r, u, rfl, p, as, y⟩ := y
  have cen := (((LGroupGaloisRepresentations.representations k 1 (fun _ => K) (fun _ => h) _ 0).2.2 m r).2 ε as).2.2.1 fun _ => c
  have key (a z) : (r.comp β (a * central (fun i => x i + c) z)).val.trace = exp (z * (k.relfinrank K * c : ℝ)) * (r.comp β (a * central x z)).val.trace := by
    have : β (a * central (fun i => x i + c) z) = β (a * central x z) * central (fun _ => c) z := SemidirectProduct.ext (funext₂ fun i t => Units.ext (by
      obtain rfl := Subsingleton.elim 0 i
      rw [mul_central, (p _).2, (p _).2, reindex_apply, reindex_apply]
      refine (congrArg (fun M => (blockDiagonal' M).submatrix e.symm e.symm) (funext fun i => ?_)).trans 
        (congrArg (fun M : Matrix _ _ ℂ => M.submatrix e.symm e.symm) (blockDiagonal'_smul (exp (z * c)) fun i => ((a * central x z).left i t).val))
      rw [Pi.smul_apply, mul_central, mul_central, smul_smul, ← Complex.exp_add, ofReal_add, mul_add, add_comm])) ((p _).1.trans ((mul_one _).trans (p (a * central x z)).1).symm)
    rw [MonoidHom.comp_apply, this, map_mul, Units.val_mul, cen, Matrix.mul_smul, Matrix.mul_one, trace_smul]
    rfl
  refine ⟨s, n, m, f, fun i => x i + c, e, β, r, u, ?_, p, as, fun l => ⟨fun v g => ?_, fun w z => ?_, fun w z => ?_⟩⟩
  · rw [Transfer.multiset_map_finset_sum₃]
    refine Finset.sum_congr rfl fun i _ => (Multiset.map_map ..).trans (Multiset.map_congr rfl fun π _ => ?_)
    rw [ofReal_add]
    exact LFunctionPoles.twist_twist ..
  · rw [normTwistFinite, key, characterAt_twist]
    exact congrArg₂ (· * ·) (exp_deg (ptV k v) _ _) ((y l).1 v g)
  · rw [twistR_eq, key, ← twistR_eq, (y l).2.1, exp_norm, trR_normTwist]
  · rw [normTwistComplex, key, exp_norm, trC_normTwist]
    exact congrArg₂ (· * ·) rfl ((y l).2.2 w z)

omit h in
theorem productOf (l : List (Isob K)) : (∃ Z, IsProductOf l Z) ∧ ∀ A Z, IsProductOf (A :: l) Z → ∀ w g c,
    characterAt Z (ptV K w).P g c = ((A :: l).map fun A => characterAt A (ptV K w).P g c).prod := by
  have P := exactOperations.2.2.2.1
  induction l with
  | nil =>
    refine ⟨⟨_, rfl⟩, ?_⟩
    rintro A Z ⟨_, rfl, z⟩ w g c
    rw [((P K A).1 _).1.unique z (CliffordTheory.mul_one P A), List.map_singleton, List.prod_singleton]
  | cons A l ih =>
    obtain ⟨⟨W, y⟩, ih⟩ := ih
    refine ⟨((P K A).1 W).1.exists.imp fun Z z => ⟨W, y, z⟩, ?_⟩
    rintro A' Z ⟨W, y, z⟩ w g c
    rw [S.mul (ptV K w).max z, ih A W y, List.map_cons (a := A'), List.prod_cons]

omit h in
theorem lifts : Lifts := fun k K _ _ h ε B => by
  have ex (ε c) (B : Isob K) := ((LGroupGaloisRepresentations.representations k 1 (fun _ => K) (fun _ => h) (fun _ => AutomorphicTensorProduct.rank B) 0).2.1 ε c).elim fun r as => iff_character (B := B) S h as rfl
  refine ⟨fun c => (ex ε c B).1.imp fun Y y => ⟨y, fun Y' y' => (hasCharacter S h y').unique (hasCharacter S h y)⟩, fun x Y u => asai S h u x, fun Y y => ?_⟩
  obtain ⟨s, m, f, x, β, r, hf, hβ, tr, as, y'⟩ := unpack S h y
  refine ⟨(exists_lift (E₀ := fun _ => K) hf x (fun _ => h) hβ as).2 Y y', fun u => ?_, twist h y, hasCharacter S h y, fun ε' B' Y' Z c z p W => ?_, fun N _ i X gal b => ⟨?_, fun a θ ⟨bij, hθ⟩ => ?_⟩⟩
  · obtain ⟨_, _, _, -, -, l⟩ := Quadratic.lift exactLifts.2.2.2.2.2.2.1 LGroupGaloisRepresentations.algebraic LGroupGaloisRepresentations.representations h u ((asai S h u 0).1 ((Std.twist_zero B).symm ▸ y))
    exact l.1
  · have key (W) (w : IsProduct Y Y' W) : HasCharacter (ε * ε') Z W := fun P σ c hP o => by
      let _ := Fintype.ofFinite (Cycles K σ)
      rw [S.mul hP w, hasCharacter S h y P σ c hP o, hasCharacter S h z P σ c hP o, mul_mul_mul_comm]
      simp only [finprod_eq_prod_of_fintype, S.mul (S.max _ hP) p, Finset.prod_mul_distrib, sign]
      split_ifs <;> simp
    obtain ⟨W₀, w⟩ := ((exactOperations.2.2.2.1 k Y).1 Y').1.exists
    rw [(ex _ c Z).2]
    exact ⟨fun q => (key W₀ w).unique q ▸ w, key W⟩
  · let e := (Fintype.equivFinOfCardEq (LGroupRepresentations.card_emb h)).symm
    choose θ hθ using fun j => S.aut (e j).out gal
    exact ⟨fun j => (e j).out, θ, by simpa only [QuotientGroup.out_eq'] using e.bijective, hθ⟩
  · obtain ⟨Z₀, z₀⟩ := (transfers_holds.2.2.1 k N (h.trans i) Y).1.exists
    obtain ⟨Z₁, z₁⟩ := (productOf S (List.ofFn fun j => cjI (θ j) X)).1
    suffices same : ∀ Z Z', Transfer.IsBaseChange (h.trans i) Y Z → IsProductOf (List.ofFn fun j => cjI (θ j) X) Z' → Z = Z' from
      fun Z => ⟨fun z => same Z Z₁ z z₁ ▸ z₁, fun z => same Z₀ Z z₀ z ▸ z₀⟩
    refine fun Z Z' z z' => Ex.ext (h.trans i) fun w g o => ?_
    obtain ⟨A, l, e⟩ := List.exists_cons_of_ne_nil (l := List.ofFn fun j => cjI (θ j) X) fun q => (bij.2 (1 : Gal k)).elim fun j _ => j.pos.ne' (List.ofFn_eq_nil_iff.1 q)
    obtain ⟨φ, p, q⟩ := exists_par S (E := fun _ => K) hf x (ptV N w).max
    replace p := p hβ tr
    have mem (t : Gal k) : (t : GQ)⁻¹ * g.1 * t ∈ Gal N := by simpa only [inv_inv] using gal.2 _ (inv_mem t.2) _ o
    rw [(productOf S l).2 A Z' (e ▸ z'), ← e, List.map_ofFn, List.prod_ofFn, S.res (ptV N w).max z o, ← q y' g]
    refine (((((LGroupGaloisRepresentations.representations k 1 (fun _ => K) (fun _ => h) _ 0).2.2 m r).2 ε as).2.2.2 (β.comp φ g)).1 fun t => ?_).trans ?_
    · obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective t
      exact (inv_smul_eq_iff.1 ((FunctorialityConsequences.fix_iff _ t t).2 (by rw [p.right]; exact CharactersWithLocalConditions.Gal_anti i (mem t)))).symm
    · rw [finprod_eq_prod_of_fintype, ← bij.prod_comp]
      exact Finset.prod_congr rfl fun j _ => (p.entry g 0 (a j) (CharactersWithLocalConditions.Gal_anti i (mem _))).trans ((S.res (S.max _ (ptV N w).max) b (mem _)).symm.trans
        (S.cj X _ _ w _ _ (hθ j) ((Ind.mem_sub (h.trans i) (ptV N w).max _).2 ⟨g.1.2, o⟩)).symm)

end MainClauses.ArithmeticGeometry.Rest.TensorInduction₂
