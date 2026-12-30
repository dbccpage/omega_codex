import Gln.Results.AllFields.LGroups.ReciprocityLHomomorphisms
import Gln.Results.Clauses.LFunctions.SerreFactors.UnitaryTwist
import Gln.Results.Clauses.LFunctions.SerreFactors.InvolutionsAndEmbeddings

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory FunctorialOperations SatakeAux
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)
open FontaineMazurTheory.Automorphy.CMFields Factor
namespace AdicHom

theorem zpow_invol {G : Type} [Group G] {a : G} (h : a * a = 1) (d : ℤ) : a ^ (2 * d) = 1 ∧ a ^ (2 * d + 1) = a := by
  have : a ^ (2 * d) = 1 := by rw [_root_.zpow_mul, _root_.zpow_two, h, _root_.one_zpow]
  exact ⟨this, by rw [_root_.zpow_add_one, this, one_mul]⟩

theorem conj_invol {n : ℕ} {a b : GL (Fin n) ℂ} (ha : a * a = 1) (hb : b * b = 1) (h : a.val.trace = b.val.trace) : ∃ X, b = X * a * X⁻¹ := by
  have ss (a : GL (Fin n) ℂ) (ha : a * a = 1) : IsSemisimple (zpowersHom _ a) := by
    refine semisimple_cyclic (.ofAdd 1) (Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.separable_X_pow_sub_C (n := 2) (1 : ℂ) (by norm_num) one_ne_zero).squarefree ?_) fun g => ⟨g.toAdd, by simp⟩
    rw [show zpowersHom _ a (.ofAdd 1) = a from zpow_one a, map_sub, map_pow, Polynomial.aeval_X, map_one, map_one, sq, Module.End.mul_eq_comp, ← mulVecLin_mul, ← Units.val_mul, ha,
      Units.val_one, mulVecLin_one]
    exact sub_self _
  obtain ⟨X, hX⟩ := IsobaricReciprocityDirectSums.st_brauerNesbitt IsobaricReciprocityDirectSums.st_decompose _ ℂ _ (zpowersHom _ a) (zpowersHom _ b) (ss a ha) (ss b hb) fun g => by
    rw [zpowersHom_apply, zpowersHom_apply]
    obtain ⟨d, e | e⟩ := Int.even_or_odd' g.toAdd
    · rw [e, (zpow_invol ha d).1, (zpow_invol hb d).1]
    · rw [e, (zpow_invol ha d).2, (zpow_invol hb d).2, h]
  exact ⟨X, by simpa using hX (.ofAdd 1)⟩

theorem conj_involL {k : Fld} {s : ℕ} {E : Fin s → Fld} {n : Fin s → ℕ} {a b : ComplexLGroup k E n} (ha : a * a = 1) (hb : b * b = 1) (e : b.right = a.right)
    (h : ∀ i t, a.right⁻¹ • t = t → (a.left i t).val.trace = (b.left i t).val.trace) : ∃ X : ComplexLGroup k E n, X.right = 1 ∧ b = X * a * X⁻¹ := by
  have sq (a : ComplexLGroup k E n) (ha : a * a = 1) (i t) (m : a.right⁻¹ • t = t) : a.left i t * a.left i t = 1 :=
    (congrArg (fun y => a.left i t * a.left i y) m).symm.trans (congrArg (·.left i t) ha)
  obtain ⟨X, x, hX⟩ := shapiro (zpowersHom _ a) (zpowersHom _ b) (zpowersHom _ a.right) (fun g => map_zpow SemidirectProduct.rightHom a _)
    (fun g => e ▸ map_zpow SemidirectProduct.rightHom b _) fun i t => by
    obtain ⟨X, hX⟩ : ∃ X, a.right⁻¹ • t = t → b.left i t = X * a.left i t * X⁻¹ := by
      by_cases m : a.right⁻¹ • t = t
      · exact (conj_invol (sq a ha i t m) (sq b hb i t (e ▸ m)) (h i t m)).imp fun _ p _ => p
      · exact ⟨1, fun p => (m p).elim⟩
    refine ⟨X, fun ⟨g, m⟩ => ?_⟩
    replace m : a.right ^ g.toAdd • t = t := m
    show (b ^ g.toAdd).left i t = X * (a ^ g.toAdd).left i t * X⁻¹
    obtain ⟨d, q | q⟩ := Int.even_or_odd' g.toAdd
    · rw [q, (zpow_invol ha d).1, (zpow_invol hb d).1]
      exact ((congrArg (· * X⁻¹) (mul_one X)).trans (mul_inv_cancel X)).symm
    · rw [q, (zpow_invol (congrArg (·.right) ha) d).2] at m
      rw [q, (zpow_invol ha d).2, (zpow_invol hb d).2]
      exact hX (inv_smul_eq_iff.2 m.symm)
  exact ⟨X, x, by simpa using hX (.ofAdd 1)⟩

theorem traces {F : Fld} [NumberField F] {ℓ m : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {R : Gal(Qb/F) →* GL (Fin m) (PadicAlgCl ℓ)} {Y : Isob F} {y : ℝ} {wt}
    (u : AutomorphicTensorProduct.Unit Y) (ex : IsExact σ R (Y.map (normTwist y)) wt) (pos : 0 < m) : exp (Real.pi * I * y) ^ 4 = 1 ∧ (∀ τ, exp (Real.pi * I * y) ^ 2 * characterOnComplexUnits Y τ (-1) = m) ∧
    ∀ (e : Qb →+* ℂ) c, ComplexEmbedding.IsConj e c → exp (Real.pi * I * y) * characterOnNontrivialCoset Y (e.comp (inc F)) 1 = σ (R c).val.trace := by
  obtain ⟨π, mem⟩ := Multiset.exists_mem_of_ne_zero (s := Y.map (normTwist y)) fun n => pos.ne (n ▸ ex.rank :)
  have k := weight u ex
  replace ex := ex.congr_weight (wt' := fun _ => wt π) fun π' p => Int.cast_injective (α := ℝ) (by linarith [k π mem, k π' p])
  have z : exp (Real.pi * I * y) = I ^ (-wt π) := by
    rw [eq_neg_of_add_eq_zero_left (k π mem), ← congrArg (· ^ (-wt π)) exp_pi_div_two_mul_I, ← exp_int_mul]
    push_cast
    ring_nf
  generalize wt π = w at ex z
  have tw : twist (Y.map (normTwist y)) w = (Y.map (normTwist y)).map (normTwist (w / 2 : ℝ)) := by rw [half]; rfl
  have sq : (I ^ (-w)) ^ 2 = (-1) ^ (-w) := by rw [_root_.sq, ← _root_.mul_zpow, I_mul_I]
  have one (a : ℤ) : (-1 : ℂ) ^ (2 * a) = 1 := by rw [_root_.zpow_mul]; simp
  rw [z]
  refine ⟨?_, fun τ => ?_, fun e c conj => ?_⟩
  · rw [show 4 = 2 * 2 from rfl, pow_mul, sq, _root_.sq, ← _root_.mul_zpow]
    simp
  · obtain ⟨a, b⟩ := pE_twist_eq_map_hodge embeddings ex τ
    have : characterOnComplexUnits Y τ (-1) = characterOnComplexUnits (twist (Y.map (normTwist y)) w) τ (-1) := by simp [tw, trC_normTwist, -Multiset.map_map, -ofReal_div]
    rw [this, characterOnComplexUnits, a, sq, ← b, Multiset.map_map, ← Multiset.sum_map_mul_left, Multiset.map_congr rfl (g := fun _ => 1) fun x _ => ?_]
    · simp
    · refine .trans ?_ (one (-x))
      rw [show 2 * -x = -w + (w - 2 * x) by ring, zpow_add₀ (by norm_num)]
      simp [chC]
  · have re : (InfinitePlace.mk (e.comp (inc F))).IsReal := ⟨_, conj.isReal_comp, rfl⟩
    obtain ⟨p, q, -, -, tr, mid, -⟩ := real ((pE_real_eq_resRC_recR _ ⟨_, re⟩).symm.trans (pE_twist_eq_map_hodge embeddings ex _).1)
    have : characterOnNontrivialCoset Y (e.comp (inc F)) 1 = characterOnNontrivialCoset (twist (Y.map (normTwist y)) w) (e.comp (inc F)) 1 := by simp [tw, trR_normTwist, -Multiset.map_map, -ofReal_div]
    rw [ex.sign ⟨_, re⟩ e c rfl conj, trace_twist, this, characterOnNontrivialCoset, dif_pos re, Multiset.map_congr rfl (g := traceOfJ) fun a _ => ?_, tr]
    · obtain ⟨d, rfl | rfl⟩ := Int.even_or_odd' w
      · rw [show -(2 * d) = 2 * d + 2 * (2 * -d) by ring, zpow_add₀ I_ne_zero, _root_.zpow_mul I 2 (2 * _), zpow_ofNat, I_sq, one, mul_one]
      · rw [Multiset.countP_eq_zero.2 fun a _ => by omega] at mid
        obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
        simp
    · rcases a with ⟨⟨_ | _, t⟩ | _, x⟩ <;> simp [traceOfJ]

end AdicHom
open AdicHom

theorem conjugation : Conjugation := by
  intro k _ s E _ h ℓ _ c j σ f x ρ un ⟨τ, en, co⟩ l w
  obtain ⟨inf, cj, sq, -, tr⟩ := l.isReal w
  have J2 : (l.J w).right * (l.J w).right = 1 := (congrArg (·.right) sq).trans (inf _).1
  have T (i) (p : ¬ IsEmpty (Fin (AutomorphicTensorProduct.rank (f i)))) := (co i).exact.elim fun _ ex => traces (un i) ex (Fin.pos_iff_nonempty.2 (not_isEmpty_iff.1 p))
  refine conj_involL ?_ (by rw [← map_mul, ← map_mul, J2, map_one, map_one]) ((ρ.2 _).trans (mul_one _).symm) fun i t m => ?_
  · rw [mul_assoc, ← mul_assoc (central ..), central_comm, ← mul_assoc, ← mul_assoc, ← map_mul, sq]
    refine SemidirectProduct.ext (funext₂ fun i t => ?_) ((mul_one _).trans ((mul_one _).trans (inf _).1))
    by_cases p : IsEmpty (Fin (AutomorphicTensorProduct.rank (f i)))
    · exact Units.ext (Subsingleton.elim ..)
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective t
    have U : ((l.inf w.1 (-1)).left i t).val * ((l.inf w.1 (-1)).left i t).val = 1 := by
      have : ((l.inf w.1 (-1)).left i t).val * ((l.inf w.1 (-1)).left i ((l.inf w.1 (-1)).right⁻¹ • t)).val = 1 :=
        congrArg (fun a => (a.left i t).val) (show l.inf w.1 (-1) * l.inf w.1 (-1) = 1 by rw [← map_mul, neg_mul_neg, one_mul, map_one])
      rwa [(inf _).1, inv_one, one_smul] at this
    generalize e : (compact (l.inf w.1 (-1)) * central x (Real.pi * I) * central x (Real.pi * I)).left i t = M
    have v : M.val = exp (Real.pi * I * x i) ^ 2 • ((l.inf w.1 (-1)).left i t).val := by
      rw [← e, mul_central, mul_central, smul_smul, _root_.sq]
      rfl
    obtain ⟨X, hX⟩ := conj_invol (one_mul 1) (b := M) (Units.ext (by rw [Units.val_mul, v, smul_mul_smul_comm, U, ← pow_add, (T i p).1, one_smul, Units.val_one])) (by
      rw [v, trace_smul, (inf _).2, smul_eq_mul, (T i p).2.1, Units.val_one, trace_one, Fintype.card_fin])
    rw [hX, mul_one, mul_inv_cancel]
    rfl
  · by_cases p : IsEmpty (Fin (AutomorphicTensorProduct.rank (f i)))
    · exact congrArg _ (Subsingleton.elim ..)
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective t
    replace m := (FunctorialityConsequences.fix_iff (l.J w).right t t).1 ((congrArg (fun g : Gal k => g⁻¹ • (t : Emb k (E i))) (mul_one _).symm).trans m)
    have a := tr 1 i t m
    rw [map_one, mul_one] at a
    rw [mul_central, trace_smul, trace_entry σ en i t _ m]
    refine (congrArg (_ * ·) a).trans (((T i p).2.2 _ ((E i).fixingSubgroupEquiv ⟨_, m⟩) (RingHom.ext fun y => ?_)).trans (AddMonoidHom.map_trace σ _))
    exact (cj _).symm.trans (congrArg (l.e w.1) ((t : GQ).apply_symm_apply _).symm)

end MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
