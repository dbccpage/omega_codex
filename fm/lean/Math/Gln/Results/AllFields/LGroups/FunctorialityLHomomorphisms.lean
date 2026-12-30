import Gln.Results.AllFields.LGroups.Statement
import Gln.Results.Clauses.AutomorphicForms.Functoriality.HolomorphicRepresentations
import Gln.Results.Clauses.AutomorphicForms.Functoriality.CentralWeights
import Gln.Results.Clauses.AutomorphicForms.Transfer.GlobalParameter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
namespace Hom
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory FunctorialOperations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)
open Transfer (Grp IsGlobal)

attribute [local instance] FunctorialOperations.topology

variable {k : Fld} {s s' m : ℕ} {E : Fin s → Fld} {E' : Fin s' → Fld} {n : Fin s → ℕ} {n' : Fin s' → ℕ}

theorem mul_left (a b : ComplexLGroup k E n) {i} (t t' : Gal k) (h : (t : GQ)⁻¹ * a.right * t' ∈ Gal (E i)) : (a * b).left i t = a.left i t * b.left i t' := by
  rw [← (FunctorialityConsequences.fix_iff a.right t t').2 h]
  rfl

theorem one_mid {K : Fld} {g : GQ} (h : g ∈ Gal K) : ((1 : Gal k) : GQ)⁻¹ * g * (1 : Gal k) ∈ Gal K := by
  rwa [OneMemClass.coe_one, inv_one, one_mul, mul_one]

theorem entry_conj {a b c : ComplexLGroup k E n} (e : a * b = b * c) {i} {t : Gal k} (hb : b.right = t) (h : (t : GQ)⁻¹ * a.right * t ∈ Gal (E i)) :
    (a.left i t).val.trace = (c.left i (1 : Gal k)).val.trace := by
  have e1 := mul_left a b t t h
  rw [e, mul_left b c t 1 (by
    rw [hb, OneMemClass.coe_one, mul_one, inv_mul_cancel]
    exact one_mem _)] at e1
  rw [eq_mul_inv_of_mul_eq e1.symm, Units.val_mul, Units.val_mul, trace_units_conj]

theorem central_zero (z : ℂ) : (central 0 z : ComplexLGroup k E n) = central 0 0 :=
  SemidirectProduct.ext (funext₂ fun i t => Units.ext (by rw [central_val, central_val]; simp)) rfl

variable (k E n) in
def above (K : Fld) : Subgroup (LGroup k E n) := (Gal K).comap ((Gal k).subtype.comp SemidirectProduct.rightHom)

variable [NumberField k] [∀ i, NumberField (E i)] [∀ i, NumberField (E' i)]

theorem weights (x : Fin s → ℝ) {u : ComplexLGroup k E n →* ComplexLGroup k E' n'} (hu : ∀ a, (u a).right = a.right) {i} {r : ComplexLGroup k E' n' →* GL (Fin m) ℂ}
    (hr : IsInducedStandard r i) (h : IsHolomorphic (r.comp u)) :
    ∃ (c : ℕ) (d : Fin c → ℕ) (y : Fin c → ℝ) (T : ∀ j, above k E n (E' i) →* Lift.U (d j)), (∀ j, Continuous (T j)) ∧ ∑ j, d j = n' i ∧ (x = 0 → y = 0) ∧
      ∀ (a : above k E n (E' i)) z, ((u (compact a.1 * central x z)).left i (1 : Gal k)).val.trace = ∑ j, exp (z * y j) * (T j a).val.trace := by
  have := topologicalGroup (k := k) (E := E) (n := n)
  have := compactSpace (k := k) (E := E) (n := n)
  have : CompactSpace (above k E n (E' i)) := isCompact_iff_compactSpace.1
    ((E' i).fixingSubgroup_isClosed.preimage (continuous_subtype_val.comp (cont_parts (k := k) (E := E) (n := n)).snd)).isCompact
  obtain ⟨e, he⟩ := hr
  have mul (a b : ComplexLGroup k E n) (p : (a.right : GQ) ∈ Gal (E' i)) : (u (a * b)).left i (1 : Gal k) = (u a).left i (1 : Gal k) * (u b).left i (1 : Gal k) := by
    rw [map_mul]
    exact mul_left _ _ 1 1 (one_mid (by rwa [hu]))
  have val (a : ComplexLGroup k E n) (o : (a.right : GQ) ∈ Gal (E' i)) (p q) :
      ((u a).left i (1 : Gal k)).val p q = (r.comp u a).val (e ((1 : Gal k), p)) (e ((1 : Gal k), q)) := by
    refine ((he (u a) _ _ p q).trans (if_pos ?_)).symm
    rw [hu]
    exact (inv_smul_eq_iff.1 ((FunctorialityConsequences.fix_iff a.right 1 1).2 (one_mid o))).symm
  have w (i) : Continuous (Unitary.toUnits : unitaryGroup (Fin (n i)) ℂ → GL (Fin (n i)) ℂ) :=
    Units.continuous_iff.2 ⟨continuous_subtype_val, continuous_subtype_val.comp continuous_inv⟩
  have c : Continuous fun a : LGroup k E n => ((compact a).left, (compact a).right) :=
    (continuous_pi fun i => continuous_pi fun t => (w i).comp ((continuous_apply t).comp ((continuous_apply i).comp cont_parts.fst))).prodMk cont_parts.snd
  let ρ : above k E n (E' i) →* GL (Fin (n' i)) ℂ := MonoidHom.mk' (fun a => (u (compact a.1)).left i (1 : Gal k)) fun a b => by
    rw [Subgroup.coe_mul, map_mul compact]
    exact mul _ _ a.2
  have c₁ : Continuous fun a => (ρ a).val := continuous_matrix fun p q =>
    ((Units.continuous_val.comp ((h.1.comp c).comp continuous_subtype_val)).matrix_elem _ _).congr fun a => (val (compact a.1) a.2 p q).symm
  have c₂ : Continuous ρ := Units.continuous_iff.2 ⟨c₁, (c₁.comp continuous_inv).congr fun a => congrArg Units.val (map_inv ρ a)⟩
  have o (z) : ((central x z : ComplexLGroup k E n).right : GQ) ∈ Gal (E' i) := one_mem (Gal (E' i))
  choose γ hγ using central_compact (k := k) (E := E) (n := n) x
  have g (t) : γ t ∈ above k E n (E' i) := by
    have := o (t * I)
    rwa [← hγ] at this
  obtain ⟨⟨c, d, y, S, cS, hd, b⟩, -⟩ := (st_blocks _ _ ρ c₂).2 (fun t => ⟨γ t, g t⟩) (fun z => ((u (central x z)).left i (1 : Gal k)).val)
    (fun t a => Subtype.ext (compact_injective (by rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, hγ, central_comm])))
    (fun z z' => by rw [central_add, mul _ _ (o z), Units.val_mul]) (fun p q z => by
      obtain ⟨φ, hφ⟩ := h.2 (e ((1 : Gal k), p)) (e ((1 : Gal k), q))
      let _ := fun i => Fintype.ofFinite (Emb k (E i))
      have d : Differentiable ℂ fun (z : ℂ) i (t : Emb k (E i)) p q => ((central x z : ComplexLGroup k E n).left i t).val p q := by
        simp only [central_val, Matrix.smul_apply, smul_eq_mul]
        fun_prop
      exact ((hφ (central x z).left).1.comp z (d z)).congr_of_eventuallyEq (.of_forall fun z => (val _ (o z) p q).trans (hφ (central x z).left).2))
    fun t => by rw [← hγ]; rfl
  have b' (a : above k E n (E' i)) (z) : ((u (compact a.1 * central x z)).left i (1 : Gal k)).val.trace = ∑ j, exp (z * y j) * (S j a).val.trace := by
    rw [mul (compact a.1) _ a.2, Units.val_mul]
    exact b a z
  by_cases x0 : x = 0
  · subst x0
    refine ⟨c, d, 0, S, cS, hd, fun _ => rfl, fun a z => ?_⟩
    rw [central_zero, b']
    simp
  · exact ⟨c, d, y, S, cS, hd, fun p => (x0 p).elim, b'⟩

variable {D : Datum} {f : ∀ i, Isob (E i)} {φ : Grp D k →* Lift.L k f}

section
variable (B : Base D) (h : IsGlobal D k f φ) {K : Fld} [NumberField K] {c : ℕ} {d : Fin c → ℕ} {R : ∀ j, D.Z → LocalLanglandsTheory.Mat (d j)} {Y : Fin c → Isob K}
  (cY : ∀ j, Compatible (Y j) D (R j)) {t : Gal k} {χ : Lift.L k f → ℂ} {w : Fin c → ℂ}
  (key : ∀ (g : Grp D k) (b : Lift.L k f) (y : D.Z), b.right = 1 → D.gal y = t → (t : GQ)⁻¹ * D.gal g * t ∈ Gal K →
    χ (b * φ g * b⁻¹) = ∑ j, w j * (R j (y⁻¹ * g * y)).trace)
include B h cY key

theorem atFin (le : k ≤ K) {P : Ideal (𝓞 Qb)} (hP : P.IsMaximal) {l} (hl : Lift.IsFin k f P l) (g : WW k P × SU2) (ht : (t : GQ)⁻¹ * g.1 * t ∈ Gal K) :
    χ (l g) = ∑ j, w j * finiteParameterCharacter (Y j) ((t : GQ)⁻¹ • P) ((t : GQ)⁻¹ * g.1 * t) g.2 := by
  obtain ⟨p, x, rfl⟩ := B.weil.onto P hP
  obtain ⟨l₀, h₀, z⟩ := h.fin p x
  obtain ⟨z, z1, z2⟩ := z g
  obtain ⟨b, b1, e⟩ := Lift.fin_conj Lift.s_unitary h₀ hl
  obtain ⟨y, hy⟩ := D.onto t
  rw [e, z2, key z b y b1 hy (by rwa [← h.1, ← z2, (h₀ g).1]), z1]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  have e1 := B.weil.move p x y
  have e2 := B.weil.conjugation₂ p x y g.1 g.2
  have e3 := (cY j).fin p (x * y) g.2 ((t : GQ)⁻¹ * g.1 * t)
  have e4 := (B.weil.max p (x * y)).1
  rw [hy] at e1 e2
  rw [e1] at e3 e4
  rw [e2] at e3
  exact e3 (FunctorialityConsequences.conj_mem_weilGroup le hP e4 t.2 g.1.2 ht)

theorem atInf {e l} (hl : Lift.IsInf k f e l) (a : ℂˣ) : χ (l a) = ∑ j, w j * characterOnComplexUnits (Y j) (along e t K) a := by
  obtain ⟨x, rfl⟩ := B.weil.embOnto e
  obtain ⟨l₀, h₀, z, -⟩ := h.inf x
  obtain ⟨z, z1, z2⟩ := z a
  obtain ⟨b, b1, e⟩ := Lift.inf_conj Lift.s_unitary h₀ hl
  obtain ⟨y, hy⟩ := D.onto t
  rw [e, z2, key z b y b1 hy (by
    rw [← h.1, ← z2, (h₀ a).1, OneMemClass.coe_one, mul_one, inv_mul_cancel]
    exact one_mem _), z1]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  rw [← hy, FunctorialityConsequences.along_eq, ← (cY j).complex]
  congr 2
  group

theorem atReal {e l J} (hl : Lift.IsReal k f e l J) (a : ℂˣ) (ht : (t : GQ)⁻¹ * J.right * t ∈ Gal K) : χ (J * l a) = ∑ j, w j * characterOnNontrivialCoset (Y j) (along e t K) a := by
  obtain ⟨x, rfl⟩ := B.weil.embOnto e
  obtain ⟨l₀, h₀, z, h₁⟩ := h.inf x
  obtain ⟨z, z1, z2⟩ := z a
  have gj := FunctorialityConsequences.conj_eq D x _ hl.2.1
  obtain ⟨J₀, j1⟩ : ∃ J₀ : Grp D k, J₀ = x⁻¹ * D.j * x := ⟨⟨_, by rw [Subgroup.mem_comap, gj]; exact J.right.2⟩, rfl⟩
  obtain ⟨b, b1, e₁, e⟩ := Lift.real_conj Lift.s_unitary (h₁ J₀ j1) hl
  obtain ⟨y, hy⟩ := D.onto t
  have e₂ : J * l a = b * φ (J₀ * z) * b⁻¹ := by
    rw [e, e₁, z2, map_mul]
    group
  have hz : D.H (inc K) ((x * y)⁻¹ * D.j * (x * y)) := by
    rw [Transfer.Global.mem B, Subgroup.mem_comap, show (x * y)⁻¹ * D.j * (x * y) = y⁻¹ * (x⁻¹ * D.j * x) * y by group, map_mul, map_mul, gj, map_inv, hy]
    exact ht
  rw [e₂, key _ b y b1 hy (by rwa [Subgroup.coe_mul, map_mul, j1, gj, ← h.1, ← z2, (h₀ a).1, OneMemClass.coe_one, mul_one])]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  rw [← hy, FunctorialityConsequences.along_eq, ← (cY j).real _ a hz, Subgroup.coe_mul, j1, z1]
  congr 2
  group
end

variable {x : Fin s → ℝ} {u : ComplexLGroup k E (fun i => AutomorphicTensorProduct.rank (f i)) →* ComplexLGroup k E' n'}

theorem unique (l : Lift.Parameters k f) (le : ∀ i, k ≤ E' i) {A A'} (a : IsTransfer f x u A) (a' : IsTransfer f x u A') : A = A' := by
  refine funext fun i => eq_of_characterAt fun w σ p c => ?_
  obtain ⟨v, b, hb, e⟩ := AutomorphicRepresentationsGL.CM.exists_pt k (ptV (E' i) w).max
  have O : WeilDeligneTheory.Ov (ptV k v) (ptV (E' i) w) b := ⟨le i, hb, e⟩
  rw [O.eqW weil] at p
  have q : b⁻¹⁻¹ * (b⁻¹ * σ * b) * b⁻¹ = σ := by group
  have o : b⁻¹⁻¹ * (b⁻¹ * σ * b) * b⁻¹ ∈ Gal (E' i) := q.symm ▸ p.2
  have := ((a l i ⟨b⁻¹, inv_mem hb⟩).1 v (⟨_, (O.memW weil).1 p.1⟩, c) o).symm.trans ((a' l i ⟨b⁻¹, inv_mem hb⟩).1 v (⟨_, (O.memW weil).1 p.1⟩, c) o)
  change characterAt (A i) (b⁻¹⁻¹ • _) (b⁻¹⁻¹ * (b⁻¹ * σ * b) * b⁻¹) c = characterAt (A' i) (b⁻¹⁻¹ • _) (b⁻¹⁻¹ * (b⁻¹ * σ * b) * b⁻¹) c at this
  rwa [q, inv_inv, ← e] at this

variable (x) in
theorem sums (B : Base D) (h : IsGlobal D k f φ) (hu : ∀ a, (u a).right = a.right) {i} (le : k ≤ E' i) {r : ComplexLGroup k E' n' →* GL (Fin m) ℂ}
    (hr : IsInducedStandard r i) (H : IsHolomorphic (r.comp u)) :
    ∃ (c : ℕ) (d : Fin c → ℕ) (y : Fin c → ℝ) (R : ∀ j, D.Z → LocalLanglandsTheory.Mat (d j)) (Y : Fin c → Isob (E' i)), (∀ j, IsAttachedParameter (Y j) D (R j)) ∧ ∑ j, d j = n' i ∧ (x = 0 → y = 0) ∧
      ∀ (t : Gal k) z (g : Grp D k) (b : Lift.L k f) (a : D.Z), b.right = 1 → D.gal a = t → (t : GQ)⁻¹ * D.gal g * t ∈ Gal (E' i) →
        ((u (compact (b * φ g * b⁻¹) * central x z)).left i t).val.trace = ∑ j, exp (z * y j) * (R j (a⁻¹ * g * a)).trace := by
  obtain ⟨c, d, y, T, cT, hd, y0, e⟩ := weights x hu hr H
  have le' : (Gal (E' i)).comap D.gal ≤ (Gal k).comap D.gal := Subgroup.comap_mono (CharactersWithLocalConditions.Gal_anti le)
  let ψ : Grp D (E' i) →* above k E (fun i => AutomorphicTensorProduct.rank (f i)) (E' i) := (φ.comp (Subgroup.inclusion le')).codRestrict _ fun g => by
    show ((φ ⟨g, le' g.2⟩).right : GQ) ∈ Gal (E' i)
    rw [h.1]
    exact g.2
  have cφ : Continuous φ := cont_mk.comp (h.cont.prodMk (continuous_induced_rng.2 ((B.weil.galCont.comp continuous_subtype_val).congr fun z => (h.1 z).symm)))
  have cψ : Continuous ψ := (cφ.comp (continuous_subtype_val.subtype_mk fun g => le' g.2)).subtype_mk _
  choose R rep eR using fun j => FunctorialityConsequences.isRep B (E' i) ((T j).comp ψ) ((cT j).comp cψ)
  choose Y hY using fun j => (B.lawsA (E' i)).aut _ _ (rep j)
  refine ⟨c, d, y, R, Y, hY, hd, y0, fun t z g b a b1 ha ht => ?_⟩
  have a0 : a ∈ (Gal k).comap D.gal := by rw [Subgroup.mem_comap, ha]; exact t.2
  have g0 : a⁻¹ * g * a ∈ (Gal (E' i)).comap D.gal := by rw [Subgroup.mem_comap, map_mul, map_mul, map_inv, ha]; exact ht
  have e3 : g * ⟨a, a0⟩ = ⟨a, a0⟩ * ⟨_, le' g0⟩ := Subtype.ext (by
    show g.1 * a = a * (a⁻¹ * g.1 * a)
    group)
  refine (entry_conj (b := u (compact (b * φ ⟨a, a0⟩))) ?_ ?_ ?_).trans ((e (ψ ⟨_, g0⟩) z).trans (Finset.sum_congr rfl fun j _ => ?_))
  · rw [← map_mul u, ← map_mul u, mul_assoc, central_comm, ← mul_assoc, ← mul_assoc, ← map_mul compact, ← map_mul compact]
    congr 3
    show _ = b * φ ⟨a, a0⟩ * φ ⟨_, le' g0⟩
    rw [mul_assoc b (φ ⟨a, a0⟩), ← map_mul φ, ← e3, map_mul]
    group
  · rw [hu]
    refine Subtype.ext ?_
    show ((b.right * (φ ⟨a, a0⟩).right : Gal k) : GQ) = t
    rw [b1, one_mul, h.1, ha]
  · rw [hu]
    show (t : GQ)⁻¹ * ((b.right * (φ g).right * b.right⁻¹ * 1 : Gal k) : GQ) * t ∈ _
    rwa [b1, one_mul, inv_one, mul_one, mul_one, h.1]
  · rw [eR j ⟨_, g0⟩]
    rfl

end Hom

open Hom LocalLanglandsTheory FunctorialOperations AutomorphicRepresentationsGL WeilDeligneTheory in
theorem lHomomorphisms (alg : Algebraic) (reps : Representations) (T : Transfers) : LHomomorphismFunctoriality := fun k _ s E _ le f x un => by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, G, T⟩ := T
  have par (l : Lift.Parameters k f) := isParameter x l le fun i => (tempered G (un i)).1
  refine ⟨⟨⟨fun _ => rfl, fun _ _ a => a⟩, fun l i t => ⟨fun v g => (par l).fin v g i t, fun w z => (par l).real w z i t, fun w z => (par l).complex w z i t⟩⟩,
    fun s' E' _ n' u le' hu => ?_⟩
  obtain ⟨D, hD⟩ := G
  have B := Pairs.base hD
  have cA := (localGlobal.2 D hD).1
  obtain ⟨⟨l₀⟩, ⟨φ, h⟩, -⟩ := ((T D hD).2 k).2 s E f fun i => ⟨le i, un i⟩
  choose r hr using fun i => (reps k s' E' le' n' i).1
  choose c d y R Y hY hd y0 key using fun i => sums x B h hu.1 (le' i) (hr i)
    ((alg k s E le _ _ _).1 (hu.2 _ _ (((reps k s' E' le' n' i).2.2 _ _).1 (hr i)).2.1))
  have cY := fun i j => cA _ _ _ _ (hY i j)
  have a : IsTransfer f x u fun i => ∑ j, (Y i j).map (normTwist (y i j)) := fun l i t => by
    refine ⟨fun v g p => ?_, fun w z p => ?_, fun w z => ?_⟩
    · have hP := WeilDeligneTheory.max_smul (t : GQ)⁻¹ (ptV k v).max
      have o : WeilDeligneTheory.Ov (ptV k v) (ptP (E' i) inferInstance _ hP) (t : GQ)⁻¹ := ⟨le' i, inv_mem t.2, rfl⟩
      refine (atFin B h (cY i) (χ := fun a => ((u (compact a * central x _)).left i t).val.trace) (key i t _) (le' i) (ptV k v).max (l.isFin v) g p).trans ?_
      rw [characterAt_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e := o.nrm weil (y i j) (FunctorialityConsequences.conj_mem_weilGroup (le' i) (ptV k v).max hP t.2 g.1.2 p)
      rw [show (t : GQ)⁻¹⁻¹ * ((t : GQ)⁻¹ * g.1 * t) * (t : GQ)⁻¹ = g.1 by group] at e
      rw [characterAt_twist, characterAt_tempered _ _ _ (cY i j).temperedFin]
      exact congrArg₂ (· * ·) ((exp_deg (ptV k v) _ _).trans e.symm) rfl
    · rw [twistR_eq, trR_sum]
      refine (atReal B h (cY i) (χ := fun a => ((u (compact a * central x _)).left i t).val.trace) (key i t _) (l.isReal w) z p).trans ?_
      exact Finset.sum_congr rfl fun j _ => by rw [exp_norm, trR_normTwist]
    · rw [normTwistComplex, trC_sum]
      refine (atInf B h (cY i) (χ := fun a => ((u (compact a * central x _)).left i t).val.trace) (key i t _) (l.isInf w) z).trans ?_
      exact Finset.sum_congr rfl fun j _ => by rw [exp_norm, trC_normTwist]
  refine ⟨⟨_, a, fun A b => unique l₀ le' b a⟩, fun A b i => ?_⟩
  obtain rfl := unique l₀ le' b a
  refine ⟨?_, fun x0 π p => ?_⟩
  · rw [rank_sum, ← hd]
    exact Finset.sum_congr rfl fun j _ => (rank_twist ..).trans ((B.lawsA _).dim _ _ _ (hY i j)).symm
  · obtain ⟨j, -, p⟩ := Multiset.mem_sum.1 p
    obtain ⟨τ, q, rfl⟩ := Multiset.mem_map.1 p
    rw [y0 i x0, Pi.zero_apply, ofReal_zero, LFunctionPoles.twist_zero]
    exact (hY i j).1 τ q

end MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
