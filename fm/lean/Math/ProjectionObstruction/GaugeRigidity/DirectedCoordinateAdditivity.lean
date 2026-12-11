import ProjectionObstruction.GaugeRigidity.RealCoordinateAdditivity
import Mathlib.Basic.NNReal.Basic

/-!
# Directed edge actions and real orbit weights

The directed action preserves each endpoint in its own role. The classification
also applies to a declared subgroup of those automorphisms.

AuthorityEffect: None.
-/

noncomputable section

namespace ProjectionObstruction.RealCoordinateAdditivity

open PaperGS003

variable {V E : Type*}

/-- Separate vertex and edge permutations preserve sources and targets in order,
including for multigraphs with loops and parallel edges. -/
def directedAutomorphisms (src tgt : E → V) :
    Subgroup (Equiv.Perm V × Equiv.Perm E) where
  carrier := {a | ∀ e, src (a.2 e) = a.1 (src e) ∧ tgt (a.2 e) = a.1 (tgt e)}
  one_mem' := fun _ => ⟨rfl, rfl⟩
  mul_mem' := by
    intro a b ha hb e
    change src (a.2 (b.2 e)) = a.1 (b.1 (src e)) ∧
      tgt (a.2 (b.2 e)) = a.1 (b.1 (tgt e))
    exact ⟨(ha (b.2 e)).1.trans (congrArg a.1 (hb e).1),
      (ha (b.2 e)).2.trans (congrArg a.1 (hb e).2)⟩
  inv_mem' := by
    intro a ha e
    change src (a.2.symm e) = a.1.symm (src e) ∧ tgt (a.2.symm e) = a.1.symm (tgt e)
    obtain ⟨hs, ht⟩ := ha (a.2.symm e)
    exact ⟨a.1.eq_symm_apply.mpr (by simpa using hs.symm),
      a.1.eq_symm_apply.mpr (by simpa using ht.symm)⟩

instance directedEdgeAction (src tgt : E → V) : MulAction (directedAutomorphisms src tgt) E where
  smul a e := a.val.2 e
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- A signed reindexing in the coordinates of a real fiber. -/
structure SignedCoordinatePermutation (k : ℕ) where
  perm : Equiv.Perm (Fin k)
  sign : Fin k → ℝ
  abs_sign : ∀ i, |sign i| = 1

namespace SignedCoordinatePermutation

variable {k : ℕ}

def transport (s : SignedCoordinatePermutation k) (x : Fin k → ℝ) : Fin k → ℝ :=
  fun i => s.sign i * x (s.perm i)

@[simp]
theorem transport_zero (s : SignedCoordinatePermutation k) :
    s.transport (fun _ => 0) = fun _ => 0 := by
  funext i
  simp [transport]

@[simp]
theorem edgeL1_transport (s : SignedCoordinatePermutation k) (x : Fin k → ℝ) :
    edgeL1 (s.transport x) = edgeL1 x := by
  simp only [edgeL1, transport, abs_mul, s.abs_sign, one_mul]
  exact Equiv.sum_comp s.perm (fun i => |x i|)

end SignedCoordinatePermutation

variable {G : Type*} [Group G] [MulAction G E] {k : ℕ}

/-- Apply the fiber transport at the preimage edge. The classification only
uses the individual transports and global invariance under each of them. -/
def pushCochain (fiber : G → E → SignedCoordinatePermutation k) (g : G)
    (x : E → Fin k → ℝ) : E → Fin k → ℝ :=
  fun e => (fiber g (g⁻¹ • e)).transport (x (g⁻¹ • e))

theorem push_singleEdgeCochain [DecidableEq E]
    (fiber : G → E → SignedCoordinatePermutation k) (g : G) (e : E) (u : Fin k → ℝ) :
    pushCochain fiber g (singleEdgeCochain e u) =
      singleEdgeCochain (g • e) ((fiber g e).transport u) := by
  funext f
  by_cases h : f = g • e
  · subst f
    simp [pushCochain, singleEdgeCochain]
  · have h' : g⁻¹ • f ≠ e := fun he => h (by rw [← he, smul_inv_smul])
    simp [pushCochain, singleEdgeCochain, h, h']

theorem edgeL1_realBasis (i : Fin k) : edgeL1 (realBasis i) = 1 := by
  rw [edgeL1, Finset.sum_eq_single i]
  · simp [realBasis]
  · intro j _ hji
    simp [realBasis, hji]
  · simp

variable [Fintype E] [DecidableEq E]

theorem orbitWeightedL1Total_single (w : EdgeOrbit G E → ℝ)
    (e : E) (i : Fin k) :
    orbitWeightedL1Total (orbitOf G) w (singleEdgeCochain e (realBasis i)) =
      w (orbitOf G e) := by
  change edgeWeightedL1Total (w ∘ orbitOf G) (singleEdgeCochain e (realBasis i)) = _
  rw [single_edge_weighted_l1_total, edgeL1_realBasis, mul_one]
  rfl

/-- Under edge locality and the real coordinate hypotheses, invariance under
the signed pushforwards is sufficient for a unique nonnegative weight per orbit. -/
theorem existsUnique_orbit_weights (A : E → CoordRealL1Axioms k) (i : Fin k)
    (globalGauge : (E → Fin k → ℝ) → ℝ)
    (locality : ∀ x, globalGauge x = ∑ e : E, (A e).ν (x e))
    (fiber : G → E → SignedCoordinatePermutation k)
    (invariant : ∀ g x, globalGauge (pushCochain fiber g x) = globalGauge x) :
    ∃! w : EdgeOrbit G E → NNReal,
      ∀ x, globalGauge x = orbitWeightedL1Total (orbitOf G) (fun o => (w o : ℝ)) x := by
  obtain ⟨w, hw⟩ := local_tally_factors_through_orbits A i globalGauge locality
    (realBasis i) (by rw [edgeL1_realBasis]; exact one_ne_zero)
    (fun g e => (fiber g e).transport)
    (fun g e => (fiber g e).edgeL1_transport _)
    (fun g e => by
      rw [← push_singleEdgeCochain]
      exact (invariant g _).symm)
  have global_nonneg (x : E → Fin k → ℝ) : 0 ≤ globalGauge x := by
    rw [locality]
    exact Finset.sum_nonneg fun e _ => (A e).nonneg _
  have nonnegWeight (o : EdgeOrbit G E) : 0 ≤ w o := by
    induction o using Quot.inductionOn with
    | _ e =>
      have h := global_nonneg (singleEdgeCochain e (realBasis i))
      rwa [hw, orbitWeightedL1Total_single] at h
  refine ⟨fun o => ⟨w o, nonnegWeight o⟩, hw, ?_⟩
  intro other hother
  funext o
  apply Subtype.ext
  induction o using Quot.inductionOn with
  | _ e =>
    have heq := (hother (singleEdgeCochain e (realBasis i))).symm.trans
      (hw (singleEdgeCochain e (realBasis i)))
    change (other (orbitOf G e) : ℝ) = w (orbitOf G e)
    simpa only [orbitWeightedL1Total_single] using heq

/-- GS-000's classification for the source- and target-preserving action. -/
theorem existsUnique_directed_orbit_weights (src tgt : E → V)
    (A : E → CoordRealL1Axioms k) (i : Fin k)
    (globalGauge : (E → Fin k → ℝ) → ℝ)
    (locality : ∀ x, globalGauge x = ∑ e : E, (A e).ν (x e))
    (fiber : directedAutomorphisms src tgt → E → SignedCoordinatePermutation k)
    (invariant : ∀ g x, globalGauge (pushCochain fiber g x) = globalGauge x) :
    ∃! w : EdgeOrbit (directedAutomorphisms src tgt) E → NNReal,
      ∀ x, globalGauge x =
        orbitWeightedL1Total (orbitOf (directedAutomorphisms src tgt)) (fun o => (w o : ℝ)) x :=
  existsUnique_orbit_weights A i globalGauge locality fiber invariant

theorem orbit_weight_pos_of_faithful (w : EdgeOrbit G E → NNReal)
    (i : Fin k)
    (faithful : ∀ x : E → Fin k → ℝ, x ≠ 0 →
      0 < orbitWeightedL1Total (orbitOf G) (fun o => (w o : ℝ)) x)
    (o : EdgeOrbit G E) : 0 < (w o : ℝ) := by
  induction o using Quot.inductionOn with
  | _ e =>
    have hne : singleEdgeCochain e (realBasis i) ≠ 0 := by
      intro h
      have hi := congrFun (congrFun h e) i
      simp [singleEdgeCochain, realBasis] at hi
    change 0 < (w (orbitOf G e) : ℝ)
    simpa only [orbitWeightedL1Total_single] using faithful _ hne

omit [DecidableEq E] in
/-- Positive orbit weights give a faithful tally, including the vacuous empty case. -/
theorem orbit_tally_faithful_of_positive (w : EdgeOrbit G E → NNReal)
    (positive : ∀ o, 0 < (w o : ℝ)) (x : E → Fin k → ℝ) (hne : x ≠ 0) :
    0 < orbitWeightedL1Total (orbitOf G) (fun o => (w o : ℝ)) x := by
  have edge_nonneg (e : E) : 0 ≤ edgeL1 (x e) :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  obtain ⟨e, he⟩ := Function.ne_iff.mp hne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp he
  have edge_pos : 0 < edgeL1 (x e) :=
    Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨j, Finset.mem_univ _, abs_pos.mpr hj⟩
  exact Finset.sum_pos'
    (fun f _ => mul_nonneg (w (orbitOf G f)).property (edge_nonneg f))
    ⟨e, Finset.mem_univ _, mul_pos (positive _) edge_pos⟩

omit [DecidableEq E] in
theorem orbit_weights_uniform_of_transitive (w : EdgeOrbit G E → ℝ)
    (base : E) (transitive : ∀ e, ∃ g : G, g • base = e) (x : E → Fin k → ℝ) :
    orbitWeightedL1Total (orbitOf G) w x = w (orbitOf G base) * ∑ e, edgeL1 (x e) := by
  apply edge_uniform_l1_collapse (w ∘ orbitOf G)
  intro e
  exact congrArg w (Quot.sound (transitive e)).symm

omit [DecidableEq E] in
theorem edgeWeightedL1Total_empty [IsEmpty E] (w : E → ℝ) (x : E → Fin k → ℝ) :
    edgeWeightedL1Total w x = 0 := by
  simp [edgeWeightedL1Total]

theorem unweighted_total_single (e : E) (i : Fin k) :
    (∑ f : E, edgeL1 (singleEdgeCochain e (realBasis i) f)) = 1 := by
  simpa only [edgeWeightedL1Total, one_mul, edgeL1_realBasis] using
    single_edge_weighted_l1_total (fun _ : E => 1) e (realBasis i)

/-- Unequal weights give a report collision witnessed by two unit-edge cochains. -/
theorem weighted_total_obstruction (i : Fin k) (w : E → ℝ) {e f : E}
    (hne : w e ≠ w f) :
    let x := singleEdgeCochain e (realBasis i)
    let y := singleEdgeCochain f (realBasis i)
    (∑ a, edgeL1 (x a)) = (∑ a, edgeL1 (y a)) ∧
      edgeWeightedL1Total w x ≠ edgeWeightedL1Total w y := by
  dsimp only
  exact ⟨(unweighted_total_single e i).trans (unweighted_total_single f i).symm,
    by simpa only [single_edge_weighted_l1_total, edgeL1_realBasis, mul_one] using hne⟩

/-- The unweighted total erases the edge label. Its fibers suffice for the
weighted total exactly when the weights are uniform. -/
theorem weighted_total_factors_iff_uniform [Nonempty E] (i : Fin k) (w : E → ℝ) :
    (∃ recover : ℝ → ℝ, ∀ x : E → Fin k → ℝ,
      edgeWeightedL1Total w x = recover (∑ e, edgeL1 (x e))) ↔
    ∃ α : ℝ, ∀ e, w e = α := by
  let base : E := Classical.choice ‹Nonempty E›
  constructor
  · rintro ⟨recover, h⟩
    have read_unit (e : E) : w e = recover 1 := by
      simpa only [single_edge_weighted_l1_total, edgeL1_realBasis, mul_one,
        unweighted_total_single] using
        h (singleEdgeCochain e (realBasis i))
    exact ⟨w base, fun e => (read_unit e).trans (read_unit base).symm⟩
  · rintro ⟨α, h⟩
    exact ⟨fun r => α * r, fun x => edge_uniform_l1_collapse w α x h⟩

section DirectedPath

def pathSrc (e : Fin 2) : Fin 3 := e.castSucc
def pathTgt (e : Fin 2) : Fin 3 := e.succ

private theorem path_edge_fixed
    (g : directedAutomorphisms pathSrc pathTgt) (e : Fin 2) : g • e = e := by
  have zero_fixed : g • (0 : Fin 2) = 0 := by
    by_contra h
    have h01 : g • (0 : Fin 2) = 1 := by omega
    have h10 : g • (1 : Fin 2) = 0 := by
      have unequal : g • (1 : Fin 2) ≠ g • (0 : Fin 2) :=
        fun h' => (by decide : (1 : Fin 2) ≠ 0) (g.val.2.injective h')
      omega
    have from_target := (g.property 0).2
    have from_source := (g.property 1).1
    change pathTgt (g • (0 : Fin 2)) = g.val.1 (pathTgt 0) at from_target
    change pathSrc (g • (1 : Fin 2)) = g.val.1 (pathSrc 1) at from_source
    rw [h01] at from_target
    rw [h10] at from_source
    exact (by decide : pathTgt 1 ≠ pathSrc 0)
      (from_target.trans ((congrArg g.val.1 (show pathTgt 0 = pathSrc 1 from rfl)).trans
        from_source.symm))
  have either : e = 0 ∨ e = 1 := by omega
  rcases either with rfl | rfl
  · exact zero_fixed
  · have unequal : g • (1 : Fin 2) ≠ g • (0 : Fin 2) :=
      fun h => (by decide : (1 : Fin 2) ≠ 0) (g.val.2.injective h)
    omega

def pathWeight (e : Fin 2) : ℝ := if e = 0 then 1 else 2

/-- CE4 on the real directed path. Arbitrary signed fiber reindexings preserve
the unequal-weight tally, which fails to descend to the unweighted total. -/
theorem directed_path_unequal_weights :
    (∀ (fiber : directedAutomorphisms pathSrc pathTgt → Fin 2 → SignedCoordinatePermutation 1)
      (g : directedAutomorphisms pathSrc pathTgt) (x : Fin 2 → Fin 1 → ℝ),
      edgeWeightedL1Total pathWeight (pushCochain fiber g x) =
        edgeWeightedL1Total pathWeight x) ∧
    ¬ ∃ recover : ℝ → ℝ, ∀ x : Fin 2 → Fin 1 → ℝ,
      edgeWeightedL1Total pathWeight x = recover (∑ e, edgeL1 (x e)) := by
  constructor
  · intro fiber g x
    simp [edgeWeightedL1Total, pushCochain, path_edge_fixed]
  · rw [weighted_total_factors_iff_uniform (0 : Fin 1)]
    rintro ⟨α, hα⟩
    have h := (hα 0).trans (hα 1).symm
    norm_num [pathWeight] at h

end DirectedPath

end ProjectionObstruction.RealCoordinateAdditivity
