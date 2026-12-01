import WitnessedDifference.RulerTransport
import WitnessedDifference.FiniteGravityObstructions
import WitnessedDifference.GraphTallyCohomology

/-!
# NonabelianCurvatureShadow: Nonabelian frame-graph holonomy vs abelian cohomological shadows (DER-14701)

Layer: formal finite graph connection holonomy, abelianization quotients, and presentation-change
countermodels. Nothing here claims continuum differential geometry, physical curvature fields, or
Einstein equations.

Context (`B-GEO`, Stage 7 Problem 2, retiring `OWE-10707` `ruler_presentation_terms` as
`NEEDED DER-14701`):
1. **Nonabelian `FrameGraph` connection, vertex gauge, and rooted flatness:**
   - Equip `G : Graph n m` with link bijections `stepBij : Fin m → Bij X X` (`FrameGraph n m X`),
     walk transport `walkBij`, and vertex gauge transformations `gaugeTransform F g`.
   - Closed-loop holonomy at basepoint `u` conjugates by `g u` (`walkBij_closed_loop_conjugacy`),
     and on any graph rooted at `r` with constructive routes `reach : ∀ v, Walk G r v`, flatness
     (`FlatFrameGraph F`) holds iff every closed walk transports by `Bij.rfl' X`
     (`flat_iff_closed_loops_id`).
2. **Vanishing of every abelian `Int` or `Z/2` shadow on commutator curvature:**
   - Every homomorphism `AbelianIntShadow X` (`eval (K.trans L) = eval K + eval L`) evaluates
     `commutatorBij K L` to `0` (`abelianShadow_vanishes_on_commutator`) and every parity
     homomorphism `AbelianMod2Shadow X` (`eval (K.trans L) = xor (eval K) (eval L)`) evaluates
     `commutatorBij K L` to `false` (`abelianShadowMod2_vanishes_on_commutator`).
   - Around a 4-step square plaquette `[K, L]`, any abelianized link tally `[a, b, -a, -b]`
     represents `zeroClass` in Stage 5 `H1Class` (`commutator_plaquette_h1_zero`).
3. **Two explicit nonzero-curvature commutator plaquettes with zero abelian shadow, plus `OWE-10707` necessity:**
   - **(a) `Fin 5` ruler-transport plaquettes:** `swap01Bij` (`[1, 0, 2, 3, 4]`, non-affine transposition)
     and `z5WitnessBij` (`[0, 2, 1, 3, 4]`, non-affine `DER-12703` witness) have commutator
     `(0 1 2) ≠ Bij.rfl' (Fin 5)` in `[S_5, S_5] = A_5`, and genuinely affine `affineFlip01Bij`
     (`[1, 0, 4, 3, 2]`, `4 x + 1 mod 5`) with `z5WitnessBij` has even commutator `(0 4)(1 2) ≠ rfl'`
     in `A_5`, both invisible to EVERY `Int` and `Z/2` shadow (`z5_commutator_nontrivial_invisible`).
   - **(b) `V4` 4D box-frame plaquette:** `fold01Bij` (`foldTurn4 e4_0 e4_1`) and `fold02Bij`
     (`foldTurn4 e4_0 e4_2`) have commutator carrying `e4_1 ↦ -e4_0 ≠ e4_1` while every abelian
     shadow vanishes (`fold4_commutator_nontrivial_invisible`).
   - **Shared-end relabelling price (`OWE-10707`):** relaxing `c (σ x) (σ u)` to independent
     source/target relabellings `(id, z5PermInt)` trivializes the non-affine witness cost
     `k * x * z5PermInt u` and its `plaq` readout back to the identity-transport cost `k * x * u`
     (`independent_end_relabel_trivializes_z5Witness`).

Terms used: `S0_lean_core_host`, `ruler_presentation_terms` (`OWE-10707`).
-/

set_option autoImplicit false

namespace WitnessedDifference.NonabelianCurvatureShadow

open OmegaCodex.Reasoning.WalkHolonomy (Graph Walk)
open WitnessedDifference.FamilyClosureNaturality (Bij)
open WitnessedDifference.GraphTallyCohomology
open WitnessedDifference.RulerTransport
open WitnessedDifference.FiniteGravityObstructions

/-! ## 1. Extensional group laws on `Bij` -/

/-- Extensionality of two-sided bijections: agreement on `fwd` forces equality of `Bij` records. -/
theorem bij_ext {A B : Type} {f g : Bij A B} (h : ∀ x : A, f.fwd x = g.fwd x) : f = g := by
  have hfwd : f.fwd = g.fwd := funext h
  have hbwd : f.bwd = g.bwd := by
    funext y
    calc f.bwd y = f.bwd (g.fwd (g.bwd y)) := by rw [g.fwd_bwd]
      _ = f.bwd (f.fwd (g.bwd y)) := by rw [hfwd]
      _ = g.bwd y := f.bwd_fwd (g.bwd y)
  cases f
  cases g
  simp only [Bij.mk.injEq] at hfwd hbwd ⊢
  exact ⟨hfwd, hbwd⟩

theorem bij_trans_assoc {A B C D : Type} (e : Bij A B) (f : Bij B C) (g : Bij C D) :
    (e.trans f).trans g = e.trans (f.trans g) :=
  bij_ext fun _ => rfl

theorem bij_rfl_trans {A B : Type} (e : Bij A B) : (Bij.rfl' A).trans e = e :=
  bij_ext fun _ => rfl

theorem bij_trans_rfl {A B : Type} (e : Bij A B) : e.trans (Bij.rfl' B) = e :=
  bij_ext fun _ => rfl

theorem bij_trans_symm {A B : Type} (e : Bij A B) : e.trans e.symm = Bij.rfl' A :=
  bij_ext fun x => e.bwd_fwd x

theorem bij_symm_trans {A B : Type} (e : Bij A B) : e.symm.trans e = Bij.rfl' B :=
  bij_ext fun y => e.fwd_bwd y

theorem bij_symm_symm {A B : Type} (e : Bij A B) : e.symm.symm = e :=
  bij_ext fun _ => rfl

theorem bij_symm_trans_rev {A B C : Type} (e : Bij A B) (f : Bij B C) :
    (e.trans f).symm = f.symm.trans e.symm :=
  bij_ext fun _ => rfl

/-- Group commutator `[K, L] := K ; L ; K⁻¹ ; L⁻¹` in `Bij X X`. -/
def commutatorBij {X : Type} (K L : Bij X X) : Bij X X :=
  K.trans (L.trans (K.symm.trans L.symm))

/-! ## 2. Nonabelian `FrameGraph`, walk transport, gauge conjugacy, and rooted flatness -/

/-- Finite directed graph equipped with fiber transport bijections `stepBij : Fin m → Bij X X`. -/
structure FrameGraph (n m : Nat) (X : Type) where
  graph : Graph n m
  stepBij : Fin m → Bij X X

/-- Vertex-local frame gauge on `n` places. -/
abbrev FrameGauge (n : Nat) (X : Type) : Type := Fin n → Bij X X

/-- Parallel transport along a formal walk on `F.graph` (left-to-right composition along steps). -/
def walkBij {n m : Nat} {X : Type} (F : FrameGraph n m X) :
    {u v : Fin n} → Walk F.graph u v → Bij X X
  | _, _, .nil _ => Bij.rfl' X
  | _, _, .fwd e p => (F.stepBij e).trans (walkBij F p)
  | _, _, .bwd e p => (F.stepBij e).symm.trans (walkBij F p)

theorem walkBij_append {n m : Nat} {X : Type} (F : FrameGraph n m X)
    {u v w : Fin n} (p : Walk F.graph u v) (q : Walk F.graph v w) :
    walkBij F (Walk.append p q) = (walkBij F p).trans (walkBij F q) := by
  induction p with
  | nil _ =>
      simp only [Walk.append, walkBij, bij_rfl_trans]
  | fwd e p ih =>
      simp only [Walk.append, walkBij, ih, bij_trans_assoc]
  | bwd e p ih =>
      simp only [Walk.append, walkBij, ih, bij_trans_assoc]

theorem walkBij_reverse {n m : Nat} {X : Type} (F : FrameGraph n m X)
    {u v : Fin n} (p : Walk F.graph u v) :
    walkBij F (Walk.reverse p) = (walkBij F p).symm := by
  induction p with
  | nil _ =>
      exact bij_ext fun _ => rfl
  | fwd e p ih =>
      simp only [Walk.reverse, walkBij_append, walkBij, ih, bij_trans_rfl, bij_symm_trans_rev]
  | bwd e p ih =>
      simp only [Walk.reverse, walkBij_append, walkBij, ih, bij_trans_rfl,
        bij_symm_trans_rev, bij_symm_symm]

/-- Gauge-transformed frame connection `e ↦ (g (src e))⁻¹ ; stepBij e ; g (tgt e)`. -/
def gaugeTransform {n m : Nat} {X : Type}
    (F : FrameGraph n m X) (g : FrameGauge n X) : FrameGraph n m X where
  graph := F.graph
  stepBij e := (g (F.graph.src e)).symm.trans ((F.stepBij e).trans (g (F.graph.tgt e)))

/-- Gauge covariance of `walkBij` along any walk from `u` to `v`. -/
theorem walkBij_gauge_covariant {n m : Nat} {X : Type}
    (F : FrameGraph n m X) (g : FrameGauge n X)
    {u v : Fin n} (p : Walk F.graph u v) :
    walkBij (gaugeTransform F g) p = (g u).symm.trans ((walkBij F p).trans (g v)) := by
  induction p with
  | nil u =>
      simp only [walkBij, bij_rfl_trans, bij_symm_trans]
  | fwd e p ih =>
      change ((g (F.graph.src e)).symm.trans ((F.stepBij e).trans (g (F.graph.tgt e)))).trans
          (walkBij (gaugeTransform F g) p) =
        (g (F.graph.src e)).symm.trans (((F.stepBij e).trans (walkBij F p)).trans _)
      rw [ih]
      apply bij_ext
      intro x
      dsimp only [Bij.trans, Bij.symm]
      rw [(g (F.graph.tgt e)).bwd_fwd]
  | bwd e p ih =>
      change ((g (F.graph.src e)).symm.trans ((F.stepBij e).trans (g (F.graph.tgt e)))).symm.trans
          (walkBij (gaugeTransform F g) p) =
        (g (F.graph.tgt e)).symm.trans (((F.stepBij e).symm.trans (walkBij F p)).trans _)
      rw [ih]
      apply bij_ext
      intro x
      dsimp only [Bij.trans, Bij.symm]
      rw [(g (F.graph.src e)).bwd_fwd]

/-- Closed-loop holonomy at basepoint `u` conjugates by `g u` under any local gauge change. -/
theorem walkBij_closed_loop_conjugacy {n m : Nat} {X : Type}
    (F : FrameGraph n m X) (g : FrameGauge n X)
    {u : Fin n} (p : Walk F.graph u u) :
    walkBij (gaugeTransform F g) p = (g u).symm.trans ((walkBij F p).trans (g u)) :=
  walkBij_gauge_covariant F g p

/-- A frame connection is flat when it is pure vertex gauge `(g (src e))⁻¹ ; g (tgt e)`. -/
def FlatFrameGraph {n m : Nat} {X : Type} (F : FrameGraph n m X) : Prop :=
  ∃ g : FrameGauge n X, ∀ e : Fin m,
    F.stepBij e = (g (F.graph.src e)).symm.trans (g (F.graph.tgt e))

/-- Every closed walk transports by the identity bijection `Bij.rfl' X`. -/
def ClosedLoopsId {n m : Nat} {X : Type} (F : FrameGraph n m X) : Prop :=
  ∀ (u : Fin n) (p : Walk F.graph u u), walkBij F p = Bij.rfl' X

theorem flat_walkBij_potential {n m : Nat} {X : Type}
    (F : FrameGraph n m X) (g : FrameGauge n X)
    (hg : ∀ e : Fin m, F.stepBij e = (g (F.graph.src e)).symm.trans (g (F.graph.tgt e)))
    {u v : Fin n} (p : Walk F.graph u v) :
    walkBij F p = (g u).symm.trans (g v) := by
  induction p with
  | nil u =>
      simp only [walkBij]
      exact (bij_symm_trans (g u)).symm
  | fwd e p ih =>
      simp only [walkBij, hg e, ih]
      apply bij_ext
      intro x
      dsimp only [Bij.trans, Bij.symm]
      rw [(g (F.graph.tgt e)).bwd_fwd]
  | bwd e p ih =>
      simp only [walkBij, hg e, ih]
      apply bij_ext
      intro x
      dsimp only [Bij.trans, Bij.symm]
      rw [(g (F.graph.src e)).bwd_fwd]

/-- On any graph with constructive walks from a root `r` to every place, flatness holds iff every
closed walk has trivial holonomy `Bij.rfl' X`. -/
theorem flat_iff_closed_loops_id {n m : Nat} {X : Type}
    (F : FrameGraph n m X) (r : Fin n) (reach : ∀ v : Fin n, Walk F.graph r v) :
    FlatFrameGraph F ↔ ClosedLoopsId F := by
  constructor
  · rintro ⟨g, hg⟩ u p
    rw [flat_walkBij_potential F g hg p]
    exact bij_symm_trans (g u)
  · intro hclosed
    refine ⟨fun v => walkBij F (reach v), fun e => ?_⟩
    let loop : Walk F.graph r r :=
      Walk.append (reach (F.graph.src e))
        (Walk.fwd e (Walk.reverse (reach (F.graph.tgt e))))
    have hloop : walkBij F loop = Bij.rfl' X := hclosed r loop
    dsimp only [loop] at hloop
    rw [walkBij_append, walkBij, walkBij_reverse] at hloop
    apply bij_ext
    intro x
    have hx := congrArg (fun b => b.fwd ((walkBij F (reach (F.graph.src e))).bwd x)) hloop
    dsimp only [Bij.trans, Bij.rfl', Bij.symm] at hx ⊢
    have hcan : (walkBij F (reach (F.graph.src e))).fwd
        ((walkBij F (reach (F.graph.src e))).bwd x) = x :=
      (walkBij F (reach (F.graph.src e))).fwd_bwd x
    rw [hcan] at hx
    have hy := congrArg (walkBij F (reach (F.graph.tgt e))).fwd hx
    rw [(walkBij F (reach (F.graph.tgt e))).fwd_bwd] at hy
    exact hy

/-! ## 3. Abelian `Int` and `Z/2` shadows vanish on all commutator curvature -/

/-- Additive integer shadow homomorphism `Bij X X → Int`. -/
structure AbelianIntShadow (X : Type) where
  eval : Bij X X → Int
  map_trans : ∀ K L : Bij X X, eval (K.trans L) = eval K + eval L

/-- Mod-2 parity shadow homomorphism `Bij X X → Bool` (`xor`). -/
structure AbelianMod2Shadow (X : Type) where
  eval : Bij X X → Bool
  map_trans : ∀ K L : Bij X X, eval (K.trans L) = xor (eval K) (eval L)

theorem abelianShadow_rfl {X : Type} (S : AbelianIntShadow X) :
    S.eval (Bij.rfl' X) = 0 := by
  have h := S.map_trans (Bij.rfl' X) (Bij.rfl' X)
  rw [bij_rfl_trans] at h
  omega

theorem abelianShadow_symm {X : Type} (S : AbelianIntShadow X) (K : Bij X X) :
    S.eval K.symm = - S.eval K := by
  have h := S.map_trans K K.symm
  rw [bij_trans_symm, abelianShadow_rfl] at h
  omega

/-- Every integer homomorphism on `Bij X X` vanishes on every commutator `[K, L]`. -/
theorem abelianShadow_vanishes_on_commutator {X : Type}
    (S : AbelianIntShadow X) (K L : Bij X X) :
    S.eval (commutatorBij K L) = 0 := by
  unfold commutatorBij
  rw [S.map_trans, S.map_trans, S.map_trans, abelianShadow_symm, abelianShadow_symm]
  omega

theorem abelianShadowMod2_rfl {X : Type} (S : AbelianMod2Shadow X) :
    S.eval (Bij.rfl' X) = false := by
  have h := S.map_trans (Bij.rfl' X) (Bij.rfl' X)
  rw [bij_rfl_trans] at h
  cases hb : S.eval (Bij.rfl' X)
  · rfl
  · rw [hb] at h
    exact absurd h (by decide)

theorem abelianShadowMod2_symm {X : Type} (S : AbelianMod2Shadow X) (K : Bij X X) :
    S.eval K.symm = S.eval K := by
  have h := S.map_trans K K.symm
  rw [bij_trans_symm, abelianShadowMod2_rfl] at h
  cases hk : S.eval K <;> cases hs : S.eval K.symm
  · rfl
  · rw [hk, hs] at h; exact absurd h (by decide)
  · rw [hk, hs] at h; exact absurd h (by decide)
  · rfl

/-- Every mod-2 parity homomorphism on `Bij X X` (including permutation sign) vanishes on every
commutator `[K, L]`. -/
theorem abelianShadowMod2_vanishes_on_commutator {X : Type}
    (S : AbelianMod2Shadow X) (K L : Bij X X) :
    S.eval (commutatorBij K L) = false := by
  unfold commutatorBij
  rw [S.map_trans, S.map_trans, S.map_trans, abelianShadowMod2_symm, abelianShadowMod2_symm]
  cases S.eval K <;> cases S.eval L <;> rfl

/-- Integer 1-cochain induced on `F.graph` by an abelian shadow `S`. -/
def shadowCochain {n m : Nat} {X : Type}
    (F : FrameGraph n m X) (S : AbelianIntShadow X) : Cochain1 m :=
  fun e => S.eval (F.stepBij e)

/-- Evaluating `shadowCochain F S` along any walk agrees with `S.eval (walkBij F p)`. -/
theorem tallyWith_shadowCochain {n m : Nat} {X : Type}
    (F : FrameGraph n m X) (S : AbelianIntShadow X)
    {u v : Fin n} (p : Walk F.graph u v) :
    tallyWith (shadowCochain F S) p = S.eval (walkBij F p) := by
  induction p with
  | nil _ =>
      simp only [tallyWith, walkBij, abelianShadow_rfl]
  | fwd e p ih =>
      simp only [tallyWith, shadowCochain, walkBij, S.map_trans, ih]
  | bwd e p ih =>
      simp only [tallyWith, shadowCochain, walkBij, S.map_trans, abelianShadow_symm, ih]

/-- Directed 4-link square plaquette graph `0 → 1 → 2 → 3 → 0`. -/
def squarePlaquetteGraph : Graph 4 4 where
  src
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 3
  tgt
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 3
    | ⟨3, _⟩ => 0
  w := fun _ => 0

/-- Any commutator-shaped link tally `[a, b, -a, -b]` around `squarePlaquetteGraph` is exact
(`coboundary0`) and therefore represents `zeroClass` in Stage 5 `H1Class`. -/
def commutatorPlaquetteTally (a b : Int) : Cochain1 4
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => -a
  | ⟨3, _⟩ => -b

theorem commutator_plaquette_h1_zero (a b : Int) :
    classOf squarePlaquetteGraph (commutatorPlaquetteTally a b) =
      zeroClass squarePlaquetteGraph := by
  apply Quotient.sound
  let φ : Cochain0 4 := fun
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => a
    | ⟨2, _⟩ => a + b
    | ⟨3, _⟩ => b
  refine ⟨φ, fun e => ?_⟩
  match e with
  | ⟨0, _⟩ => simp only [commutatorPlaquetteTally, zeroCochain1, coboundary0, squarePlaquetteGraph, φ]
  | ⟨1, _⟩ => simp only [commutatorPlaquetteTally, zeroCochain1, coboundary0, squarePlaquetteGraph, φ]; omega
  | ⟨2, _⟩ => simp only [commutatorPlaquetteTally, zeroCochain1, coboundary0, squarePlaquetteGraph, φ]; omega
  | ⟨3, _⟩ => simp only [commutatorPlaquetteTally, zeroCochain1, coboundary0, squarePlaquetteGraph, φ]; omega
  | ⟨q + 4, hlt⟩ => exact False.elim (by omega)

/-- Frame connection on `squarePlaquetteGraph` traversing `K`, `L`, `K⁻¹`, `L⁻¹` forward around
`0 → 1 → 2 → 3 → 0`. -/
def squareCommutatorFrame {X : Type} (K L : Bij X X) : FrameGraph 4 4 X where
  graph := squarePlaquetteGraph
  stepBij
    | ⟨0, _⟩ => K
    | ⟨1, _⟩ => L
    | ⟨2, _⟩ => K.symm
    | ⟨3, _⟩ => L.symm

/-- Forward closed walk around `squarePlaquetteGraph`. -/
def squareLoopWalk : Walk squarePlaquetteGraph 0 0 :=
  Walk.fwd ⟨0, by decide⟩
    (Walk.fwd ⟨1, by decide⟩
      (Walk.fwd ⟨2, by decide⟩
        (Walk.fwd ⟨3, by decide⟩ (Walk.nil 0))))

theorem walkBij_squareCommutatorFrame {X : Type} (K L : Bij X X) :
    walkBij (squareCommutatorFrame K L) squareLoopWalk = commutatorBij K L := by
  apply bij_ext
  intro x
  rfl

theorem shadowCochain_squareCommutatorFrame_h1_zero {X : Type}
    (K L : Bij X X) (S : AbelianIntShadow X) :
    classOf squarePlaquetteGraph (shadowCochain (squareCommutatorFrame K L) S) =
      zeroClass squarePlaquetteGraph := by
  have heq : shadowCochain (squareCommutatorFrame K L) S =
      commutatorPlaquetteTally (S.eval K) (S.eval L) := by
    funext e
    match e with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => exact abelianShadow_symm S K
    | ⟨3, _⟩ => exact abelianShadow_symm S L
    | ⟨q + 4, hlt⟩ => exact False.elim (by omega)
  rw [heq]
  exact commutator_plaquette_h1_zero (S.eval K) (S.eval L)

/-! ## 4. Two-generator bouquet commutator walk and `Fin 5` ruler-transport commutators -/

/-- One-vertex, two-link bouquet graph (`n = 1, m = 2`, `H1Class` cycle rank `2`). -/
def twoGenBouquetGraph : Graph 1 2 where
  src _ := 0
  tgt _ := 0
  w _ := 0

/-- Frame connection on `twoGenBouquetGraph` assigning `K` to link `0` and `L` to link `1`. -/
def twoGenBouquetFrame {X : Type} (K L : Bij X X) : FrameGraph 1 2 X where
  graph := twoGenBouquetGraph
  stepBij
    | ⟨0, _⟩ => K
    | ⟨1, _⟩ => L

/-- Signed commutator walk `+e0, +e1, -e0, -e1` on `twoGenBouquetGraph`. -/
def bouquetCommutatorWalk : Walk twoGenBouquetGraph 0 0 :=
  Walk.fwd ⟨0, by decide⟩
    (Walk.fwd ⟨1, by decide⟩
      (Walk.bwd ⟨0, by decide⟩
        (Walk.bwd ⟨1, by decide⟩ (Walk.nil 0))))

/-- On the genuine two-generator bouquet `twoGenBouquetGraph`, `bouquetCommutatorWalk` transports
by `commutatorBij K L` while EVERY integer 1-cochain `w : Cochain1 2` tallies `0` around it. -/
theorem bouquet_commutator_walkBij_and_tally_zero {X : Type}
    (K L : Bij X X) (w : Cochain1 2) :
    walkBij (twoGenBouquetFrame K L) bouquetCommutatorWalk = commutatorBij K L ∧
    tallyWith w bouquetCommutatorWalk = 0 := by
  refine ⟨bij_ext fun _ => rfl, ?_⟩
  simp only [bouquetCommutatorWalk, tallyWith]
  omega

/-- Transposition `[1, 0, 2, 3, 4]` is NOT affine on `Z/5`, whereas `[1, 0, 4, 3, 2]` (`4 x + 1 mod 5`) IS affine. -/
def swap01Perm : List Nat := [1, 0, 2, 3, 4]
def affineFlip01Perm : List Nat := [1, 0, 4, 3, 2]

theorem swap01Perm_not_affine : isAffine 5 swap01Perm = false := by decide
theorem affineFlip01Perm_isAffine : isAffine 5 affineFlip01Perm = true := by decide

/-- Transposition `0 ↔ 1` on `Fin 5`. -/
def swap01Fun : Fin 5 → Fin 5
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩

def swap01Bij : Bij (Fin 5) (Fin 5) where
  fwd := swap01Fun
  bwd := swap01Fun
  fwd_bwd := by decide
  bwd_fwd := by decide

/-- Affine reflection `x ↦ (1 - x) mod 5` (`[1, 0, 4, 3, 2]`) on `Fin 5`. -/
def affineFlip01Fun : Fin 5 → Fin 5
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨4, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨2, by decide⟩

def affineFlip01Bij : Bij (Fin 5) (Fin 5) where
  fwd := affineFlip01Fun
  bwd := affineFlip01Fun
  fwd_bwd := by decide
  bwd_fwd := by decide

/-- Bijection form of `RulerTransport.z5Witness = [0, 2, 1, 3, 4]` on `Fin 5`. -/
def z5WitnessFun : Fin 5 → Fin 5
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩

def z5WitnessBij : Bij (Fin 5) (Fin 5) where
  fwd := z5WitnessFun
  bwd := z5WitnessFun
  fwd_bwd := by decide
  bwd_fwd := by decide

theorem z5WitnessBij_matches_table (i : Fin 5) :
    (z5WitnessBij.fwd i).val = z5Witness.getD i.val 0 := by
  revert i
  decide

/-- Witness (a): `commutatorBij swap01Bij z5WitnessBij` is the nontrivial even 3-cycle `(0 1 2)`
on `Fin 5`, while its `squareCommutatorFrame` holonomy has zero `Int` shadow, zero `Z/2` shadow,
and `zeroClass` in `H1Class squarePlaquetteGraph` (and likewise for `affineFlip01Bij`). -/
theorem z5_commutator_nontrivial_invisible :
    (commutatorBij swap01Bij z5WitnessBij).fwd ⟨0, by decide⟩ = ⟨1, by decide⟩ ∧
    (commutatorBij swap01Bij z5WitnessBij).fwd ⟨1, by decide⟩ = ⟨2, by decide⟩ ∧
    (commutatorBij swap01Bij z5WitnessBij).fwd ⟨2, by decide⟩ = ⟨0, by decide⟩ ∧
    commutatorBij swap01Bij z5WitnessBij ≠ Bij.rfl' (Fin 5) ∧
    commutatorBij affineFlip01Bij z5WitnessBij ≠ Bij.rfl' (Fin 5) ∧
    (∀ S : AbelianIntShadow (Fin 5),
      S.eval (commutatorBij swap01Bij z5WitnessBij) = 0 ∧
      classOf squarePlaquetteGraph
        (shadowCochain (squareCommutatorFrame swap01Bij z5WitnessBij) S) =
        zeroClass squarePlaquetteGraph) ∧
    (∀ S2 : AbelianMod2Shadow (Fin 5),
      S2.eval (commutatorBij swap01Bij z5WitnessBij) = false) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro heq
    have h0 := congrArg (fun b => b.fwd ⟨0, by decide⟩) heq
    exact absurd h0 (by decide)
  · intro heq
    have h0 := congrArg (fun b => b.fwd ⟨0, by decide⟩) heq
    exact absurd h0 (by decide)
  · intro S
    exact ⟨abelianShadow_vanishes_on_commutator S swap01Bij z5WitnessBij,
      shadowCochain_squareCommutatorFrame_h1_zero swap01Bij z5WitnessBij S⟩
  · intro S2
    exact abelianShadowMod2_vanishes_on_commutator S2 swap01Bij z5WitnessBij

/-! ## 5. Witness (b): `V4` 4D box-frame `foldTurn4` commutator plaquette -/

/-- `foldTurn4 e4_0 e4_1` as an explicit bijection on `V4 = Int^4`. -/
def fold01Bij : Bij V4 V4 where
  fwd := foldTurn4 e4_0 e4_1
  bwd := foldTurn4 e4_1 e4_0
  fwd_bwd v := foldTurn4_reverse_cancel_orthonormal (by decide) (by decide) (by decide) v
  bwd_fwd v := foldTurn4_reverse_cancel_orthonormal (by decide) (by decide) (by decide) v

/-- `foldTurn4 e4_0 e4_2` as an explicit bijection on `V4 = Int^4`. -/
def fold02Bij : Bij V4 V4 where
  fwd := foldTurn4 e4_0 e4_2
  bwd := foldTurn4 e4_2 e4_0
  fwd_bwd v := foldTurn4_reverse_cancel_orthonormal (by decide) (by decide) (by decide) v
  bwd_fwd v := foldTurn4_reverse_cancel_orthonormal (by decide) (by decide) (by decide) v

/-- Witness (b): intersecting 4D box-frame hinges `fold01Bij` and `fold02Bij` have nontrivial
commutator holonomy (`e4_1 ↦ -e4_0 ≠ e4_1`), while every abelian `Int` and `Z/2` shadow vanishes
and its `squareCommutatorFrame` shadow cochain represents `zeroClass`. -/
theorem fold4_commutator_nontrivial_invisible :
    (commutatorBij fold01Bij fold02Bij).fwd e4_1 = v4Neg e4_0 ∧
    commutatorBij fold01Bij fold02Bij ≠ Bij.rfl' V4 ∧
    (∀ S : AbelianIntShadow V4,
      S.eval (commutatorBij fold01Bij fold02Bij) = 0 ∧
      classOf squarePlaquetteGraph
        (shadowCochain (squareCommutatorFrame fold01Bij fold02Bij) S) =
        zeroClass squarePlaquetteGraph) ∧
    (∀ S2 : AbelianMod2Shadow V4,
      S2.eval (commutatorBij fold01Bij fold02Bij) = false) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro heq
    have h1 := congrArg (fun b => b.fwd e4_1) heq
    exact absurd h1 (by decide)
  · intro S
    exact ⟨abelianShadow_vanishes_on_commutator S fold01Bij fold02Bij,
      shadowCochain_squareCommutatorFrame_h1_zero fold01Bij fold02Bij S⟩
  · intro S2
    exact abelianShadowMod2_vanishes_on_commutator S2 fold01Bij fold02Bij

/-! ## 6. `OWE-10707` necessity: independent `(σ_src, σ_tgt)` relabelling erases `z5Witness` -/

/-- Periodic integer lift of `z5Witness = [0, 2, 1, 3, 4]` swapping residues `1` and `2` mod `5`. -/
def z5PermInt (u : Int) : Int :=
  if u % 5 = 1 then u + 1
  else if u % 5 = 2 then u - 1
  else u

theorem z5PermInt_involutive (u : Int) : z5PermInt (z5PermInt u) = u := by
  unfold z5PermInt
  by_cases h1 : u % 5 = 1
  · rw [if_pos h1]
    have h1not : ¬ ((u + 1) % 5 = 1) := by omega
    have h2 : (u + 1) % 5 = 2 := by omega
    rw [if_neg h1not, if_pos h2]
    omega
  · rw [if_neg h1]
    by_cases h2 : u % 5 = 2
    · rw [if_pos h2]
      have h1' : (u - 1) % 5 = 1 := by omega
      rw [if_pos h1']
      omega
    · rw [if_neg h2, if_neg h1, if_neg h2]

theorem z5PermInt_matches_witness (i : Fin 5) :
    (z5PermInt (i.val : Int)).toNat = z5Witness.getD i.val 0 := by
  revert i
  decide

/-- Non-affine `z5Witness` bilinear step cost `k * x * z5PermInt u`. -/
def z5WitnessCost (k x u : Int) : Int :=
  k * x * z5PermInt u

/-- Standard identity-transport bilinear step cost `k * x * u`. -/
def identityRulerCost (k x u : Int) : Int :=
  k * x * u

/-- Relaxing `OWE-10707`'s shared relabelling `c (σ x) (σ u)` to independent endpoint relabellings
`(σ_src := id, σ_tgt := z5PermInt)` reduces `z5WitnessCost` and its `plaq` loop readout back to
`identityRulerCost`, whereas `z5_witness_not_affine` forbids affine reduction on `Z/5` under
shared-end relabelling. -/
theorem independent_end_relabel_trivializes_z5Witness (k x y u v : Int) :
    isAffine 5 z5Witness = false ∧
    z5WitnessCost k x (z5PermInt u) = identityRulerCost k x u ∧
    plaq (fun a b => z5WitnessCost k a (z5PermInt b)) x y u v =
      plaq (identityRulerCost k) x y u v := by
  refine ⟨z5_witness_not_affine, ?_, ?_⟩
  · unfold z5WitnessCost identityRulerCost
    rw [z5PermInt_involutive]
  · have hfun : (fun a b => z5WitnessCost k a (z5PermInt b)) = identityRulerCost k := by
      funext a b
      unfold z5WitnessCost identityRulerCost
      rw [z5PermInt_involutive]
    rw [hfun]

private theorem cancel_mod5_left {k d : Int} (hk : k % 5 ≠ 0) (hkd : (k * d) % 5 = 0) :
    d % 5 = 0 := by
  have hk_ge : 0 ≤ k % 5 := Int.emod_nonneg k (by decide)
  have hk_lt : k % 5 < 5 := Int.emod_lt_of_pos k (by decide)
  have h1 : k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
  have hmul : ((k % 5) * (d % 5)) % 5 = 0 := by
    rw [← Int.mul_emod, hkd]
  have hd_ge : 0 ≤ d % 5 := Int.emod_nonneg d (by decide)
  have hd_lt : d % 5 < 5 := Int.emod_lt_of_pos d (by decide)
  rcases h1 with hr | hr | hr | hr <;> (rw [hr] at hmul; omega)

private def z5PlaqResidual (s0 s1 s2 s3 s4 : Fin 5) : Bool :=
  let sig : Fin 5 → Fin 5
    | ⟨0, _⟩ => s0
    | ⟨1, _⟩ => s1
    | ⟨2, _⟩ => s2
    | ⟨3, _⟩ => s3
    | ⟨4, _⟩ => s4
  let d1 : Int := (((sig 1).val : Int) - ((sig 0).val : Int)) *
    (((z5WitnessBij.fwd (sig 1)).val : Int) - ((z5WitnessBij.fwd (sig 0)).val : Int))
  decide (d1 % 5 ≠ 0) &&
    finAll 5 (fun x =>
      finAll 5 (fun u =>
        decide (((((sig x).val : Int) - ((sig 0).val : Int)) *
          (((z5WitnessBij.fwd (sig u)).val : Int) - ((z5WitnessBij.fwd (sig 0)).val : Int)) -
          (x.val : Int) * (u.val : Int) * d1) % 5 = 0)))

private theorem z5PlaqResidual_all_false :
    ∀ s0 s1 s2 s3 s4 : Fin 5, z5PlaqResidual s0 s1 s2 s3 s4 = false := by
  decide

/-- Converse shared-end obstruction (`OWE-10707` necessity): NO single site relabelling
`σ : Fin 5 → Fin 5` combined with arbitrary onsite terms `f, h : Fin 5 → Int` and constant `e : Int`
can make `k * (σ x) * z5Witness(σ u) + f x + h u + e` agree mod `5` with `q * x * u` for nonzero
`q` mod `5`. -/
theorem shared_end_relabel_cannot_trivialize_z5Witness
    (σ : Fin 5 → Fin 5) (f h : Fin 5 → Int) (e k q : Int)
    (hq : q % 5 ≠ 0) :
    ¬ (∀ x u : Fin 5,
        ((k * ((σ x).val : Int) * ((z5WitnessBij.fwd (σ u)).val : Int) + f x + h u + e) -
          (q * (x.val : Int) * (u.val : Int))) % 5 = 0) := by
  intro hall
  let cW (x u : Fin 5) : Int :=
    k * ((σ x).val : Int) * ((z5WitnessBij.fwd (σ u)).val : Int) + f x + h u + e
  let cQ (x u : Fin 5) : Int := q * (x.val : Int) * (u.val : Int)
  have hplaq : ∀ x u : Fin 5,
      (k * (((σ x).val : Int) - ((σ 0).val : Int)) *
        (((z5WitnessBij.fwd (σ u)).val : Int) - ((z5WitnessBij.fwd (σ 0)).val : Int)) -
        q * (x.val : Int) * (u.val : Int)) % 5 = 0 := by
    intro x u
    have h00 := hall 0 0
    have hx0 := hall x 0
    have h0u := hall 0 u
    have hxu := hall x u
    have hid :
        (k * (((σ x).val : Int) - ((σ 0).val : Int)) *
          (((z5WitnessBij.fwd (σ u)).val : Int) - ((z5WitnessBij.fwd (σ 0)).val : Int)) -
          q * (x.val : Int) * (u.val : Int)) =
        ((cW x u - cQ x u) - (cW x 0 - cQ x 0) - (cW 0 u - cQ 0 u) + (cW 0 0 - cQ 0 0)) := by
      dsimp only [cW, cQ]
      have h0v : ((0 : Fin 5).val : Int) = 0 := rfl
      rw [h0v]
      simp only [Int.mul_sub, Int.sub_mul, Int.mul_zero, Int.zero_mul]
      omega
    rw [hid]
    have hd1 := Int.dvd_of_emod_eq_zero hxu
    have hd2 := Int.dvd_of_emod_eq_zero hx0
    have hd3 := Int.dvd_of_emod_eq_zero h0u
    have hd4 := Int.dvd_of_emod_eq_zero h00
    exact Int.emod_eq_zero_of_dvd
      (Int.dvd_add (Int.dvd_sub (Int.dvd_sub hd1 hd2) hd3) hd4)
  let d1 : Int := (((σ 1).val : Int) - ((σ 0).val : Int)) *
    (((z5WitnessBij.fwd (σ 1)).val : Int) - ((z5WitnessBij.fwd (σ 0)).val : Int))
  have h11 := hplaq 1 1
  have h1v : ((1 : Fin 5).val : Int) = 1 := rfl
  rw [h1v, Int.mul_one, Int.mul_one] at h11
  have hk_nz : k % 5 ≠ 0 := by
    intro hk0
    have hd_k : (5 : Int) ∣ k := Int.dvd_of_emod_eq_zero hk0
    have hd_kd : (5 : Int) ∣ (k * (((σ 1).val : Int) - ((σ 0).val : Int)) *
        (((z5WitnessBij.fwd (σ 1)).val : Int) - ((z5WitnessBij.fwd (σ 0)).val : Int))) :=
      Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left hd_k)
    have hd_sub := Int.dvd_of_emod_eq_zero h11
    have hq_eq : q = k * (((σ 1).val : Int) - ((σ 0).val : Int)) *
        (((z5WitnessBij.fwd (σ 1)).val : Int) - ((z5WitnessBij.fwd (σ 0)).val : Int)) -
        (k * (((σ 1).val : Int) - ((σ 0).val : Int)) *
        (((z5WitnessBij.fwd (σ 1)).val : Int) - ((z5WitnessBij.fwd (σ 0)).val : Int)) - q) := by omega
    rw [hq_eq] at hq
    exact hq (Int.emod_eq_zero_of_dvd (Int.dvd_sub hd_kd hd_sub))
  have hd1_nz : d1 % 5 ≠ 0 := by
    intro hd0
    have hd_d1 : (5 : Int) ∣ d1 := Int.dvd_of_emod_eq_zero hd0
    have hd_kd : (5 : Int) ∣ k * d1 := Int.dvd_mul_of_dvd_right hd_d1
    have hassoc : k * (((σ 1).val : Int) - ((σ 0).val : Int)) *
        (((z5WitnessBij.fwd (σ 1)).val : Int) - ((z5WitnessBij.fwd (σ 0)).val : Int)) = k * d1 := by
      dsimp only [d1]; rw [Int.mul_assoc]
    rw [hassoc] at h11
    have hd_sub := Int.dvd_of_emod_eq_zero h11
    have hq_eq : q = k * d1 - (k * d1 - q) := by omega
    rw [hq_eq] at hq
    exact hq (Int.emod_eq_zero_of_dvd (Int.dvd_sub hd_kd hd_sub))
  have hd_grid : ∀ x u : Fin 5,
      ((((σ x).val : Int) - ((σ 0).val : Int)) *
        (((z5WitnessBij.fwd (σ u)).val : Int) - ((z5WitnessBij.fwd (σ 0)).val : Int)) -
        (x.val : Int) * (u.val : Int) * d1) % 5 = 0 := by
    intro x u
    apply cancel_mod5_left hk_nz
    have hxu := hplaq x u
    have hid : k * ((((σ x).val : Int) - ((σ 0).val : Int)) *
        (((z5WitnessBij.fwd (σ u)).val : Int) - ((z5WitnessBij.fwd (σ 0)).val : Int)) -
        (x.val : Int) * (u.val : Int) * d1) =
        (k * (((σ x).val : Int) - ((σ 0).val : Int)) *
          (((z5WitnessBij.fwd (σ u)).val : Int) - ((z5WitnessBij.fwd (σ 0)).val : Int)) -
          q * (x.val : Int) * (u.val : Int)) -
        ((x.val : Int) * (u.val : Int)) *
          (k * (((σ 1).val : Int) - ((σ 0).val : Int)) *
            (((z5WitnessBij.fwd (σ 1)).val : Int) - ((z5WitnessBij.fwd (σ 0)).val : Int)) - q) := by
      dsimp only [d1]
      simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      omega
    rw [hid]
    exact Int.emod_eq_zero_of_dvd
      (Int.dvd_sub (Int.dvd_of_emod_eq_zero hxu)
        (Int.dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero h11)))
  have hsig_eq : ∀ w : Fin 5,
      (match w with
        | ⟨0, _⟩ => σ 0
        | ⟨1, _⟩ => σ 1
        | ⟨2, _⟩ => σ 2
        | ⟨3, _⟩ => σ 3
        | ⟨4, _⟩ => σ 4) = σ w := by
    intro w
    match w with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ => rfl
    | ⟨r + 5, hlt⟩ => exact False.elim (by omega)
  have htrue : z5PlaqResidual (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) = true := by
    unfold z5PlaqResidual
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hd1_nz, (finAll_eq_true_iff _).mpr fun x => (finAll_eq_true_iff _).mpr fun u => ?_⟩
    simp only [decide_eq_true_eq, hsig_eq]
    exact hd_grid x u
  rw [z5PlaqResidual_all_false] at htrue
  exact Bool.noConfusion htrue

#print axioms bij_ext
#print axioms bij_trans_assoc
#print axioms bij_rfl_trans
#print axioms bij_trans_rfl
#print axioms bij_trans_symm
#print axioms bij_symm_trans
#print axioms bij_symm_symm
#print axioms bij_symm_trans_rev
#print axioms walkBij_append
#print axioms walkBij_reverse
#print axioms walkBij_gauge_covariant
#print axioms walkBij_closed_loop_conjugacy
#print axioms flat_walkBij_potential
#print axioms flat_iff_closed_loops_id
#print axioms abelianShadow_rfl
#print axioms abelianShadow_symm
#print axioms abelianShadow_vanishes_on_commutator
#print axioms abelianShadowMod2_rfl
#print axioms abelianShadowMod2_symm
#print axioms abelianShadowMod2_vanishes_on_commutator
#print axioms tallyWith_shadowCochain
#print axioms commutator_plaquette_h1_zero
#print axioms walkBij_squareCommutatorFrame
#print axioms shadowCochain_squareCommutatorFrame_h1_zero
#print axioms bouquet_commutator_walkBij_and_tally_zero
#print axioms swap01Perm_not_affine
#print axioms affineFlip01Perm_isAffine
#print axioms z5WitnessBij_matches_table
#print axioms z5_commutator_nontrivial_invisible
#print axioms fold4_commutator_nontrivial_invisible
#print axioms z5PermInt_involutive
#print axioms z5PermInt_matches_witness
#print axioms independent_end_relabel_trivializes_z5Witness
#print axioms shared_end_relabel_cannot_trivialize_z5Witness

end WitnessedDifference.NonabelianCurvatureShadow
