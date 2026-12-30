import Gln.Reciprocity.FontaineMazur.LinearSystem.Perfect.IndependentFamily
import Gln.Reciprocity.FontaineMazur.LinearSystem.Perfect.Saturation

noncomputable section

open Filter Topology MetricLattice ValuedModule

namespace FontaineMazurTheory.System

variable {Λ : DepthSpace} {ι κ : Type} [Fintype ι] [Fintype κ] {M : System Λ} {𝒲 : M.SubspaceFamily}

structure Saturated (M : System Λ) (𝒲 : M.SubspaceFamily) : Prop where
  neutral : M.IsNeutral
  complete : M.IsComplete
  independent : ∀ {ι : Type} [Fintype ι] {X}, X ∈ 𝒲 ι → M.Independent X
  exists_mem : ∀ {O : Over M 𝒲}, O.Good → ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {A} {B : ℕ → M.Sub κ} {Z : O.N.Sub κ},
    A ∈ 𝒲 ι → (∀ n, B n ∈ 𝒲 κ) → O.N.Independent Z → ∃ Z₀ ∈ 𝒲 κ,
      O.N.Passes M (O.φ A) Z A Z₀ ∧ O.N.Passes M Z (O.φ A) Z₀ A ∧
      (∀ n, O.N.Passes M (O.φ (B n)) Z (B n) Z₀) ∧ ∀ n, O.N.Passes M Z (O.φ (B n)) Z₀ (B n)

structure AnyAtom (Λ : DepthSpace) where
  {ι κ : Type}
  [left : Fintype ι]
  [right : Fintype κ]
  atom : Atom Λ ι κ

attribute [local instance] AnyAtom.left AnyAtom.right

theorem exists_tuple (X : M.Sub κ) : ∃ x : ∀ (ι : Type) [Fintype ι], M.Sub ι, x κ = X := by
  classical
  exact ⟨fun ι i => Function.update (β := fun a : Σ ι : Type, Fintype ι => letI := a.2; M.Sub a.1)
    (fun a => letI := a.2; ⊥) ⟨κ, ‹_›⟩ X ⟨ι, i⟩, Function.update_self ..⟩

theorem exists_good_limit {J : Type 1} (U : Ultrafilter J) (M : J → System Λ) (h : ∀ j, (M j).IsNeutral) :
    ∃ N : System Λ, N.IsNeutral ∧ N.IsComplete ∧ Nonempty (Limit U M N) :=
  exists_limit U M (tendsto_const_nhds.congr fun j => (h j).symm)

theorem exists_saturated (dims : M.DimsMultiply) (neutral : M.IsNeutral) :
    ∃ (O : Over M fun _ _ => .univ) (𝒲 : O.N.SubspaceFamily), O.N.Saturated 𝒲 ∧
      ∀ {ι : Type} [Fintype ι] (X : M.Sub ι), O.φ X ∈ 𝒲 ι := by
  obtain ⟨O, good⟩ : ∃ O : Over M fun _ _ => .univ, O.Good := by
    obtain ⟨N, neutral, complete, ⟨L⟩⟩ := exists_good_limit (pure PUnit.unit) (fun _ => M) fun _ => neutral
    exact ⟨.limit (fun _ => ⟨M, id, fun _ => dims _, fun _ _ _ => id⟩) L, neutral, complete⟩
  obtain ⟨⟨N, neutral, complete⟩, W, j, mem, keeps, full⟩ := exists_saturated_set
    (Str := {M : System Λ // M.IsNeutral ∧ M.IsComplete}) (El := fun M => ∀ (ι : Type) [Fintype ι], M.1.Sub ι)
    (fun M (r : AnyAtom Λ) x y => M.1.Independent (x r.ι) ∧ M.1.Independent (y r.κ) ∧ M.1.Holds (x r.ι) (y r.κ) r.atom)
    (fun U M => by
      obtain ⟨N, neutral, complete, ⟨L⟩⟩ := exists_good_limit U (fun j => (M j).1) fun j => (M j).2.1
      refine ⟨⟨N, neutral, complete⟩, fun x ι _ => L.lim fun j => x j ι, fun r x y h => ?_⟩
      simp only [eventually_and] at h
      exact ⟨L.independent h.1, L.independent h.2.1, L.holds h.2.2⟩)
    ⟨O.N, good.1, good.2⟩ fun _ _ => ⊥
  choose x hx using fun (ι : Type) [Fintype ι] (X : M.Sub ι) => exists_tuple (O.φ X)
  have old {ι κ : Type} [Fintype ι] [Fintype κ] (X : M.Sub ι) (Y : M.Sub κ) (a) (h : M.Holds X Y a) :=
    keeps ⟨a⟩ (x ι X) (x κ Y) (by
      simp only [hx]; exact ⟨O.independent trivial, O.independent trivial, O.passes trivial trivial a h⟩)
  refine ⟨⟨N, fun {ι} _ X => j (x ι X) ι, fun {_ _ X} _ => (old X X (.dim _) rfl).1, fun _ _ a h => (old _ _ a h).2.2⟩,
    fun ι _ => {X | N.Independent X ∧ ∃ x ∈ W, x ι = X}, ⟨neutral, complete, And.left, ?_⟩,
    fun X => ⟨(old X X (.dim _) rfl).1, _, mem _, rfl⟩⟩
  intro P good ι κ _ _ A B Z hA hB hZ
  have iA := P.independent hA
  have iB (n) := P.independent (hB n)
  obtain ⟨_, a, ha, rfl⟩ := hA
  choose _ b hb eq using hB
  obtain rfl : (fun n => b n κ) = B := funext eq
  obtain ⟨z, rfl⟩ := exists_tuple Z
  obtain ⟨z₀, hz, H⟩ := full ⟨P.N, good.1, good.2⟩ (fun x ι _ => P.φ (x ι))
    (fun r x hx y hy h => ⟨P.independent ⟨h.1, x, hx, rfl⟩, P.independent ⟨h.2.1, y, hy, rfl⟩,
      P.passes ⟨h.1, x, hx, rfl⟩ ⟨h.2.1, y, hy, rfl⟩ _ h.2.2⟩)
    (fun n => n.casesOn a b) (fun n => n.casesOn ha hb) z
  exact ⟨z₀ κ, ⟨(H (.mk (ι := κ) (κ := κ) (.dim (val (z κ)))) none none ⟨hZ, hZ, rfl⟩).1, z₀, hz, rfl⟩,
    fun r h => (H ⟨r⟩ (some 0) none ⟨iA, hZ, h⟩).2.2, fun r h => (H ⟨r⟩ none (some 0) ⟨hZ, iA, h⟩).2.2,
    fun n r h => (H ⟨r⟩ (some (n + 1)) none ⟨iB n, hZ, h⟩).2.2, fun n r h => (H ⟨r⟩ none (some (n + 1)) ⟨hZ, iB n, h⟩).2.2⟩

namespace Saturated

open Over

variable (h : M.Saturated 𝒲) {A : M.Sub ι} {B S' S : M.Sub κ} {γ : κ → Λ} {t c : ℝ}
include h

abbrev self : Over M 𝒲 := ⟨M, fun X => X, h.independent, fun _ _ _ => id⟩

theorem good : h.self.Good := ⟨h.neutral, h.complete⟩

theorem reflect {O : Over M 𝒲} (good : O.Good) (hA : A ∈ 𝒲 ι) (hB : B ∈ 𝒲 κ) :
    O.N.Passes M (O.φ A) (O.φ B) A B := by
  obtain ⟨Z, _, p, _, q, r⟩ := h.exists_mem good hA (fun _ => hB) (O.independent hB)
  rwa [le_antisymm ((r 0).le le_rfl) ((q 0).le le_rfl)] at p

theorem operations_mem (hA : A ∈ 𝒲 ι) (t : Matrix κ ι ℚ) (hB : B ∈ 𝒲 κ) :
    A.mapSup t B ∈ 𝒲 κ ∧ A.infComap t B ∈ 𝒲 ι := by
  obtain ⟨O, good, hP, hQ⟩ := exists_independent _ h.good hA t hB
  obtain ⟨hP, hQ, _⟩ := h.reflect good hA hB (.pair t _) ⟨hP, hQ, rfl⟩
  constructor
  · obtain ⟨Z, hZ, p, _, q, _⟩ := h.exists_mem h.good hA (fun _ => hB) hP
    rwa [eq_of_le_of_val_le (Sub.mapSup_le_iff.2 ⟨p.mem_hom (Sub.mem_hom_mapSup _ _ _),
      (q 0).le (Sub.right_le_mapSup _ _ _)⟩) p.val_eq.le]
  · obtain ⟨Z, hZ, v, p, _, q⟩ := h.exists_mem h.good hB (fun _ => hA) hQ
    rwa [← eq_of_le_of_val_le (Sub.le_infComap_iff.2 ⟨(q 0).le (Sub.infComap_le_left _ _ _),
      p.mem_hom (Sub.mem_hom_infComap _ _ _)⟩) v.val_eq.ge]

theorem act_mem (hA : A ∈ 𝒲 ι) (m) : (M.act m).app A ∈ 𝒲 ι := by
  classical
  obtain ⟨Z, hZ, p, _⟩ := h.exists_mem h.good hA (fun _ => hA) ((h.independent hA).act m)
  rwa [eq_of_le_of_val_le (Sub.one_mem_hom_iff_le.1 (p (.hom m 1) (Sub.one_mem_hom_iff_le.2 le_rfl))) p.val_eq.le]

theorem isClosed (ι : Type) [Fintype ι] : IsClosed (𝒲 ι) := by
  classical
  refine IsSeqClosed.isClosed fun u X hu lim => ?_
  have ind {v : ℕ → M.Sub ι} {Y} (l : Tendsto v atTop (𝓝 Y)) (hv : ∀ n, v n ∈ 𝒲 ι) : M.Independent Y :=
    isClosed_independent.mem_of_tendsto l (.of_forall fun n => h.independent (hv n))
  have ops (m n) := h.operations_mem (hu m) 1 (hu n)
  simp only [Sub.mapSup_one, Sub.infComap_one] at ops
  obtain ⟨Z, hZ, v, _, p, _⟩ := h.exists_mem h.good (hu 0) hu (ind lim hu)
  have eq (n) : val (u n ⊔ Z) = val (u n ⊔ X) := by
    have := p n (.pair 1 (val (u n ⊔ X)))
    simp only [Holds, Sub.mapSup_one, Sub.infComap_one, and_true] at this
    exact (this ⟨ind (tendsto_const_nhds.sup_nhds lim) fun k => (ops n k).1,
      ind (tendsto_const_nhds.inf_nhds lim) fun k => (ops n k).2⟩).2.2
  have : val (X ⊔ Z) = val (X ⊔ X) :=
    (isClosed_eq (f := fun Y => val (Y ⊔ Z)) (g := fun Y => val (Y ⊔ X)) (by fun_prop) (by fun_prop)).mem_of_tendsto lim (.of_forall eq)
  rwa [← eq_of_le_of_val_le (sup_eq_left.1 (eq_of_le_of_val_le le_sup_left (by simpa using this.le)).symm) v.val_eq.ge]

theorem realise (hS' : S' ∈ 𝒲 κ) (hS : S ∈ 𝒲 κ) (opt : IsOptimum (𝒲 := 𝒲) (Reaches γ S' S t) c) {O : Over M 𝒲}
    (good : O.Good) {Z} (fin : O.N.FinDeg Z) (ind : O.N.Independent Z) (ge : O.φ S' ≤ Z) (le : Z ≤ O.φ S)
    (has : c ≤ O.N.deg γ Z - t * val Z) :
    ∃ Z₀ ∈ 𝒲 κ, M.FinDeg Z₀ ∧ S' ≤ Z₀ ∧ Z₀ ≤ S ∧ c ≤ M.deg γ Z₀ - t * val Z₀ := by
  have mul := ((opt.pieceBound O).mono has).degMultiplies good.complete good.neutral fin ind ge le
  obtain ⟨Z₀, hZ, p, _, _, q⟩ := h.exists_mem good hS' (fun _ => hS) ind
  have bound : M.Bound .. := p (.bound ..) (mul.bound mul fin ind)
  exact ⟨Z₀, hZ, bound.finDeg, p.le ge, (q 0).le le, by rw [p.val_eq]; linarith [(bound.le_deg h.neutral).1]⟩

theorem degMultiplies (γ : κ → Λ) (hS : S ∈ 𝒲 κ) (fin : M.FinDeg S) : M.DegMultiplies γ S := by
  obtain ⟨c, opt⟩ := exists_isOptimum_reaches (γ := γ) (t := 0) h.good ⟨S, fin, le_rfl, le_rfl, le_rfl⟩
  obtain ⟨O, good, Z, fin', ge, le, has⟩ := opt.attained
  obtain ⟨Z₀, _, _, ge, le, has⟩ := h.realise hS hS opt good fin' (le_antisymm ge le ▸ O.independent hS) ge le has
  obtain rfl := le_antisymm ge le
  exact ((opt.pieceBound h.self).mono has).degMultiplies h.complete h.neutral fin (h.independent hS) le_rfl le_rfl

theorem finDeg (O : Over M 𝒲) (hS : S ∈ 𝒲 κ) (fin : M.FinDeg S) : O.N.FinDeg (O.φ S) :=
  have mul := h.degMultiplies 0 hS fin
  Bound.finDeg (O.passes hS hS (.bound ..) (mul.bound mul fin (h.independent hS)))

theorem exists_unstable (hS' : S' ∈ 𝒲 κ) (hS : S ∈ 𝒲 κ) (fin' : M.FinDeg S') (fin : M.FinDeg S) {k : ℝ → ℝ}
    (opt : ∀ t, IsOptimum (𝒲 := 𝒲) (Reaches γ S' S t) (k t)) (diff : DifferentiableAt ℝ k t) :
    ∃ Z ∈ 𝒲 κ, M.FinDeg Z ∧ S' ≤ Z ∧ Z ≤ S ∧ k t ≤ M.deg γ Z - t * val Z := by
  obtain ⟨O, good, Z, hZ, ge, le, has⟩ := (opt t).attained
  have below (s) : O.N.deg γ Z - s * val Z ≤ k s := (opt s).le good ⟨Z, hZ, ge, le, le_rfl⟩
  have most : O.N.MostUnstable γ (O.φ S') (O.φ S) Z t fun s => k s - (O.N.deg γ Z - s * val Z) := by
    refine ⟨good.complete, good.neutral, hZ, ge, le, by linarith [below t], ?_, fun s => ((opt s).pieceBound O).mono (by simp)⟩
    have min : IsLocalMin (fun s => k s - (O.N.deg γ Z - s * val Z)) t := .of_forall fun s => by
      dsimp only; linarith [below s]
    exact min.deriv_eq_zero ▸ DifferentiableAt.hasDerivAt (by fun_prop)
  exact h.realise hS' hS (opt t) (O := O.restrict most.commutant fun hX fin => ⟨fin, (O.independent hX).overlap_eq hZ⟩)
    ⟨good.neutral, good.complete.restrict_of_isClosed _ (fun _ _ => {T | O.N.overlap Z T = 0})
      (fun _ _ => isClosed_eq continuous_overlap continuous_const) fun _ => Iff.rfl⟩ (Z := Z)
    ⟨hZ, most.overlap_self (h.finDeg O hS' fin') (h.finDeg O hS fin) (O.independent hS') (O.independent hS)⟩
    (fun _ _ _ hT => sub_eq_zero.1 hT.2) ge le has

theorem pieceBound (O : Over M 𝒲) (hS' : S' ∈ 𝒲 κ) (hS : S ∈ 𝒲 κ) (fin' : M.FinDeg S') (fin : M.FinDeg S) (le : S' ≤ S)
    (bound : ∀ U, M.FinDeg U ∧ U ∈ 𝒲 κ → S' ≤ U → U ≤ S → M.deg γ U - t * val U ≤ c) :
    O.N.PieceBound γ (O.φ S') (O.φ S) t c := by
  choose k opt using fun t => exists_isOptimum_reaches (γ := γ) (t := t) (S' := S') h.good ⟨S, fin, le, le_rfl, le_rfl⟩
  have anti : Antitone k := fun s t le => by
    obtain ⟨O, good, Z, hZ, h₁, h₂, has⟩ := (opt t).attained
    exact (opt s).le good ⟨Z, hZ, h₁, h₂, by linarith [mul_le_mul_of_nonneg_right le (CompleteMetricLattice.val_nonneg Z)]⟩
  refine ((opt t).pieceBound O).mono (le_of_forall_pos_le_add fun η hη => ?_)
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt hη (Fintype.card κ : ℝ)
  obtain ⟨s, diff, h₁, h₂⟩ := (MeasureTheory.Measure.dense_of_ae anti.neg.ae_differentiableAt).exists_between (sub_lt_self t hε)
  obtain ⟨Z, hZ, finZ, ge, le, has⟩ := h.exists_unstable hS' hS fin' fin opt (t := s) (by simpa using diff)
  linarith [anti h₂.le, bound Z ⟨finZ, hZ⟩ ge le,
    mul_le_mul (by linarith : t - s ≤ ε) (val_le_card Z) (CompleteMetricLattice.val_nonneg Z) hε.le]

variable (bot : ∀ (ι) [Fintype ι], ⊥ ∈ 𝒲 ι) (top : ⊤ ∈ 𝒲 Unit)

def subsystem : M.Subsystem where
  Mem {ι} _ X := M.FinDeg X ∧ X ∈ 𝒲 ι
  finDeg := And.left
  closed := ⟨fun ι _ => ⟨.bot, bot ι⟩, fun hA t _ hB => ⟨hA.1.mapSup t hB.1, (h.operations_mem hA.2 t hB.2).1⟩,
    fun hA t _ hB => ⟨hA.1.infComap t hB.1, (h.operations_mem hA.2 t hB.2).2⟩⟩
  top := ⟨.top, top⟩
  act m _ hS := ⟨hS.1.act m, h.act_mem hS.2 m⟩

theorem isPerfect : (M.restrict (h.subsystem bot top)).IsPerfect :=
  IsMultiplicative.isPerfect
    ⟨h.neutral, fun hZ => (h.independent hZ.2).restrict _,
      fun γ _ hZ _ _ δ _ _ hT' hT => h.degMultiplies γ hZ.2 hZ.1 δ hT'.1 hT.1⟩
    (h.complete.restrict_of_isClosed _ 𝒲 h.isClosed fun _ => Iff.rfl)
    fun hS' hS => h.pieceBound (h.self.restrict (h.subsystem bot top) fun hX fin => ⟨fin, hX⟩) hS'.2 hS.2 hS'.1 hS.1

end Saturated

end FontaineMazurTheory.System
