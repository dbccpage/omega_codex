import Gln.Reciprocity.FontaineMazur.LinearSystem.Perfect.Unstable
import Gln.Reciprocity.FontaineMazur.LinearSystem.Perfect.GradedPiece
import Gln.Reciprocity.FontaineMazur.LinearSystem.Perfect.Limit

noncomputable section

open Filter Topology MetricLattice ValuedModule

namespace FontaineMazurTheory.System

variable {Λ : DepthSpace} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {M N : System Λ}

inductive Atom (Λ : DepthSpace) (ι κ : Type)
  | dim (v : ℝ)
  | bound (γ γ' : κ → Λ) (c w : ℝ)
  | hom (m : Move) (t : Matrix κ ι ℚ)
  | pair (t : Matrix κ ι ℚ) (v : ℝ)

def Holds (M : System Λ) (X : M.Sub ι) (Y : M.Sub κ) : Atom Λ ι κ → Prop
  | .dim v => val Y = v
  | .bound γ γ' c w => M.Bound γ γ' c w Y
  | .hom m t => t ∈ ((M.act m).app X).hom Y
  | .pair t v => M.Independent (X.mapSup t Y) ∧ M.Independent (X.infComap t Y) ∧ val (X.mapSup t Y) = v

def Passes (M N : System Λ) (X : M.Sub ι) (Y : M.Sub κ) (X' : N.Sub ι) (Y' : N.Sub κ) : Prop :=
  ∀ a, M.Holds X Y a → N.Holds X' Y' a

section

variable {X : M.Sub ι} {Y : M.Sub κ} {X' : N.Sub ι} {Y' : N.Sub κ}

theorem Passes.val_eq (h : M.Passes N X Y X' Y') : val Y' = val Y := h (.dim _) rfl

theorem Passes.mem_hom (h : M.Passes N X Y X' Y') {t} (ht : t ∈ X.hom Y) : t ∈ X'.hom Y' := by
  have := h (.hom (.rename (.refl ℕ)) t)
  simp only [Holds, (M.laws ι).rename_refl, (N.laws ι).rename_refl] at this
  exact this ht

theorem Passes.le {X : M.Sub κ} {X'} (h : M.Passes N X Y X' Y') (le : X ≤ Y) : X' ≤ Y' := by
  classical exact Sub.one_mem_hom_iff_le.1 (h.mem_hom (Sub.one_mem_hom_iff_le.2 le))

theorem Bound.le_deg {γ γ' c w} (h : M.Bound γ γ' c w Y) (neutral : M.IsNeutral) :
    c ≤ M.deg γ Y ∧ M.deg γ' Y = M.deg γ Y + w := by
  simpa [neutral.degOn_top _ h.finDeg] using And.intro (h.le (0 : Unit → Λ) .bot .top bot_le) (h.eq (0 : Unit → Λ) .bot .top bot_le)

theorem DegMultiplies.bound {γ γ'} (h : M.DegMultiplies γ Y) (h' : M.DegMultiplies γ' Y) (fin : M.FinDeg Y)
    (ind : M.Independent Y) : M.Bound γ γ' (M.deg γ Y) (M.deg γ' Y - M.deg γ Y) Y :=
  ⟨fin, ind, fun _ _ δ _ _ hT' hT le => (h δ hT' hT le).ge, fun _ _ δ _ _ hT' hT le => by
    rw [h δ hT' hT le, h' δ hT' hT le]; ring⟩

theorem Independent.restrict (h : M.Independent Y) (𝒱 : M.Subsystem) : (M.restrict 𝒱).Independent Y :=
  fun _ _ _ hT => h (𝒱.finDeg hT)

theorem IsComplete.restrict_of_isClosed (h : M.IsComplete) (𝒱 : M.Subsystem) (s : M.SubspaceFamily)
    (closed : ∀ (ι) [Fintype ι], IsClosed (s ι)) (iff : ∀ {ι} [Fintype ι] (T : M.Sub ι), 𝒱.Mem T ↔ M.FinDeg T ∧ T ∈ s ι) :
    (M.restrict 𝒱).IsComplete := fun ι _ c => by
  convert (h ι c).inter (closed ι) using 1
  exact Set.ext fun T => (and_congr_left' (iff T)).trans and_right_comm

end

namespace Limit

variable {J : Type 1} {U : Ultrafilter J} {M : J → System Λ} (L : Limit U M N) {X : ∀ j, (M j).Sub ι}
  {Y Y' : ∀ j, (M j).Sub κ}

theorem lim_mono (h : ∀ j, Y j ≤ Y' j) : L.lim Y ≤ L.lim Y' := by
  classical exact Sub.one_mem_hom_iff_le.1 (L.mem_hom (.of_forall fun j => Sub.one_mem_hom_iff_le.2 (h j)))

theorem val_lim {v} (h : ∀ᶠ j in U, val (Y j) = v) : val (L.lim Y) = v :=
  tendsto_nhds_unique (L.tendsto_val Y) (tendsto_nhds_of_eventually_eq h)

theorem infComap_lim (t) : (L.lim X).infComap t (L.lim Y) = L.lim fun j => (X j).infComap t (Y j) := by
  refine (eq_of_le_of_val_le (Sub.le_infComap_iff.2 ⟨L.lim_mono fun _ => Sub.infComap_le_left _ _ _,
    L.mem_hom (.of_forall fun _ => Sub.mem_hom_infComap _ _ _)⟩) ?_).symm
  have := (L.tendsto_val fun j => (X j).mapSup t (Y j)).add (L.tendsto_val fun j => (X j).infComap t (Y j))
  simp only [val_mapSup_add_val_infComap, L.lim_mapSup] at this
  linarith [tendsto_nhds_unique this ((L.tendsto_val X).add (L.tendsto_val Y)), val_mapSup_add_val_infComap (L.lim X) t (L.lim Y)]

theorem holds {a} (h : ∀ᶠ j in U, (M j).Holds (X j) (Y j) a) : N.Holds (L.lim X) (L.lim Y) a := by
  cases a with
  | dim => exact L.val_lim h
  | bound => exact L.bound h
  | hom m t => rw [Holds, ← L.lim_act]; exact L.mem_hom h
  | pair t v =>
    simp only [Holds, eventually_and] at h
    rw [Holds, ← L.lim_mapSup, L.infComap_lim]
    exact ⟨L.independent h.1, L.independent h.2.1, L.val_lim h.2.2⟩

end Limit

namespace Piece

variable {δ : μ → Λ} {T' T : M.Sub μ} {s ε : ℝ} (P : M.Piece δ T' T s N) (thin : M.Thin δ T' T s ε)
include thin

theorem overlap_sub (Z : M.Sub κ) :
    M.overlap Z T - M.overlap Z T' = (val T - val T') * (val (P.down (M.between T' T Z)) - val Z) := by
  rw [mul_sub, between, P.val_down le_sup_left (sup_le (left_mono thin.lt.le) inf_le_left), val_left_inf_sub thin.lt.le,
    overlap, overlap]
  ring

theorem val_eq {Z : M.Sub κ} (h : M.Independent Z) : val (P.down (M.between T' T Z)) = val Z := by
  have := P.overlap_sub thin Z
  rw [overlap_comm, h.overlap_eq thin.2, overlap_comm, h.overlap_eq thin.1] at this
  exact mul_left_cancel₀ thin.pos.ne' (by linarith)

include P in
theorem le_deg_top : -ε ≤ N.deg 0 (⊤ : N.Sub Unit) :=
  le_of_mul_le_mul_left (by linarith [P.deg_top, thin.mean]) thin.pos

theorem passes {X : M.Sub ι} {Y : M.Sub κ} (hX : M.Independent X) (hY : M.Independent Y) :
    M.Passes N X Y (P.down (M.between T' T X)) (P.down (M.between T' T Y)) := fun a h => by
  cases a with
  | dim => exact (P.val_eq thin hY).trans h
  | bound => exact P.bound h
  | hom m t => rw [Holds, ← P.down_act]; exact P.mem_hom h
  | pair t v =>
    obtain ⟨e, e'⟩ := P.down_operations hX hY h.1 h.2.1
    rw [Holds, e, e']
    exact ⟨P.independent h.1, P.independent h.2.1, (P.val_eq thin h.1).trans h.2.2⟩

end Piece

structure Over (M : System Λ) (𝒲 : M.SubspaceFamily) where
  N : System Λ
  φ : ∀ {ι : Type} [Fintype ι], M.Sub ι → N.Sub ι
  independent : ∀ {ι : Type} [Fintype ι] {X}, X ∈ 𝒲 ι → N.Independent (φ X)
  passes : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {X Y}, X ∈ 𝒲 ι → Y ∈ 𝒲 κ → M.Passes N X Y (φ X) (φ Y)

namespace Over

variable {𝒲 : M.SubspaceFamily}

structure Good (O : Over M 𝒲) : Prop where
  neutral : O.N.IsNeutral
  complete : O.N.IsComplete

abbrev limit {J : Type 1} {U : Ultrafilter J} (O : J → Over M 𝒲) (L : Limit U (fun j => (O j).N) N) : Over M 𝒲 where
  N := N
  φ X := L.lim fun j => (O j).φ X
  independent h := L.independent (.of_forall fun j => (O j).independent h)
  passes hX hY a h := L.holds (.of_forall fun j => (O j).passes hX hY a h)

abbrev piece (O : Over M 𝒲) {δ : μ → Λ} {T' T s ε} (P : O.N.Piece δ T' T s N) (thin : O.N.Thin δ T' T s ε) : Over M 𝒲 where
  N := N
  φ X := P.down (O.N.between T' T (O.φ X))
  independent h := P.independent (O.independent h)
  passes hX hY a h := P.passes thin (O.independent hX) (O.independent hY) a (O.passes hX hY a h)

abbrev restrict (O : Over M 𝒲) (𝒱 : O.N.Subsystem)
    (mem : ∀ {ι : Type} [Fintype ι] {X}, X ∈ 𝒲 ι → O.N.FinDeg (O.φ X) → 𝒱.Mem (O.φ X)) : Over M 𝒲 where
  N := O.N.restrict 𝒱
  φ := O.φ
  independent h := (O.independent h).restrict 𝒱
  passes hX hY a h := by
    replace h := O.passes hX hY a h
    cases a with
    | dim | hom => exact h
    | bound =>
      exact ⟨mem hY h.1, h.2.restrict 𝒱, fun _ _ δ _ _ hT' hT => h.3 δ (𝒱.finDeg hT') (𝒱.finDeg hT),
        fun _ _ δ _ _ hT' hT => h.4 δ (𝒱.finDeg hT') (𝒱.finDeg hT)⟩
    | pair => exact ⟨h.1.restrict 𝒱, h.2.1.restrict 𝒱, h.2.2⟩

structure IsOptimum (Has : Over M 𝒲 → ℝ → Prop) (c : ℝ) : Prop where
  attained : ∃ O, O.Good ∧ Has O c
  near : ∀ η > 0, ∃ ε > 0, ∀ O : Over M 𝒲, -ε ≤ O.N.deg 0 (⊤ : O.N.Sub Unit) → ¬Has O (c + η)

theorem IsOptimum.le {Has : Over M 𝒲 → ℝ → Prop} {c c' O} (h : IsOptimum Has c) (good : O.Good) (has : Has O c') :
    c' ≤ c := by
  by_contra! lt
  obtain ⟨ε, hε, H⟩ := h.near _ (sub_pos.2 lt)
  exact H O (by rw [good.neutral]; linarith) (by rwa [add_sub_cancel])

theorem exists_isOptimum (Has : Over M 𝒲 → ℝ → Prop)
    (closed : ∀ {J : Type 1} {U : Ultrafilter J} {O : J → Over M 𝒲} {N} (L : Limit U (fun j => (O j).N) N) {c : J → ℝ} {c₀},
      (∀ j, Has (O j) (c j)) → Tendsto c U (𝓝 c₀) → Has (limit O L) c₀)
    {C : ℝ} (bounded : ∀ O c, Has O c → c ≤ C) (start : ∃ c O, O.Good ∧ Has O c) : ∃ c, IsOptimum Has c := by
  have key {O : ℕ → Over M 𝒲} {c : ℕ → ℝ} {c₀} (has : ∀ n, Has (O n) (c n)) (hc : Tendsto c atTop (𝓝 c₀))
      (near : Tendsto (fun n => (O n).N.deg 0 (⊤ : (O n).N.Sub Unit)) atTop (𝓝 0)) : ∃ O, O.Good ∧ Has O c₀ := by
    have down : Tendsto (ULift.down.{1} (α := ℕ)) ((hyperfilter ℕ).map ULift.up.{1}).toFilter atTop := Nat.hyperfilter_le_atTop
    obtain ⟨N, neutral, complete, ⟨L⟩⟩ := exists_limit _ (fun j : ULift ℕ => (O j.down).N) (near.comp down)
    exact ⟨limit (fun j : ULift.{1} ℕ => O j.down) L, ⟨neutral, complete⟩,
      closed (O := fun j : ULift.{1} ℕ => O j.down) L (fun j => has j.down) (hc.comp down)⟩
  have bdd : BddAbove {c | ∃ O, O.Good ∧ Has O c} := ⟨C, fun c ⟨O, _, h⟩ => bounded O c h⟩
  refine ⟨sSup {c | ∃ O, O.Good ∧ Has O c}, ?_, fun η hη => ?_⟩
  · obtain ⟨c, _, hc, mem⟩ := exists_seq_tendsto_sSup start bdd
    choose O good has using mem
    exact key has hc (tendsto_const_nhds.congr fun n => (good n).neutral.symm)
  · by_contra! H
    choose O near has using fun n : ℕ => H (1 / (n + 1)) (by positivity)
    have := le_csSup bdd <| key has tendsto_const_nhds <| tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg) tendsto_const_nhds near fun n => deg_nonpos .top
    linarith

theorem exists_independent (O₀ : Over M 𝒲) (good : O₀.Good) {A B} (hA : A ∈ 𝒲 ι) (t : Matrix κ ι ℚ) (hB : B ∈ 𝒲 κ) :
    ∃ O : Over M 𝒲, O.Good ∧ O.N.Independent ((O.φ A).mapSup t (O.φ B)) ∧ O.N.Independent ((O.φ A).infComap t (O.φ B)) := by
  obtain ⟨c, ⟨O, good, has⟩, near⟩ := exists_isOptimum (𝒲 := 𝒲) (fun O c => c ≤ -val ((O.φ A).mapSup t (O.φ B)))
    (fun {_ _ O _} L _ _ has hc => by
      simpa only [L.lim_mapSup] using le_of_tendsto_of_tendsto' hc (L.tendsto_val fun j => ((O j).φ A).mapSup t ((O j).φ B)).neg has) (C := 0)
    (fun _ _ h => h.trans (neg_nonpos.2 (CompleteMetricLattice.val_nonneg _))) ⟨_, O₀, good, le_rfl⟩
  refine ⟨O, good, good.complete.independent_of_thin (σ := -1) (by simp) ?_, good.complete.independent_of_thin one_ne_zero ?_⟩
  all_goals
    intro η hη
    obtain ⟨ε, hε, near⟩ := near η hη
    refine ⟨ε, hε, fun {μ _ T' T s} thin => ?_⟩
    obtain ⟨N, ⟨P⟩⟩ := exists_piece thin.1 thin.2 thin.lt thin.excess
    have large := not_le.1 (near (O.piece P thin) (P.le_deg_top thin))
    have mono {ν : Type} [Fintype ν] {X Y : O.N.Sub ν} (le : X ≤ Y) :
        P.down (O.N.between T' T X) ≤ P.down (O.N.between T' T Y) := P.down_mono (by unfold between; gcongr)
    rw [← mul_sub, P.overlap_sub thin, mul_left_comm, mul_comm η]
    refine mul_le_mul_of_nonneg_left ?_ thin.pos.le
  · linarith [val_mono (Sub.mapSup_le_iff.2 ⟨P.mem_hom (Sub.mem_hom_mapSup (O.φ A) t (O.φ B)), mono (Sub.right_le_mapSup _ _ _)⟩)]
  · linarith [val_mono (Sub.le_infComap_iff.2 ⟨mono (Sub.infComap_le_left _ _ _), P.mem_hom (Sub.mem_hom_infComap (O.φ A) t (O.φ B))⟩),
      val_mapSup_add_val_infComap (O.φ A) t (O.φ B), P.val_eq thin (O.independent hA), P.val_eq thin (O.independent hB),
      val_mapSup_add_val_infComap (P.down (O.N.between T' T (O.φ A))) t (P.down (O.N.between T' T (O.φ B)))]

def Reaches (γ : κ → Λ) (S' S : M.Sub κ) (t : ℝ) (O : Over M 𝒲) (c : ℝ) : Prop :=
  ∃ V, O.N.FinDeg V ∧ O.φ S' ≤ V ∧ V ≤ O.φ S ∧ c ≤ O.N.deg γ V - t * val V

variable {γ : κ → Λ} {S' S : M.Sub κ} {t c : ℝ}

theorem exists_isOptimum_reaches {O : Over M 𝒲} (good : O.Good) (start : O.Reaches γ S' S t c) :
    ∃ c, IsOptimum (𝒲 := 𝒲) (Reaches γ S' S t) c := by
  obtain ⟨K, _, hK⟩ := exists_deg_le γ
  refine exists_isOptimum _ (fun L c c₀ has hc => ?_) (C := |K - t| * Fintype.card κ) ?_ ⟨c, O, good, start⟩
  · choose V fin ge le has using has
    have key {c'} (lt : c' < c₀ + t * val (L.lim V)) := L.le_deg (δ := γ) (A := V) (c := c') <|
      ((hc.add ((L.tendsto_val V).const_mul t)).eventually_const_lt lt).mono fun j hj => ⟨fin j, by linarith [has j]⟩
    exact ⟨L.lim V, (key (sub_one_lt _)).1, L.lim_mono ge, L.lim_mono le,
      le_sub_iff_add_le.2 (le_of_forall_lt_imp_le_of_dense fun _ lt => (key lt).2)⟩
  · rintro O c ⟨V, fin, _, _, has⟩
    linarith [hK fin, mul_le_mul (le_abs_self (K - t)) (val_le_card V) (CompleteMetricLattice.val_nonneg V) (abs_nonneg _)]

theorem IsOptimum.pieceBound (h : IsOptimum (𝒲 := 𝒲) (Reaches γ S' S t) c) (O : Over M 𝒲) :
    O.N.PieceBound γ (O.φ S') (O.φ S) t c := fun η hη => by
  obtain ⟨ε, hε, near⟩ := h.near η hη
  refine ⟨ε, hε, fun {μ _ δ T' T s} thin V fin ge le => ?_⟩
  obtain ⟨N, ⟨P⟩⟩ := exists_piece thin.1 thin.2 thin.lt thin.excess
  have small : N.deg γ (P.down V) - t * val (P.down V) ≤ c + η := le_of_not_ge fun has =>
    near (O.piece P thin) (P.le_deg_top thin) ⟨P.down V, P.finDeg_down fin, P.down_mono ge, P.down_mono le, has⟩
  replace ge := le_sup_left.trans ge
  replace le := le.trans (sup_le (left_mono thin.lt.le) inf_le_left)
  linear_combination mul_le_mul_of_nonneg_left small thin.pos.le - P.deg_down γ fin ge le + t * P.val_down ge le

end Over

end FontaineMazurTheory.System
