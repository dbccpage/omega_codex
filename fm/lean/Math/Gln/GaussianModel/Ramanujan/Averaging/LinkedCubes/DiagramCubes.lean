import Gln.GaussianModel.Ramanujan.Averaging.LinkedCubes.LocalDiagrams
import Gln.GaussianModel.Ramanujan.Averaging.LinkedCubes.FaceEdges

noncomputable section
namespace RamanujanBound.Average.Link
open CategoryTheory Limits Function

variable {Ω : Type} [MeasurableSpace Ω] {𝒞 : Colours Ω} {Γ : Type} [Group Γ] [MulAction Γ Ω] [𝒞.Invariant Γ] {K : Type} [Field K]
  {C D E : LenCat K} {Y B : Type} [Fintype Y] [Fintype B] {S : Shape Γ} {s n k : ℕ} {ε : Fin s → ℝ} {Z : (Fin s → Fin n) → Diagram 𝒞 C S}

abbrev Avg.act (M : Avg Y C D) (Z : Y → Diagram 𝒞 C S) (g : Y → K) (v : S.V) : ((M.diagram Z).E v).obj ⟶ ((M.diagram Z).E v).obj :=
  M.map fun a => g a • 𝟙 ((Z a).E v).obj

variable (Z ε k D) in
structure Cube where
  F : Corner s → Avg (Fin s → Fin n) C D
  φ (c d v) : (((F c).diagram Z).E v).obj ⟶ (((F d).diagram Z).E v).obj
  self (c v) : φ c c v = 𝟙 _
  coloured (c d v B) : (((F c).diagram Z).E v).e B ≫ φ c d v = φ c d v ≫ (((F d).diagram Z).E v).e B
  linear {i : Fin s} {c d} : i < k → IsEdge i c d → ∀ g : _ → K, (∀ a x, g (update a i x) = g a) → ∀ v,
    (F c).act Z g v ≫ φ c d v = φ c d v ≫ (F d).act Z g v
  near {i : Fin s} {c d} : i < k → IsEdge i c d → Matches ((F c).diagram Z) ((F d).diagram Z) (φ c d) (ε i)
  square {l i : Fin s} {c d c' d'} : i < k → l < i → IsEdge l c d → IsEdge l c' d' → IsEdge i c c' → IsEdge i d d' → ∀ v,
    rank (φ c d v ≫ φ d d' v - φ c c' v ≫ φ c' d' v) ≤ ε i

namespace Cube

def point (t : Fin s → Fin n) : Cube C 0 ε Z where
  F _ := .dirac t
  φ _ _ _ := 𝟙 _
  self _ _ := rfl
  coloured := by simp
  linear := by simp
  near := by simp
  square := by simp

abbrev mean (M : Avg Y D E) (Q : Y → Cube D k ε Z) : Cube E k ε Z where
  F c := M.bind fun y => (Q y).F c
  φ c d v := M.map fun y => (Q y).φ c d v
  self c v := by simp only [Cube.self]; exact M.map_id _
  coloured c d v B := M.comm fun y => (Q y).coloured c d v B
  linear l e g h v := M.comm fun y => (Q y).linear l e g h v
  near l e := M.matches fun y => (Q y).near l e
  square l m a b c d v := M.comm_le fun y => (Q y).square l m a b c d v

theorem exists_glue {k : Fin s} (Q : Bool → Cube D k ε Z) (ψ : ∀ c v, ((((Q true).F c).diagram Z).E v).obj ⟶ ((((Q false).F c).diagram Z).E v).obj)
    (col : ∀ c v B, ((((Q true).F c).diagram Z).E v).e B ≫ ψ c v = ψ c v ≫ ((((Q false).F c).diagram Z).E v).e B)
    (lin : ∀ c (g : _ → K), (∀ a x, g (update a k x) = g a) → ∀ v, ((Q true).F c).act Z g v ≫ ψ c v = ψ c v ≫ ((Q false).F c).act Z g v)
    (near : ∀ c, Matches (((Q true).F c).diagram Z) (((Q false).F c).diagram Z) (ψ c) (ε k))
    (sq : ∀ c d v, rank ((Q true).φ c d v ≫ ψ d v - ψ c v ≫ (Q false).φ c d v) ≤ ε k) :
    ∃ P : Cube D (k + 1) ε Z, ∀ c, P.F c = (Q (c k)).F (update c k true) := by
  let G (σ c) := ((Q σ).F c).diagram Z
  let L : ∀ σ τ c d v, ((G σ c).E v).obj ⟶ ((G τ d).E v).obj
    | true, true => (Q true).φ
    | false, false => (Q false).φ
    | true, false => fun c d v => ψ c v ≫ (Q false).φ c d v
    | false, true => fun _ _ _ => 0
  have cross (c) : L true false c c = ψ c := funext fun v => (congrArg (ψ c v ≫ ·) ((Q false).self c v)).trans (Category.comp_id _)
  let Good (i : Fin s) (σ τ c d) := Matches (G σ c) (G τ d) (L σ τ c d) (ε i) ∧
    ∀ g : _ → K, (∀ a x, g (update a i x) = g a) → ∀ v, ((Q σ).F c).act Z g v ≫ L σ τ c d v = L σ τ c d v ≫ ((Q τ).F d).act Z g v
  have side {c d} (e : IsEdge k c d) : update c k true = update d k true := by rw [← e.update_tgt, update_idem]
  have good {i : Fin s} {c d} (l : (i : ℕ) < k + 1) (e : IsEdge i c d) : Good i (c k) (d k) (update c k true) (update d k true) := by
    obtain rfl | l := (show i ≤ k from Nat.le_of_lt_succ l).eq_or_lt
    · rw [e.src, e.tgt, side e]; dsimp only [Good]; rw [cross]; exact ⟨near _, lin _⟩
    · rw [e.eq k l.ne']; cases d k <;> exact ⟨(Q _).near l (e.update l.ne _), (Q _).linear l (e.update l.ne _)⟩
  refine ⟨⟨fun c => (Q (c k)).F (update c k true), fun c d => L (c k) (d k) (update c k true) (update d k true), fun c v => ?_, fun c d v B => ?_,
    fun l e => (good l e).2, fun l e => (good l e).1, fun {l i c d c' d'} m lt a b x y v => ?_⟩, fun _ => rfl⟩
  · have (σ : Bool) (c) : L σ σ c c v = 𝟙 _ := by cases σ <;> exact (Q _).self c v
    exact this _ _
  · have (σ τ : Bool) (c d : Corner s) : ((G σ c).E v).e B ≫ L σ τ c d v = L σ τ c d v ≫ ((G τ d).E v).e B := by
      cases σ <;> cases τ
      exacts [(Q _).coloured .., comp_zero.trans zero_comp.symm,
        ((reassoc_of% col c v B) _).trans ((ψ c v ≫= (Q false).coloured c d v B).trans (Category.assoc ..).symm), (Q _).coloured ..]
    exact this ..
  let Sq (σ τ σ' τ' c d c' d') := rank (L σ τ c d v ≫ L τ τ' d d' v - L σ σ' c c' v ≫ L σ' τ' c' d' v) ≤ ε i
  show Sq (c k) (d k) (c' k) (d' k) (update c k true) (update d k true) (update c' k true) (update d' k true)
  obtain rfl | m := (show i ≤ k from Nat.le_of_lt_succ m).eq_or_lt
  · rw [x.src, x.tgt, y.src, y.tgt, side x, side y]; dsimp only [Sq]; rw [cross, cross]; exact sq _ _ v
  have n := (lt.trans m).ne
  rw [← x.eq k m.ne', ← y.eq k m.ne', a.eq k n.symm]
  cases d k <;> exact (Q _).square m lt (a.update n _) (b.update n _) (x.update m.ne _) (y.update m.ne _) v

end Cube

abbrev Shape.cube (S : Shape Γ) (s : ℕ) : Shape Γ where
  V := Corner s × S.V
  X := Corner s × S.X ⊕ Corner s × Corner s × S.V
  src := Sum.elim (fun x => (x.1, S.src x.2)) fun x => (x.1, x.2.2)
  tgt := Sum.elim (fun x => (x.1, S.tgt x.2)) (·.2)
  Δ := S.Δ
  one := S.one
  c := S.c

abbrev Cube.diagram (Q : Cube D k ε Z) : Diagram 𝒞 D (S.cube s) where
  E v := ((Q.F v.1).diagram Z).E v.2
  f := Sum.rec (fun x => ((Q.F x.1).diagram Z).f x.2) fun x => Q.φ x.1 x.2.1 x.2.2
  dense v := ((Q.F v.1).diagram Z).dense v.2
  isLocal := Sum.rec (fun x => ((Q.F x.1).diagram Z).isLocal x.2) fun x => isLocal_of_coloured S.one (Q.coloured x.1 x.2.1 x.2.2)

theorem Avg.splits [DecidableEq B] (M : Avg Y C D) (Z : Y → Diagram 𝒞 C S) (β : Y → B) (v : S.V) :
    Splits ((M.diagram Z).E v) fun b => M.act Z (fun a => if β a = b then 1 else 0) v where
  sum := by simp [← M.map_sum, M.map_id]
  idem b := (M.map_comp ..).symm.trans (M.map_congr fun a _ => by by_cases e : β a = b <;> simp [e])
  orth b b' n := (M.map_comp ..).symm.trans ((M.map_congr fun a _ => by by_cases e : β a = b <;> simp [e, n]).trans M.map_zero)
  comm b B := M.comm fun a => by rw [Linear.comp_smul, Linear.smul_comp]; simp

variable (𝒞 S B s) in
theorem exists_step {p : ℕ} (F : Fld p) [IsHard F.L] [𝒞.FiniteEntropy Γ] {η : ℝ} (pos : 0 < η) : ∃ R : ℕ, ∀ {K : Type} [Field K] {C D : LenCat K}
    {n : ℕ} {Z : (Fin s → Fin n) → Diagram 𝒞 C S} {ε : Fin s → ℝ} {k : Fin s} {Y : Type} [Fintype Y], ε k = η → D.Over F → R ≤ Fintype.card Y →
    ∀ (Q : Y → Cube D k ε Z) (β : (Fin s → Fin n) → B) (t : B → Fin s → Fin n), (∀ y c a, ((Q y).F c).w a ≠ 0 → ∀ i ≠ k, t (β a) i = a i) →
    ∃ (E : LenCat K) (M : Bool → Avg Y D E) (P : Cube E (k + 1) ε Z), E.Over F ∧ (∀ y, (M true).w y = 0 ∨ (M false).w y = 0) ∧
      ∀ c, P.F c = (M (c k)).bind fun y => (Q y).F (update c k true) := by
  classical
  obtain ⟨R, h⟩ := exists_matching 𝒞 B (S.cube s) F pos
  refine ⟨R, ?_⟩
  rintro K _ C D n Z ε k Y _ rfl ov big Q β t fix
  obtain ⟨E, M, ψ, ov, disj, near, col, keep⟩ := h ov big (fun y => (Q y).diagram) _ fun y v => ((Q y).F v.1).splits Z β v.2
  refine (Cube.exists_glue (fun σ => .mean (M σ) Q) (fun c v => ψ (c, v)) (fun c v => col (c, v)) (fun c g hg v => ?_)
    (fun c => ⟨fun v => near.iso (c, v), fun x => near.arrow (.inl (c, x))⟩) fun c d v => near.arrow (.inr (c, d, v))).elim
    fun P e => ⟨E, M, P, ov, disj, e⟩
  have e (σ) : ((Cube.mean (M σ) Q).F c).act Z g v =
      ∑ b, g (t b) • (M σ).map fun y => ((Q y).F c).act Z (fun a => if β a = b then 1 else 0) v := by
    simp only [← Avg.map_smul, ← Avg.map_sum]
    refine (M σ).map_congr fun y _ => Avg.map_congr _ fun a w => ?_
    have : g (t (β a)) = g a := by rw [← hg _ (a k), update_eq_iff.2 ⟨rfl, fix y c a w⟩]
    simp [this]
  rw [e, e, Preadditive.sum_comp, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [Linear.smul_comp, Linear.comp_smul]; exact congrArg _ (keep (c, v) b)

end RamanujanBound.Average.Link
