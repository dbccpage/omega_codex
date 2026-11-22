import WitnessedDifference.DetectorCarrierCollapse
import MinimaxRecovery

namespace LggrRationalForest
open WitnessedDifference FiniteHermitianization
open LggrMinimaxRecovery (scaled scaled_sub finite_common_scale unscale)

structure Edge where
  src : Nat
  tgt : Nat
  value : Q

def shape (es : List Edge) : List (Nat × Nat) := es.map (fun e => (e.src,e.tgt))

def encode (f : Q → Int) (e : Edge) : DetectorCarrierCollapse.WEdge :=
  ⟨e.src,e.tgt,f e.value⟩

def peelB : List (Nat × Nat) → Bool
  | [] => true
  | e::es => decide (e.1≠e.2) &&
      (!DetectorCarrierCollapse.occB e.2 es || !DetectorCarrierCollapse.occB e.1 es) && peelB es

theorem peelB_iff (es : List (Nat × Nat)) :
    peelB es=true ↔ DetectorCarrierCollapse.Peel es := by
  induction es with
  | nil => simp [peelB,DetectorCarrierCollapse.Peel]
  | cons e es ih =>
    simp only [peelB,DetectorCarrierCollapse.Peel,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,ih]
    have h1 : (!DetectorCarrierCollapse.occB e.1 es)=true ↔ ¬DetectorCarrierCollapse.Occurs e.1 es := by
      rw [← DetectorCarrierCollapse.occB_iff]; cases DetectorCarrierCollapse.occB e.1 es <;> decide
    have h2 : (!DetectorCarrierCollapse.occB e.2 es)=true ↔ ¬DetectorCarrierCollapse.Occurs e.2 es := by
      rw [← DetectorCarrierCollapse.occB_iff]; cases DetectorCarrierCollapse.occB e.2 es <;> decide
    rw [h1,h2]
    exact and_assoc

theorem shape_encode (es : List Edge) (f : Q → Int) :
    DetectorCarrierCollapse.shape (es.map (encode f))=shape es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [List.map,DetectorCarrierCollapse.shape,shape,encode] at *; rw [ih]

/-- Explicit leaf-peeling order, exactly DER-214's structural admission. This
does not assume that the cochain is exact or admit a potential. -/
theorem rational_forest_exact (es : List Edge) (h : DetectorCarrierCollapse.Peel (shape es)) :
    ∃ p : Nat → Q, ∀ e ∈ es, e.value=p e.tgt-p e.src := by
  obtain ⟨d,hd,f,hf⟩ := finite_common_scale (es.map Edge.value)
  have hi : DetectorCarrierCollapse.Peel (DetectorCarrierCollapse.shape (es.map (encode f))) :=
    (shape_encode es f).symm ▸ h
  obtain ⟨p,hp⟩ := DetectorCarrierCollapse.forest_exact (es.map (encode f)) hi
  refine ⟨fun v => scaled (p v) d,?_⟩
  intro e he
  have exactInt := hp (encode f e) (List.mem_map.mpr ⟨e,he,rfl⟩)
  have decoded := unscale hd (hf e.value (List.mem_map.mpr ⟨e,he,rfl⟩))
  change scaled (f e.value) d=e.value at decoded
  rw [← decoded,← scaled_sub]
  exact congrArg (fun n => scaled n d) exactInt

end LggrRationalForest
#print axioms LggrRationalForest.rational_forest_exact
#print axioms LggrRationalForest.peelB_iff
