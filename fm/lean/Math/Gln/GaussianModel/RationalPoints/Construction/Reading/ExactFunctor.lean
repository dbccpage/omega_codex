import Gln.GaussianModel.RationalPoints.Construction.Reading.Defs
import Gln.GaussianModel.RationalPoints.Construction.Reading.ElementaryMatrices

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub MeasureTheory Galois Topology
open Filter hiding mem_bot mem_top mem_map mem_comap mem_sup map comap pi ker
open Zeros (Spectrum)
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] [Ground k] {ι κ σ τ E U X : Type} [Finite ι] [Finite κ] [Fintype σ] [Fintype τ] [Variety k X]
  [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]
  [Uncountable k]

namespace FlatSheaf
variable (W : FlatSheaf k U K) {x v : U} {P : LPoint X K} {G G' : K.Sub Unit} {A : X → Submodule k (ι → k)}
omit [Uncountable k]

theorem bil_exact (s : P.Splits (W.tame x v ⊓ G.stabilizerSubalgebra k)) (p : P.In (W.Fin x ⊓ W.Fin v)) (g : (W.Fin x ⊓ W.Fin v) G) (f : Matrix κ ι k) {B}
    (a : Subbundle A) (b : Subbundle B) (e : ∀ p, (A p).map (actₗ k f) = B p) :
    (W.form (P A ⊓ G.pow ι)).bil x v = (W.form (P A ⊓ G.pow ι ⊓ scalarKer f) + W.form ((P A ⊓ G.pow ι).scalarMap₂ f)).bil x v := by
  have := Fintype.ofFinite κ
  obtain ⟨m, r, s⟩ := s f a b e
  obtain ⟨F, t, c⟩ := W.exists_tame fun i a => (r i a).1
  simpa using (Tame.ofMatrix f).bil_split t (Class.inf _ (p.mem A) (Class.pow _ g))
    (fun z n => c _ ▸ ⟨(s _).1, LPoint.sum_mem_pow (fun i a => (r i a).2) (pow_le_scalarComap f G n.2)⟩)
    fun z n => c _ ▸ (s _).2 ((P.image f a b e).ge ⟨z, n.1, rfl⟩)

theorem bil_sup_add_inf (s : P.Splits (W.tame x v ⊓ G.stabilizerSubalgebra k)) (p : P.In (W.Fin x ⊓ W.Fin v)) (g : (W.Fin x ⊓ W.Fin v) G)
    (g' : (W.Fin x ⊓ W.Fin v) G') (l : G ≤ G') (a : Subbundle A) :
    (W.form (P A ⊓ G'.pow ι ⊔ G.pow ι) + W.form (P A ⊓ G.pow ι)).bil x v = (W.form (P A ⊓ G'.pow ι) + W.form (G.pow ι)).bil x v := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨m, r, s⟩ := s 1 a a fun _ => by ext; simp
  obtain ⟨F, t, c⟩ := W.exists_tame fun i a => (r i a).1
  have i {z} (n : z ∈ G.pow ι) : F z ∈ G.pow ι := c z ▸ LPoint.sum_mem_pow (fun i a => (r i a).2) n
  simp only [← c, act_one] at s
  have key {G'} (g' : (W.Fin x ⊓ W.Fin v) G') (l : G.pow ι ≤ G'.pow ι) :
      (W.form (P A ⊓ G'.pow ι ⊔ G.pow ι)).bil x v = (W.form (G.pow ι ⊓ F.ker)).bil x v + (W.form (P A ⊓ G'.pow ι)).bil x v := by
    have e : F.image (P A ⊓ G'.pow ι ⊔ G.pow ι) = P A ⊓ G'.pow ι := le_antisymm
      (Lin.Map.image_le_iff.2 (sup_le (fun z n => by rwa [Lin.Map.mem_preimage, (s z).2 n.1]) fun z n => Lin.Map.mem_preimage.2 ⟨(s z).1, l (i n)⟩))
      fun z n => Lin.Map.mem_image.2 ⟨z, le_sup_left (b := G.pow ι) n, (s z).2 n.1⟩
    rw [t.bil_split (.ofMat 1) (Class.sup _ (Class.inf _ (p.mem A) (Class.pow _ g')) (Class.pow _ g))
      (fun z n => le_sup_left (b := G.pow ι) (e.le (Lin.Map.mem_image.2 ⟨z, n, by simp⟩))) fun z _ => by simpa using (s _).2 (s z).1, e]
    congr 5; refine le_antisymm (fun z n => ⟨?_, n.2⟩) (inf_le_inf_right _ le_sup_right)
    obtain ⟨y, a, w, b, rfl⟩ := mem_sup.1 n.1
    have : y = -F w := by simpa [(s y).2 a.1, eq_neg_iff_add_eq_zero] using (mem_inf.1 n).2
    exact this ▸ add_mem (s := G.pow ι) (neg_mem (i b)) b
  have := key g le_rfl
  rw [sup_eq_right.2 inf_le_right] at this
  simp only [map_add, LinearMap.add_apply]; linarith [key g' (pow_mono l)]

end FlatSheaf

namespace FlatSheafReading
variable {W : FlatSheaf k (Fin 2 → E) K} (y : FlatSheafReading σ W) {G G' : K.Sub Unit} {A : (Fin 2 × σ → M k) → Submodule k (ι → k)} {H : ℕ+}

private theorem form_ext (h : (y.div H).Preserves G) {F F' : Form (Fin 2 → E)}
    (e : ∀ x v, (y.div H).Splits (W.tame x v ⊓ G.stabilizerSubalgebra k) → F.bil x v = F'.bil x v) (x) : F x = F' x := by
  have key x v (φ ψ : (Fin 2 × σ → M k) → Fin 2 × σ → M k) (n : ∀ j, W.Neutral x (y.div H fun p => line (φ p j)) ∨ W.Neutral v (y.div H fun p => line (φ p j)))
      (m : Morphism φ) (m' : Morphism ψ) (inv : ∀ p, ψ (φ p) = p) : F.bil x v = F'.bil x v := by
    have t {x v j} (n : W.Neutral x (y.div H fun p => line (φ p j))) : (((y.div H).map φ).point (· j)).ring ≤ W.tame x v :=
      (Point.ring_le_ops (C := W.Neutral x ⊓ W.Fin v) (by rw [LPoint.point_map _ m, LPoint.point_line _]; exact ⟨n, (y.fin H v).mem _⟩)).trans W.ops_le_tame
    have := (LPoint.splits (P := (y.div H).map φ) fun j => le_inf ((n j).elim (t (v := v)) fun n => W.tame_comm ▸ t n) (LPoint.preserves_iff.1 (h.map m) j)).map m'
    exact e x v (by simpa [inv] using this)
  have a u w := key ![0, u] ![w, 0] id id (fun | (0, j) => .inl (y.axis H 0 j rfl) | (1, j) => .inr (y.axis H 1 j rfl)) .id .id fun _ => rfl
  have diag (i : Fin 2) v (z : v i = 0) w : F.bil v (fun _ => w) = F'.bil v fun _ => w := by
    have m (c : ℤ) : Morphism fun (p : Fin 2 × σ → M k) j => if j.1 = i then p j else p (0, j.2) + c • p (1, j.2) := .pi fun j => by split <;> fun_prop
    refine key _ _ _ _ (fun ⟨l, j⟩ => ?_) (m (-1)) (m (![-1, 1] i)) fun p => by fin_cases i <;> simp [funext_iff]
    by_cases e : l = i <;> simp [e, y.axis, z, ← sub_eq_add_neg, y.diag]
  have b := diag 0 ![0, x 1] rfl (x 1)
  have c := diag 1 ![x 0, 0] rfl (x 0)
  have s (x : Fin 2 → E) : x = ![0, x 1] + ![x 0, 0] := by simp [funext_iff]
  rw [s fun _ => _] at b c
  simp only [map_add, Form.bil_self] at b c
  rw [s x, Form.apply_add, Form.apply_add]
  linarith [a (x 1) (x 0), a (x 1) (x 1), a (x 0) (x 0), F.bil_comm ![x 0, 0] ![0, x 0], F'.bil_comm ![x 0, 0] ![0, x 0]]

theorem exact_restrict (h : (y.div H).Preserves G) (g : ∀ x, W.Fin x G) (x) : W.Exact x ((y.div H).restrict h) := by
  have fin {ι : Type} [Finite ι] A : W.Fin x (y.div H A ⊓ G.pow ι) := Class.inf _ ((y.fin H x).mem A) (Class.pow _ (g x))
  refine ⟨⟨g x, fun _ => fin _⟩, fun f A B a b e => ?_⟩
  have := y.form_ext h (fun x v s => W.bil_exact s ⟨by simp, fun j => ⟨y.fin_line H j x, y.fin_line H j v⟩⟩ ⟨g x, g v⟩ f a b e) x
  rwa [← h.image f a b e, Form.add_apply, W.form_eq (fin _), W.form_eq (fin _), W.form_eq (Class.inf _ (fin _) (by in_class))] at this

theorem exact (H x) : W.Exact x (y.div H) := by
  convert y.exact_restrict (H := H) .top (by simp) x; exact LPoint.ext (by simp)

variable {y}

namespace Invariant

theorem fin (h : y.Invariant G) (x) : W.Fin x G := W.fin_of_neutral (h.neutral x)

protected theorem top : y.Invariant ⊤ := ⟨by simp, fun _ => .top⟩
protected theorem bot : y.Invariant ⊥ := ⟨by simp, fun _ => .bot⟩

protected theorem inf (h : y.Invariant G) (h' : y.Invariant G') : y.Invariant (G ⊓ G') := ⟨fun x => Class.inf _ (h.1 x) (h'.1 x), fun H => (h.2 H).inf (h'.2 H)⟩
protected theorem sup (h : y.Invariant G) (h' : y.Invariant G') : y.Invariant (G ⊔ G') := ⟨fun x => Class.sup _ (h.1 x) (h'.1 x), fun H => (h.2 H).sup (h'.2 H)⟩

theorem exact (h : y.Invariant G) (H x) : W.Exact x ((y.div H).restrict (h.preserves H)) := y.exact_restrict _ h.fin x

theorem ht_subquot (h : y.Invariant G) (h' : y.Invariant G') (l : G ≤ G') (b : Subbundle A) (H x) :
    W.ht x (y.div H A ⊓ G'.pow ι ⊔ G.pow ι) + W.ht x (y.div H A ⊓ G.pow ι) = W.ht x (y.div H A ⊓ G'.pow ι) := by
  have e := y.form_ext (h.2 H) (fun x v s => W.bil_sup_add_inf s ⟨by simp, fun j => ⟨y.fin_line H j x, y.fin_line H j v⟩⟩ ⟨h.fin x, h.fin v⟩
    ⟨h'.fin x, h'.fin v⟩ l b) x
  have := (y.fin H x).mem A; have := h.fin x; have := h'.fin x
  simpa (disch := in_class) only [Form.add_apply, W.form_eq, W.ht_of_neutral (Class.pow _ (h.1 x)), add_zero] using e

theorem ht_sup_add_inf (h : y.Invariant G) (b : Subbundle A) (H x) :
    W.ht x (y.div H A ⊔ G.pow ι) + W.ht x (y.div H A ⊓ G.pow ι) = W.ht x (y.div H A) := by simpa using h.ht_subquot .top le_top b H x

end Invariant
end FlatSheafReading
end GaussianFoundations.Points.Construction
