import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.MatrixLimits
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.AffineExpressions

noncomputable section
namespace SteinbergForms.Sheets
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree SteinbergRankThree.Bop Lin.Sub

variable [SteinbergRankThree.Datum] {J : Type*} {Ω : J → Lin} [∀ j, Tensor (Ω j)] [∀ j, ValuedField (Ω j)] {R : Type} [Ring R] (φ : ∀ j, R →+* Bop (Ω j))
  {α β γ ι κ : Type} [Fintype α] [Fintype β] [Fintype γ] [Finite ι] [Finite κ]

def IsMatrix (f : ∀ j, (Ω j).Map β α) : Prop := ∃ A : Matrix α β R, ∀ j, toMap (A.map (φ j)) = f j

def IsExpr (E : ∀ j, (Ω j).Sub ι) : Prop :=
  ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β) (f : ∀ j, (Ω j).Map β α) (p : Mat β ι), IsMatrix φ f ∧ ∀ j, E j = (f j).ker.map p

variable {φ}

def both {L : Lin} (f : L.Map γ α) (g : L.Map γ β) : L.Map γ (α ⊕ β) := (Lin.Map.ofMat (.pair 1 0)).comp f + (Lin.Map.ofMat (.pair 0 1)).comp g
omit [SteinbergRankThree.Datum] in
@[simp] theorem both_apply {L : Lin} (f : L.Map γ α) (g : L.Map γ β) (x) : both f g x = Sum.elim (f x) (g x) := by ext (_ | _) <;> simp [both]
omit [SteinbergRankThree.Datum] in
theorem both_eq_zero {L : Lin} {f : L.Map γ α} {g : L.Map γ β} {x} : both f g x = 0 ↔ f x = 0 ∧ g x = 0 := by simp [funext_iff]

omit [SteinbergRankThree.Datum] in
theorem ker_eq_comap {L : Lin} (f : L.Map ι κ) : f.ker = f.graph.comap (.pair 1 0) := by ext; simp [Lin.Map.mem_graph, Pi.zero_def]

namespace IsMatrix
variable {f f' : ∀ j, (Ω j).Map β α}

theorem ofMat (m : Mat β α) : IsMatrix φ fun _ => .ofMat m := ⟨.of fun u v => (m.row u v : ℤ), fun j => by
  ext; simp [toMap_apply, Mat.app, Finsupp.linearCombination_apply, Finsupp.sum_fintype, ← zsmul_one, -zsmul_eq_mul]⟩
theorem add : IsMatrix φ f → IsMatrix φ f' → IsMatrix φ fun j => f j + f' j
  | ⟨A, a⟩, ⟨B, b⟩ => ⟨A + B, fun j => by rw [Matrix.map_add _ (map_add _), toMap_add, a, b]⟩
theorem comp {g : ∀ j, (Ω j).Map γ β} : IsMatrix φ f → IsMatrix φ g → IsMatrix φ fun j => (f j).comp (g j)
  | ⟨A, a⟩, ⟨B, b⟩ => ⟨A * B, fun j => by rw [Matrix.map_mul, toMap_mul, a, b]⟩
protected theorem both {g : ∀ j, (Ω j).Map β γ} (h : IsMatrix φ f) (k : IsMatrix φ g) : IsMatrix φ fun j => both (f j) (g j) :=
  ((ofMat _).comp h).add ((ofMat _).comp k)
theorem ker (h : IsMatrix φ f) : IsExpr φ fun j => (f j).ker := ⟨α, β, ‹_›, ‹_›, f, 1, h, by simp⟩
end IsMatrix

namespace IsExpr
variable {E E' : ∀ j, (Ω j).Sub ι}

theorem congr (h : IsExpr φ E) (e : ∀ j, E j = E' j) : IsExpr φ E' := funext e ▸ h
theorem top : IsExpr φ fun j => (⊤ : (Ω j).Sub ι) := have := Fintype.ofFinite ι; (IsMatrix.ofMat (0 : Mat ι Unit)).ker.congr fun _ => by ext; simp
theorem map (m : Mat ι κ) : IsExpr φ E → IsExpr φ fun j => (E j).map m
  | ⟨α, β, a, b, f, p, h, e⟩ => ⟨α, β, a, b, f, m.comp p, h, fun j => by simp only [e, Lin.Sub.map_map]⟩
theorem comap (m : Mat κ ι) : IsExpr φ E → IsExpr φ fun j => (E j).comap m
  | ⟨_, _, _, _, f, p, h, e⟩ => have := Fintype.ofFinite κ; have := Fintype.ofFinite ι
    (((h.comp (.ofMat .snd)).both (.ofMat (p.comp .snd - m.comp .fst))).ker.map .fst).congr fun j => by
      ext x; rw [mem_map_fst, e]; simp [-both_apply, both_eq_zero, sub_eq_zero, Lin.Sub.Rel]
theorem inf : IsExpr φ E → IsExpr φ E' → IsExpr φ fun j => E j ⊓ E' j
  | ⟨_, _, _, _, f, p, h, e⟩, k => let ⟨_, _, _, _, g, q, k, e'⟩ := k.comap p
    ((k.both (h.comp (.ofMat q))).ker.map (p.comp q)).congr fun j => by
      have := SetLike.ext_iff.1 (e' j)
      ext x; simp [-both_apply, both_eq_zero, e] at this ⊢; grind
theorem graph (a : R) : IsExpr φ fun j => (φ j a).val.graph :=
  have h : IsMatrix φ fun j => (φ j a).val := ⟨.of fun _ _ => a, by simp⟩
  ((h.comp (.ofMat .fst)).add (.ofMat (-.snd))).ker.congr fun j => by ext; simp [Lin.Map.mem_graph, add_neg_eq_zero]
theorem prod {E' : ∀ j, (Ω j).Sub κ} (h : IsExpr φ E) (k : IsExpr φ E') : IsExpr φ fun j => (E j).prod (E' j) := (h.comap _).inf (k.comap _)

theorem exists_test (m : Mat ι κ) : IsExpr φ E → ∃ (α β γ : Type) (_ : Fintype α) (_ : Fintype β) (_ : Fintype γ) (A : Matrix α γ R) (B : Matrix β γ R), ∀ j,
    rk ((E j).map m) = rk (toMap (A.map (φ j))).range - rk (toMap (B.map (φ j))).range ∧
    ((∀ a, ‖φ j a‖ ≤ 1) → ∀ θ > 0, matLen (A.map (φ j)) θ / θ ≤ test θ m (E j) + rk (toMap (B.map (φ j))).range)
  | ⟨α, β, _, _, f, p, h, e⟩ => by
    have := Fintype.ofFinite κ
    obtain ⟨⟨A, a⟩, B, b⟩ := And.intro (h.both (.ofMat (m.comp p))) h
    refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, A, B, fun j => ⟨?_, fun n θ q => ?_⟩⟩
    · have x := rk_exact (m.comp p) (f j).ker
      rw [show (f j).ker ⊓ ker (m.comp p) = (toMap (A.map (φ j))).ker by ext; simp [a, -both_apply, both_eq_zero], ← Lin.Sub.map_map, ← e] at x
      rw [b]; linarith [(toMap (A.map (φ j))).rk_ker_add_range, (f j).rk_ker_add_range]
    · rw [div_le_iff₀' q, mul_add, mul_test _ _ q, b]
      refine (len_act_le_add (g := both (f j) (0 : (Ω j).Map β κ)) (h := toMap (A.map (φ j))) (f := m.comp p) (.pair 0 1)
        (fun x z => by simp [a, (both_eq_zero.1 z).1, Pi.zero_def]) (act_toMap_le (t := 0) (by simp [n])) q.le).trans ?_
      have k : (both (f j) (0 : (Ω j).Map β κ)).ker = (f j).ker := by ext; simp [-both_apply, both_eq_zero]
      have r := (both (f j) (0 : (Ω j).Map β κ)).rk_ker_add_range.trans (f j).rk_ker_add_range.symm
      rw [k, add_right_inj] at r
      rw [← Lin.Sub.map_map, sub_zero, e, k, r]
      exact add_le_add_left (len_mono_left (Lin.Sub.map_mono _ (lat_map_le ..)) _ (within_ball (map_le_ball m inf_le_right) _)) _

theorem apply {i k : J} {F : SubField (Ω i)} (τ : PartialFieldEmb F (Ω k)) (H : ∀ a, F (φ i a).val.graph ∧ τ (φ i a).val.graph = (φ k a).val.graph) :
    IsExpr φ E → F (E i) ∧ τ (E i) = E k
  | ⟨α, β, _, _, f, p, ⟨A, a⟩, e⟩ => by
    obtain ⟨m, t⟩ := toMap_induction (Ω := Ω) (fun f => F (f i).graph ∧ τ (f i).graph = (f k).graph) (fun m => by simp [Lin.Map.graph_ofMat])
      (fun a b => by simp [Lin.Map.graph_comp, a, b, Class.relComp]) (fun a b => by simp [Lin.Map.graph_prod, a, b, Class.relProd]) (fun j => A.map (φ j)) fun _ _ => H _
    simp only [a] at m t
    simp [e, ker_eq_comap, m, t, Class.map, Class.comap]

end IsExpr
end SteinbergForms.Sheets
