import Gln.GaussianModel.RationalPoints.Elliptic.Subbundles

noncomputable section
namespace GaussianFoundations.Points
open Module Variety
variable {k : Type} [Field k] [Ground k] {ι κ μ α X Y Z V V' : Type} [Finite ι] [Finite κ] [Finite μ] [Finite α] [Variety k X] [Variety k Y] [Variety k Z]
  [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'] {E E' G : X → Submodule k (ι → k)} {F : X → Submodule k (κ → k)}

namespace PrePoint
variable (P : PrePoint X V) {x : ι → V}

omit [Ground k] in
@[ext] theorem ext {P Q : PrePoint X V} (h : ∀ (ι : Type) [Finite ι] (E : X → Submodule k (ι → k)), Subbundle E → P E = Q E) : P = Q := by
  have e : @P.pull = @Q.pull := by
    funext ι _ E
    by_cases b : Subbundle E
    exacts [h ι E b, by rw [P.junk b, Q.junk b]]
  have b : P.base = Q.base := by
    ext v; simpa using SetLike.ext_iff.1 (congrFun₃ e Unit inferInstance fun _ => ⊤) fun _ => v
  cases P; cases Q; congr

omit [Ground k] in
theorem mono (h : Subbundle E) (h' : Subbundle E') (l : ∀ p, E p ≤ E' p) : P E ≤ P E' := fun x m => by
  simpa using P.maps (scalarMatrixOf k fun x => x) h h' (fun p v m => by simpa using l p m) m

theorem mem_base (m : x ∈ P E) (i) : x i ∈ P.base := by
  by_cases h : Subbundle E
  · exact P.mem_top.1 (P.mono h (.const ⊤) (by simp) m) i
  · simp_all [P.junk h]

omit [Ground k] in
theorem mem_inter (f : Matrix κ ι k) (h : Subbundle E) (h' : Subbundle F) (b : Subbundle G) (e : ∀ p v, v ∈ G p ↔ v ∈ E p ∧ act f v ∈ F p) :
    x ∈ P G ↔ x ∈ P E ∧ act f x ∈ P F :=
  ⟨fun m => ⟨P.mono b h (fun p v m => ((e p v).1 m).1) m, P.maps f b h' (fun p v m => ((e p v).1 m).2) m⟩, fun m => P.inter f h h' b e m.1 m.2⟩

theorem mem_comap (f : Matrix κ ι k) (h : Subbundle F) (b : Subbundle G) (e : ∀ p v, v ∈ G p ↔ act f v ∈ F p) :
    x ∈ P G ↔ (∀ i, x i ∈ P.base) ∧ act f x ∈ P F := by simpa using P.mem_inter (x := x) f (.const ⊤) h b (by simpa)

theorem mem_ker (f : Matrix κ ι k) (h : Subbundle E) (b : Subbundle G) (e : ∀ p v, v ∈ G p ↔ v ∈ E p ∧ act f v = 0) :
    x ∈ P G ↔ x ∈ P E ∧ act f x = 0 := by simpa using P.mem_inter (x := x) f h (.const ⊥) b (by simpa)

omit [Ground k] in
theorem inf_eq (h : Subbundle E) (h' : Subbundle E') (b : Subbundle fun p => E p ⊓ E' p) : P (fun p => E p ⊓ E' p) = P E ⊓ P E' := by
  ext x; simpa using P.mem_inter (x := x) (scalarMatrixOf k fun x => x) h h' b (by simp)

theorem apply_submoduleDirectSum (h : Subbundle E) (h' : Subbundle F) : P (fun p => submoduleDirectSum (E p) (F p)) = submoduleDirectSum (P E) (P F) := by
  have b := h.subbundle_directSum h'
  refine le_antisymm (fun x m => mem_submoduleDirectSum.2 ⟨?_, ?_⟩) fun x m => ?_
  · simpa using P.maps (Mat.fst.toK k) b h (by simp +contextual) m
  · simpa using P.maps (Mat.snd.toK k) b h' (by simp +contextual) m
  · convert add_mem (P.maps (Mat.inl.toK k) h b (by simp +contextual [← Pi.zero_def]) (mem_submoduleDirectSum.1 m).1)
      (P.maps (Mat.inr.toK k) h' b (by simp +contextual [← Pi.zero_def]) (mem_submoduleDirectSum.1 m).2)
    ext (i | i) <;> simp

theorem apply_dpi {E : α → X → Submodule k (ι → k)} (h : ∀ a, Subbundle (E a)) : P (fun p => familySum₂ (E · p)) = familySum₂ fun a => P (E a) := by
  classical
  have b := Subbundle.subbundle_familySum h
  have := Fintype.ofFinite α
  refine le_antisymm (fun x m => mem_piSubmodule.2 fun a => ?_) fun x m => ?_
  · simpa using P.maps ((Mat.pull (a, ·)).toK k) b (h a) (by simp +contextual) m
  · convert sum_mem (t := .univ) fun a _ => P.maps (scalarMatrixOf k fun x (i : α × ι) => if i.1 = a then x i.2 else 0) (h a) b
      (fun p v m => mem_piSubmodule.2 fun c => by by_cases e : c = a <;> simp [e, m, ← Pi.zero_def]) (mem_piSubmodule.1 m a)
    ext; simp

theorem tensor_eq (h : Subbundle E) (h' : Subbundle F) : P (fun p => tensor (E p) (F p)) = tensor (P E) (P F) := by
  ext x
  rw [P.mem_inter ((Mat.pull Prod.swap).toK k) (.subbundle_familySum fun _ : ι => h') (.subbundle_familySum fun _ : κ => h) (h.tensor h') (by simp [and_comm]),
    P.apply_dpi fun _ => h, P.apply_dpi fun _ => h']
  simp [and_comm]

open Classical in
def map (φ : X → Y) (m : Morphism φ := by fun_prop) : PrePoint Y V where
  base := P.base
  pull E := if Subbundle E then P fun p => E (φ p) else ⊥
  junk h := by simp [h]
  mem_top := by simp
  bot := by simp
  maps f E F h h' l x := by simpa only [h, h', ite_true] using P.maps f (m.pull h) (m.pull h') fun p => l _
  inter f E G F h h' b e x := by simpa only [h, h', b, ite_true] using P.inter f (m.pull h) (m.pull h') (m.pull b) fun p => e _

end PrePoint

namespace VPoint
variable (P : VPoint X V)

omit [Ground k] in
@[ext] theorem ext {P Q : VPoint X V} (h : ∀ (ι : Type) [Finite ι] (E : X → Submodule k (ι → k)), Subbundle E → P E = Q E) : P = Q := by
  have := PrePoint.ext h
  cases P; cases Q; congr

omit [Ground k] in
theorem image_eq (f : Matrix κ ι k) (h : Subbundle E) (h' : Subbundle F) (e : ∀ p, (E p).map (actₗ k f) = F p) : P F = (P E).map (actₗ V f) :=
  le_antisymm (fun _ => P.onto f h h' e) (Submodule.map_le_iff_le_comap.2 fun _ => P.maps f h h' fun p v m => e p ▸ ⟨v, m, rfl⟩)

theorem sup_eq (h : Subbundle E) (h' : Subbundle E') (b : Subbundle fun p => E p ⊔ E' p) : P (fun p => E p ⊔ E' p) = P E ⊔ P E' := by
  have e {V : Type} [AddCommGroup V] [Module k V] (A B : Submodule k (ι → V)) : (submoduleDirectSum A B).map (actₗ V ((Mat.fst + Mat.snd).toK k)) = A ⊔ B := by
    ext z
    simp only [Submodule.mem_sup, Submodule.mem_map, actₗ_apply, act_toK, Mat.pull_app, Mat.add_app]
    exact ⟨fun ⟨x, h, e⟩ => ⟨_, h.1, _, h.2, e⟩, fun ⟨x, hx, y, hy, h⟩ => ⟨Sum.elim x y, ⟨hx, hy⟩, h⟩⟩
  rw [P.image_eq _ (h.subbundle_directSum h') b fun _ => e _ _, P.apply_submoduleDirectSum h h', e]

def map (φ : X → Y) (m : Morphism φ := by fun_prop) : VPoint Y V where
  toPrePoint := P.toPrePoint.map φ
  onto f E F h h' e y := by simpa only [PrePoint.map, h, h', ite_true] using P.onto f (m.pull h) (m.pull h') fun p => e _

@[simp] theorem map_apply {φ : X → Y} (m : Morphism φ) {E : Y → Submodule k (ι → k)} (h : Subbundle E) : P.map φ m E = P fun p => E (φ p) := by
  simp [map, PrePoint.map, h]

@[simp] theorem map_base {φ : X → Y} (m : Morphism φ) : (P.map φ).base = P.base := rfl
@[simp] theorem map_id : P.map (fun p => p) = P := ext fun _ _ _ h => P.map_apply _ h
@[simp] theorem map_map {φ : X → Y} {ψ : Y → Z} (m : Morphism φ) (m' : Morphism ψ) : (P.map φ).map ψ = P.map fun p => ψ (φ p) :=
  ext fun _ _ _ h => by rw [map_apply _ _ h, map_apply _ _ h, map_apply _ _ (m'.pull h)]

end VPoint
end GaussianFoundations.Points
