import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction.GaussianMixingBounds
open Finset Lin.Sub Recording GaussianFoundations.Flag Maass
variable {L L' : Lin} [World L] [World L'] {C : ℝ} {n : ℕ} {P ι κ : Type} [Fintype P] [Finite ι] [Finite κ] (Q : Partition L P) (φ : Emb L L')

def component (a : P) : L.M →+ L.M := .mk' (fun x => proj Q a (fun _ : Unit => x) ()) fun x y => congrFun (map_add (proj Q a) (fun _ => x) fun _ => y) ()

theorem component_mem (a x) : (fun _ => component Q a x) ∈ Q a := mem_pow.1 (proj_mem Q a fun _ : Unit => x) ()

theorem sum_component (x) : ∑ a, component Q a x = x := by simpa [component] using congrFun (sum_proj Q fun _ : Unit => x) ()

theorem proj_eq_component (a) (x : ι → L.M) : proj Q a x = fun i => component Q a (x i) := by
  classical
  conv_lhs => rw [show x = ∑ a, fun i => component Q a (x i) by ext; simp [sum_component]]
  simp [fun b => proj_apply Q (a := a) (mem_pow.2 fun i => component_mem Q b (x i))]

def table (f : P → Mat ι κ) : L.Map ι κ := op Q fun a => .ofMat (f a)

theorem table_apply (f : P → Mat ι κ) (x) : table Q f x = fun j => ∑ a, (f a).app (fun i => component Q a (x i)) j := by
  ext; simp [table, op, proj_eq_component]

theorem app_mem_pow (f : Mat ι κ) {X : L.Sub Unit} {x} (h : x ∈ X.pow ι) : f.app x ∈ X.pow κ := mem_pow.2 fun j => by
  have := f.app_natural (X.group.comap (Pi.constAddMonoidHom Unit L.M)).subtype (fun i => ⟨x i, mem_pow.1 h i⟩) j
  exact (show f.app x j = _ from this) ▸ Subtype.prop (p := fun y => (fun _ => y) ∈ X) _

theorem graph_table (f : P → Mat ι κ) : (table Q f).graph = Q.mix fun a => relOfMat (f a) := by
  simp only [← Lin.Map.graph_ofMat]
  refine le_antisymm (fun v h => ?_) (Q.mix_le_iff'.2 fun a v h => Lin.Map.mem_graph.2 ?_)
  · let x a := proj Q a fun i => v (.inl i)
    have e : v = ∑ a, Sum.elim (x a) ((f a).app (x a)) := by
      ext (i | j)
      · simpa using congrFun (sum_proj Q fun i => v (.inl i)).symm i
      · simpa [table, op] using congrFun (Lin.Map.mem_graph.1 h).symm j
    rw [e]
    refine sum_mem fun a _ => Q.inf_le_mix _ a (mem_inf.2 ⟨Lin.Map.mem_graph.2 rfl, mem_pow.2 ?_⟩)
    rintro (i | j)
    exacts [mem_pow.1 (proj_mem Q a _) i, mem_pow.1 (app_mem_pow (f a) (proj_mem Q a _)) j]
  · exact (op_apply Q _ (mem_pow.2 fun i => mem_pow.1 h.2 (.inl i))).trans (Lin.Map.mem_graph.1 h.1)

theorem image_table (f : P → Mat ι κ) (X) : φ ((table Q f).image X) = (table (Q.image φ) f).image (φ X) := by
  simp [Lin.Map.image, graph_table, relImage, Q.map_mix, relOfMat]

theorem injective_table {f : P → Mat ι κ} (h : ∀ a, Function.Injective ((f a).app (M := L.M))) : Function.Injective (table Q f) :=
  (injective_iff_map_eq_zero _).2 fun x e => (sum_proj Q x).symm.trans <| sum_eq_zero fun a _ => (injective_iff_map_eq_zero _).1 (h a) _ <|
    Q.eq_zero_of_sum (fun a => app_mem_pow (f a) (proj_mem Q a x)) (by simpa [table, op] using e) a

def _root_.GaussianFoundations.Points.HardFlag.image (h : HardFlag L C n) (k : ∀ {X : L.Sub Unit}, Neutral X → Neutral (φ X)) : HardFlag L' C n :=
  have c (π x) : component h.partition π x = h.proj π x := by
    conv_lhs => rw [← h.sum_proj x]
    simp [component, fun σ => proj_apply h.partition (a := π) (mem_pow.2 fun _ : Unit => h.proj_mem σ x), ite_apply, -AddMonoidHom.mk'_apply]
    simp [fun σ => proj_apply h.partition (a := π) (mem_pow.2 fun _ : Unit => h.proj_mem σ x), ite_apply]
  { R := h.R
    le := h.le
    H π := φ (h.H π)
    const π := k (h.const π)
    direct := by simpa using h.direct
    proj := component (h.partition.image φ)
    proj_mem := component_mem (h.partition.image φ)
    sum_proj := sum_component _
    F := h.F.map (.ofEmb φ)
    const_F u := k (h.const_F u)
    finite := (Set.Finite.image (φ ·) h.finite).subset (Set.range_comp (φ ·) h.F).le
    levels := h.levels.map _
    bits A' B' a b := by
      let f (π : Equiv.Perm (Fin h.R)) : Mat (Fin h.R → Bool) (Fin h.R → Bool) := .pull (· ∘ π)
      have i {L : Lin} [World L] (Q : Partition L _) := injective_table Q (f := f) fun π x y k => funext fun b => by
        simpa [f, Function.comp_assoc] using congrFun k (b ∘ π.symm)
      let T := table h.partition f
      let A := h.F.map (powMap (Fin h.R → Bool))
      let B := A.map (.ofRk T.image (fun _ _ => T.image_mono) (eq_of_le_of_rk_le le_top (T.rk_image_eq _ (i _)).ge) (T.rk_image_eq · (i _)))
      have d := h.bits A B (fun _ => rfl) fun u x => by
        convert (Lin.Map.mem_image.trans ((i h.partition).mem_set_image (s := A u) (a := x))).symm using 2 <;> first | rfl | simp [table_apply, f, c]
      obtain rfl : A' = A.map (.ofEmb φ) := Flag.ext fun u => by simp [a, A]
      obtain rfl : B' = B.map (.ofEmb φ) := Flag.ext fun u => by
        refine .trans (Lin.Sub.ext fun y => ?_) (image_table _ φ f (A u)).symm
        have top := eq_of_le_of_rk_le le_top (Lin.Map.rk_image_eq _ ⊤ (i (h.partition.image φ))).ge
        obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 (top.ge (mem_top (x := y)))
        refine .trans ?_ (Lin.Map.mem_image.trans (i _).mem_set_image).symm
        simpa [table_apply, f] using (b u x).symm
      rwa [(Map.isEmb_ofEmb φ).d2]
    lowers i j u x m := by
      let f (π : Equiv.Perm (Fin h.R)) : Mat Unit Unit := if π i = j then 1 else 0
      have e {L : Lin} [World L] (Q : Partition L _) (x) : table Q f x = fun _ => ∑ π with π i = j, component Q π (x ()) := by
        rw [table_apply, sum_filter]; ext; refine sum_congr rfl fun π _ => ?_; simp only [f]; split <;> simp
      have l : (table h.partition f).image (h.F u) ≤ h.F (u - C / √h.R) := Lin.Map.image_le_iff.2 fun x m => by simpa [e, c] using h.lowers i j u x m
      exact (image_table _ φ f _).ge.trans (φ.mono l) (Lin.Map.mem_image.2 ⟨x, m, e ..⟩)
    gap Φ e := by
      have l (f u) : (parts Unit h.partition).label f u = Finset.sup {π | u ≤ f π} h.H := (Summands.label_apply ..).trans (sup_congr rfl fun _ _ => by simp)
      obtain rfl : Φ = fun f => ((parts Unit h.partition).label f).map (.ofEmb φ) := funext fun f => Flag.ext fun u => by simp [e, l]
      simpa only [(Map.isEmb_ofEmb φ).pair] using h.gap _ l }

end GaussianFoundations.Points.Construction.GaussianMixingBounds
