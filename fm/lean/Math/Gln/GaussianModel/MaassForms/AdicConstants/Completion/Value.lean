import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps
import Gln.GaussianModel.MaassForms.RichFields.Point

noncomputable section
namespace Maass.Adic
open Filter GaussianFoundations GaussianFoundations.Galois Lin.Sub

section
variable {L k : Lin} [Ranked L] [Ranked k] {x : Spec L k} {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] {f : L.Map ι κ} {f' : k.Map ι κ}

private theorem value_ofMat (m : Mat ι κ) : x (Lin.Map.ofMat m).graph = (Lin.Map.ofMat m).graph := by
  simp only [Lin.Map.graph_ofMat, x.map_relOfMat]

private theorem value_prod {g : L.Map μ ν} {g'} (e : x f.graph = f'.graph) (e' : x g.graph = Lin.Map.graph g') : x (f.prod g).graph = (f'.prod g').graph := by
  rw [Lin.Map.graph_prod]
  refine x.eq_of_le ?_ (by simp [← Lin.Map.graph_prod])
  rw [Lin.Map.graph_prod, ← e, ← e']
  exact (x.inf_le ..).trans (inf_le_inf (x.comap_le ..) (x.comap_le ..))

private theorem value_comp {g : L.Map κ μ} {g'} (e' : x g.graph = Lin.Map.graph g') (e : x f.graph = f'.graph) : x (g.comp f).graph = (g'.comp f').graph := by
  have q {L : Lin} (g : L.Map κ μ) (f : L.Map ι κ) : (g.comp f).graph = ((Lin.Map.ofMat 1).prod g).image f.graph := by
    refine le_antisymm (fun y h => Lin.Map.mem_image.2 ⟨Sum.elim (y ∘ .inl) (f (y ∘ .inl)), ?_⟩) (Lin.Map.image_le_iff.2 fun y h => ?_)
    · simpa [Lin.Map.mem_graph, funext_iff, Function.comp_def] using h
    · simp_all [Lin.Map.mem_graph]
  refine x.eq_of_ge ?_ (by simp)
  rw [q, q, ← e]; exact x.image_le (value_prod (value_ofMat 1) e') _

private theorem value_pair {g : L.Map ι μ} {g'} (e : x f.graph = f'.graph) (e' : x g.graph = Lin.Map.graph g') : x (f.pair g).graph = (f'.pair g').graph :=
  value_comp (value_prod e e') (value_ofMat _)

end

variable {L k : Lin} [Tensor L] [Tensor k] {𝒱 : Ultrafilter ℕ} (hat : Point (FieldUltrapower 𝒱 L) k)

def Reduces (f : ℕ → L.Map Unit Unit) (g : k.Map Unit Unit) : Prop := hat (ultralimitMap 𝒱 f).graph = g.graph

namespace Reduces
variable {hat} {f f' : ℕ → L.Map Unit Unit} {g g' : k.Map Unit Unit}

theorem unique (h : Reduces hat f g) (h' : Reduces hat f g') : g = g' := Lin.Map.graph_injective (h.symm.trans h')

theorem congr (h : Reduces hat f g) (e : ∀ m, f m = f' m) : Reduces hat f' g := funext e ▸ h

theorem ofMat (m : Mat Unit Unit) : Reduces hat (fun _ => .ofMat m) (.ofMat m) := by rw [Reduces, ultralimitMap_ofMat]; exact value_ofMat m

theorem zero : Reduces hat (fun _ => 0) 0 := by simpa using ofMat (hat := hat) 0

theorem one : Reduces hat (fun _ => 1) 1 := by simpa using ofMat (hat := hat) 1

theorem mul (h : Reduces hat f g) (h' : Reduces hat f' g') : Reduces hat (fun m => f m * f' m) (g * g') := by
  simpa only [Reduces, Lin.Map.mul_eq_comp, ultralimitMap_comp] using value_comp h h'

theorem add (h : Reduces hat f g) (h' : Reduces hat f' g') : Reduces hat (fun m => f m + f' m) (g + g') := by
  have : (ultralimitMap 𝒱 fun m => (f m).prod (f' m)) = (ultralimitMap 𝒱 f).prod (ultralimitMap 𝒱 f') :=
    Lin.Map.graph_injective (by simp only [← ultralimit_graph, Lin.Map.graph_prod, ultralimit_relProd])
  simpa only [Reduces, Lin.Map.add_eq, Lin.Map.pair, ultralimitMap_comp, ultralimitMap_ofMat, this] using value_comp (value_ofMat (.fst + .snd)) (value_pair h h')

theorem sum {α : Type*} (s : Finset α) {f : α → ℕ → L.Map Unit Unit} {g : α → k.Map Unit Unit} (h : ∀ a, Reduces hat (f a) (g a)) :
    Reduces hat (fun m => ∑ a ∈ s, f a m) (∑ a ∈ s, g a) := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons a s _ i => simpa only [Finset.sum_cons] using (h a).add i

theorem cancel (h : Reduces hat (fun m => f m * f' m) (g * g')) (h' : Reduces hat f' g') (u : IsUnit g') : Reduces hat f g := by
  refine hat.eq_of_ge (fun y m => ?_) (by simp)
  obtain ⟨z, e⟩ := (Lin.Map.isUnit_iff.1 u).2 fun i => y (.inl i)
  have := hat.le_preimage (X := ⊤) (Y := (ultralimitMap 𝒱 f).graph) (value_pair h' h) fun y _ => by
    simp only [Lin.Map.mul_eq_comp, ultralimitMap_comp]; simp [Lin.Map.mem_graph]
  convert Lin.Map.mem_preimage.1 (@this z (by simp))
  ext (i | i) <;> simp [e, Lin.Map.mem_graph.1 m]

theorem perm {p} (h : Reduces hat f g) (h' : Reduces hat f' g') (e : ∀ m, perm p (f m).graph = (f' m).graph) : perm p g.graph = g'.graph := by
  rw [← h, ← h', ← hat.map_perm]; simp only [← ultralimit_graph, ← ultralimit_perm, e]

end Reduces

variable (k) in
def Scalars : Type := (On (L := k) ∅).subring Unit

namespace Scalars

private theorem indep {ι κ : Type} [Finite ι] [Finite κ] {X : k.Sub ι} (h : On ∅ X) (Y : k.Sub κ) : rk (X.tens Y) = rk X * rk Y :=
  Tensor.rk_tens h (by simpa using on_univ Y)

theorem commute_of_on {c : k.Map Unit Unit} (h : (On ∅).HasMap c) (g) : Commute c g := by
  have : (c.graph.tens g.graph).map (.pull fun u : Unit => (.inl u, .inl ())) = ⊤ := eq_of_le_of_rk_le le_top <| by
    rw [rk_map_eq fun x m z => ?_, indep h]; simp
    simp only [mem_tens, Lin.Map.mem_graph, Mat.pull_app] at m z
    have a (j) : (fun u => x (.inl u, j)) = 0 := by
      obtain _ | _ := j
      exacts [z, (m.2 (.inl ())).symm.trans ((congrArg g z).trans (map_zero g))]
    ext ⟨u | u, j⟩
    exacts [congrFun (a j) u, by simpa [a] using congrFun (m.1 j).symm u]
  refine Lin.Map.ext fun y => ?_
  obtain ⟨x, m, rfl⟩ := mem_map.1 (this.ge (mem_top (x := y)))
  simp only [mem_tens, Lin.Map.mem_graph, Mat.pull_app] at m ⊢
  exact ((congrArg c (m.2 (.inl ()))).trans (m.1 (.inr ()))).trans ((congrArg g (m.1 (.inl ()))).trans (m.2 (.inr ()))).symm

instance instCommRing : CommRing (Scalars k) where
  __ := (inferInstance : Ring ((On (L := k) ∅).subring Unit))
  mul_comm c d := Subtype.ext (commute_of_on c.2 d.1)

def val : Scalars k →+* k.Map Unit Unit := Subring.subtype _

theorem val_injective : Function.Injective (val (k := k)) := Subtype.val_injective

theorem on_val (c : Scalars k) : (On ∅).HasMap (val c) := c.2

theorem commute (c : Scalars k) (g) : Commute (val c) g := commute_of_on c.2 g

def lift {A : Type*} [Ring A] (f : A →+* k.Map Unit Unit) (h : ∀ a, (On ∅).HasMap (f a)) : A →+* Scalars k := f.codRestrict ((On ∅).subring Unit) h

@[simp] theorem val_lift {A : Type*} [Ring A] (f : A →+* k.Map Unit Unit) (h a) : val (lift f h a) = f a := rfl

instance instNontrivial : Nontrivial (Scalars k) := ⟨0, 1, fun e => by simpa [Lin.Map.range] using congrArg (fun c => rk (val c).range) e⟩

instance instField : Field (Scalars k) := .ofIsUnitOrEqZero fun c => by
  have o : On ∅ (val c).range := (on_val c).image (by simp)
  have e := indep o (val c).range
  rw [show (val c).range.tens (val c).range = (val c).range.left Unit by ext; simp only [mem_tens, mem_left]; exact and_self_iff, rk_left] at e
  obtain e | e : 1 = rk (val c).range ∨ (val c).range = ⊥ := by simpa using mul_eq_mul_right_iff.1 e
  · have s := (val c).surjective_iff.2 (eq_of_le_of_rk_le le_top (by simp [← e]))
    have b : Function.Bijective (val c) := ⟨((val c).injective_iff_surjective rfl).2 s, s⟩
    exact .inl (.of_mul_eq_one (⟨_, (on_val c).inv b⟩ : (On (L := k) ∅).subring Unit) (Subtype.ext ((val c).comp_inv b)))
  · exact .inr (val_injective (Lin.Map.ext fun x => mem_bot.1 (e.le (by simp))))

end Scalars
end Maass.Adic
