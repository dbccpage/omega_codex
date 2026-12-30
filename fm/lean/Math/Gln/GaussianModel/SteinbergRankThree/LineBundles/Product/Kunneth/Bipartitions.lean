import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Kunneth.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.HalfSpacesTori

noncomputable section
namespace SteinbergRankThree.Bundles
open Half Lam

variable [Datum] [TatePeriod] {A A₁ A₂ B B₁ B₂ : Type} [Fintype A] [Fintype A₁] [Fintype A₂] [Fintype B] [Fintype B₁] [Fintype B₂]

@[simps] def Pt.factors (u : A₁ ⊕ A₂ ≃ A) (v : B₁ ⊕ B₂ ≃ B) :
    Factors (Pt A B) (ProductGroup A B) (Tr A B) (Pt A₁ B₁) (ProductGroup A₁ B₁) (Tr A₁ B₁) (Pt A₂ B₂) (ProductGroup A₂ B₂) (Tr A₂ B₂) where
  leaf.fst z := Pt.mk (fun a => z.x (u (.inl a))) fun b => z.y (v (.inl b))
  leaf.snd z := Pt.mk (fun a => z.x (u (.inr a))) fun b => z.y (v (.inr b))
  leaf.pair z w := Pt.mk (fun a => (u.symm a).elim z.x w.x) fun b => (v.symm b).elim z.y w.y
  leaf.fst_pair _ _ := Pt.ext (by simp) (by simp)
  leaf.snd_pair _ _ := Pt.ext (by simp) (by simp)
  leaf.pair_eta _ := Pt.ext (u.surjective.forall.2 (by simp)) (v.surjective.forall.2 (by simp))
  leaf.isFn_fst := Pt.isFn_mk (fun _ => Pt.isFn_x _) fun _ => Pt.isFn_y _
  leaf.isFn_snd := Pt.isFn_mk (fun _ => Pt.isFn_x _) fun _ => Pt.isFn_y _
  leaf.isFn_pair := Pt.isFn_mk (fun a => by cases u.symm a; exacts [(Pt.isFn_x _).comp isFn_fst, (Pt.isFn_x _).comp isFn_snd])
    fun b => by cases v.symm b; exacts [(Pt.isFn_y _).comp isFn_fst, (Pt.isFn_y _).comp isFn_snd]
  leaf.mem_region := by simp only [Pt.mem_region, u.surjective.forall, v.surjective.forall, Sum.forall]; exact fun {_ _} => and_and_and_comm
  group.fst z := ProductGroup.mk (fun a => z.x (u (.inl a))) fun b => z.y (v (.inl b))
  group.snd z := ProductGroup.mk (fun a => z.x (u (.inr a))) fun b => z.y (v (.inr b))
  group.pair z w := ProductGroup.mk (fun a => (u.symm a).elim z.x w.x) fun b => (v.symm b).elim z.y w.y
  group.fst_pair _ _ := ProductGroup.ext (by simp) (by simp)
  group.snd_pair _ _ := ProductGroup.ext (by simp) (by simp)
  group.pair_eta _ := ProductGroup.ext (u.surjective.forall.2 (by simp)) (v.surjective.forall.2 (by simp))
  base.fst z := Tr.mk (fun a => z.x (u (.inl a))) fun b => z.y (v (.inl b))
  base.snd z := Tr.mk (fun a => z.x (u (.inr a))) fun b => z.y (v (.inr b))
  base.pair z w := Tr.mk (fun a => (u.symm a).elim z.x w.x) fun b => (v.symm b).elim z.y w.y
  base.fst_pair _ _ := Tr.ext (by simp) (by simp)
  base.snd_pair _ _ := Tr.ext (by simp) (by simp)
  base.pair_eta _ := Tr.ext (u.surjective.forall.2 (by simp)) (v.surjective.forall.2 (by simp))
  fst_mul _ _ := ProductGroup.ext (fun _ => rfl) fun _ => rfl
  snd_mul _ _ := ProductGroup.ext (fun _ => rfl) fun _ => rfl
  leaf_fst_smul _ _ := Pt.ext (fun _ => rfl) fun _ => rfl
  leaf_snd_smul _ _ := Pt.ext (fun _ => rfl) fun _ => rfl
  base_fst_smul _ _ := Tr.ext (fun _ => rfl) fun _ => rfl
  base_snd_smul _ _ := Tr.ext (fun _ => rfl) fun _ => rfl
  continuous_fst := continuous_pi fun | .inl _ => Tr.continuous_x _ | .inr _ => Tr.continuous_y _
  continuous_snd := continuous_pi fun | .inl _ => Tr.continuous_x _ | .inr _ => Tr.continuous_y _

variable (A B) in
@[simps] def Pt.kinds : Factors (Pt A B) (ProductGroup A B) (Tr A B) (A → Hs) (A → Γ) (A → G) (B → Clˣ) (B → Period) (B → Odometer) where
  leaf := ⟨⟨Pt.x, Pt.y, Pt.mk, fun _ _ => rfl, fun _ _ => rfl, fun _ => Pt.ext (by simp) (by simp)⟩, isFn_pi fun _ => Pt.isFn_x _,
    isFn_pi fun _ => Pt.isFn_y _, Pt.isFn_mk (fun a => (isFn_apply a).comp isFn_fst) fun b => (isFn_apply b).comp isFn_snd,
    Pt.mem_region.trans (and_congr mem_region_pi.symm mem_region_pi.symm)⟩
  group := ⟨ProductGroup.x, ProductGroup.y, ProductGroup.mk, fun _ _ => rfl, fun _ _ => rfl, fun _ => ProductGroup.ext (by simp) (by simp)⟩
  base := ⟨Tr.x, Tr.y, Tr.mk, fun _ _ => rfl, fun _ _ => rfl, fun _ => Tr.ext (by simp) (by simp)⟩
  fst_mul _ _ := rfl
  snd_mul _ _ := rfl
  leaf_fst_smul _ _ := rfl
  leaf_snd_smul _ _ := rfl
  base_fst_smul _ _ := rfl
  base_snd_smul _ _ := rfl
  continuous_fst := continuous_pi Tr.continuous_x
  continuous_snd := continuous_pi Tr.continuous_y

variable (B) in
@[simps] def Pt.extra (u : A₁ ⊕ A₂ ≃ A) : Factors (Pt A B) (ProductGroup A B) (Tr A B) (Pt A₁ B) (ProductGroup A₁ B) (Tr A₁ B) (A₂ → Hs) (A₂ → Γ) (A₂ → G) where
  leaf.fst z := Pt.mk (fun a => z.x (u (.inl a))) z.y
  leaf.snd z a := z.x (u (.inr a))
  leaf.pair z w := Pt.mk (fun a => (u.symm a).elim z.x w) z.y
  leaf.fst_pair _ _ := Pt.ext (by simp) (by simp)
  leaf.snd_pair _ _ := by simp
  leaf.pair_eta _ := Pt.ext (u.surjective.forall.2 (by simp)) (by simp)
  leaf.isFn_fst := Pt.isFn_mk (fun _ => Pt.isFn_x _) fun _ => Pt.isFn_y _
  leaf.isFn_snd := isFn_pi fun _ => Pt.isFn_x _
  leaf.isFn_pair := Pt.isFn_mk (fun a => by cases u.symm a; exacts [(Pt.isFn_x _).comp isFn_fst, by dsimp only [Sum.elim]; fun_prop])
    fun _ => (Pt.isFn_y _).comp isFn_fst
  leaf.mem_region := by
    intro z R; rw [Pt.mem_region, Pt.mem_region, mem_region_pi, u.surjective.forall, Sum.forall]; exact and_right_comm
  group.fst z := ProductGroup.mk (fun a => z.x (u (.inl a))) z.y
  group.snd z a := z.x (u (.inr a))
  group.pair z w := ProductGroup.mk (fun a => (u.symm a).elim z.x w) z.y
  group.fst_pair _ _ := ProductGroup.ext (by simp) (by simp)
  group.snd_pair _ _ := by simp
  group.pair_eta _ := ProductGroup.ext (u.surjective.forall.2 (by simp)) (by simp)
  base.fst z := Tr.mk (fun a => z.x (u (.inl a))) z.y
  base.snd z a := z.x (u (.inr a))
  base.pair z w := Tr.mk (fun a => (u.symm a).elim z.x w) z.y
  base.fst_pair _ _ := Tr.ext (by simp) (by simp)
  base.snd_pair _ _ := by simp
  base.pair_eta _ := Tr.ext (u.surjective.forall.2 (by simp)) (by simp)
  fst_mul _ _ := ProductGroup.ext (fun _ => rfl) fun _ => rfl
  snd_mul _ _ := rfl
  leaf_fst_smul _ _ := Pt.ext (fun _ => rfl) fun _ => rfl
  leaf_snd_smul _ _ := rfl
  base_fst_smul _ _ := Tr.ext (fun _ => rfl) fun _ => rfl
  base_snd_smul _ _ := rfl
  continuous_fst := continuous_pi fun | .inl _ => Tr.continuous_x _ | .inr _ => Tr.continuous_y _
  continuous_snd := continuous_pi fun _ => Tr.continuous_x _

@[simps] def _root_.SteinbergRankThree.Lam.Halves.power (X : Type) (u : A₁ ⊕ A₂ ≃ A) : Halves (A → X) (A₁ → X) (A₂ → X) :=
  ⟨fun x a => x (u (.inl a)), fun x a => x (u (.inr a)), fun x y a => (u.symm a).elim x y, by simp, by simp,
    fun _ => funext (u.surjective.forall.2 (by simp))⟩

@[simps!] def _root_.SteinbergRankThree.Lam.Factors.power (P Γ H : Type) [Leaf P] [TopologicalSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] (u : A₁ ⊕ A₂ ≃ A) :
    Factors (A → P) (A → Γ) (A → H) (A₁ → P) (A₁ → Γ) (A₁ → H) (A₂ → P) (A₂ → Γ) (A₂ → H) where
  leaf := ⟨.power P u, isFn_pi fun _ => isFn_apply _, isFn_pi fun _ => isFn_apply _,
    isFn_pi fun a => by dsimp only [Halves.power]; cases u.symm a <;> dsimp only [Sum.elim] <;> fun_prop, by simp [u.surjective.forall]⟩
  group := .power Γ u
  base := .power H u
  fst_mul _ _ := rfl
  snd_mul _ _ := rfl
  leaf_fst_smul _ _ := rfl
  leaf_snd_smul _ _ := rfl
  base_fst_smul _ _ := rfl
  base_snd_smul _ _ := rfl
  continuous_fst := continuous_pi fun _ => continuous_apply _
  continuous_snd := continuous_pi fun _ => continuous_apply _

end SteinbergRankThree.Bundles
