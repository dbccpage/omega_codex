import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields
import Gln.GaussianModel.MaassForms.RichFields.Point
import Gln.GaussianModel.MaassForms.RichFields.Complement

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology
variable {I ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] {𝒰 : Ultrafilter I} {K K' : I → Lin} {L L' : Lin}
  [∀ i, Tensor (K i)] [∀ i, Tensor (K' i)] {F : ∀ i, SubField (K i)}

section
variable (R : ∀ i, (K i).Sub (ι ⊕ κ)) (T : ∀ i, (K i).Sub (κ ⊕ μ)) (R' : ∀ i, (K i).Sub (μ ⊕ ν)) (X : ∀ i, (K i).Sub ι) (Y : ∀ i, (K i).Sub κ)
  (Φ : ∀ i, (K i).Sub (ι ⊕ Unit)) [HasLim R] [HasLim T] [HasLim R'] [HasLim X] [HasLim Y] [HasLim Φ]

protected instance HasLim.relImage : HasLim fun i => (R i).relImage (X i) := .natural₂ R X relImage (by simp)
@[simp] theorem ultralimit_relImage : ulim 𝒰 (fun i => (R i).relImage (X i)) = (ulim 𝒰 R).relImage (ulim 𝒰 X) :=
  (ultralimit_natural₂ 𝒰 R X relImage (by simp)).2

protected instance HasLim.relPreimage : HasLim fun i => (R i).relPreimage (Y i) := .natural₂ R Y relPreimage (by simp)
@[simp] theorem ultralimit_relPreimage : ulim 𝒰 (fun i => (R i).relPreimage (Y i)) = (ulim 𝒰 R).relPreimage (ulim 𝒰 Y) :=
  (ultralimit_natural₂ 𝒰 R Y relPreimage (by simp)).2

protected instance HasLim.relComp : HasLim fun i => (T i).relComp (R i) := .natural₂ T R relComp (by simp)
@[simp] theorem ultralimit_relComp : ulim 𝒰 (fun i => (T i).relComp (R i)) = (ulim 𝒰 T).relComp (ulim 𝒰 R) :=
  (ultralimit_natural₂ 𝒰 T R relComp (by simp)).2

protected instance HasLim.relProd : HasLim fun i => (R i).relProd (R' i) := .natural₂ R R' relProd (by simp)
@[simp] theorem ultralimit_relProd : ulim 𝒰 (fun i => (R i).relProd (R' i)) = (ulim 𝒰 R).relProd (ulim 𝒰 R') :=
  (ultralimit_natural₂ 𝒰 R R' relProd (by simp)).2

protected instance HasLim.pack : HasLim fun i => pack (R i) (X i) := .natural₂ R X pack (by simp)
@[simp] theorem ultralimit_pack : ulim 𝒰 (fun i => pack (R i) (X i)) = pack (ulim 𝒰 R) (ulim 𝒰 X) :=
  (ultralimit_natural₂ 𝒰 R X pack (by simp)).2

protected instance HasLim.unpack : HasLim fun i => unpack (R i) (Y i) := .natural₂ R Y unpack (by simp)
@[simp] theorem ultralimit_unpack : ulim 𝒰 (fun i => unpack (R i) (Y i)) = unpack (ulim 𝒰 R) (ulim 𝒰 Y) :=
  (ultralimit_natural₂ 𝒰 R Y unpack (by simp)).2

protected instance HasLim.relSymm : HasLim fun i => (R i).relSymm := HasLim.comap _
@[simp] theorem ultralimit_relSymm : ulim 𝒰 (fun i => (R i).relSymm) = (ulim 𝒰 R).relSymm := ultralimit_comap R _

protected instance HasLim.relOfMat (m : Mat ι κ) : HasLim fun i => (relOfMat m : (K i).Sub _) := HasLim.comap _
@[simp] theorem ultralimit_relOfMat (m : Mat ι κ) : ulim 𝒰 (fun i => (relOfMat m : (K i).Sub _)) = relOfMat m := by simp [relOfMat]

protected instance HasLim.packBase : HasLim fun i => packBase (R i) := HasLim.comap _
@[simp] theorem ultralimit_packBase : ulim 𝒰 (fun i => packBase (R i)) = packBase (ulim 𝒰 R) := by simp [packBase]

protected instance HasLim.packAlong : HasLim fun i => packAlong κ (Φ i) := HasLim.inter
@[simp] theorem ultralimit_packAlong : ulim 𝒰 (fun i => packAlong κ (Φ i)) = packAlong κ (ulim 𝒰 Φ) := by simp [packAlong]

end

section
variable (f : ∀ i, (K i).Map ι κ) (g : ∀ i, (K i).Map κ μ) (X : ∀ i, (K i).Sub ι) (Y : ∀ i, (K i).Sub κ)
  [HasLim fun i => (f i).graph] [HasLim fun i => (g i).graph] [HasLim X] [HasLim Y]

variable (𝒰) in
def ultralimitMap : (FieldUltraproduct 𝒰 K).Map ι κ := .ofGraph (ulim 𝒰 fun i => (f i).graph) (by rw [← ultralimit_map₂]; simp) (by rw [← ultralimit_comap]; simp)

@[simp] theorem ultralimit_graph : ulim 𝒰 (fun i => (f i).graph) = (ultralimitMap 𝒰 f).graph := (Lin.Map.graph_ofGraph ..).symm

protected instance HasLim.image : HasLim fun i => (f i).image (X i) := HasLim.relImage _ X
protected instance HasLim.preimage : HasLim fun i => (f i).preimage (Y i) := HasLim.relPreimage _ Y
instance HasLim.graph_comp : HasLim fun i => ((g i).comp (f i)).graph := by simp only [Lin.Map.graph_comp]; infer_instance
instance HasLim.graph_ofMat (m : Mat ι κ) : HasLim fun i => (.ofMat m : (K i).Map ι κ).graph := by simp only [Lin.Map.graph_ofMat]; infer_instance

@[simp] theorem ultralimit_image : ulim 𝒰 (fun i => (f i).image (X i)) = (ultralimitMap 𝒰 f).image (ulim 𝒰 X) := by simp [Lin.Map.image]
@[simp] theorem ultralimit_preimage : ulim 𝒰 (fun i => (f i).preimage (Y i)) = (ultralimitMap 𝒰 f).preimage (ulim 𝒰 Y) := by simp [Lin.Map.preimage]

@[simp] theorem ultralimitMap_comp : ultralimitMap 𝒰 (fun i => (g i).comp (f i)) = (ultralimitMap 𝒰 g).comp (ultralimitMap 𝒰 f) :=
  Lin.Map.graph_injective (by rw [← ultralimit_graph]; simp only [Lin.Map.graph_comp]; simp)

@[simp] theorem ultralimitMap_ofMat (m : Mat ι κ) : ultralimitMap 𝒰 (fun i => (.ofMat m : (K i).Map ι κ)) = .ofMat m :=
  Lin.Map.graph_injective (by rw [← ultralimit_graph]; simp only [Lin.Map.graph_ofMat]; simp)

@[simp] theorem ultralimitMap_const [Tensor L] (f : L.Map ι κ) : ultralimitMap 𝒰 (fun _ => f) = (udiag 𝒰 L).onMap f :=
  Lin.Map.graph_injective (by rw [← ultralimit_graph, ulim_const_eq_ultrapowerDiagonal, Hom.map_graph])

end

theorem _root_.GaussianFoundations.Galois.SubField.Rich.exists_map_near_rel [Tensor L] [Complete L] {k : SubField L} (h : k.Rich) {R : L.Sub (ι ⊕ κ)} (r : k R) :
    ∃ f : L.Map ι κ, k f.graph ∧ exc f.graph R ≤ exc ⊤ (R.map .fst) := by
  obtain ⟨C, c, hc⟩ := h.exists_isCompl (le_baseConstantPart (k.comap (f := .inr) r))
  obtain ⟨D, d, hd⟩ := h.exists_isCompl (le_baseConstantPart (k.map (f := .fst) r))
  have inr {R : L.Sub (ι ⊕ κ)} {y} : y ∈ R.comap .inr ↔ R.Rel 0 y := by simp [Lin.Sub.Rel]
  let G := R ⊓ C.comap .snd ⊔ D.map .inl
  refine ⟨.ofGraph G ?_ (bot_unique fun y m => ?_), ?_, ?_⟩
  · rw [eq_top_iff, ← hd.sup_eq_top, Lin.Sub.map_sup]
    refine sup_le_sup (fun x m => ?_) fun x m => ⟨_, ⟨x, m, rfl⟩, by simp⟩
    obtain ⟨y, q⟩ := mem_map_fst.1 m
    obtain ⟨a, s, b, t, rfl⟩ := Lin.Sub.mem_sup.1 (hc.sup_eq_top.ge (x := y) trivial)
    exact ⟨Sum.elim x b, Lin.Sub.mem_inf.2 ⟨show R.Rel x b by simpa using q.sub (inr.1 s), by simpa⟩, by simp⟩
  · obtain ⟨v, s, _, ⟨x, t, rfl⟩, e⟩ := Lin.Sub.mem_sup.1 (Lin.Sub.mem_comap.1 m)
    obtain rfl : v = Sum.elim (-x) y := by rw [eq_sub_of_add_eq e]; ext (a | a) <;> simp
    obtain rfl : x = 0 := neg_eq_zero.1 (hd.inf_eq_bot.le (Lin.Sub.mem_inf.2 ⟨mem_map_fst.2 ⟨y, s.1⟩, neg_mem (s := D) t⟩))
    exact hc.inf_eq_bot.le (by simpa using s)
  · rw [Lin.Map.graph_ofGraph]; unfold G; in_class
  rw [Lin.Map.graph_ofGraph, ← hd.sup_eq_top, excess_of_ge₂ (a := R.map .fst ⊔ D) le_sup_left]
  linarith [excess_sup_le₂ (R ⊓ C.comap .snd) (D.map .inl) R, excess_eq_zero₂.2 (inf_le_left (a := R) (b := C.comap .snd)), excess_le_rk₂ (D.map .inl) R,
    rk_map_le (.inl : Mat ι (ι ⊕ κ)) D, rk_sup_add_inf (R.map .fst) D, rk_eq_zero.2 hd.inf_eq_bot]

theorem exists_ultralimitMap [∀ i, Complete (K i)] (h : ∀ i, (F i).Rich) {φ : (FieldUltraproduct 𝒰 K).Map ι κ} (m : SubField.uprod 𝒰 F φ.graph) :
    ∃ (f : ∀ i, (K i).Map ι κ) (_ : HasLim fun i => (f i).graph), (∀ i, F i (f i).graph) ∧ ultralimitMap 𝒰 f = φ := by
  obtain ⟨R, _, r, e⟩ := m
  choose f m d using fun i => (h i).exists_map_near_rel (r i)
  obtain ⟨S, c, o⟩ := HasLim.exists_on R
  obtain ⟨g, fix, s⟩ := Nullstellensatz.exists_supported_copy c fun i => (f i).graph
  have s : HasLim fun i => ((perm (g i)).onMap (f i)).graph := ⟨by simpa using s⟩
  refine ⟨_, s, fun i => by simpa using (F i).perm_mem (g i) (m i), ?_⟩
  have l : ulim 𝒰 (fun i => ((perm (g i)).onMap (f i)).graph) ≤ ulim 𝒰 R := by
    refine ultralimit_le_iff.2 (squeeze_zero (by simp) (fun i => le_trans ?_ (d i)) (ultralimit_le_iff.1 (by simp [e])))
    rw [← (perm (g i)).excess_hom_eq (f i).graph, On.fixed (o i) (fix i), Hom.map_graph]
  rw [ultralimit_graph, e] at l
  exact Lin.Map.ext fun x => (Lin.Map.rel_graph.1 (l (Lin.Map.rel_graph.2 rfl))).symm

theorem HasLim.pPoint {X : ∀ i, (K i).Sub ι} [HasLim X] (x : ∀ i, PPoint (F i) (K' i)) (h : ∀ i, F i (X i)) : HasLim fun i => x i (X i) :=
  .of_imp X fun i _ => (x i).on (h i)

namespace PPoint

section
variable [Sited L] {N : SubField L} (𝒰) (x : ∀ i, PPoint N (K i))

theorem hasLim {X : L.Sub ι} (h : N X) : HasLim fun i => x i X := .of_imp (fun _ => X) fun i _ => (x i).on h

protected def ulim : PPoint N (FieldUltraproduct 𝒰 K) where
  toFun X := ulim 𝒰 fun i => x i X
  rk_eq h := have := hasLim x h; rk_ultralimit_eq (by simp [PSpec.rk_eq _ h])
  le_comap h h' l := by
    have := hasLim x h; have := hasLim x h'
    rw [← ultralimit_comap]; exact ultralimit_mono₄ (.of_forall fun i => (x i).le_comap h h' l)
  map_perm g _ h := by have := hasLim x h; simp [map_perm _ g h]

@[simp] theorem ultralimit_apply (X : L.Sub ι) : PPoint.ulim 𝒰 x X = ulim 𝒰 fun i => x i X := rfl

end

variable (x : ∀ i, PPoint (F i) (K' i))

variable (𝒰) in
theorem exists_uprod : ∃ y : PPoint (.uprod 𝒰 F) (FieldUltraproduct 𝒰 K'),
    ∀ {ι : Type} [Finite ι] (X : ∀ i, (K i).Sub ι) [HasLim X], (∀ i, F i (X i)) → y (ulim 𝒰 X) = ulim 𝒰 fun i => x i (X i) := by
  obtain ⟨φ, h⟩ := SubField.exists_uprod_fun 𝒰 F (fun i _ _ X => x i X) (fun i _ _ _ _ => (x i).dist_le) fun _ _ => .pPoint x
  refine ⟨⟨⟨φ, ?_, ?_⟩, ?_⟩, h⟩
  · rintro ι _ _ ⟨X, _, m, rfl⟩
    have := HasLim.pPoint x m
    exact (congrArg rk (h X m)).trans (rk_ultralimit_eq (by simpa [PSpec.rk_eq _ (m _)] using tendsto_rk_ultralimit 𝒰 X))
  · rintro ι κ _ _ f _ _ ⟨X, _, m, rfl⟩ ⟨Y, _, n, rfl⟩ l
    have q i : F i (X i ⊓ (Y i).comap f) := by in_class
    have := HasLim.pPoint x q; have := HasLim.pPoint x n
    rw [← inf_eq_left.2 l, ← ultralimit_comap, ← ultralimit_inf, h _ q, h Y n, ← ultralimit_comap]
    exact ultralimit_mono₄ (.of_forall fun i => (x i).le_comap (q i) (n i) inf_le_right)
  · rintro ι _ g _ ⟨X, _, m, rfl⟩
    have := HasLim.pPoint x m
    dsimp only
    rw [← ultralimit_perm, h _ fun i => (F i).perm_mem g (m i), h X m]; simp [map_perm _ g (m _)]

variable (𝒰) in
def uprod : PPoint (.uprod 𝒰 F) (FieldUltraproduct 𝒰 K') := (exists_uprod 𝒰 x).choose

abbrev upow [Tensor L] [Tensor L'] {F : SubField L} (x : PPoint F L') (𝒰 : Ultrafilter I) : PPoint (F.upow 𝒰) (FieldUltrapower 𝒰 L') := uprod 𝒰 fun _ => x

@[simp] theorem uprod_ultralimit {X : ∀ i, (K i).Sub ι} [HasLim X] (h : ∀ i, F i (X i)) : uprod 𝒰 x (ulim 𝒰 X) = ulim 𝒰 fun i => x i (X i) :=
  (exists_uprod 𝒰 x).choose_spec X h

@[simp] theorem uprod_udiag [Tensor L] {F : I → SubField L} (x : ∀ i, PPoint (F i) (K i)) {X : L.Sub ι} (h : ∀ i, F i X) :
    uprod 𝒰 x (udiag 𝒰 L X) = ulim 𝒰 fun i => x i X := uprod_ultralimit (X := fun _ => X) x h

end PPoint
end Maass
