import Gln.GaussianModel.Foundations.Motives.Reductions.Defs
import Gln.GaussianModel.Foundations.Motives.Reductions.Diagonal
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Height
import Gln.GaussianModel.Foundations.Integers.LocalDistance
import Gln.GaussianModel.Foundations.Slopes.MorphismSlopes
import Gln.GaussianModel.Foundations.Sheaves.Slopes.Steps

noncomputable section
namespace GaussianFoundations.Motives.Aut
open Lin.Sub Lin.Map Sheaf Places Local
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} (σ τ : Aut L)

theorem neutral : Neutral.HasMap τ.1.1 := τ.2.1

def emb : Emb L L := ⟨diagHom τ.1, fun {ι} _ X =>
  have h (u : (L.Map Unit Unit)ˣ) (X : L.Sub ι) : rk (diagHom u X) ≤ rk X := by rw [diagHom_eq]; apply rk_image_le
  (h _ X).antisymm (by simpa [← diagHom_mul] using h τ.1⁻¹ (diagHom τ.1 X))⟩

section
variable (X : L.Sub ι)

theorem emb_eq : emb τ X = (diagMap ι τ.1.1).image X := diagHom_eq ..
@[simp] theorem emb_unit (X : L.Sub Unit) : emb τ X = τ • X := by rw [emb_eq, diagMap_unit, smul_def]
@[simp] theorem emb_one : emb 1 X = X := diagHom_one X
theorem emb_mul : emb (σ * τ) X = emb σ (emb τ X) := diagHom_mul ..
@[simp] theorem emb_inv_emb : emb τ⁻¹ (emb τ X) = X := by simp [← emb_mul]
@[simp] theorem emb_emb_inv : emb τ (emb τ⁻¹ X) = X := by simp [← emb_mul]

variable {τ X} in
theorem mem_emb {P : Class L} (h : P (graph τ)) (x : P X) : P (emb τ X) := by rw [emb_eq]; exact (hasMap_diagMap h).image x

variable {X}
@[simp] theorem bundle_embedding_iff : Bdl (emb τ X) ↔ Bdl X := ⟨fun h => by simpa using mem_emb (neutral τ⁻¹).1 h, mem_emb (neutral τ).1⟩
@[simp] theorem neutral_emb : Neutral (emb τ X) ↔ Neutral X := ⟨fun h => by simpa using mem_emb (neutral τ⁻¹) h, mem_emb (neutral τ)⟩

theorem mor (D : ι → L.Div) : (diagMap ι τ.1.1).Mor D D :=
  have m : (τ.1.1.right ι).Mor (fun p => D p.1) fun p => D p.1 := .pi fun i => by simpa using (mor_zero_iff.2 (neutral τ)).add_const (D i)
  .comp (.ofMat (.pull fun _ => le_rfl)) (m.comp (.ofMat (.pull fun _ => le_rfl)))

theorem deg_emb (D) (h : Bdl X) : deg D (emb τ X) = deg D X := by
  rw [emb_eq]; exact (mor τ D).deg_image (mor τ⁻¹ D) h fun x _ => diagMap_inv_apply τ.1 x

theorem ht_emb (h : Bdl X) : ht (emb τ X) = ht X := by simpa [deg, vol_zero] using deg_emb τ (fun _ => 0) h

@[simp] theorem vol_emb (D) : ∀ X : L.Sub ι, vol D (emb τ X) = vol D X :=
  eq_of_eq_on_bundle₂ fun X h => by simpa [deg, ht_emb τ h] using deg_emb τ D h

theorem slopesLe_emb {D a} {Y : L.Sub ι} (b : Bdl X) (h : SlopesLe D X Y a) : SlopesLe D (emb τ X) (emb τ Y) a := fun B k l l' => by
  simpa [deg_emb, b, k] using h (emb τ⁻¹ B) (by simpa) (by simpa using (emb τ⁻¹).mono l) (by simpa using (emb τ⁻¹).mono l')

end

section
variable {X Y : L.Sub Unit}

@[simp] theorem bundle_smul_iff₂ : Bdl (τ • X) ↔ Bdl X := by rw [← emb_unit, bundle_embedding_iff]
@[simp] theorem neutral_smul : Neutral (τ • X) ↔ Neutral X := by rw [← emb_unit, neutral_emb]
theorem ht_smul (h : Bdl X) : ht (τ • X) = ht X := by rw [← emb_unit, ht_emb τ h]
@[simp] theorem excess_smul₄ : exc (τ • X) (τ • Y) = exc X Y := by simp only [← emb_unit, Emb.excess_hom_eq]

instance : IsIsometricSMul (Aut L) (L.Sub Unit) := ⟨fun τ => by simpa using (emb τ).isometry (ι := Unit)⟩

end

def on (S : Set Site) : Subgroup (Aut L) where
  carrier := {τ | On S (graph τ)}
  one_mem' := Class.HasMap.one (P := On (L := L) S) (ι := Unit)
  mul_mem' {σ τ} h k := Class.HasMap.comp (P := On S) (g := σ.1.1) (f := τ.1.1) h k
  inv_mem' {τ} h := by
    have e : graph τ⁻¹ = (graph τ).comap (.pull Sum.swap) := by
      ext x; simp only [mem_graph, mem_comap, Mat.pull_app, Sum.swap_inl, Sum.swap_inr]
      constructor <;> intro h <;> rw [← h, ← mul_apply] <;> simp
    change On S (graph τ⁻¹); rw [e]; exact (On S).comap h

variable {σ τ}

@[simp] theorem mem_on : τ ∈ on S ↔ On S (graph τ) := .rfl

theorem on_smul {X : L.Sub Unit} (h : On S (graph τ)) (x : On S X) : On S (τ • X) := Class.HasMap.image h x

theorem emb_eq_self {X : L.Sub ι} (h : Indep (graph τ) X) : emb τ X = X :=
  eq_of_le_of_rk_le (emb_eq τ X ▸ image_diagMap_le _ _ (GaussianFoundations.map_tens h _).le) (by simp)

theorem smul_eq_self {X : L.Sub Unit} (h : On S (graph τ)) (x : On Sᶜ X) : τ • X = X := by rw [← emb_unit, emb_eq_self ⟨S, h, x⟩]

theorem commute (h : On S (graph σ)) (k : On Sᶜ (graph τ)) : Commute σ τ := by
  refine Subtype.ext (Units.ext (Lin.Map.ext fun x => ?_))
  have m : diagMap _ σ.1.1 (Sum.elim x (τ.1.1 x)) ∈ emb σ (graph τ) := by
    rw [emb_eq]; exact mem_image.2 ⟨_, mem_graph.2 rfl, rfl⟩
  rw [emb_eq_self ⟨S, h, k⟩, mem_graph, diagMap_apply] at m
  exact m.symm

variable (σ τ)

def copy (g : Equiv.Perm Site) : Aut L →* Aut L :=
  have n (τ : Aut L) : Neutral.HasMap ((perm g).toHom.onMap τ.1.1) := by
    rw [Class.HasMap, ← Hom.map_graph]; exact (neutral_perm g).2 (neutral τ)
  ((Units.map ((perm g).toHom.onEnd Unit).toMonoidHom).comp (Aut L).subtype).codRestrict _ fun τ => ⟨n τ, n τ⁻¹⟩

theorem graph_copy (g) : graph (copy g τ) = perm g (graph τ) := (Hom.map_graph _).symm
theorem perm_smul (g) (X : L.Sub Unit) : perm g (τ • X) = copy g τ • perm g X := Hom.map_image _
theorem perm_emb (g) (X : L.Sub ι) : perm g (emb τ X) = emb (copy g τ) (perm g X) := by
  rw [emb_eq, emb_eq, Hom.map_image, onMap_diagMap]; rfl

section
variable (y z : L.SubspaceFlag)

theorem isEmb : (toMap τ).IsEmb := ⟨⟨rk_smul τ⟩, smul_inf τ⟩

@[simp] theorem law_smul : (τ • y).law = y.law := (isEmb τ).law y
@[simp] theorem mean_smul : (τ • y).mean = y.mean := (isEmb τ).mean y
@[simp] protected theorem norm_smul : ‖τ • y‖ = ‖y‖ := (isEmb τ).norm y
@[simp] theorem lawSupportedIn_smul_iff {s} : (τ • y).LawSupportedIn s ↔ y.LawSupportedIn s := by simp [Flag.LawSupportedIn]
@[simp] theorem joint_smul : Flag.joint (τ • y) (τ • z) = Flag.joint y z := (isEmb τ).joint y z
@[simp] theorem pair_smul : Flag.pair (τ • y) (τ • z) = Flag.pair y z := (isEmb τ).pair y z
@[simp] theorem d2_smul : Flag.d2 (τ • y) (τ • z) = Flag.d2 y z := (isEmb τ).d2 y z
theorem smul_shift (c) : τ • y.shift c = (τ • y).shift c := Flag.map_shift ..
theorem smul_comp {φ} (h : Flag.Score φ) : τ • y.comp φ h = (τ • y).comp φ h := Flag.map_comp ..
theorem smul_ind (X : L.Sub Unit) : τ • Flag.ind X = Flag.ind (τ • X) := Flag.map_ind ..
@[simp] protected theorem smul_zero : τ • (0 : L.SubspaceFlag) = 0 := Flag.map_zero _
protected theorem smul_add : τ • (y + z) = τ • y + τ • z := (isEmb τ).map_add y z

instance : IsIsometricSMul (Aut L) L.SubspaceFlag := ⟨fun τ => .of_dist_eq (isEmb τ).dist⟩
instance : SMulCommClass (Aut L) ℝ L.SubspaceFlag := ⟨fun _ _ _ => Flag.map_smul ..⟩

@[simp] theorem height_smul : (τ • y).height = y.height :=
  have h (τ : Aut L) (y : L.SubspaceFlag) : (τ • y).height ≤ y.height := Flag.height_map_le y fun _ b => ⟨(bundle_smul_iff₂ τ).2 b, (ht_smul τ b).le⟩
  (h τ y).antisymm (by simpa using h τ⁻¹ (τ • y))

variable {τ y} in
theorem smul_flag_eq_self (h : On S (graph τ)) (k : y.In fun X => On Sᶜ X) : τ • y = y := Flag.ext fun t => smul_eq_self h (k t)

end

variable [Sheaves L] (F G : L.Sheaf ι)

private def toSheaf : PHom (Neutral : Class L) (Core.lin L) :=
  ⟨sheaf, fun h k => sheaf_inf h.1 k.1, fun f _ => sheaf_map f, fun f _ h => sheaf_comap f h.1⟩

def sheafMap : Aut L →* (Core.lin L).Map Unit Unit :=
  ⟨⟨fun τ => toSheaf.onMap τ.1.1, toSheaf.onMap_one⟩, fun σ τ => toSheaf.onMap_comp (neutral σ) (neutral τ)⟩

theorem graph_sheafMap : (diagMap ι (sheafMap τ)).graph = sheaf (diagMap ι τ.1.1).graph := by
  have n := neutral τ
  refine .trans (congrArg _ ?_) (toSheaf.graph_onMap (hasMap_diagMap n))
  simp [diagMap, sheafMap, n, n.right, n.right.comp]

def onSheaf : Hom (Core.lin L) (Core.lin L) := diagHom (sheafMap.toHomUnits τ)

theorem onSheaf_eq : onSheaf τ F = (diagMap ι (sheafMap τ)).image F := diagHom_eq ..
theorem onSheaf_eq_map : onSheaf τ F = (F.comap .fst ⊓ sheaf (diagMap ι τ.1.1).graph).map .snd := by rw [onSheaf_eq, ← graph_sheafMap]; rfl

@[simp] theorem onSheaf_one : onSheaf (1 : Aut L) F = F := by simp [onSheaf]
theorem onSheaf_mul : onSheaf (σ * τ) F = onSheaf σ (onSheaf τ F) := by simp [onSheaf, diagHom_mul]
@[simp] theorem onSheaf_inv_onSheaf : onSheaf τ⁻¹ (onSheaf τ F) = F := by simp [← onSheaf_mul]
@[simp] theorem onSheaf_onSheaf_inv : onSheaf τ (onSheaf τ⁻¹ F) = F := by simp [← onSheaf_mul]

@[simp] theorem onSheaf_le {F G : L.Sheaf ι} : onSheaf τ F ≤ onSheaf τ G ↔ F ≤ G :=
  ⟨fun h => by simpa using (onSheaf τ⁻¹).mono h, (onSheaf τ).mono⟩

@[simp] theorem sat_onSheaf : sat (onSheaf τ F) = emb τ (sat F) := by
  rw [onSheaf_eq_map, emb_eq, Hom.map_map, Hom.map_inf, Hom.map_comap, sat_sheaf (hasMap_diagMap (neutral τ)).1]; rfl

@[simp] theorem height_onSheaf : height (onSheaf τ F) = height F := by
  have h (τ : Aut L) (F : L.Sheaf ι) : height (onSheaf τ F) ≤ height F := by
    grw [onSheaf_eq_map, height_map_le, height_inf_le, height_comap_le, height_neutral (hasMap_diagMap (neutral τ)), add_zero]
  exact (h τ F).antisymm (by simpa using h τ⁻¹ (onSheaf τ F))

@[simp] theorem onSheaf_sheaf (X : L.Sub ι) : onSheaf τ (sheaf X) = sheaf (emb τ X) := by
  by_cases b : Bdl X
  · exact eq_of_le (le_sheaf (by simpa) (by simp [b])) (by simp [b]) (by simp [b, ht_emb])
  · simp [sheaf_of_not_isBundle, b]

variable {τ F} in
theorem onSheaf_eq_self (h : On S (graph τ)) (k : Lies Sᶜ F) : onSheaf τ F = F := by
  have H {τ : Aut L} (h : τ ∈ on S) : onSheaf τ F ≤ F := by
    have a : Sheaf.Apart (sheaf (graph τ)) F := ⟨S, lies_sheaf h, k⟩
    have e : (sheafMap τ).graph = sheaf (graph τ) := by simpa using graph_sheafMap τ (ι := Unit)
    rw [onSheaf_eq]; apply image_diagMap_le
    rw [graph_total, e, ← sheaf_product a, ← map_product _ a, ← e, graph_total, top_product]; exact inf_le_right
  exact (H h).antisymm (by simpa using (onSheaf τ).mono (H (inv_mem (mem_on.2 h))))

@[simp] theorem onSheaf_ideal (V : L.Div) : onSheaf τ (ideal V) = ideal V := onSheaf_eq_self (on_univ _) (by simp)
@[simp] theorem onSheaf_ideals (V : ι → L.Div) : onSheaf τ (ideals V) = ideals V := onSheaf_eq_self (on_univ _) (by simp)
@[simp] theorem len_onSheaf : len (onSheaf τ F) (onSheaf τ G) = len F G := by simp only [len, ← Hom.map_sup, height_onSheaf]

theorem onSheaf_ideal_smul (V : L.Div) : onSheaf τ (ideal V • F) = ideal V • onSheaf τ F := by
  obtain ⟨p, rfl⟩ := exists_pres F
  have e : onSheaf τ (ideal V • ideals p.V) = _ := onSheaf_eq_self (on_univ _) (Lies.smul (by simp) (by simp))
  simp [Pres.val, smul_map, inf_comm (sheaf _), smul_inf_sheaf, e]

theorem onSheaf_surjective : Function.Surjective fun F : L.Sheaf ι => onSheaf τ F := fun F => ⟨onSheaf τ⁻¹ F, by simp⟩

@[simp] theorem above_onSheaf (a) : Above (onSheaf τ F) (onSheaf τ G) a ↔ Above F G a := by
  rw [Above, (onSheaf_surjective τ).forall]; simp [Above]

@[simp] theorem below_onSheaf (a) : Below (onSheaf τ F) (onSheaf τ G) a ↔ Below F G a := by
  rw [Below, (onSheaf_surjective τ).forall]; simp [Below]

@[simp] theorem H0_onSheaf (a) : H0 (onSheaf τ F) (onSheaf τ G) a = H0 F G a := by
  unfold H0; congr 1; ext x; rw [Set.mem_image, (onSheaf_surjective τ).exists]; simp

@[simp] theorem H1_onSheaf (a) : H1 (onSheaf τ F) (onSheaf τ G) a = H1 F G a := by simp [H1]

theorem step_onSheaf (a) : Step (onSheaf τ F) (onSheaf τ G) a = onSheaf τ (Step F G a) := by
  have e H : IsGreatest {H | onSheaf τ F ≤ H ∧ H ≤ onSheaf τ G ∧ Above (onSheaf τ F) H a} (onSheaf τ H) ↔
      IsGreatest {H | F ≤ H ∧ H ≤ G ∧ Above F H a} H := by
    rw [IsGreatest, mem_upperBounds, (onSheaf_surjective τ).forall]; simp [IsGreatest, mem_upperBounds]
  unfold Step; split_ifs with h k k
  · exact h.choose_spec.unique ((e _).2 k.choose_spec)
  · exact absurd (((onSheaf_surjective τ).exists.1 h).imp fun H => (e H).1) k
  · exact absurd ⟨_, (e _).2 k.choose_spec⟩ h
  · rfl

variable [Places L] (v : L.Place) (a : ℝ)
open Integers (locDist sumRk)

@[simp] theorem tail_onSheaf : tail (onSheaf τ F) = tail F := by
  ext v a
  have n := hasMap_diagMap (ι := ι) (neutral τ)
  have H (f : Mat (ι ⊕ ι) ι) (k : sheaf (diagMap ι τ.1.1).graph ⊓ ker f ≤ ⊥) :=
    tail_map_of_neutral (F := F.comap .fst ⊓ sheaf _) f n inf_le_right (k.trans bot_le) v a
  have e : (F.comap .fst ⊓ sheaf (diagMap ι τ.1.1).graph).map .fst = F := by simp [← graph_sheafMap, inf_comm (F.comap _), map_inf_comap]
  have k {x : ι ⊕ ι → _} (m : x ∈ sheaf (diagMap ι τ.1.1).graph) : (fun i => x (.inl i)) = 0 ↔ (fun i => x (.inr i)) = 0 := by
    rw [← graph_sheafMap, mem_graph] at m
    rw [← m, map_eq_zero_iff (diagMap ι (sheafMap τ)) (Function.LeftInverse.injective (diagMap_inv_apply (sheafMap.toHomUnits τ)))]
  have z {x : ι ⊕ ι → (Core.lin L).M} (l : (fun i => x (.inl i)) = 0) (r : (fun i => x (.inr i)) = 0) : x ∈ (⊥ : L.Sheaf _) :=
    mem_bot.2 (funext (Sum.rec (congrFun l) (congrFun r)))
  have h₁ := H .fst fun x m => have l := by simpa using (mem_inf.1 m).2
    z l ((k m.1).1 l)
  have h₂ := H .snd fun x m => have r := by simpa using (mem_inf.1 m).2
    z ((k m.1).2 r) r
  rw [e] at h₁; rw [← onSheaf_eq_map, ← h₁] at h₂
  simpa [sheafCorank] using h₂

@[simp] theorem law_onSheaf : law (onSheaf τ F) v = law F v := law_eq_of_tail rfl (by simp)
@[simp] theorem lenTo_onSheaf : lenTo (onSheaf τ F) = lenTo F := by ext; simp [lenTo]
@[simp] theorem locLen_onSheaf : locLen (onSheaf τ F) = locLen F := by ext; simp [locLen, sheafCorank]

@[simp] theorem tailOf_emb (f : Mat ι κ) : ∀ X : L.Sub ι, tailOf f (emb τ X) v a = tailOf f X v a :=
  eq_of_eq_on_bundle₂ (fun X b => by rw [tailOf_eq f b, tailOf_eq f ((bundle_embedding_iff τ).2 b), ← onSheaf_sheaf, ← Hom.map_map, tail_onSheaf])
    ((continuous_tailOf f v a).comp (emb τ).continuous)

@[simp] theorem locDist_emb (X Y : L.Sub ι) : locDist v a (emb τ X) (emb τ Y) = locDist v a X Y := by
  simp only [locDist, ← Lax.map_prod, tailOf_emb, Emb.rk_eq]

@[simp] theorem locDist_smul (X Y : L.Sub Unit) : locDist v a (τ • X) (τ • Y) = locDist v a X Y := by simp only [← emb_unit, locDist_emb]
@[simp] theorem reductionLE_smul_iff {X Y : L.Sub Unit} : ReductionLE v a (τ • X) (τ • Y) ↔ ReductionLE v a X Y := by simp [ReductionLE]
@[simp] theorem flagDist_smul (y z : L.SubspaceFlag) : flagDist v a (τ • y) (τ • z) = flagDist v a y z := by simp [flagDist]

end GaussianFoundations.Motives.Aut
