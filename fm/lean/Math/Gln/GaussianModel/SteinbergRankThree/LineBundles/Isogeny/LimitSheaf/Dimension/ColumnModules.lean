import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.Dimension.Realisation
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic
import Gln.GaussianModel.Foundations.Classes.GraphMaps
import Gln.GaussianModel.MaassForms.RichFields.CompleteLattice
noncomputable section
namespace SteinbergRankThree.Isogeny
open GaussianFoundations GaussianFoundations.Laurent Maass Lin.Sub MulOpposite
variable {K : Lin} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {X Y : K.Sub ι} {v : ι → Op K} {A B : Submodule (Op K)ᵐᵒᵖ (ι → Op K)}

def opColumn (v : ι → Op K) : K.Map Unit ι :=
  (Lin.Map.ofMat (.pull (·, ()))).comp (.tuple fun i => ⟨fun x _ => v i (x ()), (v i).graph, by simp [unit_fun_eq]⟩)

@[simp] theorem opColumn_apply (x) : opColumn v x = fun i => v i (x ()) := by simp [opColumn]; rfl

theorem opColumn_surjective (F : K.Map Unit ι) : ∃ v : ι → Op K, ∀ i a, v i a = F (fun _ => a) i :=
  ⟨fun i => ⟨AddMonoidHom.mk' (fun a => F (fun _ => a) i) fun a b => congrFun (map_add F (fun _ => a) fun _ => b) i,
    ((Lin.Map.ofMat (.pull fun _ => i)).comp F).graph, fun x y => by simp [unit_fun_eq]; rfl⟩, fun _ _ => rfl⟩

def colMap (F : K.Map ι κ) : (ι → Op K) →ₗ[(Op K)ᵐᵒᵖ] κ → Op K :=
  have h v k a : (opColumn_surjective (F.comp (opColumn v))).choose k a = F (fun i => v i a) k := by
    rw [(opColumn_surjective (F.comp (opColumn v))).choose_spec]; simp
  { toFun v := (opColumn_surjective (F.comp (opColumn v))).choose
    map_add' v w := by ext k a; rw [Pi.add_apply, Op.add_apply, h, h, h]; exact congrFun (map_add F (fun i => v i a) fun i => w i a) k
    map_smul' c v := by ext k a; exact (h ..).trans (h v k (c.unop a)).symm }

@[simp] theorem colMap_apply (F : K.Map ι κ) (k a) : colMap F v k a = F (fun i => v i a) k :=
  ((opColumn_surjective (F.comp (opColumn v))).choose_spec k a).trans (by simp)

theorem exists_colMap [Fintype ι] [DecidableEq ι] (Φ : (ι → Op K) →ₗ[(Op K)ᵐᵒᵖ] κ → Op K) :
    ∃ F : K.Map ι κ, colMap F = Φ ∧ ∀ x k, F x k = ∑ i, Φ (Pi.single i 1) k (x i) := by
  refine ⟨∑ i, (opColumn (Φ (Pi.single i 1))).comp (.ofMat (.pull fun _ => i)), LinearMap.ext fun v => ?_, by simp⟩
  have : v = ∑ i, op (v i) • Pi.single i (1 : Op K) := funext fun j => by simp [Pi.single_apply]
  conv_rhs => rw [this]
  ext; simp

theorem colMap_surjective (Φ : (ι → Op K) →ₗ[(Op K)ᵐᵒᵖ] κ → Op K) : ∃ F, colMap F = Φ := by
  classical exact have := Fintype.ofFinite ι; (exists_colMap Φ).imp fun _ => And.left

def columnsOf (X : K.Sub ι) : Submodule (Op K)ᵐᵒᵖ (ι → Op K) where
  carrier := {v | ∀ a, (fun i => v i a) ∈ X}
  zero_mem' _ := zero_mem X
  add_mem' h k a := add_mem (s := X) (h a) (k a)
  smul_mem' c _ h a := h (c.unop a)

omit [Finite ι] in
@[simp] theorem mem_columnsOf : v ∈ columnsOf X ↔ ∀ a, (fun i => v i a) ∈ X := .rfl

theorem range_opColumn_le : (opColumn v).range ≤ X ↔ v ∈ columnsOf X :=
  Lin.Map.image_le_iff.trans ⟨fun h a => by simpa using @h (fun _ => a) mem_top, fun h x _ => by simpa using h _⟩

@[gcongr] theorem columnsOf_mono (h : X ≤ Y) : columnsOf X ≤ columnsOf Y := fun _ m a => h (m a)
@[simp] theorem columnsOf_top : columnsOf (⊤ : K.Sub ι) = ⊤ := by ext; simp
@[simp] theorem columnsOf_bot : columnsOf (⊥ : K.Sub ι) = ⊥ := by ext; simpa [funext_iff, Op.ext_iff] using forall_comm
@[simp] theorem columnsOf_inf (X Y : K.Sub ι) : columnsOf (X ⊓ Y) = columnsOf X ⊓ columnsOf Y := by ext; simp [forall_and]
theorem columnsOf_preimage (F : K.Map κ ι) (X) : columnsOf (F.preimage X) = (columnsOf X).comap (colMap F) := by ext; simp

@[simp] theorem colMap_ofMat (f : Mat ι κ) : colMap (.ofMat f : K.Map ι κ) = f.linearMap _ := LinearMap.ext fun v => by
  ext k a; rw [colMap_apply]; exact f.app_natural (.mk' (fun x : Op K => x a) fun _ _ => rfl) v k

theorem columnsOf_comap (f : Mat κ ι) (X : K.Sub ι) : columnsOf (X.comap f) = (columnsOf X).comap (f.linearMap _) := by
  simpa using columnsOf_preimage (.ofMat f) X

section
variable [Scalars K]

@[simp] theorem op_apply_smul (x : Op K) (c : ℂ) (a : K.M) : x (c • a) = c • x a := by
  refine (Op.rel_graph (v := fun _ => c • a) (w := fun _ => c • x a)).1 ?_
  unfold Lin.Sub.Rel
  convert Scalars.scalar_mem x.graph c ((Op.rel_graph (v := fun _ => a) (w := fun _ => x a)).2 rfl) using 1
  ext (_ | _) <;> rfl

instance opAlgebra : Algebra ℂ (Op K) := RingHom.toAlgebra' scalar fun c x => by ext; simp

@[simp] theorem op_smul_apply (c : ℂ) (x : Op K) (a : K.M) : (c • x) a = c • x a := rfl

theorem exists_matMap {ι : Type} [Fintype ι] (A : Matrix κ ι ℂ) : ∃ F : K.Map ι κ, colMap F = matLin _ A ∧ ∀ x, F x = matAct A x := by
  classical
  exact (exists_colMap (matLin _ A)).imp fun F => .imp_right fun h x => by ext; simp [h, Pi.single_apply]

theorem columnsOf_comapC {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) (X : K.Sub ι) : columnsOf (comapC A X) = (columnsOf X).comap (matLin _ A) := by
  obtain ⟨F, e, h⟩ := exists_matMap (K := K) A
  rw [← e, ← columnsOf_preimage]; congr 1; ext; simp [h]

end

variable [∀ (ι : Type) [Finite ι], ComplementedLattice (K.Sub ι)]

theorem exists_section (F : K.Map ι κ) (X : K.Sub ι) : ∃ G : K.Map κ ι, (∀ y, G y ∈ X) ∧ ∀ y ∈ F.image X, F (G y) = y := by
  obtain ⟨Z, z⟩ := exists_isCompl (F.image X)
  obtain ⟨Y, d, s⟩ := IsModularLattice.exists_disjoint_and_sup_eq (inf_le_left : X ⊓ F.ker ≤ X)
  have l : Y ≤ X := le_sup_right.trans s.le
  have e : F.image X = F.image Y := by rw [← s, F.image_sup, F.image_inf_preimage]; simp
  have u {y} (a : y ∈ F.image X) (b : y ∈ Z) : y = 0 := mem_bot.1 (z.disjoint.le_bot ⟨a, b⟩)
  have h y : ∃ x ∈ Y, y - F x ∈ Z := by
    obtain ⟨_, a, w, b, rfl⟩ := mem_sup.1 (z.codisjoint.top_le (mem_top (x := y)))
    obtain ⟨x, m, rfl⟩ := Lin.Map.mem_image.1 (e ▸ a)
    exact ⟨x, m, by simpa⟩
  choose G a b using h
  refine ⟨⟨G, Y.comap .snd ⊓ (Lin.Map.copair 1 (-F)).preimage Z, fun y x => ?_⟩, fun y => l (a y), fun y m => ?_⟩
  · suffices x ∈ Y ∧ y - F x ∈ Z ↔ G y = x by simpa [Lin.Sub.Rel, sub_eq_add_neg] using this
    refine ⟨fun ⟨m, n⟩ => ?_, fun h => h ▸ ⟨a y, b y⟩⟩
    have k := sub_mem (a y) m
    exact sub_eq_zero.1 (mem_bot.1 (d.le_bot ⟨⟨l k, Lin.Map.mem_preimage.2 (mem_bot.2
      (u (Lin.Map.mem_image.2 ⟨_, l k, rfl⟩) (by simpa using sub_mem n (b y))))⟩, k⟩))
  · exact (sub_eq_zero.1 (u (sub_mem m (Lin.Map.mem_image.2 ⟨_, l (a y), rfl⟩)) (b y))).symm

theorem columnsOf_image (F : K.Map ι κ) (X) : columnsOf (F.image X) = (columnsOf X).map (colMap F) := by
  obtain ⟨G, m, e⟩ := exists_section F X
  refine le_antisymm (fun w h => ⟨colMap G w, by simp [m], by ext k a; simp [e _ (h a)]⟩) ?_
  rw [Submodule.map_le_iff_le_comap, ← columnsOf_preimage]; exact columnsOf_mono (F.gc.le_u_l X)

theorem columnsOf_map (f : Mat ι κ) (X : K.Sub ι) : columnsOf (X.map f) = (columnsOf X).map (f.linearMap _) := by
  simpa using columnsOf_image (.ofMat f) X

theorem columnsOf_mapC {ι κ : Type} [Scalars K] [Fintype ι] [Fintype κ] (A : Matrix κ ι ℂ) (X : K.Sub ι) : columnsOf (mapC A X) = (columnsOf X).map (matLin _ A) := by
  obtain ⟨F, e, h⟩ := exists_matMap (K := K) A
  rw [← e, ← columnsOf_image]; congr 1; ext; simp [h]

@[simp] theorem columnsOf_sup (X Y : K.Sub ι) : columnsOf (X ⊔ Y) = columnsOf X ⊔ columnsOf Y := by
  refine le_antisymm ?_ (sup_le (columnsOf_mono le_sup_left) (columnsOf_mono le_sup_right))
  rw [X.sup_eq_map, columnsOf_map]; rintro _ ⟨v, h, rfl⟩
  exact Submodule.mem_sup.2 ⟨(v <| .inl ·), fun a => (mem_prod.1 (h a)).1, (v <| .inr ·), fun a => (mem_prod.1 (h a)).2, by simp⟩

@[simp] theorem columnsOf_le_iff : columnsOf X ≤ columnsOf Y ↔ X ≤ Y := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨G, m, e⟩ := exists_section (1 : K.Map ι ι) X
  refine ⟨fun h x k => ?_, columnsOf_mono⟩
  rw [← e x (by simpa), Lin.Map.one_apply, ← Finset.univ_sum_single x, map_sum]
  refine sum_mem fun i _ => ?_
  convert @h (colMap G (Pi.single i 1)) (by simp [m]) (x i) using 1
  simp only [colMap_apply]; exact congrArg G (funext fun j => by by_cases h : j = i <;> simp [h])

variable [Ranked K] [Complete K]

def colSpan (A : Submodule (Op K)ᵐᵒᵖ (ι → Op K)) : K.Sub ι := ⨆ X : {X // columnsOf X ≤ A}, X.1

omit [∀ (ι : Type) [Finite ι], ComplementedLattice (K.Sub ι)] in
theorem le_colSpan (h : columnsOf X ≤ A) : X ≤ colSpan A := le_iSup (fun X : {X // columnsOf X ≤ A} => X.1) ⟨X, h⟩

theorem colSpan_induction (p : K.Sub ι → Prop) (c : IsClosed {X | p X}) (h : ∀ X, columnsOf X ≤ A → p X) : p (colSpan A) :=
  have : Nonempty {X // columnsOf X ≤ A} := ⟨⊥, by simp⟩
  iSup_of_directed (fun X Y => ⟨⟨X.1 ⊔ Y.1, by simp [X.2, Y.2]⟩, le_sup_left, le_sup_right⟩) c fun X => h _ X.2

theorem gc_colSpan : GaloisConnection (colSpan (K := K) (ι := ι)) columnsOf := fun A X => by
  refine ⟨fun h v m => range_opColumn_le.1 ((le_colSpan ?_).trans h), fun h => iSup_le fun Y => columnsOf_le_iff.1 (Y.2.trans h)⟩
  rw [columnsOf_image]; rintro _ ⟨c, -, rfl⟩
  convert A.smul_mem (op (c ())) m using 1; ext; simp

theorem columnsOf_iInf {α : Sort*} (X : α → K.Sub ι) : columnsOf (⨅ a, X a) = ⨅ a, columnsOf (X a) := gc_colSpan.u_iInf

@[gcongr] theorem colSpan_mono (h : A ≤ B) : colSpan A ≤ colSpan B := gc_colSpan.monotone_l h
@[simp] theorem colSpan_columnsOf (X : K.Sub ι) : colSpan (columnsOf X) = X := (gc_colSpan.l_u_le X).antisymm (le_colSpan le_rfl)
@[simp] theorem colSpan_bot : colSpan (⊥ : Submodule (Op K)ᵐᵒᵖ (ι → Op K)) = ⊥ := gc_colSpan.l_bot
@[simp] theorem colSpan_top : colSpan (⊤ : Submodule (Op K)ᵐᵒᵖ (ι → Op K)) = ⊤ := by rw [← columnsOf_top, colSpan_columnsOf]

theorem colSpan_inf (A B : Submodule (Op K)ᵐᵒᵖ (ι → Op K)) : colSpan (A ⊓ B) = colSpan A ⊓ colSpan B :=
  (gc_colSpan.monotone_l.map_inf_le A B).antisymm <|
    colSpan_induction (· ⊓ _ ≤ _) (isClosed_le (by fun_prop) continuous_const) fun X x =>
      colSpan_induction (X ⊓ · ≤ _) (isClosed_le (by fun_prop) continuous_const) fun Y y => le_colSpan (by rw [columnsOf_inf]; gcongr)

theorem colSpan_map (F : K.Map ι κ) (A) : colSpan (Submodule.map (colMap F) A) = F.image (colSpan A) := eq_of_forall_ge_iff fun X => by
  rw [Lin.Map.image_le_iff, gc_colSpan, gc_colSpan, columnsOf_preimage, Submodule.map_le_iff_le_comap]

theorem colSpan_comap (F : K.Map κ ι) (A) : colSpan (Submodule.comap (colMap F) A) = F.preimage (colSpan A) :=
  (gc_colSpan.l_le (by rw [columnsOf_preimage]; gcongr; exact gc_colSpan.le_u_l A)).antisymm <|
    colSpan_induction (F.preimage · ≤ _) (isClosed_le (by fun_prop) continuous_const) fun X x => le_colSpan (by rw [columnsOf_preimage]; gcongr)
