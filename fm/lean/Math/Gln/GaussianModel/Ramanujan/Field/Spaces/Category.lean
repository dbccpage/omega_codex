import Gln.GaussianModel.Ramanujan.Field.Spaces.SplitCategories
import Gln.GaussianModel.Ramanujan.Field.Spaces.Rank
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Converse.Main
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits
open GaussianFoundations.Laurent (OpField Op)

structure Spaces (K R : Type) [Field K] [OpField R] [Algebra K R] where
  cat : LenCat K
  W : cat
  op : R ≃ₐ[K] End W
  rank_op (x : R) : rank (op x) = ‖x‖
  isSplit : IsSplit cat
  exists_mono {X Y : cat} : len X ≤ len Y → ∃ i : X ⟶ Y, Mono i

namespace Spaces
open GaussianFoundations Maass

inductive Tree
  | leaf
  | node (a b : Tree)

@[reducible] def Tree.ι : Tree → Type
  | leaf => Unit
  | node a b => a.ι ⊕ b.ι

instance (a : Tree) : Finite a.ι := by induction a <;> infer_instance

structure Obj (L : Lin) where
  t : Tree
  p : L.Map t.ι t.ι
  idem (x) : p (p x) = p x

variable {L : Lin}

@[ext] structure Arr (X Y : Obj L) where
  f : L.Map X.t.ι Y.t.ι
  left (x) : Y.p (f x) = f x
  right (x) : f (X.p x) = f x

attribute [simp] Obj.idem Arr.left Arr.right

instance : SmallCategory (Obj L) where
  Hom := Arr
  id X := ⟨X.p, by simp, by simp⟩
  comp f g := ⟨g.f.comp f.f, by simp, by simp⟩

variable {X Y Z : Obj L}

@[ext] theorem hom_ext {f g : X ⟶ Y} (h : ∀ x, f.f x = g.f x) : f = g := Arr.ext (Lin.Map.ext h)
@[simp] theorem id_f : Arr.f (𝟙 X) = X.p := rfl
@[simp] theorem comp_f (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).f = g.f.comp f.f := rfl

instance : Zero (X ⟶ Y) := ⟨0, by simp, by simp⟩
instance : Add (X ⟶ Y) := ⟨fun f g => ⟨f.f + g.f, by simp, by simp⟩⟩
instance : Neg (X ⟶ Y) := ⟨fun f => ⟨-f.f, by simp, by simp⟩⟩

@[simp] theorem zero_f : (0 : X ⟶ Y).f = 0 := rfl
@[simp] theorem add_f (f g : X ⟶ Y) : (f + g).f = f.f + g.f := rfl
@[simp] theorem neg_f (f : X ⟶ Y) : (-f).f = -f.f := rfl

instance : Preadditive (Obj L) where
  homGroup X Y :=
    { add_assoc _ _ _ := hom_ext fun _ => add_assoc ..
      zero_add _ := hom_ext fun _ => zero_add _
      add_zero _ := hom_ext fun _ => add_zero _
      neg_add_cancel _ := hom_ext fun _ => neg_add_cancel _
      add_comm _ _ := hom_ext fun _ => add_comm ..
      nsmul := nsmulRec
      zsmul := zsmulRec }
  add_comp := by intros; ext1; simp
  comp_add := by intros; ext1; simp

instance : HasZeroObject (Obj L) := ⟨⟨.leaf, 0, by simp⟩, (IsZero.iff_id_eq_zero _).2 rfl⟩

abbrev Obj.sum (X Y : Obj L) : Obj L := ⟨X.t.node Y.t, X.p.prod Y.p, by simp⟩

abbrev bicone (X Y : Obj L) : BinaryBicone X Y where
  pt := X.sum Y
  fst := ⟨X.p.copair 0, by simp, by simp⟩
  snd := ⟨.copair 0 Y.p, by simp, by simp⟩
  inl := ⟨X.p.pair 0, by simp, by simp⟩
  inr := ⟨.pair 0 Y.p, by simp, by simp⟩

instance : HasBinaryBiproducts (Obj L) := ⟨fun X Y => hasBinaryBiproduct_of_total (bicone X Y) (by ext _ (_ | _) <;> simp)⟩

instance : HasFiniteProducts (Obj L) := hasFiniteProducts_of_has_binary_and_terminal

instance : IsIdempotentComplete (Obj L) := ⟨fun X e h =>
  have h (x) : e.f (e.f x) = e.f x := congr(Arr.f $h x)
  ⟨⟨X.t, e.f, h⟩, ⟨e.f, e.left, h⟩, ⟨e.f, h, e.right⟩, hom_ext h, hom_ext h⟩⟩

abbrev unit (L : Lin) : Obj L := ⟨.leaf, 1, by simp⟩

def ofOp : Op L →+* End (unit L) :=
  .mk' ⟨⟨fun r => ⟨⟨fun x _ => r (x ()), r.graph, by simp [Laurent.unit_fun_eq]⟩, fun _ => rfl, fun _ => rfl⟩, rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl

@[simp] theorem ofOp_apply (r : Op L) (x) : Arr.f (ofOp r) x = fun _ => r (x ()) := rfl

theorem ofOp_bijective : Function.Bijective (ofOp (L := L)) := ⟨fun _ _ e => Op.ext fun a => congr(Arr.f $e (fun _ => a) ()), fun f =>
  (Op.exists_graph.2 ⟨f.f.graph_total, f.f.graph_functional⟩).imp fun r (e : r.graph = f.f.graph) => hom_ext fun _ =>
    Laurent.unit_fun_eq.2 (Op.rel_graph.1 (e ▸ Lin.Map.rel_graph.2 rfl))⟩

variable [Tensor L]

theorem rk_le (f : X ⟶ Y) (g : Y ⟶ X) (h : f ≫ g = 𝟙 X) : rk X.p.range ≤ rk Y.p.range :=
  (rk_mono (Lin.Map.image_le_iff.2 fun x _ => by simpa using ⟨f.f x, congr(Arr.f $h x)⟩)).trans (g.f.rk_image_le _)

variable [Complete L] [IsRich L]

theorem exists_quasi {ι κ : Type} [Finite ι] [Finite κ] (f : L.Map ι κ) : ∃ g : L.Map κ ι, ∀ x, f (g (f x)) = f x := by
  obtain ⟨C, c⟩ := Laurent.exists_isCompl_of_richOperatorField IsRich.out f.ker
  have r (y x) : (f.graph.relSymm ⊓ C.comap .snd).Rel y x ↔ f x = y ∧ x ∈ C :=
    and_congr (Lin.Sub.rel_relSymm.trans Lin.Map.rel_graph) (show _ ∈ C.comap .snd ↔ _ by simp)
  obtain ⟨g, -, l, -⟩ := (IsRich.out (k := L)).exists_extension (R := f.graph.relSymm ⊓ C.comap .snd) trivial
    (by rw [← c.inf_eq_bot]; ext; rw [mem_comap_inr, r]; simp)
  refine ⟨g, fun x => ?_⟩
  obtain ⟨a, m, b, n, rfl⟩ := Lin.Sub.mem_sup.1 (c.sup_eq_top.ge (Lin.Sub.mem_top (x := x)))
  simp [show f a = 0 by simpa using m, Lin.Map.rel_graph.1 (l ((r _ b).2 ⟨rfl, n⟩))]

instance : IsSplit (Obj L) := ⟨fun {X Y} f =>
  let ⟨g, h⟩ := exists_quasi f.f; ⟨⟨X.p.comp (g.comp Y.p), by simp, by simp⟩, hom_ext (by simpa using h)⟩⟩

instance : Abelian (Obj L) := IsSplit.abelian _

instance : Length (Obj L) where
  len X := rk X.p.range
  len_nonneg _ := by simp
  len_add S h := by
    have := h.epi_g
    obtain ⟨s, e⟩ := IsSplit.exists_section S.g
    have i : S.X₂ ≅ S.X₁.sum S.X₃ := (ShortComplex.Splitting.ofExactOfSection S h.exact s e h.mono_f).isoBinaryBiproduct ≪≫
      (biprod.uniqueUpToIso _ _ (isBinaryBilimitOfTotal (bicone _ _) (by ext _ (_ | _) <;> simp))).symm
    rw [(rk_le _ _ i.hom_inv_id).antisymm (rk_le _ _ i.inv_hom_id), ← rk_prod, ← Lin.Map.image_prod]
    exact congrArg (rk <| Lin.Map.image _ ·) (by ext; simp)
  isZero_of_len {X} h := (IsZero.iff_id_eq_zero _).2 (hom_ext fun x => (rk_eq_zero.1 h).le (x := X.p x) (by simp))

theorem rank_eq (f : X ⟶ Y) : rank f = rk f.f.range := by
  obtain ⟨s, a⟩ := IsSplit.exists_section (factorThruImage f)
  obtain ⟨r, b⟩ := IsSplit.exists_retraction (image.ι f)
  have l {A B C D : Obj L} (u : A ⟶ B) (g : B ⟶ C) (v : C ⟶ D) : rk (u ≫ g ≫ v).f.range ≤ rk g.f.range := by
    simp only [comp_f, Lin.Map.range, Lin.Map.image_comp]; exact (Lin.Map.rk_image_le ..).trans (rk_mono (Lin.Map.image_mono _ le_top))
  refine le_antisymm (.trans (le_of_eq ?_) (l s f r)) (.trans (by rw [Category.id_comp, image.fac]) (l (factorThruImage f) (𝟙 _) (image.ι f)))
  rw [← image.fac_assoc f, reassoc_of% a, b]; rfl

theorem exists_mono_of_le (h : len X ≤ len Y) : ∃ i : X ⟶ Y, Mono i := by
  obtain ⟨g, -, l, e⟩ := (IsRich.out (k := L)).exists_general_map (Y := fun _ : Unit => X.p.range) (F := Y.p.range) (fun _ => auxiliaryOperator_top) trivial
  have k (x) : Y.p (g x) = g x := by obtain ⟨y, -, e⟩ := Lin.Map.mem_image.1 (@l (g x) (by simp)); simp [← e]
  exact ⟨⟨g.comp X.p, fun _ => k _, by simp⟩, (mono_iff_rank _).2 ((rank_eq _).trans (by rw [Lin.Map.range, Lin.Map.image_comp]; exact (e ()).trans (min_eq_left h)))⟩

omit [Complete L] [IsRich L] in
theorem map_scalar {ι κ : Type} [Finite ι] [Finite κ] {a : Op L} (h : On ∅ a.graph) (f : L.Map ι κ) (x) : (f fun i => a (x i)) = fun k => a (f x k) :=
  Lin.Map.mem_graph.1 (Op.apply_mem (On.indep (on_univ f.graph) h (by simp)) (v := Sum.elim x (f x)) (Lin.Map.mem_graph.2 rfl))

abbrev linear {K : Type} [Field K] (σ : K →+* Op L) (h : ∀ a, On ∅ (σ a).graph) : Linear K (Obj L) :=
  let m (a : K) (ι : Type) [Finite ι] : L.Map ι ι := ⟨fun x i => σ a (x i), .inter fun i => (σ a).graph.comap (.pull (Sum.map (fun _ => i) fun _ => i)),
    fun x y => Lin.Sub.mem_inter.trans <| .trans (forall_congr' fun i => .trans (by rw [Lin.Sub.mem_comap, Lin.Sub.Rel]; congr! 1; ext (_ | _) <;> simp)
      (Op.rel_graph (x := σ a) (v := fun _ => x i) (w := fun _ => y i))) funext_iff.symm⟩
  have e (a ι) [Finite ι] (x) : m a ι x = fun i => σ a (x i) := rfl
  letI (X Y : Obj L) : SMul K (X ⟶ Y) := ⟨fun a f => ⟨(m a _).comp f.f, by simp [e, map_scalar (h a)], by simp⟩⟩
  have s {X Y : Obj L} (a : K) (f : X ⟶ Y) (x) : (a • f).f x = fun i => σ a (f.f x i) := rfl
  { homModule _ _ := .ofMinimalAxioms (by intros; ext; simp [s]) (by intros; ext; simp [s]) (by intros; ext; simp [s]) (by intros; ext; simp [s])
    smul_comp _ _ _ a f g := hom_ext fun x => map_scalar (h a) g.f (f.f x)
    comp_smul _ _ _ _ _ _ := rfl }

open Laurent (lin toOp) in
theorem nonempty (K R : Type) [Field K] [OpField R] [Algebra K R] : Nonempty (Spaces K R) := by
  have : IsRich (lin R) := ⟨Laurent.Products.out.rich⟩
  let := linear ((toOp R).toRingHom.comp (algebraMap K R)) fun a => Op.lies_iff.1 ((toOp R).lies_iff.2 (lies_algebraMap a))
  refine ⟨.of (Obj (lin R)), unit _, .ofBijective ⟨ofOp.comp (toOp R).toRingHom, fun _ => rfl⟩
    (ofOp_bijective.comp ⟨(toOp R).injective, Laurent.toOp_surjective⟩), fun x => (rank_eq _).trans ?_, inferInstanceAs (IsSplit (Obj _)), exists_mono_of_le⟩
  have {L : Lin} (r : Op L) : (Arr.f (ofOp r)).range = r.range := by ext; simp [Laurent.exists_unit_fun, Laurent.unit_fun_eq]; rfl
  exact (congrArg rk (this _)).trans ((toOp R).rank_map x)

end Spaces
end RamanujanBound
