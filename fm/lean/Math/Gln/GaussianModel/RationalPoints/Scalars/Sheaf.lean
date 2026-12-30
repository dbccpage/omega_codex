import Gln.GaussianModel.RationalPoints.Scalars.InheritedScalars
import Gln.GaussianModel.Foundations.Sheaves.MonoidAction

noncomputable section
namespace GaussianFoundations.Sheaf
open Lin.Sub Points
variable {k : Type} [Field k] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {L : Lin} [World L] [Sheaves L]

def neutralSheaf : PHom (Neutral : Class L) (Core.lin L) :=
  ⟨sheaf, fun h h' => sheaf_inf h.1 h'.1, fun f _ => sheaf_map f, fun f _ h => sheaf_comap f h.1⟩

@[simp] theorem neutralSheaf_apply (X : L.Sub ι) : neutralSheaf X = sheaf X := rfl

variable [Module k L.M] [Scalars k L] {F F' : L.Sheaf ι} {G G' : L.Sheaf κ} {X : L.Sub ι} {Y : L.Sub κ}

instance instModuleMLin : Module k (Core.lin L).M := neutralSheaf.module k

private theorem isGraph_sheaf (a : k) : IsGraph (sheaf (scalar L a)) (a • ·) := neutralSheaf.isGraph_module a

instance : Linear k (Core.lin L) where
  graph a := ⟨_, isGraph_sheaf a⟩
  smul_mem a F x hx := by
    have h := isGraph_sheaf (L := L) a
    have e : (sheaf (scalar L a)).map .fst = ⊤ := top_unique fun y _ => ⟨Sum.elim y fun _ => a • y (), (h _).2 rfl, by simp⟩
    have m := Sheaves.map_product .fst (F := sheaf (scalar L a)) (G := F) ⟨∅, lies_sheaf (Class.scalar ..), by simp⟩
    obtain ⟨y, hy, e⟩ := (SetLike.ext_iff.1 m fun p => x p.2).1 (by simpa [e] using hx)
    have e j : y (.inl (), j) = x j := by simpa using congrFun e ((), j)
    have hy := mem_tens.1 (product_le_tens _ _ hy)
    convert hy.2 (.inr ()) using 1
    ext j; rw [Pi.smul_apply, ← e]; exact ((h _).1 (hy.1 j)).symm

@[simp] theorem sheaf_scalar (a : k) : sheaf (scalar L a) = scalar _ a := isGraph_smul_iff.1 (isGraph_sheaf a)

instance : (neutralSheaf (L := L)).KeepsScalars k := ⟨fun a => ⟨Neutral.scalar a, sheaf_scalar a⟩⟩
instance : (sat (L := L)).KeepsScalars k := Hom.keepsScalars _ fun a => by rw [← sheaf_scalar, sat_sheaf (Bdl.scalar a)]
instance (g) : (move (L := L) g).KeepsScalars k := Hom.keepsScalars _ fun a => by rw [← sheaf_scalar, move_sheaf, Lax.map_scalar]
instance (S) : (Lies (L := L) S).HasScalars k := ⟨fun a => sheaf_scalar (L := L) a ▸ lies_sheaf (Class.scalar ..)⟩
instance (G : L.Sheaf κ) : (ApartFrom G).HasScalars k := ⟨fun a => ⟨∅, Class.scalar _ a, by simp⟩⟩

variable (f : Matrix κ ι k)

theorem sheaf_kcomap (h : Bdl Y) : sheaf (Y.scalarComap f) = (sheaf Y).scalarComap f :=
  eq_of_forall_le_iff fun F => by rw [← scalarMap_le_iff_le_scalarComap, le_sheaf_iff h, le_sheaf_iff (Bdl.kcomap h), Hom.map_scalarMap, scalarMap_le_iff_le_scalarComap]
theorem sheaf_scalarMap (h : Neutral X) : sheaf (X.scalarMap₂ f) = (sheaf X).scalarMap₂ f := neutralSheaf.map_scalarMap_of_class f h
@[simp] theorem sheaf_scalarKer : sheaf (scalarKer f : L.Sub ι) = scalarKer f := by simp [sheaf_kcomap]
theorem scalarMap_sheaf_le (h : Bdl X) : (sheaf X).scalarMap₂ f ≤ sheaf (X.scalarMap₂ f) := by simp [le_sheaf_iff (Bdl.kmap h), sat_sheaf h]

private theorem height_entries {F : L.Sheaf (ι ⊕ ι × κ)} : height ((entries _ f ⊓ F).map .fst) = height (entries _ f ⊓ F) :=
  height_map_eq fun x h z => by simp_all [funext_iff, mem_entries]

theorem height_kexact (F : L.Sheaf ι) : height (F ⊓ scalarKer f) + height (F.scalarMap₂ f) = height F := by
  have t : (entries (Core.lin L) f).map .fst = ⊤ := by simpa using (scalarComap_eq_entries f (⊤ : L.Sheaf κ)).symm
  have e := height_exact ((Mat.sumFst ι).comp .snd) (entries _ f ⊓ F.comap .fst)
  rwa [← scalarMap_eq_map_entries, ← height_entries, map_inf_comap, t, top_inf_eq, inf_right_comm, inf_assoc, ← height_entries, ← inf_assoc,
    map_inf_comap, ← scalarComap_eq_entries, inf_comm] at e

theorem height_kfibre (F : L.Sheaf ι) (G : L.Sheaf κ) : height (F ⊓ G.scalarComap f) + height (F.scalarMap₂ f ⊔ G) = height F + height G := by
  have e := height_kexact f (F ⊓ G.scalarComap f)
  rw [scalarMap_inf_scalarComap, inf_assoc, inf_eq_right.2 (scalarComap_mono f bot_le)] at e
  linarith [height_kexact f F, height_sup_add_inf (F.scalarMap₂ f) G]

theorem height_scalarMap_le₂ (F : L.Sheaf ι) : height (F.scalarMap₂ f) ≤ height F := by linarith [height_kexact f F, height_nonneg (F ⊓ scalarKer f)]
theorem height_kcomap (G : L.Sheaf κ) : height (G.scalarComap f) = height G - height (scalarMap₂ f ⊤ ⊔ G) := eq_sub_of_add_eq (by simpa using height_kfibre f ⊤ G)
theorem height_kcomap_le (G : L.Sheaf κ) : height (G.scalarComap f) ≤ height G := by simp [height_kcomap]

variable {f} in
theorem sheaf_height_scalarMap_eq (h : ∀ x ∈ F, act f x = 0 → x = 0) : height (F.scalarMap₂ f) = height F := by
  simpa [show F ⊓ scalarKer f = ⊥ from le_bot_iff.1 fun x m => h x m.1 m.2] using height_kexact f F

theorem length_scalarMap_eq_length_scalarComap (F : L.Sheaf ι) (G : L.Sheaf κ) : len (F.scalarMap₂ f) G = len F (G.scalarComap f) := by rw [len, len_eq]; linarith [height_kfibre f F G]
theorem length_scalarMap_le (s : sat F ≤ sat F') : len (F.scalarMap₂ f) (F'.scalarMap₂ f) ≤ len F F' := length_scalarMap_eq_length_scalarComap f F _ ▸ len_mono le_rfl (le_scalarComap_scalarMap ..) s
theorem len_kcomap_le (s : sat G ≤ sat G') : len (G.scalarComap f) (G'.scalarComap f) ≤ len G G' := length_scalarMap_eq_length_scalarComap f _ G' ▸ len_mono (scalarMap_scalarComap_le ..) le_rfl s

theorem scalarMap_product {H : L.Sheaf μ} (h : Apart F H) : F.scalarMap₂ f ⊠ H = (F ⊠ H).scalarMap₂ (kroneckerOneRight μ f) := by
  have e : sheaf (entries L f) = entries _ f := neutralSheaf.map_entries fun _ _ => PHom.KeepsScalars.keeps _
  have a : Apart (entries (Core.lin L) f) H := (ApartFrom H).entries fun _ _ => Class.scalar ..
  have := Fintype.ofFinite ι
  rw [scalarMap_eq_map_entries, Sheaves.map_product _ (by apart), inf_comm, ← e, inf_sheaf_product (by apart) (e ▸ a), e, comap_product _ h]
  ext y; constructor
  · rintro ⟨x, ⟨⟨m, -⟩, n⟩, rfl⟩
    exact ⟨_, m, by ext p; simp [act_apply, fun b => mem_entries.1 (mem_left.1 n b)]⟩
  · rintro ⟨x, m, rfl⟩
    have r := mem_right.1 (product_le_right _ _ m)
    refine ⟨fun p => p.1.elim (fun i => x (i, p.2)) fun q => f q.2 q.1 • x (q.1, p.2), ⟨⟨by simpa using m, mem_right.2 ?_⟩,
      mem_left.2 fun _ => mem_entries.2 fun _ _ => rfl⟩, by ext; simp [act_apply]⟩
    exact Sum.forall.2 ⟨r, fun q => H.smul_mem (f q.2 q.1) (r q.1)⟩

end GaussianFoundations.Sheaf
