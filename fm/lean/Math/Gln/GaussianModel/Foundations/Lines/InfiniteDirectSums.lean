import Gln.GaussianModel.Foundations.Galois.Roots.AbsorbingFactor
import Gln.GaussianModel.Foundations.Flag.CompleteLattice

noncomputable section
namespace GaussianFoundations.Lines
open Lin.Sub
variable {Ω Ω' : Lin} {I J ι κ M : Type} [Finite ι] [Finite κ] [AddCommGroup M]

def place (f : ι → I) : (ι → M) →+ (I →₀ M) :=
  letI := Fintype.ofFinite ι; ∑ i, (Finsupp.singleAddHom (f i)).comp (Pi.evalAddMonoidHom (fun _ => M) i)

theorem place_apply [Fintype ι] (f : ι → I) (x : ι → M) : place f x = ∑ i, Finsupp.single (f i) (x i) := by
  simp only [place, AddMonoidHom.finsetSum_apply]; congr!

theorem place_push (f : κ → I) (g : ι → κ) (x : ι → M) : place f ((Mat.push g).app x) = place (f ∘ g) x := by
  classical
  have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
  simp only [place_apply, Mat.push_app, Finsupp.single_finsetSum]
  rw [← Finset.sum_fiberwise Finset.univ g]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i h => by simp [(Finset.mem_filter.1 h).2]

theorem place_self {f : ι → I} (h : f.Injective) (x : ι → M) (i) : place f x (f i) = x i := by
  classical
  have := Fintype.ofFinite ι
  simp [place_apply, Finsupp.single_apply, h.eq_iff]

theorem place_injective {f : ι → I} (h : f.Injective) : Function.Injective (place (M := M) f) :=
  fun x y e => funext fun i => by rw [← place_self h x, e, place_self h]

structure Ind (Ω : Lin) (I : Type) where
  group : AddSubgroup (I →₀ Ω.M)
  isSub {ι : Type} [Finite ι] (f : ι → I) : Ω.IsSub (group.comap (place f))

namespace Ind

instance : SetLike (Ind Ω I) (I →₀ Ω.M) where
  coe X := X.group
  coe_injective := by rintro ⟨X, _⟩ ⟨Y, _⟩ h; congr; exact SetLike.coe_injective h

instance : PartialOrder (Ind Ω I) := .ofSetLike (Ind Ω I) (I →₀ Ω.M)

def part (X : Ind Ω I) (f : ι → I) : Ω.Sub ι := ⟨_, X.isSub f⟩

@[simp] theorem mem_part {X : Ind Ω I} {f : ι → I} {x} : x ∈ X.part f ↔ place f x ∈ X := .rfl

abbrev on (X : Ind Ω I) (F : Finset I) : Ω.Sub F := X.part Subtype.val

@[gcongr] theorem part_mono {X Y : Ind Ω I} (h : X ≤ Y) (f : ι → I) : X.part f ≤ Y.part f := fun _ m => h m

theorem part_comp (X : Ind Ω I) (f : κ → I) (g : ι → κ) : X.part (f ∘ g) = (X.part f).comap (.push g) := by
  ext; simp only [mem_part, mem_comap, place_push]

theorem le_iff {X Y : Ind Ω I} : X ≤ Y ↔ ∀ F, X.on F ≤ Y.on F := by
  refine ⟨fun h F => part_mono h _, fun h z m => ?_⟩
  have e : place Subtype.val (fun i : z.support => z i) = z := by
    rw [place_apply, Finset.sum_coe_sort z.support fun i => Finsupp.single i (z i)]; exact z.sum_single
  rw [← e] at m ⊢; exact h _ m

theorem exists_parts (P : ∀ {ι : Type} [Finite ι], (ι → I) → Ω.Sub ι)
    (h : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : κ → I) (g : ι → κ), P (f ∘ g) = (P f).comap (.push g)) :
    ∃ X : Ind Ω I, ∀ {ι : Type} [Finite ι] (f : ι → I), X.part f = P f := by
  have key {ι κ : Type} [Finite ι] [Finite κ] {f : ι → I} {g : κ → I} {x y} (e : place f x = place g y) (m : x ∈ P f) : y ∈ P g := by
    let F := Set.range (Sum.elim f g)
    let a (i) : F := ⟨f i, .inl i, rfl⟩
    let b (k) : F := ⟨g k, .inr k, rfl⟩
    have : (Mat.push a).app x = (Mat.push b).app y := place_injective Subtype.val_injective (by rwa [place_push, place_push])
    change x ∈ P (Subtype.val ∘ a) at m; change y ∈ P (Subtype.val ∘ b)
    rw [h, mem_comap] at m ⊢; rwa [← this]
  let G : AddSubgroup (I →₀ Ω.M) :=
    { carrier := {z | ∃ (ι : Type) (_ : Finite ι) (f : ι → I), ∃ x ∈ P f, place f x = z}
      zero_mem' := ⟨Empty, inferInstance, Empty.elim, 0, zero_mem _, map_zero _⟩
      neg_mem' := fun ⟨ι, i, f, x, m, e⟩ => ⟨ι, i, f, -x, neg_mem m, by simp [e]⟩
      add_mem' := by
        rintro _ _ ⟨ι, _, f, x, m, rfl⟩ ⟨κ, _, g, y, n, rfl⟩
        refine ⟨ι ⊕ κ, inferInstance, Sum.elim f g, (Mat.push Sum.inl).app x + (Mat.push Sum.inr).app y, add_mem ?_ ?_, ?_⟩
        · rwa [← mem_comap, ← h]
        · rwa [← mem_comap, ← h]
        · rw [map_add, place_push, place_push]; rfl }
  have e {ι : Type} [Finite ι] (f : ι → I) : G.comap (place f) = (P f).group :=
    AddSubgroup.ext fun x => ⟨fun ⟨_, _, _, _, m, e⟩ => key e m, fun m => ⟨_, _, f, x, m, rfl⟩⟩
  exact ⟨⟨G, fun f => e f ▸ (P f).isSub⟩, fun f => Lin.Sub.ext fun x => SetLike.ext_iff.1 (e f) x⟩

variable [Ranked Ω] [Complete Ω] [Ranked Ω'] [Complete Ω']

theorem exists_sInf (s : Set (Ind Ω I)) :
    ∃ X : Ind Ω I, ∀ {ι : Type} [Finite ι] (f : ι → I), X.part f = Flag.glb fun Y : s => Y.1.part f :=
  exists_parts _ fun f g => le_antisymm
    (map_le_iff.1 <| Flag.le_glb fun Y => map_le_iff.2 <| (Flag.glb_le _ Y).trans (part_comp ..).le)
    (Flag.le_glb fun Y => (comap_mono _ (Flag.glb_le _ Y)).trans (part_comp ..).ge)

instance : InfSet (Ind Ω I) := ⟨fun s => (exists_sInf s).choose⟩

theorem part_sInf (s : Set (Ind Ω I)) (f : ι → I) : (sInf s).part f = Flag.glb fun Y : s => Y.1.part f := (exists_sInf s).choose_spec f

instance instCompleteLattice : CompleteLattice (Ind Ω I) := completeLatticeOfInf _ fun s =>
  ⟨fun Y m => le_iff.2 fun _ => (part_sInf ..).trans_le (Flag.glb_le (fun Y : s => Y.1.part _) ⟨Y, m⟩),
    fun _ h => le_iff.2 fun _ => (Flag.le_glb fun Y : s => part_mono (h Y.2) _).trans (part_sInf ..).ge⟩

def of (f : ι → I) (X : Ω.Sub ι) : Ind Ω I := sInf {Y | X ≤ Y.part f}

def push (f : I → J) (X : Ind Ω I) : Ind Ω J := ⨆ F : Finset I, of (fun i : F => f i) (X.on F)

def map (φ : Emb Ω Ω') (X : Ind Ω I) : Ind Ω' I := ⨆ F : Finset I, of Subtype.val (φ (X.on F))

def cross (X : Ind Ω I) (Y : Ind Ω J) : Ind Ω (I × J) :=
  ⨆ (F : Finset I) (G : Finset J), of (Prod.map Subtype.val Subtype.val) ((X.on F).tens (Y.on G))

def excess (X Y : Ind Ω I) : ENNReal := ⨆ F : Finset I, .ofReal (exc (X.on F) (Y.on F))

variable {X X' : Ind Ω I} {Y Y' : Ind Ω J}

@[gcongr] theorem of_mono (f : ι → I) {X Y : Ω.Sub ι} (h : X ≤ Y) : of f X ≤ of f Y := sInf_le_sInf fun _ => h.trans
@[gcongr] theorem push_mono (f : I → J) (h : X ≤ X') : X.push f ≤ X'.push f := iSup_mono fun _ => of_mono _ (part_mono h _)
omit [Complete Ω] in
@[gcongr] theorem map_mono (φ : Emb Ω Ω') (h : X ≤ X') : X.map φ ≤ X'.map φ := iSup_mono fun _ => of_mono _ (φ.mono (part_mono h _))
@[gcongr] theorem cross_mono (h : X ≤ X') (h' : Y ≤ Y') : X.cross Y ≤ X'.cross Y' :=
  iSup₂_mono fun _ _ => of_mono _ (tens_mono (part_mono h _) (part_mono h' _))

end Ind
end GaussianFoundations.Lines
