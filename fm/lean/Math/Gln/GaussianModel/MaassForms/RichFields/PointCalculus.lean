import Gln.GaussianModel.Foundations.Classes.Main
import Gln.GaussianModel.Foundations.Sites.Independence

noncomputable section
namespace Maass
open GaussianFoundations Lin.Sub Filter Topology
variable {L L' : Lin} [Ranked L] [Ranked L'] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {P : Class L} {X Y : L.Sub ι}

structure PSpec (P : Class L) (L' : Lin) [Ranked L'] where
  toFun : ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι
  rk_eq {ι : Type} [Finite ι] {X : L.Sub ι} : P X → rk (toFun X) = rk X
  le_comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : L.Sub ι} {Y : L.Sub κ} :
    P X → P Y → X ≤ Y.comap f → toFun X ≤ (toFun Y).comap f

instance : CoeFun (PSpec P L') fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι := ⟨fun x => @PSpec.toFun _ _ _ _ _ x⟩

def _root_.GaussianFoundations.Spec.toPSpec (x : Spec L L') (P : Class L) : PSpec P L' := ⟨fun X => x X, fun _ => x.rk_eq _, fun _ _ => x.le_comap⟩

@[simp] theorem _root_.GaussianFoundations.Spec.toPSpec_apply (x : Spec L L') : x.toPSpec P X = x X := rfl

namespace PSpec
variable (x : PSpec P L')
attribute [simp] rk_eq

@[simp] theorem map_top : x (⊤ : L.Sub ι) = ⊤ := eq_of_le_of_rk_le le_top (by simp)
@[simp] theorem map_bot : x (⊥ : L.Sub ι) = ⊥ := rk_eq_zero.1 (by rw [x.rk_eq P.bot, rk_bot])

theorem mono (h : P X) (h' : P Y) (l : X ≤ Y) : x X ≤ x Y := by simpa using x.le_comap (f := 1) h h' (by simpa using l)
theorem map_le (f : Mat ι κ) (h : P X) : (x X).map f ≤ x (X.map f) := map_le_iff.2 (x.le_comap h (P.map h) (map_le_iff.1 le_rfl))
theorem comap_le (f : Mat κ ι) (h : P X) : x (X.comap f) ≤ (x X).comap f := x.le_comap (P.comap h) h le_rfl
theorem inf_le (h : P X) (h' : P Y) : x (X ⊓ Y) ≤ x X ⊓ x Y :=
  le_inf (x.mono (P.inf h h') h inf_le_left) (x.mono (P.inf h h') h' inf_le_right)
theorem sup_le (h : P X) (h' : P Y) : x X ⊔ x Y ≤ x (X ⊔ Y) :=
  _root_.sup_le (x.mono h (P.sup h h') le_sup_left) (x.mono h' (P.sup h h') le_sup_right)
theorem finsetInf_le {β : Type*} {s : Finset β} {X : β → L.Sub ι} (h : ∀ a ∈ s, P (X a)) : x (s.inf X) ≤ s.inf fun a => x (X a) :=
  Finset.le_inf fun a m => x.mono (P.finsetInf h) (h a m) (Finset.inf_le m)
theorem finsetSup_le {β : Type*} {s : Finset β} {X : β → L.Sub ι} (h : ∀ a ∈ s, P (X a)) : (s.sup fun a => x (X a)) ≤ x (s.sup X) :=
  Finset.sup_le fun a m => x.mono (h a m) (P.finsetSup h) (Finset.le_sup m)
theorem inter_le {X : α → L.Sub ι} (h : ∀ a, P (X a)) : x (inter X) ≤ inter fun a => x (X a) := x.finsetInf_le fun a _ => h a

theorem rk_sup_le (h : P X) (h' : P Y) : rk (x X ⊔ x Y) ≤ rk (X ⊔ Y) := (rk_mono (x.sup_le h h')).trans (x.rk_eq (P.sup h h')).le
theorem le_rk_inf (h : P X) (h' : P Y) : rk (X ⊓ Y) ≤ rk (x X ⊓ x Y) := (x.rk_eq (P.inf h h')).ge.trans (rk_mono (x.inf_le h h'))

theorem exc_value_le₂ (h : P X) (h' : P Y) : exc (x X) (x Y) ≤ exc X Y := by simpa [exc, h'] using x.rk_sup_le h h'
theorem dist_le (h : P X) (h' : P Y) : dist (x X) (x Y) ≤ dist X Y := add_le_add (x.exc_value_le₂ h h') (x.exc_value_le₂ h' h)
theorem lipschitzOn : LipschitzOnWith 1 (fun X : L.Sub ι => x X) {X | P X} := .mk_one fun _ h _ => x.dist_le h
theorem continuousOn : ContinuousOn (fun X : L.Sub ι => x X) {X | P X} := x.lipschitzOn.continuousOn

protected theorem continuous {T : Type*} [TopologicalSpace T] {X : T → L.Sub ι} (h : ∀ t, P (X t)) (c : Continuous X) :
    Continuous fun t => x (X t) := x.continuousOn.comp_continuous c h

protected theorem tendsto {T : Type*} {l : Filter T} {Y : T → L.Sub ι} (h : ∀ᶠ t in l, P (Y t)) (h' : P X) (c : Tendsto Y l (𝓝 X)) :
    Tendsto (fun t => x (Y t)) l (𝓝 (x X)) := (x.continuousOn X h').tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨c, h⟩)

theorem eq_of_le {Z : L'.Sub ι} (h : P X) (l : x X ≤ Z) (r : rk Z ≤ rk X) : x X = Z := eq_of_le_of_rk_le l (by rwa [x.rk_eq h])
theorem eq_of_ge {Z : L'.Sub ι} (h : P X) (l : Z ≤ x X) (r : rk X ≤ rk Z) : x X = Z := (eq_of_le_of_rk_le l (by rwa [x.rk_eq h])).symm

theorem map_inf_of_rk (h : P X) (h' : P Y) (r : rk (x X ⊓ x Y) ≤ rk (X ⊓ Y)) : x (X ⊓ Y) = x X ⊓ x Y :=
  x.eq_of_le (P.inf h h') (x.inf_le h h') r
theorem map_sup_of_rk (h : P X) (h' : P Y) (r : rk (X ⊔ Y) ≤ rk (x X ⊔ x Y)) : x (X ⊔ Y) = x X ⊔ x Y :=
  x.eq_of_ge (P.sup h h') (x.sup_le h h') r
theorem map_map_of_rk (f : Mat ι κ) (h : P X) (r : rk (X.map f) ≤ rk ((x X).map f)) : x (X.map f) = (x X).map f :=
  x.eq_of_ge (P.map h) (x.map_le f h) r
theorem map_comap_of_rk (f : Mat κ ι) (h : P X) (r : rk ((x X).comap f) ≤ rk (X.comap f)) : x (X.comap f) = (x X).comap f :=
  x.eq_of_le (P.comap h) (x.comap_le f h) r

theorem dist_inf (h : P X) (h' : P Y) : dist (x (X ⊓ Y)) (x X ⊓ x Y) = exc X Y - exc (x X) (x Y) := by
  rw [dist_of_le (x.inf_le h h'), excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, x.rk_eq h, x.rk_eq (P.inf h h')]; ring
theorem dist_sup (h : P X) (h' : P Y) : dist (x (X ⊔ Y)) (x X ⊔ x Y) = exc X Y - exc (x X) (x Y) := by
  rw [dist_comm, dist_of_le (x.sup_le h h'), exc, exc, x.rk_eq h', x.rk_eq (P.sup h h')]; ring
theorem map_inf_iff (h : P X) (h' : P Y) : x (X ⊓ Y) = x X ⊓ x Y ↔ x (X ⊔ Y) = x X ⊔ x Y := by
  rw [← dist_eq_zero, x.dist_inf h h', ← x.dist_sup h h', dist_eq_zero]

@[simp] theorem map_sigma {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ a, L.Sub (ι a)} (h : ∀ a, P (X a)) :
    x (sigma X) = sigma fun a => x (X a) :=
  have := Fintype.ofFinite α
  x.eq_of_le (P.sigma h) (le_inter_iff.2 fun a => x.le_comap (P.sigma h) (h a) (Lin.Sub.inter_le _ a)) (by simp [h])
@[simp] theorem map_pi {X : α → L.Sub ι} (h : ∀ a, P (X a)) : x (.pi X) = .pi fun a => x (X a) :=
  have := Fintype.ofFinite α
  x.eq_of_le (P.pi h) (le_inter_iff.2 fun a => x.le_comap (P.pi h) (h a) (Lin.Sub.inter_le _ a)) (by simp [h])
@[simp] theorem map_right (h : P X) : x (X.right κ) = (x X).right κ := x.map_pi fun _ => h
@[simp] theorem map_left (h : P X) : x (X.left κ) = (x X).left κ :=
  x.eq_of_le (P.left h) (le_inter_iff.2 fun a => x.le_comap (P.left h) h (Lin.Sub.inter_le _ a)) (by simp [h])
@[simp] theorem map_pow {Q : L.Sub Unit} (h : P Q) : x (Q.pow κ) = (x Q).pow κ :=
  x.eq_of_le (P.pow h) (le_inter_iff.2 fun a => x.le_comap (P.pow h) h (Lin.Sub.inter_le _ a)) (by simp [h])
@[simp] theorem map_reindex (e : ι ≃ κ) (h : P X) : x (X.reindex e) = (x X).reindex e :=
  x.eq_of_le (P.reindex h) (x.comap_le _ h) (by simp [h])
@[simp] theorem map_prod {Y : L.Sub κ} (h : P X) (h' : P Y) : x (X.prod Y) = (x X).prod (x Y) :=
  x.eq_of_le (P.prod h h') (le_inf (x.le_comap (P.prod h h') h inf_le_left) (x.le_comap (P.prod h h') h' inf_le_right)) (by simp [h, h'])
@[simp] theorem map_comap_fst (h : P X) : x (X.comap (.fst : Mat (ι ⊕ κ) ι)) = (x X).comap .fst := by
  simpa only [Lin.Sub.prod, x.map_top, Lin.Sub.comap_top, inf_top_eq] using x.map_prod h (P.top (ι := κ))
@[simp] theorem map_comap_snd (h : P X) : x (X.comap (.snd : Mat (κ ⊕ ι) ι)) = (x X).comap .snd := by
  simpa only [Lin.Sub.prod, x.map_top, Lin.Sub.comap_top, top_inf_eq] using x.map_prod (P.top (ι := κ)) h

variable {R : L.Sub (ι ⊕ κ)} {f : L.Map ι κ} {f' : L'.Map ι κ} {Y : L.Sub κ}

@[simp] theorem map_relSymm (h : P R) : x R.relSymm = (x R).relSymm := x.eq_of_le (P.relSymm h) (x.comap_le _ h) (by simp [h])

@[simp] theorem map_relOfMat (m : Mat ι κ) : x (relOfMat m) = relOfMat m :=
  x.eq_of_le P.relOfMat ((x.comap_le _ P.bot).trans (by rw [x.map_bot]; rfl)) (by simp only [← Lin.Map.graph_ofMat, Lin.Map.rk_graph, le_rfl])

theorem rk_comap_fst_inf (R : L.Sub (ι ⊕ κ)) (X : L.Sub ι) : rk (X.comap .fst ⊓ R) = rk (X ⊓ R.map .fst) + rk (R.comap .inr) := by
  rw [← rk_map_fst_add, inf_comm, Lin.Sub.map_inf_comap, inf_comm]
  congr 2; ext; simp

theorem map_restrict (r : P R) (h : P X) (l : X ≤ R.map .fst) (u : rk ((x R).comap .inr) ≤ rk (R.comap .inr)) :
    x (X.comap .fst ⊓ R) = (x X).comap .fst ⊓ x R := by
  rw [← x.map_comap_fst h]
  refine x.map_inf_of_rk (P.comap h) r ?_
  rw [x.map_comap_fst h, rk_comap_fst_inf, rk_comap_fst_inf, inf_eq_left.2 l, ← x.rk_eq h]
  exact add_le_add (rk_mono inf_le_left) u

theorem relImage_le (r : P R) (h : P X) (l : X ≤ R.map .fst) (u : rk ((x R).comap .inr) ≤ rk (R.comap .inr)) :
    (x R).relImage (x X) ≤ x (R.relImage X) := by
  rw [relImage, ← x.map_restrict r h l u]; exact x.map_le _ (P.inf (P.comap h) r)

theorem map_relImage_of_rk (r : P R) (h : P X) (l : X ≤ R.map .fst) (u : rk ((x R).comap .inr) ≤ rk (R.comap .inr))
    (e : rk (R.relImage X) ≤ rk ((x R).relImage (x X))) : x (R.relImage X) = (x R).relImage (x X) :=
  x.eq_of_ge (P.relImage r h) (x.relImage_le r h l u) e

theorem exists_map (m : P.HasMap f) (u : (x f.graph).comap .inr = ⊥) : ∃ f' : L'.Map ι κ, x f.graph = f'.graph :=
  ⟨.ofGraph _ (rk_eq_card.1 (by simpa [u, rk_bot, x.rk_eq m] using rk_map_fst_add (x f.graph))) u, by simp⟩

theorem image_le (m : P.HasMap f) (e : x f.graph = f'.graph) (h : P X) : f'.image (x X) ≤ x (f.image X) := by
  rw [Lin.Map.image, ← e]; exact x.relImage_le m h (by simp) (by simp [e, rk_bot])

theorem le_preimage (m : P.HasMap f) (e : x f.graph = f'.graph) (h : P X) (h' : P Y) (l : X ≤ f.preimage Y) : x X ≤ f'.preimage (x Y) :=
  Lin.Map.image_le_iff.1 ((x.image_le m e h).trans (x.mono (m.image h) h' (Lin.Map.image_le_iff.2 l)))

theorem preimage_le (m : P.HasMap f) (e : x f.graph = f'.graph) (h : P Y) : x (f.preimage Y) ≤ f'.preimage (x Y) :=
  x.le_preimage m e (m.preimage h) h le_rfl

theorem map_image (m : P.HasMap f) (e : x f.graph = f'.graph) (h : P X) (i : Function.Injective f') : x (f.image X) = f'.image (x X) :=
  x.eq_of_ge (m.image h) (x.image_le m e h) (by rw [f'.rk_image_eq _ i, x.rk_eq h]; exact f.rk_image_le X)

theorem map_preimage (m : P.HasMap f) (e : x f.graph = f'.graph) (h : P Y) (s : Function.Surjective f') :
    x (f.preimage Y) = f'.preimage (x Y) := by
  refine x.eq_of_le (m.preimage h) (x.preimage_le m e h) ?_
  have := excess_mono₃ (le_top (a := f.range)) (le_refl Y)
  rw [Lin.Map.rk_preimage, Lin.Map.rk_preimage, f'.surjective_iff.1 s]
  simp only [excess_of_ge₂ le_top, rk_top, x.rk_eq h] at this ⊢; linarith

theorem map_map_of_sups {C : Class L} (l : C ≤ P) (s : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X Y : L.Sub ι⦄, C X → C Y → rk (X ⊔ Y) ≤ rk (x X ⊔ x Y))
    (m : Mat ι κ) (h : C X) : x (X.map m) = (x X).map m := by
  have e {L : Lin} [Ranked L] (X : L.Sub ι) : rk (X.prod ⊥ ⊔ relOfMat m) = rk (X.map m) + Nat.card ι := by
    have a : (X.prod ⊥ ⊓ relOfMat m).map .fst = X ⊓ ker m := by ext; simp only [mem_map_fst]; simp
    have b : (X.prod ⊥ ⊓ relOfMat m).comap .inr = ⊥ := by rw [← relImage_bot]; ext; simp +contextual
    have c := rk_map_fst_add (X.prod ⊥ ⊓ relOfMat m)
    have d := rk_sup_add_inf (X.prod ⊥) (relOfMat m)
    have g := (Lin.Map.ofMat m : L.Map ι κ).rk_graph
    simp only [a, b, rk_bot, rk_prod, Lin.Map.graph_ofMat] at c d g
    linarith [rk_exact m X]
  have := s (C.prod h C.bot) (C.relOfMat (f := m))
  rw [x.map_prod (l h) P.bot, x.map_bot, x.map_relOfMat, e, e] at this
  exact x.map_map_of_rk m (l h) (by linarith)

end PSpec
end Maass

namespace GaussianFoundations.Spec
open Lin.Sub
variable {L L' : Lin} [Ranked L] [Ranked L'] {ι κ : Type} [Finite ι] [Finite κ] (x : Spec L L') {X Y : L.Sub ι} {Z : L'.Sub ι}

theorem finsetInf_le {β : Type*} (s : Finset β) (X : β → L.Sub ι) : x (s.inf X) ≤ s.inf fun a => x (X a) :=
  (x.toPSpec ⊤).finsetInf_le fun _ _ => trivial
theorem finsetSup_le {β : Type*} (s : Finset β) (X : β → L.Sub ι) : (s.sup fun a => x (X a)) ≤ x (s.sup X) :=
  (x.toPSpec ⊤).finsetSup_le fun _ _ => trivial
theorem rk_sup_le (X Y : L.Sub ι) : rk (x X ⊔ x Y) ≤ rk (X ⊔ Y) := (x.toPSpec ⊤).rk_sup_le trivial trivial
theorem le_rk_inf (X Y : L.Sub ι) : rk (X ⊓ Y) ≤ rk (x X ⊓ x Y) := (x.toPSpec ⊤).le_rk_inf trivial trivial
theorem eq_of_le : x X ≤ Z → rk Z ≤ rk X → x X = Z := (x.toPSpec ⊤).eq_of_le trivial
theorem eq_of_ge : Z ≤ x X → rk X ≤ rk Z → x X = Z := (x.toPSpec ⊤).eq_of_ge trivial
theorem map_inf_of_rk : rk (x X ⊓ x Y) ≤ rk (X ⊓ Y) → x (X ⊓ Y) = x X ⊓ x Y := x.eq_of_le (x.inf_le X Y)
theorem map_sup_of_rk : rk (X ⊔ Y) ≤ rk (x X ⊔ x Y) → x (X ⊔ Y) = x X ⊔ x Y := x.eq_of_ge (x.sup_le X Y)
theorem map_map_of_rk (f : Mat ι κ) : rk (X.map f) ≤ rk ((x X).map f) → x (X.map f) = (x X).map f := x.eq_of_ge (x.map_le X f)
theorem map_comap_of_rk (f : Mat κ ι) : rk ((x X).comap f) ≤ rk (X.comap f) → x (X.comap f) = (x X).comap f := x.eq_of_le (x.comap_le X f)
theorem dist_inf (X Y : L.Sub ι) : dist (x (X ⊓ Y)) (x X ⊓ x Y) = exc X Y - exc (x X) (x Y) := (x.toPSpec ⊤).dist_inf trivial trivial
theorem dist_sup (X Y : L.Sub ι) : dist (x (X ⊔ Y)) (x X ⊔ x Y) = exc X Y - exc (x X) (x Y) := (x.toPSpec ⊤).dist_sup trivial trivial
theorem map_inf_iff : x (X ⊓ Y) = x X ⊓ x Y ↔ x (X ⊔ Y) = x X ⊔ x Y := (x.toPSpec ⊤).map_inf_iff trivial trivial
theorem map_comap_fst (X : L.Sub ι) : x (X.comap (.fst : Mat (ι ⊕ κ) ι)) = (x X).comap .fst := (x.toPSpec ⊤).map_comap_fst trivial
theorem map_comap_snd (X : L.Sub ι) : x (X.comap (.snd : Mat (κ ⊕ ι) ι)) = (x X).comap .snd := (x.toPSpec ⊤).map_comap_snd trivial

variable {R : L.Sub (ι ⊕ κ)} {f : L.Map ι κ} {f' : L'.Map ι κ} {Y : L.Sub κ}

theorem map_relSymm (R : L.Sub (ι ⊕ κ)) : x R.relSymm = (x R).relSymm := (x.toPSpec ⊤).map_relSymm trivial
theorem map_relOfMat (m : Mat ι κ) : x (relOfMat m) = relOfMat m := (x.toPSpec ⊤).map_relOfMat m
theorem relImage_le : X ≤ R.map .fst → rk ((x R).comap .inr) ≤ rk (R.comap .inr) → (x R).relImage (x X) ≤ x (R.relImage X) :=
  (x.toPSpec ⊤).relImage_le trivial trivial
theorem exists_map : (x f.graph).comap .inr = ⊥ → ∃ f' : L'.Map ι κ, x f.graph = f'.graph := (x.toPSpec ⊤).exists_map trivial
theorem image_le (e : x f.graph = f'.graph) (X : L.Sub ι) : f'.image (x X) ≤ x (f.image X) := (x.toPSpec ⊤).image_le trivial e trivial
theorem le_preimage (e : x f.graph = f'.graph) : X ≤ f.preimage Y → x X ≤ f'.preimage (x Y) :=
  (x.toPSpec ⊤).le_preimage trivial e trivial trivial
theorem preimage_le (e : x f.graph = f'.graph) (Y : L.Sub κ) : x (f.preimage Y) ≤ f'.preimage (x Y) := x.le_preimage e le_rfl
theorem map_image (e : x f.graph = f'.graph) (X : L.Sub ι) : Function.Injective f' → x (f.image X) = f'.image (x X) :=
  (x.toPSpec ⊤).map_image trivial e trivial
theorem map_preimage (e : x f.graph = f'.graph) (Y : L.Sub κ) : Function.Surjective f' → x (f.preimage Y) = f'.preimage (x Y) :=
  (x.toPSpec ⊤).map_preimage trivial e trivial

end GaussianFoundations.Spec
