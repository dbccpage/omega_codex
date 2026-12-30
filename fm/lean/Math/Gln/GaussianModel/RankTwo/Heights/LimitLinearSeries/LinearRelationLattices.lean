import Gln.GaussianModel.RankTwo.Lattices.RayClasses
import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.ApproximateInclusions
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Uniform

noncomputable section
namespace RankTwoForms.Heights.Limit
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField ValuedField.Hall
variable {E K : Lin} [Tensor E] [Tensor K] [ValuedField K] {α ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {S T : Set Site} {c c' : ℝ}

variable (E K) in
structure Family where
  neutral : SubField E
  rich : neutral.Rich
  all : ⊤ ≤ old neutral
  emb : MainLog → SitedFieldEmbedding E K
  trivial (u) : Neutral neutral (emb u)
  Costs (c : ℝ) {ι : Type} [Finite ι] (X : E.Sub ι) : Prop
  mono {ι : Type} [Finite ι] {c c'} {X : E.Sub ι} : Costs c X → c ≤ c' → Costs c' X
  of_neutral {ι : Type} [Finite ι] {X : E.Sub ι} : neutral X → Costs 0 X
  inf {ι : Type} [Finite ι] {c c'} {X Y : E.Sub ι} : Costs c X → Costs c' Y → Costs (c + c') (X ⊓ Y)
  map {ι κ : Type} [Finite ι] [Finite κ] {c} {X : E.Sub ι} : Costs c X → ∀ f : Mat ι κ, Costs c (X.map f)
  comap {ι κ : Type} [Finite ι] [Finite κ] {c} {X : E.Sub κ} : Costs c X → ∀ f : Mat ι κ, Costs c (X.comap f)

namespace Family
variable (F : Family E K)

theorem relComp {R : E.Sub (ι ⊕ κ)} {Q : E.Sub (κ ⊕ μ)} (q : F.Costs c' Q) (r : F.Costs c R) : F.Costs (c + c') (Q.relComp R) :=
  F.map (F.inf (F.comap r _) (F.comap (F.comap q _) _)) _

theorem inter [Finite α] {X : α → E.Sub ι} (h : ∀ a, F.Costs c (X a)) : F.Costs (Nat.card α * c) (inter X) := by
  have := Fintype.ofFinite α
  have (s : Finset α) : F.Costs (s.card * c) (s.inf X) := by
    induction s using Finset.cons_induction with
    | empty => simpa using F.of_neutral (ι := ι) (Class.top _)
    | cons a s _ k => rw [Finset.inf_cons]; exact F.mono (F.inf (h a) k) (by simp; linarith)
  convert this .univ <;> simp [SetLike.ext_iff]

def IsBoundedRelationImage (c : ℝ) (S : Set Site) (G : MainLog → K.Mod ι) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (Ψ : E.Sub (κ ⊕ ι)), F.Costs c Ψ ∧ On S Ψ ∧ ∀ u, (sub (F.emb u Ψ)).relImage (ball 0) = G u

theorem relationLattice_ball_zero : F.IsBoundedRelationImage 0 S fun _ => (ball 0 : K.Mod ι) :=
  ⟨ι, ‹_›, relOfMat 1, F.of_neutral (Class.relOfMat _), Class.relOfMat _, by simp⟩

namespace IsBoundedRelationImage
variable {F} {G G' : MainLog → K.Mod ι} (h : F.IsBoundedRelationImage c S G)
include h

theorem mono (l : c ≤ c' := by linarith) (s : S ⊆ T := by sites) : F.IsBoundedRelationImage c' T G := let ⟨κ, _, Ψ, a, b, e⟩ := h; ⟨κ, _, Ψ, F.mono a l, On.mono b s, e⟩
theorem congr (k : ∀ u, G u = G' u) : F.IsBoundedRelationImage c S G' := funext k ▸ h

theorem lies (u) : Lies S (G u) := let ⟨_, _, _, _, b, e⟩ := h; e u ▸ Class.relImage _ (lies_sub.2 ((F.emb u).on b)) (lies_ball ..)

theorem relImage {R : E.Sub (ι ⊕ κ)} (r : F.Costs c' R) (o : On S R) : F.IsBoundedRelationImage (c + c') S fun u => (sub (F.emb u R)).relImage (G u) :=
  let ⟨κ, _, Ψ, a, b, e⟩ := h; ⟨κ, inferInstance, R.relComp Ψ, F.relComp r a, Class.relComp _ o b, by simp [e]⟩

theorem relPreimage {R : E.Sub (κ ⊕ ι)} (r : F.Costs c' R) (o : On S R) : F.IsBoundedRelationImage (c + c') S fun u => (sub (F.emb u R)).relPreimage (G u) := by
  simpa using h.relImage (R := R.relSymm) (F.comap r _) (Class.relSymm _ o)

theorem map (f : Mat ι κ) : F.IsBoundedRelationImage c S fun u => (G u).map f := by
  simpa using h.relImage (R := relOfMat f) (F.of_neutral (Class.relOfMat _)) (Class.relOfMat _)

theorem comap (f : Mat κ ι) : F.IsBoundedRelationImage c S fun u => (G u).comap f := by
  simpa using h.relPreimage (R := relOfMat f) (F.of_neutral (Class.relOfMat _)) (Class.relOfMat _)

theorem prod {H : MainLog → K.Mod κ} (k : F.IsBoundedRelationImage c' S H) : F.IsBoundedRelationImage (c + c') S fun u => (G u).prod (H u) := by
  obtain ⟨⟨_, _, Ψ, a, b, e⟩, _, _, Φ, a', b', e'⟩ := And.intro h k
  exact ⟨_, inferInstance, Ψ.relProd Φ, F.inf (F.comap a _) (F.comap a' _), Class.relProd _ b b', fun u => by
    rw [← ball_prod, Hom.map_relProd, Hom.map_relProd, relImage_relProd, e, e']⟩

theorem inf (k : F.IsBoundedRelationImage c' S G') : F.IsBoundedRelationImage (c + c') S fun u => G u ⊓ G' u := ((h.prod k).comap (.pair 1 1)).congr fun u => by ext; simp

theorem sup (k : F.IsBoundedRelationImage c' S G') : F.IsBoundedRelationImage (c + c') S fun u => G u ⊔ G' u := by
  simp only [Lin.Sub.sup_eq_map (G _) (G' _)]; exact (h.prod k).map _

theorem left (μ : Type) [Finite μ] : F.IsBoundedRelationImage (Nat.card μ * c) S fun u => (G u).left μ := by
  obtain ⟨κ, _, Ψ, a, b, e⟩ := h
  refine ⟨κ × μ, inferInstance, Lin.Sub.inter fun k : μ => Ψ.comap ((Mat.pull (·, k)).prod (.pull (·, k))), F.inter fun _ => F.comap a _,
    Class.inter _ fun _ => Class.comap _ b, fun u => ?_⟩
  have this (x y) : (sub (F.emb u (Lin.Sub.inter fun k : μ => Ψ.comap ((Mat.pull (·, k)).prod (.pull (·, k)))))).Rel x y ↔
      ∀ k, (sub (F.emb u Ψ)).Rel (fun i => x (i, k)) fun i => y (i, k) := by
    simp only [Hom.map_inter, Hom.map_comap]
    exact mem_inter.trans (forall_congr' fun k => rel_comap_prod.trans (by simp [Function.comp_def]))
  ext y
  simp only [mem_relImage, this, mem_left, ← e, ← ball_left (ι := κ) (κ := μ)]
  exact ⟨fun ⟨x, a, b⟩ k => ⟨_, a k, b k⟩, fun h => by choose x a b using h; exact ⟨fun q => x q.2 q.1, a, b⟩⟩

end IsBoundedRelationImage

theorem relationLattice_sub_emb {X : E.Sub ι} (h : F.Costs c X) (o : On S X) : F.IsBoundedRelationImage c S fun u => sub (F.emb u X) :=
  ⟨Unit, inferInstance, X.comap .snd, F.comap h _, Class.comap _ o, fun u => by ext; simpa using fun _ => ⟨0, zero_mem _⟩⟩

theorem relationLattice_lat_emb {X : E.Sub ι} (h : F.Costs c X) (o : On S X) : F.IsBoundedRelationImage c S fun u => lat (F.emb u X) := ((F.relationLattice_sub_emb h o).inf F.relationLattice_ball_zero).mono

theorem isBoundedRelationImage_finsetSup {G : α → MainLog → K.Mod ι} (s : Finset α) (h : ∀ a, F.IsBoundedRelationImage c S (G a)) : F.IsBoundedRelationImage (s.card * c) S fun u => s.sup (G · u) := by
  induction s using Finset.cons_induction with
  | empty => simpa using F.relationLattice_sub_emb (ι := ι) (S := S) (F.of_neutral (Class.bot _)) (Class.bot _)
  | cons a s _ k => simp only [Finset.sup_cons]; exact ((h a).sup k).mono (by simp; linarith)

end Family
end RankTwoForms.Heights.Limit
