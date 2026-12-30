import Gln.GaussianModel.SteinbergRankThree.Surface.Copies
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.GroundFieldEmbeddings
namespace SteinbergRankThree.Frame
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset

variable {Ω Ω' Ω'' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] [Tensor Ω''] [Complete Ω''] {G : HaarGroup} {P P' P'' A I ι κ α : Type}
  [MulAction G P] [MulAction G P'] [MulAction G P''] [Finite ι] [Finite κ] [Finite α] {b : ℝ} {x : A → P} {y : A → P'} {z : A → P''}
  {T : I → Frame Ω G P} {U : I → Frame Ω' G P'} {V : I → Frame Ω'' G P''} {X X' : Ω.Sub ι} {Y Y' : Ω'.Sub ι} {B B' : Frame Ω' G P'} {i j : I}
  {ψ : Profile G} {S : Surface Ω G P} {S' : Surface Ω' G P'} {F : S.Ground} {F' : S'.Ground}

inductive Parallel (b : ℝ) (x : A → P) (y : A → P') (T : I → Frame Ω G P) (U : I → Frame Ω' G P') : ∀ {ι : Type} [Finite ι], Ω.Sub ι → Ω'.Sub ι → Prop
  | top {ι : Type} [Finite ι] : Parallel b x y T U (⊤ : Ω.Sub ι) ⊤
  | space (i : I) : Parallel b x y T U (T i).space (U i).space
  | K (i : I) (a : A) (ψ : Profile G) : Parallel b x y T U ((T i).K (x a) ψ) ((U i).K (y a) ψ)
  | D {i j : I} {ψ : Profile G} : i ≠ j → b * ψ.peak ≤ (U i).width → b * ψ.peak ≤ (U j).width → Parallel b x y T U ((T i).D (T j) ψ) ((U i).D (U j) ψ)
  | inf {ι : Type} [Finite ι] {X X' : Ω.Sub ι} {Y Y'} : Parallel b x y T U X Y → Parallel b x y T U X' Y' → Parallel b x y T U (X ⊓ X') (Y ⊓ Y')
  | map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : Ω.Sub ι} {Y : Ω'.Sub ι} : Parallel b x y T U X Y → Parallel b x y T U (X.map f) (Y.map f)
  | comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat κ ι) {X : Ω.Sub ι} {Y : Ω'.Sub ι} : Parallel b x y T U X Y →
      Parallel b x y T U (X.comap f) (Y.comap f)

namespace Parallel

theorem bot : Parallel b x y T U (⊥ : Ω.Sub ι) ⊥ := by simpa only [map_zero_mat] using map (0 : Mat ι ι) (top (b := b) (x := x) (y := y) (T := T) (U := U))

theorem prod {X' : Ω.Sub κ} {Y'} (h : Parallel b x y T U X Y) (k : Parallel b x y T U X' Y') : Parallel b x y T U (X.prod X') (Y.prod Y') :=
  (h.comap _).inf (k.comap _)

theorem sup (h : Parallel b x y T U X Y) (k : Parallel b x y T U X' Y') : Parallel b x y T U (X ⊔ X') (Y ⊔ Y') := by
  simp only [Lin.Sub.sup_eq_map]; exact (h.prod k).map _

theorem finsetInf {β : Type*} {s : Finset β} {X : β → Ω.Sub ι} {Y : β → Ω'.Sub ι} (h : ∀ a ∈ s, Parallel b x y T U (X a) (Y a)) :
    Parallel b x y T U (s.inf X) (s.inf Y) := by
  induction s using cons_induction with
  | empty => exact top
  | cons a s _ ih => rw [forall_mem_cons] at h; simpa only [inf_cons] using h.1.inf (ih h.2)

theorem finsetSup {β : Type*} {s : Finset β} {X : β → Ω.Sub ι} {Y : β → Ω'.Sub ι} (h : ∀ a ∈ s, Parallel b x y T U (X a) (Y a)) :
    Parallel b x y T U (s.sup X) (s.sup Y) := by
  induction s using cons_induction with
  | empty => exact bot
  | cons a s _ ih => rw [forall_mem_cons] at h; simpa only [sup_cons] using h.1.sup (ih h.2)

theorem inter {X : α → Ω.Sub ι} {Y : α → Ω'.Sub ι} (h : ∀ a, Parallel b x y T U (X a) (Y a)) : Parallel b x y T U (.inter X) (.inter Y) :=
  finsetInf fun a _ => h a

theorem pi {X : α → Ω.Sub ι} {Y : α → Ω'.Sub ι} (h : ∀ a, Parallel b x y T U (X a) (Y a)) : Parallel b x y T U (.pi X) (.pi Y) :=
  inter fun a => (h a).comap _

theorem sigma {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ a, Ω.Sub (ι a)} {Y : ∀ a, Ω'.Sub (ι a)} (h : ∀ a, Parallel b x y T U (X a) (Y a)) :
    Parallel b x y T U (.sigma X) (.sigma Y) := inter fun a => (h a).comap _

theorem reindex (h : Parallel b x y T U X Y) (e : ι ≃ κ) : Parallel b x y T U (X.reindex e) (Y.reindex e) := h.comap _
theorem left (h : Parallel b x y T U X Y) : Parallel b x y T U (X.left κ) (Y.left κ) := inter fun _ => h.comap _
theorem right (h : Parallel b x y T U X Y) : Parallel b x y T U (X.right κ) (Y.right κ) := pi fun _ => h
theorem pow {X : Ω.Sub Unit} {Y : Ω'.Sub Unit} (h : Parallel b x y T U X Y) : Parallel b x y T U (X.pow κ) (Y.pow κ) := inter fun _ => h.comap _

theorem tens {X' : Ω.Sub κ} {Y'} (h : Parallel b x y T U X Y) (k : Parallel b x y T U X' Y') : Parallel b x y T U (X.tens X') (Y.tens Y') :=
  h.left.inf k.right

theorem space_of_eq (e : U i = B) : Parallel b x y T U (T i).space B.space := e ▸ space i
theorem K_of_eq (e : U i = B) (a) : Parallel b x y T U ((T i).K (x a) ψ) (B.K (y a) ψ) := e ▸ K i a ψ

theorem D_of_eq (e : U i = B) (e' : U j = B') : i ≠ j → b * ψ.peak ≤ B.width → b * ψ.peak ≤ B'.width → Parallel b x y T U ((T i).D (T j) ψ) (B.D B' ψ) :=
  e ▸ e' ▸ D

theorem eq (h : Parallel b x x T T X X') : X = X' := by induction h <;> simp only [*]

theorem symm (h : Parallel b x y T U X Y) (w : ∀ i, (T i).width = (U i).width) : Parallel b y x U T Y X := by
  induction h with
  | top => exact top
  | space i => exact space i
  | K i a ψ => exact K i a ψ
  | D n k l => exact D n (w _ ▸ k) (w _ ▸ l)
  | inf _ _ k l => exact k.inf l
  | map f _ k => exact k.map f
  | comap f _ k => exact k.comap f

theorem of_comp {A' : Type} {c : A' → A} (h : Parallel b (x ∘ c) (y ∘ c) T U X Y) : Parallel b x y T U X Y := by
  induction h with
  | top => exact top
  | space i => exact space i
  | K i a ψ => exact K i (c a) ψ
  | D n k l => exact D n k l
  | inf _ _ k l => exact k.inf l
  | map f _ k => exact k.map f
  | comap f _ k => exact k.comap f

theorem exists_middle {Z} (h : Parallel b x z T V X Z) (y : A → P') (w : ∀ i, (U i).width = (V i).width) :
    ∃ Y, Parallel b x y T U X Y ∧ Parallel b y z U V Y Z := by
  induction h with
  | top => exact ⟨_, top, top⟩
  | space i => exact ⟨_, space i, space i⟩
  | K i a ψ => exact ⟨_, K i a ψ, K i a ψ⟩
  | D n k l => exact ⟨_, D n (w _ ▸ k) (w _ ▸ l), D n k l⟩
  | inf _ _ k l => obtain ⟨⟨_, k⟩, _, l⟩ := And.intro k l; exact ⟨_, k.1.inf l.1, k.2.inf l.2⟩
  | map f _ k => exact k.elim fun _ k => ⟨_, k.1.map f, k.2.map f⟩
  | comap f _ k => exact k.elim fun _ k => ⟨_, k.1.comap f, k.2.comap f⟩

theorem same {U : I → Frame Ω G P} (h : Parallel b x x T U X X') : Same T U ∅ X X' := by induction h <;> same_expr

theorem hom (f : F.Hom F') (h : Parallel S.bound x y T (fun i => f.frame (T i)) X Y) (r : ∀ a, F.Rational (x a))
    (e : ∀ a, ∀ T ∈ F.frames, ∀ ψ, f.emb (T.K (x a) ψ) = (f.frame T).K (y a) ψ) (m : ∀ i, T i ∈ F.frames)
    (d : Pairwise fun i j => Disjoint (T i).sites (T j).sites) : F.const X ∧ f.emb X = Y := by
  induction h with
  | top => exact ⟨F.const.top, f.emb.map_top⟩
  | space i => exact ⟨F.const_space (m i), f.map_space (m i)⟩
  | K i a ψ => exact ⟨r a _ (m i) ψ, e a _ (m i) ψ⟩
  | @D i j ψ n k l =>
    simp only [f.width_eq (m _), Scaling.one_scale, one_mul] at k l
    simpa using f.map_D_wide (m i) (m j) (d n) ⟨F.subset (m i), k⟩ ⟨F.subset (m j), l⟩
  | inf _ _ k l => exact ⟨F.const.inf k.1 l.1, k.2 ▸ l.2 ▸ f.emb.map_inf k.1 l.1⟩
  | map g _ k => exact ⟨F.const.map k.1, k.2 ▸ f.emb.map_map g k.1⟩
  | comap g _ k => exact ⟨F.const.comap k.1, k.2 ▸ f.emb.map_comap g k.1⟩

end Parallel

macro "parallel_expr" : tactic => `(tactic| repeat' first
  | with_reducible first
    | assumption | exact Parallel.top | exact Parallel.bot | apply Parallel.inf | apply Parallel.sup | apply Parallel.map | apply Parallel.comap
    | apply Parallel.prod | apply Parallel.reindex | apply Parallel.left | apply Parallel.right | apply Parallel.pow | apply Parallel.tens
    | (apply Parallel.pi; intro) | (apply Parallel.sigma; intro) | (apply Parallel.inter; intro) | (apply Parallel.finsetInf; intro _ _)
    | (apply Parallel.finsetSup; intro _ _)
  | ((with_reducible first | apply Parallel.space_of_eq | apply Parallel.K_of_eq); rfl)
  | ((with_reducible apply Parallel.D_of_eq); rfl; rfl; try solve | decide | simp))

variable [Fintype I]

structure Mirror (b : ℝ) (x : A → P) (y : A → P') (T : I → Frame Ω G P) (U : I → Frame Ω' G P') : Prop where
  width (i : I) : (T i).width = (U i).width
  sites : Pairwise fun i j => Disjoint (T i).sites (T j).sites
  rk_inf_eq {ι : Type} [Finite ι] {X : Ω.Sub ι} {Y} : Parallel b x y T U X Y →
    rk (Y ⊓ (joint U).pow ι) / ∏ i, (U i).unit = rk (X ⊓ (joint T).pow ι) / ∏ i, (T i).unit

namespace Mirror

theorem refl (d : Pairwise fun i j => Disjoint (T i).sites (T j).sites) : Mirror b x x T T := ⟨fun _ => rfl, d, fun p => by rw [p.eq]⟩

theorem of_copies [IsRich Ω] {U : I → Frame Ω G P} (h : AreCopies T U ∅) : Mirror b x x T U :=
  ⟨fun i => (h.copy i).width.symm, h.left, fun p => h.rk_eq p.same⟩

theorem of_hom (f : F.Hom F') (r : ∀ a, F.Rational (x a)) (e : ∀ a, ∀ T ∈ F.frames, ∀ ψ, f.emb (T.K (x a) ψ) = (f.frame T).K (y a) ψ)
    (m : ∀ i, T i ∈ F.frames) (d : Pairwise fun i j => Disjoint (T i).sites (T j).sites) : Mirror S.bound x y T fun i => f.frame (T i) := by
  refine ⟨fun i => by simp [f.width_eq (m i)], d, fun p => ?_⟩
  obtain ⟨c, e⟩ := (p.inf (Parallel.finsetInf (s := univ) fun i _ => .space i).pow).hom f r e m d
  have u i : (f.frame (T i)).unit = (T i).unit := by simpa using f.unit_eq (m i)
  simp only [u, ← e, f.emb.rk_eq c]

variable (h : Mirror b x y T U)
include h

theorem symm (d : Pairwise fun i j => Disjoint (U i).sites (U j).sites) : Mirror b y x U T :=
  ⟨fun i => (h.width i).symm, d, fun p => (h.rk_inf_eq (p.symm fun i => (h.width i).symm)).symm⟩

theorem trans (k : Mirror b y z U V) : Mirror b x z T V :=
  ⟨fun i => (h.width i).trans (k.width i), h.sites, fun p => have ⟨_, p, q⟩ := p.exists_middle y k.width; (k.rk_inf_eq q).trans (h.rk_inf_eq p)⟩

theorem comp {A' : Type} (c : A' → A) : Mirror b (x ∘ c) (y ∘ c) T U := ⟨h.width, h.sites, fun p => h.rk_inf_eq p.of_comp⟩

theorem excess_inf_joint_eq_of_parallel (p : Parallel b x y T U X Y) (q : Parallel b x y T U X' Y') :
    exc (Y ⊓ (joint U).pow ι) Y' / ∏ i, (U i).unit = exc (X ⊓ (joint T).pow ι) X' / ∏ i, (T i).unit := by
  rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, sub_div, sub_div, h.rk_inf_eq p, inf_right_comm Y, h.rk_inf_eq (p.inf q), inf_right_comm]

theorem excess_eq_of_parallel (p : Parallel b x y T U X Y) (q : Parallel b x y T U X' Y') (k : X ≤ (joint T).pow ι) (l : Y ≤ (joint U).pow ι) :
    exc Y Y' / ∏ i, (U i).unit = exc X X' / ∏ i, (T i).unit := by simpa only [inf_eq_left.2 k, inf_eq_left.2 l] using h.excess_inf_joint_eq_of_parallel p q

theorem le (k : X ≤ X') (l : Y ≤ (joint U).pow ι) (p : Parallel b x y T U X Y) (q : Parallel b x y T U X' Y') : Y ≤ Y' := by
  have := h.excess_inf_joint_eq_of_parallel p q
  rwa [inf_eq_left.2 l, excess_eq_zero₂.2 (inf_le_left.trans k), zero_div, div_eq_iff (prod_pos fun i _ => (U i).unit_pos).ne', zero_mul, excess_eq_zero₂] at this

end Mirror
end SteinbergRankThree.Frame
