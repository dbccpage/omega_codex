import Gln.GaussianModel.SteinbergForms.Variety.Similarity.RankLimits
import Gln.GaussianModel.SteinbergForms.Variety.Copies

noncomputable section

namespace SteinbergForms

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergForms.Frame

variable {Ω Ω' k : Lin} [Tensor Ω] [Tensor Ω'] [Tensor k] {G : DimGroup} {P P' I A ι : Type} [MulAction G P] [MulAction G P'] [Fintype I] [Finite ι]
  {N : SubField k} (a : PartialFieldEmb N Ω) (b : PartialFieldEmb N Ω') {t : Width} {all : Prop}

def Variety.Linked (X : Ω.Sub ι) (Y : Ω'.Sub ι) : Prop := ∃ Z, N Z ∧ a Z = X ∧ b Z = Y

open Variety (Linked)

namespace Variety.Linked

variable {a b} {X X' : Ω.Sub ι} {Y Y' : Ω'.Sub ι}

theorem symm (h : Linked a b X Y) : Linked b a Y X := h.imp fun _ => .imp_right .symm

theorem top : Linked a b (⊤ : Ω.Sub ι) ⊤ := ⟨⊤, N.top, a.map_top, b.map_top⟩

theorem inf : Linked a b X Y → Linked a b X' Y' → Linked a b (X ⊓ X') (Y ⊓ Y') := by
  rintro ⟨_, c, rfl, rfl⟩ ⟨_, d, rfl, rfl⟩; exact ⟨_, N.inf c d, a.map_inf c d, b.map_inf c d⟩

theorem comap {κ : Type} [Finite κ] (f : Mat κ ι) : Linked a b X Y → Linked a b (X.comap f) (Y.comap f) := by
  rintro ⟨_, c, rfl, rfl⟩; exact ⟨_, N.comap c, a.map_comap f c, b.map_comap f c⟩

theorem finsetInf {X : A → Ω.Sub ι} {Y : A → Ω'.Sub ι} (h : ∀ i, Linked a b (X i) (Y i)) (s : Finset A) : Linked a b (s.inf X) (s.inf Y) := by
  induction s using cons_induction with
  | empty => exact top
  | cons i s _ ih => simpa only [inf_cons] using (h i).inf ih

theorem rk_eq : Linked a b X Y → rk X = rk Y := by rintro ⟨_, c, rfl, rfl⟩; rw [a.rk_eq c, b.rk_eq c]

end Variety.Linked

variable [Complete Ω] [Complete Ω'] {S : Variety Ω G P} {R : Frames Ω' G P'}

theorem Frames.exists_mirror_of_linked (bound : R.bound = S.bound) (nhd : R.nhd = S.nhd) (p : t.Pos) {T} {U : I → Frame Ω' G P'} (f : S.IsFamily T)
    (w : ∀ i, (T i).width = t * (U i).width) (s : ∀ i, Linked a b (T i).space (U i).space)
    (D : ∀ {i j} {ψ : Cell G}, i ≠ j → R.bound • ψ.peak ≤ (U i).width → R.bound • ψ.peak ≤ (U j).width →
      Linked a b ((T i).D (T j) (t • ψ)) ((U i).D (U j) ψ)) :
    ∃ M : R.Mirror (fun _ : Unit => S) U, ∀ x y, (∀ i ψ, Linked a b ((T i).K x (t • ψ)) ((U i).K y ψ)) → M.IsMirrorPoint (fun _ => x) y :=
  ⟨{ filter := ⊤, scale _ := t, frame _ := T, Parallel X Y := Linked a b (X ()) Y, bound_eq _ := bound, nhd_eq _ := nhd, pos _ := p, mem _ := f.mem
     width _ := w, sites _ := f.sites, top := .top, space := s, D, inf := .inf, comap f _ _ := .comap f
     map f _ _ := fun ⟨_, c, x, y⟩ => ⟨_, N.map c, x ▸ a.map_map f c, y ▸ b.map_map f c⟩
     tendsto_rk_inf {ι _ X Y} h := by
       have u (i) : (T i).unit * G.vol t = (U i).unit := by
         simpa [rk_space, w, G.vol_mul, ← mul_assoc, (G.vol_pos (U i).width_pos).ne'] using (s i).rk_eq
       have : Linked a b ((joint T).pow ι) ((joint U).pow ι) := .finsetInf (fun _ => .comap _ (.finsetInf s _)) _
       simp only [u, ← (h.inf this).rk_eq]; exact tendsto_const_nhds }, fun _ _ => id⟩

theorem Frames.LimitOf.of_linked (bound : R.bound = S.bound) (nhd : R.nhd = S.nhd) (p : t.Pos) {pt : P → P'} (o : all → pt.Surjective)
    (T : A → Frame Ω G P) {U : A → Frame Ω' G P'} {s : Set A} (l : R.frames ⊆ U '' s)
    (h : ∀ c ∈ s, T c ∈ S.frames ∧ (T c).width = t * (U c).width ∧ (T c).sites = (U c).sites ∧ ∀ x ψ, Linked a b ((T c).K x (t • ψ)) ((U c).K (pt x) ψ))
    (D : ∀ c ∈ s, ∀ d ∈ s, Disjoint (T c).sites (T d).sites → ∀ ψ, Linked a b ((T c).D (T d) (t • ψ)) ((U c).D (U d) ψ)) : R.LimitOf S pt all := by
  refine ⟨fun {I _ V} u => ?_⟩
  choose c m e using fun i => l (u.mem i)
  obtain rfl := funext e
  choose mem w e K using fun i => h _ (m i)
  have f : S.IsFamily fun i => T (c i) := ⟨mem, by simpa only [e] using u.sites⟩
  obtain ⟨M, q⟩ := exists_mirror_of_linked a b bound nhd p f w (fun i => by simpa [K_zero] using K i S.nonempty.some 0)
    fun n _ _ => D _ (m _) _ (m _) (f.sites n) _
  replace q (x) := q x (pt x) (K · x)
  exact ⟨_, M, fun x => ⟨_, q (x ())⟩, fun h => (o h).forall.2 fun x => ⟨_, q x⟩, q⟩

variable (S)

theorem Frames.LimitOf.refl : S.LimitOf S id all :=
  .of_linked (.refl ⊤) (.refl ⊤) rfl rfl Width.pos_one (fun _ => Function.surjective_id) id (Set.image_id _).ge
    (fun _ m => ⟨m, by simp [Linked]⟩) (by simp [Linked])

theorem Variety.LikeAt.refl (x : A → P) : S.LikeAt S x x := (Frames.LimitOf.refl (all := True) S).likeAt x

theorem Variety.Like.refl : S.Like S := LikeAt.refl ..

variable [IsRich Ω]

theorem Variety.full_limitOf : S.full.LimitOf S id all := by
  refine ⟨fun {I _ U} u => ?_⟩
  obtain ⟨T, m, h⟩ := S.exists_originals u.mem u.sites Set.countable_empty (by simp)
  have q (x i ψ) : Same T U ∅ ((T i).K x ((1 : Width) • ψ)) ((U i).K x ψ) := by rw [Cell.one_scale]; same_expr
  exact ⟨Unit, {
    filter := ⊤, scale _ := 1, frame _ := T, Parallel X Y := Same T U ∅ (X ()) Y, bound_eq _ := rfl, nhd_eq _ := rfl, pos _ := Width.pos_one
    mem _ := m, width _ i := by rw [(h.copy i).width, one_mul], sites _ := h.left, top := .top, space i := .term i .space
    D _ _ _ := by rw [Cell.one_scale]; same_expr
    inf := .inf, map f _ _ := .map f, comap f _ _ := .comap f
    tendsto_rk_inf s := by simp only [h.rk_eq s, G.vol_one, mul_one]; exact tendsto_const_nhds },
    fun x => ⟨_, q (x ())⟩, fun _ y => ⟨fun _ => y, q y⟩, q⟩

theorem Variety.full_likeAt (x : A → P) : S.full.LikeAt S x x := (S.full_limitOf (all := True)).likeAt x

theorem Variety.full_like : S.full.Like S := S.full_likeAt _

end SteinbergForms
