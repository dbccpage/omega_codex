import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.Basic
import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation.Multiplicities
import Gln.GaussianModel.RankTwo.FatPointMass.Hamming
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.GenericValue

noncomputable section

namespace SteinbergRankThree.Wronskian
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Stars

variable {K Ω : Lin} [Tensor K] [Complete K] [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P P' ι : Type} [MulAction G P] [MulAction G P']
  {S : Surface K G P} {S' : Surface Ω G P'} {e : S.Ext S'} {v : S'.Var} [Fintype ι] [DecidableEq ι] {T U : ι → Frame K G P} {A : ι → Profile G}

variable (T U A) in
structure Spreads (o : ι) (y : P) (ε : ℝ) (f : K.Map Unit Unit) : Prop where
  space : f.image (spaces T) ≤ spaces U
  kernel (x) : f.image (spaces T ⊓ univ.sup fun a => (T a).K (if a = o then x else y) (A a)) ≤ kernels U A x
  onto : (1 - ε) * jets U A ≤ exc (f.image (spaces T)) (kernels U A y)

omit [IsRich Ω] [Fintype ι] in
theorem hasValue_sup (u : e.Under v) {B : ι → P → K.Sub Unit} {C : ι → Ω.Sub Unit} (h : ∀ a, e.HasValue v (B a) (C a)) (s : Finset ι) :
    e.HasValue v (fun x => s.sup (B · x)) (s.sup C) := by
  induction s using Finset.induction with
  | empty => simpa using u.hasValue (⊥ : K.Sub Unit)
  | insert a s _ k => simpa using (h a).sup k

theorem excess_sup_add_of_le {Ω : Lin} [Tensor Ω] {X N : Ω.Sub Unit} (l : X ≤ N) (B) : exc N (X ⊔ B) + exc X B = exc N B := by
  simp only [exc, ← sup_assoc, sup_eq_left.2 l]; ring

omit [IsRich Ω] in
theorem hasValue_image (u : e.Under v) (f : K.Map Unit Unit) {B C} (h : e.HasValue v B C) :
    e.HasValue v (fun x => f.image (B x)) ((e.emb f.graph).relImage C) := by
  simp only [Lin.Map.image, relImage]; exact ((h.comap .fst).inf (u.hasValue f.graph)).map .snd

omit [IsRich Ω] [DecidableEq ι] in
theorem excess_kernels_le_generic₂ (u : e.Under v) (w : ∀ a, S.Fits (U a) (A a)) (d : Pairwise fun a b => Disjoint (e.frame (U a)).sites (e.frame (U b)).sites) (X y) :
    exc X (kernels U A y) ≤ exc (e.emb X) (kernels (fun a => e.frame (U a)) A v.pt) := by
  have l := v.excess_kernels_le_generic (L := fun a => e.frame (U a)) (fun a => u.frames (w a).mem) (fun a => e.fits (w a)) d (u.const ⟨X, trivial, rfl⟩) (e.pt y)
  rwa [show kernels (fun a => e.frame (U a)) A (e.pt y) = e.emb (kernels U A y) by
    simp only [kernels, e.K_eq (w _).mem]; exact (apply_sup_eq_sup_comp (e.emb ·) (by simp) (by simp)).symm, e.emb.excess_hom_eq] at l

theorem Spreads.into {o y ε f} (h : Spreads T U A o y ε f) (u : e.Under v) (t : ∀ a, S.Fits (T a) (A a)) (w : ∀ a, S.Fits (U a) (A a))
    (z : ∀ a, A a ≠ 0) (d : Pairwise fun a b => Disjoint (T a).sites (T b).sites) (d' : Pairwise fun a b => Disjoint (U a).sites (U b).sites)
    (j : jets T A = jets U A) (p : 0 ≤ ε) : Into v.const (12 * ε) (v.pad (e.frame (T o)) (A o)) (∏ a, v.pad (e.frame (U a)) (A a)) := by
  have D : Pairwise _ := fun a b n => (e.disjoint (t a).mem (t b).mem).2 (d n)
  have D' : Pairwise _ := fun a b n => (e.disjoint (w a).mem (w b).mem).2 (d' n)
  have c {κ : Type} [Finite κ] (X : K.Sub κ) : v.const (e.emb X) := u.const ⟨X, trivial, rfl⟩
  have sp {T : ι → _} (t : ∀ a, S.Fits (T a) (A a)) : (spaces fun a => e.frame (T a)) = e.emb (spaces T) := by
    simp only [spaces, e.space_eq (t _).mem]; exact (apply_inf_eq_inf_comp (e.emb ·) (by simp) (by simp)).symm
  let x (a) := if a = o then v.pt else e.pt y
  let X (a) := sys (e.frame (T a)).space ((e.frame (T a)).K (x a) (A a))
  let B := univ.sup fun a => (e.frame (T a)).K (x a) (A a)
  let B' := kernels (fun a => e.frame (U a)) A v.pt
  have E : ∏ a, X a = sys (e.emb (spaces T)) B := sp t ▸ RankTwoForms.prod_sys D (fun _ => Frame.on_space _) (fun _ => Frame.on_K ..) _
  have r : exc (e.emb (spaces T)) B = jets U A := by
    rw [← Sys.rank_sys, ← E, ← j, prod_hom_rel (r := fun (X : Sys Ω) r => X.rank = r) (g := fun a => (X a).rank) (by simp) (by simp +contextual)]
    simp [X, S'.exc_K (e.fits (t _)), e.unit_eq (t _).mem, jets]
  have r' : exc (e.emb (spaces U)) B' = jets U A := by
    rw [← sp w, excess_kernels_eq_prod₂ D']; simp [S'.exc_K (e.fits (w _)), e.unit_eq (w _).mem, jets]
  have q := jets_pos U z
  have first : Into v.const 0 (v.pad (e.frame (T o)) (A o)) (∏ a, X a) := by
    rw [← mul_prod_erase _ _ (mem_univ o), show X o = v.pad (e.frame (T o)) (A o) by simp [X, x, Surface.Var.pad]]
    refine into_mul v.rich (v.rich.swaps_iff_le_exchangeable.2 v.field_le_overfield_const) _ (.prod fun a m => Sys.over_sys.2 ⟨v.const_space (u.frames (t a).mem), ?_, ?_⟩)
    · simpa [x, ne_of_mem_erase m, e.K_eq (t a).mem] using (u.hasValue ((T a).K y (A a))).field
    · rw [S'.exc_K (e.fits (t a))]; exact mul_pos (Frame.unit_pos _) (Divisor.area_pos.2 (z a))
  rw [← zero_add (12 * ε)]
  refine first.trans ?_
  simp only [Surface.Var.pad, E, prod_sys D', sp w]
  have k : e.HasValue v (kernels U A) B' := hasValue_sup u (fun a => u.hasValue_K (w a).mem _) _
  have b : e.HasValue v (fun x => univ.sup fun a => (T a).K (if a = o then x else y) (A a)) B := hasValue_sup u (fun a => by
    unfold x; split_ifs
    exacts [u.hasValue_K (t a).mem _, e.K_eq (t a).mem .. ▸ u.hasValue _]) _
  have i (X) : (e.emb f.graph).relImage (e.emb X) = e.emb (f.image X) := by simp [Lin.Map.image]
  refine into_of_rel_onto (A' := B') v.rich (c _) (r' ▸ q) (c f.graph) ?_ ?_ ?_ (by rw [r, r']; nlinarith)
  · rw [r, excess_eq_zero₂.2 (by simpa [Lin.Map.preimage] using e.emb.mono (Lin.Map.image_le_iff.1 h.space))]; positivity
  · have l := hasValue_image u f ((u.hasValue (spaces T)).inf b)
    grw [r, inf_le_right (a := e.emb (spaces U))]
    exact le_of_tendsto' (l.tendsto_excess₂ k) fun x => (excess_eq_zero₂.2 (h.kernel x)).trans_le (by positivity)
  have l := excess_kernels_le_generic₂ u w D' (f.image (spaces T)) y
  rw [i, inf_eq_right.2 (e.emb.mono h.space), r]
  have := excess_sup_add_of_le (e.emb.mono h.space) B'
  linarith [h.onto]

end SteinbergRankThree.Wronskian
