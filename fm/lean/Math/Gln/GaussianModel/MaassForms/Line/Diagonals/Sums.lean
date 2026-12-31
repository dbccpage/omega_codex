import Gln.GaussianModel.MaassForms.Curve.IsomorphicFrames

noncomputable section
namespace Maass.Line.Diagonals
open GaussianFoundations

section
variable {α I : Type*} [Lattice α] [OrderBot α] [RankLattice α] {s : Finset I} {N X Y : I → α}

theorem excess_finsetSup_le : exc (s.sup X) (s.sup Y) ≤ ∑ i ∈ s, exc (X i) (Y i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s n h => grw [Finset.sup_cons, Finset.sup_cons, Finset.sum_cons, excess_sup_sup, h]

theorem rk_finsetSup (h : rk (s.sup N) = ∑ i ∈ s, rk (N i)) (l : ∀ i, X i ≤ N i) : rk (s.sup X) = ∑ i ∈ s, rk (X i) := by
  have := excess_finsetSup_le (s := s) (X := N) (Y := X)
  simp only [excess_of_ge₂ (Finset.sup_mono_fun fun i _ => l i), excess_of_ge₂ (l _), Finset.sum_sub_distrib] at this
  exact le_antisymm (by simpa using excess_finsetSup_le (s := s) (X := X) (Y := fun _ => ⊥)) (by linarith)

theorem finsetSup_inf (h : rk (s.sup N) = ∑ i ∈ s, rk (N i)) (l : ∀ i, X i ≤ N i) (l' : ∀ i, Y i ≤ N i) :
    (s.sup fun i => X i ⊓ Y i) = s.sup X ⊓ s.sup Y := by
  refine eq_of_le_of_rk_le (le_inf (Finset.sup_mono_fun (by simp)) (Finset.sup_mono_fun (by simp))) ?_
  have a := rk_sup_add_inf (s.sup X) (s.sup Y)
  rw [← Finset.sup_sup, rk_finsetSup h (X := X ⊔ Y) fun i => sup_le (l i) (l' i), rk_finsetSup h l, rk_finsetSup h l'] at a
  have b := s.sum_congr rfl fun i _ => rk_sup_add_inf (X i) (Y i)
  simp only [Finset.sum_add_distrib, Pi.sup_apply] at a b
  linarith [rk_finsetSup h fun i => (inf_le_left (b := Y i)).trans (l i)]
end

variable {k : Lin} [Tensor k] [Complete k] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {I J : Type} [Fintype I] [Fintype J]
  {T T' : Frame k G P} {U : I → Frame k G P} {U' : J → Frame k G P} {C C' : Curve k G P}

structure IsSum (T : Frame k G P) (U : I → Frame k G P) : Prop where
  width (t) : (U t).width = T.width
  sites (t) : (U t).sites = T.sites
  unit : T.unit = ∑ t, (U t).unit
  K (D) : T.K D = Finset.univ.sup fun t => (U t).K D

theorem IsSum.sub (h : IsSum T U) (D) : IsSum (T.sub D) fun t => (U t).sub D := ⟨by simp [h.width], h.sites, h.unit, fun _ => h.K _⟩

theorem IsSum.compatible {c V} (h : IsSum T U) (h' : IsSum T' U') (d : Disjoint T.sites T'.sites) (u : ∀ t t', (U t).Compatible c V (U' t')) :
    T.Compatible c V T' := fun ψ => by
  choose D u using fun p : I × J => u p.1 p.2 ψ
  have e (A B) : T.K A ⊓ T'.K B = Finset.univ.sup fun p : I × J => (U p.1).K A ⊓ (U' p.2).K B := by
    have p (Q : k.Sub Unit) : Q.pow Unit = Q := by ext x; simp [Unique.forall_iff]
    have o (t) : On T.sites ((U t).K A) := h.sites t ▸ (U t).on_K A
    rw [h.K, ← p (T'.K B), finsetSup_inf_pow fun t _ => On.indep (o t) (T'.on_K B) d, ← Finset.univ_product_univ, Finset.sup_product_left]
    congr! 2 with t
    rw [h'.K, inf_pow_finsetSup fun t' _ => On.indep (o t) ((U' t').on_K B) (h'.sites t' ▸ d)]; simp only [p]
  have b (E E' A B) : (T.sub E).box (T'.sub E') A B = Finset.univ.sup fun p : I × J => ((U p.1).sub E).box ((U' p.2).sub E') A B := by
    simp only [Frame.box, Frame.sub_K, e, ← Finset.sup_sup]; rfl
  have m (x : ℝ) : T.unit * T'.unit * x = ∑ p : I × J, (U p.1).unit * (U' p.2).unit * x := by
    rw [← Finset.sum_mul, Fintype.sum_prod_type, h.unit, h'.unit, Finset.sum_mul_sum]
  let N (p : I × J) := (U p.1).K 0 ⊓ (U' p.2).K 0
  have l (A B p) : (U p.1).K A ⊓ (U' p.2).K B ≤ N p := inf_le_inf (Frame.K_le ..) (Frame.K_le ..)
  have n : rk (Finset.univ.sup N) = ∑ p, rk (N p) := by
    rw [← e, (Frames.indep_K d ..).rk_inf, T.rk_K, T'.rk_K, mul_mul_mul_comm, m]
    congr! 1 with p
    rw [(Frames.indep_K (by rwa [h.sites, h'.sites]) ..).rk_inf, Frame.rk_K, Frame.rk_K, h.width, h'.width, mul_mul_mul_comm]
  have x {X : I × J → k.Sub Unit} {x} (l : ∀ p, X p ≤ N p) (b : ∀ p, exc (X p) (D p) ≤ (U p.1).unit * (U' p.2).unit * x) :
      exc (Finset.univ.sup X) (Finset.univ.sup fun p => N p ⊓ D p) ≤ T.unit * T'.unit * x := by
    grw [excess_finsetSup_le, m]
    exact Finset.sum_le_sum fun p _ => by rw [excess_eq_rank_sub_rank_inf₂, ← inf_assoc, inf_of_le_left (l p), ← excess_eq_rank_sub_rank_inf₂]; exact b p
  refine ⟨Finset.univ.sup fun p => N p ⊓ D p, fun E E' w w' => ?_⟩
  replace u (p) := u p E E' (by rwa [h.width]) (by rwa [h'.width])
  refine ⟨fun {A B} i => ?_, ?_, fun {A B} s w w' a m => ?_⟩
  · rw [b, Frame.sub_K, Frame.sub_K, e, ← finsetSup_inf n (l _ _) fun _ => inf_le_left]
    exact Finset.sup_mono_fun fun p _ => (inf_le_inf_left _ inf_le_right).trans ((u p).le_box i)
  · rw [Frame.sub_K, Frame.sub_K, e]
    exact x (l _ _) fun p => by simpa [h.width, h'.width] using (u p).exc_le
  · rw [b]
    exact x (fun p => sup_le (l ..) (l ..)) fun p => by
      simpa [h.width, h'.width] using (u p).excess_box_le s (by rwa [(h.sub E).width]) (by rwa [(h'.sub E').width]) a m

variable [IsRich k]

theorem mem_full (m : T ∈ C.frames) : T ∈ C.full.frames := ⟨T, m, .refl T⟩

theorem IsSum.mem_full (h : IsSum T U) (m : ∀ t, U t ∈ C.frames) : T ∈ C.full.frames := by
  let S := {T | ∃ (I : Type) (_ : Fintype I) (U : I → _), IsSum T U ∧ ∀ t, U t ∈ C.frames}
  have s {T} (m : T ∈ C.frames) : T ∈ S := ⟨Unit, inferInstance, fun _ => T, by constructor <;> simp, fun _ => m⟩
  let C' : Curve k G P := { C with
    frames := S
    unbounded w := (C.unbounded w).imp fun _ h => h.imp_left s
    sub_mem := fun ⟨_, _, _, h, m⟩ D => ⟨_, _, _, h.sub D, fun t => C.sub_mem (m t) D⟩
    translate_mem := fun ⟨_, i, U, h, m⟩ g => ⟨_, i, fun t => (U t).translate g, ⟨h.width, h.sites, h.unit, fun _ => h.K _⟩, fun t => C.translate_mem (m t) g⟩
    move_mem := fun ⟨_, i, U, h, m⟩ g => ⟨_, i, fun t => (U t).move g, ⟨h.width, by simp [h.sites], h.unit, fun _ => by
      rw [Frame.move_K, h.K]; exact Finset.apply_sup_eq_sup_comp (perm g ·) (by simp) (by simp)⟩, fun t => C.move_mem (m t) g⟩
    compatible := fun ⟨_, _, _, h, m⟩ ⟨_, _, _, h', m'⟩ d => h.compatible h' d fun t t' => C.compatible (m t) (m' t') (by rwa [h.sites, h'.sites]) }
  obtain ⟨T', m', w, -⟩ := C.exists_frame T.width Set.countable_empty
  exact ⟨T', m', C'.isCopy (s m') ⟨_, _, _, h, m⟩ w.symm⟩

theorem full_frames_eq (h : ∀ w > 0, ∃ T ∈ C.full.frames, T ∈ C'.full.frames ∧ T.width = w) : C.full.frames = C'.full.frames := by
  ext T
  obtain ⟨U, m, m', e⟩ := h (max T.width 1) (by simp)
  obtain ⟨x⟩ := Points.nonempty G (P := P)
  obtain ⟨ψ, n, -⟩ := Divisor.exists_disjoint (0 : Divisor G P) x (m := U.width - T.width) (by simp [e])
  have w : (U.sub (ψ.about x)).width = T.width := by simp [n]
  have s {C : Curve k G P} (m : U ∈ C.full.frames) : T ∈ C.full.frames ↔ (U.sub (ψ.about x)).IsCopy T :=
    ⟨fun h => C.full.isCopy (C.full.sub_mem m _) h w.symm, C.isFull_full _ (C.full.sub_mem m _) _⟩
  rw [s m, s m']

end Maass.Line.Diagonals
