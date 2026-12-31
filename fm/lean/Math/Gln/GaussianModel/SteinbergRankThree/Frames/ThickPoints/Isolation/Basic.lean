import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.CellDependence

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {T : Frame Ω G P} {ψ β : Profile G} {Y Y' A A' C D : Ω.Sub Unit} {δ ε w w' : ℝ} {U : Set Site}

namespace Isolation

variable (v) in
def far : Filter (Frame Ω G P) where
  sets := {p | ∃ (w : ℝ) (U : Set Site), U.Countable ∧ ∀ T ∈ v.frames, w ≤ T.width → Disjoint T.sites U → T ∈ p}
  univ_sets := ⟨0, ∅, by simp⟩
  sets_of_superset := fun ⟨w, U, c, h⟩ l => ⟨w, U, c, fun T m a d => l (h T m a d)⟩
  inter_sets := fun ⟨w, U, c, h⟩ ⟨w', U', c', h'⟩ => ⟨max w w', U ∪ U', c.union c', by simp +contextual [h, h']⟩

theorem far_mem : ∀ᶠ T in far v, T ∈ v.frames := ⟨0, ∅, by simp +contextual⟩

theorem tendsto_width : Tendsto Frame.width (far v) atTop := tendsto_atTop.2 fun w => ⟨w, ∅, by simp⟩

theorem far_disjoint (c : U.Countable) : ∀ᶠ T in far v, Disjoint T.sites U := ⟨0, U, c, fun _ _ _ => id⟩

theorem far_off {ι : Type} [Finite ι] (X : Ω.Sub ι) : ∀ᶠ T in far v, On T.sitesᶜ X :=
  let ⟨_, c, o⟩ := exists_on X; (far_disjoint c).mono fun _ => On.compl o

theorem far_fits (s : tsupport ψ ⊆ S.nhd) : ∀ᶠ T in far v, S.Fits T ψ := by
  filter_upwards [far_mem, tendsto_width.eventually_ge_atTop (S.bound * ψ.peak)] with T m l using ⟨v.subset m, s, l⟩

theorem tendsto_move (g) : Tendsto (Frame.move · g) (far v) (far v) := fun _ ⟨w, U, c, h⟩ =>
  ⟨w, g ⁻¹' U, c.preimage g.injective, fun T m l d => h (T.move g) (v.move_mem m g) l (Set.disjoint_image_left.2 d)⟩

variable (v T δ ψ β Y A C D Y') in
structure Witness : Prop where
  mem : v.const C ∧ v.const D ∧ v.field Y'
  off : On T.sitesᶜ C ∧ On T.sitesᶜ Y'
  ranks : D ≤ T.space ∧ rk C ≤ exc ⊤ A ∧ exc ⊤ (C ⊔ A) ≤ δ * exc ⊤ A ∧ exc Y' Y ≤ δ * exc ⊤ A ∧
    exc D (T.K v.pt β ⊔ A ⊓ T.space) ≤ δ * exc ⊤ A * (T.unit * β.area) ∧
      exc (C ⊓ T.space) (D ⊔ Y' ⊓ T.space) ≤ (1 + δ) * exc ⊤ A * (T.unit * ψ.area)

theorem excess_top_perm (g) (A : Ω.Sub Unit) : exc ⊤ (perm g A) = exc ⊤ A := by simp [exc]

theorem excess_sup_of_indep₂ (i : Indep C A) (j : Indep D A) : exc C (D ⊔ A) = exc C D * exc ⊤ A := by
  rw [show exc C (D ⊔ A) = exc (C ⊔ A) (D ⊔ A) by simp [exc, sup_assoc]]
  simpa [excess_of_ge₂ (le_top (a := A))] using excess_sup_pow₂ i j

theorem Witness.move (h : Witness v T ψ β Y Y' A C D δ) (g) :
    Witness v (T.move g) ψ β (perm g Y) (perm g Y') (perm g A) (perm g C) (perm g D) δ :=
  ⟨⟨v.const.perm_mem g h.mem.1, v.const.perm_mem g h.mem.2.1, v.field.perm_mem g h.mem.2.2⟩, by
    simp only [Frame.move_sites, ← g.image_compl]; exact ⟨On.image h.off.1 g, On.image h.off.2 g⟩, by
    simpa only [Frame.move_space, Frame.move_K, Frame.move_unit, ← Hom.map_inf, ← Hom.map_sup, excess_top_perm, Emb.excess_hom_eq, Emb.rk_eq, Emb.le_iff]
      using h.ranks⟩

theorem isolates_of_witness (c : U.Countable)
    (h : ∀ T ∈ v.frames, w ≤ T.width → Disjoint T.sites U → ∃ C D Y', Witness v T ψ β Y Y' A C D δ) : v.Isolates δ w ψ β Y A := by
  intro T m l V cV d y a
  obtain ⟨R, s, r, o⟩ := On.exists_countable_family (X := fun i : Bool => cond i Y A) (Bool.forall_bool.2 ⟨a, y⟩)
  obtain ⟨oA, oY⟩ : On R A ∧ On R Y := Bool.forall_bool.1 o
  obtain ⟨g, f, k⟩ := exists_copy r T.countable c (by sites)
  obtain ⟨C, D, Y', H⟩ : ∃ C D Y', Witness v T ψ β Y Y' A C D δ := by
    obtain ⟨C, D, Y', H⟩ := h (T.move g) (v.move_mem m g) l k.symm
    rw [← On.fixed oY f, ← On.fixed oA f] at H
    exact ⟨_, _, _, by simpa using H.move g⁻¹⟩
  obtain ⟨R', r', _, _, _⟩ := Site.exists_large ((eventually_on C).and ((eventually_on D).and (eventually_on Y')))
  obtain ⟨g, f, k⟩ := exists_perm_disjoint (r.union T.countable) r' cV (by sites)
  replace H := H.move g
  rw [T.move_eq_self fun x i => f x (.inr i), On.fixed (On.inl oY) f, On.fixed (On.inl oA) f] at H
  have e {X : Ω.Sub Unit} (x : On R' X) : On Vᶜ (perm g X) := On.compl (On.image x g) k
  rw [Set.compl_union]
  exact ⟨_, _, _, H.mem.1, H.mem.2.1, H.mem.2.2, On.inter H.off.1 (e ‹_›), e ‹_›, On.inter H.off.2 (e ‹_›), H.ranks⟩

end Isolation
open Isolation

namespace Isolates

theorem mono (h : v.Isolates δ w ψ β Y A) (l : δ ≤ ε) (k : w ≤ w') : v.Isolates ε w' ψ β Y A := fun T m i U c d y a => by
  obtain ⟨C, D, Y', c, d, y, oC, oD, oY, le, r, a, b, e, f⟩ := h T m (k.trans i) U c d y a
  have := T.unit_pos; have := exc_nonneg ⊤ A; have := β.area_nonneg; have := ψ.area_nonneg
  exact ⟨C, D, Y', c, d, y, oC, oD, oY, le, r, a.trans (by gcongr), b.trans (by gcongr), e.trans (by gcongr), f.trans (by gcongr)⟩

protected theorem perm (h : v.Isolates δ w ψ β Y A) (g) : v.Isolates δ w ψ β (perm g Y) (perm g A) := by
  obtain ⟨U, c, y, a⟩ := Site.exists_large ((eventually_on Y).and (eventually_on A))
  refine isolates_of_witness (c.image g) fun T m l d => ?_
  have e : Disjoint ((T.move g⁻¹).sites ∪ ∅) U := by
    rwa [Set.union_empty, Frame.move_sites, Set.disjoint_image_left, Equiv.Perm.inv_def, ← g.image_eq_preimage_symm]
  obtain ⟨C, D, Y', c, d, y, oC, -, oY, r⟩ := h _ (v.move_mem m g⁻¹) l ∅ (by simp) (by simp) (On.compl y e) (On.compl a e)
  rw [Set.union_empty] at oC oY
  exact ⟨_, _, _, by simpa using Witness.move ⟨⟨c, d, y⟩, ⟨oC, oY⟩, r⟩ g⟩

theorem sup [IsRich Ω] (h : v.Isolates δ w ψ β Y A) (a : v.field A') (i : Indep Y A') (j : Indep A A') : v.Isolates δ w ψ β Y (A ⊔ A') := by
  obtain ⟨U, V, u, -, d, o, o'⟩ := (show Indep (Y.prod A) A' by sites).exists_countable
  obtain ⟨Q, q, oQ, k⟩ := v.rich.exists_isCompl_off (v.field_le_overfield_const a) u (On.compl o' d)
  obtain ⟨V, s, c, o'⟩ := On.exists_countable_family (X := fun i : Bool => cond i A' Q) (Bool.forall_bool.2 ⟨oQ, On.compl o' d⟩)
  obtain ⟨oQ, oA'⟩ : On V Q ∧ On V A' := Bool.forall_bool.1 o'
  have e : rk Q = exc ⊤ A' := by have := rk_add_of_isCompl k; simp [exc] at this ⊢; linarith
  have ind {X : Ω.Sub Unit} (x : On Vᶜ X) : Indep X A' ∧ Indep X Q := ⟨(On.indep_compl oA' x).symm, (On.indep_compl oQ x).symm⟩
  have quot {X Z : Ω.Sub Unit} (x : On Vᶜ X) (z : On Vᶜ Z) : exc X (Z ⊔ A') = exc X Z * exc ⊤ A' := excess_sup_of_indep₂ (ind x).1 (ind z).1
  have sub {X Z : Ω.Sub Unit} (x : On Vᶜ X) (z : On Vᶜ Z) : exc (X ⊓ Q) (Z ⊓ Q) = exc X Z * exc ⊤ A' := by
    simpa [e] using excess_inf_pow₃ (ind x).2 (ind z).2
  refine isolates_of_witness (u.union c) fun T m l t => ?_
  rw [Set.disjoint_union_right] at t
  replace o := On.compl o (t.1.union_left (Set.subset_compl_iff_disjoint_right.1 s))
  have oA : On (T.sites ∪ V)ᶜ A := by simpa using Class.map _ (f := .snd) o
  obtain ⟨C, D, Y', kC, kD, y, oC, oD, oY', le, r, gen, near, thin, cut⟩ := h T m l V c t.2 (by simpa using Class.map _ (f := .fst) o) oA
  have split {X : Ω.Sub Unit} (x : On (T.sites ∪ V)ᶜ X) : On T.sitesᶜ X ∧ On Vᶜ X := ⟨On.mono x (by simp), On.mono x (by simp)⟩
  have := (split oA).2; have := (split oC).2; have := (split oY').2
  have := On.compl T.on_space t.2.symm; have := On.compl (T.on_K v.pt β) t.2.symm; have := exc_nonneg ⊤ A'
  refine ⟨C ⊓ Q, D, Y' ⊓ Q, ⟨v.const.inf kC q, kD, v.field.inf y (v.const_le q)⟩,
    ⟨(On _).inf (split oC).1 (On.compl oQ t.2), (On _).inf (split oY').1 (On.compl oQ t.2)⟩, le, ?_⟩
  rw [quot (X := ⊤) (Z := A) (by in_class) ‹_›]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [(ind ‹_›).2.rk_inf, e]; gcongr
  · have : C ≤ C ⊓ A' ⊔ C ⊓ Q := by rw [← Indep.inf_sup (ind ‹_›).1 (ind ‹_›).2, k.sup_eq_top, inf_top_eq]
    grw [excess_mono₃ le_rfl (show C ⊔ A ⊔ A' ≤ C ⊓ Q ⊔ (A ⊔ A') by order), quot (by in_class) (by in_class), gen, mul_assoc]
  · grw [excess_mono₃ le_rfl (inf_le_left : Y ⊓ Q ≤ Y), sub ‹_› (split (by simpa using Class.map _ (f := .fst) o)).2, near, mul_assoc]
  · rw [← sup_inf_assoc_of_le _ (T.K_le ..), Jets.excess_inf_of_le₈ le] at thin ⊢
    grw [← sup_assoc, quot oD (by in_class), thin]; exact le_of_eq (by ring)
  · have : (D ⊔ Y' ⊓ T.space) ⊓ Q ≤ D ⊔ Y' ⊓ Q ⊓ T.space := by
      rw [Indep.sup_inf (ind oD).2 (ind (by in_class)).2, inf_right_comm]; exact sup_le_sup_right inf_le_left _
    grw [inf_right_comm C, excess_mono₃ le_rfl this, sub (by in_class) (by in_class), cut]; exact le_of_eq (by ring)

end Isolates
end SteinbergRankThree.Surface.Var
