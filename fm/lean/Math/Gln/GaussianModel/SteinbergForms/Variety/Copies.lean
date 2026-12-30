import Gln.GaussianModel.SteinbergForms.Variety.Copies.Ranks
import Gln.GaussianModel.SteinbergForms.Variety.Frames
noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergForms.Frame

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P I : Type} [MulAction G P] [Fintype I] {R : Set Site}
  {T U T' U' : Frame Ω G P} {L M : I → Frame Ω G P} {X Y : Ω.Sub Unit} {ψ φ : Cell G} {α : I → Cell G}

namespace Frame

theorem IsCopy.excess_div_unit_eq_of_isCopy (h : T.IsCopy U) (s : Same (fun _ : Unit => T) (fun _ => U) ∅ X Y) : exc U.space Y / U.unit = exc T.space X / T.unit := by
  simpa [joint] using h.single.excess_inf_joint_div_eq .top s

theorem IsCopy.excess_kernel_eq_of_isCopy (h : T.IsCopy U) (x ψ) : exc U.space (U.K x ψ) / U.unit = exc T.space (T.K x ψ) / T.unit := h.excess_div_unit_eq_of_isCopy (.K ⟨(), rfl, rfl⟩ ..)

theorem IsCopy.K_eq_bot (h : T.IsCopy U) {x} (e : T.K x ψ = ⊥) : U.K x ψ = ⊥ :=
  bot_unique (h.single.le (.K ⟨(), rfl, rfl⟩ ..) .bot (by simp [joint]) e.le)

omit [Complete Ω] [IsRich Ω] in
@[simp] theorem joint_pair : joint ![T, T'] = T.space ⊓ T'.space := by ext; simp [Fin.forall_fin_two]

omit [Complete Ω] [IsRich Ω] in
@[simp] theorem joint_star : joint (Option.elim' T L) = T.space ⊓ joint L := by ext; simp [Option.forall]

theorem AreCopies.excess_star_eq (h : AreCopies (Option.elim' T L) (Option.elim' U M) R) (s : Same (Option.elim' T L) (Option.elim' U M) R X Y) :
    exc (U.space ⊓ joint M) Y / (U.unit * ∏ i, (M i).unit) = exc (T.space ⊓ joint L) X / (T.unit * ∏ i, (L i).unit) := by
  simpa using h.excess_inf_joint_div_eq .top s

end Frame

@[simps] def Frames.copies (S : Frames Ω G P) : Frames Ω G P := { S with frames := {U | ∃ T ∈ S.frames, T.IsCopy U} }

namespace Variety
variable (S : Variety Ω G P)

theorem exists_originals (m : ∀ i, M i ∈ S.copies.frames) (d : Pairwise fun i j => Disjoint (M i).sites (M j).sites) (c : R.Countable)
    (o : ∀ i, Disjoint R (M i).sites) : ∃ L, (∀ i, L i ∈ S.frames) ∧ AreCopies L M R := by
  choose L m h using m
  obtain ⟨g, k, e⟩ := exists_copies I Set.countable_empty (Set.countable_iUnion fun i => (L i).countable) c (by simp)
  have s (i) : g i '' (L i).sites ⊆ g i '' ⋃ i, (L i).sites := Set.image_mono (Set.subset_iUnion_of_subset i le_rfl)
  exact ⟨fun i => (L i).move (g i), fun i => S.move_mem (m i) _, fun i => (IsCopy.move ..).symm.trans (h i),
    fun i j n => (k.pairwise n).mono (s i) (s j), d, c, fun i => ⟨(e i).mono_right (s i), o i⟩⟩

theorem exists_original_pair (f : S.copies.Fits U ψ) (f' : S.copies.Fits U' φ) (d : Disjoint U.sites U'.sites) :
    ∃ T T', S.Fits T ψ ∧ S.Fits T' φ ∧ Disjoint T.sites T'.sites ∧ AreCopies ![T, T'] ![U, U'] ∅ := by
  obtain ⟨T, m, h⟩ := f.mem
  obtain ⟨T', m', h'⟩ := f'.mem
  obtain ⟨g, e⟩ := Site.exists_disjoint T'.countable T.countable
  exact ⟨T, T'.move g, ⟨m, f.small, f.wide.trans_eq h.width⟩, ⟨S.move_mem m' g, f'.small, f'.wide.trans_eq h'.width⟩, e,
    h.pair ((IsCopy.move T' g).symm.trans h') e d⟩

theorem exists_original_star (s : S.copies.IsStar U M α) : ∃ T L, S.IsStar T L α ∧ U.width = T.width ∧ (∀ i, (M i).width = (L i).width) ∧
    AreCopies (Option.elim' T L) (Option.elim' U M) ∅ := by
  obtain ⟨L, m, h⟩ := S.exists_originals (M := Option.elim' U M) (Option.forall.2 ⟨s.mem, fun i => (s.fits i).mem⟩)
    (fun | none, none, n => (n rfl).elim | none, some i, _ => s.root i | some i, none, _ => (s.root i).symm
         | some _, some _, n => s.leaves (by simpa using n)) Set.countable_empty (by simp)
  refine ⟨L none, (L <| some ·), ⟨m _, s.wide.trans_eq (h.copy none).width, fun i => ⟨m _, (s.fits i).small, (s.fits i).wide.trans_eq (h.copy (some i)).width⟩,
    fun _ => h.left (by simp), fun _ _ n => h.left (by simpa)⟩, (h.copy none).width, fun i => (h.copy (some i)).width, ?_⟩
  exact (Option.elim'_none_some L).symm ▸ h

def full : Variety Ω G P where
  toFrames := S.copies
  one_le_bound := S.one_le_bound
  nhd_mem := S.nhd_mem
  compact_nhd := S.compact_nhd
  exists_frame p := have ⟨T, m, w⟩ := S.exists_frame p; ⟨T, ⟨T, m, .refl T⟩, w⟩
  translate_mem := fun ⟨_, m, h⟩ g => ⟨_, S.translate_mem m g, h.translate g⟩
  move_mem := fun ⟨_, m, h⟩ g => ⟨_, m, h.trans (.move _ g)⟩
  exc_K {U ψ} := fun ⟨⟨T, m, h⟩, s, w⟩ x => by
    have e := h.excess_kernel_eq_of_isCopy x ψ
    rwa [S.exc_K ⟨m, s, w.trans_eq h.width⟩, mul_div_cancel_left₀ _ T.unit_pos.ne', div_eq_iff U.unit_pos.ne', mul_comm] at e
  le_layer f f' d x _ _ _ _ l i k := by
    obtain ⟨T, T', f, f', d, h⟩ := S.exists_original_pair f f' d
    refine h.le ?_ ?_ ?_ (S.le_layer f f' d x l i k)
    · same_expr
    · same_expr
    rw [joint_pair, Lin.Sub.pow_unit, inf_comm]
    exact inf_le_inf (K_le ..) (sup_le (D_le_right ..) (inf_le_of_right_le (K_le ..)))
  le_D_sup_of_cover f f' d s c w x k := by
    obtain ⟨T, T', f, f', d, h⟩ := S.exists_original_pair f f' d
    refine h.le ?_ ?_ ?_ (S.le_D_sup_of_cover f f' d s c (w.trans_eq (h.copy 0).width) x k)
    · same_expr
    · same_expr
    rw [joint_pair, Lin.Sub.pow_unit]; exact inf_le_inf (K_le ..) (K_le ..)
  grids {ψ} s := by
    obtain ⟨δ, p, w, k⟩ := S.grids s
    refine ⟨δ, p, w, fun t q U ⟨T, m, h⟩ l => ?_⟩
    obtain ⟨n, a, b⟩ := k t q T m (l.trans_eq h.width)
    refine ⟨n, h.width ▸ a, fun ε e => (b (T.unit * (ε / U.unit)) (mul_pos T.unit_pos (div_pos e U.unit_pos))).imp fun x b => ?_⟩
    rw [← le_div_iff₀' T.unit_pos, add_div, mul_div_cancel_left₀ _ T.unit_pos.ne'] at b
    rwa [← le_div_iff₀' U.unit_pos, add_div, h.excess_div_unit_eq_of_isCopy (.finsetInf fun j _ => .K ⟨(), rfl, rfl⟩ (x j) (t • ψ))]
  connected := fun ⟨T, m, h⟩ n x => bot_unique <| h.single.le (.iInf fun _ => .K ⟨(), rfl, rfl⟩ ..) .bot
    (iInf_le_of_le 0 (by simp [joint])) (S.connected m n x).le
  star_le {_ _ U M α} s := by
    obtain ⟨T, L, s, w, v, h⟩ := S.exists_original_star s
    have e := h.excess_star_eq (X := univ.sup fun i => T.D (L i) (α i)) (Y := univ.sup fun i => U.D (M i) (α i)) (by same_expr)
    have l := S.star_le s
    simp only [prod_mul_distrib, w, v] at l ⊢
    rw [mul_mul_mul_comm, ← div_le_iff₀' (mul_pos (unit_pos _) (prod_pos fun _ _ => unit_pos _))] at l ⊢
    exact e.trans_le l
  lists w₀ w α u v ε p := by
    obtain ⟨n, β, a, b, k⟩ := S.lists w₀ w α u v ε p
    refine ⟨n, β, a, b, fun t q U M s c d => ?_⟩
    obtain ⟨T, L, s, w, v, h⟩ := S.exists_original_star s
    obtain ⟨x, l⟩ := k t q T L s (w ▸ c) fun i => v i ▸ d i
    use x
    simp only [prod_mul_distrib] at l ⊢
    rw [mul_assoc (unit _), mul_mul_mul_comm, ← le_div_iff₀' (mul_pos (unit_pos _) (prod_pos fun _ _ => unit_pos _))] at l ⊢
    exact l.trans_eq (h.excess_star_eq (by same_expr)).symm
  boxed w w' ψ ε p := by
    obtain ⟨n, A, B, k, H⟩ := S.boxed w w' ψ ε p
    refine ⟨n, A, B, k, fun t q U U' f f' d e e' => ?_⟩
    obtain ⟨T, T', f, f', d, h⟩ := S.exists_original_pair f f' d
    have u : U.width = T.width := (h.copy 0).width; have u' : U'.width = T'.width := (h.copy 1).width
    refine (H t q T T' f f' d (u ▸ e) (u' ▸ e')).imp fun x l => ?_
    simp only [rk_space, u, u', mul_mul_mul_comm (unit _), mul_left_comm ε] at l ⊢
    rw [← div_le_iff₀' (mul_pos (unit_pos _) (unit_pos _))] at l ⊢
    have := h.excess_div_prod_unit_eq (X := T.space ⊓ T'.space ⊓ univ.inf fun j => T.box T' (x j) (t • A j) (t • B j)) (X' := T.D T' (t • ψ))
      (Y := U.space ⊓ U'.space ⊓ univ.inf fun j => U.box U' (x j) (t • A j) (t • B j)) (Y' := U.D U' (t • ψ)) (by same_expr) (by same_expr)
      (by rw [joint_pair, Lin.Sub.pow_unit]; exact inf_le_left) (by rw [joint_pair, Lin.Sub.pow_unit]; exact inf_le_left)
    rw [Fin.prod_univ_two, Fin.prod_univ_two] at this
    exact this.trans_le l

@[simp] theorem full_bound : S.full.bound = S.bound := rfl
@[simp] theorem full_nhd : S.full.nhd = S.nhd := rfl
theorem mem_full : U ∈ S.full.frames ↔ ∃ T ∈ S.frames, T.IsCopy U := .rfl
theorem subset_full : S.frames ⊆ S.full.frames := fun T m => ⟨T, m, .refl T⟩

theorem exists_full : ∃ S' : Variety Ω G P, S'.bound = S.bound ∧ S'.nhd = S.nhd ∧ S'.frames = {T' | ∃ T ∈ S.frames, T.IsCopy T'} :=
  ⟨S.full, rfl, rfl, rfl⟩

def IsFull : Prop := ∀ T ∈ S.frames, ∀ U, T.IsCopy U → U ∈ S.frames

theorem isFull_full : S.full.IsFull := fun _ ⟨T, m, h⟩ _ h' => ⟨T, m, h.trans h'⟩

@[simps emb pt frame] def Ext.ofFull : S.Ext S.full where
  emb := .id Ω
  pt := .id G
  frame T := T
  bound_eq := rfl
  nhd_eq := rfl
  mem m := S.subset_full m
  width_eq _ := rfl
  sites_eq _ := rfl
  frame_translate _ _ := rfl
  frame_move _ _ := rfl
  space_eq _ := rfl
  K_eq _ _ _ := rfl
  D_eq _ _ _ _ := rfl

end Variety
end SteinbergForms
