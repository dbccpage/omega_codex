import Gln.GaussianModel.SteinbergRankThree.Separation.Contacts.Defs

noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω L L' : Lin} [Tensor Ω] [Complete Ω] [Tensor L] [Tensor L'] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {X Y Z : Ω.Sub Unit} {T : Frame Ω G P} {ψ : Profile G} {x y : Ω.Sub Unit → L.Sub Unit} {I : Type*}

theorem regular_const (c : v.const X) : X ∈ v.regular := .inl c

theorem regular_K_smul (m : T ∈ v.frames) (f : S.Fits T ψ) (g : G) : T.K (g • v.pt) ψ ∈ v.regular := .inr ⟨T, m, g, ψ, f, rfl⟩

theorem regular_K (m : T ∈ v.frames) (f : S.Fits T ψ) : T.K v.pt ψ ∈ v.regular := by simpa using regular_K_smul m f 1

theorem regular_space (m : T ∈ v.frames) : T.space ∈ v.regular := .inl (v.const_space m)

theorem field_of_regular : X ∈ v.regular → v.field X := by
  rintro (c | ⟨T, m, g, ψ, -, rfl⟩)
  exacts [v.const_le c, T.K_smul .. ▸ v.field_K m _]

theorem regular_perm (g) : X ∈ v.regular → perm g X ∈ v.regular := by
  rintro (c | ⟨T, m, u, ψ, f, rfl⟩)
  exacts [.inl (v.const.perm_mem g c), regular_K_smul (v.move_mem m g) (f.move g) u]

theorem _root_.Maass.PPoint.isValue (x : Maass.PPoint v.field L) : v.IsValue fun X => x X where
  rk_eq r := x.rk_eq (field_of_regular r)
  map_perm g r := x.map_perm g (field_of_regular r)
  rk_sup_le {s} r := have m : ∀ X ∈ s, v.field (id X) := fun _ h => field_of_regular (r h)
    (rk_mono (x.finsetSup_le m)).trans (x.rk_eq (v.field.finsetSup m)).le

theorem _root_.GaussianFoundations.Galois.Point.isValue (x : Galois.Point Ω L) : v.IsValue fun X => x X := (x.toPPoint v.field).isValue

theorem isValue_id : v.IsValue fun X => X := (SitedFieldEmbedding.id Ω).toPoint.isValue

namespace IsValue
variable (h : v.IsValue x)
include h

theorem rk_finsetSup_le {s : Finset I} {X : I → Ω.Sub Unit} (r : ∀ i ∈ s, X i ∈ v.regular) : rk (s.sup fun i => x (X i)) ≤ rk (s.sup X) := by
  classical
  simpa [Finset.sup_image, Function.comp_def] using h.rk_sup_le (s := s.image X) (by simpa [Set.subset_def])

theorem rk_pair_le (a : X ∈ v.regular) (b : Y ∈ v.regular) : rk (x X ⊔ x Y) ≤ rk (X ⊔ Y) := by
  classical
  simpa using h.rk_sup_le (s := {X, Y}) (by simp [Set.insert_subset_iff, a, b])

theorem excess_value_le_of_regular (a : X ∈ v.regular) (b : Y ∈ v.regular) : exc (x X) (x Y) ≤ exc X Y := sub_le_sub (h.rk_pair_le a b) (h.rk_eq b).ge

theorem dist_le (a : X ∈ v.regular) (b : Y ∈ v.regular) : dist (x X) (x Y) ≤ dist X Y := add_le_add (h.excess_value_le_of_regular a b) (h.excess_value_le_of_regular b a)

theorem mono (a : X ∈ v.regular) (b : Y ∈ v.regular) (l : X ≤ Y) : x X ≤ x Y :=
  excess_eq_zero₂.1 (((h.excess_value_le_of_regular a b).trans (excess_eq_zero₂.2 l).le).antisymm (exc_nonneg ..))

theorem lipschitzOn : LipschitzOnWith 1 x v.regular := .mk_one fun _ a _ b => h.dist_le a b

theorem continuousOn : ContinuousOn x v.regular := h.lipschitzOn.continuousOn

protected theorem on {R} (a : X ∈ v.regular) : On R X → On R (x X) := fun ⟨T, l, c, e⟩ => ⟨T, l, c, fun g f => by rw [← h.map_perm g a, e g f]⟩

protected theorem indep (a : X ∈ v.regular) (b : Y ∈ v.regular) : Indep X Y → Indep (x X) (x Y) := fun ⟨R, o, p⟩ => ⟨R, h.on a o, h.on b p⟩

theorem le_finsetSup {s : Finset I} {X : I → Ω.Sub Unit} (r : ∀ i ∈ s, X i ∈ v.regular) (c : Z ∈ v.regular)
    (e : rk (s.sup X) ≤ rk (s.sup fun i => x (X i))) (l : Z ≤ s.sup X) : x Z ≤ s.sup fun i => x (X i) := by
  classical
  have := h.rk_sup_le (s := insert Z (s.image X)) (by simpa [Set.subset_def, c])
  simp only [Finset.sup_insert, Finset.sup_image, Function.comp_def, id, sup_eq_right.2 l] at this
  exact sup_eq_right.1 (eq_of_le_of_rk_le le_sup_right (this.trans e)).symm

theorem le_sup_of_indep (a : X ∈ v.regular) (b : Y ∈ v.regular) (c : Z ∈ v.regular) (i : Indep X Y) (l : Z ≤ X ⊔ Y) : x Z ≤ x X ⊔ x Y := by
  classical
  simpa using h.le_finsetSup (s := {X, Y}) (X := id) (by simp [a, b]) c (by simp [i.rk_sup, (h.indep a b i).rk_sup, h.rk_eq a, h.rk_eq b]) (by simpa)

theorem map_sup_of_indep (a : X ∈ v.regular) (b : Y ∈ v.regular) (c : X ⊔ Y ∈ v.regular) (i : Indep X Y) : x (X ⊔ Y) = x X ⊔ x Y :=
  (h.le_sup_of_indep a b c i le_rfl).antisymm (sup_le (h.mono a c le_sup_left) (h.mono b c le_sup_right))

theorem map_inf_of_indep (a : X ∈ v.regular) (b : Y ∈ v.regular) (c : X ⊓ Y ∈ v.regular) (i : Indep X Y) : x (X ⊓ Y) = x X ⊓ x Y :=
  eq_of_le_of_rk_le (le_inf (h.mono c a inf_le_left) (h.mono c b inf_le_right)) (by
    rw [h.rk_eq c, i.rk_inf, (h.indep a b i).rk_inf, h.rk_eq a, h.rk_eq b])

theorem congr (e : ∀ X ∈ v.regular, y X = x X) : v.IsValue y where
  rk_eq r := e _ r ▸ h.rk_eq r
  map_perm g r := by rw [e _ r, e _ (regular_perm g r), h.map_perm g r]
  rk_sup_le r := Finset.sup_congr rfl (fun X m => e X (r m)) ▸ h.rk_sup_le r

theorem point (f : Galois.Point L L') : v.IsValue fun X => f (x X) where
  rk_eq r := (f.rk_eq _).trans (h.rk_eq r)
  map_perm g r := by rw [h.map_perm g r, f.map_perm]
  rk_sup_le {s} r := (rk_mono (f.finsetSup_le s x)).trans ((f.rk_eq _).trans_le (h.rk_sup_le r))

theorem comp {f : Ω.Sub Unit → Ω.Sub Unit} (k : v.IsValue f) (m : Set.MapsTo f v.regular v.regular) : v.IsValue fun X => x (f X) where
  rk_eq r := (h.rk_eq (m r)).trans (k.rk_eq r)
  map_perm g r := by rw [k.map_perm g r, h.map_perm g (m r)]
  rk_sup_le r := (h.rk_finsetSup_le fun _ a => m (r a)).trans (k.rk_sup_le r)

end IsValue

variable [IsRich Ω]

theorem act_K_smul (g u : G) (m : T ∈ v.frames) (ψ) : v.act g (T.K (u • v.pt) ψ) = T.K ((u * g) • v.pt) ψ := by
  rw [T.K_smul, v.act_K g m, mul_smul, T.K_smul u]

theorem regular_act (g : G) : X ∈ v.regular → v.act g X ∈ v.regular := by
  rintro (c | ⟨T, m, u, ψ, f, rfl⟩)
  · rw [v.act_const g c]; exact .inl c
  · rw [act_K_smul g u m]; exact regular_K_smul m f _

theorem IsValue.act (h : v.IsValue x) (g : G) : v.IsValue fun X => x (v.act g X) := h.comp (v.act g).toPPoint.isValue fun _ => regular_act g

variable (v) in
theorem exists_isValue (p : P) : ∃ x : Ω.Sub Unit → Ω.Sub Unit, v.IsValue x ∧ (∀ X, v.const X → x X = X) ∧
    ∀ T ∈ v.frames, ∀ (g : G) (ψ), S.Fits T ψ → x (T.K (g • v.pt) ψ) = T.K (g • p) ψ := by
  classical
  let K (X Y : Ω.Sub Unit) := ∃ T ∈ v.frames, ∃ ψ, S.Wide T ψ ∧ rk Y = rk X ∧ T.K v.pt ψ = X ∧ T.K p ψ = Y
  let R (X Y : Ω.Sub Unit) := v.const X ∧ Y = X ∨ K X Y
  have rank {X Y} : R X Y → rk Y = rk X := by rintro (⟨-, rfl⟩ | ⟨_, _, _, _, e, _⟩); exacts [rfl, e]
  have kernels {ι : Type} [Fintype ι] {X Y : ι → Ω.Sub Unit} (h : ∀ i, K (X i) (Y i)) {C} (c : v.const C) :
      exc (Finset.univ.sup Y) C ≤ exc (Finset.univ.sup X) C := by
    choose T m ψ w r a b using h
    have := v.rk_block_inf_le m w (v.const.comap (f := .sumFst ι) c) p
    simp only [Frame.block, a, b] at this
    simp only [← map_sumFst_pi, ← Generation.excess_comap₇, excess_eq_rank_sub_rank_inf₂ (Lin.Sub.pi _), rk_pi, r]; linarith
  have key {ι : Type} (s : Finset ι) {X Y : ι → Ω.Sub Unit} (h : ∀ i ∈ s, R (X i) (Y i)) : rk (s.sup Y) ≤ rk (s.sup X) := by
    have o i (m : i ∈ s.filter fun i => ¬K (X i) (Y i)) := (h i (Finset.mem_filter.1 m).1).resolve_right (Finset.mem_filter.1 m).2
    have := kernels (ι := s.filter fun i => K (X i) (Y i)) (fun i => (Finset.mem_filter.1 i.2).2) (v.const.finsetSup fun i m => (o i m).1)
    rw [← s.filter_union_filter_not_eq fun i => K (X i) (Y i), Finset.sup_union, Finset.sup_union, Finset.sup_congr rfl fun i m => (o i m).2]
    simpa only [exc, Finset.univ_eq_attach, Finset.sup_attach, sub_le_sub_iff_right] using this
  have unique {X Y Z} (a : R X Y) (b : R X Z) : Y = Z := by
    have : rk (Y ⊔ Z) ≤ rk X := by simpa using key {Y, Z} (X := fun _ => X) (Y := id) (by simp only [Finset.mem_insert, Finset.mem_singleton]; grind)
    exact (eq_of_le_of_rk_le le_sup_left (rank a ▸ this)).trans (eq_of_le_of_rk_le le_sup_right (rank b ▸ this)).symm
  have fit {T ψ} (m : T ∈ v.frames) (f : S.Fits T ψ) (g : G) : R (T.K (g • v.pt) ψ) (T.K (g • p) ψ) :=
    .inr ⟨T, m, ψ.about g, ⟨f.mem, by simpa using f.wide⟩, by rw [S.rk_K f, S.rk_K f], (T.K_smul ..).symm, (T.K_smul ..).symm⟩
  have : ∀ X ∈ v.regular, ∃ Y, R X Y := by rintro X (c | ⟨T, m, g, ψ, f, rfl⟩); exacts [⟨_, .inl ⟨c, rfl⟩⟩, ⟨_, fit m f g⟩]
  choose! x h using this
  refine ⟨x, ⟨fun r => rank (h _ r), fun g r => unique (h _ (regular_perm g r)) ?_, fun r => key _ fun X m => h X (r m)⟩,
    fun X c => unique (h X (.inl c)) (.inl ⟨c, rfl⟩), fun T m g ψ f => unique (h _ (regular_K_smul m f g)) (fit m f g)⟩
  obtain ⟨c, e⟩ | ⟨T, m, ψ, w, e, a, b⟩ := h _ r
  · exact .inl ⟨v.const.perm_mem g c, by rw [e]⟩
  · exact .inr ⟨T.move g, v.move_mem m g, ψ, ⟨S.move_mem w.mem g, w.wide⟩, by simpa, by simpa, by simpa⟩

end SteinbergRankThree.Surface.Var
