import Gln.GaussianModel.SteinbergRankThree.Generation.Modules.Layers
import Gln.GaussianModel.SteinbergRankThree.Generation.Modules.TestProducts
noncomputable section
namespace SteinbergRankThree.CoordinateGeneration.Modules
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology

variable {Ω N : Lin} [Tensor Ω] [Complete Ω] [Sited N] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {𝔽 : SubField Ω} {H : Set G} {A B α : Profile G} {c δ : ℝ} {m : ℕ}

theorem equation_move {T T'} (g) : HasEquation v 𝔽 T T' α c δ → HasEquation v 𝔽 (T.move g) (T'.move g) α c δ := fun ⟨B, Y, X, X', h⟩ =>
  ⟨perm g B, perm g Y, perm g X, perm g X', by
    simpa only [Frame.move, SubField.perm_iff, ← Set.image_union, ← g.image_compl, on_image_perm, Emb.le_iff, ← Hom.map_inf, ← Hom.map_sup, Emb.excess_hom_eq,
      Emb.rk_eq] using h⟩

omit [Complete Ω] in
theorem exists_apart (T T' : Fin m → Frame Ω G P) : ∃ g : Fin m → Equiv.Perm Site,
    Pairwise fun i j => Disjoint (g i '' (T i).sites ∪ g i '' (T' i).sites) (g j '' (T j).sites ∪ g j '' (T' j).sites) := by
  obtain ⟨g, c, -⟩ := exists_copies (Fin m) Set.countable_empty (Set.countable_iUnion fun i => (T i).countable.union (T' i).countable)
    Set.countable_empty (by simp)
  refine ⟨g, c.pairwise.mono fun i j => .mono ?_ ?_⟩ <;> rw [← Set.image_union] <;> exact Set.image_mono (Set.subset_iUnion_of_subset _ le_rfl)

theorem fits_smul {T} {s w : ℝ} (p : 0 < s) (m : T ∈ v.frames) (e : T.width = s * w) (n : tsupport α ⊆ S.nhd) (l : S.bound * α.peak ≤ w) :
    S.Fits T (s • α) := ⟨v.subset m, (tsupport_smul_subset ..).trans n, by rw [e, peak_smul, max_eq_left p.le]; nlinarith⟩

namespace Twin
variable (t : Twin N 𝔽 v.field)

def size (p : Profile G × Frame Ω G P) (A : Profile G) : ℝ := exc (t.a (p.2.K v.pt A)) (t.b (p.2.K v.pt p.1))

abbrev Misses (u : Test G) (T T' : Frame Ω G P) (α : Profile G) (c : ℝ) : Prop := Fails (T.sites ∪ T'.sites) (t.a T.space ⊓ t.a T'.space)
  (fun i => t.a (T.K v.pt (α.about (u.move i))) ⊔ t.b (T'.K v.pt (α.about (u.move i)))) (T.unit * α.area * (T'.unit * α.area)) c

theorem size_le {u : Fin m → Test G} {T T' : Fin m → Frame Ω G P} {α α₀ α₁ : Fin m → Profile G} (l : v.const ≤ 𝔽) (p : 0 ≤ c)
    (f : ∀ i, t.Misses (u i) (T i) (T' i) (α i) c)
    (d : Pairwise fun i j => Disjoint ((T i).sites ∪ (T' i).sites) ((T j).sites ∪ (T' j).sites)) (w : ∀ i, T' i ∈ v.frames ∧ S.Fits (T' i) (α₁ i))
    (a : ∀ i, (α i).Inside (α₁ i)) (b : α₁ ≤ α₀) (ab : A ≤ B) (k : ∀ᶠ T₀ in wide v, Kills u v.pt α₀ A B T₀ T T') :
    ∀ᶠ p in fine v, t.size p B ≤ (1 - c ^ m) * t.size p A := by
  have about {ψ φ : Profile G} (g : G) (l : ψ ≤ φ) : ψ.about g ≤ φ.about g := le_def.2 fun u => by simpa using l _
  have inside (i) (g : G) : ((α i).about g).Inside ((α₁ i).about g) :=
    inside_iff.2 ((inside_iff.1 (a i)).imp fun δ h => ⟨h.1, fun u => by simpa using h.2 _⟩)
  refine eventually_curry_iff.2 ((eventually_all.2 fun i => eventually_all.2 fun j => (inside i ((u i).move j)).inGraphs).mono fun β gr => ?_)
  obtain ⟨W, top⟩ := Finite.exists_le fun i => S.bound * (α₁ i).peak
  filter_upwards [k, eventually_wide W (Set.countable_iUnion fun i => (T i).countable.union (T' i).countable)] with T₀ k ⟨m₀, w₀, d₀⟩
  replace d₀ i := (Set.disjoint_iUnion_right.1 d₀ i).symm
  refine excess_le_of_le_relations f d p (fun i => On.compl (t.a.on (T₀.on_K ..)) (d₀ i)) (fun i => On.compl (t.on_K m₀ β) (d₀ i))
    (fun i => On.compl (t.a.on (T₀.on_K ..)) (d₀ i)) (t.a.mono (T₀.K_anti _ ab)) ?_
  have e (Z A) : T₀.space ⊓ Z ⊓ T₀.K v.pt A = Z ⊓ T₀.K v.pt A := by rw [inf_assoc, inf_eq_right.2 (inf_le_of_right_le (T₀.K_le ..))]
  replace k := t.a.mono k
  simp only [e, Lax.map_pow, Hom.map_inf, Hom.map_sup, Hom.map_finsetInf, Hom.map_finsetSup, Hom.map_map, Hom.map_inter, Hom.map_comap] at k
  refine k.trans (sup_le_sup_left (inter_mono fun j => Lin.Sub.comap_mono _ (Finset.sup_le fun i _ => ?_)) _)
  grw [← Finset.le_sup (Finset.mem_univ i) (f := fun i => t.a _ ⊔ t.b _)]
  have c := v.const_D (v.translate_mem m₀ ((u i).move (j i))⁻¹) (w i).1 (Set.disjoint_union_left.1 (d₀ i)).2.symm
    (.translate ⟨v.subset m₀, (w i).2.small, (top i).trans w₀⟩ _) (w i).2
  rw [Frame.D_translate_left, inv_inv] at c
  refine (sup_le_sup (inf_le_of_right_le (t.a.mono ((T i).K_anti _ (about _ ((a i).le.trans (b i))))))
    (inf_le_of_right_le ((t.a.mono (T₀.D_anti _ (about _ (b i)))).trans (t.D_le l m₀ (w i).1 c (gr i (j i)))))).trans ?_
  order

variable [IsRich Ω] (h : IsCoordinates v 𝔽 H)
include h

theorem misses {u : Test G} {T T'} (m : T ∈ v.frames) (m' : T' ∈ v.frames) (f : S.Fits T α) (f' : S.Fits T' α) (d : Disjoint T.sites T'.sites)
    (n : α ≠ 0) (e : HasEquation v 𝔽 T T' α c δ) (g : ∀ i, u.move i ∈ H)
    (dense : δ * (T.width ^ 2 * T'.width ^ 2) ≤ c / 2 * (Fintype.card u.U * α.area ^ 2)) : t.Misses u T T' α (c / 2) := by
  obtain ⟨B, Y, X, X', b, y, x, x', ob, oy, ox, ox', l, l', source, jets⟩ := e
  obtain ⟨R, r, s, rb, ry, rx, rx'⟩ := Site.exists_large ((Site.eventually_subset (T.countable.union T'.countable)).and
    ((eventually_on B).and ((eventually_on Y).and ((eventually_on X).and (eventually_on X')))))
  have p := mul_pos T.unit_pos (area_pos.2 n); have p' := mul_pos T'.unit_pos (area_pos.2 n)
  have fb := h.le_field b; have gb i := h.act_mem (g i) b
  have both {Z : Ω.Sub Unit} (z : 𝔽 Z) : t.ℬ (t.a Z) := t.agree z ▸ t.mem_b (h.le_field z)
  have act {T Z C} (g : G) (m : T ∈ v.frames) (z : v.const Z) (c : v.field C) :
      exc Z (T.K v.pt (α.about g) ⊔ v.act g C) = exc Z (T.K v.pt α ⊔ C) := by
    rw [← (v.act g).exc_apply_apply (v.const_le z) (Class.sup _ (v.field_K m α) c), (v.act g).map_sup (v.field_K m α) c, v.act_const g z, v.act_K g m, T.K_smul]
  have rank {T} (g : G) (f : S.Fits T α) : exc T.space (T.K v.pt (α.about g)) = T.unit * α.area := by rw [← T.K_smul, S.exc_K f]
  have twin {Z C} ψ (z : v.const Z) (c : 𝔽 C) : exc (t.a Z) (t.b (T'.K v.pt ψ) ⊔ t.a C) = exc Z (T'.K v.pt ψ ⊔ C) := by
    rw [← t.agree (h.const_le z), ← t.agree c, ← t.b.map_sup (v.field_K m' ψ) (h.le_field c),
      t.b.exc_apply_apply (v.const_le z) (Class.sup _ (v.field_K m' ψ) (h.le_field c))]
  have rank' (g : G) : exc (t.a T'.space) (t.b (T'.K v.pt (α.about g))) = T'.unit * α.area := by
    simpa [rank g f'] using twin (α.about g) (v.const_space m') 𝔽.bot
  refine fails t.free_a t.free_b (X := t.a X) (X' := t.a X') (Q := t.a Y) (B := fun i => t.a (v.act (u.move i) B)) r (fun i => ⟨by simp [t.mem_a],
    ⟨both (h.const_le (v.const_space m')), both (h.const_le x'), t.mem_b (v.field_K m' _), both (gb i)⟩,
    ⟨d, s, t.a.on T.on_space, t.a.on (T.on_K ..), t.a.on T'.on_space, t.on_K m' _⟩,
    ⟨t.a.on (On.inter rx ox), t.a.on (On.inter rx' ox'), t.a.on (On.inter ry oy), t.a.on ((v.act _).on fb (On.inter rb ob))⟩, t.a.mono l, t.a.mono l'⟩)
    (mul_pos p p') (by simp [rank _ f, rank']) (fun i => ?_) ?_
  · rw [twin _ x' (gb i), rank', ← t.a.map_sup, t.a.excess_hom_eq, t.a.excess_hom_eq, rank _ f, act _ m x fb, act _ m' x' fb, t.a.rk_eq, t.a.rk_eq, (v.act _).rk_eq fb]
    grw [← jets, excess_mono₃ (le_refl X) (sup_le_sup_left (inf_le_right (a := T.space) (b := B)) (T.K v.pt α)),
      excess_mono₃ (le_refl X') (sup_le_sup_left (inf_le_right (a := T'.space) (b := B)) (T'.K v.pt α))]
    generalize T.unit * α.area = a, T'.unit * α.area = a' at p p'
    exact le_of_eq (by field_simp)
  · simp only [← Hom.map_inf, ← Hom.map_sup, Emb.excess_hom_eq]
    rw [T.rk_space, T'.rk_space] at source
    linarith [mul_le_mul_of_nonneg_left dense (mul_pos T.unit_pos T'.unit_pos).le]

theorem exists_ratio (k : HasTests v.frames H v.pt) : ∃ E : Profile G, tsupport E ⊆ H ∧ ∃ q < 1, ∃ l : Filter ℝ, l.NeBot ∧ l ≤ 𝓝 0 ∧
    ∀ j : ℕ, ∀ᶠ s : ℝ in l, ∀ᶠ p in fine v, t.size p (((j + 1) * s) • E) ≤ q * t.size p ((j * s) • E) := by
  obtain ⟨l, nb, small, c, pc, var⟩ := h.varies
  choose! α₁ p₁ i₁ s₁ using fun (α₀ : Profile G) (p₀ : 0 < α₀ 1) =>
    (frequently_thin.and_eventually ((thin_inside p₀).and (Maass.thin_support S.nhd_mem))).exists
  choose! α p i var using fun α₀ p₀ => (frequently_thin.and_eventually ((thin_inside (p₁ α₀ p₀)).and var)).exists
  have area α₀ p₀ : 0 < (α α₀).area := area_pos.2 (DFunLike.ne_iff.2 ⟨1, (p α₀ p₀).ne'⟩)
  choose! W var using fun α₀ p₀ δ (p : 0 < δ) => have := area α₀ p₀
    eventually_atTop.1 ((eventually_ge_atTop (S.bound * (α₁ α₀).peak)).and (var α₀ p₀ (c / 2 * (α α₀).area ^ 2 * δ) (by positivity)))
  obtain ⟨m, u, E, large, e, k⟩ := k W
  refine ⟨E, e, 1 - (c / 2) ^ m, sub_lt_self _ (by positivity), l, nb, small.trans nhdsWithin_le_nhds, fun j => ?_⟩
  obtain ⟨w, k⟩ := k j
  choose δ pos wide dense using fun i => (large i).dense
  have p₀ a := (large a).profile_pos
  replace var i := var _ (p₀ i) _ (pos i) _ (wide i)
  filter_upwards [small self_mem_nhdsWithin, eventually_all.2 fun i => (var i).2] with s (ps : 0 < s) frames
  choose T mem T' mem' wd wd' d eqn using frames
  obtain ⟨g, apart⟩ := exists_apart T T'
  replace mem i := v.move_mem (mem i) (g i); replace mem' i := v.move_mem (mem' i) (g i)
  have f i := fits_smul ps (mem i) (wd i) (s₁ _ (p₀ i)) (var i).1; have f' i := fits_smul ps (mem' i) (wd' i) (s₁ _ (p₀ i)) (var i).1
  have ins {ψ φ : Profile G} (i : ψ.Inside φ) : (s • ψ).Inside (s • φ) := by
    obtain ⟨δ, p, h⟩ := inside_iff.1 i
    exact inside_iff.2 ⟨s * δ, by positivity, by simpa [ps, ps.le, ← mul_add] using h⟩
  replace i a := ins (i _ (p₀ a))
  refine t.size_le (u := u) (α₀ := fun a => s • (u a).profile) h.const_le (half_pos pc).le
    (fun a => t.misses h (mem a) (mem' a) ((f a).mono (i a).le) ((f' a).mono (i a).le) ((Set.disjoint_image_iff (g a).injective).2 (d a))
      (area_pos.1 (by have := area _ (p₀ a); rw [area_smul]; positivity)) (equation_move _ (eqn a)) (large a).mem ?_)
    apart (fun a => ⟨mem' a, f' a⟩) i (fun a => (ins (i₁ _ (p₀ a))).le) (le_def.2 fun x => show max _ 0 * E x ≤ max _ 0 * E x by
      have := E.nonneg x; gcongr; simp) ?_
  · grw [← dense a]; simp only [Frame.move_width, wd, wd', area_smul, max_eq_left ps.le]; linarith
  filter_upwards [eventually_wide (s * w) (Set.countable_iUnion fun i => ((T i).move (g i)).countable.union ((T' i).move (g i)).countable)]
    with T₀ ⟨m₀, w₀, d₀⟩
  refine k s ps _ _ _ ⟨m₀, fun i => ⟨mem i, mem' i⟩, fun i => ⟨wd i, wd' i⟩, fun i => Set.disjoint_union_right.1 (Set.disjoint_iUnion_right.1 d₀ i), ?_⟩ w₀
  simp only [Set.disjoint_union_left, Set.disjoint_union_right] at apart
  have cross a b : Disjoint (g a '' (T a).sites) (g b '' (T' b).sites) := by
    obtain rfl | n := eq_or_ne a b; exacts [(Set.disjoint_image_iff (g a).injective).2 (d a), (apart n).2.1]
  rintro (a | a) (b | b) n
  exacts [(apart (by simpa using n)).1.1, cross a b, (cross b a).symm, (apart (by simpa using n)).2.2]

theorem exists_decay (k : HasTests v.frames H v.pt) : ∃ E : Profile G, tsupport E ⊆ H ∧
    ∀ ε > 0, ∃ᶠ η : ℝ in 𝓝 0, ∀ᶠ p in fine v, t.size p (η • E) ≤ ε * t.size p 0 := by
  obtain ⟨E, e, q, lt, l, _, small, k⟩ := t.exists_ratio h k
  have pos p A : 0 ≤ t.size p A := exc_nonneg ..
  have step (j : ℕ) : ∀ᶠ s : ℝ in l, ∀ᶠ p in fine v, t.size p ((j * s) • E) ≤ max q 0 ^ j * t.size p 0 := by
    induction j with
    | zero => simp [show (0 : ℝ) • E = 0 by ext; simp]
    | succ j a =>
      filter_upwards [a, k j] with s a b
      filter_upwards [a, b] with p a b
      rw [Nat.cast_succ, pow_succ', mul_assoc]
      exact b.trans (mul_le_mul (le_max_left ..) a (pos ..) (le_max_right ..))
  refine ⟨E, e, fun ε p => ?_⟩
  obtain ⟨j, lt⟩ := exists_pow_lt_of_lt_one p (max_lt lt one_pos)
  exact (((continuous_const_mul (j : ℝ)).tendsto' 0 0 (by simp)).mono_left small).frequently
    ((step j).mono fun s h => h.mono fun p h => h.trans (mul_le_mul_of_nonneg_right lt.le (pos ..))).frequently

end Twin
end SteinbergRankThree.CoordinateGeneration.Modules
