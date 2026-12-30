import Gln.GaussianModel.FormsAsCovers.ShearedStability.RankBounds.TwistedQuotients
import Gln.GaussianModel.Ramanujan.Stability.Heart

noncomputable section
namespace FormsAsCovers.Shear
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent ZeroObject

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] {σ : Stability D} {up : D ⥤ D} [up.CommShift ℤ] [up.IsTriangulated] {x y : ∀ E, E ⟶ up.obj E}
  {A B A' B' G J M S U Z : D} {β θ r r' : ℝ}

structure IsCentral (up : D ⥤ D) (x : ∀ E, E ⟶ up.obj E) : Prop where
  comm {A B : D} (f : A ⟶ B) : f ≫ x B = x A ≫ up.map f
  map (E : D) : up.map (x E) = x (up.obj E)
  shift (E : D) : ∃ e, (x E)⟦(1 : ℤ)⟧' ≫ e = x (E⟦(1 : ℤ)⟧)

structure IsPencil (up : D ⥤ D) (x y : ∀ E, E ⟶ up.obj E) : Prop where
  left : IsCentral up x
  right : IsCentral up y
  tri (E : D) : IsTri (biprod.lift (x E) (y E)) (biprod.desc (y (up.obj E)) (-x (up.obj E)))

def Meet (σ : Stability D) (r : ℝ) (A B : D) : Prop := ∃ U K K', IsExt A U K ∧ IsExt B U K' ∧ σ.mass K + σ.mass K' ≤ r

theorem Meet.mono (h : Meet σ r A B) (l : r ≤ r' := by linarith) : Meet σ r' A B := have ⟨U, K, K', a, b, m⟩ := h; ⟨U, K, K', a, b, m.trans l⟩

theorem Meet.of_iso (h : Meet σ r A B) (e : A ≅ A') (e' : B ≅ B') : Meet σ r A' B' :=
  have ⟨U, K, K', a, b, m⟩ := h; ⟨U, K, K', a.iso₁ e, b.iso₁ e', m⟩

theorem IsCentral.kills (h : IsCentral up x) (f : cone (x M) ⟶ J) : f ≫ x J ≫ x _ = 0 := by
  obtain ⟨d, t⟩ := tri_cone (x M)
  obtain ⟨k, e⟩ := IsTri.desc (f := toCone (x M)) (g := d) ⟨_, Pretriangulated.rot_of_distTriang _ t⟩ (f ≫ x J) (by
    rw [← Category.assoc, h.comm, ← h.map, ← up.map_comp, (tri_cone _).zero_assoc, zero_comp, up.map_zero])
  obtain ⟨s, w⟩ := h.shift M
  have z : d ≫ (x M)⟦(1 : ℤ)⟧' = 0 := Pretriangulated.comp_distTriang_mor_zero₃₁ _ t
  rw [← reassoc_of% e, h.comm k, ← w, Category.assoc, reassoc_of% z, zero_comp]

variable [IsTriangulated D]

theorem Meet.biprod : Meet σ r A B → Meet σ r' A' B' → Meet σ (r + r') (A ⊞ A') (B ⊞ B') := fun ⟨_, _, _, a, b, m⟩ ⟨_, _, _, a', b', m'⟩ =>
  have ⟨_, a, p⟩ := a.sum a'
  have ⟨_, b, q⟩ := b.sum b'
  ⟨_, _, _, a, b, by linarith [σ.isNorm.le_add p, σ.isNorm.le_add q]⟩

theorem mass_hi_biprod (σ : Stability D) (θ : ℝ) (e : U ≅ A ⊞ B) : σ.mass (σ.hi θ U) = σ.mass (σ.hi θ A) + σ.mass (σ.hi θ B) := by
  have : σ.mass (σ.lo θ U) = _ := σ.mass_iso ((σ.loFunctor θ).mapIso e ≪≫ (σ.nonempty_lo_biprod θ A B).some)
  rw [σ.mass_biprod] at this
  linarith [σ.mass_lo_add_hi θ U, σ.mass_lo_add_hi θ A, σ.mass_lo_add_hi θ B, σ.mass_iso e, σ.mass_biprod A B]

theorem IsPencil.rk_le (h : IsPencil up x y) (t : σ.Lowers σ.toSlicing up.obj (β / 4)) (p : 0 ≤ β) (j : σ.above (-(π / 2) + β) J)
    (a : RankLE σ (x J ≫ x _) r) (b : RankLE σ (y J ≫ y _) r) : σ.rk 0 J ≤ 6 * r := by
  have pair {A θ s s'} {f : J ⟶ A} (k : σ.above θ A) (l : -(π / 2) + β / 2 ≤ θ) (a : RankLE σ (f ≫ x A) s) (b : RankLE σ (f ≫ y A) s') :
      RankLE σ f (s + s') := ((((a.comp biprod.inl).add (b.comp biprod.inr)).congr (by ext <;> simp)).of_comp (h.tri A).inv.choose_spec
    (σ.rk_of_above ((t (t k)).shift (θ := π / 2) (-1))).le).mono
  have c (A) : x A ≫ y _ = y A ≫ x _ := by rw [h.right.comm, h.left.map]
  have m : RankLE σ (x J ≫ y _) (r + r) := pair (t (t j)) (by linarith) ((a.comp (y _)).congr (by rw [Category.assoc, c, Category.assoc]))
    ((b.comp (x _)).congr (by rw [c, Category.assoc, Category.assoc, c]))
  exact ((pair j (by linarith) ((pair (t j) (by linarith) a m).pre (𝟙 J)) ((pair (t j) (by linarith) (m.congr (c J)) b).pre (𝟙 J))).mono).rk_le

theorem IsCentral.rank_sq (h : IsCentral up x) {p : M ⟶ S} {a : S ⟶ U} {b : up.obj M ⟶ U} {g : U ⟶ Z} (t : IsTri b g) (e : p ≫ a = x M ≫ b) :
    RankLE σ (x (cone a) ≫ x _) (σ.rk 0 ((cone p)⟦(1 : ℤ)⟧) + σ.mass Z) := by
  obtain ⟨φ, _, u, -⟩ := (tri_cone (x M)).exists_octahedron t (tri_cone _)
  obtain ⟨_, ψ, v, -⟩ := (tri_cone p).exists_octahedron (s := toCone (x M ≫ b)) (tri_cone a) (by rw [e]; exact tri_cone _)
  exact (((RankLE.zero ((Category.assoc ..).symm.trans (h.kills (φ ≫ ψ)))).of_pre u (σ.rk_le_mass ..)).of_pre v.rot.choose_spec le_rfl).mono

theorem mass_lo_up_le (t : σ.Lowers σ.toSlicing up.obj (β / 4)) (l : β ∈ Icc 0 1) (a : σ.above (-(π / 2)) A) :
    β * σ.mass (σ.lo (-(π / 2)) (up.obj A)) ≤ 4 * σ.mass (up.obj (σ.lo (-(π / 2) + β) A)) := by
  have := l.1; have := l.2; have := pi_gt_three
  let τ := σ.rotate (π - β / 2)
  have z := (t a).between_lo (-(π / 2))
  replace z : τ.Between (-(π / 2) + β / 2) (π / 2 - β / 2) (σ.lo (-(π / 2)) (up.obj A)) := ⟨above.mono (σ := σ.toSlicing) z.1, below.mono (σ := σ.toSlicing) z.2⟩
  have o {θ X} (h : σ.above θ X) (l : -(π / 2) + β / 2 ≤ θ) : τ.rk 0 X = 0 := τ.rk_of_above (a := π / 2) (above.mono (σ := σ.toSlicing) h)
  have m : τ.mass = σ.mass := σ.mass_rotate
  rw [← m]
  linarith [mul_mass_le_rank ⟨by linarith, by linarith⟩ z, rk_heart z.mono, τ.rk_le₂ (σ.isExt (-(π / 2)) (up.obj A)).inv 0,
    o ((σ.above_hi (-(π / 2)) (up.obj A)).shift (θ := π / 2) (-1)) (by linarith), τ.rk_le₂ ((σ.isExt (-(π / 2) + β) A).map up) 0,
    o (t (σ.above_hi (-(π / 2) + β) A)) (by linarith), τ.rk_le_mass 0 (up.obj (σ.lo (-(π / 2) + β) A))]

theorem IsPencil.meet [up.Faithful] (h : IsPencil up x y) (t : σ.Lowers σ.toSlicing up.obj (β / 4)) (l : β ∈ Ioc 0 1) (m : σ.below (π / 2) M)
    (m' : σ.below (π / 2) (up.obj M)) (g : σ.above (-(π / 2)) G) {p q : M ⟶ S} {j : S ⟶ G} {u : up.obj M ⟶ G} {v : G ⟶ A} (tri : IsTri u v)
    (hp : p ≫ j = x M ≫ u) (hq : q ≫ j = y M ≫ u) (mono : σ.above (-(π / 2)) (cone j))
    (epi : ∀ {T} (f : S ⟶ T), σ.above (-(π / 2)) T → p ≫ f = 0 → q ≫ f = 0 → f = 0) :
    Meet σ (13 / β * (σ.mass (σ.hi (π / 2 - β) (cone p)) + σ.mass (σ.hi (π / 2 - β) (cone q)) + σ.mass (σ.lo (-(π / 2)) A))) (cone q) (cone (y M)) := by
  have := l.1; have := l.2; have := pi_gt_three
  obtain ⟨U, b, i, w, -, ti, _, tb⟩ := exists_image (θ := -(π / 2)) tri m'.mono g
  obtain ⟨a, w'⟩ := ti.lift j (epi _ (σ.above_hi ..) (by simp [reassoc_of% hp, tri.zero_assoc]) (by simp [reassoc_of% hq, tri.zero_assoc]))
  have perp := m.perp ((σ.above_hi (-(π / 2)) A).shift (θ := π / 2) (-1))
  replace hp : p ≫ a = x M ≫ b := ti.cancel_left perp (by simp [w, w', hp])
  replace hq : q ≫ a = y M ≫ b := ti.cancel_left perp (by simp [w, w', hq])
  have aJ : σ.above (-(π / 2)) (cone a) := ((ext_comp w').iso₃ ti.coneIso).above₁ mono (σ.above_hi ..)
  have bJ : σ.below (-(π / 2) + β / 4) (cone a) := σ.below_iff.2 fun T k f => by
    have z {z p} (c : IsCentral up z) (e : p ≫ a = z M ≫ b) : z _ ≫ up.map (b ≫ toCone a ≫ f) = 0 := by
      rw [← c.map, ← up.map_comp, ← reassoc_of% e, (tri_cone a).zero_assoc]; simp
    have z : b ≫ toCone a ≫ f = 0 := up.map_injective <| (h.tri M).cancel_right ((m.shift (θ := -(π / 2)) 1).perp (t k)) (by
      apply biprod.hom_ext'
      · rw [biprod.inl_desc_assoc, z h.right hq]; simp
      · rw [biprod.inr_desc_assoc, Preadditive.neg_comp, z h.left hp]; simp)
    replace z : toCone a ≫ f = 0 := by
      obtain ⟨s, e⟩ := tb.desc _ z
      rw [← e, (σ.below_lo (-(π / 2)) A).perp k (by linarith) s, comp_zero]
    have s : σ.below (π / 2) S := isZero_hi.1 <| Perp.isZero fun s => (σ.above_hi ..).hom_ext <|
      (epi _ (σ.above_hi ..).mono (m.perp (σ.above_hi ..) le_rfl _) (m.perp (σ.above_hi ..) le_rfl _)).trans comp_zero.symm
    exact (tri_cone a).cancel_right ((s.shift (θ := -(π / 2)) 1).perp k) (by simpa)
  refine ⟨_, _, _, ext_comp hq, (ext_comp rfl).iso₃ tb.coneIso, ?_⟩
  let τ := σ.rotate β
  have same : τ.mass = σ.mass := σ.mass_rotate
  have top (V : D) : τ.rk 0 (V⟦(1 : ℤ)⟧) ≤ σ.mass (σ.hi (π / 2 - β) V) := by
    rw [← same, ← τ.mass_shift _ 1]
    linarith [τ.rk_le₂ ((σ.isExt (π / 2 - β) V).shift 1) 0, τ.rk_le_mass 0 ((σ.hi (π / 2 - β) V)⟦(1 : ℤ)⟧),
      τ.rk_of_below (θ := 0) (a := -(π / 2)) ((σ.below_lo (π / 2 - β) V).shift (θ := -(π / 2) - β) 1)]
  have k : τ.Between (-(π / 2) + β) (π / 2 - β) (cone a) := ⟨aJ.mono, bJ.mono⟩
  have p₁ := σ.mass_nonneg (σ.hi (π / 2 - β) (cone p))
  have p₂ := σ.mass_nonneg (σ.hi (π / 2 - β) (cone q))
  have := h.rk_le (σ := τ) (r := σ.mass (σ.hi (π / 2 - β) (cone p)) + σ.mass (σ.hi (π / 2 - β) (cone q)) + σ.mass (σ.lo (-(π / 2)) A))
    (fun _ _ k => (t k).mono) l.1.le k.1 ((h.left.rank_sq tb hp).mono (by rw [same]; linarith [top (cone p)]))
    ((h.right.rank_sq tb hq).mono (by rw [same]; linarith [top (cone q)]))
  have b := mul_mass_le_rank (Ioc_subset_Icc_self l) k
  rw [← rk_heart k.mono, same] at b
  rw [div_mul_eq_mul_div, le_div_iff₀ l.1]
  linarith [mul_le_mul_of_nonneg_right l.2 (σ.mass_nonneg (σ.lo (-(π / 2)) A))]

end FormsAsCovers.Shear
