import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.ConvexTwistAngles

noncomputable section
namespace FormsAsCovers.Tests
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp nine)
open Real Finset

section
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {D' : Type*} [Category D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']

inductive Pieces (μ : D → ℝ) (Q : D → Prop) : ℝ → D → Prop
  | zero {c M} : IsZero M → 0 ≤ c → Pieces μ Q c M
  | of {c M} : Q M → μ M ≤ c → Pieces μ Q c M
  | ext {a b c A B C} : IsExt A B C → Pieces μ Q a A → Pieces μ Q c C → a + c ≤ b → Pieces μ Q b B

variable {μ ν : D → ℝ} {Q Q' : D → Prop} {c c' k : ℝ} {M N : D}

theorem Pieces.mono (h : Pieces μ Q c M) (l : c ≤ c') (e : M ≅ N := by exact .refl _) : Pieces μ Q c' N :=
  .ext ((IsExt.id_zero M (isZero_zero D)).iso₂ e) h (.zero (isZero_zero D) le_rfl) (by simpa)

theorem Pieces.map (h : Pieces μ Q c M) (F : D ⥤ D') [F.CommShift ℤ] [F.IsTriangulated] {ν Q'} (p : 0 ≤ k) (q : ∀ N, Q N → Pieces ν Q' (k * μ N) (F.obj N)) :
    Pieces ν Q' (k * c) (F.obj M) := by
  induction h with
  | zero z l => exact .zero (F.map_isZero z) (by positivity)
  | of m l => exact (q _ m).mono (by gcongr)
  | ext t _ _ l a c => exact .ext (t.map F) a c (by nlinarith)

theorem Pieces.bind (h : Pieces μ Q c M) (p : 0 ≤ k) (q : ∀ N, Q N → Pieces ν Q' (k * μ N) N) : Pieces ν Q' (k * c) M := h.map (𝟭 D) p q

theorem Pieces.imp (h : Pieces μ Q c M) (q : ∀ N, Q N → Q' N) : Pieces μ Q' c M := one_mul c ▸ h.bind zero_le_one fun N n => .of (q N n) (by simp)

end

namespace Mods
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {X Y W V : 𝔸.Mod R} {σ : Stability (𝔸.Mod R)} {θ a b : ℝ} {K y z : Form 𝒜} {Z : Set (Form 𝒜)}

theorem kills_sub {i : X ⟶ Y} {p : Y ⟶ W} (t : IsTri i p) (x : σ.below b X) (w : σ.above a ((tw y.g).obj W)) (h : Kills y i.hom)
    (e : b ≤ a + π := by angles) : Kills y (𝟙 X.obj) :=
  kills_id.2 <| congrArg (·.hom) <| (t.map (tw y.g)).cancel_left (x.perp (w.shift (θ := b) (-1)))
    (u := ObjectProperty.homMk (X.obj.times y.cen y.g)) (v := 0) (ObjectProperty.hom_ext _ (((comp_times _).symm.trans h).trans zero_comp.symm))

theorem kills_quot {i : X ⟶ Y} {p : Y ⟶ W} (t : IsTri i p) (x : σ.below b X) (w : σ.above a ((tw y.g).obj V)) {u : W.obj ⟶ V.obj} (h : Kills y (p.hom ≫ u))
    (e : b ≤ a + π := by angles) : Kills y u :=
  congrArg InducedCategory.Hom.hom <| t.cancel_right ((x.shift (θ := a) 1).perp w) (u := ObjectProperty.homMk (u ≫ V.obj.times y.cen y.g)) (v := 0)
    (ObjectProperty.hom_ext _ (((Category.assoc ..).symm.trans h).trans comp_zero.symm))

def Slight (σ : Stability (𝔸.Mod R)) (K : Form 𝒜) (g : G) : Prop := ∀ ⦃θ⦄ ⦃X : 𝔸.Mod R⦄, Avoids K X.obj → σ.above θ X → σ.above (θ - π / 8) ((tw g).obj X)

theorem slight_nsmul (n : ℕ) : Slight σ K (n • K.g) := fun _ _ h a => (a.of_iso (h.pow n).iso).mono

def Within (K : Form 𝒜) (Z : Set (Form 𝒜)) (X : 𝔸.Mod R) : Prop := Avoids K X.obj ∧ ∀ z ∈ Z, Kills z (𝟙 X.obj)

structure Respects (σ : Stability (𝔸.Mod R)) (K : Form 𝒜) (Z : Set (Form 𝒜)) : Prop where
  avoids {θ : ℝ} {X Y W : 𝔸.Mod R} : σ.Cuts θ X Y W → Avoids K Y.obj → Avoids K X.obj ∧ Avoids K W.obj
  slight : ∀ z ∈ Z, Slight σ K z.g

namespace Respects
variable (h : Respects σ K Z)
include h

theorem kills (c : σ.Cuts θ X Y W) (s : Slight σ K y.g) (v : Avoids K Y.obj) (k : Kills y (𝟙 Y.obj)) : Kills y (𝟙 X.obj) ∧ Kills y (𝟙 W.obj) :=
  let ⟨_, _, t⟩ := c.isExt
  have w := s (h.avoids c v).2 c.above
  ⟨kills_sub t c.below w k.tgt, kills_quot t c.below w k.src⟩

theorem within (c : σ.Cuts θ X Y W) (k : Within K Z Y) : Within K Z X ∧ Within K Z W :=
  have q z m := h.kills c (h.slight z m) k.1 (k.2 z m)
  ⟨⟨(h.avoids c k.1).1, fun z m => (q z m).1⟩, (h.avoids c k.1).2, fun z m => (q z m).2⟩

theorem step (q : Within K Z X) (b : σ.Between θ (θ + π / 4) X) (a : σ.above θ ((tw y.g).obj X)) (sy : Slight σ K y.g) (sz : Slight σ K z.g)
    (k : Kills (y * z) (𝟙 X.obj)) : ∃ L I, IsExt L X I ∧ (Within K Z L ∧ Kills y (𝟙 L.obj) ∧ σ.Between θ (θ + π / 2) L) ∧ Within K Z I ∧
      Kills z (𝟙 I.obj) ∧ σ.Between θ (θ + π / 4) I ∧ ∀ e, Slight σ K e → σ.above θ ((tw (y.g + e)).obj X) → σ.above θ ((tw e).obj I) := by
  let f : X ⟶ (tw y.g).obj X := ObjectProperty.homMk (X.obj.times y.cen y.g)
  obtain ⟨I, p, i, e, m, ti, _, tp⟩ := Slicing.exists_image (θ := θ - π / 2) (tri_cone f) b.below.mono a.mono
  obtain ⟨j, tk⟩ := tp.inv
  have lo := (σ.below_lo (θ - π / 2) (cone f)).shift (θ := θ + π / 2) (-1)
  have hi := σ.above_hi (θ - π / 2) (cone f)
  have T := (avoidsClass (𝔸 := 𝔸) (R := R) K).fin
  obtain ⟨vl, vh⟩ := h.avoids (σ.cuts (θ - π / 2) (cone f)) (T.ext₃ (ext_cone f) q.1 (q.1.twist _))
  have vi := T.ext₂ tp.isExt q.1 vl
  have ai : σ.above θ I := ti.isExt.above₁ a hi
  have bi : σ.below (θ + π / 4) I := tp.isExt.below₂ b.below (σ.below_lo ..).mono
  replace e : p.hom ≫ i.hom = X.obj.times y.cen y.g := congr(($e).hom)
  rw [kills_mul, Category.id_comp, ← e] at k
  refine ⟨_, I, tk.isExt, ⟨⟨T.shift _ vl, fun w m => kills_sub tk lo (h.slight w m vi ai) (q.2 w m).tgt⟩, kills_sub tk lo (sy vi ai) ?_,
    tk.isExt.above₁ b.above ai, lo⟩, ⟨vi, fun w m => kills_quot tk lo (h.slight w m vi ai) (q.2 w m).src⟩,
    kills_sub ti bi (sz vh hi) (kills_quot (V := (tw y.g).obj X) tk lo (sz (q.1.twist _) a) k), ⟨ai, bi⟩,
    fun e s a => (ti.isExt.map (tw e)).above₁ (a.of_iso (twAdd X rfl).symm) (s vh hi)⟩
  rw [Kills, ← e, (FinPart.isTri_iff.1 tk).zero_assoc, zero_comp]

omit h in
theorem prod_g {y : ℕ → Form 𝒜} {d : ℕ → G} (e : ∀ i, (y i).g = d (i + 1) - d i) (k : ℕ) : (∏ i ∈ range k, y i).g = d k - d 0 := by
  induction k with
  | zero => exact (sub_self _).symm
  | succ k ih => simp [prod_range_succ, ih, e]

variable {y : ℕ → Form 𝒜} {d : ℕ → G} {k : ℕ} (e : ∀ i, (y i).g = d (i + 1) - d i) (s : ∀ i j, i ≤ j → j ≤ k → Slight σ K (d j - d i))

include e s in
theorem thin (q : Within K Z X) (b : σ.Between θ (θ + π / 4) X) (a : ∀ j ≤ k, σ.above θ ((tw (d j - d 0)).obj X)) (n : Kills (∏ i ∈ range k, y i) (𝟙 X.obj)) :
    Pieces σ.mass (fun N => Within K Z N ∧ ∃ i < k, Kills (y i) (𝟙 N.obj)) (2 * σ.proj (θ + π / 4) X) X := by
  have le {L} (b : σ.Between θ (θ + π / 2) L) : σ.mass L ≤ 2 * σ.proj (θ + π / 4) L := by
    have := σ.mass_mul_cos_le' (θ := θ + π / 4) (w := π / 3) ⟨b.above.mono, b.below.mono⟩ (by angles) (by angles)
    rw [cos_pi_div_three] at this; linarith
  induction k generalizing X y d with
  | zero => exact .zero (FinPart.isZero_iff.2 ((avoids_one _).isZero (nil_of_kills n))) ((σ.mass_nonneg X).trans (le ⟨b.above, b.below.mono⟩))
  | succ k ih =>
    rw [prod_range_succ', mul_comm] at n
    obtain ⟨L, I, t, ⟨ql, kl, bl⟩, qi, ki, bi, ai⟩ := h.step q b (e 0 ▸ a 1 (by simp)) (e 0 ▸ s 0 1 (by simp) (by simp))
      (prod_g (d := fun i => d (i + 1)) (fun i => e (i + 1)) k ▸ s 1 (k + 1) (by simp) le_rfl) n
    have := ih (d := fun i => d (i + 1)) (fun i => e (i + 1)) (fun i j _ _ => s _ _ (by omega) (by omega)) qi bi
      (fun j _ => ai _ (s _ _ (by omega) (by omega)) (by rw [e, sub_add_sub_cancel']; exact a _ (by omega))) ki
    exact .ext t (.of ⟨ql, 0, k.succ_pos, kl⟩ (le bl)) (this.imp fun N ⟨q, i, _, n⟩ => ⟨q, i + 1, by omega, n⟩) (by linarith [σ.proj_additive (θ + π / 4) t])

include e s in
theorem cut (X : 𝔸.Mod R) : Within K Z X → Kills (∏ i ∈ range k, y i) (𝟙 X.obj) →
    Pieces σ.mass (fun N => Within K Z N ∧ ∃ i < k, Kills (y i) (𝟙 N.obj)) (2 * σ.mass X) X := by
  induction X using σ.thin_induction (w := π / 8) (by positivity) with
  | thin θ X b =>
    exact fun q n => (h.thin e s (θ := θ - π / 8) q ⟨b.above.mono, b.below.mono⟩ (fun j l => s 0 j j.zero_le l q.1 b.above) n).mono
      (by grw [σ.proj_le, σ.norm_Z_le])
  | cut θ X Y W c a b =>
    intro q n
    have n := h.kills c (prod_g e k ▸ s 0 k k.zero_le le_rfl) q.1 n
    exact .ext c.isExt (a (h.within c q).1 n.1) (b (h.within c q).2 n.2) (by linarith [σ.mass_cuts c])

theorem layers (l : List (Form 𝒜)) (n : ∀ z ∈ l, z.g = K.g ∧ ∃ b : ℕ, z ^ b ∈ Z) (q : Within K Z X) :
    Pieces σ.mass (Within K (Z ∪ {z | z ∈ l})) (2 ^ l.length * σ.mass X) X := by
  induction l with
  | nil => exact .of (by simpa) (by simp)
  | cons z l ih =>
    obtain ⟨⟨e, b, m⟩, n⟩ := List.forall_mem_cons.1 n
    have h' : Respects σ K (Z ∪ {z | z ∈ l}) := ⟨h.avoids, fun z m => m.elim (h.slight z) fun m => by simpa [(n z m).1] using slight_nsmul (σ := σ) (K := K) 1⟩
    rw [List.length_cons, pow_succ', mul_assoc]
    refine (ih n).bind zero_le_two fun N q => (h'.cut (y := fun _ => z) (d := (· • K.g)) (k := b) (fun i => by rw [e]; module)
      (fun i j l _ => by simpa [sub_nsmul _ l, sub_eq_add_neg] using slight_nsmul (σ := σ) (K := K) (j - i)) N q (by simpa using q.2 _ (.inl m))).imp ?_
    rintro N ⟨q, -, -, k⟩
    exact ⟨q.1, by have := q.2; grind⟩

end Respects
end Mods
end FormsAsCovers.Tests
