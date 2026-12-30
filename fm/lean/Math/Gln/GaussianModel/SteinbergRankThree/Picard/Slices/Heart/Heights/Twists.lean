import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Heights.Slopes
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Heights.PositiveAffineFunctions
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Koszul.Basic

namespace SteinbergRankThree.Picard.Slices.Heights
open GaussianFoundations Lin.Map

variable {ι S : Type} [DecidableEq ι] [CommRing S] {D a b e : ι → ℕ} {R : Pencils ι S} {E : Graded R.sec D} (h : Heights R E)
  {F G : (ι → ℕ) → E.L.Sub Unit} {A B X : E.L.Sub Unit} {c c' r r' t ε : ℝ} {k : ι}

theorem submodular (l : a ≤ D) : Submodular (h.ht a) (E.top a) := by
  refine ⟨h.lsc a, fun {X Y} x y => ?_⟩
  convert h.fibre (add_zero a) l R.one_mem x y using 3
  · ext v; simpa using fun m => by rw [E.act_one l (x m)]
  · exact congrArg (· ⊔ Y) (times_one l x).symm

theorem gentle_image {s} (p : a + e = b) (l : b ≤ D) (m : s ∈ R.sec e) (g : Gentle (h.ht a) (E.top a) c A B) :
    Gentle (h.ht b) (E.top b) c ((E.act a b s).image A) ((E.act a b s).image B) := by
  have o : R.Hom a b s := ⟨e, p, m⟩
  refine ⟨o.times_le l g.left, o.times_le l g.right, fun {Y} u y => ?_⟩
  have w := sup_le g.left g.right
  have f := h.fibre p l m w y
  have i := le_inf (le_sup_right (a := A)) (image_le_iff.1 u)
  have k := (g.mono le_rfl le_rfl g.right (A' := A ⊔ B) (by simp)).of_le i inf_le_left
  have j : (E.act a b s).image (A ⊔ B) ⊔ Y = (E.act a b s).image A ⊔ Y := by rw [image_sup, sup_assoc, sup_eq_right.2 u]
  have x := (E.act a b s).rk_exact ((A ⊔ B) ⊓ (E.act a b s).preimage Y)
  have z := rk_sup_add_inf ((E.act a b s).image (A ⊔ B)) Y
  rw [image_inf_preimage, inf_assoc, inf_eq_right.2 (preimage_mono (E.act a b s) (bot_le (a := Y)))] at x
  rw [j] at f z; rw [exc]
  linear_combination f + k + c * (x - (E.act a b s).rk_exact (A ⊔ B) - z)

structure Twists (F : (ι → ℕ) → E.L.Sub Unit) (r : ℝ) : Prop where
  narrow {a : _} : a ≤ D → Narrow (h.ht a) (E.top a) (F a) r
  gen {a : _} {k : _} : a + Pi.single k 1 ≤ D → R.gen E a (a + Pi.single k 1) k (F a) = F (a + Pi.single k 1)
  sat {a : _} {k : _} : a + Pi.single k 1 ≤ D → R.sat E a (a + Pi.single k 1) k (F (a + Pi.single k 1)) = F a
  affine {a : _} {k : _} : a + Pi.single k 1 + Pi.single k 1 ≤ D → h.ht a (F a) + h.ht (a + Pi.single k 1 + Pi.single k 1) (F (a + Pi.single k 1 + Pi.single k 1)) =
    2 * h.ht (a + Pi.single k 1) (F (a + Pi.single k 1))

theorem exists_twists (l : a ≤ D) (n : Narrow (h.ht a) (E.top a) X r) (r') (p : r ∈ Set.Icc 0 (1 / 4) ∧ r + 1 / 10 ≤ r' := by norm_num) :
    ∃ F, h.Twists F r' ∧ F a = X :=
  have ⟨F, e, n, s⟩ := h.twists l p.1 n
  ⟨F, ⟨fun l => (n _ l).weaken p.2, fun l => (s _ _ _ rfl l).1, fun l => (s _ _ _ rfl l).2.1, fun l => (s _ _ _ rfl (le_self_add.trans l)).2.2 _ l rfl⟩, e⟩

namespace Twists
variable {h} (f : h.Twists F r) (g : h.Twists G r')
include f

theorem mem_iff {y} (l : a + Pi.single k 1 ≤ D) : y ∈ F a ↔ y ∈ E.top a ∧ ∀ c, E.act a (a + Pi.single k 1) (R.x k c) y ∈ F (a + Pi.single k 1) := by
  rw [← f.sat l]; simp [Pencils.sat, Fin.forall_fin_two]

theorem rk_affine (l : a + Pi.single k 1 + Pi.single k 1 ≤ D) :
    rk (F a) + rk (F (a + Pi.single k 1 + Pi.single k 1)) = 2 * rk (F (a + Pi.single k 1)) := by
  have l' : a + 2 • Pi.single k 1 ≤ D := by rwa [two_smul, ← add_assoc]
  have mem {y} := f.mem_iff (y := y) (le_self_add.trans l)
  have top := (f.narrow (le_self_add.trans l)).le
  let x i := E.act a (a + Pi.single k 1) (R.x k i)
  let y i := E.act (a + Pi.single k 1) (a + Pi.single k 1 + Pi.single k 1) (R.x k i)
  let P := (F (a + Pi.single k 1)).prod (F (a + Pi.single k 1))
  have p : F a ⊓ ((x 1).pair (-x 0)).ker = ⊥ := le_bot_iff.1 fun v m => by
    have z : x 1 v = 0 ∧ x 0 v = 0 := by simpa [funext_iff] using m.2
    exact h.bot_eq a ▸ (h.regular k).mem_bot rfl l' (mem.1 m.1).1 (by simpa [h.bot_eq, Fin.forall_fin_two] using z.symm)
  have q : ((x 1).pair (-x 0)).image (F a) = P ⊓ ((y 0).copair (y 1)).ker := by
    refine le_antisymm (image_le_iff.2 fun v m => ?_) fun v m => ?_
    · obtain ⟨t, m⟩ := mem.1 m
      refine mem_preimage.2 (Lin.Sub.mem_inf.2 ⟨by simpa [P] using ⟨m 1, m 0⟩, mem_preimage.2 ?_⟩)
      have : y 0 (x 1 v) + y 1 (-x 0 v) = 0 := by rw [map_neg, add_neg_eq_zero]; exact Graded.act_comm rfl rfl rfl l (R.x_mem ..) (R.x_mem ..) t
      rw [Lin.Sub.mem_bot, copair_apply, pair_apply]; exact this
    · obtain ⟨⟨i, j⟩, z⟩ : (_ ∧ _) ∧ _ := by simpa [P] using m
      rw [add_eq_zero_iff_eq_neg] at z
      obtain ⟨u, t, e⟩ := (h.regular k).exists_div (y := ![-fun i => v (.inr i), fun i => v (.inl i)]) rfl rfl l'
        (Fin.forall_fin_two.2 ⟨neg_mem (top j), top i⟩) (by simp only [y] at z; simp [Fin.forall_fin_two, z])
      simp only [h.bot_eq, Lin.Sub.mem_bot, sub_eq_zero] at e
      exact mem_image.2 ⟨u, mem.2 ⟨t, by simp [← e, Fin.forall_fin_two, i, j]⟩, by simp [x, ← e, funext_iff]⟩
  have s : ((y 0).copair (y 1)).image P = F (a + Pi.single k 1 + Pi.single k 1) := by
    rw [← f.gen l, Pencils.gen, Lin.Sub.sup_eq_map]; simp [copair, P, y]
  have u := ((x 1).pair (-x 0)).rk_exact (F a)
  have v := ((y 0).copair (y 1)).rk_exact P
  rw [p, q, rk_bot] at u; rw [s, rk_prod] at v; linarith

variable [Fintype ι]

theorem dist_le (A : E.Sub) (p : ∀ a b k, a + Pi.single k 1 = b → b ≤ D → exc (A.obj b) (R.gen E a b k (A.obj a)) ≤ ε) (l : a ≤ D) :
    dist (F a) (A.obj a) + ε ≤ 2 ^ (∑ k, a k) * (dist (F 0) (A.obj 0) + ε) := by
  refine degree_induction (P := fun a => dist (F a) (A.obj a) + ε ≤ 2 ^ (∑ k, a k) * (dist (F 0) (A.obj 0) + ε)) zero_le (by simp) fun b k _ q i => ?_
  replace q := q.trans l
  have u : R.gen E b (b + Pi.single k 1) k (A.obj b) ≤ A.obj (b + Pi.single k 1) := by
    apply sup_le <;> exact image_le_iff.2 fun _ m => mem_preimage.2 (A.act_mem rfl q (R.x_mem ..) m)
  have v : dist (F (b + Pi.single k 1)) (R.gen E b (b + Pi.single k 1) k (A.obj b)) ≤ 2 * dist (F b) (A.obj b) := by
    grw [← f.gen q, Pencils.gen, Pencils.gen, dist_sup_sup, dist_image_le, dist_image_le, two_mul]
  grw [dist_triangle _ (R.gen E b (b + Pi.single k 1) k (A.obj b)), v, dist_of_le u, ← excess_of_ge₂ u, p _ _ _ rfl q]
  simp only [Pi.add_apply, Finset.sum_add_distrib, Fintype.sum_pi_single', pow_succ]; linarith

include g

theorem le (p : a ≤ D) (q : b ≤ D) (l : F a ≤ G a) : F b ≤ G b := by
  suffices ∀ a ≤ D, F a ≤ G a ↔ F 0 ≤ G 0 by rwa [this b q, ← this a p]
  refine fun a p => degree_induction (P := fun a => F a ≤ G a ↔ F 0 ≤ G 0) zero_le .rfl fun b k _ q => .trans ⟨fun l => ?_, fun l => ?_⟩
  · rw [← f.sat (q.trans p), ← g.sat (q.trans p)]; unfold Pencils.sat; gcongr
  · rw [← f.gen (q.trans p), ← g.gen (q.trans p)]; unfold Pencils.gen; gcongr

end Twists

variable [Fintype ι]

theorem twists_bot : ∃ F, h.Twists F 0.17 ∧ ∀ a ≤ D, F a = ⊥ := by
  obtain ⟨F, f, e⟩ := h.exists_twists zero_le (h.narrow_bot zero_le) 0.17
  exact ⟨F, f, fun a p => degree_induction (P := (F · = ⊥)) zero_le e fun b k _ q i => by simp [← f.gen (q.trans p), i, Pencils.gen]⟩

variable {h} in
theorem Twists.gentle [Complete E.L] (f : h.Twists F 0.17) (g : h.Twists G 0.17) (p : a ≤ D) (q : b ≤ D) (l : F a ≤ G a)
    (low : Gentle (h.ht a) (E.top a) c (G a) (F a)) (u : ∀ ρ, IsNonnegMultiaffineOn D ρ → ρ a ≤ t * ρ b) (v : ∀ ρ, IsNonnegMultiaffineOn D ρ → ρ b ≤ t * ρ a) (t0 : 0 ≤ t) (c0 : 0 ≤ c)
    (lt : t * c * t < c') (c1 : c' ≤ 1 + 0.17) (c2 : 1 - 0.17 ≤ c') : Gentle (h.ht b) (E.top b) c' (G b) (F b) := by
  obtain ⟨X, m, k, s⟩ := (h.submodular q).exists_cut (f.le g p q l) (g.narrow q).le c'
  obtain ⟨K, o, rfl⟩ := h.exists_twists q ((h.submodular q).narrow (f.narrow q) (g.narrow q) m k s c1 c2) 1
  have le {a} (p : a ≤ D) := o.le g q p m.2
  replace u := u (fun a => rk (G a) - rk (K a)) ⟨fun p => sub_nonneg.2 (rk_mono (le p)), fun p => by linarith [g.rk_affine p, o.rk_affine p]⟩
  replace v := v (fun a => h.ht a (G a) - h.ht a (K a))
    ⟨fun p => sub_nonneg.2 (h.mono _ (o.narrow p).le (g.narrow p).le (le p)), fun p => by linarith [g.affine p, o.affine p]⟩
  have : (c' - t * c * t) * (rk (G b) - rk (K b)) ≤ 0 := by
    linear_combination s m.2 le_rfl + v + t * low.of_le (f.le o q p m.1) (le p) + t * c * u
  exact eq_of_le_of_rk_le m.2 (by nlinarith only [this, lt]) ▸ k

end SteinbergRankThree.Picard.Slices.Heights
