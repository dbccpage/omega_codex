import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.NearlyRegularModules
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.Main
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Heights.Main
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.StabilityConditions.Main

noncomputable section

namespace SteinbergRankThree.Picard.Slices
open GaussianFoundations CategoryTheory Finset

variable {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S] {R : Pencils ι S} {a b c d m v D : ι → ℕ} {K C ε : ℝ} {M : ℝ → ℝ → ℝ}

theorem Fits.sizes (f : Fits b v D) (k) : 1000 * D k ≤ v k ∧ 1000 * v k ≤ b k := by
  have h {x y : ι → ℕ} (p : 0 < y k) (l : 1000 * ∑ k, (x k / y k : ℝ) ≤ 1) : 1000 * x k ≤ y k := by
    grw [← single_le_sum (fun _ _ => by positivity) (mem_univ k), ← mul_div_assoc, div_le_one (by simpa)] at l
    exact mod_cast l
  exact ⟨h (f.pos k).1 f.short, h (f.pos k).2 f.narrow⟩

def place (b m D a : ι → ℕ) (k : ι) : ℕ := b k - m k + min (a k) (m k + D k + 1)

theorem place_add (e : a + d = c) (l : c ≤ m + D + 1) : place b m D a + d = place b m D c := funext fun k => by
  have := l k; simp [place, ← e] at this ⊢; omega

section

variable (f : Fits b v D) (l : 100 • m + 100 ≤ D)
include f l

theorem place_mem (a k) : b k + 2 ≤ 2 * place b m D a k ∧ place b m D a k + 2 ≤ 2 * b k := by
  have := f.sizes k; have := l k; simp [place] at this ⊢; omega

theorem place_le (a) : 1 ≤ place b m D a ∧ place b m D a + 1 ≤ 3 • b ∧ place b m D a + 2 ≤ 3 • b := by
  split_ands <;> intro k <;> have := place_mem f l a k <;> simp <;> omega

theorem place_eq (h : a ≤ D) : place b m D (m + a) = b + a := funext fun k => by
  have := f.sizes k; have x : a k ≤ D k := h k; have := l k; simp [place] at this ⊢; omega

variable {E : Graded R.sec (3 • b)} (𝒞 : Complexes R E C) {σ : Angles (Cls 𝒞.T)} (w : 𝒞.lines.IsWide (v ·) σ) (τ : Twice σ K M)

abbrev Complexes.twists : Twists R (m + D) K M where
  T := 𝒞.T
  σ := σ
  cuts := w.cuts
  τ := τ
  t k := 21 / 2 / v k
  t_mem k := by
    have := f.sizes k; have x := l k
    have : (1000 : ℝ) ≤ v k := by norm_cast; simp at x; omega
    exact ⟨by positivity, by grw [← this]; norm_num⟩
  t_sum := by
    grw [sum_le_sum (g := fun k => 11 * (D k / v k : ℝ)) fun k _ => ?_, ← mul_sum]
    · linarith [f.short]
    · have x := l k; simp at x; rify at x
      simp only [← mul_div_assoc]; gcongr ?_ / _; simp; linarith [(m k).cast_nonneg (α := ℝ)]
  turn {k s} e := w.turn <| by
    have : (0 : ℝ) < v k := mod_cast (f.pos k).1
    rcases e with rfl | rfl <;> rw [sum_eq_single k (by simp +contextual) (by simp)] <;> simp <;> field_simp <;> norm_num
  affine := 𝒞.lines.affine σ
  X a := 𝒞.X (place b m D a)
  P := (τ.ρ.nonempty_picture <| ((Set.finite_Iic (3 • b)).image 𝒞.X).subset <|
    Set.range_subset_iff.2 fun a => ⟨_, le_self_add.trans (place_le f l a).2.1, rfl⟩).some
  tail a := by simpa using (𝒞.isModule.near w f (place_mem f l a) 0 (by simp)).1
  Z_eq {a c k} e h := by
    have x := (𝒞.isModule.near w f (place_mem f l a) (step k) fun _ => by simp [Pi.single_apply]; grind).2
    have y := (𝒞.isModule.near w f (place_mem f l c) 0 (by simp)).2
    rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at x y
    rw [zero_vadd] at y
    rw [x, y, ← place_add e h]; congr 2; ext; simp [Pi.single_apply, add_comm]
  act _ _ := 𝒞.act _ _
  act_one a := 𝒞.act_one (place_le f l a).2.1
  act_add e h := 𝒞.act_add (place_add e h) (place_le f l _).2.1
  act_mul e e' h := 𝒞.act_mul (place_add e (le_self_add.trans (e'.trans_le h))) (place_add e' h) (place_le f l _).2.1
  exact {_ c k} e h := ⟨c + Pi.single k 1, 𝒞.exact (place_add e (h.trans le_self_add))
    (place_add rfl (add_le_add h fun i => by simp only [Pi.single_apply, Pi.one_apply]; grind)) (place_le f l _).2.1⟩
  prev g e h := 𝒞.prev g (place_add e h) (place_le f l _).2.2
  next g e h := 𝒞.next g (place_le f l _).1 (place_add e h) (place_le f l _).2.1

def Complexes.image (A : E.Sub) : (𝒞.twists f l w τ).graded.Sub :=
  let P := (𝒞.twists f l w τ).P
  { obj a := P.im a (𝒞.incl A _)
    bot_le _ := bot_le
    le_top _ := P.im_le_top _
    act_mem e h s x := (𝒞.incl_act (A := A) le_rfl (place_add e (h.trans le_self_add)) (place_le f l _).2.1 s).elim fun g e =>
      P.im_le g e.symm ((P.im_comp ..).ge (Lin.Map.mem_image.2 ⟨_, x, rfl⟩)) }

theorem Complexes.image_mono {A B : E.Sub} (h : B.obj ≤ A.obj) : (𝒞.image f l w τ B).obj ≤ (𝒞.image f l w τ A).obj := fun a =>
  have k := (place_le f l a).2.1
  (𝒞.incl_act h (add_zero _) k R.one_mem).elim fun g e => Picture.im_le _ g (by simpa [𝒞.act_one k] using e.symm)

theorem Complexes.image_near {A : E.Sub} {r} (x : 𝒞.lines.IsModule (3 • b) (fun a => cls (𝒞.sub A a)) A.graded.rank ε)
    (y : 𝒞.lines.IsModule (3 • b) (fun a => cone (𝒞.incl A a)) r ε) :
    letI W := 𝒞.twists f l w τ; letI F := (𝒞.image f l w τ A).obj
    letI η := W.P.unit * ((12 * (M (1 / 300) (1 + 1 / 200) + M (-(1 / 300)) (1 - 1 / 200)) + 54 * K + 2) * (Lines.growth b v * ε))
    (∀ a, Narrow (W.P.ht a) (W.P.top a) (F a) (1 / 200) η) ∧ (∀ a, |rk (F a) - W.P.unit * charge A v (place b m D a)| ≤ η) ∧
      ∀ a c k, a + Pi.single k 1 = c → c ≤ m + D → exc (F c) (W.gen a c k (F a)) ≤ η := by
  let W := 𝒞.twists f l w τ
  have u := W.P.unit_pos; have k0 := τ.K_nonneg
  have m0 := add_nonneg (τ.M_nonneg (1 / 300) (1 + 1 / 200)) (τ.M_nonneg (-(1 / 300)) (1 - 1 / 200))
  have p (a) := x.near w f (place_mem f l a); have q (a) := y.near w f (place_mem f l a)
  generalize Lines.growth b v * ε = η at *
  have e0 : 0 ≤ η := (norm_nonneg _).trans (p 0 0 (by simp)).2
  have main (a) (s : ι → ℤ) (o : ∀ k, |s k| ≤ 1) {B c} (g : B ⟶ W.X c) (e : cls B = s +ᵥ cls (𝒞.sub A (place b m D a))) (e' : cone g = s +ᵥ cone (𝒞.incl A (place b m D a))) :
      σ.loss (1 / 300) g ≤ 12 * η ∧
        |rk (W.P.im c g) - W.P.unit * (σ.Z ((s + fun k => (place b m D a k : ℤ)) +ᵥ cls (𝒞.sub A 0))).re| ≤ W.P.unit * ((24 * K + 1) * η) := by
    obtain ⟨p, z⟩ := p a s o; replace q := (q a s o).1
    rw [← e] at p z; rw [← e'] at q
    have loss : σ.loss (1 / 300) g ≤ 12 * η := by
      unfold Angles.tail at p q; unfold Angles.loss; linarith [σ.below_nonneg (-(1 / 300)) (cls B), σ.above_nonneg (1 / 300) (cone g)]
    refine ⟨loss, (abs_sub_le _ (W.P.unit * (σ.Z (cls B)).re) _).trans ?_⟩
    grw [(W.P.abs_rk_sub_le (W.below_le c) (β := 1 / 300) (by norm_num) g).1, ← mul_sub, abs_mul, ← Complex.sub_re, Complex.abs_re_le_norm, abs_of_pos u, z]
    linear_combination W.P.unit * 2 * K * loss
  have base (a) := main a 0 (by simp) (c := a) (𝒞.incl A _) (zero_vadd ..).symm (zero_vadd ..).symm
  have pos := And.intro (mul_nonneg (mul_nonneg u.le m0) e0) (And.intro (mul_nonneg (mul_nonneg u.le k0) e0) (mul_nonneg u.le e0))
  refine ⟨fun a => W.P.narrow_im (β := 1 / 300) (by norm_num) (by norm_num) _ ?_, fun a => ?_, fun a c k e h => ?_⟩
  · grw [show W.σ.loss (1 / 300) _ ≤ _ from (base a).1]; linarith
  · have := (base a).2
    rw [zero_add, w.Z_vadd] at this; simp only [x.Z_eq] at this
    exact this.trans (by linarith)
  · have o (j) : |step k j| ≤ 1 := by simp [Pi.single_apply]; grind
    obtain ⟨B, g, s, t, d⟩ := W.exists_next e (h.trans le_self_add) (𝒞.incl A _)
    have i := (abs_le.1 (main a _ o g s t).2).1; have j := (abs_le.1 (base c).2).2
    rw [show (0 + fun k => (place b m D c k : ℤ)) = step k + fun k => (place b m D a k : ℤ) by
      rw [← place_add e (h.trans le_self_add)]; ext; simp [Pi.single_apply, add_comm]] at j
    grw [← abs_rk_sub_le, show W.σ.above 1 _ ≤ 6 * η from (σ.above_anti _ (a := 1 / 300) (by norm_num)).trans <|
      (le_add_of_nonneg_right (σ.below_nonneg ..)).trans (p a (-step k) (by simpa using o)).1] at d
    have le (i) := Lin.Map.image_le_iff.2 fun z n => Lin.Map.mem_preimage.2 ((𝒞.image f l w τ A).act_mem (x := z) e h (R.x_mem k i) n)
    rw [excess_of_ge₂ (show W.gen a c k _ ≤ _ from sup_le (le 0) (le 1))]
    dsimp only [Complexes.image]; linarith [(abs_le.1 d).1]

end

variable (R) in
theorem Pencils.exists_heart (d : ι → ℕ) {δ : ℝ} (p : 0 < δ) : ∃ D₀, ∀ b v D, D₀ ≤ D → Fits b v D → ∃ C, ∀ E₀ : Graded R.sec (3 • b),
    E₀.Regular R.x → ∃ (E : Graded R.sec D) (_ : Complete E.L) (H : Heart R E d δ) (f : E₀.Sub → E.Sub), ∃ u > 0,
      (∀ s ∈ R.sec 0, E₀.Kills 0 s → E.Kills 0 s) ∧ (∀ A B, B.obj ≤ A.obj → (f B).obj ≤ (f A).obj) ∧
        ∀ A : E₀.Sub, ∀ η > 0, A.graded.Regular R.x η → ∃ F, H.Near (f A) F (u * (C * η)) ∧ ∀ a ≤ D, |rk (F a) / u - charge A v (b + a)| ≤ C * η := by
  obtain ⟨m, heart⟩ := Heights.exists_heart R d p
  obtain ⟨K, M, twice⟩ := exists_twice
  refine ⟨100 • m + 100, fun b v D l f => ?_⟩
  obtain ⟨C, c0, heart⟩ := heart m le_rfl D fun k => by have := l k; simp at this ⊢; omega
  obtain ⟨C', -, complexes⟩ := R.exists_complexes (D := 3 • b) fun k => by have := f.pos k; simp; omega
  refine ⟨(C + 1) * ((12 * (M (1 / 300) (1 + 1 / 200) + M (-(1 / 300)) (1 - 1 / 200)) + 54 * K + 2) * (Lines.growth b v * C')), fun E regular => ?_⟩
  obtain ⟨𝒞⟩ := complexes E regular
  obtain ⟨σ, w⟩ := 𝒞.lines.exists_isWide (v := (v ·)) fun k => Nat.one_le_cast.2 (f.pos k).1
  obtain ⟨τ⟩ := twice 𝒞.T σ w.cuts
  let W := 𝒞.twists f l w τ
  have u := W.P.unit_pos
  obtain ⟨H, near⟩ := heart W.graded W.heights
  refine ⟨_, W.P.complete, H, fun A => (𝒞.image f l w τ A).drop, _, u, fun s h k => .drop fun a _ x _ => ?_,
    fun A B h a => 𝒞.image_mono f l w τ h _, fun A η q r => ?_⟩
  · change W.P.map a a (𝒞.act _ _ s) x ∈ (⊥ : W.P.L.Sub Unit)
    simp [𝒞.act_eq_zero (place_le f l a).2.1 h k]
  obtain ⟨_, y⟩ := 𝒞.isModule_cone q.le r
  obtain ⟨narrow, rank, gen⟩ := 𝒞.image_near f l w τ (𝒞.isModule_sub q.le r) y
  have pos := (abs_nonneg _).trans (rank 0)
  obtain ⟨F, ⟨good, ⟨X, x₁, x₂, x₃⟩, Y, y₁, y₂, y₃⟩, close⟩ := near (𝒞.image f l w τ A) _ pos (fun a _ => narrow a) gen
  refine ⟨F, ⟨good, ⟨X, x₁, x₂, by linarith⟩, Y, y₁, y₂, by linarith⟩, fun a h => ?_⟩
  rw [div_sub' u.ne', abs_div, abs_of_pos u, div_le_iff₀ u, ← place_eq f l h]
  exact (abs_sub_le ..).trans ((add_le_add ((abs_rk_sub_le ..).trans (close a h)) (rank _)).trans (by linarith))

end SteinbergRankThree.Picard.Slices
