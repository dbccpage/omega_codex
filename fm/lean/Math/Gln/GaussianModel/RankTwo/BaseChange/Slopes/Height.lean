import Gln.GaussianModel.RankTwo.BaseChange.Slopes.RiemannRoch
import Gln.GaussianModel.Foundations.Slopes.SubquotientSlopes

noncomputable section
namespace RankTwoForms.Slopes
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι κ : Type} [Finite ι] [Finite κ] {k : SubField Ω} {X Y : Ω.Sub ι} {u v x c θ : ℝ}

theorem exists_forall_le {f : ℕ → Ω.Sub ι → ℝ} (mono : Monotone f) (cont : ∀ n, Continuous (f n)) (pos : ∀ n X, 0 ≤ f n X)
    (sub : ∀ n X Y, f n (X ⊓ Y) + f n (X ⊔ Y) ≤ f n X + f n Y) (h : ∀ n m, (∀ X, m ≤ f n X) → m ≤ c) : ∃ X, ∀ n, f n X ≤ c := by
  have min (n) : ∃ X, ∀ Y, f n X ≤ f n Y :=
    have s : Supermodular (fun _ => True) (-f n ·) := ⟨⟨⊥, trivial⟩, fun _ => id, fun _ => id, fun {X Y} _ _ => by linarith [sub n X Y],
      fun c => by simpa only [true_and, Pi.neg_apply] using isClosed_le continuous_const (cont n).neg, 0, fun X _ => neg_nonpos.2 (pos n X)⟩
    s.exists_isMaximiser.imp fun _ m _ => neg_le_neg_iff.1 (m.le trivial)
  choose X min using min
  have fin (s : Finset ℕ) (m) : ∀ n, (∀ j ∈ s, n ≤ m + j) → s.Nonempty → f n (s.sup fun j => X (m + j)) ≤ c := by
    induction s using Finset.induction_on_min with
    | empty => simp
    | insert a s lt ih =>
      refine fun n l _ => (mono (l a (by simp)) _).trans ?_
      obtain rfl | ne := s.eq_empty_or_nonempty
      · simpa using h _ _ (min (m + a))
      rw [Finset.sup_insert]
      linarith [ih (m + a) (by grind) ne, sub (m + a) (X (m + a)) (s.sup fun j => X (m + j)), min (m + a) (X (m + a) ⊓ s.sup fun j => X (m + j))]
  refine ⟨_, fun n => le_of_tendsto (((cont n).tendsto _).comp (tendsto_tail_iSup X)) ((eventually_ge_atTop n).mono fun m l => ?_)⟩
  exact le_of_tendsto (((cont n).tendsto _).comp (tendsto_finsetSup _)) ((eventually_finset_mem_atTop 0).mono fun s z => fin s m n (by grind) ⟨0, z⟩)

namespace Frames
variable [Plenty k] (𝓐 : Frames k ⊤)

def HeightLe₂ (Y : Ω.Sub ι) (c : ℝ) : Prop := ∀ ⦃u x⦄, 0 ≤ u → 0 < x → 𝓐.tilt u x Y ≤ c

abbrev nth (n : ℕ) {ι : Type} [Finite ι] (Y : Ω.Sub ι) : ℝ := 𝓐.tilt n (n + 1) Y

theorem gauge_nth (n : ℕ) : Gauge k n (n + 1) (𝓐.nth n) := 𝓐.gauge n.cast_nonneg n.cast_add_one_pos

theorem nth_mono (Y : Ω.Sub ι) : Monotone (𝓐.nth · Y) := fun n _ l => 𝓐.tilt_mono n.cast_nonneg n.cast_add_one_pos (by gcongr) (by gcongr) Y

theorem le_iff : 𝓐.HeightLe₂ Y c ↔ ∀ n, 𝓐.nth n Y ≤ c := ⟨fun h n => h n.cast_nonneg n.cast_add_one_pos, fun h u x u0 x0 =>
  (exists_nat_ge (u + x)).elim fun n l => (𝓐.tilt_mono u0 x0 (by linarith) (by linarith) Y).trans (h n)⟩

theorem exists_le (u0 : 0 ≤ u) (x0 : 0 < x) (Y : Ω.Sub ι) : ∃ X, 𝓐.HeightLe₂ X (𝓐.tilt u x Y - u * exc X Y - x * exc Y X) := by
  refine (exists_forall_le (f := fun n X => 𝓐.nth n X + u * exc X Y + x * exc Y X) (c := 𝓐.tilt u x Y) (fun _ _ l X => ?_) (fun n => ?_) (fun n X => ?_)
    (fun n X Z => ?_) fun n m h => ?_).imp fun X h => 𝓐.le_iff.2 fun n => by linarith [h n]
  · linear_combination 𝓐.nth_mono X l
  · have := (𝓐.gauge_nth n).continuous (ι := ι) n.cast_nonneg (by positivity); fun_prop
  · have := (𝓐.gauge_nth n).nonneg X; have := exc_nonneg X Y; have := exc_nonneg Y X; positivity
  · have a := Hulls.excess_submodular₄ X Y Z Y; have b := Hulls.excess_submodular₄ Y X Y Z
    rw [sup_idem, inf_idem] at a b
    linear_combination (𝓐.gauge_nth n).submod X Z + u * a + x * b
  · exact 𝓐.le_tilt u0 x0 (le_max_left x (n + 1)) ((eventually_ge_atTop (n : ℝ)).mono fun U l X => by
      linear_combination h X + 𝓐.tilt_mono n.cast_nonneg n.cast_add_one_pos l (le_max_right x _) X)

theorem HeightLe₂.fibre {𝓐 : Frames k ⊤} {Z : Ω.Sub κ} {d} (h : 𝓐.HeightLe₂ X c) (h' : 𝓐.HeightLe₂ Z d) (f : Mat ι κ) : 𝓐.HeightLe₂ (X ⊓ Z.comap f) (c + d) ∧ 𝓐.HeightLe₂ (X.map f ⊔ Z) (c + d) := by
  constructor <;> intro u x p q <;> have g := 𝓐.gauge p q <;> linarith [g.fibre f X Z, h p q, h' p q, g.nonneg (X ⊓ Z.comap f), g.nonneg (X.map f ⊔ Z)]

theorem le_const (h : k X) : 𝓐.HeightLe₂ X 0 := fun _ _ p q => ((𝓐.gauge p q).const h).le

def finiteHeightClass : Class Ω where
  Mem Y := ∃ c, 𝓐.HeightLe₂ Y c
  top := ⟨0, 𝓐.le_const k.top⟩
  inf := fun ⟨c, h⟩ ⟨d, h'⟩ => ⟨c + d, by have := (HeightLe₂.fibre h h' 1).1; rwa [Lin.Sub.comap_one] at this⟩
  map := fun {_ _ _ _ f _} ⟨c, h⟩ => ⟨c + 0, by have := (HeightLe₂.fibre h (𝓐.le_const (Class.bot _)) f).2; rwa [sup_bot_eq] at this⟩
  comap := fun {_ _ _ _ f _} ⟨c, h⟩ => ⟨0 + c, by have := (HeightLe₂.fibre (𝓐.le_const k.top) h f).1; rwa [top_inf_eq] at this⟩

def height (Y : Ω.Sub ι) : ℝ := ⨆ n, 𝓐.nth n Y

theorem tendsto_height (h : 𝓐.finiteHeightClass Y) : Tendsto (𝓐.nth · Y) atTop (𝓝 (𝓐.height Y)) :=
  tendsto_atTop_ciSup (𝓐.nth_mono Y) (Exists.imp (fun _ h => Set.forall_mem_range.2 (𝓐.le_iff.1 h)) h)

theorem height_le_iff : 𝓐.finiteHeightClass Y ∧ 𝓐.height Y ≤ c ↔ 𝓐.HeightLe₂ Y c :=
  ⟨fun h => 𝓐.le_iff.2 fun n => ((𝓐.nth_mono Y).ge_of_tendsto (𝓐.tendsto_height h.1) n).trans h.2, fun h => ⟨⟨c, h⟩, ciSup_le (𝓐.le_iff.1 h)⟩⟩

theorem height_fibre (f : Mat ι κ) {Z : Ω.Sub κ} (x : 𝓐.finiteHeightClass X) (z : 𝓐.finiteHeightClass Z) : 𝓐.height (X ⊓ Z.comap f) + 𝓐.height (X.map f ⊔ Z) ≤ 𝓐.height X + 𝓐.height Z :=
  le_of_tendsto_of_tendsto' ((𝓐.tendsto_height (by in_class)).add (𝓐.tendsto_height (by in_class))) ((𝓐.tendsto_height x).add (𝓐.tendsto_height z))
    fun n => (𝓐.gauge_nth n).fibre f X Z

theorem height_nonneg (Y : Ω.Sub ι) : 0 ≤ 𝓐.height Y := Real.iSup_nonneg fun n => (𝓐.gauge_nth n).nonneg Y

theorem height_const (h : k X) : 𝓐.height X = 0 := (𝓐.height_le_iff.2 (𝓐.le_const h)).2.antisymm (𝓐.height_nonneg X)

@[reducible] def degrees (dense : ∀ (ι : Type) [Finite ι], Dense {X : Ω.Sub ι | 𝓐.finiteHeightClass X}) : Degrees Ω where
  divisors := ⟨Empty, ⊤, fun _ _ => trivial, 0, fun _ _ => le_rfl⟩
  Bdl := 𝓐.finiteHeightClass
  ht := 𝓐.height
  vol _ _ := 0
  dense := dense _
  closed c := by
    simp only [height_le_iff, le_iff, Set.ofPred_forall]
    exact isClosed_iInter fun n => isClosed_le ((𝓐.gauge_nth n).continuous n.cast_nonneg (by positivity)) continuous_const
  ht_nonneg _ := 𝓐.height_nonneg _
  ht_top := 𝓐.height_const k.top
  ht_prod {ι κ _ _ X Y} x y := by
    have a := 𝓐.height_fibre .snd (𝓐.finiteHeightClass.comap (f := .fst) x) y
    have b := 𝓐.height_fibre (.fst (κ := κ)) 𝓐.finiteHeightClass.top x
    have c := 𝓐.height_fibre .snd (𝓐.finiteHeightClass.prod x y) (Class.bot _)
    have d := 𝓐.height_fibre .fst (X := X.prod Y ⊓ comap .snd ⊥) (by in_class) (Class.bot _)
    rw [show X.prod Y ⊓ comap .snd ⊥ = X.prod ⊥ by simp only [Lin.Sub.prod, inf_assoc, ← Lin.Sub.comap_inf, inf_bot_eq]] at c d
    rw [𝓐.height_const (Class.bot _)] at c d
    simp only [top_inf_eq, sup_bot_eq, 𝓐.height_const k.top, show (X.prod Y).map .snd = Y by simp,
      show (X.prod (⊥ : Ω.Sub κ)).map .fst = X by simp] at b c d
    exact le_antisymm ((le_add_of_nonneg_right (𝓐.height_nonneg _)).trans (a.trans (by linarith [𝓐.height_nonneg (map (.fst (κ := κ)) ⊤ ⊔ X)])))
      (by linarith [𝓐.height_nonneg (X.prod (⊥ : Ω.Sub κ) ⊓ comap .fst ⊥)])
  continuous_vol _ := continuous_const
  vol_zero _ := rfl
  vol_bot _ := rfl
  vol_add := by simp
  vol_prod := by simp
  vol_diagonal _ _ := rfl
  exact {_ _ _ _ f _ _ _} _ x := by
    have := 𝓐.height_fibre f x (Class.bot _)
    rw [sup_bot_eq, 𝓐.height_const (Class.bot _)] at this
    linarith

variable [Degrees Ω]

def Computes : Prop := ∀ {ι : Type} [Finite ι] {Y : Ω.Sub ι} {c}, Bdl Y ∧ ht Y ≤ c ↔ 𝓐.HeightLe₂ Y c

namespace Computes
variable {𝓐} (H : 𝓐.Computes)
include H

omit [Plenty k] [Complete Ω] in
theorem tilt_le (b : Bdl Y) (u0 : 0 ≤ u) (x0 : 0 < x) : 𝓐.tilt u x Y ≤ ht Y := H.1 ⟨b, le_rfl⟩ u0 x0

theorem le_add (b : Bdl X) (u0 : 0 ≤ u) (x0 : 0 < x) (Y) : 𝓐.tilt u x Y ≤ ht X + u * exc X Y + x * exc Y X := by
  linarith [H.tilt_le b u0 x0, (𝓐.gauge u0 x0).le_add X Y]

theorem exists_tilt (u0 : 0 ≤ u) (x0 : 0 < x) (Y : Ω.Sub ι) : ∃ X, Bdl X ∧ ht X + u * exc X Y + x * exc Y X ≤ 𝓐.tilt u x Y :=
  (𝓐.exists_le u0 x0 Y).imp fun _ h => ⟨(H.2 h).1, by linarith [(H.2 h).2]⟩

theorem neutral (h : k X) : Neutral X := neutral_iff_le.2 (H.2 (𝓐.le_const h))

theorem tendsto_ht (b : Bdl Y) : Tendsto (𝓐.nth · Y) atTop (𝓝 (ht Y)) := by
  have h := 𝓐.height_le_iff.2 (H.1 ⟨b, le_rfl⟩)
  exact h.2.antisymm (H.2 (𝓐.height_le_iff.1 ⟨h.1, le_rfl⟩)).2 ▸ 𝓐.tendsto_height h.1

theorem invariant (z : ∀ D : Ω.Div, D = 0) : Invariant Ω :=
  have h {ι : Type} [Finite ι] (g) {X : Ω.Sub ι} (b : Bdl X) : Bdl (perm g X) ∧ ht (perm g X) ≤ ht X :=
    H.2 fun _ _ p q => ((𝓐.gauge p q).perm g X).trans_le (H.tilt_le b p q)
  ⟨fun g _ b => (h g b).1, fun g _ b => (h g b).2.antisymm (by simpa using (h g⁻¹ (h g b).1).2), fun g D X => by simp [funext fun i => z (D i)]⟩

theorem nth_le (b : Bdl Y) (g : SlopesGe 0 ⊥ Y (-v)) (v0 : 0 < v) (n : ℕ) : 𝓐.nth n Y ≤ 𝓐.tilt n v Y := by
  obtain ⟨X, c, le⟩ := H.exists_tilt n.cast_nonneg v0 Y
  have a := H.le_add (Bdl.sup b c) n.cast_nonneg n.cast_add_one_pos Y
  rw [excess_eq_zero₂.2 (le_sup_left (b := X)), excess_of_ge₂ le_sup_left, sup_comm, ← exc, sup_comm] at a
  linear_combination le + a + ht_sup_add_inf b c + slopesGe_zero.1 g _ (Bdl.inf b c) bot_le inf_le_left - v * excess_eq_rank_sub_rank_inf₂ Y X

theorem generates (b : Bdl Y) (g : SlopesGe 0 ⊥ Y (-v)) (v0 : 0 < v) (l : v < x) (θ0 : 0 < θ) : ∀ᶠ P in 𝓐.pad x, P.Generates k θ Y := by
  have l' := sub_pos.2 l; have x0 := v0.trans l
  have e : 0 < (x - v) * θ / 3 := by positivity
  obtain ⟨n, big⟩ := ((H.tendsto_ht b).eventually_const_le (sub_lt_self _ e)).exists
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have lo := H.nth_le b g v0 n
  obtain ⟨U, le, main⟩ := ((eventually_ge_atTop (n : ℝ)).and (𝓐.le_sections (ι := ι) x0 le_rfl v0.le e)).exists
  filter_upwards [main (𝓐.isLimit (n0.trans le) x0) (Y := Y) (m := 𝓐.tilt n v Y) n0 fun X => by linarith [(𝓐.gauge n0 v0).le_add X Y, 𝓐.tilt_mono n0 v0 le l.le X],
    (𝓐.cost_tendsto_corank_add_tilt (add_nonneg n0 l'.le) x0 Y).eventually_le_const (lt_add_of_pos_right _ e)] with P main up
  obtain ⟨S, s, eq⟩ := P.exists_sections k (Λ := x + (n + (x - v))) (by positivity) Y
  refine ⟨S, s, le_of_mul_le_mul_left ?_ l'⟩
  have := P.r_pos
  rw [dist_eq_excess_add_excess, rankModulo_sup_sup_right S]
  linear_combination main S s - eq + P.r * (up + lo + big + H.tilt_le b (add_nonneg n0 l'.le) x0)

end Computes
end Frames
end RankTwoForms.Slopes
