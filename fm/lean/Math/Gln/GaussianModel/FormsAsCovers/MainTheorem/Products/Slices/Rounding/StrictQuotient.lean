import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.Minimisers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.DefinableModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Product.ClosedSubspaces

noncomputable section
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Products.Second
open Grand.Limit Finset Products.Lat Products.Lat.Stage First

variable {P ι : Type} [Divisors P] {d k : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {Δ : Deform F} {𝒟 𝒟' : Family W}
  {g e : Point} {I J N R T : W.Part} {v w ω τ γ μ : ℝ} {u : ℕ → ℝ} {V B : ℕ → W.Part}

variable (Δ 𝒟) in
def deficit (g : Point) (u : ℕ → ℝ) (V : ℕ → W.Part) (j : ℕ) : ℝ := u (j + 1) * ((V (j + 1)).size g - (V j).size g) - (Δ.φ 𝒟 g (V (j + 1)) - Δ.φ 𝒟 g (V j))

theorem agree_bare (fine : 𝒟.IsFine) (h : 𝒟.Def g I) (e) : Agree (g + e) (span e I) (𝒟.span e I) := .of_sup (sits_bot fine h e)

theorem firm_three_mul_of_lasts (h : 𝒟.Lasts .one (3 * (d + 1))⁻¹ g I ⊤ γ) : 𝒟.NoLowSlopeAbove g I (3 * (d + 1) * γ) := fun J j l => by
  have := (inv_mul_le_iff₀ (by positivity)).1 (h j l le_top)
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ d + 1) (excess_nonneg₃ (g + Dir.one.by 1) (𝒟.span (Dir.one.by 1) J) (𝒟.span (Dir.one.by 1) I))]

variable [fits : Δ.Fits 𝒟]

theorem objective_eq_sub_mul_size_sub (h : 𝒟.Def g I) (v) : penalisedRank Δ 𝒟 g v I = Δ.φ 𝒟 g I - v * (I.size g - 𝒟.bot.size g) := by rw [penalisedRank, excess_eq_size_sub_size_of_le (h.bot_le fits.fine)]

theorem low_step (h : IsLowSubspace Δ 𝒟 g v J τ) (i : 𝒟.Def g I) (l : I ≤ J) (n : 𝒟.Def g N) :
    Δ.φ 𝒟 g (J ⊔ N) - Δ.φ 𝒟 g (I ⊔ N) ≤ v * (Part.size (J ⊔ N) g - Part.size (I ⊔ N) g) + τ := by
  have := h.le (i.sup n)
  rw [← sup_assoc, sup_of_le_left l, objective_eq_sub_mul_size_sub (h.isDef.sup n), objective_eq_sub_mul_size_sub (i.sup n)] at this; linarith

theorem size_sup_sub (l : I ≤ J) (g N) : Part.size (J ⊔ N) g - Part.size (I ⊔ N) g = J.size g - I.size g - (Part.size (J ⊓ N) g - Part.size (I ⊓ N) g) := by
  linarith [size_mod g J N, size_mod g I N, size_mono g l]

theorem le_add_sum_deficit (mono : Monotone V) (low : ∀ j ≤ k, IsLowSubspace Δ 𝒟 g (u j) (V j) τ) (up : ∀ j < k, u j ≤ u (j + 1)) (r : 𝒟.Def g R) (n : 𝒟.Def g N) (l : R ≤ N)
    (s : Sits g N (V k ⊔ R)) {j} (le : j ≤ k) : penalisedRank Δ 𝒟 g (u j) (V j ⊔ R) ≤ penalisedRank Δ 𝒟 g (u j) N + τ + ∑ i ∈ range k, (deficit Δ 𝒟 g u (V · ⊔ R) i + τ) := by
  have step {i} (h : i < k) {N} (n : 𝒟.Def g N) := low_step (low (i + 1) h) (low i h.le).isDef (mono i.le_succ) n
  have main i (a : j ≤ i) (b : i ≤ k) : u j ≤ u i ∧ penalisedRank Δ 𝒟 g (u j) (V i ⊔ N) - penalisedRank Δ 𝒟 g (u j) (V i ⊔ R) ≤
      penalisedRank Δ 𝒟 g (u j) N + τ - penalisedRank Δ 𝒟 g (u j) (V j ⊔ R) + ∑ i ∈ range i, (deficit Δ 𝒟 g u (V · ⊔ R) i + τ) := by
    induction i, a using Nat.le_induction with
    | base =>
      have : 0 ≤ ∑ i ∈ range j, (deficit Δ 𝒟 g u (V · ⊔ R) i + τ) := sum_nonneg fun i m => by unfold deficit; linarith [step ((mem_range.1 m).trans_le b) r]
      exact ⟨le_rfl, by linarith [(low j b).le n]⟩
    | succ i a ih =>
      obtain ⟨x, y⟩ := ih (by omega)
      have p := (low i (by omega)).isDef; have q := (low _ b).isDef
      have z : Part.size (V (i + 1) ⊔ N) g - Part.size (V i ⊔ N) g ≤ Part.size (V (i + 1) ⊔ R) g - Part.size (V i ⊔ R) g := by
        have m := sup_le_sup_right (mono (Nat.le_add_right i 1)) R
        have := size_sup_sub m g N
        rw [sup_assoc, sup_assoc, sup_of_le_right l] at this
        linarith [size_mono g (inf_le_inf_right N m)]
      refine ⟨x.trans (up i b), ?_⟩
      rw [objective_eq_sub_mul_size_sub (p.sup n), objective_eq_sub_mul_size_sub (p.sup r)] at y
      rw [sum_range_succ, objective_eq_sub_mul_size_sub (q.sup n), objective_eq_sub_mul_size_sub (q.sup r), deficit]
      linarith [step b n, mul_le_mul_of_nonneg_left z (sub_nonneg.2 (x.trans (up i b)))]
  have t := (low k le_rfl).isDef
  linarith [(main k le le_rfl).2, value_congr₂ Δ (t.sup n) (t.sup r) ((Sits.of_le le_sup_left).sup_le s) (.of_le (sup_le_sup_left l _)) (u j)]

theorem minimiser_quotient_bound (mono : Monotone V) (mono' : Monotone B) (best : ∀ j ≤ k, Best Δ 𝒟 g (u j) (V k) (V j) τ) (low : ∀ j ≤ k, IsLowSubspace Δ 𝒟 g (u j) (B j) τ)
    (mem : ∀ j ≤ k, u j ∈ Set.Icc 0 (steep d)) (up : ∀ j < k, u (j + 1) - u j ∈ Set.Icc 0 ω) (r : 𝒟.Def g R) (sits : ∀ j ≤ k, Sits g (B j) (V j ⊓ R))
    (strict : ∀ j ≤ k, exc g (V j ⊓ R) (B j) ≤ τ) (zero : Sits g (V 0) 𝒟.bot) (split : Δ.φ 𝒟 g (V k) + Δ.φ 𝒟 g R ≤ Δ.φ 𝒟 g (V k ⊔ R) + Δ.φ 𝒟 g (B k))
    (n : 𝒟.Def g N) (l : R ≤ N) (s : Sits g N (V k ⊔ R)) {j} (le : j ≤ k) :
    penalisedRank Δ 𝒟 g (u j) (V j ⊔ R) ≤ penalisedRank Δ 𝒟 g (u j) N + (ω * exc g (V k) (V 0) + (k * (steep d + 3) + 1) * τ) := by
  let f i := ω * (V i).size g + Δ.φ 𝒟 g (V i) - Δ.φ 𝒟 g (B i) - Δ.φ 𝒟 g (V i ⊔ R)
  have τp := (low 0 k.zero_le).nonneg
  have each i (m : i ∈ range k) : deficit Δ 𝒟 g u (V · ⊔ R) i + τ ≤ f (i + 1) - f i + (steep d + 3) * τ := by
    replace m := mem_range.1 m
    have a := (best i m.le).le (best _ m).isDef (best _ m).sits
    have b := (low _ m).le (low i m.le).isDef
    rw [objective_eq_sub_mul_size_sub (best i m.le).isDef, objective_eq_sub_mul_size_sub (best _ m).isDef] at a
    rw [sup_of_le_left (mono' i.le_succ), objective_eq_sub_mul_size_sub (low i m.le).isDef, objective_eq_sub_mul_size_sub (low _ m).isDef] at b
    have x : (B (i + 1)).size g - (B i).size g - τ ≤ Part.size (V (i + 1) ⊓ R) g - Part.size (V i ⊓ R) g := by
      linarith [(sits (i + 1) m).size_le, strict i m.le, size_sub g (V i ⊓ R) (B i), excess_nonneg₃ g (B i) (V i ⊓ R)]
    simp only [deficit, f, size_sup_sub (mono (Nat.le_add_right i 1)), Nat.succ_eq_add_one] at a b ⊢
    linarith [mul_le_mul_of_nonneg_left x (mem (i + 1) m).1, mul_le_mul_of_nonneg_right (mem (i + 1) m).2 τp,
      mul_le_mul_of_nonneg_right (up i m).2 (sub_nonneg.2 (size_mono g (mono (Nat.le_add_right i 1))))]
  have total := sum_le_sum each
  rw [sum_add_distrib (g := fun _ => _ * τ), sum_range_sub f, sum_const, card_range, nsmul_eq_mul] at total
  have v := (best 0 k.zero_le).isDef; have b := (low 0 k.zero_le).isDef
  have same {I J} (i : 𝒟.Def g I) (j : 𝒟.Def g J) (a : Sits g I J) (b : Sits g J I) : Δ.φ 𝒟 g I = Δ.φ 𝒟 g J := by simpa [penalisedRank] using value_congr₂ Δ i j a b 0
  have x := same v b (zero.mono le_rfl (b.bot_le fits.fine)) ((sits 0 k.zero_le).mono le_rfl inf_le_left)
  have y := same (v.sup r) r ((zero.mono le_rfl (r.bot_le fits.fine)).sup_le (.of_le le_rfl)) (.of_le le_sup_right)
  simp only [f] at total
  rw [excess_eq_size_sub_size_of_le (mono k.zero_le)]
  linarith [le_add_sum_deficit mono (fun j l => (best j l).lows) (fun j l => sub_nonneg.1 (up j l).1) r n l s le]

theorem φ_split {π : W.Endo 0} (op : 𝒟.Op π) (t : 𝒟.Def g T) (r : 𝒟.Def g R) (b : 𝒟.Def g J) (fix : Sits g T (π.map T ⊔ 𝒟.bot)) (into : Sits g (π.map R) J) :
    Δ.φ 𝒟 g T + Δ.φ 𝒟 g R ≤ Δ.φ 𝒟 g (T ⊔ R) + Δ.φ 𝒟 g J := by
  have b' : 𝒟.Def (g + 0) J := by rwa [add_zero]
  have h := Δ.φ_map op rfl (t.sup r) b'
  have x := (t.sup r).map_sup fits.fine rfl op b'
  have y := r.excess_map_eq_comap_of_def fits.fine b' π
  rw [add_zero] at h x y
  have le {I J} (i : 𝒟.Def g I) (j : 𝒟.Def g J) (a : Sits g I J) : Δ.φ 𝒟 g I ≤ Δ.φ 𝒟 g J := by simpa [(a.spans 𝒟 _).eq] using φ_le Δ j i
  linarith [le t x (fix.mono le_rfl (sup_le_sup (π.gc.monotone_l le_sup_left) (b.bot_le fits.fine))),
    le r ((t.sup r).inf (.comap rfl op t.has b')) (((Sits.of_le (le_sup_right (a := T))).inf (y.ge.trans into)).mono (inf_idem R).ge le_rfl)]

theorem lasts_of_least (i : 𝒟.Def g I) (m : (steep d)⁻¹ ≤ v) (p : 0 ≤ γ) (h : ∀ ⦃N⦄, 𝒟.Def g N → I ≤ N → N ≤ T → penalisedRank Δ 𝒟 g v I ≤ penalisedRank Δ 𝒟 g v N + γ) :
    𝒟.Lasts .one (3 * (d + 1))⁻¹ g I T γ := fun N n a b => by
  have x := h n a b
  have y := mul_le_mul_of_nonneg_left (Δ.rank_sub i n a).2 Δ.pos
  have z := mul_le_mul_of_nonneg_right Δ.small (excess_nonneg₃ (g + Dir.one.by 1) (𝒟.span (Dir.one.by 1) N) (𝒟.span (Dir.one.by 1) I))
  have w := mul_le_mul_of_nonneg_right m (excess_nonneg₃ g N I)
  rw [objective_eq_sub_mul_size_sub i, objective_eq_sub_mul_size_sub n, Deform.φ, Deform.φ] at x
  rw [← 𝒟.grow_sub a] at z ⊢
  rw [excess_eq_size_sub_size_of_le a, steep, mul_inv] at w
  rw [excess_eq_size_sub_size_of_le a, mul_inv]; linarith

variable (sub : ∀ {g I}, 𝒟'.Def g I → 𝒟.Def g I)
include sub

section
omit fits
variable (fine : 𝒟.IsFine) (fine' : 𝒟'.IsFine)
include fine fine'

theorem agree_spans (h : 𝒟'.Def g I) (e) : Agree (g + e) (𝒟'.span e I) (𝒟.span e I) := (agree_bare fine' h e).symm.trans (agree_bare fine (sub h) e)

theorem lasts_sub {i} (h : 𝒟.Lasts i μ g I T γ) (k : 𝒟'.Def g I) : 𝒟'.Lasts i μ g I T γ := fun _ n a b =>
  (h (sub n) a b).trans_eq (congrArg (· + γ) ((agree_spans sub fine fine' n (i.by 1)).exc (agree_spans sub fine fine' k (i.by 1))).symm)

theorem kernel_sub (h : 𝒟'.Def g I) (e J) : 𝒟'.kernel g e I J = 𝒟.kernel g e I J := iInf_congr fun s => by
  refine ((Agree.refl J).inf ?_).exc (.refl I)
  have a := agree_spans sub fine fine' h e
  induction s using Finset.cons_induction with
  | empty => exact .refl _
  | cons z s _ k => rw [inf_cons, inf_cons]; exact .inf ⟨a.le.comap z, a.ge.comap z⟩ k

end

theorem objective_sub_le_of_lasts [fits' : Δ.Fits 𝒟'] (i : 𝒟'.Def g I) (n : 𝒟'.Def g N) (lasts : 𝒟.Lasts .one (3 * (d + 1))⁻¹ g I ⊤ γ) (v) :
    penalisedRank Δ 𝒟' g v I - penalisedRank Δ 𝒟' g v N ≤ penalisedRank Δ 𝒟 g v I - penalisedRank Δ 𝒟 g v N + 3 * (d + 1) * γ := by
  have γp := lasts.nonneg (sub i) le_top
  have grow {J} (j : 𝒟'.Def g J) : 𝒟'.grow .one g J = 𝒟.grow .one g J + (𝒟.bot.size (g + Dir.one.by 1) - 𝒟'.bot.size (g + Dir.one.by 1)) := by
    rw [Family.grow_eq, Family.grow_eq, (agree_spans sub fits.fine fits'.fine j _).size]; ring
  have value {J} (j : 𝒟'.Def g J) : 𝒟'.saturatedValue (Δ.test Δ.τ) Δ.C₀ g J - 𝒟.saturatedValue (Δ.test Δ.τ) Δ.C₀ g J =
      𝒟'.saturatedValue (Δ.test Δ.τ) Δ.C₀ g I - 𝒟.saturatedValue (Δ.test Δ.τ) Δ.C₀ g I := by
    simp only [Family.saturatedValue, grow j, grow i, excess_eq_size_sub_size_of_le (j.bot_le fits'.fine), excess_eq_size_sub_size_of_le (i.bot_le fits'.fine), excess_eq_size_sub_size_of_le ((sub j).bot_le fits.fine),
      excess_eq_size_sub_size_of_le ((sub i).bot_le fits.fine)]; ring
  have a := (abs_le.1 (Δ.isTest.abs_hull_sub_saturatedValue_le (sub i) (firm_three_mul_of_lasts lasts))).1
  have b := (abs_le.1 (Δ.isTest.abs_hull_sub_saturatedValue_le i (firm_three_mul_of_lasts (lasts_sub sub fits.fine fits'.fine lasts i)))).2
  have z : (0 : ℝ) ≤ 3 * (d + 1) * γ := by positivity
  generalize 3 * (d + 1) * γ = δ at a b z ⊢
  have hull : 𝒟'.hull (Δ.test Δ.τ) Δ.C₀ g I - 𝒟'.hull (Δ.test Δ.τ) Δ.C₀ g N ≤ 𝒟.hull (Δ.test Δ.τ) Δ.C₀ g I - 𝒟.hull (Δ.test Δ.τ) Δ.C₀ g N + 10 * Δ.C₀ * δ :=
    Frame.le_of_mul_eta (3 * Δ.C₀ + 1) fun η p => by
      obtain ⟨J, j, l, x, y⟩ := Δ.isTest.exists_hull n p
      rw [Family.lack, kernel_sub sub fits.fine fits'.fine j] at x
      linarith [Δ.isTest.hull_le (sub j) l, value j, mul_le_mul_of_nonneg_left x Δ.C₀_pos.le]
  have small : 10 * Δ.C₀ * Δ.ε ≤ 1 := by
    have := Δ.small; rw [Setup.C₁] at this
    linarith [mul_nonneg d.cast_nonneg (mul_nonneg Δ.C₀_pos.le Δ.pos)]
  rw [objective_eq_sub_mul_size_sub i, objective_eq_sub_mul_size_sub n, objective_eq_sub_mul_size_sub (sub i), objective_eq_sub_mul_size_sub (sub n)]
  simp only [Deform.φ, Deform.rank, grow i, grow n]
  linarith [mul_le_mul_of_nonneg_left hull Δ.pos, mul_le_mul_of_nonneg_right small z]

end FormsAsCovers.Summit.Products.Second
