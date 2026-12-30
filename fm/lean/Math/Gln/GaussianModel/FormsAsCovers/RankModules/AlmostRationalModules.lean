import Gln.GaussianModel.FormsAsCovers.RankModules.RationalFiltrations.BoundedDepth
import Gln.GaussianModel.FormsAsCovers.RankModules.NearlyInvariantSubobjects

noncomputable section
namespace FormsAsCovers.Labels
open CategoryTheory Limits RamanujanBound GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Filter Topology Chart
open FormsAsCovers.Tuples.Stable (exc_img_img_le)

variable {k V : Lin} [Ranked V] {θ : ℝ} {ℓ : k.Sub Unit → V.Sub Unit}

def Tracks (ℓ : k.Sub Unit → V.Sub Unit) (θ : ℝ) (a : Op k) (b : Op V) : Prop :=
  ∀ X, dist (ℓ (img a X)) (img b (ℓ X)) ≤ θ ∧ dist (ℓ (pre a X)) (pre b (ℓ X)) ≤ θ

structure NearMap [Ranked k] (ℓ : k.Sub Unit → V.Sub Unit) (θ : ℝ) : Prop where
  rank (X) : |rk (ℓ X) - rk X| ≤ θ
  excessMapLeAdd (X Y) : exc (ℓ X) (ℓ Y) ≤ exc X Y + θ
  sup (X Y) : dist (ℓ (X ⊔ Y)) (ℓ X ⊔ ℓ Y) ≤ θ
  inf (X Y) : dist (ℓ (X ⊓ Y)) (ℓ X ⊓ ℓ Y) ≤ θ

def Reaches (ℓ : k.Sub Unit → V.Sub Unit) (θ : ℝ) (𝒮 : Set (V.Sub Unit)) (a : Op k) : Prop := ∀ ⦃X e⦄, (∃ Z ∈ 𝒮, dist (ℓ X) Z ≤ e) →
  (∃ Z ∈ 𝒮, dist (ℓ (img a X)) Z ≤ θ + e) ∧ ∃ Z ∈ 𝒮, dist (ℓ (pre a X)) Z ≤ θ + e

theorem Tracks.reaches {a b 𝒮} (t : Tracks ℓ θ a b) (h : ∀ Z ∈ 𝒮, img b Z ∈ 𝒮 ∧ pre b Z ∈ 𝒮) : Reaches ℓ θ 𝒮 a := fun X _ ⟨Z, m, l⟩ =>
  ⟨⟨_, (h Z m).1, (dist_triangle ..).trans (add_le_add (t X).1 (le_trans (add_le_add (exc_img_img_le b ..) (exc_img_img_le b ..)) l))⟩,
    _, (h Z m).2, (dist_triangle ..).trans (add_le_add (t X).2 (le_trans (add_le_add (excess_preimage_le₃ b ..) (excess_preimage_le₃ b ..)) l))⟩

namespace NearMap

theorem dist_formula [Ranked k] (h : NearMap ℓ θ) {𝒮} (top : ⊤ ∈ 𝒮) (lat : IsSublattice 𝒮) (c : ℕ) {a : List (Fin 3) → Fin 3 → Op k}
    (t : ∀ w i, Reaches ℓ θ 𝒮 (a w i)) : ∃ Z ∈ 𝒮, dist (ℓ (formula c a)) Z ≤ (4 * 3 ^ c - 3) * θ := by
  have two {X Y X' Y' e e'} (l : dist (ℓ X) Y ≤ e) (l' : dist (ℓ X') Y' ≤ e') :
      dist (ℓ (X ⊔ X')) (Y ⊔ Y') ≤ θ + (e + e') ∧ dist (ℓ (X ⊓ X')) (Y ⊓ Y') ≤ θ + (e + e') := by
    rw [dist_eq_excess_add_excess] at l l'
    exact ⟨(dist_triangle ..).trans (add_le_add (h.sup ..) (by grw [dist_eq_excess_add_excess, excess_sup_sup, excess_sup_sup]; linarith)),
      (dist_triangle ..).trans (add_le_add (h.inf ..) (by grw [dist_eq_excess_add_excess, excess_inf_inf, excess_inf_inf]; linarith))⟩
  induction c generalizing a with
  | zero =>
    exact ⟨⊤, top, by rw [formula, dist_eq_excess_add_excess, excess_eq_zero₂.2 le_top, excess_of_ge₂ le_top]; have := (abs_le.1 (h.rank ⊤)).1; simp at this ⊢; linarith⟩
  | succ c ih =>
    have ih i := ih fun w => t (i :: w)
    obtain ⟨X, x, dx⟩ := (t [] 0 (ih 0)).1
    obtain ⟨Y, y, dy⟩ := ih 1
    obtain ⟨Z, z, dz⟩ := (t [] 2 (ih 2)).2
    obtain ⟨U, u, du⟩ := (t [] 1 ⟨_, lat.infClosed y z, (two dy dz).2⟩).1
    exact ⟨_, lat.supClosed x u, (two dx du).1.trans (by rw [pow_succ]; linarith [(abs_nonneg _).trans (h.rank ⊤)])⟩

variable [Tensor k] [Complete k] [Products k] {ι : Type} {K : Kron k ι} {Y : k.Sub Unit}
  {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {J : Type} [Fintype J] {β γ ζ e : ℝ} {size : ℝ → ℕ} {W : Twists σ J β size} {M : D} {c : ℕ}

def _root_.FormsAsCovers.Labels.Formulas.all (N : D) : Formulas N := ⟨fun _ => _root_.True, ⊤, trivial, by simp, by simp, by simp⟩

theorem _root_.FormsAsCovers.Labels.Chart.images_toLim {N : D} (φ : Chart N V) (exact : ∀ {B} (f : B ⟶ N), (σ.rankFn 0).r f / σ.rk 0 N = rk (φ.sub f)) :
    images (toLim φ exact) (.all N) = {Z | ∃ (B : D) (f : B ⟶ N), φ.sub f = Z} :=
  Set.ext fun _ => ⟨fun ⟨_, f, _, _, e⟩ => ⟨_, f (), e⟩, fun ⟨_, f, e⟩ => ⟨_, fun _ => f, .const _, fun _ => trivial, e⟩⟩

open Twists in
theorem exists_sheaf (h : NearMap ℓ θ) {I : Type} {𝒱 : Filter I} [𝒱.NeBot] (φ : LimChart (W.total M) V σ 𝒱)
    (reg : W.Regular M) (hl : 1 / 4 ≤ K.l) (low : ∀ C : W.Good M, -γ ≤ W.tilt K.l C.obj / σ.rk 0 (W.total M))
    (p : Tracks ℓ θ K.p (oper φ fun _ => 𝟙 (W.T W.first))) (q : Tracks ℓ θ K.q (oper φ fun _ => 𝟙 (W.T W.last)))
    (sec : ∀ a b s, (∀ i, s i ∈ W.sec a b) → ∃ x ∈ own K.toMod, Tracks ℓ θ x (oper φ s)) (full : ∀ x ∈ K.ring, Reaches ℓ θ (images φ (.all _)) x)
    (y : K.Shallow c ζ Y) (keeps : ∀ x ∈ own K.toMod, Keeps x Y) (pos : 0 < e) (small : ζ + 4 * 3 ^ c * θ ≤ e) :
    ∃ B : I → W.Good M, (∀ᶠ i in 𝒱, W.tilt K.l (B i).obj / σ.rk 0 (W.total M) ≤ rk (img K.q Y) - K.l * rk (img K.p Y) + 53 * e) ∧
      dist (ℓ Y) (space φ B) ≤ e + spread J β size * (rk (img K.q Y) - K.l * rk (img K.p Y) + γ + 53 * e) := by
  have mp : 0 < σ.rk 0 (W.total M) := (σ.rk_nonneg ..).lt_of_ne' fun z => by simpa [z, φ.sub_id] using φ.tendsto (.const _) fun _ => 𝟙 _
  obtain ⟨_, ⟨a, mem, rfl⟩, near⟩ := y
  obtain ⟨_, ⟨A, f, bdd, -, rfl⟩, far⟩ := h.dist_formula (top_mem φ) ⟨fun _ x _ => sup_mem φ x, fun _ x _ => inf_mem φ x⟩ c fun w i => full _ (mem w i)
  have tp := (abs_nonneg _).trans (h.rank ⊤)
  have tiny : 4 * θ ≤ e := by linarith [dist_nonneg.trans near, mul_le_mul_of_nonneg_right (one_le_pow₀ (n := c) (show (1 : ℝ) ≤ 3 by simp)) tp]
  have close : dist (ℓ Y) (φ.sub f) ≤ e := by
    grw [dist_triangle _ (ℓ (formula c a)), far, dist_eq_excess_add_excess, h.excessMapLeAdd, h.excessMapLeAdd]
    rw [dist_eq_excess_add_excess] at near; linarith
  have image {x b} (t : Tracks ℓ θ x b) : dist (ℓ (img x Y)) (img b (φ.sub f)) ≤ θ + e :=
    (dist_triangle ..).trans (add_le_add (t Y).1 (le_trans (add_le_add (exc_img_img_le b ..) (exc_img_img_le b ..)) close))
  have rank {x b} (t : Tracks ℓ θ x b) : |rk (img b (φ.sub f)) - rk (img x Y)| ≤ 3 / 2 * e := by
    have := image t
    have r := abs_le.1 (h.rank (img x Y))
    generalize img b _ = P, ℓ (img x Y) = Q at *
    rw [dist_eq_excess_add_excess] at this
    rw [abs_le]; constructor <;> linarith [rk_le_rk_add_excess P Q, rk_le_rk_add_excess Q P, exc_nonneg P Q, exc_nonneg Q P]
  choose Q o tri using fun i => IsTri.cone (f i)
  have kept {x a b} {s : I → (W.T a ⟶ W.T b)} (m : x ∈ own K.toMod) (t : Tracks ℓ θ x (oper φ s)) :
      ∀ᶠ i in 𝒱, (σ.rankFn 0).r (f i ≫ W.act M (s i) ≫ o i) ≤ 3 * e * σ.rk 0 (W.total M) := by
    refine ((lim_pullback φ bdd bdd (fun i => f i ≫ W.act M (s i)) tri).2.eventually_le_const (u := 3 * e) ?_).mono (by simp [div_le_iff₀ mp])
    rw [← φ.img_sub]
    refine lt_of_le_of_lt (b := 2 * e + 2 * θ) (a := exc (img (oper φ s) _) _) ?_ (by linarith)
    grw [excess_triangle₄ _ (ℓ (img x Y)), excess_triangle₄ (ℓ _) (ℓ Y), h.excessMapLeAdd, excess_eq_zero₂.2 (keeps x m), excess_le_dist₂, excess_le_dist₂, dist_comm, image t, close]
    linarith
  have all a b : ∀ᶠ i in 𝒱, ∀ s ∈ W.sec a b, (σ.rankFn 0).r (f i ≫ W.act M s ≫ o i) ≤ 3 * e * σ.rk 0 (W.total M) := by
    have worst (P : W.sec a b → Prop) : ∃ s, P s → ∀ s, P s := by by_contra! h; exact (h 0).2.elim fun s n => n (h s).1
    choose s h using fun i => worst fun s => (σ.rankFn 0).r (f i ≫ W.act M s.1 ≫ o i) ≤ 3 * e * σ.rk 0 (W.total M)
    obtain ⟨x, m, t⟩ := sec a b _ (s · |>.2)
    exact (kept m t).mono fun i l s m => h i l ⟨s, m⟩
  have row a : Tendsto (fun i => (σ.rankFn 0).r (f i ≫ W.act M (𝟙 (W.T a))) / σ.rk 0 (W.total M)) 𝒱 (𝓝 (rk (img (oper φ fun _ => 𝟙 (W.T a)) (φ.sub f)))) :=
    φ.img_sub _ f ▸ φ.tendsto bdd _
  have growth := ((row W.last).sub ((row W.first).const_mul K.l)).eventually_le_const (u := rk (img K.q Y) - K.l * rk (img K.p Y) + 8 * e) <| by
    linarith [(abs_le.1 (rank q)).2, mul_le_mul_of_nonneg_left (abs_le.1 (rank p)).1 K.l_mem.1, mul_le_mul_of_nonneg_left K.l_mem.2 pos.le]
  generalize rk (img K.q Y) - K.l * rk (img K.p Y) = g at *
  obtain ⟨B, b⟩ : ∃ B : I → W.Good M, ∀ᶠ i in 𝒱, _ := Eventually.choice <|
    ((eventually_all.2 fun a => eventually_all.2 (all a)).and ((kept K.p_mem p).and growth)).mono (q := fun i => ∃ B : W.Good M,
      W.tilt K.l B.obj + γ * σ.rk 0 (W.total M) ≤ (g + γ + 53 * e) * σ.rk 0 (W.total M) ∧ (σ.rankFn 0).r (W.rows B.ι ≫ o i) +
        (σ.rankFn 0).r (f i ≫ W.rows B.p) ≤ spread J β size * ((g + γ + 53 * e) * σ.rk 0 (W.total M))) fun i ⟨all, head, growth⟩ => by
      have rp : 0 < 3 * e * σ.rk 0 (W.total M) := by positivity
      obtain ⟨x, m, B, -, -, first, last⟩ := exists_made_round (𝔽 := .all _) trivial (fun _ _ => trivial) trivial (tri i) (C := .whole reg) trivial rp
      have zero : W.rows (Good.whole reg).p = 0 := biproduct.hom_ext _ _ fun _ => (Functor.map_isZero _ (isZero_zero D)).eq_of_tgt ..
      grw [all _ _ x m] at first last
      rw [zero, comp_zero, comp_zero, (σ.rankFn 0).zero] at first
      rw [← mul_div_assoc, ← sub_div, div_le_iff₀ mp] at growth
      exact ⟨B, True.near_of_rows reg ⟨hl, K.l_mem.2⟩ (fun C => by linarith [(le_div_iff₀ mp).1 (low C)]) (tri i) rp all head
        (by linarith) (by linarith) (by linarith)⟩
  refine ⟨B, b.mono fun _ h => (div_le_iff₀ mp).2 (by linarith [h.1]), (dist_triangle ..).trans (add_le_add close ?_)⟩
  refine le_of_tendsto ((lim_pullback φ (bdd_total reg B) bdd (fun i => W.rows (B i).ι) tri).2.add
    (lim_pullback φ bdd (bdd_total reg B) f fun i => W.isTri_rows (B i).tri).2) (b.mono fun _ h => ?_) |>.trans' (by rw [dist_eq_excess_add_excess, add_comm]; rfl)
  rw [← add_div, div_le_iff₀ mp]; linarith [h.2]

end NearMap
end FormsAsCovers.Labels
