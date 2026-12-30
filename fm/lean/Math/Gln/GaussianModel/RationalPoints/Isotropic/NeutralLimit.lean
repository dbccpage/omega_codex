import Gln.GaussianModel.RationalPoints.Isotropic.StageHeights
import Gln.GaussianModel.Foundations.Limit.Slopes

noncomputable section
namespace GaussianFoundations.Points.Isotropic
open Lin.Sub Filter Topology
variable {L L' : Lin} [World L] [World L'] {I ι κ : Type} [Finite ι] [Finite κ] {J : I → Type} [∀ n, Fintype (J n)] {𝒰 : Ultrafilter I} {K : Class L}

abbrev CopyLimit (𝒰 : Ultrafilter I) (L L' : Lin) [World L] [World L'] := EquivariantLimit 𝒰 (fun _ => L) (fun _ => 1) L'

variable (L J) in
structure Atlas where
  chart (n : I) : Chart L (J n)
  (aux sites : Set Site)
  countable : sites.Countable
  aux_eq (n) : (chart n).aux = aux
  sites_eq (n) : (chart n).sites = sites

variable (𝒰) in
structure NeutralLimit (W : ∀ n, Pieces L (J n)) : Prop where
  size : Tendsto (fun n => (W n).size) 𝒰 (𝓝 1)
  defect : Tendsto (fun n => (W n).defect) 𝒰 (𝓝 0)

namespace Atlas
variable (A : Atlas L J) (Λ : CopyLimit 𝒰 L L') (W : ∀ n, Pieces L (J n))

variable (𝒰 K) in
structure Fits : Prop extends NeutralLimit 𝒰 W where
  fits : ∃ ε : I → ℝ, Tendsto ε 𝒰 (𝓝 0) ∧ ∀ n, (A.chart n).Fits K (W n) (ε n)

structure To (X : ∀ n, J n → L.Sub ι) (Y : L'.Sub ι) : Prop where
  has (n) : (W n).Has (On A.auxᶜ) (X n)
  lim : Λ.To (fun n => (A.chart n).pull (X n)) Y

structure Best (X : ∀ n, J n → L.Sub ι) (Y : L'.Sub ι) : Prop extends A.To Λ W X Y where
  isBundleEntry₂ (n j) : Bdl (X n j)
  tendsto_ht : Tendsto (fun n => (W n).ht (X n)) 𝒰 (𝓝 (ht Y))

variable {A Λ W} {X X' : ∀ n, J n → L.Sub ι} {Y Y' : L'.Sub ι} {Z : I → L.Sub ι} {C : ℝ} {S : Set Site}

theorem To.off (t : A.To Λ W X Y) (n j) : On (A.chart n).auxᶜ (X n j) := A.aux_eq n ▸ (t.has n).3 j
theorem To.unique (t : A.To Λ W X Y) (t' : A.To Λ W X Y') : Y = Y' := t.lim.unique t'.lim
theorem To.le (t : A.To Λ W X Y) (t' : A.To Λ W X' Y') (l : X ≤ X') : Y ≤ Y' := t.lim.le t'.lim fun n => Chart.pull_mono _ (l n)
theorem To.has_on_inf_bundle (t : A.To Λ W X Y) (b : ∀ n j, Bdl (X n j)) (n) : (W n).Has (On A.auxᶜ ⊓ Bdl) (X n) :=
  ⟨(t.has n).1, (t.has n).2, fun j => ⟨(t.has n).3 j, b n j⟩⟩

theorem To.inf (t : A.To Λ W X Y) (t' : A.To Λ W X' Y') : A.To Λ W (fun n => X n ⊓ X' n) (Y ⊓ Y') :=
  ⟨fun n => (t.has n).inf (t'.has n), by simpa only [Chart.pull_inf _ (t.off _) (t'.off _)] using t.lim.inf t'.lim⟩

theorem To.mem {P : Class L} (t : A.To Λ W X Y) (a : ∀ n, (A.chart n).ChartInClasses P P) (x : ∀ n j, P (X n j)) : Λ.cls (fun _ => P) Y :=
  ⟨_, t.lim, fun n => Chart.pull_mem _ (a n) (x n)⟩

theorem To.on (t : A.To Λ W X Y) (l : A.sites ⊆ S) (x : ∀ n j, On S (X n j)) : On S Y :=
  Λ.on_of_to t.lim fun n => Chart.pull_mem _ (Chart.in_on _ (A.sites_eq n ▸ l)) (x n)

namespace Fits
variable (h : A.Fits 𝒰 K W)
include h

theorem on (n) : (W n).StageInClass (On (A.sites \ A.aux)) := A.aux_eq n ▸ A.sites_eq n ▸ (h.fits.choose_spec.2 n).on
theorem off (n) : (W n).StageInClass (On A.auxᶜ) := (h.on n).mono fun _ _ _ o => On.mono o fun _ m => m.2

theorem tendsto_sub (x : ∀ n, (W n).Has (On A.auxᶜ) (X n)) : Tendsto (fun n => rk ((A.chart n).pull (X n)) - (W n).exc (X n) (W n).bot) 𝒰 (𝓝 0) :=
  let ⟨_, e, f⟩ := h.fits
  squeeze_zero_norm (fun n => (f n).abs_rk_le (A.aux_eq n ▸ (x n).3) (x n).1 (x n).2)
    (by simpa using ((e.const_mul 2).add (h.size.sub_const 1).abs).const_mul (Nat.card ι : ℝ))

theorem tendsto_rk (t : A.To Λ W X Y) : Tendsto (fun n => (W n).exc (X n) (W n).bot) 𝒰 (𝓝 (rk Y)) := by
  simpa using t.lim.tendsto_rk.sub (h.tendsto_sub t.has)

theorem tendsto_excess₂ (t : A.To Λ W X Y) (t' : A.To Λ W X' Y') : Tendsto (fun n => (W n).exc (X n) (X' n)) 𝒰 (𝓝 (exc Y Y')) :=
  excess_eq_rank_sub_rank_inf₂ Y Y' ▸ ((h.tendsto_rk t).sub (h.tendsto_rk (t.inf t'))).congr fun n => by
    rw [← (W n).excess_add₂ ((t.inf t').has n).1 inf_le_left]; simp [Pieces.exc, excess_eq_rank_sub_rank_inf₂]

theorem tendsto_dist (t : A.To Λ W X Y) (t' : A.To Λ W X' Y') : Tendsto (fun n => (W n).dist (X n) (X' n)) 𝒰 (𝓝 (dist Y Y')) := by
  simpa only [Pieces.dist_eq, dist_eq_excess_add_excess] using (h.tendsto_excess₂ t t').add (h.tendsto_excess₂ t' t)

theorem eventually_dist {δ : ℝ} (p : 0 < δ) : ∀ᶠ n in 𝒰, ∀ {X X' : _ → L.Sub ι}, (W n).Has (On A.auxᶜ) X → (W n).Has (On A.auxᶜ) X' →
    dist ((A.chart n).pull X) ((A.chart n).pull X') ≤ (W n).dist X X' + δ := by
  obtain ⟨ε, e, f⟩ := h.fits
  filter_upwards [(e.const_mul (2 * Nat.card ι : ℝ)).eventually_le_const (u := δ) (by simpa)] with n l X X' x x'
  rw [← A.aux_eq n] at x x'
  rw [dist_eq_excess_add_excess, Pieces.dist_eq]; linarith [(f n).exc_pull_le₂ x.3 x'.3 x.1, (f n).exc_pull_le₂ x'.3 x.3 x'.1]

theorem congr (t : A.To Λ W X Y) (x : ∀ n, (W n).Has (On A.auxᶜ) (X' n)) (d : Tendsto (fun n => (W n).dist (X' n) (X n)) 𝒰 (𝓝 0)) : A.To Λ W X' Y :=
  ⟨x, t.lim.congr_dist <| Metric.tendsto_nhds.2 fun δ p => by
    filter_upwards [h.eventually_dist (ι := ι) (half_pos p), d.eventually_lt_const (half_pos p)] with n a b
    simpa using (a (x n) (t.has n)).trans_lt (by linarith)⟩

theorem top : A.To Λ W (fun n => (W n).top) (⊤ : L'.Sub ι) :=
  let ⟨_, e, f⟩ := h.fits
  ⟨fun n => (h.off n).has_top, Λ.to_top.congr_dist <| squeeze_zero (by simp)
    (fun n => by simpa [dist_eq_excess_add_excess, excess_eq_zero₂.2] using (f n).exc_top_pull_le (ι := ι)) (by simpa using e.const_mul (Nat.card ι : ℝ))⟩

theorem of_le (t : Λ.To Z Y) (l : ∀ n, Z n ≤ (A.chart n).pull (X n)) (o : ∀ n j, On A.auxᶜ (X n j)) (x : ∀ n, (W n).Has (On A.auxᶜ) (X' n))
    (l' : ∀ n, X n ⊓ (W n).top ≤ X' n) (r : Tendsto (fun n => (W n).exc (X' n) (W n).bot) 𝒰 (𝓝 (rk Y))) : A.To Λ W X' Y := by
  have u := t.inf h.top.lim
  rw [inf_top_eq] at u
  have := ((h.tendsto_sub x).add r).sub u.tendsto_rk
  refine ⟨x, u.congr_dist (.congr (fun n => ?_) (by simpa using this))⟩
  rw [dist_comm, dist_of_le]
  grw [← Chart.pull_mono _ (l' n), Chart.pull_inf _ (A.aux_eq n ▸ o n) ((h.top (Λ := Λ)).off n), l]

theorem of_le' (t : Λ.To Z Y) (l : ∀ n, Z n ≤ (A.chart n).pull (X n)) (x : ∀ n, (W n).Has (On A.auxᶜ) (X n))
    (r : Tendsto (fun n => (W n).exc (X n) (W n).bot) 𝒰 (𝓝 (rk Y))) : A.To Λ W X Y := h.of_le t l (fun n => (x n).3) x (fun _ => inf_le_left) r

theorem bot : A.To Λ W (fun n => (W n).bot) (⊥ : L'.Sub ι) := h.of_le' Λ.to_bot (by simp) (fun n => (h.off n).has_bot) (by simp [Pieces.exc_eq_zero_of_le₃])

theorem sup (t : A.To Λ W X Y) (t' : A.To Λ W X' Y') : A.To Λ W (fun n => X n ⊔ X' n) (Y ⊔ Y') := by
  refine h.of_le' (t.lim.sup t'.lim) (fun n => sup_le (Chart.pull_mono _ le_sup_left) (Chart.pull_mono _ le_sup_right)) (fun n => (t.has n).sup (t'.has n)) ?_
  simp only [← (W _).excess_add₂ (t'.has _).1 le_sup_right]
  simpa [Pieces.exc, exc] using (h.tendsto_excess₂ t t').add (h.tendsto_rk t')

theorem comap (t : A.To Λ W X Y) (f : Mat κ ι) : A.To Λ W (fun n j => (X n j).comap f ⊓ (W n).top j) (Y.comap f) :=
  ⟨fun n => (t.has n).comap (h.off n) f, inf_top_eq (Y.comap f) ▸ ((t.lim.comap f).inf h.top.lim).congr (.of_forall fun n => by
    rw [← Chart.pull_comap _ (t.off n), ← Chart.pull_inf _ (fun j => (On _).comap (t.off n j)) ((h.top (Λ := Λ)).off n)]; rfl)⟩

theorem map (t : A.To Λ W X Y) (f : Mat ι κ) : A.To Λ W (fun n j => (X n j).map f ⊔ (W n).bot j) (Y.map f) := by
  have x n := (t.has n).map (h.off n) f
  have e {L : Lin} [World L] (X : L.Sub ι) B : exc (X.map f) B = exc X (B.comap f) := by
    have := rk_exact f (X ⊓ B.comap f)
    rw [map_inf_comap, inf_assoc, inf_eq_right.2 (comap_mono f bot_le)] at this
    linarith [rk_exact f X, excess_eq_rank_sub_rank_inf₂ (X.map f) B, excess_eq_rank_sub_rank_inf₂ X (B.comap f)]
  refine h.of_le' (t.lim.map f) (fun n => ?_) x ?_
  · rw [map_le_iff, ← Chart.pull_comap _ (A.aux_eq n ▸ (x n).3)]; exact Chart.pull_mono _ fun j => map_le_iff.1 le_sup_left
  rw [← excess_bot₂, e]
  refine (h.tendsto_excess₂ t (h.comap h.bot f)).congr fun n => Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [excess_eq_rank_sub_rank_inf₂, inf_comm _ ((W n).top j), ← inf_assoc, inf_eq_left.2 ((t.has n).2 j), ← excess_eq_rank_sub_rank_inf₂, ← e]; simp [exc]

theorem outside (t : Λ.To Z Y) (o : ∀ n, On A.sitesᶜ (Z n)) : A.To Λ W (fun n j => Z n ⊓ (W n).top j ⊔ (W n).bot j) Y := by
  have off n (_ : J n) : On A.auxᶜ (Z n) := On.mono (o n) (by simpa [A.aux_eq, A.sites_eq] using (A.chart n).subset)
  refine h.of_le (X := fun n _ => Z n) t (fun n x m => mem_inter.2 fun p => Lin.Map.preimage_mono _ le_sup_left ?_) off
    (fun n => (h.off n).has_induced (off n)) (fun _ _ => le_sup_left) (.congr (fun n => ?_) (by simpa using h.size.mul t.tendsto_rk))
  · exact le_preimage_along (On.indep_compl (A.sites_eq n ▸ (A.chart n).on_f p) (o n)) m
  simp only [Pieces.size, Pieces.exc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have i {Q : L.Sub Unit} (q : On (A.sites \ A.aux) Q) := (On.indep_compl (On.mono q Set.sdiff_subset) (o n)).symm
  rw [excess_of_ge₂ le_sup_right, excess_of_ge₂ ((W n).subq j).3, sup_comm, Pieces.bot, Pieces.top, rk_layer_pow (i (h.on n j).2) (i (h.on n j).1) ((W n).subq j).3, rk_pow]
  ring

theorem eventually_near {δ : ℝ} (p : 0 < δ) : ∀ᶠ n in 𝒰, ∀ {X X' : _ → L.Sub ι}, (W n).Has (On A.auxᶜ ⊓ Bdl) X → (W n).Has (On A.auxᶜ) X' →
    ∃ Z, Bdl Z ∧ dist Z ((A.chart n).pull X') ≤ (W n).dist X X' + δ ∧ ht Z ≤ (W n).ht X + δ := by
  obtain ⟨ε, e, f⟩ := h.fits
  filter_upwards [h.eventually_dist (ι := ι) (half_pos p), (e.const_mul (Nat.card ι : ℝ)).eventually_le_const (u := δ / 2) (by simpa),
    ((h.defect.add (e.mul (h.size.const_add 1))).const_mul (Nat.card ι : ℝ)).eventually_le_const (u := δ) (by simpa)] with n a b c X X' x x'
  obtain ⟨D, k⟩ := (f n).exists_cut ι
  obtain ⟨u, v, w, -⟩ := k (X := X) (by rwa [A.aux_eq])
  exact ⟨_, u, by grw [dist_triangle _ ((A.chart n).pull X), a (x.mono inf_le_left) x']; linarith, by linarith⟩

theorem exists_to (x : ∀ n, (W n).Has (On A.auxᶜ ⊓ Bdl) (X n)) (s : S.Countable) (o : ∀ n j, On S (X n j)) (b : ∀ᶠ n in 𝒰, (W n).ht (X n) ≤ C) :
    ∃ Y, A.To Λ W X Y :=
  (Λ.exists_lim_of_on (s.union A.countable) (fun n => Chart.pull_mem _ ((A.chart n).in_on (by simp [A.sites_eq])) fun j => On.inl (o n j)) fun δ p =>
    ⟨C + δ, by
      filter_upwards [h.eventually_near (ι := ι) p, b] with n a b
      exact (a (x n) ((x n).mono inf_le_left)).imp fun Z z => ⟨z.1, by simpa using z.2.1, by linarith [z.2.2]⟩⟩).imp
    fun _ t => ⟨fun n => (x n).mono inf_le_left, t⟩

theorem ht_le_of_near (t : A.To Λ W X Y)
    (k : ∀ δ > 0, ∀ᶠ n in 𝒰, ∃ Z, (W n).Has (On A.auxᶜ ⊓ Bdl) Z ∧ (W n).dist Z (X n) ≤ δ ∧ (W n).ht Z ≤ C + δ) : Bdl Y ∧ ht Y ≤ C :=
  (Λ.ht_le_iff t.lim).2 fun δ p => by
    filter_upwards [h.eventually_near (ι := ι) (half_pos p), k _ (half_pos p)] with n a ⟨Z, z, d, l⟩
    exact (a z (t.has n)).imp fun Z z => ⟨z.1, by linarith [z.2.1], by linarith [z.2.2]⟩

theorem ht_le {a : I → ℝ} (t : A.To Λ W X Y) (b : ∀ n j, Bdl (X n j)) (l : ∀ᶠ n in 𝒰, (W n).ht (X n) ≤ a n) (e : Tendsto a 𝒰 (𝓝 C)) : Bdl Y ∧ ht Y ≤ C :=
  h.ht_le_of_near t fun δ p => by
    filter_upwards [l, e.eventually_le_const (lt_add_of_pos_right C p)] with n l k using ⟨_, t.has_on_inf_bundle b n, by simp [p.le], l.trans k⟩

theorem eventually_lt (t : A.To Λ W X Y) (b : ∀ n j, Bdl (X n j)) (l : C < ht Y) : ∀ᶠ n in 𝒰, C < (W n).ht (X n) := by
  by_contra! n; exact (h.ht_le t b n tendsto_const_nhds).2.not_gt l

variable [Unbounded (𝒰 : Filter I)]

instance : Λ.Diagonal := ⟨inferInstance⟩

theorem exists_best (t : A.To Λ W X Y) (b : ∀ n j, Bdl (X n j)) (l : ∀ᶠ n in 𝒰, (W n).ht (X n) ≤ C) : ∃ X', A.Best Λ W X' Y := by
  let s := {m | ∃ δ > 0, ∀ᶠ n in 𝒰, ∀ Z, (W n).Has (On A.auxᶜ ⊓ Bdl) Z → (W n).dist Z (X n) ≤ δ → m ≤ (W n).ht Z}
  have ne : -1 ∈ s := ⟨1, one_pos, ((h.defect.const_mul (Nat.card ι : ℝ)).eventually_le_const (u := 1) (by simp)).mono fun n l Z z _ => by
    linarith [z.h0_top_le.1, z.h0_top_le.2]⟩
  have bdd : BddAbove s := ⟨C, fun m ⟨δ, p, k⟩ => (k.and l).exists.elim fun n k => (k.1 _ (t.has_on_inf_bundle b n) (by simp [p.le])).trans k.2⟩
  have _ n : Nonempty {Z : _ → L.Sub ι // (W n).Has (On A.auxᶜ ⊓ Bdl) Z} := ⟨_, t.has_on_inf_bundle b n⟩
  obtain ⟨U, u⟩ := exists_diagonal_pos (l := (𝒰 : Filter I))
    (p := fun δ n (Z : {Z // (W n).Has (On A.auxᶜ ⊓ Bdl) Z}) => (W n).dist Z.1 (X n) ≤ δ ∧ (W n).ht Z.1 ≤ sSup s + δ) (fun δ p => by
      by_contra! k
      linarith [le_csSup bdd (a := sSup s + δ) ⟨δ, p, k.mono fun n k Z z d => (k ⟨Z, z⟩ d).le⟩])
    fun _ l k => ⟨k.1.trans l, by linarith [k.2]⟩
  have bU n j := ((U n).2.3 j).2
  have tU := h.congr t (fun n => (U n).2.mono inf_le_left) <| Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun δ p =>
    (u δ p).mono fun n k => by simpa [abs_of_nonneg (Pieces.dist_nonneg ..)] using k.1
  suffices sSup s ≤ ht Y from ⟨_, tU, bU, tendsto_order.2 ⟨fun _ => h.eventually_lt tU bU, fun a l =>
    (u _ (half_pos (sub_pos.2 l))).mono fun n k => by linarith [k.2]⟩⟩
  refine le_of_forall_pos_le_add fun η p => ?_
  obtain ⟨m, ⟨δ, q, low⟩, lm⟩ := exists_lt_of_lt_csSup ⟨_, ne⟩ (show sSup s - η / 8 < _ by linarith)
  obtain ⟨w, w₀, w₁⟩ := ((eventually_ge_atTop 0).and ((tendsto_id.atTop_mul_const (half_pos q)).eventually_ge_atTop (sSup s + η + 1))).exists
  obtain ⟨Z, z⟩ := Λ.exists_best (h.ht_le t b l tendsto_const_nhds).1
  obtain ⟨ε, e, f⟩ := h.fits
  have lim := (z.tendsto_ht.add ((e.const_mul (Nat.card ι : ℝ)).mul ((h.size.const_add 1).add_const (2 * w)))).add
    (((h.tendsto_rk tU).sub (z.lim.tendsto_rk.sub ((z.lim.tendsto_excess₂ tU.lim).const_mul 2))).const_mul w)
  obtain ⟨n, a, ⟨d, -⟩, ⟨-, r⟩, low, c⟩ := ((lim.eventually_le_const (u := ht Y + η / 8) (by simpa)).and <| (u _ (half_pos q)).and <|
    (u (η / 8) (by positivity)).and <| low.and ((h.defect.const_mul (Nat.card ι : ℝ)).eventually_le_const (u := 1) (by simp))).exists
  have := (U n).2.tails (h.off n) (η := η / 4) w₀ (by positivity) (le_trans (by linarith) w₁) fun V v k => by
    linarith [low V v (((W n).dist_triangle V (U n).1 _).trans (by linarith))]
  linarith [(f n).le_ht (tU.off n) (U n).2.1 (U n).2.2 (bU n) (z.bdl n) w₀, low _ (U n).2 (by linarith)]

theorem ht_le_iff {B : ℝ} (t : A.To Λ W X Y) (b : ∀ n j, Bdl (X n j)) (l : ∀ᶠ n in 𝒰, (W n).ht (X n) ≤ B) :
    ht Y ≤ C ↔ ∀ δ > 0, ∀ᶠ n in 𝒰, ∃ Z, (W n).Has (On A.auxᶜ ⊓ Bdl) Z ∧ (W n).dist Z (X n) ≤ δ ∧ (W n).ht Z ≤ C + δ := by
  refine ⟨fun k δ p => ?_, fun k => (h.ht_le_of_near t k).2⟩
  obtain ⟨U, u⟩ := h.exists_best t b l
  filter_upwards [(h.tendsto_dist u.toTo t).eventually_le_const (u := δ) (by simpa), u.tendsto_ht.eventually_le_const (u := C + δ) (by linarith)]
    with n x y using ⟨_, u.has_on_inf_bundle u.isBundleEntry₂ n, x, y⟩

theorem tendsto_h0 (t' : A.Best Λ W X' Y') (t : A.Best Λ W X Y) (l : X' ≤ X) (s : S.Countable) (o' : ∀ n j, On S (X' n j)) (o : ∀ n j, On S (X n j))
    (w : ℝ) : Tendsto (fun n => (W n).h0 (X' n) (X n) w) 𝒰 (𝓝 (h0 Y' Y w)) := by
  obtain ⟨ε, e, f⟩ := h.fits
  choose D k using fun n => (f n).exists_cut ι
  simp only [A.aux_eq] at k
  have best {X Y} (t : A.Best Λ W X Y) : Λ.Best (fun n => (A.chart n).pull (X n) ⊓ D n) Y := by
    have k n := k n (t.has_on_inf_bundle t.isBundleEntry₂ n)
    have u := t.lim.congr_dist (squeeze_zero (by simp) (fun n => (k n).2.1) (by simpa using e.const_mul (Nat.card ι : ℝ)))
    refine ⟨u, fun n => (k n).1, tendsto_order.2 ⟨fun a l => ?_, fun a l => ?_⟩⟩
    · by_contra! n; exact (u.ht_le (n.mono fun n x => ⟨(k n).1, x⟩)).2.not_gt l
    · exact ((t.tendsto_ht.add ((h.defect.add (e.mul (h.size.const_add 1))).const_mul (Nat.card ι : ℝ))).eventually_lt_const (u := a) (by simpa)).mono
        fun n x => by linarith [(k n).2.2.1]
  refine tendsto_order.2 ⟨fun a p => ?_, fun a p => ?_⟩
  · filter_upwards [((Λ.tendsto_h0 (best t') (best t) (fun n => inf_le_inf_right _ (Chart.pull_mono _ (l n))) (tendsto_const_nhds (x := w))).sub
      (e.mul (h.tendsto_excess₂ t.toTo t'.toTo))).eventually_const_lt (u := a) (by simpa)] with n x
    rw [one_mul] at x; linarith [(k n (t'.has_on_inf_bundle t'.isBundleEntry₂ n)).2.2.2 w (t.has_on_inf_bundle t.isBundleEntry₂ n) (l n)]
  by_contra! n
  have has {X} {Y : L'.Sub ι} (t : A.Best Λ W X Y) (o : ∀ n j, On S (X n j)) n : (W n).Has (On (A.auxᶜ ∩ S) ⊓ Bdl) (X n) :=
    ⟨(t.has n).1, (t.has n).2, fun j => ⟨On.inter ((t.has n).3 j) (o n j), t.isBundleEntry₂ n j⟩⟩
  choose U u l₁ l₂ q using fun n => (has t' o' n).exists_step (has t o n) (l n) w
  obtain ⟨V, v⟩ := h.exists_to (Λ := Λ) (fun n => (u n).mono fun _ _ _ m => ⟨On.mono m.1 Set.inter_subset_left, m.2⟩) s
    (fun n j => On.mono ((u n).3 j).1 Set.inter_subset_right) (C := ht Y' + |w| * exc Y Y' + 1 - a) (by
      filter_upwards [n, (t'.tendsto_ht.add ((h.tendsto_excess₂ t.toTo t'.toTo).const_mul |w|)).eventually_le_const (lt_add_one _)] with n x y
      nlinarith [q n, (W n).excess_add₂ (l₁ n) (l₂ n), (W n).excess_nonneg₆ (X n) (U n), (W n).excess_nonneg₆ (U n) (X' n), le_abs_self w, abs_nonneg w])
  have r := h.ht_le v (fun n j => ((u n).3 j).2) (n.mono fun n x => by linarith [q n])
    ((t'.tendsto_ht.add ((h.tendsto_excess₂ v t'.toTo).const_mul w)).sub_const a)
  linarith [le_h0 ⟨(best t').finiteHeight_of_best, (best t).finiteHeight_of_best, t'.le t.toTo l⟩ r.1 (t'.le v l₁) (v.le t.toTo l₂) w, excess_of_ge₂ (t'.le v l₁) ▸ r.2]

end Fits
end Atlas
end GaussianFoundations.Points.Isotropic
