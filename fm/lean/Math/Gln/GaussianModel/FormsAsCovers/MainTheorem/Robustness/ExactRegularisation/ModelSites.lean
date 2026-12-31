import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.SiteRegrouping
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.SiteConstants

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open CategoryTheory Limits GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety RamanujanBound Tests.Filtration MulOpposite
open Grand.Limit (Divisors IsConvex)
open Summit.Model.Over (IsOver mul)
open Transport.Frame (rowsOf irreg)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M N : Y.Mod H} {a b c : Deg H}

variable (Y H) in
def constHom : (ℕ → UltraPower Y.K late) →+* Y.all.Alg H := .mk'
  ⟨⟨fun c => Y.all.of 0 (Y.const c), by simp only [map_one, of_one]⟩, fun a b => (congrArg _ (map_mul ..)).trans (of_mul (g := 0) (g' := 0) (Y.const_mem_sec a) (Y.const_mem_sec b) (add_zero _))⟩
  fun a b => (congrArg (Y.all.of 0) (map_add ..)).trans (of_add (g := 0) (Y.const_mem_sec a) (Y.const_mem_sec b))

theorem move_mem (J) {s D} (m : s ∈ Y.all.sec D) : (move J <| s ·) ∈ Y.all.sec D :=
  let ⟨g, e⟩ := Transport.exists_copy J (Set.countable_range s); Set.mem_of_eq_of_mem (funext fun n => e _ ⟨n, rfl⟩) (Y.hasSwaps.copy g m)

variable (Y H) in
abbrev moveMap (J : Site ↪ Site) : Y.all.Map Y.all H H := ⟨.id _, (moveHom J).compLeft ℕ, move_mem J⟩

variable (e : Site ↪ Site)

variable (Y H) in
def constOn : (ℕ → lying (UltraPower Y.K late) (.range e)) →+* Y.all.Alg H := (constHom Y H).comp ((Subring.subtype _).compLeft ℕ)

theorem constOn_mem (c : (constOn Y H e).range) : c.1 ∈ Y.all.deg H 0 := c.2.choose_spec ▸ of_mem ..

theorem exists_conj [Finite ι] (J) (s : ι → Y.all.Alg H) (h : ∀ i, ∃ g, s i ∈ Y.all.deg H g) :
    ∃ θ : (constOn Y H e).rangeˣ, ∀ i, θ.1.1 * s i * θ⁻¹.1.1 = (moveMap Y H (inside e J)).alg (s i) := by
  choose g h using h; choose t m eq using fun i => exists_of (h i)
  choose θ k using fun n => exists_reindexSites (K := UltraPower Y.K late) e J (t · n)
  refine ⟨(MulEquiv.piUnits.symm θ).map (constOn Y H e).rangeRestrict.toMonoidHom, fun i => ?_⟩
  have n : Y.const (θ · |>.1.1) * t i ∈ Y.all.sec (g i) := by simpa using Y.all.mul (Y.const_mem_sec _) (m i)
  rw [← eq, (moveMap ..).alg_of (m i)]
  refine .trans ?_ (congrArg (Y.all.of (g i)) (show Y.const (θ · |>.1.1) * t i * Y.const (fun n => (θ n)⁻¹.1.1) = _ from funext fun n => (k n i).symm))
  rw [of_mul (g' := 0) n (Y.const_mem_sec _) (add_zero _), of_mul (g := 0) (Y.const_mem_sec _) (m i) (zero_add _)]; rfl

theorem commute_moveMap {J J' s} (m : s ∈ Y.all.sec a) (h : ∀ n x, Commute (move J (s n)) (move J' x)) (x) : Commute ((moveMap Y H J).alg (Y.all.of a s)) ((moveMap Y H J').alg x) := by
  induction x using DirectSum.Decomposition.inductionOn (Y.all.deg H) with
  | zero => simp
  | add _ _ a b => exact map_add (moveMap Y H J').alg .. ▸ a.add_right b
  | homogeneous x =>
    obtain ⟨u, n, e⟩ := exists_of x.2
    have l := move_mem J' n; have k := move_mem J m
    rw [← e, (moveMap Y H J').alg_of n, (moveMap Y H J).alg_of m]
    exact (of_mul k l rfl).symm.trans (.trans (congrArg _ (funext fun n => h n (u n))) (of_mul l k (add_comm ..)))

variable (Y H) in
def sitesOn : Sites (Y.all.deg H) where
  map := (moveMap Y H (inside e TestsBoundedBy.even)).alg
  mem := (moveMap ..).alg_mem _ _
  fix z := by
    classical
    rw [← DirectSum.sum_support_decompose (Y.all.deg H) z.1, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    obtain ⟨θ, k⟩ := exists_conj e TestsBoundedBy.even (fun _ : Unit => (DirectSum.decompose (Y.all.deg H) z.1 g).1) fun _ => ⟨g, SetLike.coe_mem _⟩
    rw [← k (), (Transport.Frame.commute_decompose (𝒜 := Y.all.deg H) (constOn_mem e θ.1) (Subring.mem_center_iff.1 z.2 θ.1.1) g).eq, mul_assoc, ← Subring.coe_mul, θ.mul_inv]
    exact mul_one _
  fresh {_ s} _ m := by
    obtain ⟨θ, k⟩ := exists_conj (.refl _) (e.trans (inside e TestsBoundedBy.odd)) (fun _ : Unit => s) fun _ => ⟨_, m⟩
    refine ⟨θ.1.1, constOn_mem .., θ⁻¹.1.1, constOn_mem .., congrArg Subtype.val θ.mul_inv, congrArg Subtype.val θ.inv_mul, k () ▸ ?_⟩
    obtain ⟨t, n, rfl⟩ := exists_of m
    exact commute_moveMap n fun n => commute_inside e ((lies_move _ (Nominal.lies (t n))).mono fun _ ⟨s, _, h⟩ => ⟨e s, ⟨s, rfl⟩, (inside_apply (.refl _) (e.trans _) s).symm.trans h⟩)
  consts := (constOn Y H e).range
  zero := constOn_mem e
  units μ _ _ _ := (Transport.Toeplitz.nonempty_units X.k μ).map ((constOn Y H e).rangeRestrict.comp ((Pi.constRingHom ..).comp
    (((moveHom e).codRestrict (lying _ (.range e)) fun c => (lies_move e (Nominal.lies c)).mono (Set.image_subset_range ..)).comp ((UltraPower.diag late).comp Y.change.j).toRingHom))).comp
  even := exists_conj e _
  odd s := (exists_conj e TestsBoundedBy.odd (s · |>.1) fun _ => ⟨_, constOn_mem ..⟩).imp fun θ k i => by
    obtain ⟨c, h⟩ := (s i).2
    rw [k, ← h]; exact commute_moveMap (a := 0) (Y.const_mem_sec _) fun n => commute_inside e (lies_move _ ((emb ..).lies_iff.2 (c n).2))

variable (Y H) in
abbrev sites := sitesOn Y H (.refl _)

theorem forall_consts {p : Y.all.Alg H → Prop} : (∀ c : (sitesOn Y H e).consts, p c) ↔ ∀ c, (∀ n, Lies (.range e) (c n)) → p (Y.all.of 0 (Y.const c)) :=
  (constOn Y H e).rangeRestrict_surjective.forall.trans ⟨fun h c l => h fun n => ⟨c n, l n⟩, fun h c => h _ (c · |>.2)⟩

def regroupPermOn : 𝔖 := (exists_regroup (inside e TestsBoundedBy.even)).choose

theorem isOver_iff : IsOver M a ↔ OnField M a (constHom Y H) (UltraPower.mk late) := by simp only [IsOver, Summit.Model.Over.mul, sub_self]; rfl

variable (Y H) in
theorem areLayers_sites : AreLayers (Y.all.axes H) (sitesOn Y H e).toMoves fun k M a => OnField (K := Y.C) ((again (regroupPermOn e ^ k)).obj M) a (constHom Y H) (UltraPower.mk late) :=
  areLayers _ _ _ _ (UltraPower.mk_surjective _) fun c => ⟨(move (inside e TestsBoundedBy.even) <| c ·),
    ((moveMap ..).alg_of (g := 0) (Y.const_mem_sec c)).trans (congrArg (Y.all.of _) (funext fun n => (hom_move _ (emb ..) (c n)).symm)),
    by rw [← move_mk]; exact (exists_regroup _).choose_spec _, of_mem ..⟩

theorem scales_smooth {𝒮 : Sites (Y.all.deg H)} (γ) (F : List (Factor 𝒮.toMoves)) (E : Y.Cx H) : Transport.Frame.Scales 1 (smooth F E) (smoothRows γ F E) :=
  ⟨zero_le_one, fun _ _ _ _ a b x => (blockRank_again _ a b x).trans (one_mul _).symm, fun a => (elength_regroup ..).trans_ne (Transport.Frame.finite_rowsOf (smooth F E) a)⟩

end FormsAsCovers.Summit.Robustness.Exact
