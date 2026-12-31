import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ThinCells
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.SheafHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ApproximateSections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.CompositumFunctions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.ModelDomination

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near Model Model.Over
open Grand.Limit (Divisors)
open OpHom (ofFEmb)

local notation "I" => ℕ × ℕ × ℕ

section
variable {P P' : Type} [Divisors P] [Divisors P'] {d d' : ℕ} {X : Model P d} {X' : Model P' d'} {pull : (P → ℝ) → P' → ℝ} (f : X.Lower X' pull) (Y : X'.Over) {D U V : P → ℝ} {ε : ℝ}

theorem sec_under {s : Y.Ring} (m : s ∈ (f.under Y).all.sec D) : s ∈ Y.all.sec (pull D) := f.sec Y m

theorem cleared_under {N : Set Y.Fn} : (f.under Y).IsCleared ε U V N → Y.IsCleared ε (pull U) (pull V) N := by
  rintro ⟨_, ⟨σ, m, e⟩, y, a, b, h⟩
  refine ⟨_, ⟨σ, sec_under f Y m, e⟩, y, a, b, fun x i => ?_⟩
  obtain ⟨_, ⟨s, m, e⟩, z, k, sum⟩ := Submodule.mem_sup.1 (h x i)
  exact Submodule.mem_sup.2 ⟨_, ⟨s, sec_under f Y m, e⟩, z, k, sum⟩

theorem nearby_under (c : Grand.Limit.IsConvex D) : (f.under Y).nearby D ≤ Y.nearby (pull D) := by
  refine nearby_of_fractions (a := id) (f.isPull.convex c) fun U u V v ε p => ?_
  have first := f.isPull.convex X.isConvex_first
  obtain ⟨δ, l, u, v⟩ := (Eventually.and (Ioc_mem_nhdsGT (half_pos p)) ((eventually_mem_nearby (Divisors.unit_mem (zero_mem (Grand.Limit.units P'))) first u).and
    (eventually_mem_nearby (f.isPull.convex c) first v))).exists
  have mem {D W s} (w : W ∈ Y.nearby D) (m : s ∈ Y.all.sec D) : Y.fn s ∈ W := nearby_sec (l := pure s) (s := id) m w
  refine mem_of_superset ((hasBasis_nearby D).mem_of_mem l.1) ?_
  rintro (a : Y.Fn) ⟨(τ : Y.Ring), m, (b : Y.Ring), n, (large : _ ≤ ‖Y.fn τ‖), (small : ‖a * Y.fn τ - Y.fn b‖ ≤ _)⟩
  obtain ⟨r, e⟩ := OpField.regular (Y.fn τ)
  have k : ‖1 - Y.fn τ * r‖ ≤ δ := by rw [rank_one_sub (by rw [← mul_assoc, e])]; linarith [(congrArg norm e).ge.trans (Laurent.rank_mul_le_left ..)]
  have smul : pull (δ • X.first) = δ • pull X.first := f.isPull.linear.map_smul ..
  refine ⟨_, mem (s := τ) u (by rw [zero_add, ← smul]; exact sec_under f Y m), _,
    mem (s := b) v (Y.sec_le ((f.isPull.linear.map_add D (δ • X.first)).trans (congrArg (pull D + ·) smul)).le (sec_under f Y n)), r, by rw [norm_sub_rev]; linarith [(Set.mem_Ioc.1 l).2], .inl ?_⟩
  rw [show id a - Y.fn b * r = a * (1 - Y.fn τ * r) + (a * Y.fn τ - Y.fn b) * r by rw [id]; noncomm_ring]
  grw [norm_add_le, Laurent.rank_mul_le_right a, Laurent.rank_mul_le_left _ r]; linarith [l.2]

end

variable {L : Lin} [World L] [Arith L] {F : CoverField L} {𝓣 : F.Two} {G : Set (Op F.lin)} {P P' : Type} {d d' : ℕ} [FormsAsCovers.Graph.Meets d P] [Divisors P'] {W : Counted P}
  (H : Marked F W) (B : Diagonal.Base 𝓣 G)

structure Suits (A : W.Atlas) : Prop where
  late (Y : A.model.Over) (n) : (∀ j, H.half j ∈ (A.piece n).V) → 0 < A.model.vol (poles H 1) → ∀ {R : Type} [OpField R] [Consts Y.C R]
    (c : Change (Op F.sqConsts.lin) (Op F.Sq) Y.C R) (ι : R →ₒ Y.Fn), (∀ x : Y.C, ι (emb _ _ x) = emb _ _ x) → (∀ s, ι (c.hom s) = Y.embed (Y.change.hom (H.hom s))) → (thin c B).HasNearSectionPacking ι (poles H)
  monomial (j) (t : ℚ) (N) : 0 < t → ∀ (Y : A.model.Over) n, H.half j ∈ (A.piece n).V → ∀ V ∈ Y.nearby 0, ∀ᶠ i in Variety.late, ∀ g : 𝔖,
    Y.embed (g • Y.change.hom (H.hom (ofFEmb (F.flows (time L N) (time L N)) (monomial 𝓣 j t N i)) * W.x (-(t • H.half j)))) ∈ V

theorem eventually_suits {H₀ : W.Holds 𝓣} {ρ} (h : H.Scales H₀ ρ) : ∀ᶠ A in W.models, Suits H B A := ((eventually_thin_nearly_sections B H h).and (eventually_monomial H h)).mono fun _ h => ⟨h.1, h.2⟩

variable {A : W.Atlas} {X : Model P' d'} {pull : (P → ℝ) → P' → ℝ} (f : A.model.Lower X pull) (Y : X.Over)

def toFn : Change (Op F.sqConsts.lin) (Op F.Sq) Y.C Y.Fn :=
  ((((Change.ofOnto H.consts H.hom H.hom_const H.onto).trans f.change).trans Y.change).trans (.ultra _ _ late)).trans (.ultra _ _ late)

theorem toFn_hom (s) : (toFn H f Y).hom s = Y.embed (Y.change.hom (f.change.hom (H.hom s))) := rfl

theorem vol_poles {n} (m : ∀ j, H.half j ∈ (A.piece n).V) (h : 0 < Volume.vol W.numbers fun G => max (G (H.half 0)) 0 + max (G (H.half 1)) 0) : 0 < A.model.vol (poles H 1) := by
  have q := isPolytope_poles H m zero_le_one zero_le_one
  refine h.trans_eq (.symm (.trans (congrArg A.model.vol (by ext; simp [poles])) ((A.model.vol_eq (n := n) q).symm.trans (((A.piece n).chart.vol_eq q).trans ?_))))
  rw [(A.piece n).numbers, Volume.vol]
  refine congrArg (W.numbers.num · / _) ((map_pow (Chow.map _) ..).trans ?_)
  rw [Chow.map_of _ q.toric]; simp

variable (A) in
structure IsBase : Prop extends Suits H B A where
  units : ∃ n, ∀ j, H.half j ∈ (A.piece n).V
  big : 0 < A.model.vol (poles H 1)

theorem Marked.Scales.poles_eq {H : Marked F W} {H₀ : W.Holds 𝓣} {ρ} (h : H.Scales H₀ ρ) (v) : poles H v = poles (marked H₀) (v.1 * ρ 0, v.2 * ρ 1) := funext fun p => by
  have k (j) := mul_max_of_nonneg (W.val p (H₀.half j)) 0 ((Rat.cast_pos (K := ℝ)).2 (h.pos j)).le
  simp only [poles, h.half, Val.map_rat, mul_assoc, k, mul_zero]

theorem IsBase.scaled {H₀ : W.Holds 𝓣} {H ρ} {B : Diagonal.Base 𝓣 G} (h : IsBase (marked H₀) B A) (k : Marked.Scales H H₀ ρ) (s : Suits H B A) : IsBase H B A := by
  obtain ⟨n, m⟩ := h.units
  have p (j) := (Rat.cast_pos (K := ℝ)).2 (k.pos j)
  have z := lt_min (p 0) (p 1)
  have c := isConvex_poles _ m zero_le_one
  refine ⟨s, ⟨n, fun j => k.half j ▸ Submodule.smul_mem _ _ (m j)⟩, ((A.model.vol_smul c z.le).trans_gt (mul_pos (pow_pos z _) h.big)).trans_le ?_⟩
  rw [k.poles_eq]
  refine Free.vol_mono A.model (Divisors.smul_mem z.le c) (isConvex_poles _ m ⟨mul_nonneg zero_le_one (p 0).le, mul_nonneg zero_le_one (p 1).le⟩) fun _ => ?_
  simp only [Pi.smul_apply, poles, Prod.fst_one, Prod.snd_one, one_mul, smul_eq_mul, mul_add]; gcongr <;> simp

variable {H B f Y} (h : IsBase H B A) (U : ConstantCompositum (toFn H f Y)) (Λ : (thin U.change B).Layout) {K : (convex P').Convex}

namespace IsBase
include h

theorem isConvex {v} (p : 0 ≤ v) : Grand.Limit.IsConvex (poles H v) := h.units.elim fun _ m => isConvex_poles H m p

abbrev lowDegrees {K : (convex P).Convex} (dom : ∀ v, poles H v ∈ Deg K) : Degrees K :=
  ⟨⟨⟨fun v => ⟨_, dom v⟩, fun _ _ => by ext; simp [poles]; ring⟩, fun _ _ => by ext; simp [poles]; ring⟩, h.isConvex, fun p => le_trans (fun _ => by simp [poles]) (poles_mono H p)⟩

variable (f) in
abbrev degrees (dom : ∀ v, pull (poles H v) ∈ Deg K) : Degrees K :=
  ⟨⟨⟨fun v => ⟨_, dom v⟩, fun _ _ => Subtype.ext (.trans (congrArg pull (by ext; simp [poles]; ring)) (f.isPull.linear.map_add ..))⟩,
    fun _ _ => Subtype.ext (.trans (congrArg pull (by ext; simp [poles]; ring)) (f.isPull.linear.map_smul ..))⟩, (f.isPull.convex <| h.isConvex ·),
    fun p => f.isPull.linear.map_zero.ge.trans (f.isPull.monotone (le_trans (fun _ => by simp [poles]) (poles_mono H p)))⟩

theorem hasNearSectionPacking_base : Thin.HasNearSectionPacking (Y := f.under Y) (thin U.change B) U.ι (poles H) := h.units.elim fun n m => h.late (f.under Y) n m h.big U.change U.ι U.const U.same

abbrev baseComparison {K : (convex P).Convex} (dom : ∀ v, poles H v ∈ Deg K) : NearSectionPair (Y := f.under Y) K Λ.exchange := Thin.Layout.comparisonOfPacking (Y := f.under Y) Λ (h.lowDegrees dom) U.const (h.hasNearSectionPacking_base U)

variable (dom : ∀ v, pull (poles H v) ∈ Deg K)

abbrev baseComparison₂ : NearSectionPair K Λ.exchange := Λ.comparisonOfPacking (h.degrees f dom) U.const fun _ _ p l ε z => (h.hasNearSectionPacking_base U p l ε z).mono fun _ => .imp fun _ => cleared_under f Y

theorem exists_pencil (j) {t : ℚ} (p : 0 < t) : ∃ n, ∃ (φ : A.model.E n) (z : I → U.F), (∀ p, poles H (axis j t) p = max 0 (A.model.val n p φ)) ∧ Λ.pads.IsPoly (axis j t) (mk₃ z) ∧
    ∃ σ : I → Y.Fn, Tendsto σ tripleUltrafilter ((f.under Y).nearby 0) ∧ ∀ q, IsUnit (σ q) ∧ U.ι (z q) = Y.embed (Y.change.hom (f.change.hom ((A.model.chart n).x φ))) * σ q := by
  obtain ⟨⟨n, m⟩, g, poly⟩ := And.intro h.units (exists_monomial U.change B Λ j p)
  let ι : W.F →ₒ Y.Fn := Y.embed.comp (Y.change.hom.comp f.change.hom)
  refine ⟨n, (t • ⟨_, m j⟩ : (A.piece n).V), _, fun x => ?_, poly, fun q => Y.embed (g • Y.change.hom (f.change.hom (H.hom (ofFEmb (F.flows (time L q.1) (time L q.1))
    (Yoneda.monomial 𝓣 j t q.1 q.2.1)) * W.x (-(t • H.half j))))), fun V v => eventually_threefoldUltrafilter.2 (.of_forall fun N => eventually_pair_iff_eventually_eventually.2
      ((h.monomial j t N p (f.under Y) n (m j) V v).mono fun _ k => .of_forall fun _ => k g)), fun q => ?_⟩
  · change _ = max 0 (W.val x (t • H.half j))
    rw [Val.map_rat, max_comm]; fin_cases j <;> simp [poles, axis, mul_max_of_nonneg _ _ (Rat.cast_nonneg.2 p.le : (0 : ℝ) ≤ t)]
  beta_reduce; rw [map_smul Y.embed, map_smul U.ι]
  constructor
  · exact ((((((Units.isUnit _).map _).map _).map H.hom).mul (W.x.val_isUnit _)).map ι).map (MulSemiringAction.toRingHom 𝔖 _ g)
  refine (congrArg (g • ·) (U.same _)).trans (show g • ι _ = ι _ * g • ι _ from ?_)
  have e : (A.piece n).chart.variety.x (t • ⟨_, m j⟩) = W.x (t • H.half j) := (A.piece n).x _
  rw [← map_smul ι, ← map_smul ι, ← map_mul]
  refine congrArg ι (.trans ?_ (congrArg (· * _) ((A.piece n).chart.variety.smul_x g _)))
  rw [← smul_mul', ((A.piece n).chart.variety.commute_x _ _).eq, e, mul_assoc, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, _root_.mul_one]; rfl

omit h in
theorem _root_.FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair.hasPencil {R : Type} [OpField R] [Consts Y.C R] {S : Exchange Y.C R} (T : NearSectionPair K S) {v n} (φ : X.E n) {z σ}
    (e : ∀ p, (T.deg v).1 p = max 0 (X.val n p φ)) (poly : S.IsPoly v (mk₃ z)) (t : Tendsto σ tripleUltrafilter (Y.nearby 0))
    (h : ∀ q, IsUnit (σ q) ∧ T.ι (z q) = Y.embed (Y.change.hom ((X.chart n).x φ)) * σ q) : T.HasPencil v := by
  refine ⟨Products.Lat.unit Y φ, (d' + 1 : ℝ) ^ 2 • T.deg v, _, ?_, poly, σ, ⟨t, (Pi.isUnit_iff.2 (h · |>.1)).map _⟩, ?_⟩
  · convert! Products.Lat.divides_units Y (φ := ![0, φ]) (v := T.deg v) (fun p => ?_) using 1
    · ext1 j; fin_cases j <;> simp
    rw [e]; exact ⟨(max_choice 0 (X.val n p φ)).elim (fun e => ⟨0, by simp [e]⟩) (⟨1, ·.symm⟩), Set.forall_mem_range.2 (by simp)⟩
  rw [up_mk, steady_apply, seq_apply, ← RingHom.map_mul]; exact congrArg _ (funext (h · |>.2))

theorem hasPencils : (h.baseComparison₂ U Λ dom).HasPencils := fun t p => Fin.forall_fin_two.1 fun j => show NearSectionPair.HasPencil _ (axis j t) by
  obtain ⟨n, φ, z, e, poly, σ, l, k⟩ := h.exists_pencil U Λ j p
  refine NearSectionPair.hasPencil _ (f.exp n φ) (fun x => ?_) poly (l.mono_right ((nearby_under f Y (Divisors.unit_mem (zero_mem _))).trans (nearby_mono f.isPull.linear.map_zero.le))) (by rwa [← f.x])
  refine .trans (?_ : pull _ x = _) (congrArg _ (congrFun (f.val n φ) x).symm)
  obtain ⟨q, k⟩ | k := f.isPull.apply x <;> simp only [k, e, max_self]

theorem lowPencils {K : (convex P).Convex} (dom : ∀ v, poles H v ∈ Deg K) : (h.baseComparison U Λ dom).HasPencils := fun t p => Fin.forall_fin_two.1 fun j => show NearSectionPair.HasPencil _ (axis j t) by
  obtain ⟨n, φ, z, e, poly, σ, l, k⟩ := h.exists_pencil U Λ j p
  exact NearSectionPair.hasPencil (Y := f.under Y) (h.baseComparison U Λ dom) (n := n) (z := z) (σ := σ) φ e poly l k

theorem lowClears {K : (convex P).Convex} (dom : ∀ v, poles H v ∈ Deg K) : (h.baseComparison U Λ dom).Clears := fun v z p poly ε q => by
  obtain ⟨a, e, t⟩ := (mem_wideSec (h.isConvex p)).1 ((h.baseComparison U Λ dom).poly_mem p poly)
  refine ((nearby_congr t (mk₃_eq_iff.1 (e.trans (up_mk ..)))).eventually (nearby_cleared (h.isConvex p) (h.isConvex (v := (ε, ε)) ⟨q.le, q.le⟩) ?_ q)).mono fun _ k => ?_
  · rw [show poles H (ε, ε) = ε • poles H 1 by ext; simp [poles, mul_add], A.model.vol_smul (h.isConvex zero_le_one) q.le]; exact mul_pos (pow_pos q _) h.big
  rwa [Set.range_const, map_add]

theorem clears {K : (convex P).Convex} (low : ∀ v, poles H v ∈ Deg K) : (h.baseComparison₂ U Λ dom).Clears := fun _ _ p poly ε q => (h.lowClears U Λ low p poly ε q).mono fun _ => cleared_under f Y

end FormsAsCovers.Summit.Prime.Yoneda.IsBase
