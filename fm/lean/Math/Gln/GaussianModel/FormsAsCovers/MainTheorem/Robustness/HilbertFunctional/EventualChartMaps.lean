import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.DirectImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.Main

noncomputable section

namespace FormsAsCovers.Summit.Model
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Finset Tests.Sec Tests Tests.Tower

variable {P P' : Type} [Divisors P] [Divisors P'] {d d' : ℕ} (X : Model P d) (X' : Model P' d') (pull : (P → ℝ) → P' → ℝ) {u : P → ℝ}
  {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex}

structure EventualHom where
  isPull : IsPull pull
  change : ℕ → Change X.k X.F X'.k X'.F
  exp (n : ℕ) : X.E n →+ X'.E n
  maps (n : ℕ) : (X.chart n).Maps (X'.chart n) (change n).hom (exp n)
  val : ∀ᶠ n in late, ∀ φ, (X'.val n · (exp n φ)) = pull (X.val n · φ)
  weak : ∃ C > 0, ∀ p, pull X.weak p ≤ C * X'.weak p

namespace EventualHom
variable {X X' pull}

theorem near_pull (f : X.EventualHom X' pull) {Q} (h : X.Near u Q) : X'.Near (pull u) fun n G => Q n (G.comp (f.exp n)) := by
  obtain ⟨C, z, l⟩ := f.weak
  refine ⟨f.isPull.convex h.1, fun n => (h.2 n).comp _, fun ε q => ((h.3 _ (div_pos q z)).and f.val).mono fun n ⟨k, val⟩ p => ?_⟩
  specialize l p
  obtain ⟨x, e⟩ | e := f.isPull.apply p <;> rw [e] at l ⊢
  · rw [show (X'.val n p).comp (f.exp n) = X.val n x from AddMonoidHom.ext fun φ => (congrFun (val φ) p).trans (e _)]
    exact (k x).trans (by grw [l, ← mul_assoc, div_mul_cancel₀ _ z.ne'])
  obtain ⟨_, -, vertex⟩ := isPolytope_iff.1 (h.2 n)
  obtain ⟨φ, -, eq⟩ := vertex ((X'.val n p).comp (f.exp n))
  rw [eq.symm.trans ((congrFun (val φ) p).trans (e _))]
  simpa using (mul_pos q (X'.weak_pos p)).le

section
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Line Set Filter Topology
open Near.Line (pt)
variable {π : P' → P}

def line (f : X.EventualHom X' (· ∘ π)) : X.line.EventualHom X'.line (· ∘ Prod.map π id) where
  isPull := ⟨fun _ => .inl ⟨_, fun _ => rfl⟩, isConvex_map f.isPull.convex⟩
  change n := (rational X.k X.F ℚ).lift (rational X'.k X'.F ℚ) (f.change n)
  exp n := (f.exp n).prodMap (.id ℚ)
  maps n := show (X.slow n).chart.Maps (X'.slow n).chart (Rational.lift ..).hom ((f.exp n).prodMap (.id ℚ)) from
    ⟨by simp [monomial, (f.maps n).x], ((X'.slow n).tendsto_emb_image_sections.comp (f.maps n).base).congr (by simp [Set.image_image])⟩
  val := f.val.mono fun n val φ => funext fun p => congrArg (· + φ.2 * p.2) (congrFun (val φ.1) p.1)
  weak := let ⟨C, z, l⟩ := f.weak; ⟨C + 1, by positivity, fun p => by
    simp only [Function.comp, line_weak, Prod.map, id] at l ⊢; nlinarith [l p.1, X'.weak_pos p.1, abs_nonneg p.2]⟩

end

variable {K F F' : Type} [OpField K] [Algebra ℚ K] [OpField F] [Consts K F] [HasPoints K F] [OpField F'] [Consts K F'] [HasPoints K F']

structure Extends (f : X.EventualHom X' pull) (c : Change X.k X.F K F) (c' : Change X'.k X'.F K F') where
  hom : ℕ → F →ₒ F'
  const (n) (a : K) : hom n (emb K F a) = emb K F' a
  comm (n) (s : X.F) : hom n (c.hom s) = c'.hom ((f.change n).hom s)

namespace Extends
variable {f : X.EventualHom X' pull} {c : Change X.k X.F K F} {c' : Change X'.k X'.F K F'} (e : f.Extends c c')

local notation "𝐘" => Over.mk (X := X) K F c
local notation "𝐙" => Over.mk (X := X') K F' c'

def ring : 𝐘.Ring →+* 𝐙.Ring := RingHom.pi fun n => (UltraPower.map late (e.hom n)).toRingHom.comp (Pi.evalRingHom _ n)

def pads (n : ℕ) : (𝐘.variety n).Hom (𝐙.variety n).toPads (f.exp n) := ⟨(e.hom n), e.const n, fun φ => (e.comm n _).trans (congrArg c'.hom ((f.maps n).x φ)), fun m =>
  ((f.maps n).map c').mem <| Powers.BaseChange.mem (j := .id K) (X := (𝐘.variety n).toPads) (Y := ((X.chart n).map ((f.change n).trans c')).variety.toPads)
    ⟨(e.hom n), e.const n, fun _ => e.comm n _, rfl, rfl, fun D i => ((X.chart n).pad_map (K := X.k) _ D i).trans (.trans (by simp only [Set.image_image, e.comm]; rfl)
      (congrArg ((e.hom n) '' ·) ((X.chart n).pad_map (K := X.k) (K' := K) c.hom D i)).symm), (Change.same (e.hom n) (e.const n)).excess⟩ (𝐘.variety n).axioms m⟩

theorem ring_const (a) : e.ring (𝐘.const a) = 𝐙.const a := funext fun n => map_emb_const (e.pads n) (a n)

theorem mem_sec {s} (m : s ∈ 𝐘.all.sec u) : e.ring s ∈ 𝐙.all.sec (pull u) := by
  obtain ⟨N, near, pos⟩ : ∃ N, X.Near X.first N ∧ ∀ n G, 0 ≤ N n G :=
    let ⟨_, h⟩ := X.exists_near X.isConvex_first; ⟨_, sup_of_le_left X.first_nonneg ▸ h.sup .zero, fun _ _ => le_sup_right⟩
  obtain ⟨t, anti, z, lim⟩ := (0 : ℝ).exists_seq_rat_strictAnti_tendsto
  exact pullRing_mem (T := 𝐘.tower) (T' := 𝐙.tower) e.pads f.near_pull ⟨fun j => (t j : ℝ) • X.first, fun j n => (t j : ℝ) • N n,
    fun _ _ l n G => mul_le_mul_of_nonneg_right (Rat.cast_le.2 (anti.antitone l)) (pos n G),
    fun j => ⟨near.smul (t := fun _ => t j) (fun _ => mod_cast (z j).le) tendsto_const_nhds, fun n G => mul_nonneg (z j).le (pos n G), (X.isBig_first.smul (z j)).pos⟩,
    fun D _ r => ((X'.tendsto_vol (f.isPull.convex near.1) r.1).comp (tendsto_nhdsWithin_iff.2 ⟨lim, .of_forall z⟩)).congr
      fun j => congrArg (X'.vol <| · + D) (f.isPull.linear.map_smul (t j : ℝ) X.first).symm⟩ f.isPull.monotone m

theorem central (x : Subring.center 𝐘.Ring) : e.ring x ∈ Subring.center _ := Subring.mem_center_iff.2 fun _ => funext fun n =>
  (Apart.commute (.of_fixed fun g => (map_smul (UltraPower.map late (e.hom n)) g (x.1 n)).symm.trans (congrArg _ (congrFun (𝐘.hasSwaps.fix g x) n)))).symm

theorem exists_sum {x} (h : 𝐘.all.IsChart u x) {D} (cv : IsConvex D) {s} (m : s ∈ 𝐙.all.sec (D + (d + 1) • pull u)) :
    ∃ b : _ → 𝐙.Ring, (∀ i, b i ∈ 𝐙.all.sec (D + d • pull u)) ∧ ∑ i, e.ring (x i) * b i = s := by
  obtain ⟨⟨L, x, l, k, rfl⟩, Q, q⟩ := And.intro h (X'.exists_near cv)
  exact exists_sum_pull (T := 𝐘.tower) (T' := 𝐙.tower) e.pads f.near_pull l k q m

variable (dom : pull H.1 ∈ Deg H')

abbrev map : 𝐘.all.Map 𝐙.all H H' := ⟨f.isPull.deg dom, e.ring, e.mem_sec⟩

theorem isProper : (e.map dom).IsProper := by
  obtain ⟨⟨x, h, m, -⟩, n, l⟩ := And.intro (𝐘.all.params H.2) (Tests.Space.eventually_convex (-((d + 1) • ⟨_, dom⟩ : Deg H'))).exists
  refine ⟨e.central, n, x, m, fun s k => (e.exists_sum h l (𝐙.sec_le (neg_add_cancel_right ..).ge k)).imp fun b ⟨o, q⟩ =>
    ⟨fun i => 𝐙.sec_le (le_of_eq ?_) (o i), .trans (sum_congr rfl fun i _ => Subring.mem_center_iff.1 (e.central _) _) q⟩⟩
  change n • H'.1 + -((d + 1) • pull H.1) + _ = n • H'.1 - pull H.1; module

end FormsAsCovers.Summit.Model.EventualHom.Extends
