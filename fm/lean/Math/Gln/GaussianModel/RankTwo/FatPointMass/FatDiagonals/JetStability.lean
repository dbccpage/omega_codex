import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.KernelQuotient
import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.RigidQuotients
import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.JetComparison

set_option maxHeartbeats 1000000
noncomputable section
namespace RankTwoForms.Diagonals
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Tails Filter Topology Varieties

variable {K : Ground} {O : Origin K} {B : Ball} {u : ℕ → ℕ} {X Y Q F : ℕ → Sys (Fun K.k)} {c d θ η δ ε x : ℝ}

theorem le_hull_sub {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {P P' X Y κ κ' a b} {v : ℝ}
    (p : 𝓕.IsPad P κ a) (p' : 𝓕.IsPad P' κ' b) (x : 𝓕.Over X) (y : 𝓕.Over Y) (v0 : 0 ≤ v) (lt : c < 𝓕.hull X v) : ∀ᶠ n in 𝓕.𝒰, ∀ K : Sys _,
    K.IsSub (𝓕.const n) (P n * X n) → c * κ' n ≤ K.rank / (P n * X n).rank * (P' n * Y n * K).hull (𝓕.const n) (v * κ' n) +
      κ' n / κ n * (((P n * X n).size - K.size) / (P n * X n).rank) := by
  by_contra h
  simp only [← Ultrafilter.eventually_not, not_forall, not_le, exists_prop] at h
  obtain ⟨K, h⟩ := skolem.1 h
  have o := p.box.even.over.mul x
  have k := p.unit_pos; have k' := p'.unit_pos
  replace h : ∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (P n * X n) ∧ ((P n * X n).size - (K n).size) / (κ n * (P n * X n).rank) ≤
      c - (K n).rank / (P n * X n).rank * ((P' n * Y n * K n).hull (𝓕.const n) (v * κ' n) / κ' n) := (h.and o).mono fun n ⟨h, o⟩ =>
    ⟨h.1, le_sub_iff_add_le'.2 <| le_of_eq_of_le (by have := k' n; have := k n; have : 0 < (P n * X n).rank := o.pos; field_simp) ((div_le_iff₀ (k' n)).2 h.2.le)⟩
  obtain ⟨σ, ⟨σ0, -⟩, (share : Tendsto _ _ _)⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds' (𝓕.𝒰.map fun n => (K n).rank / (P n * X n).rank)
    (h.mono fun _ h => ⟨div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _), div_le_one_of_le₀ h.1.rank_le (Sys.rank_nonneg _)⟩)
  have piece := Stable.piece_of_sub o (h.mono fun _ => And.left) share
  have le : σ * 𝓕.hull K v ≤ σ * 𝓕.hullIn (P' * Y * K) κ' v := by
    obtain rfl | pos := σ0.eq_or_lt
    · simp
    have o : 𝓕.Over K := by filter_upwards [piece.alt, share.eventually_ne pos.ne'] with _ using Or.resolve_left
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left ((p'.hull_le o v0).trans (hullIn_le_mul (p'.box.even.over.mul o) y k' v0)) σ0
  obtain ⟨c', l, l'⟩ := exists_between lt
  refine absurd (p.hull_le_sub (c := c' - σ * 𝓕.hullIn (P' * Y * K) κ' v) x v0 ?_ share) (by linarith)
  filter_upwards [h, o, ((piece.tendsto (p'.box.even.over.mul y) k' v0).const_sub c).eventually_le_const (sub_lt_sub_right l _)] with n h o l
  exact ⟨h.1, by rw [mul_assoc]; exact (div_le_iff₀ (mul_pos (k n) o.pos)).1 (h.2.trans l)⟩

variable (O B) in
def width : ℝ := 1 + ‖(K.S.cls (O.prod B.members)).1‖

theorem width_pos : 0 < width O B := by unfold width; positivity
theorem le_width (i) : 1 + (K.S.cls (O.prod B.members)).1 i ≤ width O B := add_le_add le_rfl ((le_abs_self _).trans (norm_le_pi_norm (K.S.cls (O.prod B.members)).1 i))

theorem deg_scaled_fatPoint_le_width (T : MovingFatPoint₂ O B u) (i) : (K.scaled u).deg (own T) i ≤ width O B := by
  have v : (K.scaled u).Even (O.power B.members u) _ := Rational.fixed_ray (O.fixed_prod B.members) T.top (t := 1)
    (tendsto_const_nhds.congr' ((T.top.eventually_gt_atTop 0).mono fun n p => by simp [p.ne']))
  rw [associatedObject_eq, (T.frame.isPad.box.even.mul v).deg_eq]
  exact le_of_eq_of_le (by simp [Surf.cls, Surf.degrees, degree_cls (O.fixed_prod _)]) (le_width i)

theorem eventually_spans (T : MovingFatPoint₂ O B u) (f : (K.scaled u).Box F fun _ => x) (q : (K.scaled u).Line Q) (y : (K.scaled u).Line Y) (η0 : 0 < η) (η1 : η ≤ 1)
    (δ0 : 0 < δ) (δ1 : δ ≤ η ^ 2 / 4) (l : ∀ i, 2 * width O B + (K.scaled u).deg Q i + (K.scaled u).deg Y i ≤ η ^ 2 / 12 * x) : ∀ᶠ z in terms O B u,
      Spans K.S.V.const (z.1.frame.κ z.2 / T.frame.κ z.2) η δ ((own T * (F * Q)) z.2) ((own z.1 * Y) z.2) := by
  have line := (line_scaled_fatPoint T).mul (f.line.mul q)
  have power := (O.line_power T.top B.members).over
  have x0 : 0 < x := pos_of_mul_pos_right ((l 0).trans_lt' (by linarith [@width_pos _ O B, (K.scaled u).deg_nonneg Q 0, (K.scaled u).deg_nonneg Y 0])) (by positivity)
  have ε0 : 0 < η ^ 2 * x ^ 2 := by positivity
  have full : x ^ 2 ≤ (K.scaled u).hull (O.power B.members u * (F * Q)) (x ^ 2) := by
    rw [mul_left_comm, ← hullOver_univ (f.even.over.mul (power.mul q.over)) (sq_nonneg x)]
    simpa [f.hullOver_eq (sq_nonneg x)] using hullOver_le_mul (s := .univ) f.even.over (power.mul q.over) (sq_nonneg x)
  refine eventually_curry_iff.2 ((fatPointFilter_line (y.mul line)).mono fun T' t => ?_)
  have vol : T'.vol (Y * (own T * (F * Q))) ≤ ∏ _i : Fin 2, (x + η ^ 2 / 12 * x) := t.vol_le.trans <| Finset.prod_le_prod₀
    (fun i _ => add_nonneg (add_nonneg zero_le_one ((Surf.nef_cls (S := K.S) _).fst_nonneg i)) (deg_nonneg ..)) fun i _ => by
    rw [Varieties.deg_mul y.rational line.rational, Varieties.deg_mul (line_scaled_fatPoint T).rational (f.line.mul q).rational, Varieties.deg_mul f.line.rational q.rational, f.even.deg_eq]
    linarith [l i, deg_scaled_fatPoint_le_width T i, @le_width _ O B i]
  have price : 0 ≤ 4 * x ^ 2 / δ := by positivity
  have few := ((t.counts 1).hull price).trans_le (min_le_left ..)
  rw [pow_one] at few
  rw [Fin.prod_const] at vol
  filter_upwards [line.over, ((line_scaled_fatPoint T').mul y).over, le_hull_sub (c := (1 - η ^ 2 / 4) * x ^ 2) T.frame.isPad T'.frame.isPad (power.mul (f.even.over.mul q.over))
    (power.mul y.over) (sq_nonneg x) (by linarith), Stable.eventually_hull_le (c := (1 + η ^ 2 / 4) * x ^ 2) (T'.frame.line.over.mul (power.mul t.line.over))
      T'.frame.isPad.unit_pos price ((few.trans vol).trans_lt (by nlinarith [pow_le_one₀ (n := 2) η0.le η1]))] with n a b many few
  have := T.frame.isPad.unit_pos n; have := T'.frame.isPad.unit_pos n
  refine spans_of_hull (v := x ^ 2 * T'.frame.κ n) K.S.V.rich a b (by positivity) η0 η1 δ0 δ1 (by positivity) ?_ ?_
  · rw [mul_comm ((own T * _) n), show 4 * (x ^ 2 * T'.frame.κ n) / δ = 4 * x ^ 2 / δ * T'.frame.κ n by ring]
    simpa only [associatedObject_eq T', Pi.mul_apply, mul_assoc] using! few
  · simpa only [associatedObject_eq, Pi.mul_apply, mul_assoc] using! many

variable (O B u) in
structure Diagonal where
  S : ℕ → Set Site
  Z : MovingFatPoint₂ O B u → ℕ → (Fun K.k).Sub Unit
  countable (n) : (S n).Countable
  holds (T : MovingFatPoint₂ O B u) (n) : (T.pt n).Holds (S n) (Z T n)
  μ : ℝ
  pos : 0 < μ

namespace Diagonal
variable (D : Diagonal O B u) (𝒲 : Filter (MovingFatPoint₂ O B u)) (T : MovingFatPoint₂ O B u) (n : ℕ)

def pt : Pt K.S.V.const K.S.V.field := (D.holds T n).divide D.pos

def jets : Sys (Fun K.k) → Sys (Fun K.k) := (exists_gives (D.pt T n)).choose

theorem gives : (D.pt T n).Gives (D.jets T n) := Exists.choose_spec _
theorem tight : (D.pt T n).Tight := (T.tight n).divide _ _
theorem associatedObject_eq : own T n = sys (D.pt T n).part (T.probe n).kernel := rfl
theorem excess_part_kernel_pos : 0 < exc (D.pt T n).part (T.probe n).kernel := (T.probe n).pos
theorem mass_eq : (D.pt T n).mass = D.μ * (O.weight B * T.frame.κ n * exc (D.pt T n).part (T.probe n).kernel) := rfl

theorem mass_mul_excess_part_kernel_eq (T' : MovingFatPoint₂ O B u) : (D.pt T' n).mass * exc (D.pt T n).part (T.probe n).kernel =
    (D.pt T n).mass * (T'.frame.κ n / T.frame.κ n * exc (D.pt T' n).part (T'.probe n).kernel) := by
  have := T.frame.isPad.unit_pos n
  rw [mass_eq, mass_eq]; field_simp

theorem facts : On (T.pt n).sites (D.pt T n).part ∧ On (T.pt n).sites (T.probe n).kernel ∧ (T.pt n).sites ∪ D.S n ⊆ (D.pt T n).sites ∧
    (D.pt T n).sites ⊆ (T.pt n).sites ∪ D.S n ∧ K.S.V.field (T.probe n).kernel := ⟨(T.pt n).on_part, on_kernel T n, subset_rfl, subset_rfl, Probe.kernel_mem _⟩

structure IsGood : Prop where
  le : 𝒲 ≤ fatPointFilter O B u
  gen : ∀ {X ε}, (K.scaled u).Line X → 0 < ε → ∀ᶠ y in 𝒲.curry (hyperfilter ℕ), (D.pt y.1 y.2).Gen ε (X y.2)
  later : ∀ {X ε}, (K.scaled u).Line X → 0 < ε → ∀ᶠ T in 𝒲, ∀ᶠ y in terms O B u, letI p := D.pt T y.2; letI q := D.pt y.1 y.2
    ∀ ⦃N A⦄, sys N A = X y.2 → On (p.sites ∪ q.sites)ᶜ N → On (p.sites ∪ q.sites)ᶜ A →
      exc (p.value N A ⊓ q.part) (q.value (p.part ⊓ N) ((T.probe y.2).kernel ⊔ A)) ≤ ε * (q.mass * (exc p.part (T.probe y.2).kernel * exc N A))

def IsPure (R : Set Site) (Y : ℕ → (Fun K.k).Sub Unit) (c θ : ℝ) : Prop := ∀ {X}, (K.scaled u).Line X → ∀ᶠ y in 𝒲.curry (hyperfilter ℕ), letI p := D.pt y.1 y.2
  ∀ ⦃N A C⦄, sys N A = X y.2 → On (p.sites ∪ R)ᶜ N → On (p.sites ∪ R)ᶜ A → On (y.1.pt y.2).sitesᶜ C → K.S.V.const C → C ≤ N →
    exc C (A ⊔ Y y.2) ≤ c * (exc N A * exc ⊤ (Y y.2)) → exc (p.part ⊓ C) (p.value N A ⊔ Y y.2) ≤ θ * (p.mass * exc N A * exc ⊤ (Y y.2))

variable {D 𝒲}

theorem _root_.RankTwoForms.Diagonals.curry_le (w : 𝒲 ≤ fatPointFilter O B u) {P : MovingFatPoint₂ O B u × ℕ → Prop} (h : ∀ᶠ y in terms O B u, P y) : ∀ᶠ y in 𝒲.curry (hyperfilter ℕ), P y :=
  eventually_curry_iff.2 (w (eventually_curry_iff.1 h))

variable (D) in
theorem relations (x : (K.scaled u).Line X) (e : 0 < ε) : ∀ᶠ y in terms O B u, letI p := D.pt y.1 y.2; letI A' := (y.1.probe y.2).kernel
    ∀ ⦃N A J⦄, sys N A = X y.2 → On p.sitesᶜ N → On p.sitesᶜ A → K.S.V.const J → J ≤ p.part ⊓ N → exc J (A' ⊔ A) ≤ ε * D.μ / 4 * (exc N A * exc p.part A') →
      exc J (p.value N A) ≤ ε * (p.mass * exc N A) := by
  have := D.pos
  refine eventually_curry_iff.2 <| (fatPointFilter_line x).mono fun T s => (s.excess_le_centreImageRankLeak (ε := ε * D.μ / 4) (by positivity)).mp <| Eventually.mono x.over fun n o h N A J eq _ _ k l small => ?_
  have ⟨_, _, _, _, f⟩ := D.facts T n
  have ⟨kN, fA, _⟩ := Sys.over_sys.1 (eq ▸ o)
  have := mul_pos T.small.weight_pos (T.frame.isPad.unit_pos n)
  dsimp only at *
  refine (excess_mono₃ le_rfl le_sup_left).trans ((h N A J eq (by sites : On (T.pt n).sitesᶜ N) (by sites : On (T.pt n).sitesᶜ A) (K.S.V.le k) l).trans ?_)
  grw [O.centreImageRankLeak_le_excess_of_const B _ (.of_const k (Class.inf _ (T.probe n).part_mem kN) (Class.sup _ f fA) l) k, small, mass_eq, show T.mass n = _ * exc (D.pt T n).part _ from rfl]
  linarith

theorem IsGood.share [𝒲.NeBot] (h : D.IsGood 𝒲) {R Y} (pure : D.IsPure 𝒲 R Y c θ) (r : R.Countable) (oY : ∀ n, On R (Y n)) (off : ∀ n, Disjoint (D.S n) R) (θ0 : 0 < θ)
    (θ1 : θ ≤ 1) (f : (K.scaled u).Box F fun _ => x) (q : (K.scaled u).Line Q) (l : ∀ i, 2 * width O B + (K.scaled u).deg Q i ≤ (θ / 8) ^ 2 / 12 * x) :
    ∀ᶠ T in 𝒲, ∀ (S : ℕ → Set Site) (N A : ℕ → _), (∀ n, (S n).Countable ∧ Disjoint ((D.pt T n).sites ∪ R) (S n) ∧ On (S n) (N n) ∧ On (S n) (A n) ∧
      sys (N n) (A n) = F n * Q n) → ∀ᶠ n in hyperfilter ℕ, letI p := D.pt T n; letI A' := (T.probe n).kernel ⊔ A n; ∀ C, K.S.V.const C → C ≤ p.part ⊓ N n →
        exc C (A' ⊔ Y n) ≤ c * (exc (p.part ⊓ N n) A' * exc ⊤ (Y n)) →
          exc C (p.value (N n) (A n) ⊔ Y n) ≤ 4 * θ * (exc (p.part ⊓ N n) (p.value (N n) (A n)) * exc ⊤ (Y n)) := by
  have η0 : 0 < θ / 8 := by positivity
  have x := f.line.mul q
  have := D.pos
  filter_upwards [eventually_curry_iff.1 (h.gen x η0), h.later x η0, h.le (fatPointFilter_off fun n => (D.countable n).union r)] with T gen later oT S N A data
  have y := (line_scaled_fatPoint T).mul x
  obtain ⟨T', all⟩ := (eventually_curry_iff.1 <| (h.gen y η0).and <| (pure y).and <| curry_le h.le <| later.and <| (D.relations y η0).and <|
    (eventually_spans T f q .one η0 (by linarith) (by positivity) (min_le_left _ (θ / 8 * D.μ / 4)) (by simpa using l)).and <|
    terms_off fun n => ((D.pt T n).countable.union r).union (data n).1).exists
  filter_upwards [gen, all] with n gen ⟨gen', pure, later, rel, spans, _⟩ C kC le small
  obtain ⟨s, _, _, _, eq⟩ := data n
  have ⟨_, _, _, _, _⟩ := D.facts T n
  have ⟨_, _, _, _, _⟩ := D.facts T' n
  have : Disjoint (T.pt n).sites _ := oT n
  have := oY n; have := off n
  dsimp only at *
  have eq' : sys ((D.pt T n).part ⊓ N n) ((T.probe n).kernel ⊔ A n) = (own T * (F * Q)) n := by rw [← Cut.sys_mul (by sites), eq]; rfl
  have rank : exc ((D.pt T n).part ⊓ N n) ((T.probe n).kernel ⊔ A n) = _ := Cut.excess_inf_sup_of_indep (by sites)
  rw [Pi.mul_apply, ← eq] at gen; rw [← eq'] at gen' spans; rw [mul_one] at spans
  have := gen'.pos; have := D.excess_part_kernel_pos T' n; have := T.frame.isPad.unit_pos n; have := T'.frame.isPad.unit_pos n
  refine share_le (q := D.pt T' n) (Q := (T'.probe n).kernel) ((T.pt n).countable.union s) (T'.pt n).countable ((D.countable n).union r) subset_rfl ?_ (by apart) θ0 θ1 spans gen'
    (fun J k l s => rel eq' (by sites) (by sites) k l (by grw [s, min_le_right])) (rank ▸ later eq (by sites) (by sites)) ?_ (pure eq' (by sites) (by sites)) kC le small
  · and_intros <;> sites
  grw [(gen.bounds gen.source le_rfl).1, rank]
  linear_combination -(1 + θ / 8) * exc (N n) (A n) * D.mass_mul_excess_part_kernel_eq T n T'

theorem IsGood.covers (h : D.IsGood 𝒲) (f : (K.scaled u).Box F fun _ => x) (lX : (K.scaled u).Line X) (y : (K.scaled u).Line Y) (η0 : 0 < η) (η1 : η ≤ 1)
    (l : ∀ i, 2 * width O B + (K.scaled u).deg Y i ≤ η ^ 2 / 12 * x) : ∀ᶠ T in 𝒲, ∀ᶠ z in 𝒲.curry (hyperfilter ℕ),
      Sys.Covers K.S.V.const (9 * η) (D.jets T z.2 (F z.2 * X z.2)) (D.jets z.1 z.2 (X z.2 * Y z.2)) := by
  have := D.pos
  filter_upwards [eventually_curry_iff.1 (h.gen (f.line.mul lX) η0), h.later ((f.line.mul lX).mul y) η0, h.le (fatPointFilter_off D.countable)] with T gen later oT
  have big := (lX.mul y).mul ((line_scaled_fatPoint T).mul f.line)
  filter_upwards [h.gen (lX.mul y) η0, h.gen big η0, curry_le h.le <| (terms_snd (gen.and y.over)).and <| later.and <| (D.relations big η0).and <|
    (eventually_spans T f .one y η0 η1 (by positivity) (min_le_left _ (η * D.μ / 4)) (by simpa using l)).and <| terms_off fun n => (D.pt T n).countable,
    curry_le h.le (terms_snd (Eventually.and lX.over f.even.over))] with ⟨T', n⟩ g₁ g₂ ⟨⟨g₀, oY⟩, later, rel, spans, _⟩ ⟨oX, oF⟩
  rw [mul_one] at spans
  exact covers_jets K.S.V.rich (T.pt n).countable (T'.pt n).countable (D.countable n) (T.probe n).kernel_mem ⟨subset_rfl, subset_rfl, subset_rfl, subset_rfl, oT n, ‹_›,
    (T.pt n).on_part, on_kernel T n, (T'.pt n).on_part, on_kernel T' n⟩ (p := D.pt T n) (q := D.pt T' n) (D.gives T n) (D.gives T' n) η0 η1 oX oY oF g₀ g₁ g₂ spans
    (D.mass_mul_excess_part_kernel_eq T n T') later fun _ _ _ e a b k l s => rel e a b k l (s.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (mul_nonneg (exc_nonneg ..) (exc_nonneg ..))))

end Diagonal
end RankTwoForms.Diagonals
