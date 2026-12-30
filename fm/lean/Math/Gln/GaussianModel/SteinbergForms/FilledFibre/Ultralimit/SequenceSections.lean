import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.CommonTrimming
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.StageBounds

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set Stage
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt)
open Divisor (Ample std)
open scoped MatrixGroups Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G I O : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G] {L : Setting K (m + 1) Γ G}
  {C : Common L} {𝒰 : Ultrafilter I} {out : I → O} {D E F : Divisor (m + 1)} {W : Finset (Wall (m + 1))} {z u : I → Bop K} {θ δ : ℝ}
  {f : I → G × Pt (m + 1) → Bop K} {err : I → ℝ}

open Classical in
def amplify (D : Divisor (m + 1)) : Divisor (m + 1) := if Ample D then D else std _ 1

theorem amplify_eq (h : Ample D) : amplify D = D := ite_eq_left h
theorem ample_amplify (D : Divisor (m + 1)) : Ample (amplify D) := by unfold amplify; split; exacts [‹_›, Divisor.ample_std]
theorem amplify_subset (a : D.support ⊆ W) (b : (std (m + 1) 1).support ⊆ W) : (amplify D).support ⊆ W := by unfold amplify; split <;> assumption

theorem exists_subtype {X : Type*} {p q : X → Prop} : (∃ x, p x ∧ q x) → ∃ x : Subtype p, q x | ⟨x, a, b⟩ => ⟨⟨x, a⟩, b⟩

theorem Level.eventually_all {α : Type} [Finite α] {P} {p : α → Level C P → Prop} (h : ∀ j, Level.Eventually C P (p j)) : Level.Eventually C P fun N => ∀ j, p j N :=
  (Filter.eventually_all.2 h).mono fun _ h => (Filter.eventually_all.2 h).mono fun _ h => (Filter.eventually_all.2 h).mono fun _ h a b j => h j a b

variable (L) in
def Linked (x y : I → G × Pt (m + 1)) : Prop := ∃ M, IsCompact M ∧ ∀ i, ∃ γ, L.toSL γ ∈ M ∧ y i = (L.toG γ * (x i).1, L.toSL γ • (x i).2)

theorem Linked.exists_eq {x y z : I → G × Pt (m + 1)} {𝔸} (p : Proper 𝒰 𝔸 y) (q : Proper 𝒰 𝔸 z) :
    Linked L x y → Linked L x z → ∃ γ, ∀ᶠ i in 𝒰, z i = (L.toG γ * (y i).1, L.toSL γ • (y i).2)
  | ⟨_, a, h⟩, ⟨_, b, k⟩ => by
    choose α u h using h
    choose β v k using k
    obtain ⟨⟨_, c, p⟩, _, d, q⟩ := And.intro p.compact q.compact
    refine ((Ultrafilter.eventually_exists_mem_iff (L.proper (d.mul c.inv) (b.mul a.inv))).1 ?_).imp fun _ => And.right
    filter_upwards [p, q] with i p q
    exact ⟨β i * (α i)⁻¹, ⟨by simpa [h, k, mul_assoc] using mul_mem_mul q (inv_mem_inv.2 p), by simpa using mul_mem_mul (v i) (inv_mem_inv.2 (u i))⟩,
      by simp [h, k, mul_smul, mul_assoc]⟩

theorem linked_rep (b : Back L) (x : I → G × Pt (m + 1)) : Linked L x fun i => b.rep (x i) := ⟨_, b.isCompact, fun _ => ⟨_, b.mem_moves _, rfl⟩⟩

namespace Levels
variable (Z : Levels C 𝒰 out) {v w : Norm m}

theorem lower_limit (h : Z.Keeps v z D F u) (p : 0 < δ) (e : ∀ᶠ i in 𝒰, err i ≤ δ)
    (l : Ample D → ∀ᶠ i in 𝒰, (Z.level i).Lower v w D (θ - δ) (err i) (Z.sect v z D u i) (f i)) {s} (d : ∀ᶠ i in 𝒰, ∀ j, Deep s (f i (((Z.level i).list w).point j))) :
    ∀ᶠ i in 𝒰, Z.copies i * (Z.read v D D i * u i).len (θ - Z.cross v v D) ≤
      1 * D.volume * ((Z.level i).mass w fun j => (f i (((Z.level i).list w).point j)).len (θ - Z.cross v v D)) + δ * (3 * D.volume + 6) := by
  by_cases a : Ample D
  swap; · simp [read, Level.sec_zero _ _ (a ·.1), volume_zero (C := C) a, Deep.zero.len, p.le]
  have T := ((((Z.slack_arbitrarily_small.const_add 1).pow (2 * m + 1)).sub_const 1).mul_const D.volume).mul_const (|θ - Z.cross v v D - s| * 1)
  filter_upwards [h.lower (θ - Z.cross v v D - 3 * δ) δ p, e, l a, d, (Z.rank_all v D).eventually_le_const (lt_add_one _),
    Metric.tendsto_nhds.1 (Z.tendsto_height v D) δ p, T.eventually_le_const (u := δ) (by simpa)] with i h e l d r t T
  obtain ⟨t, t'⟩ := abs_lt.1 t
  have k : (0 : ℝ) ≤ Z.copies i := by simp
  have one : 1 ≤ (1 + (Z.plan i).slack) ^ (2 * m + 1) := one_le_pow₀ (by simp [(Z.plan i).slack_pos.le])
  have := D.volume_nonneg
  have x := len_add_depth (a := Z.read v D D i * u i) (ρ := ((Z.level i).all v D).rank) (by rw [read, ← Level.all_read, mul_assoc]; exact Bop.rank_mul_le_left ..)
    (θ - Z.cross v v D - 3 * δ) (show 0 ≤ 3 * δ by positivity)
  have y := ((Z.level i).mass w).le_const (b := .of_finite _) fun j => len_le_abs (t := θ - Z.cross v v D) (Bop.small_of_rank (Bop.rank_le_one _)) (d j)
  have M := ((Z.level i).mass w).mono' (.of_finite _) (.of_finite _) fun j => (f i (((Z.level i).list w).point j)).len_depth_mono (s := θ - δ - (Z.level i).height v D) (t := θ - Z.cross v v D) (by linarith)
  rw [sub_add_cancel] at x
  grw [Bop.len_depth_mono _ (show θ - Z.cross v v D - 3 * δ + δ ≤ θ - δ - (Z.level i).height v D by linarith)] at h
  linarith [show _ ≤ _ from l, mul_le_mul_of_nonneg_left x k, mul_le_mul_of_nonneg_left r p.le, mul_le_mul_of_nonneg_left y (mul_nonneg (sub_nonneg.2 one) this),
    mul_le_mul_of_nonneg_left M (mul_nonneg (zero_le_one.trans one) this)]

theorem upper_limit {n} {r : Fin n → I → G × Pt (m + 1) → Bop K} (h : Z.Keeps v z D (D + E) u) (p : 0 < δ) (e : ∀ᶠ i in 𝒰, err i ≤ δ) (b : ∀ l, Z.stages.Fine (r l))
    (l : ∀ᶠ i in 𝒰, let N := Z.level i
      (1 + (Z.plan i).slack) ^ (2 * m + 1) * E.volume * (N.mass v fun j => (f i ((N.list v).point j)).len (θ - δ - N.height v D)) ≤
        N.copies * len (Finset.univ.sup fun l => (mix (N.jets v (D + E)).block (r l i ∘ (N.list v).point) * N.read v (D + E) (Z.sect v z D u i)).lattice)
          (ball (θ - δ - N.height v D - N.height v E)) + err i) : ∀ᶠ i in 𝒰, let N := Z.level i
      1 * E.volume * (N.mass v fun j => (f i ((N.list v).point j)).len (θ - Z.cross v v D)) ≤
        N.copies * len (Finset.univ.sup fun l => (mix (N.jets v (D + E)).block (r l i ∘ (N.list v).point) * (Z.read v D (D + E) i * u i)).lattice)
          (ball (θ - Z.cross v v (D + E))) + δ * (3 * E.volume + 6) := by
  choose s b using fun l => (Z.stages.limited_jets v (b l) (D + E)).exists_le
  filter_upwards [e, l, eventually_all.2 b, eventually_all.2 fun l => h.upper (θ - Z.cross v v (D + E) - s l),
    Metric.tendsto_nhds.1 (Z.tendsto_height v D) _ (half_pos p), Metric.tendsto_nhds.1 (Z.tendsto_height v E) _ (half_pos p)] with i e l b h t t' N
  obtain ⟨⟨t, _⟩, t', _⟩ := And.intro (abs_lt.1 t) (abs_lt.1 t')
  have B (x : Fin n → Bop K) (t) : (Finset.univ.sup fun l => (x l).lattice) ≲ ball t := finsetSup_within_iff.2 fun _ _ => Bop.lattice_within_ball ..
  have M := (N.mass v).mono' (.of_finite _) (.of_finite _) fun j => ((f i ((N.list v).point j)).len_depth_mono (s := θ - Z.cross v v D) (by linarith)).trans
    (len_add_depth (Bop.rank_le_one _) (θ - δ - N.height v D) (show 0 ≤ 2 * δ by positivity))
  have X (x y : Fin n → Bop K) (h : ∀ l, (x l).lattice ≤ (y l).lattice ⊔ ball (θ - Z.cross v v (D + E))) :
      len (Finset.univ.sup fun l => (x l).lattice) (ball (θ - δ - N.height v D - N.height v E)) ≤ len (Finset.univ.sup fun l => (y l).lattice) (ball (θ - Z.cross v v (D + E))) :=
    (len_mono_right _ (ball_le_ball (by rw [map_add]; linarith)) (B x (θ - Z.cross v v (D + E)))).trans <| (len_mono_left (Finset.sup_le fun l k =>
      (h l).trans (sup_le_sup_right (Finset.le_sup (f := (y ·|>.lattice)) k) _)) _ (sup_within_iff.2 ⟨B y _, .rfl⟩)).trans (by simp)
  have := E.volume_nonneg
  dsimp only at l
  grw [X _ (fun l => mix (N.jets v (D + E)).block (r l i ∘ (N.list v).point) * (Z.read v D (D + E) i * u i)) fun l => ?_] at l
  · replace M := M.trans_eq (c := (N.mass v fun j => (f i ((N.list v).point j)).len (θ - δ - N.height v D)) + 2 * δ) (by simp)
    linarith [mul_le_mul_of_nonneg_left M this, mul_nonneg p.le this, le_mul_of_one_le_left (mul_nonneg this ((N.mass v).nonneg (b := .of_finite _) fun j =>
      (f i ((N.list v).point j)).len_nonneg (θ - δ - N.height v D))) (one_le_pow₀ (n := 2 * m + 1) (le_add_of_nonneg_right (Z.plan i).slack_pos.le))]
  obtain ⟨x, d, h⟩ := h l
  refine le_trans ?_ ((Bop.lattice_add_le ..).trans (sup_le_sup ((d.lattice_mul_le _).trans_eq (twist_zero _)) (Bop.deep_iff.1 ((b l).mul h).neg)))
  simp [mul_sub, mul_assoc, N]

theorem constants {α : Type} [Fintype α] (D E : α → Divisor (m + 1)) {θ : α → ℝ} {ε : ℝ} (e : 0 < ε) (p : ∀ j, 0 < θ j) (F : α → Fin 3 → Norm m × Divisor (m + 1))
    (a : ∀ j k, Ample (F j k).2) : ∃ δ > 0, ∃ Θ ≥ 1, ∃ ρ > 0, ∃ n > 0,
      (∀ j, (0 < θ j - δ ∧ θ j - δ + 4 ≤ Θ) ∧ δ * (3 * (D j).volume + 6) ≤ ε ∧ δ * (3 * (E j).volume + 6) ≤ ε) ∧
      (∀ᶠ i in 𝒰, ∀ j k, (Z.level i).Fits ρ (F j k).1 (F j k).2) ∧
      ∀ᶠ i in 𝒰, (3 * Fintype.card α / (n : ℕ) + 18 * (4 * (m + 1) * (Z.plan i).slack)) * Θ * ρ ≤ δ := by
  have S (c : ℝ) := (continuous_mul_const c).tendsto' 0 0 (zero_mul c) |>.eventually_le_const e
  obtain ⟨δ, d, h⟩ := (eventually_all.2 fun j => (eventually_lt_nhds (p j)).and ((S (3 * (D j).volume + 6)).and (S (3 * (E j).volume + 6)))).exists_gt
  obtain ⟨Θ, q, k⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun j => (eventually_ge_atTop (θ j - δ + 4)).and
    (eventually_all.2 fun k => eventually_gt_atTop (F j k).2.volume))).exists
  obtain ⟨n, r, l⟩ := ((eventually_gt_atTop 0).and ((((tendsto_const_div_atTop_nhds_zero_nat (3 * Fintype.card α : ℝ)).mul_const Θ).mul_const Θ).eventually_lt_const
    (u := δ) (by simpa))).exists
  refine ⟨δ, d, Θ, q, Θ, one_pos.trans_le q, n, r, fun j => ⟨⟨sub_pos.2 (h j).1, (k j).1⟩, (h j).2⟩, eventually_all.2 fun j => eventually_all.2 fun u => ?_,
    ((((Z.tendsto_err 18).const_add _).mul_const Θ).mul_const Θ).eventually_le_const (by rwa [add_zero])⟩
  exact (Z.ready _ (a j u)).and (((Z.rank_all _ _).eventually_le_const ((k j).2 u)).mono fun i => (le_div_iff₀' (Z.level i).copies_pos).2)

instance (i R S Ω p π) : Nonempty {F // (Z.level i).Reads R S Ω p π F} := ⟨0, by simp, by simp, fun _ _ _ _ => .zero⟩

theorem makes {φ π : I → _ → _} {A Good}
    (hA : ∀ x ∈ A, (fun i => φ i (x i)) ∈ points 𝒰 Z.disc W ∧ (fun i => π i (x i)) ∈ points 𝒰 Z.disc W ∧
      ∃ γ, ∀ᶠ i in 𝒰, π i (x i) = (L.toG γ * (φ i (x i)).1, L.toSL γ • (φ i (x i)).2))
    (H : ∀ {α : Type} [Fintype α] (D E : α → Divisor (m + 1)) (θ : α → ℝ) (u : α → I → Bop K) (z ε R S Ω T) (p : O → Set G × ℝ), 0 < ε → (∀ j, 0 < θ j) →
      (∀ j, (D j).support ⊆ W ∧ (E j).support ⊆ W) → (∀ j, Z.Keeps v z (D j) (D j + E j) (u j)) → (∀ j i, (Z.coef v (D j) i * u j i * z i).On R) →
      Fresh C R S Ω → T ⊆ R → (∀ o, (p o).1 ∈ 𝓝 1 ∧ 0 < (p o).2) → ∃ F : ∀ i, {F // (Z.level i).Reads R S Ω (p (out i)) (π i) F}, ∀ j,
        let f := fun i x => (F i).1 x (Z.sect v z (D j) (u j) i)
        Good (D j) (E j) (θ j) ε T (u j) f ∧ ∀ᶠ i in 𝒰, Z.copies i * (Z.read v (D j) (D j) i * u j i).len (θ j - Z.cross v v (D j)) ≤
          1 * (D j).volume * ((Z.level i).mass w fun l => (f i (((Z.level i).list w).point l)).len (θ j - Z.cross v v (D j))) + ε) :
    Z.stages.Makes v w φ W A Good := by
  intro α ρ _ _ D E θ y P Q p q c ε T e pos cT hD hE hy h
  have := Fintype.ofFinite α
  choose hP hQ lp lq mem clear acts using h
  have off (r i x) : (c r i x).On (C.room 4)ᶜ := let ⟨_, l, _, o⟩ := mem r; (o i x).mono l
  choose N n rel using fun r => Z.eventually_relates v (hP r) (hQ r) (lp r) (lq r) (acts r) (clear r · · |>.1) (off r)
  have sites : ∀ᶠ S in Site.large, ∀ r i x, (c r i x).On S := eventually_all.2 fun r =>
    let ⟨_, _, s, o⟩ := mem r; (Site.eventually_subset s).mono fun _ l _ _ => (o ..).mono l
  obtain ⟨z, lz, keeps, rel⟩ := Z.prepare v D (D + E) hy lp lq rel sites
  have lim {u} (D) (h : Limited 𝒰 u) := ((Z.limited_vertex v D).mul h).mul lz
  obtain ⟨R, cR, room, sub, oc, oy, op, oq⟩ := Site.exists_large ((Site.eventually_subset (C.countable 4)).and ((Site.eventually_subset cT).and (sites.and
    ((exists_sites fun j => lim (D j) ((Z.stages.limited_lift v (D j)).mul (hy j).1)).and ((exists_sites fun r => lim (P r) (lp r)).and
      (exists_sites fun r => lim (Q r) (lq r)))))))
  obtain ⟨⟨S, Ω, fresh⟩, U, s, small, near⟩ := And.intro (exists_fresh cR room) (inter_mem (iInter_mem.2 n) Z.ball_mem)
  obtain ⟨F, H⟩ := H D E θ _ z ε R S Ω T (fun o => (U o, s o)) e pos (fun j => ⟨hD j, hE j⟩) keeps oy fresh sub small
  refine ⟨fun D => .mk' (fun u i x => (F i).1 x (Z.sect v z D u i)) fun _ _ => by ext1; ext1; simp [sect, mul_add, add_mul, add_smul], fun r x k => ?_, H⟩
  obtain ⟨a, b, γ, eq⟩ := hA x k
  obtain ⟨-, _, ⟨_, _, one, M⟩, inv⟩ := clear r _ a
  replace inv := inv _ b _ ⟨γ, rfl⟩ (by filter_upwards [M, eq] with i M e using M (_, _) _ (by simp [e, mem_of_mem_nhds (one _).1, (one _).2, -mul_inv_rev]))
  replace rel := Z.null_of_relates v (F := fun i => (F i).1 (x i)) (rel r) b cR (fresh.countable.mono (subset_union_right.trans subset_union_left)) room
    fresh.disjoint.subset_compl_right (fun i => ⟨On.inter (oc ..) (off r i _), op r i, oq r i⟩)
    (near.mono fun i n => ⟨(F i).2.mul _, fun _ _ l => (F i).2.deep _ _ _ fun A B k => l A B fun _ y => mem_iInter.1 (n _ _ (k y)).1 r⟩)
  obtain ⟨⟨t, low⟩, s, d⟩ := And.intro (Z.exists_low v (hP r) b) (lim (P r) (lp r)).exists_le
  intro θ δ p
  filter_upwards [rel θ _ (half_pos p), inv (θ - (s + t - 1)) _ (half_pos p), low, d, near] with i a b low d n
  exact add_halves δ ▸ (a.sub (b.mul_right ((F i).2.deep (x i) _ (s + t) fun A B k => le_smul (low A B fun _ y => (n _ _ (k y)).2) d fun _ _ => le_rfl))).of_eq
    (by simp [sect, sub_mul])

namespace Orders
variable {Z} (R : Z.Orders)

theorem Frac.integral {R : Z.Orders} (h : R.Frac v W D f) : Z.stages.Integral v D f := ⟨h.mem, h.deep⟩

variable (Z) in
def Upper (v : Norm m) (D E : Divisor (m + 1)) (θ ε : ℝ) (S : Set Site) (u : I → Bop K) (a : I → G × Pt (m + 1) → Bop K) : Prop :=
  ∃ (n : ℕ) (r : Fin n → _), (∀ l, Z.stages.Integral v E (r l) ∧ ∀ i, Off S (r l i)) ∧ ∀ᶠ i in 𝒰, let N := Z.level i
    1 * E.volume * (N.mass v fun j => (a i ((N.list v).point j)).len (θ - Z.cross v v D)) ≤
      N.copies * len (Finset.univ.sup fun l => (mix (N.jets v (D + E)).block (r l i ∘ (N.list v).point) * (Z.read v D (D + E) i * u i)).lattice)
        (ball (θ - Z.cross v v (D + E))) + ε

theorem upper [∀ o, (Z.outline o).Slight m] {des : O → Design G} {S T : Set Site} {n ε} (keeps : Z.Keeps v z D (D + E) u) (p : 0 < δ) (e : ∀ᶠ i in 𝒰, err i ≤ δ)
    (l : δ * (3 * E.volume + 6) ≤ ε) (s : S ⊆ Tᶜ)
    (F : ∀ a : I → _ → Bop K, (∀ i x, (a i x).On S) → (∀ᶠ i in 𝒰, a i = 0 ∨ Ample E ∧ (Z.level i).IsFrac R.back v (des (out i)) W E (a i)) → R.Frac v W E a)
    (H : Ample D → Ample E → ∀ᶠ i in 𝒰, (Z.level i).Upper R.back v (des (out i)) W S n D E (θ - δ) (err i) (Z.sect v z D u i) (f i))
    (zero : ¬Ample D → f = 0) : Upper Z v D E θ ε T u f := by
  by_cases a : Ample D ∧ Ample E
  swap
  · have : 0 ≤ ε := l.trans' (by have := E.volume_nonneg; positivity)
    refine ⟨0, 0, nofun, .of_forall fun i => ?_⟩
    obtain a | a := not_and_or.1 a
    exacts [by simp [zero a, Deep.zero.len, this], by simp [volume_zero (C := C) a, this]]
  have : Nonempty {r : Fin n → G × Pt (m + 1) → Bop K // ∀ l x, (r l x).On S} := ⟨0, by simp⟩
  obtain ⟨r, H⟩ := ((H a.1 a.2).mono fun _ => exists_subtype).choice
  have I (l) := (F (fun i => (r i).1 l) (fun i => (r i).2 l) (H.mono fun _ H => .inr ⟨a.2, H.1 l⟩)).integral
  exact ⟨n, _, fun l => ⟨I l, fun i x => ((r i).2 l x).mono s⟩, (Z.upper_limit keeps p e (fun l => Z.stages.fine (I l).1) (H.mono fun _ => And.right)).mono fun _ h =>
    le_trans h (add_le_add_right l _)⟩

open Classical in
theorem make (v) (hW : (std (m + 1) 1).support ⊆ W) : Z.stages.Makes v v (fun _ => id) W (points 𝒰 Z.disc W) fun D E θ ε S u a =>
    R.Frac v (D.support ∪ (std _ 1).support) D a ∧ Upper Z v D E θ ε S u a := by
  have := R.slight
  refine Z.makes (π := fun _ => R.back.rep) (fun x k => have j := rep_mem_points Z.based R.back k
    ⟨k, j, Linked.exists_eq k.1 j.1 ⟨{1}, by simp, fun _ => ⟨1, by simp⟩⟩ (linked_rep _ x)⟩) fun D E θ u z ε A S Ω T p e pos sub keeps on fresh hT hp => ?_
  obtain ⟨δ, d, Θ, big, ρ, q, n, pn, const, fits, err⟩ := Z.constants D E e pos (fun j => ![(v, amplify (D j)), (v, amplify (E j)), (v, amplify (D j) + amplify (E j))])
    (by simp [Fin.forall_fin_succ, ample_amplify, ample_add])
  choose s₁ m₁ F₁ using fun j => R.exists_designs v (D := D j) le_rfl
  choose s₂ m₂ F₂ using fun j => R.exists_designs v (sub j).2
  have N (o) := ((Z.outline o).spec W).neBot R.back
  choose des H i₁ i₂ using fun o => ((Level.eventually_make C (Z.outline o) R.back v big q pn (hp o) fresh fun j => ⟨amplify_subset (sub j).1 hW,
    amplify_subset (sub j).2 hW, ample_amplify _, ample_amplify _, (const j).1⟩).and ((eventually_all.2 (m₁ · o)).and (eventually_all.2 (m₂ · o)))).exists
  obtain ⟨F, H⟩ := skolem.1 <| (Z.inside v R.back W).mp <| fits.mp <| (eventually_all.2 fun j => (keeps j).deep).mp <| (Z.fine H).mono fun i H d f b =>
    exists_subtype (H b (fun j => ⟨f j 0, f j 1, f j 2⟩) _ fun j => ⟨on j i, d j⟩)
  refine ⟨F, fun j => ?_⟩
  intro f
  have frac := F₁ j des (i₁ · j) f ⟨_, sdiff_subset_compl .., fresh.countable.mono sdiff_subset, fun i x =>
      (F i).2.sites x (Z.on_sect v fresh.subset (on j i))⟩ <| H.mono fun i H => by
    by_cases a : Ample (D j)
    exacts [.inr ⟨a, by simpa only [amplify_eq a] using! (H j).2.1⟩, .inl (by simp [f, Z.sect_zero v a, Pi.zero_def])]
  refine ⟨⟨frac.mono Finset.subset_union_left, ?_⟩, (Z.lower_limit (keeps j) d err (fun a => H.mono fun _ H => by simpa only [amplify_eq a] using! (H j).1)
    (s := -Z.cross v v (D j) - 1) (Weight.eventually_forall fun l => frac.deep.elim fun _ h => h _ (Z.point_mem v l _) _
      (by simp only [Z.cross_eq v v (Z.point_pieces v l), sub_one_lt]))).mono fun _ h => h.trans (add_le_add_right (const j).2.1 _)⟩
  exact R.upper (keeps j) d (err := fun i => 18 * (4 * (m + 1) * (Z.plan i).slack) * Θ * ρ) (S := (A ∪ S ∪ Ω) \ A) (n := n)
    (err.mono fun _ => le_trans (by gcongr ?_ * _ * _; exact le_add_of_nonneg_left (by positivity))) (const j).2.2 (fun _ k i => k.2 (hT i))
    (fun a o => F₂ j des (i₂ · j) a ⟨(A ∪ S ∪ Ω) \ A, fun _ k i => k.2 (fresh.subset i), fresh.countable.mono sdiff_subset, o⟩)
    (fun a b => H.mono fun _ H => by simpa only [amplify_eq a, amplify_eq b] using! (H j).2.2) fun a => by simp [f, Z.sect_zero v a, Pi.zero_def]

variable (Z) in
def Alike (v w : Norm m) (φ : I → G × Pt (m + 1) → G × Pt (m + 1)) : Prop :=
  ∃ (β : _) (g : I → G) (A : O → Finset G), w = (β * v.1, v.2) ∧ (∀ i, g i ∈ A (out i)) ∧ ∀ j,
    Linked L (fun i => shift (g i, β) (Z.point w j i)) (fun i => φ i (Z.point w j i)) ∧ ∃ C, IsCompact C ∧ ∀ᶠ i in 𝒰, (φ i (Z.point w j i)).1 ∈ C

theorem shift_point (β : SL(m + 1, ℚ_[ℓ])) (w j W) : (fun i => shift (1, β) (Z.point w j i)) ∈ points 𝒰 Z.disc W :=
  let ⟨W', _, l, c, _⟩ := (eventually_covers β W).exists; points_anti l (shift_mem_points (g := (1, β)) Z.based c (Z.point_mem w j W'))

theorem linked_mem {g : I → G} {β j y} : Linked L (fun i => shift (g i, β) (Z.point w j i)) y → (∃ C, IsCompact C ∧ ∀ᶠ i in 𝒰, (y i).1 ∈ C) →
    y ∈ points 𝒰 Z.disc W := by
  rintro ⟨_, a, k⟩ ⟨_, b, l⟩
  choose γ k e using k
  obtain rfl := funext e
  exact smul_mem_points (x := fun i => shift (1, β) (Z.point w j i)) Z.based (shift_point β w j W) a b (l.mono fun i l => ⟨k i, l⟩)

include R in
theorem moved {φ} (h : Alike Z v w φ) : Z.stages.Makes v w φ W (range (Z.point w)) fun D _ _ _ _ _ a =>
    (∃ S ⊆ (C.room 4)ᶜ, S.Countable ∧ ∀ i x, (a i x).On S) ∧ ∀ t < -Z.cross v v D, ∀ᶠ i in 𝒰, ∀ l, Deep t (a i (((Z.level i).list w).point l)) := by
  have := R.slight
  obtain ⟨β, g, B, rfl, mem, h⟩ := h
  refine Z.makes (π := fun i => R.back.rep ∘ shift (g i, β)) (forall_mem_range.2 fun j =>
    have a := linked_mem (W := W) (h j).1 (h j).2
    have b := linked_mem (W := W) (linked_rep R.back fun i => shift (g i, β) (Z.point _ j i))
      ⟨_, L.isCompact_window, .of_forall fun _ => subset_closure (R.back.subset (R.back.mem_baseRegion _))⟩
    ⟨a, b, (h j).1.exists_eq a.1 b.1 (linked_rep ..)⟩) fun D E θ u z ε A S Ω T p e pos _ keeps on fresh _ hp => ?_
  let F (j) := (amplify (D j)).mapDomain (β • ·)
  have amp (j) : Ample (F j) := by simpa [Ample, F] using ample_amplify (D j)
  obtain ⟨δ, d, Θ, big, ρ, q, n, pn, const, fits, err⟩ := Z.constants D E e pos (fun j => ![(v, amplify (D j)), ((β * v.1, v.2), F j), ((β * v.1, v.2), F j + F j)])
    (by simp [Fin.forall_fin_succ, ample_amplify, ample_add, amp])
  obtain ⟨W', c⟩ := ((finite_iUnion fun j => (amplify (D j)).support.finite_toSet.union (finite_range (Function.uncurry Wall.coord))).image (β • ·)).exists_finset
  replace c (j l k) := (c _).2 ⟨l, mem_iUnion.2 ⟨j, k⟩, rfl⟩
  have H := Z.fine fun o => Level.eventually_all fun g : B o => Level.eventually_moved (W := W') C (Z.outline o) R.back v big q pn (hp o) fresh (g, β) fun j =>
    ⟨fun l k => c j l (.inl k), fun l k => .inl (c j l k), ample_amplify _, (const j).1⟩
  obtain ⟨F, H⟩ := skolem.1 <| (Z.inside (β * v.1, v.2) R.back W').mp <| fits.mp <| (eventually_all.2 fun j => (keeps j).deep).mp <|
    (Weight.eventually_forall (p := fun i j => (((Z.level i).list v).point j).2.translate β⁻¹.1 ∈ (Z.level i).set W') fun j => 
      by simpa only [shift] using Z.mem_set (shift_point β⁻¹ v j W')).mp <|
      H.mono fun i H k d f b => exists_subtype (H ⟨_, mem i⟩ b k (fun j => ⟨f j 0, f j 1, f j 2⟩) _ fun j => ⟨on j i, d j⟩)
  refine ⟨F, fun j => ?_⟩
  intro f
  have deep (t) (l : t < -Z.cross v v (D j)) : ∀ᶠ i in 𝒰, ∀ l, Deep t (f i (((Z.level i).list (β * v.1, v.2)).point l)) := by
    by_cases a : Ample (D j)
    swap; · simp [f, Z.sect_zero v a, Deep.zero]
    filter_upwards [H, ((Z.slack_arbitrarily_small.const_mul 5).neg.sub (Z.tendsto_height v (D j))).eventually_const_le (u := t) (by linarith)] with i H k l
    exact Deep.mono (by simpa only [amplify_eq a] using! (H j).2 l) k
  exact ⟨⟨⟨_, sdiff_subset_compl .., fresh.countable.mono sdiff_subset, fun i x =>
    (F i).2.sites x (Z.on_sect v fresh.subset (on j i))⟩, deep⟩,
    (Z.lower_limit (keeps j) d err (fun a => H.mono fun _ H => by simpa only [amplify_eq a] using! (H j).1) (deep _ (sub_one_lt _))).mono fun _ h =>
      h.trans (add_le_add_right (const j).2.1 _)⟩

open Classical in
def twigs {y : O → Leaf.Roots SteinbergRankThree.Half.Cl} (h : ∀ o, (Z.outline o).area.centre = Leaf.Roots.up (y o)) : (Z.tower h).Twigs where
  Frac v D := R.Frac v (D.support ∪ (std _ 1).support) D
  mem := Frac.mem
  deep := Frac.deep
  slow := slow 𝒰 out
  isSlow := R.isSlow
  perm h := h.perm
  diag {_ D E _ _} t h := (R.frac_diag (W := D.support ∪ E.support ∪ (std _ 1).support) t (by simp) fun k => (h k).mono (Finset.union_subset_union_left
    (Finsupp.support_add.trans (Finset.union_subset_union_right Finsupp.support_smul)))).mono fun _ => Frac.integral
  diag_std t h := R.frac_diag t (by simp) fun k => (h k).mono (Finset.union_subset
    (Finsupp.support_add.trans (Finset.union_subset_union_right Finsupp.support_smul)) Finset.subset_union_right)
  Alike := Alike Z
  walls := (std _ 1).support
  make v := R.make v
  moved h _ := R.moved h
  alike_shift g _ _ := ⟨g.2, fun _ => g.1, fun _ => {g.1}, rfl, by simp, fun j => ⟨⟨{1}, by simp, fun _ => ⟨1, by simp⟩⟩, ((Z.point_mem _ j ∅).1.shift g).compact⟩⟩
  alike_step W g _ k := let ⟨_, c, h⟩ := W.compact
    ⟨1, g, W.steps, by simp, k, fun j => ⟨⟨_, c.image continuous_snd, fun i => by
      obtain ⟨γ, e⟩ := W.back_mem ((Z.point _ j i).1 * g i)
      exact ⟨γ, ⟨_, h ((Z.point _ j i).1 * g i), by simp [← e]⟩, by simp [Walk.step, shift, ← e]⟩⟩, _, c.image continuous_fst, .of_forall fun _ => ⟨_, h _, rfl⟩⟩⟩

end Orders
end Levels
end SteinbergForms.Filling.Limit
