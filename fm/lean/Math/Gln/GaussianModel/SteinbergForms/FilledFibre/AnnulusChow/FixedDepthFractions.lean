import Gln.GaussianModel.SteinbergForms.FilledFibre.AnnulusChow.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.ChowGenericFibre.RegularForm
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.InsideCircle

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField MeasureTheory Filter Topology Set
open SteinbergForms.Filling.Stokes SteinbergForms.Filling.Stokes.Make
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt Roots Rim)
open scoped NNReal Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [MeasureSpace G] {L : Setting K (m + 1) Γ G} {b : Stage.Back L} {A : Leaf.Annulus} {Y : Set (Pt (m + 1))} {Q : Problem K (m + 1) G} {c : Rim}
  {α β κ θ δ ε η μ ρ w N : ℝ} {ψ : Pt (m + 1) → ℝ} {a : G × Pt (m + 1) → Bop K}

theorem pole_mem_poles (w) : pole m w ∈ poles (coords m) := sum_mem fun _ _ => single_mem ..

def scaled (ψ : Pt (m + 1) → ℝ) (a : G × Pt (m + 1) → Bop K) (x : G × Pt (m + 1)) : Bop K := a x * (power K (1 - ψ x.2)).1

theorem Problem.Affords.scaled {B M x} (h : Q.Affords B N θ M (ψ x.2) x (a x)) : Q.Affords B N θ M 0 x (scaled ψ a x) := fun Λ i =>
  (len_mono_left (sup_le_sup_left (by rw [Chow.scaled, Limit.lattice_mul_power, twist_twist]; exact twist_le_twist (by linarith) le_rfl) _) _
    (cost_bounded_by_twist_of_ball_le (Q.ball_le i) (pair_within ..) _)).trans (h Λ i)

theorem column_scaled {S x} (o : (a x).On S) (h : Q.new * a x = a x ∧ (a x).On Q.freeᶜ) (d : Deep (ψ x.2 - 1) (a x)) : Q.Column S (scaled ψ a x) :=
  ⟨(o.inter h.2).mul (Bop.on_power ..), d.mul (.power _), by rw [scaled, ← mul_assoc, h.1]⟩

theorem le_sum_scaled (X : L.Listing (gauss m) {c}) (z : ∀ j, ψ (X.point j).2 = 0) :
    ∑ j, X.share (X.leaves j) * (a (X.point j)).len θ - 1 ≤ ∑ j, X.share (X.leaves j) * (scaled ψ a (X.point j)).len θ := by
  have s := X.sum_share 1; simp only [Pi.one_apply, mul_one, Finset.sum_singleton] at s
  rw [← s, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => (mul_sub_one ..).ge.trans (mul_le_mul_of_nonneg_left ?_ (by have := X.covolume_pos; unfold Setting.Listing.share; positivity))
  rw [scaled, Limit.len_mul_power, z, sub_zero]
  linarith [((a (X.point j)).len_sub_len_mem (sub_one_lt θ).le).2, (Bop.count_le_rank θ (a (X.point j))).trans (Bop.rank_le_one _)]

theorem Long.scaled {l} (h : Long b Y c θ l a) (z : ∀ z ∈ Y, ψ z = 0) : Long b Y c θ (l - 1) (scaled ψ a) :=
  Eventually.mono h fun _ h => h.mono fun _ h c i => (h c i).mono fun X h k => (sub_le_sub_right (h k) 1).trans (le_sum_scaled X fun j => z _ ((k j).2 (X.point_mem j).2))

variable (b) in
theorem exists_movable_stock (two : 2 ≤ m) : ∃ s : Stock L b.home, ∀ c, ∃ᶠ X in Limit.lists L (gauss m) {c}, X.unit = s.unit ∧ ∀ j, X.leaves j ⊆ b.home ∧ X.piece j ⊆ s.reach {c} := by
  obtain ⟨κ, p, h⟩ := L.exists_movable two
  suffices ∀ V : Finset Rim, ∃ Y, Leaf.Bounded Y ∧ ((V : Set Rim).Pairwise Rim.Apart → ∃ᶠ X in Limit.lists L (gauss m) V, X.unit = κ ∧ ∀ j, X.leaves j ⊆ b.home ∧ X.piece j ⊆ Y) by
    choose Y y k using this; exact ⟨⟨κ, p, Y, y, fun a => (k _ a).filter_mono lists_le_lists⟩, fun _ => k _ (by simp)⟩
  intro V
  obtain ⟨B, ⟨R, l, e, p, bd⟩, g⟩ := Leaf.Grids.generic_bounded (gauss m) V
  obtain ⟨R', l, h⟩ := h _ b.subset b.isOpen b.nonempty R l
  refine ⟨{z | ‖z.entry‖ ≤ R' ∧ e ≤ ‖z.base.log‖}, ⟨R', l, e, p, fun _ => id⟩, fun ap => frequently_iff.2 ?_⟩
  rintro _ ⟨_, ⟨a, x, _, y, rfl⟩, M, z, rfl⟩
  obtain ⟨t, y, l⟩ := (mem_lift'_sets (by exact fun _ _ l _ h j x m => l (h j x m))).1 y
  obtain ⟨⟨U, r⟩, ⟨u, p⟩, y⟩ := ((basis_sets _).prod Metric.nhds_basis_closedBall).mem_iff.1 y
  obtain ⟨D, z⟩ := (mem_iInf_of_directed (directed_of_isDirected_le fun _ _ l => principal_mono.2 fun _ h _ k => by exact h _ (l k)) _).1 z
  obtain ⟨X, ⟨mov, eq, h⟩, x, k⟩ := ((h (gauss m) V ap (fun c i => (g c i).mono fun _ => .imp fun _ j => (bd _ j).1) D D.2 U u r p).and_eventually (Eventually.and x
    (Setting.eventually_generic (p := fun _ z => e ≤ ‖z.base.log‖) fun c i => (g c i).mono fun _ ⟨_, j⟩ => by simpa using (bd _ j).2))).exists
  exact ⟨X, ⟨⟨x, l fun j _ i => y ⟨mem_smul_set_iff_inv_smul_mem.1 ((h j).1 i.1).2, mem_closedBall_zero_iff.2 ((abs_dist.trans (dist_eq_norm' ..)).trans_le ((h j).2 _ i.2).2)⟩⟩,
    z mov⟩, eq, fun j => ⟨(h j).1.trans inter_subset_left, fun z i => ⟨((h j).2 z i).1, k j z i⟩⟩⟩

theorem HoldsForStageData.every {ι : Type} [Finite ι] {p : ι → ∀ {R Y}, AffinoidFractionData b R A Y → Prop} (h : ∀ i, HoldsForStageData b A Q (p i)) : HoldsForStageData b A Q fun t => ∀ i, p i t :=
  (HoldsForStageData.all finite_univ fun i _ => h i).mono fun _ _ h i => h i trivial

theorem holds_of_generic (h : A.set μ ∈ generic c) : A.Holds μ c := by
  obtain ⟨z, i, a, b⟩ := (Eventually.and h ((generic_mem c A.centre).and (A.holes.eventually_all.2 fun x _ => generic_mem c x.1))).exists
  exact ⟨a ▸ i.1, fun x k => b x k ▸ i.2 x k⟩

theorem eventually_circle (h : Mild A (coords m) ψ) (y : Roots ℂ_[ℓ]) {r : ℝ≥0} (p : 0 < r) : HoldsForStageData b A Q fun t => ∀ {S : L.Fun} {v},
    S.IsBoundedByPow univ {z ∈ region A (coords m) t.quality | ‖z.base - y‖₊ = r} (fun z => Leaf.pw (ψ z + θ)) → Deep 0 v →
      ∀ x : G × Pt (m + 1), ‖x.2.base - y‖₊ = r → Deep (ψ x.2 + θ - 1) (t.fractionData.frac v x S) := by
  refine ⟨1, one_pos, .of_forall fun _ Y _ int R _ _ _ => ?_⟩
  obtain ⟨V, big, near⟩ := exists_balls int b.isCompact h one_half_pos
  filter_upwards [of_radius near, eventually_region big 0, Make.eventually_wide (NNReal.coe_pos.2 p), eventually_err one_half_pos] with t near sub wide err S v le d x e
  refine (t.fractionData.deep_frac (t := ψ x.2 + θ - 1 / 2) d fun i => le.mono (subset_univ _) (fun z k => ⟨sub.1 (near _ i _ (b.mem_moves _) z k.1).1, ?_⟩)
    fun z k => Leaf.negPower_anti (by linarith [neg_le_of_abs_le (near _ i _ (b.mem_moves _) z k.1).2])).mono (by linarith [err.2.2])
  have : ‖z.base - x.2.base‖₊ < ‖x.2.base - y‖₊ := e ▸ Make.base_move _ x.2 ▸ (k.2.trans_eq t.outer_eq).trans_lt wide.1
  rw [← sub_add_sub_cancel _ x.2.base, IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm this.ne, max_eq_right this.le, e]

variable (b Y Q c N θ η ψ a) in
structure Serves (B M l : ℝ) : Prop where
  new (x) : Q.new * a x = a x ∧ (a x).On Q.freeᶜ
  deep (x) : Deep (ψ x.2 - η) (a x)
  affords : ∀ x ∈ b.home ×ˢ Y, Q.Affords B N θ M (ψ x.2) x (a x)
  long : Long b Y c θ l a

theorem Serves.move {B M l V} {g : Equiv.Perm Site} (h : Serves b Y Q c θ η N ψ a B M l) (s : Y ⊆ V) (f : ∀ s ∈ Q.sites, g s = s) :
    Serves b Y Q c θ η N ψ (g • (Prod.snd ⁻¹' V).indicator a) B M l := by
  have all {p : Bop K → Prop} (x) (z : p 0) (h : p (g • a x)) : p ((g • (Prod.snd ⁻¹' V).indicator a) x) := by rw [Pi.smul_apply, indicator]; split <;> simpa
  have same {x} (i : x ∈ b.home ×ˢ Y) : (g • (Prod.snd ⁻¹' V).indicator a) x = g • a x := by simp [s i.2]
  exact ⟨fun x => all (p := fun z => Q.new * z = z ∧ z.On Q.freeᶜ) x (by simp) ⟨by simpa [Q.on_new.fixed fun s i => f s i.1] using congr(g • $((h.new x).1)),
      ((h.new x).2.perm g).mono (by rw [image_compl_eq g.bijective, Site.image_of_fix fun s i => f s (Q.subset i)])⟩,
    fun x => all (p := Deep _) x .zero ((h.deep x).perm g), fun x i => same i ▸ (h.affords x i).perm f, h.long.mono .rfl le_rfl fun x i => by rw [same i, Bop.len_perm]⟩

variable (A c) in
structure Surrounds (𝒟 : Set (Pt (m + 1))) : Prop where
  off : Roots.log c.centre ≠ 0
  hole : ∃ η > 0, ∀ y ∈ A.set 0, η ≤ ‖y - c.centre‖₊
  disc : ∃ r d : ℚ, 0 < r ∧ r < d ∧ d < c.depth ∧ (∀ y ∈ A.set 0, ‖y - c.centre‖₊ ≤ Leaf.pw d) ∧ ∀ z : Pt (m + 1), ‖z.base - c.centre‖₊ ≤ Leaf.pw r → z ∈ 𝒟

variable (A) in
def IsFlat (p : (Rim →₀ ℝ) × ℝ) : Prop := ∃ (β : Rim →₀ ℝ) (t : ℝ), (∀ r, β r ≠ 0 → A.Misses r) ∧ ∀ y ∈ A.set 0, baseWeightValuation y p.1 + p.2 = baseWeightValuation y β + t

set_option maxHeartbeats 800000 in
theorem frequently_serves (two : 2 ≤ m) (s : Stock L b.home) {A' : Leaf.Annulus} {tiny : Rim} {d : ℚ} {C : ℝ} {B : ℕ} {T : Finset ((Rim →₀ ℝ) × ℝ)}
    (shr : ∃ (A₀ : _) (ν : NNRat), (0 : ℝ) < ν ∧ A' = shrink A₀ ν) (pμ : 0 < μ) (holds : A'.Holds μ c) (holds' : A'.Holds μ tiny) (sub : A.set 0 ⊆ A'.set μ)
    (inside : ∀ z ∈ Y, ‖z.base - c.centre‖₊ ≤ Leaf.pw d) (cen : tiny.centre = c.centre) (small : d ≤ tiny.depth) (int : Interior A (coords m) Y)
    (s₁ : Y ⊆ region A' (coords m) B) (s₂ : s.reach {tiny} ∩ A'.zone μ (coords m) 1 ⊆ region A' (coords m) B)
    (dj : Disjoint Q.sites L.sites) (pw : 0 < w) (wC : w ≤ C) (bd : ∀ p ∈ T, ∀ y, |baseWeightValuation y p.1 + p.2| ≤ C) (pN : 0 < N) (pθ : 0 < θ) (l₁ : 8 ≤ β * θ)
    (H : HoldsForStageData b A' Q fun {R Y} t => ∀ᶠ X' in stocked Y s tiny, ∀ᶠ X in stocked Y s c,
      ∀ D : Bop K, D.IsProj → D.On (Q.free ∪ R.all ∪ R.far)ᶜ → Q.new * D = D → D * Q.new = D → D.rank ≤ α + ρ → ∃ p ∈ T, ∃ S, Solution t Q (level w p.1 p.2) S ∧
      JetColengthLeCost t Q (level w p.1 p.2) S {z ∈ region A' (coords m) B | ‖z.base - c.centre‖₊ ≤ Leaf.pw d} B N θ (((N + 1) * κ + β / 2) * θ) ∧
        ((∀ᶠ y in generic c, baseWeightValuation y p.1 + p.2 = 0) ∧ (D.rank - ε) * θ ≤ mean t X.1 X.2 S θ ∨ (∀ᶠ y in generic tiny, baseWeightValuation y p.1 + p.2 = 0) ∧ ρ * θ ≤ mean t X'.1 X'.2 S θ ∧
          (L.left D S).IsBoundedByPow univ {z ∈ region A' (coords m) t.quality | ‖z.base - c.centre‖₊ = Leaf.pw tiny.depth} fun z => Leaf.pw (level w p.1 p.2 z + θ)))
    (shut : ∃ᶠ X in Limit.lists L (gauss m) {tiny}, (X.unit = s.unit ∧ ∀ j, X.leaves j ⊆ b.home ∧ X.piece j ⊆ s.reach {tiny}) ∧
      ∀ S : Set Site, S.Countable → Disjoint Q.sites S → ∃ D : Bop K, D.On (Q.free ∪ S)ᶜ ∧ Q.KilledColumnsShort N κ β X B θ α δ D)
    (l₂ : δ * θ + 2 < ρ * θ) (pη : 0 < η) (lη : η ≤ 1) :
    ∃ᶠ f in fractions A b (low · (|C| • border m) - |C|), ∃ a, (∃ p ∈ T, (∀ᶠ y in generic c, baseWeightValuation y p.1 + p.2 = 0) ∧
      Serves b Y Q c θ η N (level w p.1 p.2) a B (((N + 1) * κ + β) * θ) ((α - ε) * θ - 1)) ∧ ∃ V ⊇ Y, f.1 = (Prod.snd ⁻¹' V).indicator a := by
  have pC := pw.trans_le wC
  obtain ⟨τ, pτ, lτ⟩ := exists_between (lt_min (half_pos pη) (show 0 < 1 / ((N + 1) * θ + C + 1) by positivity))
  rw [lt_min_iff, lt_div_iff₀' (a := τ) (b := 1) (by positivity)] at lτ
  have long {c} (h : A'.Holds μ c) := HoldsForStageData.every (b := b) (Q := Q) fun p : {p : T // ∀ᶠ y in generic c, baseWeightValuation y p.1.1 + p.1.2 = 0} =>
    eventually_lengths two s pμ h (w := w) p.2 pθ one_pos
  have tools := (H.and ((long holds).and (long holds'))).and <| ((eventually_stocked_neBot s pμ holds).and (eventually_exists_deep_fraction (mild_level w 0 0) B pτ)).and <|
    HoldsForStageData.every fun p : T => (eventually_exists_deep_fraction (mild_level w p.1.1 p.1.2) B pτ).and (eventually_circle (θ := θ) (mild_level w p.1.1 p.1.2) c.centre (Leaf.negPower_pos tiny.depth))
  obtain ⟨A₀, ν, pν, rfl⟩ := shr; clear H long
  refine HoldsForStageData.frequently two pν (tools.mono fun {R' _} t dj ⟨⟨H, long, long'⟩, ⟨_, all, _⟩, fine⟩ => ?_) dj pμ sub int
  obtain ⟨X', ⟨stock, shut⟩, H, gen⟩ := (shut.and_eventually (lists_le_lists ((eventually_inf_principal.1 (eventually_comap.1 (H.and (eventually_all.2 long')))).and
    (Eventually.filter_mono lists_le (Setting.eventually_generic (p := fun _ z => z ∈ (shrink A₀ ν).zone μ (coords m) 1 ∧ ‖z.base - c.centre‖₊ = Leaf.pw tiny.depth ∧
      ∀ p ∈ T, (∀ᶠ y in generic tiny, baseWeightValuation y p.1 + p.2 = 0) → level w p.1 p.2 z = 0) (by
        simp only [Finset.mem_singleton, forall_eq]
        exact Eventually.and (generic_zone holds') (((Leaf.Grids.same_base ((gauss m).over tiny) c.centre).2.2.mono (by simp [Rim.size, Leaf.Vertex.over, cen])).and
          (T.eventually_all.2 fun _ _ => eventually_imp_distrib_left.2 generic_level)))))))).exists
  have s₃ (j) : X'.piece j ⊆ region (shrink A₀ ν) (coords m) B := fun z i => s₂ ⟨(stock.2 j).2 i, (gen j z i).1⟩
  obtain ⟨H, long'⟩ := H ⟨stock.1, (stock.2 · |>.1)⟩ ⟨X', fun j => (s₃ j).trans all⟩ rfl
  obtain ⟨D, oD, shut⟩ := shut _ (R'.isSwap.left.union R'.isSwap.right) dj
  obtain ⟨X, H, long⟩ := (H.and (eventually_all.2 long)).exists
  obtain ⟨p, i, S, sol, costs, case⟩ := H D shut.proj (union_assoc .. ▸ oD) shut.new_mul shut.mul_new (shut.rank.2.trans (by nlinarith))
  have := mul_le_mul_of_nonneg_right shut.rank.1 pθ.le
  obtain ⟨⟨big, err, loss, deep⟩, circle⟩ := fine ⟨p, i⟩
  have aff {v x} (dv : Deep 0 v) (h : x.1 ∈ b.home) (k : x.2 ∈ region (shrink A₀ ν) (coords m) B) (l : ‖x.2.base - c.centre‖₊ ≤ Leaf.pw d) :
      Q.Affords B N θ (((N + 1) * κ + β) * θ) (level w p.1 p.2 x.2) x (t.fractionData.frac v x S) := fun Λ j => by
    have x₁ : max (level w p.1 p.2 x.2) 0 ≤ C := max_le (by
      rw [level]; linarith [(low_pole pw.le ((interior_region B).choose_spec.2.1.log_ne k)).2, le_of_abs_le (bd p i x.2.base)]) pC.le
    have x₂ := mul_le_mul (show (N + 1) * θ + max (level w p.1 p.2 x.2) 0 + t.loss ≤ (N + 1) * θ + C + 1 by linarith [loss.2]) err.2.le err.1.le (by positivity)
    linarith [costs.affords sol dj dv pN.le pθ.le ⟨h, big k, k, l⟩ Λ j, loss.2]
  obtain ⟨zero, mean⟩ | ⟨zero, mean, dies⟩ := case
  · obtain ⟨v, ov, dv, long, -⟩ := long ⟨⟨p, i⟩, zero⟩ S sol
    obtain ⟨makes, new⟩ := sol.frac dj ov dv
    refine ⟨_, ⟨_, fun z k => ?_, makes⟩, p, i, zero, new, fun x => (deep sol.toRipe dv x).mono, fun x k => aff dv k.1 (s₁ k.2) (inside _ k.2),
      long.mono (s₁.trans big) (by linarith) fun _ _ => rfl⟩
    have o := log_ne_of_mem k le_rfl; have := (low_pole pw.le o).1
    rw [_root_.map_smul, smul_eq_mul] at this ⊢; rw [level, abs_of_pos pC]
    linarith [neg_le_of_abs_le (bd p i z.base), mul_le_mul_of_nonpos_right wC (low_border_le o)]
  obtain ⟨v, ov, dv, -, long⟩ := long' ⟨⟨p, i⟩, zero⟩ S sol
  replace gen (j) := (gen j _ (X'.point_mem j).2).2
  have x := shut.short (fun j => scaled (level w p.1 p.2) (t.fractionData.frac v · S) (X'.point j)) fun j =>
    ⟨column_scaled ((Bop.exists_on _).choose_spec.2.mono (subset_univ _)) ((sol.frac dj ov dv).2 _) (deep sol.toRipe dv _).mono,
      .scaled (aff dv ((stock.2 j).1 (X'.point_mem j).1) (s₃ j (X'.point_mem j).2) ((gen j).1.trans_le (Leaf.negPower_anti (mod_cast small)))), by
        rw [scaled, ← mul_assoc, t.fractionData.mul_frac (oD.mono (compl_subset_compl.2 subset_union_right))]; exact (circle dies dv _ (gen j).1).mul (.power _)⟩
  linarith [le_sum_scaled (θ := θ) (a := (t.fractionData.frac v · S)) X' fun j => (gen j).2 p i zero]

theorem isFlat {A' : Leaf.Annulus} {p : (Rim →₀ ℝ) × ℝ} (sub : A.set 0 ⊆ A'.set 0) (inside : ∀ y ∈ A.set 0, ‖y - c.centre‖₊ ≤ Leaf.pw c.depth)
    (h : ∀ r ≠ c, p.1 r ≠ 0 → A'.Misses r) : IsFlat A p := by
  refine ⟨p.1.erase c, p.1 c * c.depth + p.2, fun r n y k => ?_, fun y k => ?_⟩
  · have ne : r ≠ c := fun e => n (by simp [e])
    exact h r ne (by rwa [Finsupp.erase_ne ne] at n) y (sub k)
  nth_rw 1 [← p.1.erase_add_single c]; rw [_root_.map_add, flatWeight_single]; simp [Rim.size, inside y k, add_assoc]

theorem Uniform.exists_serves {𝒟 𝒬} (u : Uniform L.toG L.toSL 𝒟 𝒬) (two : 2 ≤ m) (sur : Surrounds A c 𝒟) (pμ : 0 < μ) (holds : A.set μ ∈ generic c) (pε : 0 < ε) :
    ∃ tiny : Rim, (tiny.centre = c.centre ∧ c.depth < tiny.depth ∧ ∃ A : Leaf.Annulus, ∀ y, ‖y - c.centre‖₊ ≤ Leaf.pw tiny.depth → y ∈ A.set 0) ∧ ∃ ρ ∈ Ioc 0 ε,
      ∃ (p : _ → Prop) (Y' : _), Leaf.Bounded Y' ∧ (∃ᶠ X in Limit.lists L (gauss m) {tiny}, p X ∧ ∀ j, X.piece j ⊆ Y') ∧ ∀ β > 0, ∃ N > 0, ∀ {τ κ} (Φ), 0 < τ → 0 ≤ κ →
      ∃ w > 0, ∀ Y, Interior A (coords m) Y → ∀ᶠ B : ℕ in atTop, ∀ᶠ θ : ℕ in atTop, ∃ (T : Finset _) (C : ℝ), ∀ {Q : Problem K (m + 1) G} {α}, Q.Member 𝒬 𝒟 Φ τ α κ →
        Disjoint Q.sites L.sites → (∃ᶠ X in Limit.lists L (gauss m) {tiny}, p X ∧
          ∀ S : Set Site, S.Countable → Disjoint Q.sites S → ∃ D : Bop K, D.On (Q.free ∪ S)ᶜ ∧ Q.KilledColumnsShort N κ β X B θ α ρ D) →
        ∀ η ∈ Ioc (0 : ℝ) 1, ∃ᶠ f in fractions A b (low · (|C| • border m) - |C|), ∃ a, (∃ p ∈ T, (IsFlat A p ∧ ∀ᶠ y in generic c, baseWeightValuation y p.1 + p.2 = 0) ∧
          Serves b Y Q c θ η N (level w p.1 p.2) a B (((N + 1) * κ + β) * θ) ((α - 3 * ε) * θ)) ∧ ∃ V ⊇ Y, f.1 = (Prod.snd ⁻¹' V).indicator a := by
  obtain ⟨off, ⟨η₁, p₁, hole⟩, r, d, pr, rd, dc, inside, dom⟩ := sur
  obtain ⟨s, freq⟩ := exists_movable_stock b two
  obtain ⟨η₂, p₂, log⟩ := A.off
  obtain ⟨tiny, cen, small, disc, ρ, pρ, H⟩ := Uniform.exists_inside (𝒬 := 𝒬) (c := c) (c' := ⟨c.centre, d, pr.trans rd⟩) two s rfl dc off pε
  obtain ⟨e, pe, le⟩ := exists_between (lt_min (half_pos pρ) pε)
  obtain ⟨eρ, eε⟩ := lt_min_iff.1 le
  refine ⟨tiny, ⟨cen, small, disc⟩, e, ⟨pe, eε.le⟩, _, _, s.bounded {tiny}, (freq tiny).mono fun _ h => ⟨h, (h.2 · |>.2)⟩, fun β pβ => ?_⟩
  obtain ⟨N, pN, w₀, pw, H⟩ := H (r := r) u ⟨mod_cast pr, mod_cast rd⟩ dom _ (half_pos pβ)
  refine ⟨N, pN, fun {τ κ} Φ pτ pκ => ⟨_, mul_pos pw pτ, fun Y int => ?_⟩⟩
  obtain ⟨A', shr, ⟨μ', pμ', holds', sub⟩, H⟩ := H Φ pτ pκ le_rfl _ (lt_min p₁ (Real.toNNReal_pos.2 p₂))
  replace pw := mul_pos pw pτ; generalize w₀ * τ = w at *
  replace sub : A.set 0 ⊆ A'.set μ' := fun y i => sub y ⟨min_le_of_left_le (hole y i), inside y i⟩
    (min_le_of_right_le (Real.toNNReal_le_iff_le_coe.2 (log y (by simpa using i.1) (by simpa using i.2))))
  replace holds : A'.Holds μ' c := holds_of_generic (mem_of_superset holds ((set_anti _ pμ.le).trans sub))
  have base {z} (i : z ∈ Y) : z.base ∈ A.set 0 := set_anti _ int.choose_spec.1.le (int.choose_spec.2.2.choose_spec.2 i).1
  have i₁ : Interior A' (coords m) Y := ⟨μ', pμ', int.choose_spec.2.1, int.choose_spec.2.2.imp fun _ h => ⟨h.1, fun _ i => ⟨sub (base i), (h.2 i).2⟩⟩⟩
  have i₂ : Interior A' (coords m) (s.reach {tiny} ∩ A'.zone μ' (coords m) 1) := ⟨μ', pμ', (s.bounded _).subset inter_subset_left, 1, one_pos, inter_subset_right⟩
  filter_upwards [i₁.eventually, i₂.eventually] with B s₁ s₂
  have large {x : ℝ} (p : 0 < x) := (tendsto_natCast_atTop_atTop.const_mul_atTop p).eventually_ge_atTop 8
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (H B), large pβ, large pε, large pρ, large one_pos] with θ ⟨T, flat, H⟩ l₁ l₂ l₃ l₄
  have pθ : (0 : ℝ) < θ := by linarith
  obtain ⟨C, wC, bd⟩ := ((eventually_ge_atTop w).and (T.eventually_all.2 fun p _ => show ∀ᶠ C in atTop, ∀ y, |baseWeightValuation y p.1 + p.2| ≤ C from
    let ⟨C, h⟩ := exists_level_le p.1; (eventually_ge_atTop (C + |p.2|)).mono fun _ l y => (abs_add_le ..).trans ((add_le_add (h y) le_rfl).trans l))).exists
  refine ⟨T, C, fun mem dj shut η ⟨pη, lη⟩ => ?_⟩
  exact (frequently_serves two s shr pμ' holds holds' sub (fun _ i => inside _ (base i)) cen (dc.trans small).le int s₁ s₂ dj pw wC bd pN pθ l₁ (H mem) shut
    (by nlinarith) pη lη).mono fun _ ⟨a, ⟨p, i, z, h⟩, k⟩ => ⟨a, ⟨p, i, ⟨isFlat (c := ⟨c.centre, d, pr.trans rd⟩) (sub.trans (set_anti _ pμ'.le)) inside (flat p i).2, z⟩,
      { h with long := h.long.mono .rfl (by nlinarith) fun _ _ => rfl }⟩, k⟩

end SteinbergForms.Filling.Chow
