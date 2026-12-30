import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.NarrowFractions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.NestedConvexDivisors
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.BaseChange

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Diagonal Diagonal.PartialClassEmbedding
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P ι κ : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {U E N : P → ℝ} {θ : ℝ}

local notation "𝔽" => X.self.Fn

def IsMonomial (z : X.F × (P → ℝ)) : Prop := ∀ᶠ n in late, ∃ φ, (X.chart n).x φ = z.1 ∧ ∀ p, X.val n p φ = z.2 p

theorem nef_nsmul (c : IsConvex U) (k : ℕ) : IsConvex (k • U) := nsmul_mem (S := (convex P).Convex) c k

theorem fn_congr {s t : X.self.Ring} (e : ∀ᶠ n in late, s n = t n) : X.self.fn s = X.self.fn t := by
  rw [← sub_eq_zero, ← map_sub]; exact (UltraPower.mk_eq_zero late).2 (tendsto_const_nhds.congr' (e.mono fun _ e => (sub_eq_zero.2 e).symm))

theorem IsMonomial.mem {z : X.F × _} (h : IsMonomial z) : X.self.embed z.1 ∈ X.self.secs z.2 ∧ ∀ s, Commute (X.self.embed z.1) s := by
  obtain ⟨φ, e⟩ := Filter.skolem.1 h
  rw [← show X.self.fn (fun n => (X.self.variety n).unit (φ n)) = X.self.embed z.1 from fn_congr (e.mono fun _ k => congrArg (UltraPower.diag late) k.1)]
  exact ⟨⟨_, (Tests.Tower.mem_sec (T := X.self.tower) (Model.Near.of_eq (isPolytope_unit <| φ ·) (e.mono fun _ k => funext k.2))).2
    (.of_mem fun n => (X.self.variety n).unit_mem fun _ => le_rfl), rfl⟩, (UltraPower.mk_surjective late).forall.2 fun s =>
    Commute.map (funext fun n => (Subring.mem_center_iff.1 (FormsAsCovers.Tests.Sec.cenUnit (X.self.variety n) (φ n)).2 _).symm) X.self.fn⟩

theorem exists_monomials (c : IsConvex U) {ε : ℝ} (pos : 0 < ε) : ∃ (s : Finset (X.F × _)) (h : s.Nonempty), (∀ z ∈ s, IsMonomial z) ∧ IsConvex (s.sup' h (·.2)) ∧
    ∀ p, |s.sup' h (·.2) p - U p| ≤ ε * X.weak p := by
  classical
  obtain ⟨m, Q, q, near⟩ := X.dense c ε pos
  have c := X.isConvex q
  obtain ⟨s, h, rfl⟩ := q
  refine ⟨s.image fun φ => ((X.chart m).x φ, (X.val m · φ)), h.image _, Finset.forall_mem_image.2 fun φ _ => Nat.hyperfilter_le_atTop ((eventually_ge_atTop m).mono fun n l => ?_),
    by convert c using 1; ext; simp, by simpa using near⟩
  obtain ⟨f, maps, e⟩ := X.mono l
  exact ⟨f φ, by first | exact maps.x φ | exact (maps.x φ).symm, fun p => congr($(e p) φ)⟩

variable (X) in
def ofRat : ℚ →+* X.F := (emb X.k X.F).toRingHom.comp (algebraMap ℚ X.k)

theorem commute_rat (q s) : Commute (ofRat X q) s := by
  rw [← q.num_div_den, div_eq_mul_inv, map_mul, map_intCast]
  exact (Int.cast_commute ..).mul_left (.units_inv_left (u := (Units.mk0 (q.den : ℚ) (by simp)).map (ofRat X).toMonoidHom) (by simpa using Nat.cast_commute ..))

variable (X) in
def rational : (ℕ → ℚ) →+* UltraPower X.F late := (UltraPower.mk late : (ℕ → X.F) →+* _).comp ((ofRat X).compLeft ℕ)

def IsToric (B : (P → ℝ) → Set 𝔽) (E : P → ℝ) : Prop := ∀ e > (0 : ℝ), ∃ (t : ∀ n, Finset (X.E n)) (h : ∀ n, (t n).Nonempty),
  X.Near (e • E) (fun n G => ((t n).sup' (h n) (G ·) : ℝ)) ∧ ∀ c : ∀ n, t n → ℕ → ℚ, X.self.fn (fun n => ∑ ψ, rational X (c n ψ) * .diag late ((X.chart n).x ψ)) ∈ B (e • E)

open Tests FormsAsCovers.Tests.Sec Model in
theorem exists_rationals (n) : ∃ C ≤ constants (X.self.variety n), (∀ c ∈ C, ∃ q, rational X q = c.1) ∧ ∃ t : ℝ → C, Pairwise fun x y => IsUnit (t x - t y) := by
  let g : (ℕ → ℚ) →+* Cen (X.self.variety n) := (rational X).codRestrict (Subring.center _) fun q => Subring.mem_center_iff.2 <| (UltraPower.mk_surjective late).forall.2 fun s =>
    Commute.map (x := s) (y := (ofRat X <| q ·)) (funext fun n => (commute_rat (q n) (s n)).symm) (UltraPower.mk (F := X.F) late)
  choose q _ _ t using fun x : ℝ => x.exists_seq_rat_strictMono_tendsto
  refine ⟨g.range, by rintro _ ⟨q, rfl⟩; exact ⟨_, emb_mk fun n => algebraMap ℚ X.k (q n)⟩, fun _ ⟨q, e⟩ => ⟨q, congr($e.1)⟩, (g.rangeRestrict <| q ·), fun x y n =>
    .of_mul_eq_one (g.rangeRestrict (q x - q y)⁻¹) ?_⟩
  rw [← map_sub, ← map_mul, ← map_one g.rangeRestrict]
  refine Subtype.ext (Subtype.ext ((UltraPower.mk_eq_mk late).2 (tendsto_const_nhds.congr' ?_)))
  filter_upwards [Nat.hyperfilter_le_atTop (((t x).sub (t y)).eventually_ne (sub_ne_zero.2 n))] with i (h : _ ≠ _)
  exact (norm_eq_zero.2 <| sub_eq_zero.2 (congrArg (ofRat X) (mul_inv_cancel₀ (a := q x i - q y i) (mod_cast h)))).symm

open Tests FormsAsCovers.Tests.Sec Model in
set_option maxHeartbeats 600000 in
theorem exists_vertices [NeZero d] [Fintype ι] (z : ι → X.F × (P → ℝ)) (mon : ∀ k, IsMonomial (z k)) (top : ∀ p, IsGreatest (.range fun k => (z k).2 p) (U p)) [Nonempty ι]
    {B : _ → Set 𝔽} {E} {e : ℝ} (toric : IsToric B E) (pos : 0 < e) :
    ∃ y : Fin (d + 1) → 𝔽, (∀ i, y i ∈ X.self.secs (U + e • E) ∧ (∀ s, Commute (y i) s) ∧ ∃ b : ι → 𝔽, (∀ k, b k ∈ B (e • E)) ∧ ∑ k, b k * X.self.embed (z k).1 = y i) ∧
      ∀ ⦃D⦄, IsConvex D → ∀ s ∈ X.self.secs (D + (d + 1) • (U + e • E)), ∃ b : _ → 𝔽, (∀ i, b i ∈ X.self.secs (D + d • (U + e • E))) ∧ ∑ i, y i * b i = s := by
  classical
  obtain ⟨t, h, near, base⟩ := toric e pos
  choose φ eq using fun k => Filter.skolem.1 (mon k)
  replace eq := eventually_all.2 eq
  have ne (n) := Finset.univ_nonempty.image (φ · n)
  have q : X.Near U fun n (G : Val (X.E n)) => (Finset.sup' _ (ne n) (G ·) : ℝ) := .of_eq (fun n => ⟨_, ne n, rfl⟩) (eq.mono fun n e => funext fun p =>
    eq_of_forall_ge_iff fun x => by simp [isLUB_le_iff (top p).isLUB, upperBounds, (e _).2])
  replace q := q.add near
  choose C sub rat _ many using exists_rationals (X := X)
  choose y params mem using fun n => exists_params_over (X.self.variety n) (sub n) (many n) (q.2 n) (s := Finset.univ.image fun p : ι × t n => p.2.1 + φ p.1 n)
    (Finset.forall_mem_image.2 fun p _ G => ((map_add G ..).trans (add_comm ..)).trans_le (add_le_add (Finset.le_sup' G (Finset.mem_image_of_mem (φ · n) (Finset.mem_univ _))) (Finset.le_sup' G p.2.2)))
    fun G => by
      obtain ⟨⟨_, m, a⟩, ψ, o, b⟩ := And.intro (Finset.exists_mem_eq_sup' (ne n) G) (Finset.exists_mem_eq_sup' (h n) G)
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 m
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (k, ⟨ψ, o⟩)), ((congrArg₂ (· + ·) a b).trans ((add_comm ..).trans (map_add G ..).symm)).le⟩
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp, Submodule.mem_span_range_iff_exists_fun] at mem
  choose c sum using mem
  choose a const using fun n i k => rat n _ (c n i k).2
  refine ⟨fun i => X.self.fn (y · i), fun i => ⟨⟨_, (Tests.Tower.mem_sec (T := X.self.tower) q).2 (.of_mem (params · |>.mem i)), rfl⟩,
    (UltraPower.mk_surjective late).forall.2 fun s => Commute.map (funext fun n => (Subring.mem_center_iff.1 (y n i).2 _).symm) X.self.fn, _, fun k => base fun n ψ => a n i (k, ψ), ?_⟩, ?_⟩
  · refine ((Finset.sum_congr rfl fun k _ => (map_mul X.self.fn _ fun _ => .diag late (z k).1).symm).trans (map_sum X.self.fn ..).symm).trans (fn_congr (eq.mono fun n e => ?_))
    simp only [← sum, Finset.sum_apply, AddSubmonoidClass.coe_finsetSum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul ..).trans (Finset.sum_congr rfl fun ψ _ => (mul_assoc ..).trans (congrArg₂ (· * ·) (const n i (k, ψ)) ?_))
    exact (map_mul (UltraPower.diag late) ..).symm.trans (congrArg (UltraPower.diag late) ((e k).1 ▸ (AddChar.map_add_eq_mul ..).symm))
  rintro D cv _ ⟨s, m, rfl⟩
  obtain ⟨b, p, rfl⟩ := X.self.again.exists_sum ⟨_, y, q, params, rfl⟩ cv m
  refine ⟨(X.self.fn <| b ·), fun i => ⟨_, p i, rfl⟩, .symm ((map_sum X.self.fn ..).trans (Finset.sum_congr rfl fun i _ => (map_mul ..).trans (congrArg (X.self.fn · * _) ?_)))⟩
  exact funext fun n => (UltraPower.mk_surjective late).forall (p := fun a => UltraPower.map late (.id X.F) a = a) |>.2 (fun _ => UltraPower.map_mk ..) _

variable (X) in
theorem eventually_trades (c : IsConvex U) (big : X.IsBig N) (k : ℕ) : ∀ᶠ ε : ℝ in 𝓝 0, ∀ ⦃A B⦄, IsConvex A → IsConvex B → (∀ p, |A p - U p| ≤ ε * X.weak p ∧ |B p - U p| ≤ ε * X.weak p) →
    ∃ σ : 𝔽ˣ, σ.1 ∈ X.self.secs N ∧ ∀ ⦃C⦄, IsConvex C → ∀ s ∈ X.self.secs (k • A + C), s * σ ∈ X.self.secs (k • B + N + C) := by
  obtain ⟨e, p, small⟩ := exists_pos_mul_lt big.pos (4 * (d + 1))
  obtain ⟨δ, p, vol⟩ := X.vol_near (Divisors.add_mem (nef_nsmul c k) big.1) e p
  filter_upwards [(tendsto_id.const_mul (k : ℝ)).eventually_le_const (show k * 0 < δ by simpa)] with ε le A B a b near
  have close {C} (c : IsConvex C) (l : ∀ p, |C p - k * U p| ≤ k * (ε * X.weak p)) := abs_le.1 (vol _ (Divisors.add_mem c big.1) fun p => by
    have := X.weak_pos p
    grw [← le]; simpa [mul_assoc] using l p)
  have scale {x p} (l : |x - U p| ≤ ε * X.weak p) : |k • x - k * U p| ≤ k * (ε * X.weak p) := by grw [nsmul_eq_mul, ← mul_sub, abs_mul, Nat.abs_cast, l]
  have top := Divisors.sup_mem (nef_nsmul a k) (nef_nsmul b k)
  obtain ⟨s, m, u, trade⟩ := Hodge.AreClose.denominator (X := X) ⟨big.1, nef_nsmul b k, top, le_sup_right, big.pos, by
    nlinarith [(close (nef_nsmul b k) fun p => scale (near p).2).1, (close top fun p => (abs_max_sub_max_le_max ..).trans (max_le (scale (near p).1) (scale (near p).2)) |>.trans_eq'
      (by rw [max_self]; rfl)).2, d.cast_nonneg (α := ℝ)]⟩ X.self
  refine ⟨(u.map X.self.fn).unit, ⟨s, m, rfl⟩, ?_⟩
  rintro C c _ ⟨t, n, rfl⟩
  exact ⟨_, trade _ (Divisors.add_mem (Divisors.add_mem (nef_nsmul b k) big.1) c) _ (by grw [← le_sup_left]; exact le_of_eq (by abel)) t n, map_mul X.self.fn ..⟩

theorem move_central {s : 𝔽} (c : ∀ t, Commute s t) (J) : move J s = s := by
  obtain ⟨g, e⟩ := QuaternionForms.exists_move_eq J s
  obtain ⟨_, u, -, k⟩ := Serves.out (K := X.self.C) g ∅ (fun _ => s) Set.countable_empty nofun
  exact e.trans ((u.map (emb _ 𝔽)).mul_right_cancel ((k 0).symm.trans (c _).symm))

structure AreAxes (p : P → ℝ) (θ : ℝ) (σ : 𝔽) (y : Fin (d + 1) → 𝔽) : Prop where
  central (i s) : Commute (y i) s
  mem (i) : σ * y i ∈ X.self.secs p
  spans : ∃ s : 𝔽ˣ, s.1 ∈ X.self.secs (θ • p) ∧ Commute s.1 σ ∧ ∀ w ∈ X.self.secs ((d + 1) • p), (∀ t, Commute w t) →
    ∃ b : _ → 𝔽, (∀ i, b i ∈ X.self.secs ((d + θ) • p) ∧ Commute (b i) σ) ∧ ∑ i, b i * (σ * y i) = s * w

theorem exists_axes [NeZero d] (c : IsConvex U) (up : 0 ≤ U) (small : θ ∈ Set.Ioc 0 1) (big : X.IsBig N) (narrow : N ≤ θ • U) :
    ∃ (s : Finset (X.F × (P → ℝ))) (σ : 𝔽ˣ), σ.1 ∈ X.self.secs N ∧ (∀ z ∈ s, X.self.embed z.1 * σ ∈ X.self.secs ((1 - θ) • U + N)) ∧
      ∀ ⦃B E⦄, IsConvex E → 0 ≤ E → IsToric B E → ∃ y, AreAxes (U + E) ((d + 3) * θ) σ.1 y ∧ ∃ e ∈ Set.Ioo (0 : ℝ) 1, ∀ i, ∃ b : s → 𝔽,
        (∀ z, b z ∈ B (e • E)) ∧ ∑ z, b z * X.self.embed z.1.1 = y i := by
  have v := Divisors.smul_mem (sub_nonneg.2 small.2) c
  have trade := eventually_trades X v big
  obtain ⟨ε, pos, t₁, t₂, t₃⟩ := ((trade 1).and ((trade (d + 1)).and (trade d))).exists_gt
  obtain ⟨s, h, mon, q, near⟩ := exists_monomials (X := X) v pos
  have same (x : ℝ) (p) : |x - x| ≤ ε * X.weak p := by simpa using (mul_pos pos (X.weak_pos p)).le
  obtain ⟨σ, m₁, t₁⟩ := t₁ q v fun p => ⟨near p, same ..⟩
  obtain ⟨τ, m₂, t₂⟩ := t₂ v q fun p => ⟨same .., near p⟩
  obtain ⟨ρ, m₃, t₃⟩ := t₃ q v fun p => ⟨near p, same ..⟩
  replace t₁ {C y} (c : IsConvex C) (m : y ∈ X.self.secs (s.sup' h (·.2) + C)) (k : ∀ t, Commute y t) : y * od σ.1 ∈ X.self.secs ((1 - θ) • U + N + C) := by
    rw [← move_central k TestsBoundedBy.odd]
    exact Set.mem_of_eq_of_mem (map_mul od ..).symm (Model.Over.move_mem_sections_of_mem _ (by simpa using t₁ c y (by rwa [one_smul])))
  refine ⟨s, σ.map od.toMonoidHom, Model.Over.move_mem_sections_of_mem _ m₁, fun z m => ?_, fun B E e nn toric => ?_⟩
  · exact add_zero (_ + N) ▸ t₁ (Divisors.unit_mem (zero_mem _)) (mem_sections_of_le₂ ((Finset.le_sup' Prod.snd m).trans (add_zero _).ge) (mon z m).mem.1) (mon z m).mem.2
  obtain ⟨r, less, low⟩ : ∃ r ∈ Set.Ioo 0 1, 1 - θ ≤ r := ⟨1 - θ / 2, by grind, by grind⟩
  replace low := smul_le_smul_of_nonneg_right low nn
  have high := smul_le_of_le_one_left nn less.2.le; have z : IsConvex (r • E) := Divisors.smul_mem less.1.le e
  have := h.to_subtype
  obtain ⟨y, axes, skoda⟩ := exists_vertices (U := s.sup' h (·.2)) (fun z : s => z.1) (fun z => mon _ z.2) (fun p =>
    ⟨let ⟨a, m, e⟩ := s.exists_mem_eq_sup' h (·.2 p); ⟨⟨a, m⟩, by simp [← e]⟩, Set.forall_mem_range.2 fun z => Finset.le_sup' Prod.snd z.2 p⟩) toric less.1
  have comb (i) := (axes i).2.2
  refine ⟨y, ?_, r, less, comb⟩
  generalize s.sup' h (·.2) = Q, r • E = Z at *
  have scale {D} (c : IsConvex D) := nef_nsmul (Divisors.smul_mem (P := P) small.1.le c) (d + 1)
  refine ⟨(axes · |>.2.1), fun i => ((axes i).2.1 _).eq ▸ mem_sections_of_le₂ (by grw [narrow, high]; exact le_of_eq (by module)) (t₁ z (axes i).1 (axes i).2.1),
    (τ * ρ).map ev.toMonoidHom * σ.map od.toMonoidHom, mem_sections_of_le₂ ?_ (Model.Over.mul_mem_sections_add (Model.Over.move_mem_sections_of_mem _ (Model.Over.mul_mem_sections_add m₂ m₃)) (Model.Over.move_mem_sections_of_mem _ m₁)),
    (commute_evenEmbedding_oddEmbedding ..).mul_left rfl, fun w m central => ?_⟩
  · grw [narrow]; intro p; have := mul_nonneg small.1.le (up p); have := mul_nonneg small.1.le (nn p); dsimp; nlinarith [d.cast_nonneg (α := ℝ)]
  · have cv := Divisors.add_mem big.1 (scale (Divisors.add_mem c e))
    obtain ⟨b, mem, sum⟩ := skoda cv _ (mem_sections_of_le₂ (by grw [← low]; exact le_of_eq (by module)) (t₂ (Divisors.add_mem (scale c) (nef_nsmul e (d + 1))) w (mem_sections_of_le₂ (le_of_eq (by module)) m)))
    refine ⟨fun i => ev (b i * ρ), fun i => ⟨Model.Over.move_mem_sections_of_mem _ (mem_sections_of_le₂ (by
      grw [narrow, high]; exact (le_add_of_nonneg_right (add_nonneg (nsmul_nonneg (smul_nonneg small.1.le up) d) (nsmul_nonneg (smul_nonneg small.1.le nn) 2))).trans_eq (by module))
      (t₃ (Divisors.add_mem cv (nef_nsmul z d)) _ (mem_sections_of_le₂ (le_of_eq (by module)) (mem i)))), commute_evenEmbedding_oddEmbedding ..⟩, ?_⟩
    change ∑ i, _ * (od σ.1 * _) = ev (τ.1 * ρ.1) * od σ.1 * w
    rw [← (central _).eq, ← show ev w = w from move_central central _, ← mul_assoc, ← map_mul, ← mul_assoc, ← sum, Finset.sum_mul, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc (y i), map_mul _ (y i), show ev (y i) = _ from move_central (axes i).2.1 _, mul_assoc, ((axes i).2.1 _).eq, mul_assoc]

theorem isToric {P₀ : Type} [Divisors P₀] {d₀} {X₀ : Summit.Model P₀ d₀} {pull z} {B : _ → Set 𝔽} (f : X₀.Hom X pull) (c : IsConvex z)
    (sub : ∀ e > (0 : ℝ), ∀ s ∈ X₀.self.secs (e • z), UltraPower.map late (UltraPower.map late f.change.hom) s ∈ B (e • pull z)) : IsToric B (pull z) := fun e pos => by
  classical
  obtain ⟨Q, q⟩ := X₀.exists_near (Divisors.smul_mem pos.le c)
  choose t h eq using q.2
  refine ⟨fun n => (t n).image (f.exp n), (h · |>.image _), ?_, fun c => ?_⟩
  · convert f.near_pull q using 1
    exacts [(f.isPull.linear.map_smul e z).symm, by ext n G; simp [eq, Finset.sup'_image]]
  choose ψ m above using fun n (x : (t n).image (f.exp n)) => Finset.mem_image.1 x.2
  refine Set.mem_of_eq_of_mem (.trans (congrArg X.self.fn (funext fun n => ?_)) (UltraPower.map_mk ..).symm) (sub e pos _ ⟨fun n => ∑ x, rational X₀ (c n x) * .diag late ((X₀.chart n).x (ψ n x)),
    (Tests.Tower.mem_sec (T := X₀.self.tower) q).2 (.of_mem fun n => sum_mem fun x _ => zero_add (Q n) ▸ (X₀.self.variety n).mul_mem
      (Set.mem_of_eq_of_mem (emb_mk (F := X₀.F) fun k => algebraMap ℚ X₀.k (c n x k)).symm ((X₀.self.variety n).const_mem _))
      ((X₀.self.variety n).unit_mem fun G => eq n ▸ Finset.le_sup' G (m n x))), rfl⟩)
  simp only [map_sum, map_mul]
  exact Finset.sum_congr rfl fun x _ => congrArg₂ (· * ·) (.trans (congrArg (UltraPower.mk late) (funext fun k =>
    RingHom.congr_fun (RingHom.ext_rat (ofRat X) (f.change.hom.toRingHom.comp (ofRat X₀))) (c n x k))) (UltraPower.map_mk ..).symm)
    (.trans (congrArg (UltraPower.diag late) (above n x ▸ ((f.maps n).x _).symm)) (UltraPower.map_mk ..).symm)

end FormsAsCovers.Summit.Robustness.Compare
