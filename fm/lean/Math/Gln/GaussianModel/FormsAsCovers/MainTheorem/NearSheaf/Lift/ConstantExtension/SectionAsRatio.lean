import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.ConstantExtension.Graph

noncomputable section
namespace FormsAsCovers.Summit.Near
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over Matrix Set
open Submodule (span)
open Free (κ pad vec FreeAmbientModule)

local notation "I" => ℕ × ℕ × ℕ

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {D U V : P → ℝ} {Q R R' : ∀ n, Val (X.E n) → ℝ}

theorem exists_narrow_terms (q : X.Near D Q) {s} (m : s ∈ Y.all.sec D) :
    ∃ (N : _) (τ : Y.Ring), X.Near 0 N ∧ (∀ n, τ n ∈ (Y.variety n).𝒜 (N n)) ∧ (∀ n, (s * τ) n ∈ (Y.variety n).𝒜 ((Q + N) n)) ∧ IsUnit (Y.fn τ) := by
  obtain ⟨R, r⟩ := X.exists_near X.isConvex_first
  choose τ a b u using fun j : ℕ => Y.exists_terms q (r.smul (t := fun _ => 1 / (j + 1)) (fun _ => by positivity) tendsto_const_nhds)
    (X.isBig_first.smul (by positivity)).pos m
  obtain ⟨J, top, h⟩ := Tests.Tower.exists_slow (F := fun n j => 1 - 1 / (j + 1) ≤ ‖τ j n‖) (by simp) fun j =>
    (UltraPower.tendsto_rank late _).eventually_const_le ((sub_lt_self _ (by positivity)).trans_eq (isUnit_iff_rank.1 (u j)).symm)
  have lim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp top
  exact ⟨_, fun n => τ (J n) n, zero_smul ℝ X.first ▸ r.smul (t := fun n => 1 / (J n + 1)) (fun _ => by positivity) (by push_cast; exact lim), fun n => a _ n, fun n => b _ n,
    isUnit_iff_rank.2 ((Laurent.rank_le_one _).antisymm ((sub_zero _).ge.trans (le_of_tendsto_of_tendsto' (lim.const_sub 1) (UltraPower.tendsto_rank late _) h)))⟩

variable (X) in
theorem exists_margins : ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧ X.Near 0 fun n => t n • (X.chart n).H := by
  choose M pos l using fun n => X.exists_le_weak (X.isConvex (X.chart n).polytope)
  choose t z small using fun n : ℕ => exists_rat_btwn (div_pos (Nat.one_div_pos_of_nat (n := n)) (pos n))
  refine ⟨_, z, (Model.Near.zero (X := X)).convex, fun n => (X.chart n).polytope.ratCast_smul (mod_cast (z n).le), fun ε p => ?_⟩
  filter_upwards [Nat.hyperfilter_le_atTop (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p)] with n (k : _ ≤ _) p
  have := X.weak_pos p; have := z n
  change |t n * ((X.chart n).H ∘ X.val n) p - 0| ≤ _
  grw [sub_zero, abs_mul, abs_of_pos this, l, ← mul_assoc, (lt_div_iff₀ (pos n)).1 (small n), k]

theorem exists_clear (big : X.IsBig H) (near : X.Near D Q) {N : I → Set Y.F} (t : ∀ n, Tendsto (fun q => N (n, q)) iteratedPairUltrafilter ((Y.variety n).sections (Q n)))
    (σ : I → Y.Fn) : ∃ (δ : Tiny) (τ : I → Y.Ring) (y : I → Y.Fn), IsUnit (Y.seq τ) ∧ ∀ q, τ q ∈ Y.all.sec (δ.1 q • H.1) ∧ Commute (σ q) (Y.fn (τ q)) ∧
      ‖y q‖ ≤ δ.1 q ∧ ∀ a ∈ Y.embed '' N q, ∃ β ∈ Y.all.sec (D + δ.1 q • H.1), y q ∣ Y.fn (τ q) * a - Y.fn β := by
  obtain ⟨δ, h⟩ := Tiny.exists (p := fun q ε => ∃ τ y, 1 - ε ≤ ‖Y.fn τ‖ ∧ τ ∈ Y.all.sec (ε • H.1) ∧ Commute (σ q) (Y.fn τ) ∧
      ‖y‖ ≤ ε ∧ ∀ a ∈ Y.embed '' N q, ∃ β ∈ Y.all.sec (D + ε • H.1), y ∣ Y.fn τ * a - Y.fn β)
    (fun _ => ⟨0, 1, by simp, zero_mem _, by simp, by simp, fun _ _ => ⟨0, zero_mem _, one_dvd _⟩⟩) fun ε p => eventually_threefoldUltrafilter.2 <| by
      obtain ⟨δ, z, h⟩ := Y.terms_cleared near.convex (big.smul p).convex (big.smul p).pos p
      filter_upwards [near.lim δ z] with n l
      filter_upwards [(t n).eventually (h n _ (near.polytope n) fun p => sub_le_iff_le_add'.1 (le_of_abs_le (l p))),
        (t n).eventually ((Y.variety n).eventually_finite _)] with q h fin
      obtain ⟨T, c, o⟩ := exists_lies (σ (n, q))
      obtain ⟨_, ⟨τ, m, rfl⟩, far, y, a, b, e⟩ := h.fresh (fin.image _).countable c
      refine ⟨τ, y, a, m, Apart.commute ⟨T, o, far⟩, b, fun a m => ?_⟩
      obtain ⟨_, ⟨β, m, rfl⟩, w, k, e⟩ := Submodule.mem_sup.1 (e a m)
      exact ⟨β, m, Dvd.dvd.trans k (dvd_of_eq (eq_sub_of_add_eq' e))⟩
  choose τ y l h using h
  exact ⟨δ, τ, y, isUnit_seq l, h⟩

namespace EvenSiteBaseChange
variable (𝕋 : EvenSiteBaseChange Y) {x z z' : I → 𝕋.base.Fn}

def IsSlow (Q : ∀ n, Val (X.E n) → ℝ) (x : I → 𝕋.base.Fn) : Prop :=
  ∀ n, ∃ N : ℕ → Set Y.F, Tendsto N late ((Y.variety n).sections (Q n)) ∧ ∀ q, x (n, q) ∈ span 𝕋.base.Cᵐᵒᵖ (𝕋.change.hom '' (Y.embed '' N q.1))

theorem exists_slow {s : 𝕋.base.flat.Ring} (m : ∀ n, s n ∈ (𝕋.base.flat.variety n).𝒜 (Q n)) : ∃ (τ : 𝕋.base.flat.Ring) (a b : _),
    τ ∈ 𝕋.base.flat.all.sec 0 ∧ IsUnit τ ∧ 𝕋.IsSlow Q a ∧ 𝕋.IsSlow 0 b ∧ 𝕋.base.flat.fn (s * τ) = mk₃ a ∧ 𝕋.base.flat.fn τ = mk₃ b := by
  let c := (((Change.ultra Y.K Y.F late).trans (.ultra _ _ late)).trans 𝕋.change).trans (.ultra _ _ late)
  have same s : c.hom (Y.change.hom s) = 𝕋.base.flat.change.hom s := congrArg (UltraPower.diag late) (𝕋.embed s)
  have e (Y : X.Over) n D j : (Y.variety n).pad D j = Y.change.hom '' (X.chart n).variety.pad D j := (X.chart n).pad_map ..
  have pad n D j : (𝕋.base.flat.variety n).pad D j = c.hom '' (Y.variety n).pad D j :=
    (e ..).trans (((congrArg (c.hom '' ·) (e Y n D j)).trans (image_image c.hom Y.change.hom _)).trans (image_congr fun s _ => same s)).symm
  have lift {N a} (m : a ∈ span 𝕋.base.flat.Kᵐᵒᵖ (c.hom '' N)) : ∃ b, .mk late b = a ∧ ∀ j, b j ∈ span 𝕋.base.Cᵐᵒᵖ (𝕋.change.hom '' (Y.embed '' N)) := by
    induction m using Submodule.span_induction with
    | mem _ h => obtain ⟨s, m, rfl⟩ := h; exact ⟨fun _ => 𝕋.change.hom (Y.embed s), rfl, fun _ => Submodule.subset_span ⟨_, ⟨s, m, rfl⟩, rfl⟩⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ h k => obtain ⟨b, rfl, h⟩ := h; obtain ⟨c, rfl, k⟩ := k; exact ⟨b + c, map_add .., fun j => add_mem (h j) (k j)⟩
    | smul c _ _ h =>
      obtain ⟨b, rfl, h⟩ := h
      obtain ⟨a, e⟩ := UltraPower.mk_surjective late c.unop
      exact ⟨b * fun j => emb _ _ (a j), by rw [map_mul, ← emb_mk, e]; rfl, fun j => Submodule.smul_mem _ (op (a j)) (h j)⟩
  have slow {Q : ∀ n, Val (X.E n) → ℝ} {p : 𝕋.base.flat.Ring} (h : ∀ n, Free.IsSlow (𝕋.base.flat.variety n).toPads (Y.variety n).toPads c.hom (Q n) (p n)) :
      ∃ a, 𝕋.IsSlow Q a ∧ 𝕋.base.flat.fn p = mk₃ a := by
    choose a N e t m using h
    choose b k m using fun n k => lift (m n k)
    exact ⟨fun q => b q.1 q.2.1 q.2.2, fun n => ⟨N n, t n, fun _ => m _ _ _⟩,
      congrArg 𝕋.base.flat.fn (funext fun n => ((congrArg (UltraPower.mk late) (funext (k n))).trans (e n)).symm)⟩
  choose p τ hp hτ u e using fun n => Free.exists_slow (X := (𝕋.base.flat.variety n).toPads) (Z := (Y.variety n).toPads) (i := c.hom) (f := .id _)
    (𝕋.base.flat.variety n).axioms (fun D => ⟨_, (Y.variety n).tendsto_pad D, pad n D⟩) (m n)
  obtain ⟨⟨a, ha, ea⟩, b, hb, eb⟩ := And.intro (slow (Q := Q) hp) (slow (Q := 0) hτ)
  refine ⟨τ, a, b, (Tests.Tower.mem_sec (T := 𝕋.base.flat.tower) .zero).2 (.of_mem fun n => ?_), Pi.isUnit_iff.2 u, ha, hb, (congrArg _ (funext e)).trans ea, eb⟩
  obtain ⟨a, N, e, t, m⟩ := hτ n
  exact Free.IsSlow.mem (Z := (𝕋.base.flat.variety n).toPads) ⟨a, _, e, (Powers.BaseChange.tendsto_sections (j := c.j) (X := (Y.variety n).toPads)
    (Y := (𝕋.base.flat.variety n).toPads) ⟨c.hom, c.const, fun _ => same _, rfl, rfl, pad n, c.excess⟩ 0).comp t, fun k => Submodule.span_mono (image_id _).ge (m k)⟩

theorem induction {p : (P → ℝ) → 𝕋.base.flat.Ring → Prop}
    (slow : ∀ {D Q s x}, X.Near D Q → s ∈ 𝕋.base.flat.all.sec D → 𝕋.IsSlow Q x → 𝕋.base.flat.fn s = mk₃ x → p D s)
    (ratio : ∀ {D s τ}, IsConvex D → s ∈ 𝕋.base.flat.all.sec D → τ ∈ 𝕋.base.flat.all.sec 0 → IsUnit (𝕋.base.flat.fn τ) → p 0 τ → p D (s * τ) → p D s)
    (c : IsConvex D) {s} (m : s ∈ 𝕋.base.flat.all.sec D) : p D s := by
  have mem {D Q} {s : 𝕋.base.flat.Ring} (q : X.Near D Q) (m : ∀ n, s n ∈ (𝕋.base.flat.variety n).𝒜 (Q n)) : s ∈ 𝕋.base.flat.all.sec D :=
    (Tests.Tower.mem_sec (T := 𝕋.base.flat.tower) q).2 (.of_mem m)
  have terms {D Q s} (q : X.Near D Q) m : p D s := let ⟨_, _, _, n, u, a, b, e, f⟩ := 𝕋.exists_slow (Q := Q) (s := s) m
    ratio q.convex (mem q m) n (u.map _) (slow .zero n b f) (slow q (add_zero D ▸ 𝕋.base.flat.all.mul (mem q m) n) a e)
  obtain ⟨Q, q⟩ := X.exists_near c
  obtain ⟨N, τ, n, a, b, u⟩ := exists_narrow_terms q m
  exact ratio c m (mem n a) u (terms n a) (terms (add_zero D ▸ q.add n) b)

variable {𝕋}

theorem IsSlow.isOldNull (h : 𝕋.IsSlow Q x) (near : X.Near D Q) (u : X.Near U R) (v : X.Near V R') {r} {pos : 0 < r}
    (m : ∀ q, z q ∈ span 𝕋.base.Cᵐᵒᵖ (ev '' (od '' pad 𝕋.base R q))) (m' : ∀ q, z' q ∈ span 𝕋.base.Cᵐᵒᵖ (ev '' (od '' pad 𝕋.base R' q)))
    (e : vec _ pos z' = (mk₃ x : 𝕋.base.flat.Fn) • vec _ pos z) : IsNullModuloBase 𝕋.change (κ 𝕋.base pos) fun q => z' q - ev (ev (x q)) * z q := by
  choose N lim mem using h
  obtain ⟨t, p, tiny⟩ := exists_margins X
  have all := ((near.add u).add tiny).sup v
  refine isOldNull_of_mk (A := fun q => tens (Y.embed '' N q.1 q.2.1) (pad Y R q)) (Free.isStable_odd_image₂ Y pos all) (mul_nonneg pos.le (Free.vol_nonneg X all.1))
    (Free.κ_pos Y pos) (eventually_threefoldUltrafilter.2 <| .of_forall fun n => (((lim n).comp tendsto_fst_pairFilter).eventually ((Y.variety n).eventually_finite _)).mono fun _ h =>
      (finite_tens (h.image _) (Free.finite_pad ..)).union ((Free.finite_pad ..).image _))
    (fun ε z => eventually_threefoldUltrafilter.2 <| .of_forall fun n => eventually_pair_iff_eventually_eventually.2 ?_) (fun q => sub_mem (Submodule.span_mono (image_mono ?_) (m' q)) ?_)
    ((map_sub (vec 𝕋.base pos) z' _).trans (sub_eq_zero.2 (e.trans (Free.smul_vec ..))))
  · filter_upwards [((Free.tendsto_stage Y pos).comp (lim n)).eventually ((Free.stage Y pos n).variety.eventually_excess _ (R n) (p n) z)] with k h
    filter_upwards [h] with l h
    rw [Free.pad_stage, Free.pad_stage] at h
    exact (excess_mono le_rfl subset_rfl (image_mono (image_mono ((Y.variety n).pad_mono fun _ => le_sup_left)))).trans h
  · rw [pad_eq]; rintro _ ⟨_, ⟨_, ⟨a, m, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, .inr ⟨_, ⟨a, (Y.variety _).pad_mono (fun _ => le_sup_right) m, rfl⟩, rfl⟩, map_oddEmbedding ..⟩
  refine (Submodule.mem_comap (f := lmul 𝕋.base.C (ev (ev (x q))))).1 (Submodule.span_le.2 ?_ (m q))
  rintro _ ⟨_, ⟨b, m, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, lmul_apply, ← map_mul]
  refine ev_mem_span (Submodule.span_mono (image_mono subset_union_left) ?_)
  rw [image_tens, ← pad_eq]
  exact tens_subset_span (singleton_subset_iff.2 (mem q.1 q.2)) Submodule.subset_span (mul_mem_tens rfl m)

end EvenSiteBaseChange
end FormsAsCovers.Summit.Near
