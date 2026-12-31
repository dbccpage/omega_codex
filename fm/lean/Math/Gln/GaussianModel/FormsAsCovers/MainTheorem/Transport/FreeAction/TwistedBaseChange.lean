import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.CommonDenominator
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.ToeplitzFolnerShifts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Flat.LimitRing
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.NarrowDenominator

noncomputable section
namespace FormsAsCovers.Summit.Transport
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Summit.Model.Over
open Submodule (span)
open Toeplitz (norm_move)
open scoped Pointwise

section
variable {F G : Type} [OpField F] [OpField G]

theorem hom_move (φ : F →ₒ G) (J a) : φ (move J a) = move J (φ a) := map_move _ φ (by simp) a

@[simp] theorem move_id (a : F) : move (.refl _) a = a := (move_eq (g := 1) _ (Nominal.lies a) fun _ _ => rfl).trans (one_smul ..)

theorem move_trans (i j : Site ↪ Site) (a : F) : move j (move i a) = move (i.trans j) a := by
  obtain ⟨S, c, l⟩ := exists_lies_all (Set.countable_singleton a)
  obtain ⟨g, e⟩ := Site.exists_extend c i.injective.injOn
  obtain ⟨h, f⟩ := Site.exists_extend (c.image g) j.injective.injOn
  rw [move_eq i (l a rfl) e, move_eq j ((l a rfl).image g) f, move_eq (g := h * g) (i.trans j) (l a rfl) fun s m => (f _ ⟨s, m, rfl⟩).trans (congrArg j (e s m)), mul_smul]

theorem exists_copy (J) {N : Set F} (c : N.Countable) : ∃ g : 𝔖, ∀ a ∈ N, move J a = g • a :=
  let ⟨_, c, l⟩ := exists_lies_all c; (Site.exists_extend c J.injective.injOn).imp fun _ e a m => move_eq _ (l a m) e

def ultraMap (ψ : F →+* G) (h : ∀ a, ‖ψ a‖ = ‖a‖) : UltraPower F late →+* UltraPower G late :=
  (UltraPower.mk late).liftOfSurjective (UltraPower.mk_surjective late) ⟨(UltraPower.mk late).comp (ψ.compLeft ℕ), fun a e => (UltraPower.mk_eq_zero late).2 <| by
    simpa [tendsto_zero_iff_norm_tendsto_zero (E := G), h] using ((UltraPower.mk_eq_zero late).1 e).norm⟩

@[simp] theorem ultraMap_mk (ψ : F →+* G) (h a) : ultraMap ψ h (.mk late a) = .mk late fun i => ψ (a i) := RingHom.liftOfRightInverse_comp_apply ..

end

variable {P ι α : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {D W : P → ℝ} {ε δ : ℝ} {U V : Set Y.Fn} {l : Filter α} {a b : α → Y.Fn}

theorem convex_zero : IsConvex (0 : P → ℝ) := zero_mem (convex P).Convex

theorem eventually_mem_near {Q} (q : X.Near D Q) (v : V ∈ Y.nearby D) : ∀ᶠ n in late, V ∈ Y.nearby (Q n ∘ X.val n) :=
  let ⟨δ, p, h⟩ := exists_mem_nearby q.1 v
  (q.3 δ p).mono fun n l => h _ (X.isConvex (q.2 n)) fun p => sub_le_iff_le_add'.1 (le_of_abs_le (l p))

theorem eventually_const_mul (v : V ∈ Y.nearby D) : ∀ᶠ a in Y.nearby D, ∀ c, emb Y.C Y.Fn c * a ∈ V := by
  obtain ⟨ε, p, sub⟩ := (hasBasis_nearby D).mem_iff.1 v
  filter_upwards [(hasBasis_nearby D).mem_of_mem p] with a ⟨τ, m, b, n, l, e⟩
  refine (UltraPower.mk_surjective late).forall.2 fun c => sub ⟨τ, m, Y.const c * b, by simpa using Y.all.mul (Free.const_mem Y c) n, l, ?_⟩
  rw [map_mul, fn_const, mul_assoc, ← mul_sub]; exact (rank_mul_le_right ..).trans e

variable (Y) in
def IsSlight (ε : ℝ) (a : Y.Fn) : Prop := Y.IsNearly ε 0 a ∧ 1 - ε ≤ ‖a‖

theorem IsSlight.mono {a} (h : IsSlight Y ε a) (l : ε ≤ δ) : IsSlight Y δ a := ⟨h.1.mono l le_rfl, by linarith [h.2]⟩

variable (Y) in
def slight : Filter Y.Fn := ⨅ ε > 0, 𝓟 {a | IsSlight Y ε a}

theorem hasBasis_slight : (slight Y).HasBasis (0 < ·) fun ε => {a | IsSlight Y ε a} :=
  hasBasis_biInf_principal' (fun _ p _ q => ⟨_, lt_min p q, fun _ h => h.mono inf_le_left, fun _ h => h.mono inf_le_right⟩) ⟨1, one_pos⟩

theorem tendsto_slight : Tendsto a l (slight Y) ↔ Tendsto a l (Y.nearby 0) ∧ Tendsto (‖a ·‖) l (𝓝 1) := by
  simp only [hasBasis_slight.tendsto_right_iff, (hasBasis_nearby (Y := Y) 0).tendsto_right_iff, Metric.nhds_basis_closedBall.tendsto_right_iff, ← forall₂_and, ← eventually_and]
  exact forall₂_congr fun ε _ => eventually_congr (.of_forall fun i => and_congr_right' (by
    rw [Metric.mem_closedBall', Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (Laurent.rank_le_one _)), sub_le_comm]))

theorem slight_mul (h : Tendsto a l (slight Y)) (k : Tendsto b l (slight Y)) : Tendsto (a * b) l (slight Y) := by
  rw [tendsto_slight] at *
  exact ⟨by simpa using nearby_mul convex_zero convex_zero h.1 k.1, tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using (h.2.add k.2).sub_const 1) tendsto_const_nhds
    (fun i => sub_le_iff_le_add'.2 (rank_sylvester (a i) (b i))) fun _ => Laurent.rank_le_one _⟩

theorem exists_slight_mul (Y : X.Over) (p : 0 < ε) : ∃ δ > 0, 3 * δ ≤ ε ∧ ∀ {a b}, IsSlight Y δ a → IsSlight Y δ b → IsSlight Y ε (a * b) :=
  let ⟨δ, q, h⟩ := ((hasBasis_slight (Y := Y)).prod_self.tendsto_iff hasBasis_slight).1 (slight_mul tendsto_fst tendsto_snd) ε p
  ⟨min δ (ε / 3), by positivity, by linarith [min_le_right δ (ε / 3)], fun x y => h (_, _) ⟨x.mono inf_le_left, y.mono inf_le_left⟩⟩

variable (Y) in
def wideUnits : Subgroup Y.flat.Fnˣ := Submonoid.units ⟨⟨Y.wideSec 0, fun a b => by simpa using mul_mem_wideSec a b⟩, Y.wide.one le_rfl⟩

theorem exists_wideUnit {a} (h : Tendsto a tripleUltrafilter (slight Y)) : ∃ θ : wideUnits Y, θ.1.1 = mk₃ a := by
  obtain ⟨h, k⟩ := tendsto_slight.1 h
  obtain ⟨θ, e⟩ := isUnit_iff_rank.2 (tendsto_nhds_unique (tendsto_mk₃ a) k)
  obtain ⟨b, i⟩ := mk₃_surjective θ⁻¹.1
  exact ⟨⟨θ, (mem_wideSec convex_zero).2 ⟨a, e.symm, h⟩, (mem_wideSec convex_zero).2 ⟨b, i,
    nearby_inv h ((mk₃_eq_iff (a := a * b) (b := 1)).1 (by rw [map_mul, map_one, i, ← e, θ.mul_inv]))⟩⟩, e⟩

variable (Y) in
structure Twist where
  F : Type
  [field : OpField F]
  [consts : Consts Y.flat.K F]
  [points : HasPoints Y.flat.K F]
  change : Change X.k X.F Y.flat.K F
  ψ : F →+* Y.flat.F
  rank (a : F) : ‖ψ a‖ = ‖a‖
  J : Site ↪ Site
  const (c : Y.flat.K) : ψ (emb Y.flat.K F c) = emb Y.flat.K Y.flat.F (move J c)
  pad (n : ℕ) : ∀ᶠ i in late, ∀ D, ∀ f ∈ (X.chart n).variety.pad D i, ∃ c, ψ (change.hom f) = move J (Y.flat.change.hom f) * emb Y.flat.K Y.flat.F c

attribute [instance] Twist.field Twist.consts Twist.points

variable (Y) in
abbrev ground : X.F →ₒ Y.Fn := Y.embed.comp Y.change.hom

theorem move_flat (J f) : move J (Y.flat.change.hom f) = UltraPower.mk late fun _ => move J (ground Y f) := move_mk J fun _ => ground Y f

theorem eventually_ground {n Q} (q : IsPolytope Q) (v : V ∈ Y.nearby (Q ∘ X.val n)) (J) :
    ∀ᶠ N : Set X.F in (X.chart n).variety.sections Q, ∀ a ∈ span Y.Cᵐᵒᵖ ((move J <| ground Y ·) '' N), a ∈ V := by
  filter_upwards [(((X.chart n).change Y.change).tendsto_sections Q).eventually (Free.eventually_copy (Z := (Y.variety n).toPads) (eventually_nearby q v)),
    (X.chart n).variety.eventually_finite Q] with N h f a m
  obtain ⟨g, e⟩ := exists_copy (F := X.F) J f.countable
  refine h g a (Submodule.span_mono (Set.image_subset_iff.2 fun x i => ?_) m)
  exact ⟨_, ⟨_, ⟨x, i, rfl⟩, rfl⟩, show Y.embed (g • Y.change.hom x) = move J (ground Y x) by rw [← hom_move, e x i, ← map_smul]; rfl⟩

namespace Twist
variable (T : Twist Y)

abbrev base : X.Over := ⟨Y.flat.K, T.F, T.change⟩

def ring : T.base.Ring →+* Y.flat.Fn := Y.flat.fn.comp ((ultraMap T.ψ T.rank).compLeft ℕ)

theorem ring_eq {s : ℕ → ℕ → T.F} {a : ℕ × ℕ × ℕ → Y.Fn} (e : ∀ n k, T.ψ (s n k) = .mk late fun j => a (n, k, j)) :
    T.ring (fun n => .mk late (s n)) = mk₃ a := by
  simp only [mk₃_apply, mk₂_apply, ← e, ← ultraMap_mk T.ψ T.rank]; rfl

theorem exists_terms (s : T.base.Ring) : ∃ (t : ℕ → ℕ → T.F) (a : ℕ × ℕ × ℕ → Y.Fn), (fun n => .mk late (t n)) = s ∧ ∀ n k, T.ψ (t n k) = .mk late fun j => a (n, k, j) := by
  obtain ⟨t, rfl⟩ := (UltraPower.mk_surjective late).comp_left s
  choose a e using fun n k => UltraPower.mk_surjective late (T.ψ (t n k))
  exact ⟨t, fun q => a q.1 q.2.1 q.2.2, rfl, fun n k => (e n k).symm⟩

theorem exists_mem {N : Set T.F} (V : ℕ → AddSubmonoid Y.Fn) (mul : ∀ j, ∀ a ∈ V j, ∀ c, a * emb Y.C Y.Fn (move T.J c) ∈ V j)
    (h : ∀ f ∈ N, ∃ x, T.ψ f = .mk late x ∧ ∀ j, x j ∈ V j) {b} (m : b ∈ span Y.flat.Kᵐᵒᵖ N) : ∃ x, T.ψ b = .mk late x ∧ ∀ j, x j ∈ V j := by
  induction m using Submodule.span_induction with
  | mem f m => exact h f m
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ h k => obtain ⟨⟨x, e, h⟩, y, f, k⟩ := And.intro h k; exact ⟨x + y, by rw [map_add, map_add, e, f], fun j => add_mem (h j) (k j)⟩
  | smul c _ _ h =>
    obtain ⟨⟨x, e, h⟩, a, f⟩ := And.intro h (UltraPower.mk_surjective late c.unop)
    exact ⟨x * fun j => emb _ _ (move T.J (a j)), by rw [smul_eq, map_mul, T.const, ← f, move_mk, emb_mk, e, map_mul], fun j => mul j _ (h j) _⟩

theorem eventually_comb {n Q} (q : IsPolytope Q) (v : V ∈ Y.nearby (Q ∘ X.val n)) : ∀ᶠ i in late, ∀ N : Set T.F,
    N = (T.base.variety n).pad Q i ∨ 0 ≤ Q ∧ N = (T.base.variety n).pad Q i ∪ 1 → ∀ a, IsComb Y.flat.K N a → ∃ x, T.ψ a = .mk late x ∧ ∀ j, x j ∈ V := by
  have key : ∀ᶠ N : Set X.F in (X.chart n).variety.sections Q, (∀ f ∈ N, ∃ c, T.ψ (T.change.hom f) = move T.J (Y.flat.change.hom f) * emb Y.flat.K Y.flat.F c) →
      ∀ a, IsComb Y.flat.K (T.change.hom '' N) a → ∃ x, T.ψ a = .mk late x ∧ ∀ j, x j ∈ V := by
    filter_upwards [eventually_ground q (eventually_const_mul v) T.J] with N h k
    rintro _ ⟨c, b, m, rfl⟩
    obtain ⟨c, rfl⟩ := UltraPower.mk_surjective late c
    obtain ⟨x, e, m⟩ := T.exists_mem (fun _ => (span Y.Cᵐᵒᵖ ((move T.J <| ground Y ·) '' N)).toAddSubmonoid) (fun _ _ m c => Submodule.smul_mem _ (op (move T.J c)) m)
      (Set.forall_mem_image.2 fun f m => by
        obtain ⟨c, e⟩ := (UltraPower.mk_surjective late).exists.1 (k f m)
        exact ⟨(fun _ => move T.J (ground Y f)) * fun j => emb _ _ (c j), by rw [e, move_flat, emb_mk, map_mul],
          fun j => (span Y.Cᵐᵒᵖ ((move T.J <| ground Y ·) '' N)).smul_mem (op (c j)) (Submodule.subset_span ⟨f, m, rfl⟩)⟩) m
    exact ⟨(fun j => emb _ _ (move T.J (c j))) * x, by rw [map_mul, T.const, move_mk, emb_mk, e, map_mul], fun j => h _ (m j) _⟩
  have lim := (X.chart n).variety.tendsto_pad Q
  filter_upwards [lim.eventually key, T.pad n, eventually_imp_distrib_left.2 fun z : 0 ≤ Q => lim.eventually
    (((X.chart n).variety.tendsto_union.eventually key).curry.mono fun _ m => (X.chart n).variety.one_mem_sections ((X.chart n).variety.sections_mono z m))] with i h pad k
  have e : (T.base.variety n).pad Q i = T.change.hom '' (X.chart n).variety.pad Q i := (X.chart n).pad_map (K := X.k) _ Q i
  rintro _ (rfl | ⟨z, rfl⟩)
  · rw [e]; exact h (pad Q)
  · rw [e, ← show T.change.hom '' 1 = 1 by rw [Set.image_one, map_one]; rfl, ← Set.image_union]
    exact k z fun f m => m.elim (pad Q f) fun (e : f = 1) => ⟨1, by rw [e, map_one, map_one, map_one, map_one, mul_one]; exact (map_one (moveHom T.J)).symm⟩

theorem eventually_fraction [Fintype ι] {Q N} (q : X.Near D Q) (w : X.Near W N) (z : 0 ≤ N) (big : 0 < X.vol W) (u : U ∈ Y.nearby W) {s : ι → ℕ → ℕ → T.F}
    (m : ∀ α, (fun n => UltraPower.mk late (s α n)) ∈ T.base.all.sec D) (p : 0 < ε) : ∀ᶠ n in late, ∀ t > (0 : ℝ), ∀ᶠ k in late, ∀ᶠ i in late,
    ∃ σ : ℕ → Y.Fn, (∀ j, σ j ∈ U) ∧ IsUnit (UltraPower.mk late σ) ∧ ∀ α, ∃ β ∈ span Y.flat.Kᵐᵒᵖ (M := T.F) ((T.base.variety n).pad (Q n + N n + t • (X.chart n).H) i),
      ‖UltraPower.mk late σ * T.ψ (s α n k) - T.ψ β‖ < ε := by
  filter_upwards [eventually_left (Y := T.base) q w big m (half_pos p), eventually_mem_near w u] with n h u t pos
  filter_upwards [h t pos] with k h
  filter_upwards [h, T.eventually_comb (w.2 n) u] with i ⟨τ, c, unit, h⟩ near
  obtain ⟨σ, e, m⟩ := near _ (.inr ⟨z n, rfl⟩) τ c
  exact ⟨σ, m, e ▸ unit.map T.ψ, fun α => (h α).imp fun β h => ⟨h.1, by rw [← e, ← map_mul, ← map_sub, T.rank]; exact h.2.trans_lt (half_lt_self p)⟩⟩

theorem ring_mem {s} (m : s ∈ T.base.all.sec D) : T.ring s ∈ Y.wideSec D := by
  obtain rfl | ⟨D', Q, q, le, m⟩ := m
  · rw [map_zero]; exact zero_mem _
  replace m := (Tests.Tower.mem_sec q).2 m
  replace q : X.Near D' Q := q
  obtain ⟨s, a, rfl, e⟩ := T.exists_terms s
  refine .inr ⟨D', q.1, le, a, (T.ring_eq e).symm, nearby_of_fractions q.1 fun U u V v ε p => eventually_threefoldUltrafilter.2 ?_⟩
  obtain ⟨t, u, v, z⟩ := ((eventually_mem_nearby convex_zero X.isConvex_first u).and ((eventually_mem_nearby q.1 X.isConvex_first v).and self_mem_nhdsWithin)).exists
  have big := X.isBig_first.smul z
  obtain ⟨N, w⟩ := X.exists_near big.convex
  replace w := sup_of_le_left big.nonneg ▸ w.sup .zero
  filter_upwards [T.eventually_fraction (s := fun _ : Unit => s) q w le_sup_right big.pos (zero_add (t • X.first) ▸ u) (fun _ => m) p, eventually_mem_near (q.add w) v] with n h v
  obtain ⟨k, v, z⟩ := (tendsto_inv_nat.eventually ((eventually_mem_nearby (X.isConvex ((q.add w).2 n)) (X.isConvex (X.chart n).polytope) v).and self_mem_nhdsWithin)).exists
  have poly : IsPolytope ((k : ℝ)⁻¹ • (X.chart n).H) := by simpa using (X.chart n).variety.isPolytope_narrow k
  refine eventually_pair_iff_eventually_eventually.2 ((h _ z).mono fun k h => ?_)
  obtain ⟨i, ⟨σ, u, unit, h⟩, near⟩ := (h.and (T.eventually_comb (((q.add w).2 n).add poly) v)).exists
  obtain ⟨β, m, l⟩ := h ()
  obtain ⟨b, f, v⟩ := near _ (.inl rfl) β ⟨1, β, m, by rw [map_one, one_mul]⟩
  obtain ⟨r, inv⟩ := UltraPower.mk_surjective late unit.unit⁻¹.1
  filter_upwards [(UltraPower.tendsto_rank late (σ * r - 1)).eventually_le_const (u := ε) (by simpa [inv]),
    (UltraPower.tendsto_rank late ((fun j => a (n, k, j)) - r * b)).eventually_le_const (u := ε)
      (by rwa [← rank_unit_mul unit, map_sub, mul_sub, map_mul, inv, ← mul_assoc, unit.mul_val_inv, one_mul, ← e, ← f])] with j x y
  exact ⟨_, u j, _, v j, _, x, .inr y⟩

theorem ring_const (c) : T.ring (T.base.const c) = emb Y.flat.C Y.flat.Fn (move T.J (.mk late c)) := by
  obtain ⟨c, rfl⟩ := (UltraPower.mk_surjective late).comp_left c
  rw [move_mk, emb_mk]
  exact congrArg (UltraPower.mk late) (funext fun n => show ultraMap T.ψ T.rank (emb _ _ (UltraPower.mk late (c n))) = _ by
    simp only [Function.comp_apply, move_mk, emb_mk, ultraMap_mk, T.const])

end Twist

variable (Y) in
abbrev Twist.plain : Twist Y where
  F := Y.flat.F
  change := Y.flat.change
  ψ := .id _
  rank _ := rfl
  J := .refl _
  const _ := by rw [move_id]; rfl
  pad _ := .of_forall fun _ _ _ _ => ⟨1, by rw [move_id, map_one, mul_one]; rfl⟩

end FormsAsCovers.Summit.Transport
