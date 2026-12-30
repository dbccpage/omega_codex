import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Sums.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Sums.RemainingHypotheses

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Rays

open CategoryTheory RamanujanBound QuaternionForms Filter
open Transport (IsAmple)
open Robustness.Values (Bed Hall stage)
open Robustness.Ranks (IsRank)
open Robustness.Covers (Cvx)
open Robustness.Compare (hit LatticeWithQuotients Order IsClear)
open Robustness.Link (gauge_le)
open Products.Rough (dm hom_act)

variable {P ι : Type} [Grand.Limit.Divisors P] {d : ℕ} [NeZero d] {𝕏 : Summit.Model P d} {H : (convex P).Convex}

section

variable {κ : Type} [Fintype κ] [DecidableEq κ] {𝕋 : Summit.Near.EvenSiteBaseChange 𝕏.self} {a : Deg H}

theorem finite_half {χ} {T : κ → Pairs.Leaf H 𝕋 χ} {side s} (fin : ∀ l, elen (((T l).Y.mod (T l).X).obj a) ≠ ⊤) :
    Rk (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((Pairs.half T side s).obj a)) ⊥ ≠ ⊤ := by
  rw [← Submodule.pi_top .univ, ← Submodule.pi_univ_bot, Rk.pi]; exact ENNReal.sum_ne_top.2 fun l _ => (elength_eq_rank_top_bot _).symm.trans_ne (fin l)

theorem joins_twisted {W S η} {Z : κ → GrMod (𝕏.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} (e : W ⟶ Strong.piMod Z) (l : ∀ b ∈ S, Robustness.Exact.off Rk (e.app (b + a)).hom ≤ .ofReal η) :
    StrongRankDescent.Joins (W.twist a) (Strong.piMod fun l => (Z l).twist a) S η :=
  StrongRankDescent.joins_of_hom (GrMod.homMk (fun b => e.app (b + a)) fun b c x m => ModuleCat.hom_ext <| LinearMap.ext fun v => (hom_act e x v).trans <| funext fun l =>
    (Pairs.pi_act (M := Z) (by rwa [add_sub_add_right_eq_sub]) _ l).trans (Pairs.pi_act (M := fun l => (Z l).twist a) m ((e.app (b + a)).hom v) l).symm) l

end

set_option maxHeartbeats 800000 in
variable (d) in
theorem exists_nudge (j T : ℕ) : ∃ C ≥ (0 : ℝ), ∀ {P : Type} [Grand.Limit.Divisors P] {𝕏 : Summit.Model P d} {H} {𝕋 : Summit.Near.EvenSiteBaseChange 𝕏.self} {Γ : Bed H 𝕋} {V} {Y X : Generic.Part V}
    {𝓞 n η m B} {W h p E u v w b : Deg H} {k : ℕ}, SummandHypotheses Γ Y X 𝓞 W h n η m → j + T + 1 ≤ n ∧ 0 < k ∧ 0 ≤ η ∧ B ≤ k * η → E ∈ 𝓞 ∧ b ∈ 𝓞 ∧ w + v - u ∈ 𝓞 → Weak.ample H p ∧ Cvx (h - p) →
    Cvx (u - 2 • h) ∧ Cvx (T • h - u) → (Cvx v ∧ 0 ≤ v.1) ∧ Cvx (h - ((d + 1) * k + 1) • v) →
    (∀ a, Cvx (a - h) → Cvx (n • h - a) → ∀ i ≤ j, letI t := a + (i • E + (w + v - u)); dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ (V.obj t)) ≤ B ∧ dm (hit V t (t + v) 1).ker ≤ η) →
    StrongRankDescent.Joins ((Y.mod X).twist w) ((Y.mod X).twist (u + b)) (StrongRankDescent.ray (p + E) j) (C * η) := by
  refine ⟨(d + 2) * ((d + 2) ^ (d * (j + T) + 1) + 2 * d + 3), by positivity, ?_⟩
  rintro P _ 𝕏 H 𝕋 Γ V Y X 𝓞 n η m B W h p E u v w b k s ⟨long, k0, η0, light⟩ ⟨base, pole, gap⟩ ⟨am, hp⟩ ⟨low, high⟩ ⟨cv, tiny⟩ thick
  have cp : Cvx p := Weak.isConvex_of_ample am; have ch : Cvx h := (cp.add hp).congr; have cu : Cvx u := ((low.add ch).add ch).congr
  have q : StrongRankDescent.IsWellBehaved (Y.mod X) 𝓞 h n η m := ⟨s.calm, s.poles, s.size⟩
  obtain ⟨π, onto⟩ : ∃ π : Y.sub ⟶ Y.mod X, ∀ a, Function.Surjective (π.app a).hom :=
    ⟨GrMod.homMk (fun a => ModuleCat.ofHom ((X.row a).mkQ.submoduleMap _)) fun _ _ _ m => by rw [Generic.Part.act_mod m, Y.act_sub m]; rfl, fun _ => LinearMap.submoduleMap_surjective _ _⟩
  obtain ⟨f, inj⟩ : ∃ f : Y.sub ⟶ V, ∀ a, Function.Injective (f.app a).hom := ⟨Y.ι, fun _ => Subtype.val_injective⟩
  generalize Y.mod X = Q at q π onto ⊢; generalize Y.sub = M at π onto f inj
  have less {a} {A B : Submodule _ _} (l : A ≤ B.comap (f.app a).hom) : Rk A ⊥ ≤ Rk B ⊥ := gauge_le Rk (f.app a).hom fun _ m => ⟨l m, fun z => inj a (z.trans (map_zero _).symm)⟩
  have fin {a} c := (elength_eq_rank_top_bot _).symm.trans_ne (s.finite a c)
  have move {e} (i : e - u ∈ 𝓞) : StrongRankDescent.Joins (Q.twist u) (Q.twist e) (StrongRankDescent.ray (p + E) j) 0 := let ⟨y, inv⟩ := q.poles _ i; StrongRankDescent.joins_of_scalar y inv.2.1 <| by
    rintro _ ⟨t, -, rfl⟩; exact (inv.2.2 (Cvx.add (Products.Rough.convex_nsmul (cp.add (q.poles E base).choose_spec.1) t) cu) (by module)).trans_le zero_le
  have step : StrongRankDescent.Joins (Q.twist w) (Q.twist (w + v)) (StrongRankDescent.ray (p + E) j) ((d + 2) * ((d + 2) ^ (d * (j + T) + 1) + 2 * d + 3) * η) := by
    refine StrongRankDescent.joins_of_scalar 1 (Summit.Model.Over.mem_step (𝕏.self.all.one cv.2) w) ?_
    rintro _ ⟨t, ⟨one, le⟩, rfl⟩
    have first : Cvx (t • p + u - v - h - ((d + 1) * k) • v - p) := ((low.add tiny).add (cp.smul (sub_nonneg.2 (Nat.one_le_cast.2 one)))).congr
    have last : Cvx ((j + T + 1) • h - (t • p + u - v + k • v)) :=
      ((((hp.smul t.cast_nonneg).add (ch.smul (sub_nonneg.2 (Nat.cast_le.2 le)))).add (high.add tiny)).add (cv.1.smul (d * k + 2).cast_nonneg)).congr
    have top : Cvx (n • h - (t • p + u - v + k • v)) := (last.add (ch.smul (sub_nonneg.2 (Nat.cast_le.2 long)))).congr
    beta_reduce
    rw [← add_assoc _ w, show t • (p + E) + w = t • p + u - v + (t • E + (w + v - u)) by module]
    refine q.tiny (c := h) π onto (fun _ c => ⟨ne_top_of_le_ne_top (fin c) (less le_top)⟩) (add_mem (nsmul_mem base t) gap) ⟨k0, Nat.succ_pos _, η0, light⟩ cv
      ((congrArg (Weak.ample H).Mem (add_sub_cancel ..)).mp ((Weak.ample H).add am first)) ((congrArg (Weak.ample H).Mem ?_).mp ((Weak.ample H).add
        (ample_times ((Weak.ample H).add am hp) (show 0 < (d * (j + T) + 1 : ℝ)⁻¹ by positivity)) (last.smul (x := d / (d * (j + T) + 1)) (by positivity)))) top fun x ⟨a, b⟩ => ?_
    · match_scalars <;> field_simp <;> ring
    have row : Cvx (t • p + u - v + x • v - h) := (((first.add cp).add (cv.1.smul (sub_nonneg.2 a))).add (cv.1.smul (d * k).cast_nonneg)).congr
    have := thick _ row (top.add (cv.1.smul (sub_nonneg.2 b))).congr t le
    have few := fin (a := t • p + u - v + x • v + (t • E + (w + v - u))) ((row.add ch).add (.of (q.poles _ (add_mem (nsmul_mem base t) gap)).choose_spec.1)).congr
    rw [add_right_comm _ (t • E + (w + v - u)) (x • v)]
    exact ⟨(ENNReal.toReal_mono few (less le_top)).trans this.1, this.2.trans' (ENNReal.toReal_mono (ne_top_of_le_ne_top few (by exact Rk.mono_left le_top))
      (less <| by exact fun w (z : _ = _) => LinearMap.mem_ker.2 ((hom_act f _ w).symm.trans ((congrArg _ z).trans (map_zero _)))))⟩
  exact ((step.next (move gap).flip (by positivity) le_rfl).next (move (by rwa [add_sub_cancel_left])) (by positivity) le_rfl).mono le_rfl (by simp)

variable (𝒰 : Ultrafilter ι) {𝕋 : ι → Summit.Near.EvenSiteBaseChange 𝕏.self}

structure EvaluatedSummand {χ : ∀ i, _} (L L₁ L₂ : ∀ i, Pairs.Leaf H (𝕋 i) (χ i)) (𝓞 : AddSubmonoid (Deg H)) (h u p o v : Deg H) (E b : ι → Deg H) (τ : Robustness.Values.Ground (fun _ => H) 𝕋 → ℝ)
    (J K t T j n : ℕ) (c ε η m r : ℝ) : Prop where
  pos : 0 < η ∧ 0 ≤ m
  degrees : Cvx (h - p) ∧ Cvx (u - 2 • h) ∧ Cvx (T • h - (o + u))
  poles (i : ι) : b i ∈ 𝓞 ∧ ∀ x ≥ (0 : ℝ), x • E i ∈ 𝓞
  finite (i : ι) (a : Deg H) : Cvx a → elen (((L₂ i).Y.mod (L₂ i).X).obj a) ≠ ⊤
  main : ∃ (Γ : ∀ i, Bed H (𝕋 i)) (𝒯 : ι → Set (Deg H)) (B W R w w' : ι → Deg H) (ρ : _) (am : ∀ i, IsAmple (𝕏.self.all.rich H) (R i)) (k : ℕ),
    IsRank 𝒰 (L := fun i => stage (𝕋 i) (am i) (bare 𝕏.self H)) j ρ ∧ IsSturdy 𝒰 𝓞 h B J c Γ ∧ Zigzag (𝕋 := 𝕋) 𝒰 𝓞 h B W J K c ε ρ R w τ (p + E ·) w' ∧
    Reads (H := fun _ => H) j η r 𝒰 R ρ (fun i => (L₁ i).Y.mod (L₁ i).X) ∧ (0 < k ∧ Cvx (h - ((d + 1) * k + 1) • v)) ∧ ∀ᶠ i in 𝒰,
      (SummandHypotheses (Γ i) (L i).Y ((L i).torsion (𝒯 i)) 𝓞 (W i) h n η m ∧ (L i).IsTorsionReduced (𝒯 i) 𝓞 h n (.ofReal η)) ∧
      (StrongRankDescent.Twin (t • h) (L i).Y (L i).X (L₁ i).Y (L₁ i).X ∧ R i - h ∈ 𝓞 ∧ w i - t • h ∈ 𝓞) ∧
      StrongRankDescent.Twin u (L i).Y ((L i).torsion (𝒯 i)) (L₂ i).Y (L₂ i).X ∧ w' i + v - (o + u) ∈ 𝓞 ∧
      ∀ a, Cvx (a - h) → Cvx (n • h - a) → ∀ x ≤ j, letI e := a + (x • E i + (w' i + v - (o + u)))
        dm (⊤ : Submodule (𝕋 i).base.Cᵐᵒᵖ ((L i).V.obj e)) ≤ k * η ∧ dm (hit (L i).V e (e + v) 1).ker ≤ η

set_option maxHeartbeats 1600000 in
variable (d) in
theorem exists_leaves (J K t T j M : ℕ) {N : ℕ} {c : ℝ} (N0 : 0 < N) (c0 : 0 ≤ c) (le : j ≤ J) : ∃ C₁ C₂ : ℝ, ∀ᶠ n : ℕ in atTop, ∀ {P ι κ : Type} [Grand.Limit.Divisors P] [Fintype κ] [DecidableEq κ]
    {𝕏 : Summit.Model P d} {H} {𝒰 : Ultrafilter ι} {𝕋 : ι → Summit.Near.EvenSiteBaseChange 𝕏.self} {χ : ∀ i, _} {L L₁ L₂ : κ → ∀ i, Pairs.Leaf H (𝕋 i) (χ i)} {𝓞 : κ → AddSubmonoid (Deg H)} {h u : κ → Deg H}
    {p o v a : Deg H} {E b top : ι → Deg H} {η m r : κ → ℝ} {O : ι → Order 𝕏 H} {F : ι → Finset (Deg H)} {τ} {ε C ζ θ' B ω θ α : ℝ} (side : κ → Bool),
    (∀ l, EvaluatedSummand 𝒰 (L l) (L₁ l) (L₂ l) (𝓞 l) (h l) (u l) p o v E b τ J K t T j n c ε (η l) (m l) (r l)) →
    HasComparableRanks (𝕋 := 𝕋) 𝒰 (fun i => (O i).on (F i)) j C (C₁ * ∑ l, η l + ζ) θ' B ω θ α τ → IsRank 𝒰 (L := fun i => stage (𝕋 i) (O i).ample (bare 𝕏.self H)) j τ → ε ≤ 1 ∧ 0 ≤ C ∧ 0 ≤ ζ →
    Weak.ample H p ∧ Cvx o ∧ Cvx v ∧ 0 ≤ v.1 → (∀ i, p + E i = (O i).k ∧ Cvx (E i) ∧ Cvx (b i)) →
    (∀ x ∈ Set.Icc 1 j, Weak.ample H (x • p + o - a) ∧ Weak.ample H (a - d • (N : ℝ)⁻¹ • (x • p + o - a))) →
    (∀ᶠ i in 𝒰, ∀ (W : Bool → GrMod (𝕏.self.all.deg H) (ModuleCat.{0} (𝕋 i).base.Cᵐᵒᵖ)) ε, (∀ s a, Cvx a → Products.Rough.Finite' (𝕋 i).base.C ((W s).obj a)) →
      (∀ s a e, (∃ c, ∃ x ∈ Set.Icc (1 : ℝ) M, c + x • E i = a ∧ Cvx (c - p) ∧ Cvx ((M : ℝ) • p - c)) → Cvx (e - a) → Cvx ((M : ℝ) • (O i).k - e) → Clear (W s) a e ε) →
        IsClear (O i) W (F i) j (top i) ε) →
    (∀ᶠ i in 𝒰, ∃ (W : Bool → _) (e : ∀ s, W s ⟶ Pairs.half (L₂ · i) side s) (S : LatticeWithQuotients (O i) (𝕋 i) (fun s => GrMod.twist (W s) (o + b i)) C ζ θ'),
      (∀ s, Function.Surjective ((e s).app a).hom ∧ ∀ a, Function.Injective ((e s).app a).hom ∧ Function.Surjective ((S.g s).app a).hom) ∧ letI k := (O i).k
      ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, S.Γ.R.dim (x • k + k + d • k) ≤ B ∧ Hall S.Γ.R (x • k + k + d • k) (θ • k) ω) →
    |∑ l : {l // side l = true}, r l - ∑ l : {l // side l = false}, r l| ≤ α + C₂ * ∑ l, η l + 8 * J * ε * ∑ l, m l := by
  obtain ⟨A, A0, main⟩ := exists_summand d
  obtain ⟨D, D0, nudge⟩ := exists_nudge d j T
  obtain ⟨G, room⟩ : ∃ G, j + T + (d + 2) * M = G := ⟨_, rfl⟩
  refine ⟨2 ^ (d + 1) * ((d + 2) * A), 2 * (2 * j ^ 2 * (1 + A) + 8 * J * A) + 4 * j ^ 2 * ((d + 2) ^ N + D + (d + 2) * A), ((main J K t c c0).and (eventually_gt_atTop (G + T))).mono ?_⟩
  rintro n ⟨main, long⟩ P ι κ _ _ _ 𝕏 H 𝒰 𝕋 χ L L₁ L₂ 𝓞 h u p o v a E b top η m r O F τ ε C ζ θ' B ω θ α side all alike rank ⟨one, C0, ζ0⟩ ⟨am, co, cv⟩ base early longer supply
  have η0 l := (all l).pos.1.le; have m0 l := (all l).pos.2; have A1 := zero_le_one.trans A0
  have total : 0 ≤ ∑ l, η l := Finset.sum_nonneg fun l _ => η0 l
  have cp : Cvx p := Weak.isConvex_of_ample am; have ch l : Cvx (h l) := (cp.add (all l).degrees.1).congr; have cu l : Cvx (u l) := (((all l).degrees.2.1.add (ch l)).add (ch l)).congr
  have each l : ∃ s Q, |r l - s| ≤ (2 * j ^ 2 * (1 + A) + 8 * J * A) * η l + 4 * J * ε * m l ∧ Reads (H := fun _ => H) (𝕋 := 𝕋) j (A * η l) s 𝒰 (p + E ·) τ Q ∧ ∀ᶠ i in 𝒰,
      StrongRankDescent.Joins (Q i) (((L₂ l i).Y.mod (L₂ l i).X).twist (o + b i)) (StrongRankDescent.ray (p + E i) j) (D * η l) ∧ StrongRankDescent.IsWellBehaved ((L₂ l i).Y.mod (L₂ l i).X) (𝓞 l) (h l) G (η l) (m l) := by
    obtain ⟨⟨pos, -⟩, ⟨hp, low, high⟩, poles, -, Γ, 𝒯, _, W, R, w, w', ρ, _, k, rank, thick, zigzag, read, tiny, rest⟩ := all l
    refine (main (L l) (L₁ l) (L₂ l) (o := (o + b ·)) (u := fun _ => u l) (δ := D * η l) rank thick zigzag (add_sub_cancel p (h l) ▸ (Weak.ample H).add am hp) ⟨pos, by positivity, m0 l, one, le⟩
      (read.imp fun _ => .imp fun _ => .imp_right fun l => l.mono fun _ => .imp_left (casts_bare · (le_mul_of_one_le_left pos.le A0))) (rest.mono fun _ k => k.1) (rest.mono fun _ k => k.2.1)
      (rest.mono fun i q => ⟨q.2.2.1, ⟨cp.add (base i).2.1, co.add (base i).2.2⟩, ?_⟩)).imp fun _ => .imp fun _ => .imp (·.trans_eq (by ring)) (.imp_right (·.and
        (rest.mono fun i q => StrongRankDescent.IsWellBehaved.twin ⟨q.1.1.calm, q.1.1.poles, q.1.1.size⟩ q.2.2.1 (cu l) ((high.add co).add ((ch l).smul (sub_nonneg.2 (Nat.cast_le.2 long.le)))).congr)))
    rw [add_right_comm o]
    exact nudge q.1.1 ⟨by omega, tiny.1, pos.le, le_rfl⟩ ⟨one_smul ℝ (E i) ▸ (poles i).2 1 zero_le_one, (poles i).1, q.2.2.2.1⟩ ⟨am, hp⟩ ⟨(low.add co).congr, high⟩ ⟨cv, tiny.2⟩ q.2.2.2.2
  choose s Q near reads good using each
  clear main nudge
  have part {f : κ → ℝ} (z : ∀ l, 0 ≤ f l) x : ∑ l : {l // side l = x}, f l ≤ ∑ l, f l :=
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => z _)).trans (Fintype.sum_subtype_add_sum_subtype (side · = x) f).le
  have some {f : κ → ℝ} (z : ∀ l, 0 ≤ f l) x : ∑ l : {l // side l = x}, .ofReal (f l) ≤ ENNReal.ofReal (∑ l, f l) :=
    (ENNReal.ofReal_sum_of_nonneg fun _ _ => z _).ge.trans (ENNReal.ofReal_le_ofReal (part z x))
  have below l {e} (x : ℕ) (k : Cvx (x • p - e)) (i : x + T ≤ G) : Cvx (G • h l - (e + o)) :=
    (((k.add ((all l).degrees.1.smul x.cast_nonneg)).add ((all l).degrees.2.2.add (cu l))).add ((ch l).smul (sub_nonneg.2 (Nat.cast_le.2 i)))).congr
  rw [mul_assoc, mul_assoc] at alike
  have final := alike.sums (Q := Q) (s := s) (e := (A * η ·)) (δ := (d + 2) ^ N * ∑ l, η l + D * ∑ l, η l) (m := ∑ l, m l) side rank
    (fun l => ⟨mul_nonneg A1 (η0 l), funext (base · |>.1) ▸ reads l⟩) ⟨by positivity, C0, ζ0, by positivity⟩
    (by rw [← Finset.mul_sum]; exact le_mul_of_one_le_left (by positivity) (by norm_cast; omega)) ?_
  · have key x := abs_le.1 ((Finset.abs_sum_le_sum_abs (fun l : {l // side l = x} => r l - s l) .univ).trans ((part (f := fun l => |r l - s l|) (fun _ => abs_nonneg _) x).trans
      (Finset.sum_le_sum fun l _ => near l)))
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at key
    rw [abs_le] at final ⊢
    constructor <;> linarith only [final.1, final.2, (key true).1, (key true).2, (key false).1, (key false).2]
  filter_upwards [longer, supply, eventually_all.2 good] with i longer supply good
  obtain ⟨W, e, S, maps, hall⟩ := supply
  have quiet x (l : {l // side l = x}) := (good l).2
  have pole l {x : ℝ} (z : 0 ≤ x) := add_mem (((all l).poles i).2 x z) ((all l).poles i).1
  have split (x : ℕ) : x • (O i).k + (o + b i) = x • p + o + ((x : ℝ) • E i + b i) := by rw [← (base i).1]; module
  refine ⟨_, _, S, longer _ _ (fun x a c => ⟨ne_top_of_le_ne_top (finite_half (T := (L₂ · i)) (side := side) (s := x) fun l => (all l).finite i _ (c.add (co.add (base i).2.2)))
    (gauge_le Rk ((e x).app (a + (o + b i))).hom fun _ _ => ⟨trivial, fun z => ((maps x).2 _).1 (z.trans (map_zero _).symm)⟩)⟩) ?_, fun x a => ((maps x).2 a).2, hall, fun x => ⟨?_, fun y k => ?_⟩⟩
  · rintro x _ f ⟨c, y, ⟨y1, -⟩, rfl, low, high⟩ step far
    have y0 := zero_le_one.trans y1
    refine StrongRankDescent.clear_twist ?_
    rw [add_add_add_comm c]; rw [← (base i).1] at far
    exact ((StrongRankDescent.clear_sum (c := (((d + 1) * M : ℕ) : ℝ) • E i) (quiet x) (e x) ((maps x).2 _).1 ((congrArg (Weak.ample H).Mem (show p + (c - p + o) = c + o by abel)).mp
      ((Weak.ample H).add am (low.add co))) fun l => ⟨below l M high.congr (by rw [← room]; nlinarith only [Nat.zero_le (d * M)]), pole l y0⟩).2 step.congr fun l =>
        ⟨η0 l, ((all l).poles i).2 _ (Nat.cast_nonneg _), (((below l (e := ((d + 1) * M) • p) _ Cvx.zero.congr (show (d + 1) * M + T ≤ G by rw [← room]; nlinarith only [Nat.zero_le M])).add co).add
          ((((far.add low).add cp).add ((base i).2.1.smul y0)).smul (d + 1).cast_nonneg)).congr⟩).imp
      fun _ => .imp_right (·.trans (ENNReal.ofReal_le_ofReal ((part η0 x).trans (le_mul_of_one_le_left total A0))))
  · have sum := (StrongRankDescent.joins_pi (fun l : {l // side l = x} => (good l).1) fun l => mul_nonneg D0 (η0 l)).flip.mono le_rfl ((Finset.mul_sum ..).ge.trans (mul_le_mul_of_nonneg_left (part η0 x) D0))
    rw [(base i).1] at sum
    refine (joins_twisted (e x) ?_).next sum (by positivity) (by positivity)
    rintro _ ⟨y, k, rfl⟩
    have eq : a + N • (N : ℝ)⁻¹ • (y • p + o - a) = y • p + o := by rw [← Nat.cast_smul_eq_nsmul ℝ N, smul_inv_smul₀ (by positivity), add_sub_cancel]
    have := StrongRankDescent.fills_sum (N := N) (quiet x) (e x) (maps x).1 (ample_times (early y k).1 (show 0 < (N : ℝ)⁻¹ by positivity)) (early y k).2
      fun l => ⟨by rw [eq]; exact below l y Cvx.zero.congr (by have := k.2; omega), pole l y.cast_nonneg⟩
    rw [eq, ← split] at this
    exact add_le_of_nonpos_of_le (Rk.eq_zero (LinearMap.ker_eq_bot.2 ((maps x).2 _).1).le).le (this.trans (by grw [some η0, ENNReal.ofReal_mul' total]; norm_cast))
  have := (StrongRankDescent.clear_sum (c := 0) (t := 0) (quiet x) (e x) ((maps x).2 _).1 ((congrArg (Weak.ample H).Mem (show (y : ℝ) • p + o = y • p + o by module)).mp
    ((Weak.ample H).add (ample_times am (Nat.cast_pos.2 k.1)) co)) fun l => ⟨below l y Cvx.zero.congr (by have := k.2; omega), pole l y.cast_nonneg⟩).1
  rw [← split] at this
  exact ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg fun l _ => m0 l) (this.trans (some m0 x))

end FormsAsCovers.Summit.Prime.Rays
