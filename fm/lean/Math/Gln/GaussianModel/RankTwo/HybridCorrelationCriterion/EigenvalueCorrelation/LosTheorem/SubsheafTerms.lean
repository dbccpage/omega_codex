import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Limits
import Gln.GaussianModel.RankTwo.BaseChange.Slopes.HullsDetermineHeights
import Gln.GaussianModel.RankTwo.TameSystems.Limit.UniformlyTameTerms
import Gln.GaussianModel.MaassForms.Congruence.Smoothing.CountableSites

noncomputable section
namespace RankTwoForms.Hybrid.EigenvalueCorrelation.LosTheorem
open GaussianFoundations GaussianFoundations.Galois Maass Surf Filter Topology
open Varieties (quot)

theorem skewHt_le_hull {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω (Fin 2)} {Y : Ω.Sub Unit} {x u b : ℝ} (o : (sys ⊤ Y).Over V.const V.field) (i)
    (p : 0 < x) (q : 0 ≤ u) (r : 0 < b) :
    skewHt u x ((V.height i).emb Y) / (1 - rk Y) ≤ V.hull (sys ⊤ Y) (Function.update (fun _ => b) i x) ((x + u) * b) / b - x := by
  obtain ⟨-, y, z⟩ := Sys.over_sys.1 o
  rw [Slopes.excess_top_unit] at z
  have m := Variety.modest o
  have box (j : Fin 2) {c : ℝ} (p : 0 < c) := V.family.exists_box (a := Pi.single j c) fun _ => by rw [Pi.single_apply]; positivity
  obtain ⟨B, h⟩ := box i p
  have eq {c W} (c0 : 0 < c) (w : V.family.Box W (Pi.single (i + 1) c)) :
      V.hull (sys ⊤ Y) (Function.update (fun _ => c) i x) ((x + u) * c) = V.family.hullOver .univ (B * (fun _ => sys ⊤ Y) * W) (c * (x + u)) := by
    rw [Varieties.hullOver_univ ((h.even.over.mul m.over).mul w.even.over) (by positivity), mul_right_comm, mul_comm c, ← V.hullAt_family]
    refine m.hullAt_eq ?_ (fun j => by rw [Function.update_apply]; positivity) (by positivity)
    convert h.mul w
    ext j; fin_cases i <;> fin_cases j <;> simp
  rw [div_le_iff₀' z]
  refine le_of_forall_pos_le_add fun ε e => le_of_tendsto (V.tendsto_hull i y p q) ?_
  filter_upwards [Varieties.eventually_hullOver_le (Finset.mem_univ (i + 1)) (h.even.over.mul m.over) (add_nonneg p.le q) (div_pos e z), eventually_gt_atTop 0] with c hi c0
  obtain ⟨W, w⟩ := box (i + 1) c0
  obtain ⟨W', w'⟩ := box (i + 1) r
  have lo := Varieties.mul_hullOver_erase_le (Finset.mem_univ _) (h.even.over.mul m.over) w' (add_nonneg p.le q)
  rw [eq c0 w, eq r w']
  linear_combination (1 - rk Y) * ((div_le_iff₀' c0).2 (hi W w) + (le_div_iff₀' r).2 lo) + mul_div_cancel₀ ε z.ne'

variable {E : Lin} [Tensor E] [Complete E] {S : Surf E} {I : Type} {𝒰 : Ultrafilter I} {K K' : I → Lin} [∀ i, Tensor (K i)] [∀ i, Complete (K i)]
  [∀ i, Tensor (K' i)] [∀ i, Complete (K' i)] {f : ∀ i, SitedFieldEmbedding E (K i)} {T : ∀ i, Surf (K i)} {U : Surf (FieldUltraproduct 𝒰 K)} {τ : S.Terms f T U}
  {f' : ∀ i, SitedFieldEmbedding E (K' i)} {T' : ∀ i, Surf (K' i)} {U' : Surf (FieldUltraproduct 𝒰 K')} {σ : ∀ i, SitedFieldEmbedding (K i) (K' i)}
  {Z Z' : (Fun (FieldUltraproduct 𝒰 K)).Sub Unit} {B B' : ∀ i, (Fun (K i)).Sub Unit}

theorem terms_map (τ : S.Terms f T U) (τ' : S.Terms f' T' U') (e : ∀ i, (σ i).comp (f i) = f' i) (u : U.IsChange U' (.uprod 𝒰 σ)) (z : U.V.field Z) :
    τ'.toPartialFieldEmb (Fun.map (.uprod 𝒰 σ) Z) = SitedFieldEmbedding.uprod 𝒰 (fun i => Fun.map (σ i)) (τ.toPartialFieldEmb Z) := by
  let a := τ'.toPartialFieldEmb.comp ((Fun.map (.uprod 𝒰 σ)).toPartialFieldEmb U.V.field) fun _ _ Y y => (u.toChange_apply Y ▸ u.toChange.field y :)
  let b := ((SitedFieldEmbedding.uprod 𝒰 fun i => Fun.map (σ i)).toPartialFieldEmb ⊤).comp τ.toPartialFieldEmb fun _ _ _ _ => trivial
  have eq {ι : Type} [Finite ι] {Z : (Fun (FieldUltraproduct 𝒰 K)).Sub ι} : a.equalizer b Z ↔
      U.V.field Z ∧ τ'.toPartialFieldEmb (Fun.map (.uprod 𝒰 σ) Z) = SitedFieldEmbedding.uprod 𝒰 (fun i => Fun.map (σ i)) (τ.toPartialFieldEmb Z) := by
    rw [PartialFieldEmb.equalizer_apply, and_self]; rfl
  refine (eq.1 (S.fieldOver_le (fun _ _ X => ?_) (fun _ _ Y y => ?_) (τ.limit.field_eq.le z))).2
  · obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
    refine eq.2 ⟨τ.limit.field_eq.ge (S.fieldOver_const _), ?_⟩
    rw [Fun.map_const, SitedFieldEmbedding.uprod_ultralimit, τ.const, τ'.const]; simp
  refine eq.2 ⟨τ.limit.field_eq.ge (fieldOver_map y), ?_⟩
  have c {k k' : Lin} [Tensor k] [Tensor k'] (g : SitedFieldEmbedding E k) (σ : SitedFieldEmbedding k k') : Fun.map σ (Fun.map g Y) = Fun.map (σ.comp g) Y := by
    obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y; simp
  simp only [τ.old y, SitedFieldEmbedding.uprod_ultralimit, c, SitedFieldEmbedding.uprod_comp_ultralimit, e, τ'.old y]

variable [Unbounded (𝒰 : Filter I)]

variable (𝒰 T) in
abbrev family : Varieties (fun i => Fun (K i)) (Fin 2) := { 𝒰, term i := (T i).V, unit _ := 1, unit_pos _ := one_pos }

theorem tendsto_degrees {Y} (c : (family 𝒰 T).Converges Y) (j) : Tendsto (fun i => ((T i).cls (Y i)).1 j) 𝒰 (𝓝 ((family 𝒰 T).deg Y j)) :=
  (c.tendsto j).congr' (c.term.mono fun _ x => (div_one _).trans (Fixed.cls_fst x j).symm)

theorem tendsto_sq {X Y} (h : τ.IsLim X Y) (x : U.Fixed X) (c : (family 𝒰 T).Converges Y) :
    Tendsto (fun i => dot ((T i).cls (Y i)) ((T i).cls (Y i)) / 2) 𝒰 (𝓝 (dot (U.cls X) (U.cls X) / 2)) := by
  have : (family 𝒰 T).vol ((family 𝒰 T).cls Y) = U.V.family.vol (U.V.family.cls fun _ => X) := Cycles.volume_unique ((family 𝒰 T).isInter.volume c.rational) fun Λ l ε e => by
    filter_upwards [U.V.family.isInter.volume x Λ l ε e, self_mem_nhdsWithin] with η k (p : 0 < η)
    filter_upwards [k, eventually_ge_atTop 1] with m k q
    have pow : τ.IsLim (X ^ m) (Y ^ m) := Nat.le_induction (P := fun m _ => τ.IsLim (X ^ m) (Y ^ m)) (by simpa) (fun _ _ k => by simpa only [pow_succ] using k.mul h) m q
    rw [Pi.pow_def, U.V.hullAt_family] at k
    rwa [Varieties.hullAt, Varieties.lim_eq]
    simp only [mul_one, one_pow, div_one]
    exact pow.tendsto_hull (fun _ => by positivity) (by positivity)
  simpa [Varieties.vol, dot_cls, sq] using (this ▸ c.tendsto_vol :)

variable (τ) in
structure Tends (B : ∀ i, (Fun (K i)).Sub Unit) (Z : (Fun (FieldUltraproduct 𝒰 K)).Sub Unit) : Prop where
  fixed : U.Fixed (sys ⊤ Z)
  hasLim : HasLim B
  eq : τ.toPartialFieldEmb Z = ulim 𝒰 B
  converges : (family 𝒰 T).Converges (quot B)
  deg : (family 𝒰 T).deg (quot B) = (U.cls (sys ⊤ Z)).1

theorem isLim [HasLim B] (z : U.Fixed (sys ⊤ Z)) (o : (family 𝒰 T).Over (quot B)) (e : τ.toPartialFieldEmb Z = ulim 𝒰 B) : τ.IsLim (sys ⊤ Z) (quot B) :=
  ⟨z.isOver, o, fun _ => ⊤, B, inferInstance, ‹_›, .of_forall fun _ => rfl, (Sys.map_sys _ (Class.top _) (fixed_sys.1 z).2.1).trans (congrArg₂ _ (by simp) e)⟩

theorem exists_tends (τ : S.Terms f T U) (z : U.Fixed (sys ⊤ Z)) : ∃ B, Tends τ B Z := by
  obtain ⟨-, m, p, s⟩ := fixed_sys.1 z
  obtain ⟨Y, _, y, e⟩ := τ.field m
  rw [top_inf_eq] at s
  rw [Slopes.excess_top_unit] at p
  have rank := (tendsto_rk_ultralimit 𝒰 Y).const_sub 1
  rw [e, τ.rk_eq m] at rank
  have o : (family 𝒰 T).Over (quot Y) := (rank.eventually_const_lt p).mono fun i p => Sys.over_sys.2 ⟨Class.top _, y i, by rwa [Slopes.excess_top_unit]⟩
  obtain ⟨r, le⟩ := o.rational (a := (U.cls (sys ⊤ Z)).1) fun j Λ => by
    have l := Λ.cast_nonneg (α := ℝ)
    have l' := Λ.cast_add_one_pos (α := ℝ)
    rw [z.cls_fst_sys, top_inf_eq, Slopes.excess_top_unit, le_div_iff₀' p]
    refine (ge_of_tendsto (U.V.tendsto_hull j m l' l) ((eventually_gt_atTop 0).mono fun b b0 => mul_le_mul_of_nonneg_left ?_ p.le)).trans
      ((Norms.skewHt_le l l'.le (s.2 j) _).trans (by simp))
    refine le_of_tendsto_of_tendsto (o.tendsto_tilt j l)
      ((((isLim z o e.symm).tendsto_hull (fun _ => by rw [Function.update_apply]; positivity) (by positivity)).div_const b).sub_const _) (Eventually.mono o fun i o => ?_)
    refine (skewHt_le_hull o j l' l b0).trans' ?_
    simpa [Norms.skew_self, Norms.skew_sys _ (Class.top _) (y i) _ (Λ + 1)] using Norms.skew_mono ((T i).V.height j) (sys ⊤ (Y i)) l l le_rfl (lt_add_one _).le
  obtain ⟨B, -, t, c : (family 𝒰 T).Converges (quot B)⟩ := r.exists_converges
  obtain ⟨R, count, on⟩ := HasLim.exists_on Y
  obtain ⟨R', count', -, room⟩ := Maass.Congruence.Smoothing.exists_room count Set.countable_empty (by simp)
  choose A a on' using fun i => exists_on (B i)
  choose g fix sub using fun i => room _ (a i)
  have has : HasLim fun i => perm (g i) (B i) := .of_on count' fun i => On.mono (On.image (on' i) _) (sub i)
  have same : (quot fun i => perm (g i) (B i)) = quot B := funext fun i => by simpa using sys_perm (g i) ⊤ (B i)
  have eq : τ.toPartialFieldEmb Z = ulim 𝒰 fun i => perm (g i) (B i) := by
    rw [← e, eq_comm, ultralimit_eq_iff, ← zero_mul (1 - rk Z)]
    refine (t.mul rank).congr' ((rank.eventually_const_lt p).mono fun i p => ?_)
    have : perm (g i) (Y i) = Y i := (On.congr (on i) (h := 1) (fix i)).trans (perm_one _)
    simp only [top_inf_eq, Slopes.excess_top_unit, div_mul_cancel₀ _ p.ne']
    conv_rhs => rw [← this]
    simp
  have lim := same ▸ isLim z (same ▸ c.rational.over) eq
  refine ⟨_, z, has, eq, same ▸ c, same ▸ le_antisymm (fun j => ?_) (Terms.AreTermsOf.degrees_le ⟨lim.1, c.term, lim.2.2⟩ (tendsto_pi_nhds.2 (tendsto_degrees c))).2⟩
  exact ((Varieties.Limit.tendsto_share o (.of_forall fun _ => le_top) t).2.2.deg_le c.rational.over r j).trans (le j)

namespace Tends

theorem isLim (h : Tends τ B Z) : τ.IsLim (sys ⊤ Z) (quot B) := have := h.hasLim; LosTheorem.isLim h.fixed h.converges.rational.over h.eq

theorem inner (h : Tends τ B Z) (k : Tends τ B' Z') :
    Tendsto (fun i => inner ℝ ((T i).cls (quot B i)).2 ((T i).cls (quot B' i)).2) 𝒰 (𝓝 (inner ℝ (U.cls (sys ⊤ Z)).2 (U.cls (sys ⊤ Z')).2)) := by
  have a := h.deg ▸ tendsto_degrees h.converges
  have b := k.deg ▸ tendsto_degrees k.converges
  have eq {k : Lin} [Tensor k] [Complete k] {S : Surf k} {X Y} (x : S.Fixed X) (y : S.Fixed Y) : Inner.inner ℝ (S.cls X).2 (S.cls Y).2 =
      ((S.cls X).1 0 * (S.cls Y).1 1 + (S.cls X).1 1 * (S.cls Y).1 0 + dot (S.cls X) (S.cls X) / 2 + dot (S.cls Y) (S.cls Y) / 2 - dot (S.cls (X * Y)) (S.cls (X * Y)) / 2) / 2 := by
    rw [cls_mul x y, dot_add_left, dot_add_right, dot_add_right, dot_comm (S.cls Y) (S.cls X)]; unfold Surf.dot; ring
  rw [eq h.fixed k.fixed]
  exact (((((((a 0).mul (b 1)).add ((a 1).mul (b 0))).add (tendsto_sq h.isLim h.fixed h.converges)).add (tendsto_sq k.isLim k.fixed k.converges)).sub
    (tendsto_sq (h.isLim.mul k.isLim) (h.fixed.mul k.fixed) (h.converges.mul k.converges))).div_const 2).congr'
    ((h.converges.term.and k.converges.term).mono fun i x => (eq x.1 x.2).symm)

theorem map (h : Tends τ B Z) (τ' : S.Terms f' T' U') (e : ∀ i, (σ i).comp (f i) = f' i) (u : U.IsChange U' (.uprod 𝒰 σ)) (t : ∀ i, (T i).IsChange (T' i) (σ i)) :
    ∃ B' Z', Tends τ' B' Z' ∧ u.prim (U.cls (sys ⊤ Z)).2 = (U'.cls (sys ⊤ Z')).2 ∧ ∀ᶠ i in 𝒰, (t i).prim ((T i).cls (quot B i)).2 = ((T' i).cls (quot B' i)).2 := by
  have key {k k' : Lin} [Tensor k] [Complete k] [Tensor k'] [Complete k'] {S : Surf k} {S' : Surf k'} {σ Z} (c : S.IsChange S' σ) (z : S.Fixed (sys ⊤ Z)) :
      S'.Fixed (sys ⊤ (Fun.map σ Z)) ∧ c.cl (S.cls (sys ⊤ Z)) = S'.cls (sys ⊤ (Fun.map σ Z)) := by
    simpa [Sys.map_sys] using And.intro (c.fixed z) (c.cl_cls z)
  let c : Changes (family 𝒰 T) (family 𝒰 T') := { term i := (t i).toChange }
  have same : c.sys (quot B) = quot fun i => Fun.map (σ i) (B i) := funext fun i => ((t i).toChange_sys _).trans (by simp [Sys.map_sys])
  have deg := same ▸ c.deg h.converges.rational.over
  have each := h.converges.term.mono fun i => key (t i)
  have ⟨z, eq⟩ := key u h.fixed
  have := h.hasLim
  refine ⟨fun i => Fun.map (σ i) (B i), _, ⟨z, inferInstance, ?_, ⟨same ▸ c.rational h.converges.rational, each.mono fun _ h => h.1, fun j => ?_⟩,
    deg.trans (h.deg.trans (congrArg Prod.fst eq))⟩, congrArg Prod.snd eq, each.mono fun _ h => congrArg Prod.snd h.2⟩
  · rw [terms_map τ τ' e u (fixed_sys.1 h.fixed).2.1, h.eq, SitedFieldEmbedding.uprod_ultralimit]
  rw [deg]
  exact (tendsto_degrees h.converges j).congr' (each.mono fun _ h => ((congrArg (·.1 j) h.2).trans (h.1.cls_fst j)).trans (div_one _).symm)

end Tends
end RankTwoForms.Hybrid.EigenvalueCorrelation.LosTheorem
