import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.GaussianFlags.ClassInvariance
import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.GaussianFlags.ScoreTruncation
import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.HeightMonotonicity
import Gln.GaussianModel.RankTwo.Algebraicity.LabelsAndBlindings
import Gln.GaussianModel.RankTwo.BaseChange.Values.Main
import Gln.GaussianModel.MaassForms.RemoteFields.Point.Stacks

noncomputable section
namespace RankTwoForms.Algebraicity₂
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf Gauss
open GaussianFoundations.Nullstellensatz (Spins RankOneConstantFlag img)
open Maass.Remote.DivisorConstruction.Interpolate (unifSq)
open scoped RealInnerProductSpace

structure Gauss.IsStackedFlagSequence {k : Lin} [Tensor k] (P : Spins) (z : ℕ → RankOneConstantFlag k) (y : ℕ → k.Sub Unit) : Prop where
  stack : Stacks z 0 1 y
  termLawSupportedIn (n) : (z n).LawSupportedIn (.Icc 0 1)
  «on» (n t) : On (P.sites {0}) (z n t)

namespace Gauss.IsStackedFlagSequence
variable {F A A' : Ground} {f : F.Hom A} {f' : F.Hom A'} {P : Spins} {z : ℕ → RankOneConstantFlag A.k} {z' : ℕ → RankOneConstantFlag A'.k} {y : ℕ → A.k.Sub Unit} {y' : ℕ → A'.k.Sub Unit} {ε μ : ℝ}

theorem tendsto_mean (s : IsStackedFlagSequence P z y) : Tendsto (fun n => (z n).mean) (hyperfilter ℕ) (𝓝 (rk (ulim (hyperfilter ℕ) y))) :=
  let ⟨_, _, v, _, _, h⟩ := s.stack
  (tendsto_rk_ultralimit ..).congr fun n => v.rk_eq_mean (by simpa using h n) (s.termLawSupportedIn n)

theorem gauss (s : IsStackedFlagSequence P z y) (m : Tendsto (fun n => (z n).mean) (hyperfilter ℕ) (𝓝 μ)) (x : A.S.V.Subsheaf (ulim _ y)) {α : A.S.SystemClass₂} (a : Nef α) (e : 0 < ε) :
    ∃ τ > 0, ∀ᶠ ρ : ℝ in atTop, ∀ d : ℕ, 0 < d → letI u := √d / (2 * ρ); letI ξ := A.S.poles (ulim _ y)
      ∃ G, Stacks (fun n => copySum P (z n) d) (d * μ - ρ * √d) (d * μ + ρ * √d) G ∧ A.S.V.Subsheaf (ulim _ G) ∧
        (∀ᶠ n in hyperfilter ℕ, tails (copySum P (z n) d) d (d * μ - ρ * √d) (d * μ + ρ * √d) ≤ u) ∧ ‖A.S.poles (ulim _ G)‖ ≤ (‖ξ‖ + ε) * u ∧
          dot α (A.S.poles (ulim _ G)) ≤ u * (dot α ξ + ε * ‖α‖) ∧ u * (dot α ξ - ε * ‖α‖) ≤ A.S.trunc α (τ * √d) (ulim _ G) := by
  obtain ⟨w, v⟩ := exists_hasValues (unifSq _ s.termLawSupportedIn)
  obtain rfl := tendsto_nhds_unique m (v.tends.mean v.unif)
  obtain ⟨τ, t, h⟩ := A.gaussian_flag_class_stable (A.S.const_eq ▸ v.isStack s.stack one_pos) (v.lawSupportedIn_of_forall s.termLawSupportedIn) x e
  refine ⟨τ * (‖α‖ + 1), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, h] with ρ r h d p
  have q : 0 < ρ * √d := by positivity
  have l : d * w.mean - ρ * √d < d * w.mean + ρ * √d := by linarith
  obtain ⟨G, g⟩ := exists_stacks (fun n => copySum P (z n) d) l.le
  obtain ⟨sub, norm, h⟩ := h d p _ ⟨_, isCopySum (v.on s.on) d, A.S.const_eq ▸ (v.copySum d).isStack g l⟩
  obtain ⟨up, lo⟩ := h A A.id α a
  simp only [show ∀ ξ, A.id.cl ξ = ξ from fun _ => Prod.ext rfl (IsChange.prim_id ..), Ground.id_emb, SitedFieldEmbedding.upow, Fun.map, SitedFieldEmbedding.uprod_id] at up lo
  refine ⟨G, g, sub, ?_, norm, up, lo _ (by linarith [show 0 ≤ τ * √d by positivity])⟩
  filter_upwards [m.const_mul (d : ℝ) (Metric.closedBall_mem_nhds _ (half_pos q))] with n near
  have c := isCopySum (s.on n) d
  exact (tails_copySum c (s.termLawSupportedIn n) q (c.mean ▸ near)).trans_eq (by field_simp; simp)

theorem falls (s : IsStackedFlagSequence P z y) (s' : IsStackedFlagSequence P z' y') (x : A.S.V.Subsheaf (ulim _ y)) (x' : A'.S.V.field (ulim _ y')) (mean : ∀ n, (z n).mean = (z' n).mean)
    (le : ∀ (d : ℕ) (ι : Type) [Finite ι] (n : ι → ℕ) Z, ∫ t in (0)..d, rk ((pi fun j => copySum P (z (n j)) d t) ⊓ f.emb Z) ≤
      ∫ t in (0)..d, rk ((pi fun j => copySum P (z' (n j)) d t) ⊓ f'.emb Z)) :
    A'.S.V.Subsheaf (ulim _ y') ∧ ∀ α, Nef α → dot (f'.cl α) (A'.S.poles (ulim _ y')) ≤ dot (f.cl α) (A.S.poles (ulim _ y)) := by
  have eq (d : ℕ) (n) : ∫ t in (0)..d, rk (copySum P (z n) d t) = ∫ t in (0)..d, rk (copySum P (z' n) d t) := by
    have c := isCopySum (s.on n) d
    have c' := isCopySum (s'.on n) d
    simpa using (DeFinettiTheory.meanOn_eq_integral (c.lawSupportedIn_of_isCopySum (s.termLawSupportedIn n)) d.cast_nonneg ⊤).symm.trans <|
      .trans (by simp [c.mean, c'.mean, mean]) (DeFinettiTheory.meanOn_eq_integral (c'.lawSupportedIn_of_isCopySum (s'.termLawSupportedIn n)) d.cast_nonneg ⊤)
  replace x' : A'.S.V.Subsheaf (ulim _ y') := Rises.subsheaf' (f := f) (f' := f') (y := y) <| by
    simpa using s.stack.rises (f := f) (f' := f') (d := 1) (τ := 0) s'.stack one_pos x x' (by simp [tails]) (by simpa [copySum] using eq 1)
      (by simpa [copySum] using le 1)
  refine ⟨x', fun α a => ?_⟩
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun ε => dot (f.cl α) (A.S.poles (ulim _ y)) + ε * (‖f.cl α‖ + ‖f'.cl α‖ + ‖A.S.poles (ulim _ y)‖ + ε + 1))
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) (eventually_nhdsWithin_of_forall fun ε (e : 0 < ε) => ?_)
  obtain ⟨_, -, h⟩ := s.gauss s.tendsto_mean x (f.change.nef a) e
  obtain ⟨τ, t, h'⟩ := s'.gauss (s.tendsto_mean.congr mean) x' (f'.change.nef a) e
  obtain ⟨C, -, fall⟩ := exists_trunc_le a e
  obtain ⟨ρ, ⟨r, large⟩, h, h'⟩ := (((eventually_gt_atTop 0).and ((tendsto_id.const_div_atTop (C * τ)).eventually_le_const e)).and (h.and h')).exists
  obtain ⟨d, p, fall⟩ := ((eventually_gt_atTop 0).and
    (((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop t).eventually (fall (1 / (2 * ρ ^ 2)) (by positivity)))).exists
  obtain ⟨G, g, sub, tl, norm, up, -⟩ := h d p
  obtain ⟨G', g', sub', tl', -, -, lo⟩ := h' d p
  have u : 0 < √d / (2 * ρ) := by positivity
  have := fall (f := f) (f' := f') (y := G) (y' := G') <| by
    convert g.rises g' (by linarith [show 0 < ρ * √d by positivity]) sub sub'.1 (tl.and tl') (eq d) (le d) using 1
    rw [add_sub_sub_cancel]; field_simp; norm_num
  replace := lo.trans this
  grw [norm, Function.comp_apply, show C * (1 / (2 * ρ ^ 2)) * (τ * √d) = C * τ / id ρ * (√d / (2 * ρ)) by simp; ring, large] at this
  exact le_of_mul_le_mul_left (by linarith) u

end Gauss.IsStackedFlagSequence

theorem Degeneration.blinding {K F : Ground} {e : K.Hom F} {Q Q' : Residue e} (x : Degeneration Q Q') {Δ P c} {R : Set Site}
    (blind : ∀ V, ⟪Q'.near.prim V, Δ⟫ = 0) (norm : ‖Δ‖ ≤ 1) (meets : c ≤ ⟪Q'.far.prim P, Δ⟫) (r : R.Countable) (r' : R.Infinite) :
    Nonempty (Blinding Q P c R) := by
  obtain ⟨u, v, i⟩ : ∃ u : Label Q'.N.k ℝ, u.IsUniform ∧ u.In (On R) := by
    obtain ⟨u, T, v, -, t, -, i⟩ := (rich_top (Ω := Q'.N.k)).packings.exists_isUniform Set.countable_empty
    obtain ⟨g, -, l⟩ := Remote.exists_perm_into Set.countable_empty t r' (by simp) (by simp)
    exact ⟨_, v.image (perm g), fun V => On.mono (On.image (i V) g) l⟩
  have int {ι : Type} [Finite ι] {Y : Q.N.k.Sub ι} (o : On Rᶜ Y) := u.hasIntegral_flag fun t => i.off (x.on o t)
  let δ : PSpec (On Rᶜ : Class Q.N.k) Q'.N.k := ⟨fun Y => u.integral (x.flag Y), fun o => (v.rk_eq_mean (int o) (x.scoresIn _)).trans (x.mean _),
    fun o o' l => (int o).le ((int o').comap _) (x.le_comap l)⟩
  have «on» {ι : Type} [Finite ι] {Y : Q.N.k.Sub ι} {S} (o : On Rᶜ Y) (o' : On S Y) : On (S ∪ R) (δ Y) :=
    (int o).mem (On.closed _) (fun V => On.mono (i V) Set.subset_union_right) (x.on (On.mono o' Set.subset_union_left))
  have base {ι : Type} [Finite ι] {X : K.k.Sub ι} (o : On Rᶜ X) : δ (Q.base.emb X) = Q'.base.emb X :=
    v.eq (int (Q.base.emb.on o)) (u.hasIntegral_on i (Q'.base.emb.on o)) fun t m => by simp [x.base, Flag.ind_apply, m.1, m.2.le]
  refine ⟨Q'.Ω, Q'.far, ⟨fun Y => Q'.near.emb (δ Y), fun o => (Emb.rk_eq ..).trans (δ.rk_eq o), fun o o' l => Q'.near.emb.toSpec.le_comap (δ.le_comap o o' l)⟩,
    fun o o' => Q'.near.emb.on («on» o o'), fun {_ _ X} o => (congrArg _ (base o)).trans (congrArg (·.emb X) Q'.comm), Δ, norm, meets,
    fun E => by rw [← Ground.Hom.prim_comp, ← Q'.comm, Ground.Hom.prim_comp, blind], fun {Y} o y => ?_⟩
  obtain ⟨S, c, s⟩ := exists_on_family Y
  obtain ⟨P, rfl, -⟩ := Nullstellensatz.exists_spins c r
  have field : Q'.N.S.V.field (ulim _ fun n => δ (Y n)) :=
    Q'.base.change.field_eq ▸ K.S.fieldOver_spec δ r «on» base o (Q.base.change.field_eq ▸ y.1)
  obtain ⟨j, eq⟩ := Q'.near.change
  have map : Fun.map Q'.near.emb (ulim _ fun n => δ (Y n)) = ulim _ fun n => Q'.near.emb (δ (Y n)) := SitedFieldEmbedding.uprod_ultralimit ..
  have map₀ : Fun.map Q.near.emb (ulim _ Y) = ulim _ fun n => Q.near.emb (Y n) := SitedFieldEmbedding.uprod_ultralimit ..
  replace eq := (congrArg (· (ulim _ fun n => δ (Y n))) eq).trans map
  have ind {S} {n} (o : On S (Y n)) := (Flag.isLat_class (On S)).ind (Q.near.emb.on o)
  obtain ⟨sub, le⟩ := IsStackedFlagSequence.falls (f := Q.far) (f' := Q'.far) (P := P) (z := fun n => .ind (Q.near.emb (Y n))) (z' := fun n => img Q'.near.emb.toEmb (x.flag (Y n)))
    ⟨stacks_ind _, fun _ => Maass.Gauss.lawSupportedIn_ind₂ _, fun n => ind (s n)⟩
    ⟨⟨_, R, v.image Q'.near.emb.toEmb, fun V => Q'.near.emb.on (i V), fun n t => Q'.near.emb.on (x.on (o n) t), fun n => by simpa using (int (o n)).image Q'.near.emb⟩,
      fun _ => (x.scoresIn _).map _, fun n t => Q'.near.emb.on (x.on (s n) t)⟩ (map₀ ▸ Q.near.change.subsheaf y) (eq ▸ j.field field)
    (by simp [(Flag.Map.isEmb_ofEmb _).mean, x.mean]) fun d ι _ n Z => by
      have e (n) : Flag.ind (Q.near.emb (Y n)) = img Q.near.emb.toEmb (.ind (Y n)) := by simp
      simpa only [e, ← DeFinettiTheory.img_copySum, Flag.map_apply, Flag.Map.ofEmb_apply, Q.near.emb.map_pi, Q'.near.emb.map_pi] using x.le P d Z fun j => s (n j)
  have y' : Q'.N.S.V.Subsheaf _ := ⟨field, fun i => (j.bdl i field).1 (eq ▸ sub.2 i)⟩
  simp only [← poles_eq_chern]
  refine ⟨sub, ?_, ?_⟩
  · rw [← map, ← Q'.near.change.cl_poles y']; exact blind _
  · rwa [Q.near.change.cl_poles y, map₀]

end RankTwoForms.Algebraicity₂
