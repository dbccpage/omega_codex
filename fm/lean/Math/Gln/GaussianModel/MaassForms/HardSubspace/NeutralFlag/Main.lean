import Gln.GaussianModel.MaassForms.HardSubspace.NeutralFlag.Defs
import Gln.GaussianModel.MaassForms.HardSubspace.NeutralFlag.FlagLimits
import Gln.GaussianModel.MaassForms.HardSubspace.NeutralFlag.FiniteStage

noncomputable section
namespace Maass.HardSubspace₂.View
open GaussianFoundations GaussianFoundations.Cube GaussianFoundations.Cube.InfiniteSiteLimit Maass.First NumberField IsDedekindDomain Filter Topology Lin.Sub

variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] {letters : Letters ι} {D B : ℝ} {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)]
  {T : I → Finset Site} {S : I → Finset (HeightOneSpectrum (𝓞 K))} (W : ∀ i, Stage (T i) (S i) letters D B)
  (hT : ∀ J, ∀ᶠ i in 𝒰, J ⊆ T i) (hS : Tendsto S 𝒰 atTop)

omit [Unbounded (𝒰 : Filter I)] in
include hT hS in
theorem exists_kernels {L : Lin} [Ranked L] {Q : Families fun i => (W i).L} (Λ : UltraOn 𝒰 Q L) (P : AddMonoid.End L.M → (Spot K →₀ ℝ) → Prop)
    (h : ∀ (a : ∀ i, Cube.Adm (T i) (S i)) E₀, (∀ᶠ i in 𝒰, First.Small (a i).1 E₀) →
      ∃ b, HasOperatorLimit Λ (fun i => (W i).op (a i)) b ∧ ∀ E, (∀ᶠ i in 𝒰, First.Small (a i).1 E) → P b E) :
    ∃ ρ : Kernels K (AddMonoid.End L.M), ∀ {J k}, Good J k →
      (∃ a : ∀ i, Cube.Adm (T i) (S i), HasOperatorLimit Λ (fun i => (W i).op (a i)) (ρ.act k)) ∧ ∀ E, First.Small (fun n => .of (k n)) E → P (ρ.act k) E := by
  have (k : Kernel K) : ∃ (a : ∀ i, Cube.Adm (T i) (S i)) (b : _), ∀ {J}, Good J k → (∀ᶠ i in 𝒰, ∀ᶠ n in hyperfilter ℕ, (a i).1 n = k.res (T i) n) ∧
      HasOperatorLimit Λ (fun i => (W i).op (a i)) b ∧ ∀ E, First.Small (fun n => .of (k n)) E → P b E := by
    by_cases! g : ∃ J, Good J k; swap; exact ⟨1, 1, fun h => (g _ h).elim⟩
    obtain ⟨J, g⟩ := g
    have ne i : Nonempty (Cube.Adm (T i) (S i)) := ⟨1⟩
    obtain ⟨a, e⟩ := (skolem (P := fun i (c : Cube.Adm (T i) (S i)) => ∀ᶠ n in hyperfilter ℕ, c.1 n = k.res (T i) n)).1
      ((hS.eventually g.eventually).mono fun i h => h (T i))
    have s E (h : First.Small (fun n => .of (k n)) E) : ∀ᶠ i in 𝒰, First.Small (a i).1 E := e.mono fun i e => (Among.of_eq e).small ((among_res k _).small h)
    obtain ⟨b, t, p⟩ := h a _ (s _ (exists_small g.adm).choose_spec)
    exact ⟨a, b, fun _ => ⟨e, t, fun E h => p E (s E h)⟩⟩
  choose a b e t p using this
  have one : Good (K := K) ∅ fun _ => .index 1 := .index (by simp)
  refine ⟨⟨b, (t _ one).eq_one ?_, fun x y h => (t _ x).mul (t _ y) .one ?_, fun x y => (t _ (x.add y)).add (t _ x) (t _ y) ?_,
    fun {J _ _} x y => (t _ (x.comp y)).mul (t _ x) (t _ y) ?_⟩, fun g => ⟨⟨_, t _ g⟩, p _ g⟩⟩
  · refine (e _ one).mono fun i e => ((W i).op_congr (e.mono fun n e => e.trans ?_)).trans (map_one _)
    ext u v; simp only [Kernel.res, Ker.res, Ker.index, Matrix.of_apply, Subring.coe_one, Pi.one_apply, Matrix.one_apply]; congr 1
    exact propext ⟨fun e => funext fun s => by simpa [Function.updateFinset] using congrFun e s, by rintro rfl; rfl⟩
  · filter_upwards [e _ x, e _ y] with i e f
    refine (W i).op_congr ?_; filter_upwards [e, f, h] with n e f h; simp [e, f, Kernel.res, h]
  · filter_upwards [e _ x, e _ y, e _ (x.add y)] with i e f g
    rw [← map_add]; refine (W i).op_congr ?_; filter_upwards [e, f, g] with n e f g
    rw [Subring.coe_add, Pi.add_apply, e, f, g]; rfl
  · filter_upwards [e _ x, e _ y, e _ (x.comp y), hT J] with i e f g l
    rw [← map_mul]; refine (W i).op_congr ?_; filter_upwards [e, f, g] with n e f g
    rw [Subring.coe_mul, Pi.mul_apply, e, f, g]; exact ((x.loc n).mono l).res_comp _

include W hT hS in
theorem firstFlag : FirstFlag K letters D := by
  obtain ⟨L, _, ⟨Λ⟩⟩ := UltraOn.exists 𝒰 (tame 𝒰 fun i => (W i).pre)
  have cpl := Λ.complete closed_tame
  have hp E : ∀ᶠ i in 𝒰, (W i).pre.degree E = (finsuppDivisors K).degree E := by
    obtain ⟨E, rfl⟩ := divisor.surjective E; exact (hS.eventually_ge_atTop _).mono fun i => (W i).degree E
  let dg := degrees Λ hp
  obtain ⟨ρ, tk⟩ := exists_kernels W hT hS Λ (fun b E => IsMorphism b (divisor E)) fun a E₀ h => by
    choose G gr d le using fun i => (W i).wide (a i)
    have le E (h : ∀ᶠ i in 𝒰, Small (a i).1 E) := h.mono fun i => le i E
    obtain ⟨B, hB⟩ := exists_lipschitz hp (Sum.elim (fun _ : Unit => 0) fun _ : Unit => divisor E₀)
    have t : tame 𝒰 (fun i => (W i).pre) G := Tame.of_le (C := |B| * 2) d <| (hB.and (le _ h)).mono fun i h => by
      have := h.1 _ ⊥ (d i) (by simp)
      rw [PreDegrees.vol_bot, dist_zero_right, dist_comm, dist_of_le bot_le, rk_bot, sub_zero] at this
      exact h.2.trans <| (le_abs_self _).trans <| this.trans <| mul_le_mul (le_abs_self B) (by simpa using rk_le_card (G i)) (rk_nonneg _) (abs_nonneg _)
    obtain ⟨b, hb⟩ := InfiniteSiteLimit.exists_graph (Λ := Λ) t gr
    refine ⟨b, ⟨G, t, gr, hb⟩, fun E h => ?_⟩
    have := HtLe.of_tendsto (Λ := Λ) t (le E h) (tendsto_volume Λ hp _ t)
    exact ⟨_, hb, ⟨_, this⟩, sub_nonneg.2 this.le⟩
  have q t : tame 𝒰 (fun i => (W i).pre) fun i => (W i).y t := Tame.of_le (fun i => ((W i).neutral t).1) (.of_forall fun i => ((W i).neutral t).2)
  obtain ⟨y, lim, far⟩ := exists_isFar Λ q (fun i => (W i).top) (fun i => (W i).bot) (fun i => (W i).obeys) fun i => (W i).far
  have mor {J k E} (g : Good J k) (h : First.Small (fun n => .of (k n)) E) :
      IsMorphism (ρ.act k) (Finsupp.linearCombination ℝ (fun p => divisor (K := K) (.single p 1)) E) := by
    have e : Finsupp.linearCombination ℝ (fun p => divisor (.single p 1)) = (divisor (K := K)).toLinearMap :=
      Finsupp.lhom_ext' fun p => LinearMap.ext_ring (by simp)
    exact (congrArg (IsMorphism (ρ.act k)) (DFunLike.congr_fun e E)).mpr ((tk g).2 E h)
  refine ⟨L, _, cpl, dg, {
    toKernels := ρ, act_morphism := mor
    div p := divisor (.single p 1)
    div_nonneg p := (Finsupp.single_nonneg.2 zero_le_one : 0 ≤ Finsupp.single p (1 : ℝ))
    divisorDegree_div p := (degree_divisor _).trans (by simp)
    div_inf {p p'} h := Subtype.ext <| funext fun r : Spot K => show min (Finsupp.single p (1 : ℝ) r) (Finsupp.single p' 1 r) = 0 by classical grind }, y, fun t => ?_, far⟩
  have zero t : HtLe Λ (Λ.lim fun i => (W i).y t) 0 := .of_tendsto (q t) (.of_forall fun i => ((W i).neutral t).2) tendsto_const_nhds
  have := (Degrees.closed (L := L) 0).mem_of_tendsto (lim t) (.of_forall fun t => ⟨⟨_, zero t⟩, (zero t).le⟩)
  refine ⟨this.1, this.2.antisymm (Degrees.ht_nonneg this.1), fun g => ?_⟩
  obtain ⟨a, h⟩ := (tk g).1
  exact keeps_limit Λ q h (lim t) fun i => (W i).keeps _

instance : HasViews := ⟨fun K ι _ _ _ _ _ T D spans pos vol => by
  classical
  obtain ⟨B, one, w⟩ := ((eventually_ge_atTop (1 : ℝ)).and (eventually_all.2 fun i => eventually_all.2 fun j =>
    show ∀ᶠ B : ℝ in atTop, ∃ l : ℕ, l ≤ B ∧ T.Word (.single i j 1) l from
      let ⟨l, w⟩ := spans i j; (eventually_ge_atTop _).mono fun _ h => ⟨l, h, w⟩)).exists
  let I := Finset Site × Finset (HeightOneSpectrum (𝓞 K))
  have h (i : I) : Nonempty (Stage i.1 i.2 T D (B + 1)) := by
    obtain ⟨G⟩ := vol _ _ (coeffs i.1 i.2) _ (covers i.2)
    exact (Given.fibre ⟨G, spans⟩ (covers i.2) one w).some.stage pos.le
  have : Unbounded (atTop ×ˢ atTop : Filter I) := ⟨_, tendsto_card_atTop_atTop.comp tendsto_fst⟩
  exact firstFlag (𝒰 := .of (atTop ×ˢ atTop : Filter I)) (T := Prod.fst) (S := Prod.snd) (fun i => (h i).some)
    (fun J => Ultrafilter.of_le _ (tendsto_fst.eventually_ge_atTop J)) (tendsto_snd.mono_left (Ultrafilter.of_le _))⟩

end Maass.HardSubspace₂.View
