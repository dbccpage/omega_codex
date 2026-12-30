import Gln.GaussianModel.MaassForms.AdicConstants.OneNumberField.FiniteStage
import Gln.GaussianModel.Foundations.Cube.Main

noncomputable section
namespace Maass.First
open GaussianFoundations GaussianFoundations.Cube GaussianFoundations.Cube.InfiniteSiteLimit NumberField IsDedekindDomain Filter Topology Lin.Sub Equiv

structure WideFirst (K : Type) [Field K] [NumberField K] (L : Lin) [Ranked L] [Degrees L] extends FirstWorld K L, Kernels K (AddMonoid.End L.M) where
  mat_eq : mat = toKernels.large
  index_eq (g) : index g = act fun _ => .index g
  act_morphism {I k D} : Good I k → Small (fun n => .of (k n)) D → IsMorphism (act k) (Finsupp.linearCombination ℝ div D)
  commuteGateAct {I k} (γ) : Good I k → Commute (gate γ) (act k)
  act_q {I k} : Good I k → ∀ ξ t, ∀ x ∈ q ξ t, (fun i => act k (x i)) ∈ q ξ t

variable {K : Type} [Field K] [NumberField K] {C D : ℝ} {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)]
  {T : I → Finset Site} {S : I → Finset (HeightOneSpectrum (𝓞 K))} (W : ∀ i, WideStage (T i) (S i) C D) (hD : 0 < D)
  (hT : ∀ J, ∀ᶠ i in 𝒰, J ⊆ T i) (hS : Tendsto S 𝒰 atTop)

omit [Unbounded (𝒰 : Filter I)] in
include hT hS in
theorem exists_kernels {L : Lin} [Ranked L] {Q : Families fun i => (W i).F.L} (Λ : UltraOn 𝒰 Q L) (P : AddMonoid.End L.M → (Spot K →₀ ℝ) → Prop)
    (h : ∀ (a : ∀ i, Cube.Adm (T i) (S i)) E₀, (∀ᶠ i in 𝒰, Small (a i).1 E₀) →
      ∃ b, HasOperatorLimit Λ (fun i => (W i).op 1 (a i)) b ∧ ∀ E, (∀ᶠ i in 𝒰, Small (a i).1 E) → P b E) :
    ∃ ρ : Kernels K (AddMonoid.End L.M), ∀ {J k}, Good J k →
      (∃ a : ∀ i, Cube.Adm (T i) (S i), HasOperatorLimit Λ (fun i => (W i).op 1 (a i)) (ρ.act k)) ∧ ∀ E, Small (fun n => .of (k n)) E → P (ρ.act k) E := by
  have (k : Kernel K) : ∃ (a : ∀ i, Cube.Adm (T i) (S i)) (b : _), ∀ {J}, Good J k → (∀ᶠ i in 𝒰, ∀ᶠ n in hyperfilter ℕ, (a i).1 n = k.res (T i) n) ∧
      HasOperatorLimit Λ (fun i => (W i).op 1 (a i)) b ∧ ∀ E, Small (fun n => .of (k n)) E → P b E := by
    by_cases! g : ∃ J, Good J k; swap; exact ⟨1, 1, fun h => (g _ h).elim⟩
    obtain ⟨J, g⟩ := g
    have ne i : Nonempty (Cube.Adm (T i) (S i)) := ⟨1⟩
    obtain ⟨a, e⟩ := (skolem (P := fun i (c : Cube.Adm (T i) (S i)) => ∀ᶠ n in hyperfilter ℕ, c.1 n = k.res (T i) n)).1
      ((hS.eventually g.eventually).mono fun i h => h (T i))
    have s E (h : Small (fun n => .of (k n)) E) : ∀ᶠ i in 𝒰, Small (a i).1 E := e.mono fun i e => (Among.of_eq e).small ((among_res k _).small h)
    obtain ⟨b, t, p⟩ := h a _ (s _ (exists_small g.adm).choose_spec)
    exact ⟨a, b, fun _ => ⟨e, t, fun E h => p E (s E h)⟩⟩
  choose a b e t p using this
  have one : Good (K := K) ∅ fun _ => .index 1 := .index (by simp)
  refine ⟨⟨b, (t _ one).eq_one ?_, fun x y h => (t _ x).mul (t _ y) .one ?_, fun x y => (t _ (x.add y)).add (t _ x) (t _ y) ?_,
    fun {J _ _} x y => (t _ (x.comp y)).mul (t _ x) (t _ y) ?_⟩, fun g => ⟨⟨_, t _ g⟩, p _ g⟩⟩
  · refine (e _ one).mono fun i e => ((W i).op_congr (e.mono fun n e => e.trans ?_)).trans (W i).op_one
    ext u v; simp only [Kernel.res, Ker.res, Ker.index, Matrix.of_apply, Subring.coe_one, Pi.one_apply, Matrix.one_apply]; congr 1
    exact propext ⟨fun e => funext fun s => by simpa [Function.updateFinset] using congrFun e s, by rintro rfl; rfl⟩
  · filter_upwards [e _ x, e _ y] with i e f
    refine (W i).op_congr ?_; filter_upwards [e, f, h] with n e f h; simp [e, f, Kernel.res, h]
  · filter_upwards [e _ x, e _ y, e _ (x.add y)] with i e f g
    rw [WideStage.op_add]; refine (W i).op_congr ?_; filter_upwards [e, f, g] with n e f g
    rw [Subring.coe_add, Pi.add_apply, e, f, g]; rfl
  · filter_upwards [e _ x, e _ y, e _ (x.comp y), hT J] with i e f g l
    rw [WideStage.op_mul, mul_one]; refine (W i).op_congr ?_; filter_upwards [e, f, g] with n e f g
    rw [Subring.coe_mul, Pi.mul_apply, e, f, g]; exact ((x.loc n).mono l).res_comp _

set_option maxHeartbeats 800000 in
include W hD hT hS in
theorem exists_limit : ∃ (L : Lin) (_ : Ranked L) (_ : Complete L) (_ : Degrees L), Nonempty (WideFirst K L) := by
  obtain ⟨L, _, ⟨Λ⟩⟩ := UltraOn.exists 𝒰 (tame 𝒰 fun i => (W i).pre)
  have cpl := Λ.complete closed_tame
  have hp E : ∀ᶠ i in 𝒰, (W i).pre.degree E = (finsuppDivisors K).degree E := by
    obtain ⟨E, rfl⟩ := divisor.surjective E; exact (hS.eventually_ge_atTop _).mono fun i => (W i).degree E
  let dg := degrees Λ hp
  obtain ⟨Q, Λ', ext⟩ := exists_extend Λ
  have (g : ∀ i, Perm (T i → Bool)) (a : ∀ i, Cube.Adm (T i) (S i)) (E₀) (h : ∀ᶠ i in 𝒰, Small (a i).1 E₀) :
      ∃ b, HasOperatorLimit Λ' (fun i => (W i).op (g i) (a i)) b ∧ ∀ E, (∀ᶠ i in 𝒰, Small (a i).1 E) → IsMorphism b (divisor E) := by
    choose G gr d le using fun i => (W i).wide (g i) (a i)
    have le E (h : ∀ᶠ i in 𝒰, Small (a i).1 E) := h.mono fun i => le i E
    obtain ⟨B, hB⟩ := exists_lipschitz hp (Sum.elim (fun _ : Unit => 0) fun _ : Unit => divisor E₀)
    have t : tame 𝒰 (fun i => (W i).pre) G := Tame.of_le (C := |B| * 2) d <| (hB.and (le _ h)).mono fun i h => by
      have := h.1 _ ⊥ (d i) (by simp)
      rw [PreDegrees.vol_bot, dist_zero_right, dist_comm, dist_of_le bot_le, rk_bot, sub_zero] at this
      exact h.2.trans <| (le_abs_self _).trans <| this.trans <| mul_le_mul (le_abs_self B) (by simpa using rk_le_card (G i)) (rk_nonneg _) (abs_nonneg _)
    obtain ⟨b, hb⟩ := InfiniteSiteLimit.exists_graph (Λ := Λ) t gr
    obtain ⟨q, e⟩ := ext (X := G) t (by simp)
    refine ⟨b, ⟨G, q, gr, e ▸ hb⟩, fun E h => ?_⟩
    have := HtLe.of_tendsto (Λ := Λ) t (le E h) (tendsto_volume Λ hp _ t)
    exact ⟨_, hb, ⟨_, this⟩, sub_nonneg.2 this.le⟩
  have op_q i g a (y z : GaussianFoundations.Flag ((W i).F.L.Sub Unit)) (h : ∀ t, ∀ x ∈ y t, (MonoidAlgebra.single g a : Op (Cube.Adm (T i) (S i)) (T i)) • x ∈ z t) :
      ∀ t, ∀ x ∈ y t, (fun k => (W i).op g a (x k)) ∈ z t := h
  obtain ⟨ρ, tk⟩ := exists_kernels W hT hS Λ' (fun b E => IsMorphism b (divisor E)) (this fun _ => 1)
  have size1 : ∀ᶠ i in 𝒰, Small (1 : Cube.Adm (T i) (S i)).1 0 := .of_forall fun i =>
    (Subtype.ext (funext fun _ => moveIndex_id) : index (S i) (id : T i → T i) = 1) ▸ .of_found (sizeLe_moveIndex _)
  choose gate tg mg using fun γ => this (fun i => restrictGate (T i) γ) (fun _ => 1) 0 size1
  have neutral (ξ : Site →₀ ℝ) t : Q (fun i => (W i).F.q (fun x => ξ x) t) ∧ HtLe Λ (Λ'.lim fun i => (W i).F.q (fun x => ξ x) t) 0 := by
    obtain ⟨Z, m, d⟩ := exists_near (𝒰 := 𝒰) fun i => (W i).neutral (fun x => ξ x) t
    have l : ∀ᶠ i in 𝒰, _ := .of_forall fun i => (m i).2
    have t := Tame.of_le (fun i => (m i).1) l
    exact ⟨(ext t d).1, subset_closure ⟨Z, t, (ext t d).2.symm, l⟩⟩
  obtain ⟨q, lim, pair, four⟩ := exists_flags Λ' (fun (ξ : Site →₀ ℝ) i => (W i).F.q fun x => ξ x) (fun ξ t => (neutral ξ t).1)
    (tails_le (fun i => (W i).toStage) hD hT)
  have maps {a b} (h : HasOperatorLimit Λ' a b) {ξ η : Site →₀ ℝ}
      (m : ∀ᶠ i in 𝒰, ∀ t, ∀ x ∈ (W i).F.q (fun x => ξ x) t, (fun k => a i (x k)) ∈ (W i).F.q (fun x => η x) t) t :=
    h.isClosed.mem_of_tendsto ((lim ξ t).prodMk_nhds (lim η t)) (.of_forall fun t => h.maps (neutral ξ t).1 (neutral η t).1 (m.mono fun _ m => m t))
  have mor {J k E} (g : Good J k) (h : Small (fun n => .of (k n)) E) :
      IsMorphism (ρ.act k) (Finsupp.linearCombination ℝ (fun p => divisor (K := K) (.single p 1)) E) := by
    have e : Finsupp.linearCombination ℝ (fun p => divisor (.single p 1)) = (divisor (K := K)).toLinearMap :=
      Finsupp.lhom_ext' fun p => LinearMap.ext_ring (by simp)
    exact (congrArg (IsMorphism (ρ.act k)) (DFunLike.congr_fun e E)).mpr ((tk g).2 E h)
  have comm {J k} γ (g : Good J k) : Commute (gate γ) (ρ.act k) := let ⟨_, t⟩ := (tk g).1; (tg _).square t t (tg _) (by simp [WideStage.op_mul])
  have keep {J k} (g : Good J k) ξ t : ∀ x ∈ q ξ t, (fun i => ρ.act k (x i)) ∈ q ξ t :=
    maps (tk g).1.choose_spec (.of_forall fun i => op_q i _ _ _ _ ((W i).F.gate_smul_mem hD (I := ∅) ⟨by simp, by simp⟩ _ (by simp))) t
  have ne : Nonempty (∀ i, Cube.Adm (T i) (S i)) := ⟨1⟩
  have site s (a : Large K) := Good.kernel (.site .factorial s) (.of_found a.2)
  refine ⟨L, _, cpl, dg, ⟨{
    toKernels := ρ, mat := ρ.large, mat_eq := rfl, index_eq _ := rfl, act_morphism := mor, commuteGateAct := comm, act_q := keep, gate, q
    index g := ρ.act fun _ => .index g
    div p := divisor (.single p 1)
    div_nonneg p := (Finsupp.single_nonneg.2 zero_le_one : 0 ≤ Finsupp.single p (1 : ℝ))
    divisorDegree_div p := (degree_divisor _).trans (by simp)
    div_inf {p p'} h := Subtype.ext <| funext fun r : Spot K => show min (Finsupp.single p (1 : ℝ) r) (Finsupp.single p' 1 r) = 0 by classical grind
    mat_congr x a b h := ρ.act_congr (site x a) (site x b) (Nat.hyperfilter_le_atTop (h.mono fun n e => by ext; simp only [Chart.kernel, e]))
    mat_morphism x a E h := mor (site x a) ((among_kernel _ _).small (.of_found h))
    mat_mat a b h := ρ.comm (site _ a) (site _ b) (by simpa)
    index_one := ρ.act_one
    index_mul h h' := by simp only [Ker.index_mul]; exact ρ.act_comp (.index h) (.index h')
    index_morphism h := by simpa only [LinearMap.map_zero] using mor (.index h) (small_index _)
    index_mat x a h := ρ.index_large h x a
    gate_one := (tg _).eq_one (.of_forall fun i => ?_)
    gate_mul {J γ δ} h h' := (tg _).mul (tg _) (tg _) ((hT J).mono fun i l => ?_)
    isMorphismGate _ := map_zero (divisor (K := K)) ▸ mg _ 0 size1
    commuteGateMatrix x a _ := comm _ (site x a)
    commuteGateIndex _ h := comm _ (.index h)
    neutral_q ξ t := ?_
    pair_q := ⟨4 * D, by positivity, fun ξ η => tendsto_nhds_unique_of_eventuallyEq (pair ξ η) tendsto_const_nhds
      ((hT ξ.support).mono fun i l => ((W i).F.pair_q hD ..).trans ?_)⟩
    integrable_q _ := four _
    mat_q x a := keep (site x a)
    index_q ξ t h := keep (.index h) ξ t
    gate_q {J _ _} t h e := maps (tg _) ((hT J).mono fun i l => op_q i _ _ _ _ ((W i).F.gate_smul_mem hD (isGate_restrictGate h l) _ fun a m b => e a m b)) t
    move_q {J σ γ ξ η} t h e e' := maps (tg _) ((hT J).mono fun i l => op_q i _ _ _ _ ?_) t }⟩⟩
  · rw [← WideStage.op_one]; congr 1
    exact Equiv.ext ((res_surjective _).forall.2 (restrictGate_apply (I := ∅) ⟨by simp, by simp⟩ (by simp)))
  · have g : IsGate ↑J (γ * δ) := ⟨fun x b m => (h.writes _ b m).trans (h'.writes x b m), fun x y e => h.reads _ _ (h'.reads x y e)⟩
    rw [WideStage.op_mul, mul_one]; congr 1
    exact Equiv.ext ((res_surjective _).forall.2 (by simp [restrictGate_apply g l, restrictGate_apply h l, restrictGate_apply h' l]))
  · have := (Degrees.closed (L := L) 0).mem_of_tendsto (lim ξ t) (.of_forall fun t => ⟨⟨_, (neutral ξ t).2⟩, (neutral ξ t).2.le⟩)
    exact ⟨this.1, this.2.antisymm (Degrees.ht_nonneg this.1)⟩
  · rw [ξ.sum_of_support_subset l _ (by simp), ← Finset.sum_coe_sort (T i)]
  · have g : IsGate ↑J γ := ⟨by simp +contextual [e, h], fun x y k b m => by simpa [e, resPerm_apply h le_rfl] using k _ (resPerm J σ ⟨b, m⟩).2⟩
    convert (W i).F.move_q hD (g := restrictGate _ γ) (σ := resPerm _ σ) ((res_surjective _).forall.2 fun x => by
      ext; simp [restrictGate_apply g l, e, resPerm_apply h l]) fun x => ξ x
    simp [e', resPerm_apply h l]

variable (K) in
theorem exists_first (seed : Seed.Claim) : ∃ (L : Lin) (_ : Ranked L) (_ : Complete L) (_ : Degrees L), Nonempty (WideFirst K L) := by
  classical
  obtain ⟨C, D, hD, h⟩ := hasVolumes (Cost.nonempty_complexityMeasureFamily K seed).some (hyperfilter ℕ) Nat.factorial
  have h (T : Finset Site) (S : Finset (HeightOneSpectrum (𝓞 K))) (l : ∃ l : ℕ, T.card = 4 ^ l) : Nonempty (WideStage T S C D) := by
    obtain ⟨G⟩ := h _ (coeffs T S) T _ (places S) rfl rfl (covers S) (by simpa using l)
    exact nonempty_wideStage (G.fibre (covers S) hD).some hD
  choose T l e using fun J : Finset Site => Infinite.exists_superset_card_eq J (4 ^ J.card) (Nat.lt_pow_self (by simp)).le
  let I := Finset Site × Finset (HeightOneSpectrum (𝓞 K))
  have : Unbounded (atTop ×ˢ atTop : Filter I) := ⟨_, tendsto_card_atTop_atTop.comp tendsto_fst⟩
  exact exists_limit (𝒰 := .of (atTop ×ˢ atTop : Filter I)) (T := fun i => T i.1) (S := Prod.snd) (fun i => (h _ _ ⟨_, e _⟩).some) hD
    (fun J => Ultrafilter.of_le _ ((tendsto_fst.eventually_ge_atTop J).mono fun i m => m.trans (l _))) (tendsto_snd.mono_left (Ultrafilter.of_le _))

end Maass.First
