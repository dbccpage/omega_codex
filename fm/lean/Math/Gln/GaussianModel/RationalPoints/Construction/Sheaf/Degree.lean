import Gln.GaussianModel.RationalPoints.Construction.Sheaf.AbelTheorem

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Rules Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι κ : Type} [Finite ι] [Finite κ] {c : Curve L Z}
  [c.Spectral] [c.spectrum.Growth] {V V' : Vars c} {F : Axis c} {D D' : Axis c → Z → ℝ} {x v : Axis c → c.spectrum.N} {X Y Y' : L.Sub ι} {S : Set Site} {η : ℝ}

theorem Vars.slopesLe_K (F : Axis c) {ψ} (s : Smooth ψ) : SlopesLe 0 ⊥ (F.K ψ) (-comass ψ) :=
  (slopesLe_iff (isSubbundlePair_bot (F.bundle_kernel s))).2 (by simpa using (F.h0_K_comass (ι := Unit) s.isOpen).le)

namespace Vars

theorem finite_of_bundle (h : V.SubsheafClass Y) (b : Bdl (V.ev (V.lift x) Y)) : V.Fin x Y := ⟨h, moving_of_subsheaf h, b⟩
theorem fin_of_coef (h : V.Coef Y) : V.Fin x Y := finite_of_bundle (sh_of_coef h) (by rw [ev_rat (rat_of_coef h)]; exact c.finiteHeight_of_const h.1)

theorem fin_Γ (m : F ∈ V.axes) (r : V.Rat Y) : V.Fin x (F.Γ Y ⊓ (F.T (V.w F)).pow ι) :=
  finite_of_bundle (sh_Γ m r) (by have := F.bundle_kernel ((V.lifts x).fits.smooth m); rw [(V.lifts x).fits.ev_Γ m r]; in_class)

theorem fin_T (m : F ∈ V.axes) : V.Fin x (F.T (V.w F)) := by simpa using fin_Γ (ι := Unit) (x := x) m (Class.top _)
theorem finite_ambient : V.Fin x V.amb := Class.finsetInf _ fun _ => fin_T

theorem exists_fin_near (h : V.SubsheafClass X) (p : 0 < η) : ∃ Y, (∀ x, V.Fin x Y) ∧ dist Y X < η := by
  simpa only [Class.iInf_apply, dist_comm] using Class.closure_iff.1 (sh_le (⨅ x, V.Fin x).closed_closure
    (fun b => Class.le_closure _ (Class.iInf_apply.2 fun _ => fin_of_coef b)) (fun m r => Class.le_closure _ (Class.iInf_apply.2 fun _ => fin_Γ m r)) h) η p

instance {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k] : (V.Fin x).HasScalars k := ⟨fun a => fin_of_coef (V.Coef.scalar a)⟩

theorem lift_congr (h : ∀ F ∈ V.axes, x F = v F) : V.lift x = V.lift v := congrArg Classical.epsilon <| funext fun _ => propext
  ⟨fun d => ⟨d.1, fun m => (d.2 m).trans (h _ m), d.3⟩, fun d => ⟨d.1, fun m => (d.2 m).trans (h _ m).symm, d.3⟩⟩

theorem Fits.ev_shift (f : V.Fits D) (h : V.SubsheafClass Y) (z : Z) : V.ev (fun F => Z.shift z (D F)) Y = c.tr z (V.ev D Y) := by
  rw [f.shift_ev (moving_of_subsheaf h), c.tr_const (const_of_sh h)]

theorem Fits.alg_ev (f : V.Fits D) (h : V.Mov Y) : c.Alg (V.ev D Y) := alg_of_moving (f.moving_eval h)
theorem ν_shift (z : Z) : V.ν (fun F => Z.shift z (D F)) = Z.exp z * V.ν D := by simp [ν, Finset.mul_sum, comass_shift]

theorem ht_shift (h : V.Fin x Y) (z : Z) : Bdl (c.tr z (V.ev (V.lift x) Y)) ∧ ht (c.tr z (V.ev (V.lift x) Y)) = Z.exp z * ht (V.ev (V.lift x) Y) := by
  have := (V.lifts x).fits.alg_ev (moving_of_finite h); have := bundle_eval_of_finite h
  apply c.bundle_translate_and_height <;> assumption

theorem fin_shift (l : Y ≤ V.amb.pow ι) (z : Z) : V.Fin (fun F => (x F).shift z) Y ↔ V.Fin x Y := by
  have k {x} (z : Z) (h : V.Fin x Y) : V.Fin (fun F => (x F).shift z) Y := by
    rw [((V.lifts x).shift z).fin_iff h.1 l, (V.lifts x).fits.ev_shift h.1]
    exact (ht_shift h z).1
  exact ⟨fun h => by simpa [Zeros.Spectrum.N.shift_shift] using k z⁻¹ h, k z⟩

theorem deg_shift (h : V.Fin x Y) (l : Y ≤ V.amb.pow ι) (z : Z) : V.deg (fun F => (x F).shift z) Y = Z.exp z * V.deg x Y := by
  have e : ht (c.tr z _) = _ := (ht_shift h z).2
  rw [((V.lifts x).shift z).deg_eq ((fin_shift l z).2 h) l, (V.lifts x).fits.ev_shift h.1, e, ν_shift, deg]; ring

theorem h0_shift (h : V.IsFiniteDegreeSubquotient x Y' Y) (z : Z) (a : ℝ) : V.h0 (fun F => (x F).shift z) Y' Y (Z.exp z * a) = Z.exp z * V.h0 x Y' Y a := by
  have f := (V.lifts x).fits
  rw [((V.lifts x).shift z).h0_eq ⟨(fin_shift (h.3.trans h.4) z).2 h.1, (fin_shift h.4 z).2 h.2, h.3, h.4⟩, f.ev_shift h.1.1, f.ev_shift h.2.1, ν_shift, ← mul_add,
    c.h0_translate_of_subquotient (f.alg_ev h.1.2.1) (f.alg_ev h.2.2.1) (subquotient_eval_lift h), h0]

theorem fin_zero (h : V.SubsheafClass Y) (l : Y ≤ V.amb.pow ι) : V.Fin 0 Y ∧ V.deg 0 Y = 0 := by
  have d : V.Lifts 0 0 := ⟨by simp, by simp, V.fits_zero.lt⟩
  have n := c.C.neutral (const_of_sh h)
  have f : V.Fin 0 Y := by rw [d.fin_iff h l, ev_zero (moving_of_subsheaf h)]; exact n.1
  exact ⟨f, by simp [d.deg_eq f l, ev_zero (moving_of_subsheaf h), n.2, ν]⟩

@[simp] theorem deg_bot : V.deg x (⊥ : L.Sub ι) = 0 := by simp [deg]

theorem h0_sub_h1 (h' : V.SubsheafClass Y') (h : V.SubsheafClass Y) (a : ℝ) : V.h0 x Y' Y a - V.h1 x Y' Y a = V.deg x Y - V.deg x Y' + a * (rk Y - rk Y') := by
  rw [h0, h1, GaussianFoundations.h0_sub_h1, PartialRankEmbedding.rk_eq _ (moving_of_subsheaf h), PartialRankEmbedding.rk_eq _ (moving_of_subsheaf h'), deg, deg]; ring

theorem le_h0 (h : V.IsFiniteDegreeSubquotient x Y' Y) (k : V.Fin x X) (l : Y' ≤ X) (l' : X ≤ Y) (a : ℝ) : V.deg x X - V.deg x Y' + a * (rk X - rk Y') ≤ V.h0 x Y' Y a := by
  refine le_of_eq_of_le ?_ (GaussianFoundations.le_h0 (subquotient_eval_lift h) (bundle_eval_of_finite k) (PHom.mono _ h.1.2.1 k.2.1 l) (PHom.mono _ k.2.1 h.2.2.1 l') _)
  rw [PartialRankEmbedding.rk_eq _ k.2.1, PartialRankEmbedding.rk_eq _ h.1.2.1, deg, deg]; ring

theorem deg_prod {X : L.Sub κ} (h : V.Fin x Y) (k : V.Fin x X) : V.deg x (Y.prod X) = V.deg x Y + V.deg x X := by
  simp only [deg, rk_prod, PHom.map_prod _ (moving_of_finite h) (moving_of_finite k), Degrees.ht_prod (bundle_eval_of_finite h) (bundle_eval_of_finite k)]; ring

theorem deg_pi {κ : Type} [Fintype κ] {Y : κ → L.Sub ι} (h : ∀ j, V.Fin x (Y j)) : V.deg x (pi Y) = ∑ j, V.deg x (Y j) := by
  simp only [deg, rk_pi, PHom.map_pi _ (moving_of_finite <| h ·), ht_pi (bundle_eval_of_finite <| h ·), Finset.sum_sub_distrib, Finset.mul_sum]

theorem Fits.bundle_and_slopesLe_eval_ambient (f : V.Fits D) : Bdl (V.ev D V.amb) ∧ SlopesLe 0 ⊥ (V.ev D V.amb) (-V.ν D) := by
  rw [f.eval_ambient, ν]
  refine V.axes.induction_on' (motive := fun s => Bdl (s.inf fun F => F.K (D F) ⊓ F.T (V.w F + mass (D F))) ∧
    SlopesLe 0 ⊥ (s.inf fun F => F.K (D F) ⊓ F.T (V.w F + mass (D F))) (-∑ F ∈ s, comass (D F))) (by simpa using slopesLe_bot _) fun F s m sub n ih => ?_
  have b := F.bundle_kernel_inf_truncation (f.smooth m) (V.w F + mass (D F))
  rw [Finset.inf_insert, Finset.sum_insert n, neg_add]
  refine ⟨Bdl.inf b ih.1, (adds_sub_sub b ih.1 (On.indep_compl (S := F.sites) (by in_class) (Class.finsetInf _ fun G k => ?_))).le
    (fun X x a l => slopesLe_K F (f.smooth m) X x a (l.trans inf_le_left)) ih.2⟩
  have := V.disjoint (sub k) m (ne_of_mem_of_not_mem k n); in_class

theorem deg_nonpos (h : V.Fin x Y) (l : Y ≤ V.amb.pow ι) : V.deg x Y ≤ 0 := by
  obtain ⟨b, s⟩ := (V.lifts x).fits.bundle_and_slopesLe_eval_ambient
  have := slopesLe_zero.1 ((alike_pow ι (isSubbundlePair_bot b)).le s) _ (bundle_eval_of_finite h) (by simp)
    ((PHom.mono _ (moving_of_finite h) (Class.pow _ V.moving_ambient) l).trans_eq (PHom.map_pow _ V.moving_ambient))
  simpa [deg, PartialRankEmbedding.rk_eq _ (moving_of_finite h)] using this

theorem fin_of_tendsto {β : Type*} {l : Filter β} [l.NeBot] {X : β → L.Sub ι} {a : ℝ} (s : Tendsto X l (𝓝 Y))
    (h : ∀ᶠ i in l, V.Fin x (X i) ∧ a ≤ V.deg x (X i)) : V.Fin x Y ∧ a ≤ V.deg x Y := by
  have y := V.closed_sh.of_tendsto s (h.mono fun _ h => h.1.1)
  have := bdl_and_height_le_of_tendsto (((V.ev (V.lift x)).tendsto_iff (h.mono fun _ h => moving_of_finite h.1) (moving_of_subsheaf y)).2 s)
    ((((continuous_rk.tendsto _).comp s).const_mul (V.ν (V.lift x))).sub_const a) (h.mono fun _ h => ⟨bundle_eval_of_finite h.1, le_sub_comm.1 h.2⟩).frequently
  exact ⟨finite_of_bundle y this.1, le_sub_comm.1 this.2⟩

theorem isClosed_deg (V : Vars c) (x) (a : ℝ) : IsClosed {Y : L.Sub ι | V.Fin x Y ∧ a ≤ V.deg x Y} :=
  IsSeqClosed.isClosed fun _ _ m t => fin_of_tendsto t (.of_forall m)

theorem le_deg_of_tendsto {β : Type*} {l : Filter β} [l.NeBot] {v : β → Axis c → c.spectrum.N} {X : β → L.Sub ι} {a : ℝ} (U : Submodule ℝ c.spectrum.N)
    [FiniteDimensional ℝ U] (u : ∀ i, ∀ F ∈ V.axes, v i F ∈ U) (t : ∀ F ∈ V.axes, Tendsto (v · F) l (𝓝 (x F))) (s : Tendsto X l (𝓝 Y))
    (h : ∀ᶠ i in l, V.Fin (v i) (X i) ∧ X i ≤ V.amb.pow ι ∧ a ≤ V.deg (v i) (X i)) : V.Fin x Y ∧ a ≤ V.deg x Y := by
  obtain ⟨ε, (p : 0 < ε), room⟩ : ∃ ε ∈ Set.Ioi (0 : ℝ), ∀ F ∈ V.axes, V.w F + ε * ‖x F‖ < F.width :=
    (eventually_mem_nhdsWithin.and (f := 𝓝[>] (0 : ℝ)) <| V.axes.eventually_all.2 fun F m =>
      nhdsWithin_le_nhds (ContinuousAt.eventually_lt (f := fun ε => V.w F + ε * ‖x F‖) (by fun_prop) continuousAt_const (by simpa using V.lt m))).exists
  obtain ⟨E, e, small⟩ := Zeros.Spectrum.exists_lifts_high U 0 p
  have lifts {x : Axis c → c.spectrum.N} (u : ∀ F ∈ V.axes, x F ∈ U) (r : ∀ F ∈ V.axes, V.w F + ε * ‖x F‖ < F.width) : V.Lifts x fun F => E (x F) :=
    ⟨fun _ => e.divisor _, fun m => e.classOf (u _ m), fun {F} m => by linarith [r F m, (small (x F)).1]⟩
  have d := lifts (fun F m => U.closed_of_finiteDimensional.mem_of_tendsto (t F m) (.of_forall (u · F m))) room
  have d' := (V.axes.eventually_all.2 fun F m => (((t F m).norm.const_mul ε).const_add (V.w F)).eventually_lt_const (room F m)).mono fun i => lifts (u i)
  have y := V.closed_sh.of_tendsto s (h.mono fun _ h => h.1.1)
  have le := le_of_tendsto s (h.mono fun _ h => h.2.1)
  have ν : Tendsto (fun i => V.ν fun F => E (v i F)) l (𝓝 (V.ν fun F => E (x F))) := tendsto_finsetSum _ fun F m => ((e.converges _).comp (t F m)).tendsto_comass
  have lim := (d.fits.tendsto_ev (d'.mono fun _ => Lifts.fits) (fun F m => ((e.converges _).comp (t F m)).tendsto_dist₁) (moving_of_subsheaf y)).congr_dist
    (f₂ := fun i => V.ev (fun F => E (v i F)) (X i))
    ((tendsto_iff_dist_tendsto_zero.1 s).congr' (h.mono fun _ h => (dist_comm ..).trans (PartialRankEmbedding.dist_eq _ (moving_of_subsheaf y) (moving_of_finite h.1)).symm))
  have := bdl_and_height_le_of_tendsto lim ((ν.mul ((continuous_rk.tendsto _).comp s)).sub_const a)
    ((h.and d').mono fun _ ⟨h, d⟩ => ⟨(d.fin_iff h.1.1 h.2.1).1 h.1, le_sub_comm.1 (h.2.2.trans_eq (d.deg_eq h.1 h.2.1))⟩).frequently
  have f := (d.fin_iff y le).2 this.1
  exact ⟨f, d.deg_eq f le ▸ le_sub_comm.1 this.2⟩

theorem deg_super (h : V.Fin x X) (k : V.Fin x Y) : V.deg x X + V.deg x Y ≤ V.deg x (X ⊔ Y) + V.deg x (X ⊓ Y) := by
  simp only [deg, PHom.map_sup _ (moving_of_finite h) (moving_of_finite k), PHom.map_inf _ (moving_of_finite h) (moving_of_finite k)]
  linear_combination ht_sup_add_inf (bundle_eval_of_finite h) (bundle_eval_of_finite k) - V.ν (V.lift x) * rk_sup_add_inf X Y

theorem deg_fibre {f : L.Map ι κ} {X : L.Sub κ} (m : V.Coef f.graph) (h : V.Fin x Y) (k : V.Fin x X) :
    V.deg x Y + V.deg x X ≤ V.deg x (Y ⊓ f.preimage X) + V.deg x (f.image Y ⊔ X) := by
  have a := Lin.Map.ht_fibre (c.C.neutral m.1) (bundle_eval_of_finite h) (bundle_eval_of_finite k)
  have r : rk (Y ⊓ f.preimage X) + rk (f.image Y ⊔ X) = rk Y + rk X := by
    have := f.rk_exact (Y ⊓ f.preimage X)
    rw [f.image_inf_preimage, inf_assoc, inf_eq_right.2 (show f.ker ≤ f.preimage X from fun _ h => by simp_all)] at this
    linarith [f.rk_exact Y, rk_sup_add_inf (f.image Y) X]
  have g := moving_of_subsheaf (sh_of_coef m); have := moving_of_finite h; have := moving_of_finite k
  simp only [deg, Lin.Map.image, Lin.Map.preimage] at *
  rw [PHom.map_sup _ (Class.relImage _ g ‹_›) ‹_›, PHom.map_inf _ ‹_› (Class.relPreimage _ g ‹_›), PHom.map_relImage _ g ‹_›, PHom.map_relPreimage _ g ‹_›, ev_rat (rat_of_coef m)]
  linear_combination a - V.ν (V.lift x) * r

structure Agree (V V' : Vars c) (x v : Axis c → c.spectrum.N) (P : L.Sub ι → Prop) (f : L.Sub ι → L.Sub ι) : Prop where
  fin {Y : L.Sub ι} : P Y → (V'.Fin v (f Y) ↔ V.Fin x Y)
  deg {Y : L.Sub ι} : P Y → V.Fin x Y → V'.deg v (f Y) = V.deg x Y
  h0 {Y' Y : L.Sub ι} : P Y' → P Y → V.IsFiniteDegreeSubquotient x Y' Y → V'.h0 v (f Y') (f Y) = V.h0 x Y' Y
  h1 {Y' Y : L.Sub ι} : P Y' → P Y → V.IsFiniteDegreeSubquotient x Y' Y → V'.h1 v (f Y') (f Y) = V.h1 x Y' Y
  slopes {Y' Y : L.Sub ι} : P Y' → P Y → V.IsFiniteDegreeSubquotient x Y' Y → V'.slopes v (f Y') (f Y) = V.slopes x Y' Y

theorem agree_of {f : L.Sub ι → L.Sub ι} (d : V.Lifts x D) (d' : V'.Lifts v D') (ν : V'.ν D' = V.ν D)
    (sh : ∀ Y, V.SubsheafClass Y → Y ≤ V.amb.pow ι → V'.SubsheafClass (f Y) ∧ f Y ≤ V'.amb.pow ι ∧ rk (f Y) = rk Y ∧ (Bdl (V'.ev D' (f Y)) → Bdl (V.ev D Y)))
    (same : ∀ Y' Y, V.SubsheafClass Y' → V.SubsheafClass Y → GaussianFoundations.IsSubbundlePair (V.ev D Y') (V.ev D Y) → GaussianFoundations.IsSubbundlePair (V'.ev D' (f Y')) (V'.ev D' (f Y)) ∧
      GaussianFoundations.h0 (V'.ev D' (f Y')) (V'.ev D' (f Y)) = GaussianFoundations.h0 (V.ev D Y') (V.ev D Y)) : V.Agree V' x v (fun Y => V.SubsheafClass Y ∧ Y ≤ V.amb.pow ι) f := by
  have k {Y' Y} (h : V.IsFiniteDegreeSubquotient x Y' Y) : V'.IsFiniteDegreeSubquotient v (f Y') (f Y) ∧ V'.h0 v (f Y') (f Y) = V.h0 x Y' Y ∧ V'.h1 v (f Y') (f Y) = V.h1 x Y' Y ∧
      V'.slopes v (f Y') (f Y) = V.slopes x Y' Y := by
    obtain ⟨q, e⟩ := same _ _ h.1.1 h.2.1 (d.isFiniteDegreeSubquotient_eval h)
    obtain ⟨a, l, -⟩ := sh _ h.1.1 (h.3.trans h.4)
    obtain ⟨b, l', -⟩ := sh _ h.2.1 h.4
    replace q : V'.IsFiniteDegreeSubquotient v (f Y') (f Y) := ⟨(d'.fin_iff a l).2 q.1, (d'.fin_iff b l').2 q.2, (PartialRankEmbedding.le_iff _ (moving_of_subsheaf a) (moving_of_subsheaf b)).1 q.3, l'⟩
    replace e (a) : V'.h0 v (f Y') (f Y) a = V.h0 x Y' Y a := by rw [d.h0_eq h, d'.h0_eq q, ν, e]
    have s := map_slopes_eq (subquotient_eval_lift q) (subquotient_eval_lift h) e
    exact ⟨q, funext e, funext fun a => by rw [h1, h1, h1_eq_map (subquotient_eval_lift q), h1_eq_map (subquotient_eval_lift h), s], s⟩
  refine ⟨fun p => ?_, fun p h => ?_, fun _ _ h => (k h).2.1, fun _ _ h => (k h).2.2.1, fun _ _ h => (k h).2.2.2⟩
  all_goals obtain ⟨a, l, r, b⟩ := sh _ p.1 p.2
  · exact ⟨fun h => (d.fin_iff p.1 p.2).2 (b ((d'.fin_iff a l).1 h)), fun h => (k ⟨h, h, le_rfl, p.2⟩).1.1⟩
  · obtain ⟨-, e, e', -⟩ := k ⟨Class.bot _, h, bot_le, p.2⟩
    rw [show f ⊥ = ⊥ by simpa using (sh ⊥ (Class.bot _) bot_le).2.2.1] at e e'
    simpa [e, e', h0_sub_h1 (Class.bot _) p.1] using (h0_sub_h1 (x := v) (Class.bot _) a 0).symm

theorem agree_freeze (l : V' ≤ V) (z : ∀ F ∈ V.axes, F ∉ V'.axes → x F = 0) : V.Agree V' x x (fun Y => V.SubsheafClass Y ∧ Y ≤ V.amb.pow ι) id := by
  obtain ⟨D, d, e⟩ := V.exists_lifts_zero x
  have k {Y : L.Sub ι} (h : V.SubsheafClass Y) := d.fits.ev_freeze l (fun F m n => e F (z F m n)) (moving_of_subsheaf h)
  exact agree_of d (d.of_le l) (Finset.sum_subset (fun _ m => (l m).1) fun F m n => by simp [e F (z F m n)])
    (fun Y h a => ⟨subsheafClass_freeze l h, a.trans (pow_mono (ambient_anti l)), rfl, by simp [k h]⟩) fun _ _ a b => by simp [k a, k b]

theorem Copy.agree {g e} (k : V.Copy V' g e) (x) : V.Agree V' (x ∘ e) x (fun Y => V.SubsheafClass Y ∧ Y ≤ V.amb.pow ι) (perm g ·) := by
  have d := V'.lifts x
  have ev {Y : L.Sub ι} (h : V.SubsheafClass Y) := d.fits.ev_copy k (moving_of_subsheaf h)
  refine agree_of (D := V'.lift x ∘ e) ⟨(d.1 <| k.mem ·), (d.2 <| k.mem ·), (k.fits d.fits).lt⟩ d (k.ν _)
    (fun Y h a => ⟨k.sh_iff.2 h, by rwa [k.amb, ← Lax.map_pow, Emb.le_iff], by simp, by simp [ev h]⟩) fun _ _ a b q => ?_
  rw [ev a, ev b]
  exact ⟨⟨(subbundle_perm_iff g).2 q.1, (subbundle_perm_iff g).2 q.2, Lax.mono _ q.3⟩, funext (h0_perm g q)⟩

structure IsUnion (V V' W : Vars c) (S : Set Site) : Prop where
  left : V ≤ W
  right : V' ≤ W
  axes : W.axes = V.axes ∪ V'.axes
  sub : V.sites ⊆ S
  sub' : V'.sites ⊆ Sᶜ

theorem isUnion (h : Disjoint V.sites V'.sites) (s : V.sites ⊆ S) (s' : V'.sites ⊆ Sᶜ) : V.IsUnion V' (V.union V' h) S :=
  ⟨le_union_left h, le_union_right h, rfl, s, s'⟩

namespace IsUnion
variable {W : Vars c} {X X' : L.Sub κ} (u : V.IsUnion V' W S)
include u

theorem symm : V'.IsUnion V W Sᶜ := ⟨u.2, u.1, u.3.trans (Finset.union_comm ..), u.5, by simpa using u.4⟩
theorem amb : W.amb = V.amb ⊓ V'.amb := ambient_eq_inf_of_axes_union u.1 u.2 u.3

theorem on_new (o : On S Y) : On (W.sites \ V.sites)ᶜ Y := On.mono o <| by
  have : W.sites = V.sites ∪ V'.sites := by rw [sites, u.axes]; exact Finset.set_biUnion_union ..
  exact fun _ m n => u.sub' ((this ▸ n.1).resolve_left n.2) m

theorem sh (h : V.SubsheafClass Y) (o : On S Y) : W.SubsheafClass Y := sh_extend u.1 h (u.on_new o)
theorem ev (f : W.Fits D) (h : V.Mov Y) (o : On S Y) : W.ev D Y = V.ev D Y := f.ev_extend u.1 h (u.on_new o)

theorem ν_eq (D) : W.ν D = V.ν D + V'.ν D := by
  rw [ν, u.axes]
  exact Finset.sum_union (Finset.disjoint_left.2 fun F m n =>
    ne_of_disjoint (disjoint_compl_right.mono ((V.sites_subset m).trans u.sub) ((V'.sites_subset n).trans u.sub')) rfl)

theorem ev_tens (f : W.Fits D) (h : V.SubsheafClass Y) (k : V'.SubsheafClass X) (o : On S Y) (o' : On Sᶜ X) : W.ev D (Y.tens X) = (V.ev D Y).tens (V'.ev D X) := by
  rw [PHom.map_tens _ (moving_of_subsheaf (u.sh h o)) (moving_of_subsheaf (u.symm.sh k o')), u.ev f (moving_of_subsheaf h) o, u.symm.ev f (moving_of_subsheaf k) o']

theorem fin_tens (h : V.Fin x Y) (k : V'.Fin x X) (l : Y ≤ V.amb.pow ι) (l' : X ≤ V'.amb.pow κ) (o : On S Y) (o' : On Sᶜ X) :
    W.Fin x (Y.tens X) ∧ Y.tens X ≤ W.amb.pow _ ∧ W.deg x (Y.tens X) = rk X * V.deg x Y + rk Y * V'.deg x X := by
  have d := W.lifts x; have d₁ := d.of_le u.1; have d₂ := d.of_le u.2
  have a := (d₁.fin_iff h.1 l).1 h; have b := (d₂.fin_iff k.1 l').1 k
  have e := u.ev_tens d.fits h.1 k.1 o o'
  have le : Y.tens X ≤ W.amb.pow _ := (tens_mono l l').trans (by simp [tens, u.amb, pow_inf])
  have f := (d.fin_iff (Class.tens _ (u.sh h.1 o) (u.symm.sh k.1 o')) le).2 (e ▸ Bdl.tens a b)
  refine ⟨f, le, ?_⟩
  rw [d.deg_eq f le, d₁.deg_eq h l, d₂.deg_eq k l', e, ht_tens a b ⟨S, d₁.fits.on_ev h.2.1 u.sub o, d₂.fits.on_ev k.2.1 u.sub' o'⟩, u.ν_eq,
    rk_tens ⟨S, o, o'⟩, PartialRankEmbedding.rk_eq _ h.2.1, PartialRankEmbedding.rk_eq _ k.2.1]
  ring

theorem slopes_tens (h : V.IsFiniteDegreeSubquotient x Y' Y) (k : V'.IsFiniteDegreeSubquotient x X' X) (o₁ : On S Y') (o₂ : On S Y) (o₃ : On Sᶜ X') (o₄ : On Sᶜ X) :
    W.IsFiniteDegreeSubquotient x (Y'.tens X ⊔ Y.tens X') (Y.tens X) ∧ W.slopes x (Y'.tens X ⊔ Y.tens X') (Y.tens X) = (V.slopes x Y' Y).conv (V'.slopes x X' X) := by
  have d := W.lifts x; have d₁ := d.of_le u.1; have d₂ := d.of_le u.2
  have a := (u.fin_tens h.1 k.2 (h.3.trans h.4) k.4 o₁ o₄).1
  have b := (u.fin_tens h.2 k.1 h.4 (k.3.trans k.4) o₂ o₃).1
  have t := u.fin_tens h.2 k.2 h.4 k.4 o₂ o₄
  refine ⟨⟨Class.sup _ a b, t.1, sup_le (tens_mono h.3 le_rfl) (tens_mono le_rfl k.3), t.2.1⟩, ?_⟩
  rw [d₁.slopes_eq h, d₂.slopes_eq k, slopes, PHom.map_sup _ (moving_of_finite a) (moving_of_finite b), u.ev_tens d.fits h.1.1 k.2.1 o₁ o₄, u.ev_tens d.fits h.2.1 k.1.1 o₂ o₃,
    u.ev_tens d.fits h.2.1 k.2.1 o₂ o₄, u.ν_eq, (adds_tens (d₁.isFiniteDegreeSubquotient_eval h) (d₂.isFiniteDegreeSubquotient_eval k) ⟨S, Class.prod _ (d₁.fits.on_ev h.1.2.1 u.sub o₁) (d₁.fits.on_ev h.2.2.1 u.sub o₂),
      Class.prod _ (d₂.fits.on_ev k.1.2.1 u.sub' o₃) (d₂.fits.on_ev k.2.2.1 u.sub' o₄)⟩).slopes_eq, Measure.conv, Measure.conv,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext; simp; ring

end IsUnion
end Vars
end GaussianFoundations.Points.Construction
