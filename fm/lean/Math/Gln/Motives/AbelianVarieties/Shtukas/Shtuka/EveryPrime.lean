import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.EveryPrimeRank
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Frames
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.TraceForm
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Lemmas
import Gln.Motives.AbelianVarieties.Shtukas.Chart.BetaFlags
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AdicSize
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AlmostAllPlaces
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Shtuka.EveryPrime₂
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Real TensorProduct Chart

variable {W : HeightedPlaceSystem} {I : Index} {R O : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [Module.Finite R O]
  {V : I → GalRep R O} {tr : O →ₗ[R] R} {v : I → AlgebraicPrime} {n t t' : I → ℕ} {σ σ' : I → GalQ} {ω ω' : I → W.Place} {s Δ : I → ℝ}

theorem exists_scale {m : I → ℝ} (hm : I.HasSize m 0) (hs : ∀ i, 0 < s i) (hΔ : I.Negligible (Δ / s)) :
    ∃ s' : I → ℝ, (∀ i, 0 < s' i) ∧ I.HasSize (s' / s) 0 ∧ ∀ᶠ i in I.𝒰, Δ i ≤ 1 * (s' / m) i := by
  let c i := max 1 (m i * (Δ / s) i)
  have hc : I.HasSize c 0 := Index.Negligible.hasSize
    ((Index.HasSize.one (I := I)).sizeLE.max (Index.Negligible.mul hm.sizeLE hΔ)) (.of_forall fun _ => le_max_left _ _)
  refine ⟨c * s, fun i => mul_pos (lt_max_of_lt_left one_pos) (hs i),
    hc.congr (.of_forall fun i => (mul_div_cancel_right₀ _ (hs i).ne').symm), hm.pos.mono fun i h => ?_⟩
  rw [one_mul]
  refine (le_div_iff₀' h).2 ((div_le_iff₀ (hs i)).1 ?_)
  rw [mul_div_assoc]
  exact le_max_right _ _

theorem move_quot_self {X : Type} [AddCommGroup X] [Finite X] (e : X ≃+ X) {D : AddSubgroup X} (h : ∀ x ∈ D, e x ∈ D) :
    W.move e.toEquiv (W.quot D) = W.quot D := by
  rw [System.move_quot, AddSubgroup.eq_of_le_of_card_ge (K := D) (AddSubgroup.map_le_iff_le_comap.2 h)
    (AddSubgroup.card_map_of_injective (f := e.toAddMonoidHom) e.injective).ge]

section
variable {X X' X'' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] [∀ i, AddCommGroup (X' i)]
  [∀ i, AddCommGroup (X'' i)] {T : ∀ i, W.Flag (Res R O (n i)) → W.Flag (X i)}

omit [Module.Finite R O] in
theorem rk_eq_value (f : ∀ i, X i →+ X' i) {g : ∀ i, X i →+ X'' i} (e : ∀ i, X i ≃+ X i)
    (he : ∀ i y, T i (W.move (spin (V i) (n i) (σ i)⁻¹).toEquiv y) = W.move (e i).toEquiv (T i y))
    (hg : ∀ᶠ i in I.𝒰, ∀ x, g i x = 0 ↔ f i (e i x) = 0) (ω : I → W.Place) (Δ s : I → ℝ) :
    (W.fibre I ω Δ).rk (fun i => T i (Z W V s i (n i) (t i))) g = -value V t T (fun i => W.quot (f i).ker) σ ω Δ s := by
  rw [Fibre.rk, value, ← Fibre.pairing_move _ fun i => (e i).toEquiv]
  refine congrArg (-limUnder _ ·) (funext fun c => I.lim_congr (hg.mono fun i hg => ?_))
  have : (g i).ker.map (e i).toAddMonoidHom = (f i).ker := by
    ext x
    rw [AddSubgroup.mem_map_equiv]
    simp [hg]
  simp only [seen, he, System.move_quot, this]

theorem tame_quot [HeightAverageLaws] (h : I.Sample X) (D : ∀ i, AddSubgroup (X i)) : I.Tame fun i => W.quot (D i) := by
  obtain ⟨a, -, ha⟩ := Index.Moderate.exists_log_le h
  refine Index.tame_chart (S := fun _ => W.toSystem) (B := a) (.of_forall fun i => ?_) (ha.mono fun i ha => ?_)
  · exact (isReading_leftRel (D i)).isChart
  · refine ((W.size_quot_sq (D i)).trans_le (log_le_log ?_ ?_)).trans ha
    · exact_mod_cast Nat.pos_of_ne_zero (D i).index_ne_zero_of_finite
    · exact_mod_cast Nat.le_of_dvd Nat.card_pos (D i).index_dvd_card

end

variable [HeightAverageLaws] [StateTheory]

omit [StateTheory] in
theorem test_rank {X : I → Type} [∀ i, AddCommGroup (X i)] (f : ∀ i, Res R O (n i) →+ X i) (a : Anchored W V v σ ω)
    (hn : I.Modulus n) (le : t ≤ n) (inv : ∀ᶠ i in I.𝒰, ∀ x, f i x = 0 → f i (Res.map (n i) ((V i).conj (v i).frob) x) = 0) :
    Test (n := n) V v t (fun _ y => y) fun i => W.quot (f i).ker :=
  ⟨a.toGood, a.frob, hn, le, ⟨fun _ _ _ => le_rfl, fun _ _ h => h, fun _ _ _ _ _ _ => rfl, id⟩, fun _ => W.height_quot _,
    tame_quot (hn.sample_res R _) _, by
      filter_upwards [inv, a.frob] with i inv hF
      exact ⟨_, move_quot_self (spin (V i) (n i) (v i).frob) fun x h => by rw [spin_apply hF]; exact inv x h, fun _ => rfl⟩⟩

variable [W.HasScaling] [HasHorizon W]

omit [StateTheory] in
theorem Given.rank (g : Given W V tr) {X : I → Type} [∀ i, AddCommGroup (X i)] {f : ∀ i, Res R O (n i) →+ X i} {d : ℝ}
    (a : Anchored W V v σ ω) (a' : Anchored W V v σ' ω') (hn : I.Modulus n) (le : t ≤ n)
    (inv : ∀ᶠ i in I.𝒰, ∀ x, f i x = 0 → f i (Res.map (n i) ((V i).conj (v i).frob) x) = 0) :
    let rk (σ : I → GalQ) (ω : I → W.Place) (s : I → ℝ) := (W.fibre I ω 0).rk (fun i => Z W V s i (n i) (t i))
      fun i => (f i).comp (Res.map (n i) ((V i).conj (σ i)⁻¹))
    (∀ s : I → ℝ, (∀ i, 0 < s i) → d ≤ rk σ ω s) → (∀ s : I → ℝ, (∀ i, 0 < s i) → rk σ' ω' s ≤ d) →
    ∀ s : I → ℝ, (∀ i, 0 < s i) → rk σ' ω' s = d := by
  intro rk lo up s hs
  have e {σ ω} (a : Anchored W V v σ ω) (s) : rk σ ω s = _ :=
    rk_eq_value (V := V) (σ := σ) (t := t) (T := fun _ y => y) f (fun i => spin (V i) (n i) (σ i)⁻¹) (fun _ _ => rfl)
      (a.mem.mono fun i h x => by rw [spin_apply (inv_mem h)]; rfl) ω 0 s
  have := (test_rank f a hn le inv).transfer g (d := -d) abs_one a'
    (fun s hs => ⟨σ, ω, a, fun j => by linarith [e a (s j), lo _ (hs j)]⟩) (fun s hs => by linarith [e a' s, up s hs]) hs
  linarith [e a' s, up s hs]

theorem Given.lattice (g : Given W V tr) (Δ : I → ℝ) (hs : ∀ i, 0 < s i) (good : GoodPlace W V ω) :
    (W.fibre I ω Δ).IsLattice (Z W V s) := by
  refine (W.generic_finer _).isLattice (W.fibre_finer ω (Δ' := 0) 0 le_rfl (by simp)) (g.low hs).toIsLattice <|
    (W.generic_finer _).isLattice_of_rk (g.low hs).toIsLattice fun n t hn le => ?_
  have a : Anchored W V (fun i => W.pri (ω i)) 1 ω := ⟨by simpa using good.toGood, by
    filter_upwards [good.prime, good.notMem, good.degOne] with i a b c using ((V i).place_mem a b).2 c,
    .of_forall fun _ => one_mem _, .of_forall fun _ => rfl⟩
  have test := test_rank (fun i => Res.down R O (n i) (t i)) a hn le
    (.of_forall fun i x h => by rw [Res.down_map, h, map_zero])
  have e {σ ω'} (a : Anchored W V (fun i => W.pri (ω i)) σ ω') :=
    rk_eq_value (V := V) (σ := σ) (t := t) (T := fun _ y => y) (fun i => Res.down R O (n i) (t i))
      (g := fun i => Res.down R O (n i) (t i)) (fun i => spin (V i) (n i) (σ i)⁻¹) (fun _ _ => rfl)
      (a.mem.mono fun i h x => by rw [spin_apply (inv_mem h), Res.down_map, ← spin_apply (inv_mem h)]; simp) ω'
  set d := I.lim fun i => log (Res.down R O (n i) (t i)).ker.index / I.U i
  have box {s : I → ℝ} (hs : ∀ i, 0 < s i) := (g.low hs).box n t hn le
  have gen {s : I → ℝ} (hs : ∀ i, 0 < s i) :
      (W.generic I).rk (fun i => Z W V s i (n i) (t i)) (fun i => Res.down R O (n i) (t i)) = d := by
    simpa only [Fibre.rk, QuotientAddGroup.ker_mk'] using (box hs).rk_quot
  obtain ⟨m, hm, depth⟩ := test.depth g
  have := test.transfer g (d := -d) abs_one a (fun s hs => ?_) (fun s hs => ?_) hs
  · linarith [e a 0 s, gen hs]
  · obtain ⟨C, hC⟩ := g.small.degree
    let u i := Spot.of (W.pri (ω i))
    have o : ∀ᶠ i in I.𝒰, IsOpen ((V i).G : Set GalQ) := .of_forall fun i => (V i).isOpen_G
    have pos (j) : ∀ᶠ i in I.𝒰, 0 < (s j / m) i := hm.pos.mono fun i h => div_pos (hs j i) h
    have liou := eventually_countable_forall.2 fun j => (W.load_above (fun i => (u i).p) (pos j)).rk (box (hs j)).toState
      (((g.low (hs j)).low n t hn le).mono (pos j) (hm.sizeLE.congr (.of_forall fun i =>
        (div_div_cancel₀ (hs j i).ne').symm))).light fun i => Res.down R O (n i) (t i)
    have := W.neBot_anchored (v := u) o a.prime
    obtain ⟨ω', h, liou⟩ := ((W.nearly_anchored o u).and (liou.filter_mono (W.nearly_anchored_le_above hC u))).exists
    have a' : Anchored W V (fun i => W.pri (ω i)) (fun i => W.mover (u i) (ω' i)) ω' :=
      ⟨a.toGood, a.frob, h.mono fun _ h => h.2, h.mono fun i h => by simpa [u] using W.prime_eq_mover_smul h.1⟩
    exact ⟨_, _, a', fun j => by linarith [depth _ _ _ a' (hs j), liou j, gen (hs j), e a' (s j / m) (s j)]⟩
  · linarith [e a 0 s, gen hs, (W.generic_finer (W.fibre I ω 0)).rk_le (box hs).toState fun i => Res.down R O (n i) (t i)]

theorem Given.vector (g : Given W V tr)
    (scale : ∀ {s s' : I → ℝ}, (∀ i, 0 < s i) → I.HasSize (s' / s) 0 → Equal (W.generic I) (Z W V s') (Z W V s))
    {z : I → O} (a : Anchored W V v σ ω) (a' : Anchored W V v σ' ω')
    (comm : ∀ᶠ i in I.𝒰, Commute ((V i).ρ (v i).frob) (z i)) (hn : I.Modulus n) (le : t ≤ n) (le' : t' ≤ n)
    (H : ∀ s : I → ℝ, (∀ i, 0 < s i) → (W.fibre I ω 0).Mor (fun i => W.β R (n i) (t i)) (fun i => Z W V s i (n i) (t' i))
      fun i => Res.map (n i) (.toSpanSingleton R O ((V i).conj (σ i) (z i))))
    (hs : ∀ i, 0 < s i) (hΔ : I.Negligible (Δ / s)) :
    (W.fibre I ω' Δ).Mor (fun i => W.β R (n i) (t i)) (fun i => Z W V s i (n i) (t' i))
      fun i => Res.map (n i) (.toSpanSingleton R O ((V i).conj (σ' i) (z i))) := by
  let f (z : I → O) i := (Res.map (n i) (.toSpanSingleton R O (z i))).coprod (.id (Res R O (n i)))
  let E i (σ : GalQ) := (AddEquiv.refl (Res R R (n i))).prodCongr (spin (V i) (n i) σ)
  have hE (i σ y) : W.oplus (W.β R (n i) (t i)) (W.move (spin (V i) (n i) σ).toEquiv y) =
      W.move (E i σ).toEquiv (W.oplus (W.β R (n i) (t i)) y) := by
    refine .trans ?_ (W.move_oplus _ _ (.refl _) (spin (V i) (n i) σ).toEquiv).symm
    rw [W.move_refl]
  have hf (z z' : I → O) (i) {σ} (h : σ ∈ (V i).G) (e : (V i).conj σ (z i) = z' i) (x) :
      f z i x = 0 ↔ f z' i (E i σ x) = 0 := by
    rw [← (spin (V i) (n i) σ).map_eq_zero_iff]
    change spin _ _ _ (Res.map _ _ x.1 + x.2) = 0 ↔ Res.map _ _ x.1 + spin _ _ _ x.2 = 0
    rw [map_add, spin_apply h, Res.map_map, ← e, LinearMap.comp_toSpanSingleton]
  have sβ := ((g.lowβ 1).box n t hn le).toState
  have box {s : I → ℝ} (hs : ∀ i, 0 < s i) := (g.low hs).box n t' hn le'
  have test : Test (n := n) V v t' (fun i => W.oplus (W.β R (n i) (t i))) fun i => W.quot (f z i).ker :=
    ⟨a.toGood, a.frob, hn, le', .oplus (fun i => g.neutral _ _ (le i)) sβ.tame, fun _ => W.height_quot _,
      tame_quot ((hn.sample_res R R).prod (hn.sample_res R O)) _, by
        filter_upwards [comm, a.frob] with i comm hF
        exact ⟨_, move_quot_self (E i (v i).frob) fun x => (hf z z i hF (((V i).conj_eq_self hF).2 comm) x).1, hE i _⟩⟩
  set d := I.lim fun i => log (Res.down R O (n i) (t' i)).ker.index / I.U i
  have dim (φ : W.Fibre I) {s : I → ℝ} (hs : ∀ i, 0 < s i) :
      φ.rk (fun i => Z W V s i (n i) (t' i)) (fun _ => .id _) = d :=
    ((W.generic_finer φ).rk_id (box hs).toState).trans (box hs).rk_id
  have e {σ ω} (a : Anchored W V v σ ω) :=
    rk_eq_value (V := V) (σ := σ) (t := t') (T := fun i => W.oplus (W.β R (n i) (t i))) (f z)
      (g := f fun i => (V i).conj (σ i) (z i)) (fun i => E i (σ i)⁻¹) (fun i => hE i _)
      (a.mem.mono fun i h => hf (fun i => (V i).conj (σ i) (z i)) z i (inv_mem h) ((V i).conj_inv_conj h (z i))) ω
  have mor {σ ω} (a : Anchored W V v σ ω) (Δ) {s : I → ℝ} (hs : ∀ i, 0 < s i) :
      (W.fibre I ω Δ).Mor (fun i => W.β R (n i) (t i)) (fun i => Z W V s i (n i) (t' i))
        (fun i => Res.map (n i) (.toSpanSingleton R O ((V i).conj (σ i) (z i)))) ↔
      -value (n := n) V t' (fun i => W.oplus (W.β R (n i) (t i))) (fun i => W.quot (f z i).ker) σ ω Δ s ≤ d := by
    rw [((W.generic_finer (W.fibre I ω Δ)).state sβ).mor_iff_rk ((W.generic_finer _).state (box hs).toState),
      ← e a Δ s, dim _ hs]
  obtain ⟨m, hm, depth⟩ := test.depth g
  obtain ⟨s', hs', std, deep⟩ := exists_scale hm hs hΔ
  have up := test.transfer g (k := -1) (d := d) (by rw [abs_neg, abs_one]) a'
    (fun s hs => ⟨σ, ω, a, fun j => by rw [neg_one_mul]; exact (mor a 0 (hs j)).1 (H (s j) (hs j))⟩) (fun s hs => by
      have b := (W.generic_finer (W.fibre I ω' 0)).state sβ
      have y := (W.generic_finer (W.fibre I ω' 0)).state (box hs).toState
      have := (b.mor_inr y).rk_le y (b.oplus y) (f fun i => (V i).conj (σ' i) (z i))
      rw [neg_one_mul, ← e a' 0 s, ← dim (W.fibre I ω' 0) hs]
      simpa only [f, AddMonoidHom.coprod_comp_inr] using this) hs'
  rw [neg_one_mul] at up
  have m₁ := (mor a' (s' / m) hs').2 ((neg_le_neg (depth σ' ω' s' a' hs')).trans up)
  have m₂ := (W.fibre_finer ω' (Δ := s' / m) (Δ' := Δ) 1 zero_le_one deep).mor m₁
  have same := (W.generic_finer (W.fibre I ω' Δ)).same (scale hs std n t' hn le')
  exact Fibre.Mor.congr m₂ (.of_eq (.of_forall fun _ => rfl)) same

omit [W.HasScaling] in
theorem Given.average [Chebotarev] (g : Given W V tr) (hn : I.Modulus n) (le : t ≤ n) :
    ∃ (w : I → Weight) (u : I → AlgebraicPrime → O), (∀ i, AlgebraicPrime.LocConst (u i)) ∧ (∀ i v, IsUnit (u i v)) ∧ ∀ s : I → ℝ, (∀ i, 0 < s i) →
    (W.generic I).Same (fun i => Z W V s i (n i) (t i)) fun i => W.avg (w i) (s i) fun v =>
      ((Module.finrank R O : ℝ) • W.along (Res.map (n i) (.toSpanSingleton R O (u i v))) (W.β R (n i) (t i))) := by
  have := g.small.free
  have := g.small.nontrivial
  have hx := I.admissible_exp_sqrt
  obtain ⟨-, -, v, hv⟩ := g.small.exists_prime_cls hx.toLarge 0 (g := 1) (.of_forall fun _ => one_mem _) .empty
    |>.imp fun _ h => h.imp_right fun h => h.imp fun v h => h.mono fun _ h => h.1
  obtain ⟨H⟩ := HasHorizon.horizon (W := W) g.small (window_good hv ⟨0, hx.negligible⟩) hn
  have loc (i) : AlgebraicPrime.LocConst (H.g i) := sees_loc (H.sees i)
  refine ⟨H.w, fun i v => (V i).ρ (H.g i v), fun i => (loc i).map _, fun i v => (V i).isUnit (H.mem i v), fun s hs => ?_⟩
  have sβ := ((g.lowβ 1).box n t hn le).toState
  let e i := Res.congr (n i) (TensorProduct.rid R O)
  refine ((H.same (σ := 1) hs (g.lowβ s) le (.of_forall fun _ => one_mem _)).symm.move fun i => (e i).toEquiv).trans <|
    .trans (.of_eq (.of_forall fun i => ?_)) <| HeightedPlaceSystem.Marking.same_avg
      (C := fun i v => W.move (e i).toEquiv (hmarks W (V i) (H.g i) (W.β R (n i) (t i)) v))
      ⟨.of_forall fun i => ((loc i).map fun x => W.move (e i).toEquiv ((_ : ℝ) • GalRep.mark W ((V i).ρ x) _)).marks,
        fun v _ => (IsAdmissibleFlagOperation.move _).tame ((sβ.tame.along _).dil (.of_forall fun _ => le_rfl))⟩
      ⟨.of_forall fun i => ((loc i).map fun x => ((_ : ℝ) • W.along (Res.map (n i) (.toSpanSingleton R O ((V i).ρ x))) _)).marks,
        fun v _ => (sβ.tame.along _).dil (.of_forall fun _ => le_rfl)⟩ (.of_forall hs) (.of_forall fun v => ?_)
  · have : (twist R (V i) (n i) 1).toEquiv = .refl _ :=
      Equiv.ext fun x => (twist_apply _ _ _ (one_mem _) x).trans (resConj_one _ _ _ x)
    rw [W.avg_move (C := hmarks W (V i) (H.g i) _) _ ((loc i).map fun x => ((_ : ℝ) • GalRep.mark W ((V i).ρ x) _)).marks,
      Pi.one_apply, this, W.move_refl]
    simp [Scaling.horizontal, Scaling.mean, Preworld.avg]
  simp only [hmarks, System.move_dil]
  refine Fibre.Same.smul ?_ _
  choose l hl using fun i => exists_form_unit (R := R) ((V i).isUnit (H.mem i (v i)))
  generalize hu : (fun i => (V i).ρ (H.g i (v i))) = u
  simp only [show ∀ i, (V i).ρ (H.g i (v i)) = u i from congrFun hu] at hl ⊢
  have j₂ : ∀ᶠ i in I.𝒰, ∃ r : Res R O (n i) →+ Res R R (n i), ∀ x, r (Res.map (n i) (.toSpanSingleton R O (u i)) x) = x :=
    .of_forall fun i => ⟨Res.map _ (l i), Res.mk_surjective.forall.2 fun x => congrArg (Res.mk R _) (by simp [hl])⟩
  have he (i x) : e i (Res.map (n i) (TensorProduct.mk R O R (u i)) x) = Res.map (n i) (.toSpanSingleton R O (u i)) x := by
    obtain ⟨x, rfl⟩ := Res.mk_surjective x
    rfl
  have j₁ : ∀ᶠ i in I.𝒰, ∃ r : Res R (O ⊗[R] R) (n i) →+ Res R R (n i),
      ∀ x, r (Res.map (n i) (TensorProduct.mk R O R (u i)) x) = x :=
    j₂.mono fun i ⟨r, h⟩ => ⟨r.comp (e i).toAddMonoidHom, fun x => (congrArg r (he i x)).trans (h x)⟩
  have s₁ := sβ.along (hn.sample_res R _) j₁
  have s₂ := sβ.along (hn.sample_res R _) j₂
  have m₁ := sβ.along_mor (hn.sample_res R _) j₁ s₂ (f := fun i => (e i).toAddMonoidHom)
    ((sβ.mor_along (hn.sample_res R _) j₂).ext fun i x => (he i x).symm)
  exact Fibre.Mor.same (Fibre.Mor.ext (m₁.comp (s₁.move_mor e) (s₁.move e) s₁ s₂) fun i x => (e i).apply_symm_apply x)
    (sβ.along_mor (hn.sample_res R _) j₂ (s₁.move e)
      (Fibre.Mor.ext ((s₁.mor_move e).comp (sβ.mor_along (hn.sample_res R _) j₁) sβ s₁ (s₁.move e)) he)) (s₁.move e) s₂

end EveryPrime₂

open EveryPrime₂ in
theorem zFacts {W : HeightedPlaceSystem} [HeightAverageLaws] [StateTheory] [Chebotarev] [W.HasScaling] [HasCore W] [HasHorizon W] {I : Index}
    {R O : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] {V : I → GalRep R O} {tr} (hV : Small V tr) : ZFacts W V := by
  have := hV.finite
  have neutral (n t : ℕ) (h : t ≤ n) : W.height (W.β R n t) = 0 := W.height_chart _ (Chart.isChart_digits _ _ _)
  have lowβ (s : I → ℝ) : W.LowLattice (fun _ => W.β R) s :=
    ⟨Fibre.isLattice_β R, fun n t _ le => .of_neutral (.of_forall fun i => neutral _ _ (le i))⟩
  have core {s : I → ℝ} (hs : ∀ i, 0 < s i) := HasCore.core hV hs (lowβ s)
  have g : Given W V tr := ⟨hV, neutral, lowβ, fun hs => lowLattice_transport (core hs).low (TensorProduct.rid R O)⟩
  have scale {s s' : I → ℝ} (hs : ∀ i, 0 < s i) (h : I.HasSize (s' / s) 0) : Equal (W.generic I) (Z W V s') (Z W V s) :=
    ((core hs).scale s' h).transport (TensorProduct.rid R O)
  exact ⟨⟨g.low, scale, g.lattice, fun j => HasHorizon.frob j hV⟩, HasHorizon.z_continuous hV, g.average,
    fun a a' c hn le le' H _ _ => g.vector scale a a' c hn le le' H, g.rank⟩

end ShtukaTheory.Shtuka
