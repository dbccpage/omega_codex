import Gln.GaussianModel.RankTwo.SecondReduction.Series.Taylor.Calculus

noncomputable section
namespace RankTwoForms.Integers.HugePrime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places Maass Lin.Sub Filter Topology MeasureTheory Real ValuedField Square

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  {ι : Type} [Finite ι] (Φ : HugePrime Q W) (F : Q.Factor) {α β γ ψ : Posn → ℝ} {ε θ ℓ : ℝ} {X Y : Φ.K.Mod ι}

theorem testSubspace_anti (p : Profile α) (q : Profile β) (l : α ≤ β) (u) : Φ.probe F β u ≤ Φ.probe F α u :=
  Φ.limit.lim_le_lim fun _ => F.K_anti (p.shift _) (q.shift _) (shift_mono l)

theorem le_excMod_testSubspace (p : Profile α) (q : OpenProfile β) (d : α ⊓ β = 0) (m : mass α + mass β ≤ F.width) (t : 0 < θ) (u) :
    mass β / F.width ≤ excMod θ (Φ.probe F α u) (Φ.probe F β u) := by
  have t' := div_pos t Φ.unit_pos
  rw [← mul_div_cancel₀ θ Φ.unit_pos.ne']; refine ge_of_tendsto (Φ.tendsto_reductionRankModulo _ _ t') ?_
  obtain ⟨r, r0, a⟩ := p.exists_bound; obtain ⟨s, s0, b⟩ := q.profile.exists_bound
  filter_upwards [Φ.eventually_unit, Φ.tendsto_log.eventually_ge_atTop (r + s)] with i v far
  generalize u + (Φ.p i).frob = x
  have z (n : ℤ) : cross (n • (Φ.p i).frob) (shift x α) (shift x β) = 0 := by
    refine integral_eq_zero_of_ae (.of_forall fun σ => ?_)
    simp only [shift_apply, Pi.zero_apply, mul_eq_zero, exp_ne_zero, false_or]
    by_cases n0 : n = 0
    · have := congrFun d (σ - x); simp [n0] at this ⊢; grind
    have : r + s ≤ |n * log (Φ.p i : ℕ)| := by grw [abs_mul, ← show (1 : ℝ) ≤ |(n : ℝ)| from mod_cast Int.one_le_abs n0, ← le_abs_self]; linarith
    by_contra! k
    have := (Posn.abs_fst_le _).trans_lt (a _ k.1); have := (Posn.abs_fst_le _).trans_lt (b _ k.2)
    simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, RayPrime.frob_fst, zsmul_eq_mul] at *; grind
  have h := Crossings.length F (x := (Φ.p i, Φ.v i)) v .zero (p.shift x) (q.profile.shift x) (openProfile_iff.1 (q.shift x)).2.2.1 (by simp [← shift_inf, d])
    (by simpa [mass_add (p.shift x) (q.profile.shift x)]) le_rfl (mul_pos t' v).le
  simp only [z, tsum_zero, mul_zero, zero_add, F.T_width, inf_top_eq, mass_shift] at h
  rw [reductionRankModulo, div_le_div_iff₀ F.width_pos (mul_pos t' v)]; linarith

theorem len_testSubspace_le_add (p : Profile α) (q : OpenProfile β) (g : Profile γ) (d : α ⊓ β = 0) (a : α ≤ γ) (b : β ≤ γ) (e : mass γ = mass α + mass β)
    (m : mass γ ≤ F.width) (x : X ≤ ball 0) (y : ball θ ≤ Y) (o : Lies F.sitesᶜ Y) (u) :
    len X (Y ⊔ sub ((Φ.probe F γ u).pow ι)) ≤ len X (Y ⊔ sub ((Φ.probe F α u).pow ι)) + len X (Y ⊔ sub ((Φ.probe F β u).pow ι)) := by
  wlog t : 0 < θ generalizing θ
  · exact this (θ := max θ 1) ((ball_le_ball (le_max_left ..)).trans y) (by simp)
  have mα : mass α ≤ F.width := by linarith [q.profile.mass_nonneg]
  have mβ : mass β ≤ F.width := by linarith [p.mass_nonneg]
  have full {φ : Posn → ℝ} (p : Profile φ) (m : mass φ ≤ F.width) : len (ball 0) (Y ⊔ sub ((Φ.probe F φ u).pow ι)) = mass φ / F.width * len (ball 0) Y := by
    rw [Taylor.len_sup_pow (Φ.on_sites_testObject F φ u) (lies_ball ..) o, Φ.corank_eq_mass_div_width F p m]
  have prime : (ball 0 : Φ.K.Mod Unit) ≤ lat (Φ.probe F α u) ⊔ (sub (Φ.probe F β u) ⊔ ball θ) := le_of_len (by within) <| by
    have h := len_eq_of_le_left (lat_mono (le_top (a := Φ.probe F α u))) (sub (Φ.probe F β u) ⊔ ball θ)
    have k := (reducedExcess_le_excess ⊤ (Φ.probe F β u) t).trans_eq (by simpa [exc] using Φ.corank_eq_mass_div_width F q.profile mβ u) |>.trans (Φ.le_excMod_testSubspace F p q d (e ▸ m) t u)
    rw [← mul_excMod, ← mul_excMod, lat_top] at h; nlinarith
  replace prime := Lin.Sub.pow_mono (κ := ι) prime
  simp only [Lin.Sub.pow_sup, ball_pow, ← lat_pow, ← Lax.map_pow] at prime
  have hα := full p mα; have hβ := full q.profile mβ; have hγ := full g m
  have l : Y ⊔ sub ((Φ.probe F γ u).pow ι) ≤ (Y ⊔ sub ((Φ.probe F α u).pow ι)) ⊓ (Y ⊔ sub ((Φ.probe F β u).pow ι)) :=
    le_inf (by grw [Φ.testSubspace_anti F p g a]) (by grw [Φ.testSubspace_anti F q.profile g b])
  have w : ball θ ≤ Y ⊔ sub ((Φ.probe F γ u).pow ι) := le_sup_of_le_left y
  replace prime : ball 0 ≤ ball 0 ⊓ (Y ⊔ sub ((Φ.probe F α u).pow ι)) ⊔ (Y ⊔ sub ((Φ.probe F β u).pow ι)) :=
    prime.trans (sup_le_sup (le_inf (lat_le_ball _) (le_sup_of_le_right (lat_le_sub _))) (sup_le le_sup_right (le_sup_of_le_left y)))
  generalize Y ⊔ sub ((Φ.probe F α u).pow ι) = A, Y ⊔ sub ((Φ.probe F β u).pow ι) = B, Y ⊔ sub ((Φ.probe F γ u).pow ι) = C at *
  have k := len_mono_left prime B; rw [len_sup] at k
  rw [e, add_div, add_mul] at hγ
  linarith [len_eq_of_le_right X l, len_eq_of_le_right (ball 0) l, len_inf_le X A B, len_inf_eq (ball 0) A B, len_mono_left (inf_le_inf_right (A ⊓ B) x) C]

variable {Φ F} {R : Posn → Φ.K.Mod ι} {Z : L.Sub ι}

theorem Into.long (z : Φ.Into F ψ ε R Z) (r : Φ.Family F.sitesᶜ R) (l : 0 < ℓ) (half : sideOf ℓ ≤ 2⁻¹) : ∀ᶠ h in 𝓝[>] 0, ∀ ψ' δ Y, Lies F.sitesᶜ Y →
    (∀ s ∈ closure (boxAt 0 ℓ), len (R s ⊔ ball (Φ.depth ψ s)) (Y ⊔ ball (Φ.depth ψ' 0)) ≤ δ * Φ.unit) →
    Φ.outside F ψ' (strip 0 ℓ h) Z Y 0 ≤ exp (sideOf ℓ) * ε + δ := by
  obtain ⟨η, η0, k⟩ := eventually_thinStripFilter_iff.1 (z.and (eventually_isProfileOfMassLeWidth F))
  obtain ⟨n, big⟩ := exists_nat_gt (sideOf ℓ / η)
  have n0 : (0 : ℝ) < n := (div_pos (sideOf_pos l) η0).trans big
  obtain ⟨s, t⟩ := (exists_tiling (m := n) l half (mod_cast n0)).elim fun _ t => t.exists_finset 0
  have short := (sideOf_div_pow (m := n) l.le half (by norm_cast at n0 ⊢)).trans_le ((div_lt_comm₀ η0 n0).1 big).le
  have d0 : 0 < ℓ / n ^ (datum.d + 1) := by positivity
  generalize ℓ / n ^ (datum.d + 1) = d at t short d0
  have card : ℓ = s.card * d := (ENNReal.ofReal_eq_ofReal_iff l.le (by positivity)).1 (volume_boxAt.symm.trans t.volume_eq)
  filter_upwards [Ioc_mem_nhdsGT η0, Taylor.eventually_small (f := (ℓ * ·)) (c := F.width) (by simpa using F.width_pos)] with h ⟨h0, low⟩ wide ψ' δ Y o near
  obtain ⟨k, a⟩ := k d h d0 short h0 low
  have := F.width_pos; have := Φ.unit_pos; have := z.nonneg
  have p (j : Finset Posn) : Profile (∑ x ∈ j, strip x d h) := by profile
  suffices ∀ j ⊆ s, len (lat (Φ.old Z)) (Y ⊔ ball (Φ.depth ψ' 0) ⊔ sub ((Φ.probe F (∑ x ∈ j, strip x d h) 0).pow ι)) ≤
      j.card * (d * h / F.width * (Φ.unit * (exp (sideOf ℓ) * ε + δ))) by
    have c : strip 0 ℓ h ≤ᵐ[volume] ∑ x ∈ s, strip x d h := t.ae_eq.mem_iff.mono fun σ e => Set.indicator_apply_le' (fun m => by
      obtain ⟨x, i, m⟩ := Set.mem_iUnion₂.1 (e.2 m)
      exact (strip_of_mem m).ge.trans (Finset.single_le_sum (f := (strip · d h)) (fun _ _ => (profile_strip h0.le).nonneg) i σ)) fun _ => (p s).nonneg σ
    have c : Φ.probe F (∑ x ∈ s, strip x d h) 0 ≤ Φ.probe F (strip 0 ℓ h) 0 := Φ.limit.lim_le_lim fun _ =>
      F.K_anti_ae (by profile) (by profile) ((measurePreserving_sub_right volume _).quasiMeasurePreserving.ae c)
    rw [outside_eq, mass_strip l.le, Prod.fst_zero, exp_zero]
    grw [len_mono_right _ (sup_le_sup_left (sub.mono (pow_mono c)) _) (by within), this s le_rfl]
    generalize sideOf ℓ = b; subst card
    have : (s.card : ℝ) ≠ 0 := left_ne_zero_of_mul l.ne'
    exact le_of_eq (by field)
  intro j; induction j using Finset.cons_induction with
  | empty => simp [probe]
  | cons x j new ih =>
  intro m
  have ⟨i, m'⟩ := Finset.cons_subset.1 m
  have fit : mass (∑ x ∈ j.cons x new, strip x d h) ≤ F.width := by
    rw [mass_sum fun _ _ => profile_strip h0.le]; simp only [mass_strip d0.le, Finset.sum_const, nsmul_eq_mul]; grw [m, ← mul_assoc, ← card, wide]
  have q := profile_strip (ξ := x) (ℓ := d) h0.le
  rw [Finset.sum_cons, add_comm] at fit ⊢
  grw [Φ.len_testSubspace_le_add F (p j) (openProfile_strip h0.le) ((p j).add q)
    (sum_inf_eq_zero q.nonneg fun y n => strip_inf_strip h0.le h0.le (t.disjoint (m' n) i (by grind))) (le_add_of_nonneg_right q.nonneg)
    (le_add_of_nonneg_left (p j).nonneg) (mass_add (p j) q) fit (lat_le_ball _) le_sup_right (by sites), ih m', Finset.card_cons, Nat.cast_succ, add_one_mul]
  gcongr
  have c := closure_mono (t.subset x i) (Taylor.mem_closure_boxAt x d0)
  have b : x.1 ≤ sideOf ℓ := le_of_abs_le (x.abs_fst_le.trans (by simpa using closure_minimal boxAt_subset_closedBall Metric.isClosed_closedBall c))
  have s := Φ.outside_le_add' (ψ := ψ) (ψ' := fun s => Φ.depth ψ' 0 / (Φ.unit * exp s.1)) (Z := Z) (u := x) a (r.lies x) o (by within [r.le x])
  have e (x) : Φ.depth (fun s => Φ.depth ψ' 0 / (Φ.unit * exp s.1)) x = Φ.depth ψ' 0 := mul_div_cancel₀ _ (Φ.scale_pos _).ne'
  have f : Φ.probe F (strip 0 d h) x = Φ.probe F (strip x d h) 0 := by simpa using (Φ.testSubspace_shift F x (strip 0 d h) 0).symm
  grw [k, outside_eq, e, near x c, f, ← le_div_iff₀' (Φ.weight_pos a _), mass_strip d0.le] at s
  grw [s, ← b]; exact le_of_eq (by field)

end RankTwoForms.Integers.HugePrime
