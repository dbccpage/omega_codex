import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.ElementaryDivisors
import Gln.GaussianModel.MaassForms.Reduction.Valuation.Scale
import Gln.GaussianModel.MaassForms.Reduction.Primes.LargePrimes

namespace Maass.Reduction.ValuationRanks.Valuations
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers GaussianFoundations.Sheaf Lin.Sub Filter Topology MeasureTheory Remote
open GaussianFoundations.Flow (line)
open Set (Ioi)
noncomputable section

theorem ScalesPos.integral_eq {t f g} (h : ScalesPos t f g) (m : Monotone f) (p : 0 < t) (c) : ∫ s in Ioi 0, (c - g s) = t * ∫ s in Ioi 0, (c - f s) := by
  rw [setIntegral_congr_ae (f := (c - f ·)) measurableSet_Ioi ((h.ae_eq m).mono fun _ h m => congrArg (c - ·) (h m)), integral_comp_mul_left_Ioi (c - g ·) 0 p]
  simp [p.ne']

variable {L : Lin} [World L] [HasCopies L] (Θ : Integers.Theta L) (p : ℕ) {ι κ : Type} [Finite ι] [Finite κ]

def Fr (s : ℝ) : PartialFieldEmb Θ.field L := Θ.cover.act (line.real s)

@[simp] theorem Fr_theta (s t) : Fr Θ s (Θ.A t) = Θ.A (t + s) := Θ.cover.act_theta _ t

def terms (j : ℤ) : L.Sub (Unit ⊕ Unit) := (Θ.A (j * Real.log p + Real.log p)).prod (Θ.A (j * Real.log p))

variable [Sheaves L] [Places L] {v v' : L.Place} {V : L.Div}

structure OnOrbit (v : L.Place) : Prop where
  moved : ∃ s t, val v (Θ.A s) ≠ val v (Θ.A t)
  period {ι : Type} [Finite ι] {X : L.Sub ι} : Θ.field X → val v (Fr Θ (Real.log p) X) = val v X

def OneOrbit : Prop := ∀ ⦃v v'⦄, OnOrbit Θ p v → OnOrbit Θ p v' → ∃ s, SameValues v v' (Fr Θ s)

theorem eventually_oneOrbit : ∀ᶠ p : ℕ in atTop, p.Prime → OneOrbit Θ p := by
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := Moduli.exists_specZ Θ
  filter_upwards [Primes.exists_place R] with p h prime v v' o o'
  obtain ⟨w, -, h⟩ := h prime
  have k {v} (o : OnOrbit Θ p v) := h ⟨fun X => val v X, Θ.constants_le, fun _ => (val v).rk_eq _, fun _ _ => (val v).le_comap, fun g _ _ => val_perm v g _,
    fun f _ => val_map v f⟩ ⟨o.moved, line.real (Real.log p), fun _ _ _ => o.period, rfl⟩
  obtain ⟨s, a⟩ := k o; obtain ⟨t, b⟩ := k o'
  refine ⟨line.pos (s * t⁻¹), fun ι _ X Y x y => (b (Θ.cover.act.mem (s * t⁻¹) x) (Θ.cover.act.mem (s * t⁻¹) y)).trans (.trans ?_ (a x y).symm)⟩
  rw [← R.tr_ext x, ← R.tr_ext y]; simp [R.curve.tr_tr]

def Powers.mean (ϖ : Powers v) (f : Mat ι κ) (A : L.Sub ι) : ℝ := ∫ s in Ioi 0, (rk (A.map f) - ϖ.rOn s A (.ofMat f))

structure Sound (ϖ : Powers v) : Prop extends OnOrbit Θ p v where
  growth : ∃ C : ℝ, ∀ j : ℤ, ϖ.mean (.fst + .snd) (terms Θ p j) ∈ Set.Ioc 0 (C * ((1 + j ^ 2) * p ^ j))
  scale : ϖ.HasScale Θ.field
  general {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {A : L.Sub ι} : Θ.field A → ϖ.General f A

omit [HasCopies L] in
theorem ae_locLen_le {F : ℤ → L.Sheaf ι} {h : ℤ → ℝ} {H} (pos : ∀ j, 0 < h j) (l : ∀ j, height (F j) ≤ H * h j) :
    ∀ᵐ v : L.Place, ∃ C, ∀ j : ℤ, locLen (F j) v ≤ C * ((1 + j ^ 2) * h j) := by
  have q (j : ℤ) : 0 < (1 + j ^ 2) * h j := mul_pos (by positivity) (pos j)
  have s : Summable fun j : ℤ => 1 / (1 + (j : ℝ) ^ 2) := (Real.summable_one_div_int_pow.2 one_lt_two).of_norm_bounded_eventually
    ((eventually_cofinite_ne 0).mono fun j n => by rw [Real.norm_of_nonneg (by positivity)]; gcongr; simp)
  have : ∀ᵐ v : L.Place, ∑' j : ℤ, ENNReal.ofReal (locLen (F j) v / ((1 + j ^ 2) * h j)) < ⊤ := ae_lt_top (by fun_prop) (by
    rw [lintegral_tsum (by fun_prop)]
    refine ne_top_of_le_ne_top (s.mul_left H).tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun j => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_locLen _).div_const _) (.of_forall fun _ => div_nonneg (locLen_nonneg ..) (q j).le), integral_div, integral_locLen]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (q j)).2 (by field_simp; linarith [l j, hiddenDegree_nonneg (F j)])))
  exact this.mono fun v k => ⟨_, fun j => (div_le_iff₀ (q j)).1 ((ENNReal.ofReal_le_iff_le_toReal k.ne).1 
    (ENNReal.le_tsum (f := fun j : ℤ => .ofReal (locLen (F j) v / ((1 + j ^ 2) * h j))) j))⟩

theorem Powers.HasScale.of_general {ϖ : Powers v} {ϖ' : Powers v'} {E} {σ : PartialFieldEmb E L} (scale : ϖ.HasScale E) (same : SameValues v v' σ) {τ}
    (m : τ ∈ autOver E.toClass) (h : ϖ.LiesIn τ 1 2) (g : ϖ'.General .snd (σ τ.1.graph)) : ∃ t > 0, ϖ.Multiplies ϖ' σ t := by
  have a := g.small.eventually_lt_const (u := 1) (by rw [same.rk_map _ m, ϖ.hasValue_zero h.1 one_pos, ← relImage_top, ← Lin.Map.image]; simp)
  have b := g.large.eventually_const_lt (u := 0) (by
    rw [← σ.map_map _ m, ← relImage_top, ← Lin.Map.image, ← Lin.Map.range, τ.1.surjective_iff.1 (Lin.Map.isUnit_iff.1 τ.isUnit).2]; simp)
  rw [← σ.graph_onMap m] at a b
  obtain ⟨s, a, p⟩ := (a.and self_mem_nhdsWithin).exists; obtain ⟨t, b, q⟩ := (b.and (eventually_gt_atTop 0)).exists
  exact scale.exists_multiplies same m h one_pos ⟨s, p, (ϖ'.rOn_graph _ p).symm.trans_lt a⟩ ⟨t, b.trans_eq (ϖ'.rOn_graph _ q)⟩

namespace Numbers
variable (N : Numbers V) {p}

theorem ae_scale (l : 1 < p) : ∀ᵐ v, ∀ o : 0 < ord V v, OnOrbit Θ p v →
    (∃ C : ℝ, ∀ j : ℤ, (N.powers o).mean (.fst + .snd) (terms Θ p j) ∈ Set.Ioc 0 (C * ((1 + j ^ 2) * p ^ j))) ∧ (N.powers o).HasScale Θ.field := by
  replace l : (1 : ℝ) < p := mod_cast l
  obtain ⟨c, pc, e⟩ := Valuation.exists_excess_theta_shift_eq_const Θ.cover.toAbove (Real.log_pos l); obtain ⟨H, h⟩ := Θ.ht_le
  have b (j) : Bdl (terms Θ p j) := Bdl.prod (h _).1 (h _).1
  let F (j) := (sheaf (terms Θ p j)).map (.fst + .snd)
  have size (j : ℤ) : height (F j) ≤ (H * p + H) * p ^ j := by
    rw [height_map_sheaf _ (b j)]
    grw [sub_le_self _ (ht_nonneg (Bdl.inf (b j) (Bdl.comap (Class.bot _)))), terms, ht_prod (h _).1 (h _).1, (h _).2, (h _).2]
    rw [Real.exp_add, ← Real.log_zpow, Real.exp_log (by positivity), Real.exp_log (by positivity)]; linarith
  filter_upwards [ae_locLen_le (fun _ => by positivity) size, ae_all_iff.2 fun j => N.ae_general (.fst + .snd) (terms Θ p j),
    ae_all_iff.2 fun j => ae_mul_tail_le (F j)] with v ⟨C, up⟩ gen markov o orbit
  have drop (j) : rk ((terms Θ p j).map (.fst + .snd)) = rk ((val v (terms Θ p j)).map (.fst + .snd)) + c := by
    have := orbit.period (Θ.mem (j * Real.log p)); rw [Fr_theta] at this
    simp [terms, ← Lin.Sub.sup_eq_map, this, ← e (j * Real.log p), exc]
  replace markov (j) (a) (q : 0 < a) : a * (rk ((terms Θ p j).map (.fst + .snd)) - rkAt v a (.fst + .snd) (terms Θ p j)) ≤ locLen (F j) v :=
    le_of_eq_of_le (by simp [rkAt_eq _ _ _ (b j), sheafCorank, F, b j]; left; ring) (markov j a q.le)
  have sc (j) := N.scalesPos o (.fst + .snd) (terms Θ p j)
  refine ⟨⟨C / ord V v, fun j => ?_⟩, Powers.hasScale_of_small (ι := Unit ⊕ Unit) (κ := Unit) _ Θ.constants_le fun δ d => ?_⟩
  · have : locLen (F j) v = ord V v * (N.powers o).mean (.fst + .snd) (terms Θ p j) :=
      .trans (by simp only [locLen, rkAt_eq _ _ _ (b j), sheafCorank, F, Hom.map_map, sat_sheaf (b j)]; congr; ext; ring) ((sc j).integral_eq (Powers.monotone_rOn _ _ _) o _)
    obtain ⟨s, k, (z : 0 < s)⟩ := (((gen j o).small.eventually_lt_const (lt_add_of_pos_right _ pc)).and self_mem_nhdsWithin).exists
    have q := mul_pos o (half_pos z)
    exact ⟨pos_of_mul_pos_right ((mul_pos q (by linarith [drop j, sc j (half_pos z) (half_lt_self z)])).trans_le (this ▸ markov j _ q)) o.le,
      by rw [div_mul_eq_mul_div, le_div_iff₀' o, ← this]; exact up j⟩
  have q := mul_pos o (half_pos d)
  obtain ⟨n, k⟩ := ((((tendsto_pow_const_div_const_pow_of_one_lt 0 l).add (tendsto_pow_const_div_const_pow_of_one_lt 2 l)).const_mul C).eventually_lt_const
    (u := ord V v * (δ / 2) * c) (by simpa using mul_pos q pc)).exists
  have := lt_of_mul_lt_mul_left (((markov (-n) _ q).trans (up _)).trans_lt (lt_of_eq_of_lt (by simp [div_eq_mul_inv, add_mul]) k)) q.le
  obtain ⟨s, k, z⟩ := (((gen (-n) o).small.eventually_lt_const (u := (N.powers o).rOn δ (terms Θ p (-n)) (.ofMat (.fst + .snd)))
    (by linarith [drop (-n), sc (-n) (half_pos d) (half_lt_self d)])).and self_mem_nhdsWithin).exists
  obtain ⟨e, m, i⟩ := exists_proj (A := terms Θ p (-n)) v (.of_le Θ.constants_le) (Θ.field.prod (Θ.mem _) (Θ.mem _))
  exact ⟨_, .comp (.ofMat (.fst + .snd)) m, s, z, by simpa only [Powers.rOn_eq _ _ _ i] using k⟩

theorem ae_sound (l : 1 < p) (one : OneOrbit Θ p) : ∀ᵐ v, ∀ o : 0 < ord V v, OnOrbit Θ p v → Sound Θ p (N.powers o) := by
  by_cases many : ∃ᵐ v, 0 < ord V v ∧ OnOrbit Θ p v; swap
  · exact (not_frequently.1 many).mono fun v h o k => (h ⟨o, k⟩).elim
  have all {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {A} (m : Θ.field A) : ∀ᵐ v, ∀ (o : 0 < ord V v) s, (N.powers o).General f (Fr Θ s A) :=
    (ae_all_iff.2 fun q : ℚ => N.ae_general f (Fr Θ q A)).mono fun v h o s => Rat.denseRange_cast.induction_on s
      (((N.powers o).isClosed_general f).preimage ((Θ.cover.act.continuous m).comp line.continuous_real)) (h · o)
  filter_upwards [N.ae_scale Θ l] with v h o orbit
  obtain ⟨growth, scale⟩ := h o orbit; obtain ⟨τ, m, k⟩ := scale one_lt_two
  refine ⟨orbit, growth, scale, fun f A a => ?_⟩
  obtain ⟨v', ⟨o', orbit'⟩, g, g'⟩ := (many.and_eventually ((all f a).and (all .snd m))).exists
  obtain ⟨s, same⟩ := one orbit orbit'
  obtain ⟨t, pos, h⟩ := scale.of_general same m k (g' o' s)
  replace h := h.rOn Θ.constants_le same f a; obtain ⟨x, y⟩ := g o' s
  rw [same.rk_map f a] at x; rw [← (Fr Θ s).map_map f a, (Fr Θ s).rk_eq (Θ.field.map a)] at y
  exact ⟨h.tendsto pos (.inl rfl) x, h.tendsto pos (.inr rfl) y⟩

end Numbers
end
end Maass.Reduction.ValuationRanks.Valuations
