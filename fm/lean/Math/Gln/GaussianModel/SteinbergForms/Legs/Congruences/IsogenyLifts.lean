import Gln.GaussianModel.SteinbergForms.Legs.Congruences.SectionComparison

noncomputable section

namespace SteinbergForms.Legs.Congr
open Abelian MvPowerSeries
open Filter hiding Germ map map_map
open scoped NNReal

variable {V W ι α β : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] {P : QPlace} {x : Problem V ι α} {y : Problem W ι α}
  {n m : ℕ} {K : Finset Qbar}

theorem le_of_dvd {f : MvPowerSeries ι P.ring} (h : C (P.p : P.ring) ^ n ∣ f) : IsBoundedOnPolydisc P.v 1 (P.v P.p ^ n) (f.map P.ring.subtype) := by
  obtain ⟨g, rfl⟩ := h
  rw [map_mul, map_pow, map_C]; exact ((IsBoundedOnPolydisc.C _).pow n).mul_one (le_map g)

theorem le_of_res (u : P.Unramified) {f g : MvPowerSeries ι P.ring} (h : f.map P.res = g.map P.res) : IsBoundedOnPolydisc P.v 1 (P.v P.p) (f.map P.ring.subtype - g.map P.ring.subtype) := by
  simpa using le_of_dvd (n := 1) (f := f - g) (by rw [pow_one, dvd_iff_map u, map_sub, h, sub_self])

theorem eventually_le_pow (X : Abelian.Model x.A x.Λ P) (odd : P.p ≠ 2) : ∀ᶠ n in atTop, integralSections₂ P x n ≤ integralSections₂ P x 1 ^ n := by
  have H (i : ℕ) : integralSections₂ P x (2 ^ i) ≤ integralSections₂ P x 1 ^ 2 ^ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      grw [Nat.two_pow_succ, integralSections_add_le_mul X i.two_pow_pos i.two_pow_pos (by rw [X.mul_self (x.ample.nsmul i.two_pow_pos) odd, two_smul, add_smul]), ih, pow_add]
  obtain ⟨i, h⟩ := ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually (eventually_le_mul X)).exists
  filter_upwards [eventually_ge_atTop (2 ^ i)] with n l
  obtain ⟨k, rfl⟩ := exists_add_of_le l
  grw [h, H, pow_add]

theorem Pole.generates {X : Abelian.Model x.A x.Λ P} {H} (z : Pole β X.toScheme H) {vol : ℕ} (e : vol = x.A.vol x.Λ H) (odd : P.p ≠ 2) (j) :
    (z.tower e).T j ≤ (z.tower e).T 1 ^ 2 ^ j := by
  refine le_trans (fun _ m => (z.tower e).up m j.lt_two_pow_self.le) ?_
  induction j with
  | zero => simp
  | succ i ih =>
    grw [Nat.two_pow_succ, pow_add, ← ih]
    refine Submodule.map_le_iff_le_comap.2 ?_
    rw [grade_eq (by positivity), add_smul, ← two_smul ℕ, ← X.mul_self (z.ample.nsmul i.two_pow_pos) odd, ← grade_eq i.two_pow_pos]
    exact Submodule.mul_le.2 fun f a g b => by rw [Submodule.mem_comap, z.ratio_mul]; exact Submodule.mul_mem_mul ⟨f, a, rfl⟩ ⟨g, b, rfl⟩

variable [DecidableEq ι]

namespace Chart
variable (X : Chart P x) (i : α → β)

def emb (a : α) : (β → MvPowerSeries ι P.ring) →+* MvPowerSeries ι Qbar := (X.η.pull.toRingHom.comp (map P.ring.subtype)).comp (Pi.evalRingHom _ (i a))

theorem emb_apply (a f) : X.emb i a f = X.η.pull ((f (i a)).map P.ring.subtype) := rfl
theorem le_emb (a f) : IsBoundedOnPolydisc P.v 1 1 (X.emb i a f) := X.aut.maps.pull (le_map _)

def numberFieldSections (K : Finset Qbar) (n : ℕ) (w : β → MvPowerSeries ι P.ring) : Submodule ℤ (β → MvPowerSeries ι P.ring) := AddSubgroup.toIntSubmodule
  { carrier := {f | ∃ F ∈ good P x K n, ∀ a, X.emb i a f = X.emb i a w * X.jet n a F}
    zero_mem' := ⟨0, zero_mem _, by simp⟩
    add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, add_mem a c, by simp [b, d, mul_add]⟩
    neg_mem' := fun ⟨_, a, b⟩ => ⟨_, neg_mem a, by simp [b]⟩ }

variable {X i} {w w' : β → MvPowerSeries ι P.ring} {T U : Submodule ℤ (β → MvPowerSeries ι P.ring)}

theorem mul_pow_le_numberFieldSections (p : 0 < n) (q : 0 < m) (h : T ≤ X.numberFieldSections i K n w) (h' : U ≤ X.numberFieldSections i K m w') (k : ℕ) : T * U ^ k ≤ X.numberFieldSections i K (n + m * k) (w * w' ^ k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, Nat.mul_succ, ← add_assoc]
    refine Submodule.mul_le.2 fun f a g b => ?_
    obtain ⟨F, a, e⟩ := ih a
    obtain ⟨G, b, e'⟩ := h' b
    exact ⟨_, good_mul a b, fun a => by simp only [X.jet_mul (Nat.add_pos_left p _) q, map_mul, map_pow, e, e']; ring⟩

theorem exists_ratio (z : Pole β X.X.toScheme (n • x.H)) (hz : ∀ a, (z.site (i a)).1 = x.Λ.mkQ (x.site a)) {f F} (r : X.X.Rel ((m * n) • x.H) f F) (a) :
    X.emb i a (z.ratio m f) = X.emb i a (z.inv ^ m) * X.jet (m * n) a F := by
  rw [X.jet_apply, jet_rel r (hz a ▸ (z.site _).2)]
  simp only [emb_apply, Pole.ratio_apply, map_mul, ← hz, Pi.pow_apply]

theorem eventually_le_rational_of_fg (z : Pole β X.X.toScheme (n • x.H)) (hz : ∀ a, (z.site (i a)).1 = x.Λ.mkQ (x.site a)) (p : 0 < n) (q : 0 < m) {vol : ℕ} {e : (vol : ℝ) = _}
    (l : T ≤ (z.tower e).G m) (fg : T.FG) : ∀ᶠ K in atTop, T ≤ X.numberFieldSections i K (m * n) (z.inv ^ m) := by
  obtain ⟨s, rfl⟩ := fg
  simp only [Submodule.span_le] at l ⊢
  refine s.eventually_all.2 fun f h => ?_
  obtain ⟨f, h, rfl⟩ := l h
  obtain ⟨F, a, r⟩ := exists_mem_ints_rel X.X (Nat.mul_pos q p) (f := f) (by rwa [mul_smul, ← grade_eq q])
  exact (eventually_good (Nat.mul_pos q p) a).mono fun K g => ⟨F, g, exists_ratio z hz r⟩

theorem exists_generators (z : Pole β X.X.toScheme (1 • x.H)) (hz : ∀ a, (z.site (i a)).1 = x.Λ.mkQ (x.site a)) {vol : ℕ} (e : (vol : ℝ) = _) (odd : P.p ≠ 2) :
    ∃ T ≤ (z.tower e).G 1, T.FG ∧ 1 ≤ T ∧ ∀ᶠ K in atTop, ∀ᶠ n in atTop,
      integralSections₂ P x n ≤ .span _ {F | F ∈ good P x K n ∧ ∃ f ∈ T ^ n, ∀ a, X.emb i a f = X.emb i a z.inv ^ n * X.jet n a F} := by
  obtain ⟨r, B, sp, H⟩ := exists_span X.X one_pos
  choose f m R using H
  refine ⟨.span ℤ (insert 1 (Set.range fun j => z.ratio 1 (f j))), Submodule.span_le.2 (Set.insert_subset ((z.tower e).one _)
    (Set.range_subset_iff.2 fun j => ⟨_, by simpa using m j, rfl⟩)), Submodule.fg_span (Set.toFinite _), Submodule.one_le.2 (Submodule.subset_span (.inl rfl)), ?_⟩
  filter_upwards [eventually_all.2 fun j => eventually_good one_pos (sp.le (Submodule.subset_span ⟨j, rfl⟩))] with K g
  filter_upwards [eventually_le_pow X.X odd, eventually_ge_atTop 1] with n l p
  refine l.trans ?_
  clear l
  have E (j a) : X.emb i a (z.ratio 1 (f j)) = X.emb i a z.inv * X.jet 1 a (B j) := by simpa using exists_ratio (m := 1) z hz (R j) a
  induction n, p using Nat.le_induction with
  | base =>
    simp only [pow_one, ← sp]
    exact Submodule.span_mono (Set.range_subset_iff.2 fun j => ⟨g j, _, Submodule.subset_span (.inr ⟨j, rfl⟩), E j⟩)
  | succ n p ih =>
    grw [pow_succ, ih, ← sp, Submodule.span_mul_span]
    refine Submodule.span_mono (Set.mul_subset_iff.2 ?_)
    rintro F ⟨a, f, b, c⟩ _ ⟨j, rfl⟩
    exact ⟨good_mul a (g j), _, Submodule.mul_mem_mul b (Submodule.subset_span (.inr ⟨j, rfl⟩)), fun a => by rw [X.jet_mul p one_pos, map_mul, c, E]; ring⟩

end Chart

variable {σ : Qbar →+* Qbar}

theorem IsAut.map {ψ : Germ ι ι Qbar} (h : IsAut P.v ψ) (hσ : ∀ z, P.v (σ z) = P.v z) : IsAut P.v (ψ.map σ) :=
  ⟨fun i => (IsBoundedOnPolydisc.map_iff hσ).2 (h.maps i), by rw [Germ.jacobian_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hσ, h.det]⟩

def inCharts (Y : Chart P y) (X : Chart P x) (σ : Qbar →+* Qbar) (ψ : Germ ι ι P.ring) : Germ ι ι Qbar := (X.η.map σ).inv.comp ((ψ.map P.ring.subtype).comp Y.η)

structure IsIsogeny (Y : Chart P y) (X : Chart P x) (σ : Qbar →+* Qbar) (σ₀ : P.ring →+* P.ring) (ψ : Germ ι ι P.ring) (q : ι → ℕ+) (j l : ℕ) : Prop where
  unramified : P.Unramified
  v_eq (z : Qbar) : P.v (σ z) = P.v z
  comm : P.ring.subtype.comp σ₀ = σ.comp P.ring.subtype
  shape : Shape P.v q (fun _ => P.v P.p) (inCharts Y X σ ψ)
  injective : Function.Injective (ψ.map P.res).pull
  sites (a b : α) : y.Λ.mkQ (y.site a) = y.Λ.mkQ (y.site b) ↔ x.Λ.mkQ (x.site a) = x.Λ.mkQ (x.site b)
  target (a : α) : x.Λ.mkQ (x.site a) ∈ tame x.Λ P.p
  source (a : α) : y.Λ.mkQ (y.site a) ∈ tame y.Λ P.p
  regular : ∃ u : α → MvPowerSeries ι P.Res, (∀ a, IsUnit (u a)) ∧ ∀ f ∈ X.X.Θ (j • x.H), ∃ g ∈ Y.X.Θ (l • y.H),
    ∀ a, (g ⟨_, source a⟩).map P.res = u a * (ψ.pull ((f ⟨_, target a⟩).map σ₀)).map P.res

theorem IsAut.exists_unit {η : Germ ι ι Qbar} (h : IsAut P.v η) (u : P.Unramified) {f : MvPowerSeries ι P.ring} (o : (f.map P.res).order < n) :
    ∃ d, P.v (coeff d (η.pull (f.map P.ring.subtype))) = 1 ∧ d.degree < n := by
  by_contra! H
  have : ∀ᶠ θ in nhdsWithin 1 (Set.Iio 1), ∀ d : ι →₀ ℕ, d.degree < n → P.v (coeff d (η.pull (f.map P.ring.subtype))) < θ :=
    ((Finsupp.finite_of_degree_le n).subset (t := {d : ι →₀ ℕ | d.degree < n}) fun _ => Nat.le_of_lt).eventually_all.2 fun d l =>
      eventually_lt continuous_id (((h.maps.pull (le_map f)).coeff_le d).lt_of_ne fun e => (H d e).not_gt l)
  obtain ⟨θ, a, t⟩ := (this.and self_mem_nhdsWithin).exists
  obtain ⟨g, e⟩ : ∃ g : MvPowerSeries ι Qbar, ∀ d, coeff d g = if d.degree < n then coeff d (η.pull (f.map P.ring.subtype)) else 0 := ⟨fun _ => _, fun _ => rfl⟩
  have l : IsBoundedOnPolydisc P.v 1 θ g := le_one_iff.2 fun d => by rw [e]; split_ifs with k; exacts [(a d k).le, by simp]
  refine o.not_ge (mem_deep_iff.1 (mem_deep.2 fun d k => P.res_eq_zero.2 (lt_of_le_of_lt ?_ t)))
  have := mem_deep.1 (η.inv.pull_deep (mem_deep (n := n) (f := g - η.pull (f.map P.ring.subtype)).2 fun d k => by simp [e, k])) d k
  rw [map_sub, h.inv_pull, map_sub, sub_eq_zero] at this
  exact (congrArg P.v this).ge.trans ((h.inv.maps.pull l).coeff_le d)

variable (W) in
theorem exists_lifts [Finite α] [Nonempty α] (x : Problem V ι α) {j : ℕ} (j0 : 0 < j) : ∃ C, ∀ {P : QPlace} {y : Problem W ι α} {Y : Chart P y} {X : Chart P x} {σ σ₀ ψ q l},
    C < P.p → 0 < l → IsIsogeny Y X σ σ₀ ψ q j l → Lifts Y X σ q (fun _ => P.v P.p) (l / j) C := by
  obtain ⟨β, _, i, rep, inj, sec⟩ : ∃ (β : Type) (_ : Finite β) (i : α → β) (rep : β → α), Function.Injective (fun b => x.Λ.mkQ (x.site (rep b))) ∧
      ∀ a, x.Λ.mkQ (x.site (rep (i a))) = x.Λ.mkQ (x.site a) :=
    let f (a) := x.Λ.mkQ (x.site a)
    ⟨_, inferInstance, Set.rangeFactorization f, Set.rangeSplitting f, Set.comp_rangeSplitting f ▸ Subtype.val_injective (p := (· ∈ Set.range f)) |> show Function.Injective (f ∘ Set.rangeSplitting f) → _ from id, fun _ => Set.apply_rangeSplitting f _⟩
  have := Nonempty.map i ‹_›
  have V {j} (p : 0 < j) : ∃ n : ℕ, n = x.A.vol x.Λ (j • x.H) := ⟨_, Torus.finrank_Θ (x.ample.nsmul p).posDef (x.ample.nsmul p).even⟩
  obtain ⟨vol, v⟩ := V j0
  obtain ⟨_, v1⟩ := V one_pos
  obtain ⟨C, lift⟩ := exists_lift β ι vol
  have cc : C ≤ j * C + 2 := le_add_right (Nat.le_mul_of_pos_left _ j0)
  refine ⟨j * C + 2, @fun P y Y X σ σ₀ ψ q l big l0 h => ?_⟩
  have odd : P.p ≠ 2 := by omega
  obtain ⟨u, iu, reg⟩ := h.regular
  obtain ⟨z, ez⟩ := exists_pole X.X.toScheme (x.ample.nsmul one_pos) ⟨fun b => ⟨_, h.target (rep b)⟩, fun _ _ e => inj congr($e.1)⟩
  have hz (a) : (z.site (i a)).1 = x.Λ.mkQ (x.site a) := ez ▸ sec a
  obtain ⟨f₀, m₀, e₀⟩ := z.spec
  have mj : f₀ ^ j ∈ X.X.Θ (j • x.H) := by simpa only [grade_eq j0, one_smul] using grade_pow z.ample m₀ j
  let zx : Pole β X.X.toScheme (j • x.H) := ⟨x.ample.nsmul j0, z.site, z.inv ^ j, _, mj, by simp [← mul_pow, e₀]⟩
  obtain ⟨g₀, n₀, d₀⟩ := reg _ mj
  let sy : β ↪ tame y.Λ P.p := ⟨fun b => ⟨_, h.source (rep b)⟩, fun _ _ e => inj ((h.sites ..).1 congr($e.1))⟩
  have sx (b) : z.site b = ⟨_, h.target (rep b)⟩ := ez ▸ rfl
  have U (b) : IsUnit (g₀ (sy b)) := IsLocalHom.map_nonunit (f := MvPowerSeries.map P.res) _ ((congrArg IsUnit (d₀ (rep b))).mpr
    ((iu _).mul (((((IsUnit.of_mul_eq_one_right _ (sx b ▸ e₀ b)).pow j).map (MvPowerSeries.map σ₀)).map ψ.pull).map (MvPowerSeries.map P.res))))
  choose w ew using fun b => (U b).exists_left_inv
  let zy : Pole β Y.X.toScheme (l • y.H) := ⟨y.ample.nsmul l0, sy, w, _, n₀, ew⟩
  obtain ⟨_, -, -, vy, -⟩ := Y.X.exists_basis zy.ample
  obtain ⟨χ, Δ, D, eχ, eΔ, ord, H⟩ := lift (zx.tower v) (zy.tower vy) (σ := σ₀) (ψ := ψ) (Nat.cast_ne_zero.2 P.prime.ne_zero) h.unramified
    (by rw [Ne, CharP.cast_eq_zero_iff P.Res P.p, P.prime.dvd_factorial]; omega) (map_natCast ..) (fun f e => ext fun d => by
      have := P.res_eq_zero.1 congr(coeff d $(h.injective (((ψ.map_pull ..).symm.trans e).trans (map_zero _).symm)))
      exact P.res_eq_zero.2 (((h.v_eq _).symm.trans congr(P.v ($h.comm (coeff d f))).symm).trans_lt this)) (zx.generates v odd) (by
      rintro _ ⟨f, m, rfl⟩
      obtain ⟨g, k, e⟩ := reg f (by simpa using m)
      refine ⟨_, ⟨g, by simpa using k, rfl⟩, fun b => ?_⟩
      have a := congr(map P.res $(ew b))
      have c := congr((map P.res (ψ.pull (map σ₀ $(e₀ b)))) ^ j)
      have d : (g₀ (sy b)).map P.res = _ := d₀ (rep b)
      have e : (g (sy b)).map P.res = _ := e (rep b)
      simp only [Tower.red_apply, twist_apply, Pole.ratio_apply, pow_one, map_mul, map_one, zx, zy, d, e, Pi.pow_apply, map_pow, ← sx, one_pow] at a c ⊢
      linear_combination (ψ.pull ((f (z.site b)).map σ₀)).map P.res * ((w b).map P.res * u (rep b) * c - (ψ.pull ((z.inv b).map σ₀)).map P.res ^ j * a))
  have C0 : 0 < C := Nat.cast_pos.1 (bot_le.trans_lt (ord this.some))
  obtain ⟨B, lB, fg, one, gen⟩ := Chart.exists_generators z hz v1 odd
  obtain ⟨T, lT, U, lU, fT, fU, H⟩ := H (B ^ j) (((z.tower v1).pow_le lB j).trans (by
    rintro _ ⟨f, m, rfl⟩
    exact ⟨f, by simpa [grade_eq j0] using m, funext fun b => by simp [Pole.ratio_apply, zx]⟩)) (fg.pow j)
  have hy (a) : (zy.site (i a)).1 = y.Λ.mkQ (y.site a) := (h.sites ..).2 (sec a)
  obtain ⟨K, gen, rT, rU⟩ := (gen.and ((Chart.eventually_le_rational_of_fg zy hy l0 one_pos lT fT).and (Chart.eventually_le_rational_of_fg zy hy l0 C0 lU fU))).exists
  have aut := X.aut.map h.v_eq
  have sh (b) : Shape P.v q (fun _ => P.v P.p) (inCharts Y X σ (χ b)) := h.shape.of_near fun k => by
    simpa only [inCharts, Germ.comp_apply, Germ.comp_pull, map_sub] using Y.aut.maps.pull (Maps.pull_near (ψ := (χ b).map P.ring.subtype) (χ := ψ.map P.ring.subtype)
      (fun _ => le_map _) (fun _ => le_map _) (fun k => le_of_res h.unramified congr($(eχ b) k)) (aut.inv.maps k))
  have tw (a f) : Y.emb i a (twist σ₀ χ f) = (inCharts Y X σ (χ (i a))).pull ((X.emb i a f).map σ) := by
    simp only [inCharts, Germ.comp_pull, Chart.emb_apply, twist_apply, Germ.map_pull, aut.inv_pull, MvPowerSeries.map_map, h.comm]
  refine ⟨_, K, l, fun a => sh (i a), gen.mono fun n gen k => ?_⟩
  obtain ⟨m, lo, hi⟩ : ∃ m, j * m ≤ n ∧ n < j * (m + 1) := ⟨n / j, Nat.mul_div_le .., Nat.lt_mul_div_succ _ j0⟩
  refine ⟨1 * l + 1 * l * m + C * l * k, fun a => Y.emb i a ((g₀ ∘ sy) ^ (1 + m + C * k) * twist σ₀ χ z.inv ^ n * Δ ^ k), by omega, ?_, fun a ρ r R le r1 lt => ?_,
    gen.trans (Submodule.span_mono fun F ⟨g, f, mf, e⟩ => ⟨g, ?_⟩)⟩
  · push_cast; field_simp; norm_cast; nlinarith
  · have un {f g} (e : g * f = 1) := Cancels.unit R.le (Y.le_emb i a f) (Y.le_emb i a g) (by rw [← map_mul, e, map_one])
    obtain ⟨d, o, deg⟩ := X.aut.exists_unit h.unramified (ord (i a))
    simpa only [map_mul, map_pow, one_pow, one_mul] using (((un (f := g₀ ∘ sy) (g := w) (funext ew)).pow _).mul
      ((un ((map_mul (twist σ₀ χ) (f₀ ∘ z.site) z.inv).symm.trans ((congrArg _ (funext fun b => (mul_comm ..).trans (e₀ b))).trans (map_one _)))).pow n)).mul
      (((sh (i a)).cancels R (Y.le_emb i a Δ) ((IsBoundedOnPolydisc.map_iff h.v_eq).2 (X.le_emb i a D))
        (by rw [← tw, Y.emb_apply, Y.emb_apply, ← map_sub]; exact Y.aut.maps.pull (le_of_res h.unramified (eΔ _).symm))
        (d := d) ((h.v_eq _).trans o) (deg.trans_le cc) le r1 lt).pow k)
  obtain ⟨g, mg, dv⟩ := H (m + 1) k f (by rw [← pow_mul]; exact pow_le_pow_right' (a := B) one hi.le mf)
  rw [pow_succ'] at mg
  obtain ⟨G, mG, eG⟩ := Chart.mul_pow_le_numberFieldSections (by omega) (Nat.mul_pos C0 l0) (Chart.mul_pow_le_numberFieldSections (by omega) (by omega) rT rT m) rU k mg
  refine ⟨G, mG, fun a => ((Y.le_emb i a ((g₀ ∘ sy) ^ (1 + m + C * k))).one_mul
    (g := Y.emb i a (Δ ^ k * twist σ₀ χ f - g)) (Y.aut.maps.pull (le_of_dvd (pi_dvd_iff.1 dv (i a))))).neg.congr ?_⟩
  have o : (Y.emb i a w * Y.emb i a (g₀ ∘ sy)) ^ (1 + m + C * k) = 1 := by rw [← map_mul, show w * g₀ ∘ sy = 1 from funext ew, map_one, one_pow]
  simp only [map_sub, map_mul, map_pow, tw, e, eG, zy]
  generalize Y.jet _ a G = J
  linear_combination J * o

end SteinbergForms.Legs.Congr
