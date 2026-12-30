import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.StarIdeals

namespace SteinbergForms.HodgeMetricFramesVote

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Cell

variable {Ω : Lin} [Tensor Ω] {G : DimGroup} {O : Set G} {f g h k : Profile G} {b c ε θ : ℝ}

theorem exists_bump {K : Set G} (c : IsCompact K) (o : IsOpen O) (l : K ⊆ O) : ∃ χ : Profile G, tsupport χ ⊆ O ∧ K ⊆ interior {u | χ u = 1} := by
  obtain ⟨L, c, a, l⟩ := exists_compact_between c o l
  obtain ⟨M, d, b, l⟩ := exists_compact_between c o l
  obtain ⟨χ, one, zero, s, i⟩ := exists_continuous_one_zero_of_isCompact c isOpen_interior.isClosed_compl (Set.disjoint_compl_right_iff_subset.2 b)
  exact ⟨.ofFun χ (fun u => (i u).1) χ.continuous s,
    (closure_minimal (fun u (m : χ u ≠ 0) => interior_subset (not_not.1 fun n => m (zero n))) d.isClosed).trans l, a.trans (interior_mono one)⟩

theorem supp_simplex (f : Profile G) : (simplex f).supp ⊆ tsupport f := (supp_subset (simplex_le_cube f)).trans (supp_cube_subset f)

theorem exc_inf_sup_inf_le_mul_pow {R : Set Site} {A K : ℕ → Ω.Sub Unit} {T A₁ K₁ : Ω.Sub Unit} {m : ℝ} (oa : ∀ r, On Rᶜ (A r)) (ok : ∀ r, On Rᶜ (K r)) (ot : On R T)
    (o : On R A₁) (o' : On R K₁) (z : ∀ r, A r ≤ K 0) (l : A₁ ≤ T) (l' : K₁ ≤ T) (t : rk T ≤ c) (e : exc A₁ K₁ ≤ ε * c) (p : ε ∈ Set.Icc 0 1)
    (h : ∀ a r, exc (A a) (K r) ≤ m * ε ^ (a - r)) (a r) :
    exc (A (a - 1) ⊓ A₁ ⊔ A a ⊓ T) (K (r - 1) ⊓ K₁ ⊔ K r ⊓ T) ≤ 3 * c * m * ε ^ (a - r) := by
  have m₀ : 0 ≤ m := by simpa using (exc_nonneg ..).trans (h 0 0)
  have c₀ := (rk_nonneg T).trans t
  have e₀ := p.1
  obtain rfl | r₀ := r.eq_zero_or_pos
  · rw [excess_eq_zero₂.2 (by grw [z (a - 1), z a, l]; order)]; positivity
  have H {a' r' n} (l : n ≤ a' - r') : exc (A a') (K r') ≤ m * ε ^ n := (h a' r').trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one p.1 p.2 l) m₀)
  set Z := K (r - 1) ⊓ K₁ ⊔ K r ⊓ T
  have x : exc (A a ⊓ T) Z ≤ m * ε ^ (a - r) * c := by
    grw [excess_mono₃ le_rfl (le_sup_right : _ ≤ Z), excess_inf_indep (by sites) (by sites), h, t]; simp
  have y : exc (A (a - 1) ⊓ K₁) Z ≤ m * ε ^ (a - r) * c := by
    grw [excess_mono₃ le_rfl (le_sup_left : _ ≤ Z), excess_inf_indep (by sites) (by sites), H (n := a - r) (by omega), rk_mono l', t]; simp
  have w : exc (A (a - 1) ⊓ A₁) (K r ⊓ A₁ ⊔ A (a - 1) ⊓ K₁) ≤ m * ε ^ (a - r) * c := by
    grw [excess_inf_le_mul₂ (oa _) (ok _) o o', h, e, ← pow_le_pow_of_le_one p.1 p.2 (show a - r ≤ a - 1 - r + 1 by omega)]
    exacts [Eq.le (by ring), exc_nonneg ..]
  linarith [excess_sup_le₂ (A (a - 1) ⊓ A₁) (A a ⊓ T) Z, excess_triangle₄ (A (a - 1) ⊓ A₁) (K r ⊓ A₁ ⊔ A (a - 1) ⊓ K₁) Z,
    excess_sup_le₂ (K r ⊓ A₁) (A (a - 1) ⊓ K₁) Z, excess_eq_zero₂.2 (show K r ⊓ A₁ ≤ Z from le_sup_of_le_right (inf_le_inf_left _ l))]

variable [Complete Ω] {P : Type} [MulAction G P] {S : Variety Ω G P} {F : S.Ground} {W : Frame Ω G P} (X : Setup F) (𝓖 : Filter X.Y)

def Star.Generates (s : Star F W) (V : X.Y → Ω.Sub Unit) (k : Profile G) : Prop := ∀ f, S.Fits W (simplex (f + k)) → s.Moves X (f + k) (s.top X) f V

def Star.Vanishes (s : Star F W) (V : X.Y → Ω.Sub Unit) (h : Profile G) : Prop := ∀ f, S.Fits W (simplex (f + h)) → s.Moves X f V (f + h) (s.top X)

structure Star.LeafKernelForm (s : Star F W) (A K : X.Y → Ω.Sub Unit) (c ε : ℝ) (h k : Profile G) : Prop where
  top : X.Spanned s.size s.sites (s.top X)
  spanned : X.Spanned s.size s.sites A
  on (y) : On s.sites (K y)
  le : A ≤ s.top X ∧ K ≤ s.top X
  rk_le : rk s.space ≤ c * s.mass
  near : ∀ᶠ y in 𝓖, dist (A y) (K y) ≤ ε * (c * s.mass)
  generates : s.Generates X K k
  vanishes : s.Vanishes X K h

structure Star.Words (s : Star F W) (A K : ℕ → X.Y → Ω.Sub Unit) (c ε : ℝ) (h k : Profile G) (j : ℕ) : Prop where
  spanned (r) : X.Spanned s.size s.sites (A r)
  on (r y) : On s.sites (K r y)
  zero : A 0 = s.top X ∧ K 0 = s.top X
  anti : Antitone A ∧ Antitone K
  near : ∀ᶠ y in 𝓖, ∀ a r, max (exc (A a y) (K r y)) (exc (K a y) (A r y)) ≤ (3 * c) ^ j * s.mass * ε ^ (a - r)
  generates : s.Generates X (K j) (j • k)
  vanishes (r) : s.Vanishes X (K r) (r • h)

variable (W) in
def IsWeightedIdealBetween (ε b : ℝ) (h k : Profile G) : Prop := ∀ Z : Set Site, Z.Countable →
  ∃ (s : Star F W) (V : _), Disjoint Z s.sites ∧ s.size ≤ b ∧ s.Has X 𝓖 ε V ∧ s.Generates X V k ∧ s.Vanishes X V h

variable (W) in
def CanVote (θ b : ℝ) (h k : Profile G) : Prop := ∀ ε > 0, ∃ 𝓖, X.Likely θ 𝓖 ∧ IsWeightedIdealBetween W X 𝓖 ε b h k

variable {X 𝓖}

theorem IsWeightedIdealBetween.mono {𝓗} (v : IsWeightedIdealBetween W X 𝓖 ε b h k) (l : 𝓗 ≤ 𝓖) : IsWeightedIdealBetween W X 𝓗 ε b h k := fun Z z =>
  have ⟨s, V, d, size, ⟨a, b, c, A, p, q, n⟩, r⟩ := v Z z; ⟨s, V, d, size, ⟨a, b, c, A, p, q, l n⟩, r⟩

theorem Star.Words.succ {s t : Star F W} {A K A₁ K₁ j} (w : s.Words X 𝓖 A K c ε h k j) (v : t.LeafKernelForm X 𝓖 A₁ K₁ c ε h k) (p : ε ∈ Set.Icc 0 1) (d) :
    (s.mul t d).Words X 𝓖 (fun r => A (r - 1) ⊓ A₁ ⊔ A r ⊓ t.top X) (fun r => K (r - 1) ⊓ K₁ ⊔ K r ⊓ t.top X) c ε h k (j + 1) := by
  have o (r y) : On (s.sites ∪ t.sites) (K (r - 1) y ⊓ K₁ y ⊔ K r y ⊓ t.space) := by sites [w.on r y, w.on (r - 1) y, v.on y, t.on_space]
  have z : K 0 ⊓ K₁ ⊔ K 0 ⊓ t.top X = (s.mul t d).top X := by rw [w.zero.2]; exact sup_eq_right.2 (inf_le_inf_left _ v.le.2)
  refine ⟨fun r => ((w.spanned _).inf v.spanned d).sup ((w.spanned _).inf v.top d), o,
    ⟨by rw [w.zero.1]; exact sup_eq_right.2 (inf_le_inf_left _ v.le.1), z⟩,
    ⟨fun a b l => by beta_reduce; gcongr <;> exact w.anti.1 (by omega), fun a b l => by beta_reduce; gcongr <;> exact w.anti.2 (by omega)⟩,
    ?_, fun f m => ?_, fun r f m => ?_⟩
  · filter_upwards [w.near, v.near] with y n e a r
    have oa (r) := On.compl ((w.spanned r).on y) d.symm
    have ok (r) := On.compl (w.on r y) d.symm
    refine (max_le (exc_inf_sup_inf_le_mul_pow oa ok t.on_space (v.spanned.on y) (v.on y) (fun r => ?_) (v.le.1 y) (v.le.2 y) v.rk_le ((excess_le_dist₂ ..).trans e) p
      (fun a r => le_of_max_le_left (n a r)) a r) (exc_inf_sup_inf_le_mul_pow ok oa t.on_space (v.on y) (v.spanned.on y) (fun r => ?_) (v.le.2 y) (v.le.1 y) v.rk_le
        ((excess_le_dist₂ ..).trans ((dist_comm ..).trans_le e)) p (fun a r => le_of_max_le_right (n a r)) a r)).trans_eq (by rw [mul_mass]; ring)
    · rw [w.zero.2, ← w.zero.1]; exact w.anti.1 r.zero_le y
    · rw [w.zero.1, ← w.zero.2]; exact w.anti.2 r.zero_le y
  · rw [succ_nsmul', ← add_assoc] at m ⊢
    have := (w.generates _ m).mul (v.generates f (m.mono (simplex_mono fun u => le_add_of_nonneg_right (Divisor.nonneg ..)))) d
    exact this.mono this.on (o _) le_rfl le_sup_left
  · cases r with
    | zero => rw [zero_nsmul, add_zero]; exact .of_le (o 0) (fun _ => on_space _) z.le le_rfl
    | succ r =>
      refine .sup ?_ ((w.vanishes _ f m).mul (.refl fun _ => t.on_space) d)
      rw [succ_nsmul, ← add_assoc] at m ⊢
      exact (w.vanishes r f (m.mono (simplex_mono fun u => by simp))).mul (v.vanishes _ m) d

theorem exists_words (H : ∀ Z : Set Site, Z.Countable → ∃ (s : Star F W) (A K : _), Disjoint Z s.sites ∧ s.size ≤ b ∧ s.LeafKernelForm X 𝓖 A K c ε h k)
    (p : ε ∈ Set.Icc 0 1) {Z : Set Site} (z : Z.Countable) (j : ℕ) :
    ∃ (s : Star F W) (A K : _), Disjoint Z s.sites ∧ s.size ≤ j * b ∧ s.Words X 𝓖 A K c ε h k j := by
  induction j with
  | zero =>
    let A (r : ℕ) : X.Y → Ω.Sub Unit := if r = 0 then ⊤ else ⊥
    have s (r) : X.Spanned 0 ∅ (A r) := by cases r; exacts [X.spanned_top, X.spanned_bot]
    have a : Antitone A := antitone_nat_of_succ_le fun _ => bot_le
    refine ⟨.one F W, A, A, by simp, by simp, s, fun r => (s r).on, ⟨rfl, rfl⟩, ⟨a, a⟩, .of_forall fun y a r => ?_,
      fun f _ => .of_le (s 0).on (s 0).on le_rfl (by simp), fun r f _ => ⟨(s r).on, (s 0).on, by cases r <;> simp [A]⟩⟩
    cases a <;> cases r <;> simp [A, p.1, exc]
  | succ j ih =>
    obtain ⟨s, A, K, d, l, w⟩ := ih
    obtain ⟨t, A₁, K₁, e, l', v⟩ := H _ (z.union s.countable)
    rw [Set.disjoint_union_left] at e
    exact ⟨s.mul t e.2, _, _, d.union_right e.1, by rw [Star.mul_size]; push_cast; linarith, w.succ v p _⟩

open scoped Pointwise in
theorem Setup.Chow.exists_leafKernelForm (H : X.Chow θ) (o : IsOpen O) (l : tsupport h ⊆ O) (n : O ⊆ S.nhd) : ∃ k : Profile G, tsupport k ⊆ O ∧ ∃ c > 0, ∀ ε > 0,
    ∃ b ≥ 0, ∀ W ∈ F.frames, ∃ᶠ t : ℝ in 𝓝[>] 0, ∃ 𝓖, X.Likely θ 𝓖 ∧ ∀ h' ≤ t • h, ∀ k' ≥ t • k, ∀ Z : Set Site, Z.Countable →
      ∃ (s : Star F W) (A K : _), Disjoint Z s.sites ∧ s.size ≤ t * b ∧ s.LeafKernelForm X 𝓖 A K c ε h' k' := by
  obtain ⟨B, i, l, -⟩ := (simplex h).exists_outside (o.mem_nhdsSet.2 ((supp_simplex h).trans l)) one_pos
  obtain ⟨χ, s, one⟩ := exists_bump B.isCompact_supp o l
  obtain ⟨V, v, one⟩ := compact_open_separated_mul_left B.isCompact_supp isOpen_interior one
  obtain ⟨α, z, margin, small⟩ := (thin_ne_zero.and (i.margin_left.and (thin_support (inter_mem S.nhd_mem (inv_mem_nhds_one _ v))))).exists
  obtain ⟨p, p₀, peak⟩ : ∃ p > 0, ∀ i, (α.peak ⊔ B.peak) i ≤ p := ⟨‖α.peak ⊔ B.peak‖ + 1, by positivity, fun i => (Width.le_norm _ i).trans (by simp)⟩
  obtain ⟨w, H, wide⟩ := ((H B (l.trans n)).and_eventually (eventually_ge_atTop (S.bound * p))).exists
  have b₀ := S.bound_pos
  have w₀ := (mul_pos b₀ p₀).trans_le wide
  have a₀ := area_pos.2 z
  refine ⟨(15 * p) • χ, (tsupport_mul_subset_right (f := fun _ => _)).trans s, w ^ (2 * G.m) / α.area, by positivity, fun ε e => ?_⟩
  obtain ⟨b, H⟩ := H ε e
  refine ⟨max b w, by positivity, fun W mem => (H.and_eventually (Ioo_mem_nhdsGT (div_pos W.width_pos.least w₀))).mono ?_⟩
  rintro t ⟨⟨T, m, width, R, A, 𝓖, c, a, le, likely, near⟩, t₀, t₁⟩
  refine ⟨𝓖, likely, fun h' hh k' hk Z cz => ?_⟩
  obtain ⟨R', sub, c, top⟩ := X.spanned_const (F.const_space m) (c.union T.countable)
  obtain ⟨g, d⟩ := Site.exists_disjoint c (cz.union W.countable)
  rw [Set.disjoint_union_left] at d
  rw [Set.union_subset_iff] at sub
  have m' := F.move_mem m g
  have fits {ψ : Cell G} (s : ψ.supp ⊆ S.nhd) (l : ψ.peak ≤ α.peak ⊔ B.peak) : S.Fits (T.move g) (t • ψ) :=
    ⟨F.subset m', (supp_smul_subset ..).trans s, fun i => by
      simp only [Cell.peak_smul, Frame.move_width, width, Pi.smul_apply, smul_eq_mul, max_eq_left t₀.le]; grw [mul_left_comm, l i, peak i, wide]⟩
  have fa := fits (fun _ m => (small m).1) le_sup_left
  have fb := fits (l.trans n) le_sup_right
  have fw := fa.of_width_le (F.subset mem) fun i => by simpa [width] using ((lt_div_iff₀ w₀).1 t₁).le.trans (W.width.least_le i)
  have sub' : (T.move g).sites ⊆ g '' R' := Set.image_mono sub.2
  have z' : t • α ≠ 0 := area_pos.1 (by simp [t₀, t₀.le, a₀])
  have le₁ : t * b ≤ t * max b w := by grw [← le_max_left]
  let s := Star.leaf (b := t * max b w) m' fa z' (by simp [width, t₀]) (c.image g) sub' d.2
  have rank : rk T.space = w ^ (2 * G.m) / α.area * s.mass := by simp [s, T.rk_space, width, t₀.le]; field_simp; ring
  have on (y) : On s.sites ((T.move g).K (X.pt y) (t • B)) := On.mono (Frame.on_K ..) sub'
  refine ⟨s, _, _, d.1, le_rfl, (top.move g).mono s.size_nonneg le_rfl, (a.mono le₁ sub.1).move g, on,
    ⟨fun y => (perm g).mono (le y), fun y => Frame.K_le ..⟩, by rw [← rank]; simp [s], by rw [← rank]; simpa using near,
    fun f k => ⟨fun _ => s.on_space, on, fun y => ?_⟩, fun f k => ⟨on, fun _ => s.on_space, fun y => ?_⟩⟩
  · refine X.generates y mem m' k fb fw fa (d.2.mono_right sub') (simplex_mono fun u => by simp) fun u v x y a q => ?_
    have e : χ u = 1 := interior_subset (s := {u | χ u = 1}) (one ⟨v⁻¹, (small (supp_smul_subset _ _ x)).2, _, supp_smul_subset _ _ y, by simp⟩)
    have big : t * (15 * p) ≤ k' u := by simpa [e, t₀.le, p₀.le] using hk u
    have up (i) : ((t • α).peak ⊔ (t • B).peak) i ≤ t * p := by simpa [t₀.le, t₀] using peak i
    have low (i) : 0 < ((t • α).peak ⊔ (t • B).peak) i := lt_sup_of_lt_left (Cell.peak_pos.2 z' i)
    obtain ⟨x, y⟩ : 0 ≤ a ∧ a 0 + a 1 ≤ f u := q.elim (by simp [·]) fun q => ⟨q.1.le, q.2.le⟩
    refine ⟨fun i => add_pos_of_nonneg_of_pos (x i) (mul_pos (by simp) (low i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Divisor.add_apply]; linarith [up 0, up 1, low 0]
  · refine S.le_D_sup fw fa (d.2.mono_right sub') k _ ((margin.smul t).mono le_rfl ((simplex_add_sub_le ..).trans ?_) le_rfl)
    refine Cell.le_def.2 fun u a q => Cell.mem_smul.2 ⟨t₀, fun i => div_pos (q.1 i) t₀, ?_⟩
    simpa [← add_div, div_lt_iff₀' t₀, t₀.le] using q.2.trans_le (hh u)

theorem Setup.Chow.exists_majority_profile (H : X.Chow θ) (o : IsOpen O) (l : tsupport h ⊆ O) (n : O ⊆ S.nhd) :
    ∃ k : Profile G, tsupport k ⊆ O ∧ ∃ b ≥ 0, ∀ W ∈ F.frames, ∀ σ > (0 : ℝ), CanVote W X θ (σ * b) (σ • h) (σ • k) := by
  obtain ⟨k, s, c, c₀, H⟩ := H.exists_leafKernelForm o l n
  obtain ⟨δ, d₀, d⟩ := exists_pos_mul_lt one_pos ((3 * c) ^ 3 + 1)
  have q₀ : 0 < (3 * c) ^ 3 * δ := by positivity
  obtain ⟨b, b₀, H⟩ := H δ d₀
  refine ⟨(6 : ℝ) • k, (tsupport_mul_subset_right (f := fun _ => _)).trans s, 6 * b, by positivity, fun W m σ p ε e => ?_⟩
  obtain ⟨N, small⟩ := exists_pow_lt_of_lt_one e (show (3 * c) ^ 3 * δ < 1 by linarith)
  obtain ⟨t, ⟨𝓖, likely, H⟩, t₀, t₁⟩ := ((H W m).and_eventually (Ioo_mem_nhdsGT (show 0 < σ / (N + 1) by positivity))).exists
  refine ⟨𝓖, likely, fun Z z => ?_⟩
  rw [lt_div_comm₀ t₀ (by positivity)] at t₁
  obtain ⟨r, big, lo, hi⟩ : ∃ r : ℕ, N < r ∧ σ / t ≤ r ∧ r ≤ 2 * (σ / t) :=
    ⟨_, Nat.lt_ceil.2 (by linarith), Nat.le_ceil _, Nat.ceil_le_two_mul (by linarith [N.cast_nonneg (α := ℝ)])⟩
  have r₀ : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  rw [← mul_div_assoc, le_div_iff₀ t₀] at hi
  obtain ⟨s, A, K, d, size, w⟩ := exists_words (H ((σ / r) • h) (fun u => by simp only [Divisor.smul_apply]; grw [(div_le_comm₀ t₀ r₀).1 lo]; simp)
    ((2 * σ / r) • k) fun u => by simp only [Divisor.smul_apply]; grw [(le_div_iff₀' r₀).2 hi]; simp) ⟨d₀.le, by linarith⟩ z (3 * r)
  have on (y) : On s.sites ((A (2 * r) ⊓ K r ⊔ K (3 * r)) y) := Class.sup _ (Class.inf _ ((w.spanned _).on y) (w.on ..)) (w.on ..)
  have le : A (2 * r) ⊓ K r ⊔ K (3 * r) ≤ K r := sup_le inf_le_right (w.anti.2 (by omega))
  have m₀ := s.mass_pos
  refine ⟨s, _, d, by push_cast at size; nlinarith, ⟨w.zero.1 ▸ w.spanned 0, on, le.trans ((w.anti.2 r.zero_le).trans w.zero.2.le), _, w.spanned (2 * r),
    (w.anti.1 (Nat.zero_le _)).trans w.zero.1.le, w.near.mono fun y n => ?_⟩, ?_, ?_⟩
  · have n (a b) (e : a - b = r) := (n a b).trans (b := _) (c := ε * s.mass) <| by
      grw [e, mul_right_comm, pow_mul, ← mul_pow, pow_le_pow_of_le_one q₀.le (by linarith) big.le, small]
    exact ⟨.near_of_excess_le_mul_mass ((w.spanned _).on y) (on y) (((excess_mono₃ le_rfl le_sup_left).trans (excess_inf_le₂ ..)).trans
        (by simpa using le_of_max_le_left (n (2 * r) r (by omega)))),
      .near_of_excess_le_mul_mass (on y) ((w.spanned _).on y) ((excess_sup_le₂ ..).trans
        (by simpa [excess_eq_zero₂.2 inf_le_left] using le_of_max_le_right (n (3 * r) (2 * r) (by omega))))⟩
  · rw [show σ • (6 : ℝ) • k = (3 * r) • (2 * σ / r) • k by ext u; simp [p.le, show 0 ≤ 2 * σ / r by positivity]; field_simp; ring]
    exact fun f k => (w.generates f k).mono (fun _ => s.on_space) on le_rfl le_sup_right
  · rw [show σ • h = r • (σ / r) • h by ext u; simp [p.le, show 0 ≤ σ / r by positivity]; field_simp]
    exact fun f k => (w.vanishes r f k).mono on (fun _ => s.on_space) le le_rfl

theorem exists_monomials {I : Type} [DecidableEq I] {b : I → ℝ} {h k : I → Profile G} (H : ∀ i, IsWeightedIdealBetween W X 𝓖 ε (b i) (h i) (k i)) (t : Finset I) (e : 0 ≤ ε)
    {Z : Set Site} (z : Z.Countable) : ∃ (s : Star F W) (V : Finset I → _), Disjoint Z s.sites ∧ s.size ≤ ∑ i ∈ t, b i ∧ (∀ u, s.Has X 𝓖 (#t * ε) (V u)) ∧
      V ∅ = s.top X ∧ ∀ u v f g, S.Fits W (simplex (f + ∑ i ∈ t ∩ (u \ v), h i)) → g + ∑ i ∈ t ∩ (v \ u), k i ≤ f + ∑ i ∈ t ∩ (u \ v), h i →
        s.Moves X f (V u) g (V v) := by
  induction t using Finset.induction with
  | empty =>
    have h := Star.Has.of_spanned (s := .one F W) (𝓖 := 𝓖) (ε := #(∅ : Finset I) * ε) X.spanned_top (by simp)
    exact ⟨_, _, by simp, by simp, fun _ => h, rfl, fun u v f g _ l => .of_le h.on h.on le_rfl (by simpa using l)⟩
  | insert a t n ih =>
    obtain ⟨s, V, d, l, has, top, ih⟩ := ih
    obtain ⟨r, U, d', l', has', gen, van⟩ := H a _ (z.union s.countable)
    rw [Set.disjoint_union_left] at d'
    have one := Star.Has.of_spanned (𝓖 := 𝓖) has'.spanned e
    refine ⟨s.mul r d'.2, fun u => V u ⊓ if a ∈ u then U else r.top X, d.union_right d'.1, by rw [sum_insert n, add_comm]; exact add_le_add l l',
      fun u => by rw [card_insert_of_notMem n, Nat.cast_succ, add_one_mul]; exact (has u).mul (by split <;> assumption) _, by simp [top]; rfl,
      fun u v f g m l => ?_⟩
    by_cases x : a ∈ u <;> by_cases y : a ∈ v <;>
      simp only [x, y, n, insert_inter_of_mem, insert_inter_of_notMem, Finset.mem_sdiff, Finset.mem_inter, sum_insert, ↓reduceIte, not_true, not_false_iff,
        and_false, false_and, and_self, ← add_assoc] at m l ⊢
    · exact (ih u v f g m l).mul (.refl has'.on) _
    · exact (ih u v _ g m l).mul' (van f (m.mono (simplex_mono fun u => le_add_of_nonneg_right (Divisor.nonneg ..)))) _
    · exact (ih u v f _ m l).mul (gen g (m.mono (simplex_mono (le_trans (fun u => le_add_of_nonneg_right (Divisor.nonneg ..)) l)))) _
    · exact (ih u v f g m l).mul (.refl one.on) _

end SteinbergForms.HodgeMetricFramesVote
