import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Presentation
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Equations.Isotropy

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology MeasureTheory Jets

variable {G : HaarGroup} {t τ : ℝ}

theorem Rotations.eventually_covered (p : 0 < t) {q : Profile G → Prop} (h : ∀ᶠ α in thin G, q α) : ∀ᶠ φ : Profile G in plateau G t,
    ∃ α η, q α ∧ 0 < η ∧ η ≤ t ∧ (∀ h, 0 < φ h → η ≤ α h) ∧ α.area ≤ 4 * η ^ 2 * φ.area / t ^ 2 := by
  obtain ⟨V, n, δ, d, h⟩ := Maass.eventually_thin.1 h
  filter_upwards [plateau_nhdsSet n, plateau_ne_zero, tendsto_area_plateau.eventually (lt_mem_nhds (half_lt_self (pow_pos p 2)))] with φ n z a
  have pos : 0 < volume.real (tsupport φ) := (div_pos_iff_of_pos_left (area_pos.2 z)).1 (a.trans' (by positivity))
  obtain ⟨O, l, o, lt⟩ := (tsupport φ).exists_isOpen_lt_of_lt (μ := volume) (.ofReal (2 * volume.real (tsupport φ)))
    ((ENNReal.lt_ofReal_iff_toReal_lt φ.hasCompactSupport.measure_ne_top).2 (lt_two_mul_self pos))
  obtain ⟨χ, -, s, one, le⟩ := (⊥ : Level G).exists_cutoff φ.hasCompactSupport (fun g k u m => by rwa [show u = 1 from m, mul_one])
    (inter_mem n (o.mem_nhdsSet.2 l))
  obtain ⟨η, e, e₁, e₂⟩ : ∃ η, 0 < η ∧ η ≤ t ∧ η ≤ δ := ⟨min t δ, by simp [p, d]⟩
  have app (g) : (η • χ) g = η * χ g := by simp [e.le]
  have eq (g) (k : φ g ≠ 0) : (η • χ) g = η := by rw [app, one g (subset_tsupport _ k), mul_one]
  refine ⟨η • χ, η, h _ ?_ (fun g k => (s (tsupport_smul_subset η χ (subset_tsupport _ k))).1) fun g => by grw [app, le g, mul_one, e₂],
    e, e₁, fun g k => (eq g k.ne').ge, ?_⟩
  · obtain ⟨g, k⟩ := DFunLike.ne_iff.1 z
    exact DFunLike.ne_iff.2 ⟨g, (eq g k).trans_ne e.ne'⟩
  · have k : volume.real (tsupport χ) ≤ 2 * volume.real (tsupport φ) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono fun g k => (s k).2).trans lt.le)
    have := χ.peak_nonneg
    rw [lt_div_iff₀ pos] at a
    grw [area_smul, max_eq_left e.le, le_div_iff₀ (by positivity), χ.area_le, peak_le.2 le, k]
    nlinarith [pow_pos e 2]

namespace Surface.Var
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)
  {q : JetPiece Ω} {R : Set Site} {Y A : Ω.Sub Unit} {ε : ℝ}

omit [IsRich Ω] in
variable (S) in
private theorem cells : ∀ᶠ E in plateau G t, S.IsCell E := ((plateau_support S.nhd_mem).and plateau_ne_zero).mono fun _ h => ⟨h.1, h.2⟩

theorem exists_boundedDeficitClass_on_compl_dist_lt (r : R.Countable) (a : v.field A) (o : On Rᶜ A) (p : 0 < ε) : ∃ B, v.BoundedDeficitClass B ∧ On Rᶜ B ∧ dist A B < ε := by
  obtain ⟨B, b, d⟩ := v.exists_boundedDeficitClass_dist_lt a p
  obtain ⟨g, e, o⟩ := exists_perm_off r o B
  exact ⟨_, v.boundedDeficitClass_perm b g, o, by rw [← e]; simpa [dist_eq_excess_add_excess] using d⟩

theorem exists_isCompl_off (r : R.Countable) (a : v.field A) (o : On Rᶜ A) : ∃ C, v.const C ∧ On Rᶜ C ∧ IsCompl A C := by
  obtain ⟨C, c, i⟩ := v.rich.exists_isCompl (v.field_le_overfield_const a)
  obtain ⟨g, e, o⟩ := exists_perm_off r o C
  exact ⟨_, v.const.perm_mem g c, o, .of_eq (by simpa [e] using congr(perm g $i.inf_eq_bot)) (by simpa [e] using congr(perm g $i.sup_eq_top))⟩

theorem zero_le_sizeAt (p : 0 < t) (f : q.In v.field.toClass) : 0 ≤ v.sizeAt t q :=
  have := plateau_neBot (G := G) p
  ge_of_tendsto (v.tendsto_sizeOn p f) ((cells S).mono fun _ e => v.sizeOn_nonneg e f.ker)

theorem in_act (y : v.field Y) (a : v.field A) (u : G) : JetPiece.In v.field.toClass ⟨v.act u Y, ⊥, v.act u A⟩ :=
  ⟨v.act.mem u y, Class.bot _, v.act.mem u a⟩

theorem sizeOn_act_le {E Y' A'} (e : S.IsCell E) (y : v.field Y) (a : v.field A) (y' : v.field Y') (a' : v.field A') (k : v.field q.ker) (u : G) :
    v.sizeOn E (⟨v.act u Y', ⊥, v.act u A'⟩ * q) ≤ v.sizeOn E (⟨v.act u Y, ⊥, v.act u A⟩ * q) + dist Y Y' + dist A A' := by
  refine (v.sizeOn_le (p := ⟨v.act u Y', ⊥, v.act u A'⟩ * q) (q := ⟨v.act u Y, ⊥, v.act u A⟩ * q) e (Class.sup _ (v.act.mem u a') k)
    (Class.sup _ (v.act.mem u a) k)).trans ?_
  have h := (excess_mono₃ le_rfl (le_sup_left (b := ⊥ ⊔ q.rel))).trans (excess_inf_right_le (v.act u Y') (v.act u Y) q.src)
  simp only [JetPiece.mul_src, JetPiece.mul_rel, JetPiece.mul_ker, excess_self₃]
  linarith [excess_sup_right_le (v.act u A) (v.act u A') q.ker, (v.act u).exc_apply_apply y' y, (v.act u).exc_apply_apply a a', excess_le_dist₂ A A', excess_le_dist₂ Y' Y, dist_comm Y Y']

variable {v}

theorem Turns.exists_le (h : v.Turns) : ∃ C : ℕ, ∀ {s t τ d c ρ : ℝ} {Y A : Ω.Sub Unit} {q : JetPiece Ω} {R : Set Site},
    0 < s → 0 < t → t + 3 * s ≤ τ → v.field Y → v.field A → On R Y → On R A → q.In v.field.toClass → q.In (On Rᶜ) → v.Deep q (t + 3 * s) τ d →
    0 ≤ d → (∃ᶠ E in plateau G t, ρ ≤ v.acts E Y A) → (∀ u, v.sizeAt τ (⟨v.act u Y, ⊥, v.act u A⟩ * q) ≤ c) →
      s ^ 2 * t ^ 2 * ρ * d ≤ 16 * ((τ / s) ^ C * τ ^ 6) * c := by
  obtain ⟨N, V, n, F, sub, many, turn⟩ := h
  refine ⟨N, fun {s t τ d c ρ Y₀ A₀ q R₀} ps pt le y₀ a₀ oY₀ oA₀ f o deep pd often all => ?_⟩
  have pτ : 0 < τ := by linarith
  have pc : 0 ≤ c := (v.zero_le_sizeAt pτ ((v.in_act y₀ a₀ 1).mul f)).trans (all 1)
  refine le_of_small (f := fun ε => s ^ 2 * t ^ 2 * (ρ - 5 * ε) * d) (g := fun ε => 16 * ((τ / s) ^ N * τ ^ 6) * (c + 4 * ε)) fun ε p => ?_
  obtain ⟨Q, lQ, cQ, oQ⟩ : ∃ Q ⊆ R₀ᶜ, Q.Countable ∧ q.In (On Q) := by
    obtain ⟨Q, l, c, o⟩ := On.exists_countable_family (X := ![q.src, q.rel, q.ker]) (S := R₀ᶜ) (by simp [Fin.forall_fin_succ, o.src, o.rel, o.ker])
    exact ⟨Q, l, c, o 0, o 1, o 2⟩
  obtain ⟨Y, y, oY, nY⟩ := v.exists_boundedDeficitClass_on_compl_dist_lt cQ y₀ (by sites) p
  obtain ⟨A, a, oA, nA⟩ := v.exists_boundedDeficitClass_on_compl_dist_lt cQ a₀ (by sites) p
  obtain ⟨C, k, oC, i⟩ := v.exists_isCompl_off cQ a.1 oA
  obtain ⟨R, lR, cR, oY, oA, oC⟩ : ∃ R ⊆ Qᶜ, R.Countable ∧ On R Y ∧ On R A ∧ On R C := by
    obtain ⟨R, l, c, o⟩ := On.exists_countable_family (X := ![Y, A, C]) (S := Qᶜ) (by simp [Fin.forall_fin_succ, oY, oA, oC])
    exact ⟨R, l, c, o 0, o 1, o 2⟩
  obtain ⟨φ, hφ, e, peak, sV, near, α, η, ⟨eα, sα, αY, αA⟩, pη, lη, cover, area⟩ := (often.and_eventually <| (cells S).and <| plateau_peak.and <|
    (plateau_support n).and <| (plateau_support (Metric.tendsto_nhds.1 ((v.act.continuous y.1).tendsto 1) ε p)).and <|
      Rotations.eventually_covered pt <| S.thin_isCell.and <| (thin_support n).and <|
        ((v.tendsto_acts_thin y.1).eventually (ge_mem_nhds p)).and ((v.tendsto_acts_thin a.1).eventually (ge_mem_nhds p))).exists
  have st := div_pos ps pt
  have pos := e.pos
  have inside (g) (h : 0 < ((s / t) • φ) g) : 0 < φ g := apply_pos.2 fun z => by simp [z] at h
  have eq : ((s / t) • φ).area = (s / t) ^ 2 * φ.area := by rw [area_smul, max_eq_left st.le]
  have e₁ : S.IsCell ((s / t) • φ) := ⟨(tsupport_smul_subset ..).trans e.1, area_pos.1 (by rw [eq]; positivity)⟩
  have frame (w : ℝ) {ψ} (e : S.IsCell ψ) {Z : Set Site} (z : Z.Countable) : ∃ T ∈ v.frames, w ≤ T.width ∧ S.Fits T ψ ∧ Disjoint T.sites Z ∧
      T ∈ F ∧ N * τ ≤ T.width ∧ S.Fits T α ∧ Disjoint T.sites Q := by
    obtain ⟨T, m, w, d⟩ := many (w ⊔ N * τ ⊔ (S.bound * ψ.peak ⊔ S.bound * α.peak)) _ (z.union cQ)
    simp only [sup_le_iff, Set.disjoint_union_right] at w d
    exact ⟨T, sub m, w.1.1, ⟨v.subset (sub m), e.1, w.2.1⟩, d.1, m, w.1.2, ⟨v.subset (sub m), eα.1, w.2.2⟩, d.2⟩
  obtain ⟨w, low⟩ := v.exists_le_excess_presents e₁ e y a k i p (fun u h => by
    have : dist (v.act u Y) (v.act 1 Y) < ε := near (subset_tsupport _ (inside u h).ne')
    grw [excess_le_dist₂, ← this, v.act.one_apply y.1]) oY oA oC
  obtain ⟨T, m, w, g, dT, hT⟩ := frame w e₁ cR
  obtain ⟨w', low⟩ := low T m w g dT
  obtain ⟨T', m', w', g', dT', hT'⟩ := frame w' e (T.countable.union cR)
  replace low := low T' m' w' g' dT'
  have off : T.sites ∪ T'.sites ∪ R ⊆ Qᶜ := Set.union_subset (Set.union_subset hT.2.2.2.subset_compl_right hT'.2.2.2.subset_compl_right) lR
  have unit := T.unit_pos
  have unit' := T'.unit_pos
  have pα := eα.pos
  have cU := v.const_presents (Y := Y) (A := A) m m' k
  have up (u : G) : v.sizeAt τ (v.equation T T' α (v.presents T T' Y A C) u u * q) ≤ T.unit * α.area * (T'.unit * α.area) * (c + 4 * ε) := by
    have := plateau_neBot (G := G) pτ
    have l := Set.subset_compl_comm.1 off
    have K {T} (m : T ∈ v.frames) : v.field (T.K (u • v.pt) α) := T.K_smul .. ▸ v.field_K m _
    refine le_of_tendsto_of_tendsto (v.tendsto_sizeOn pτ (.mul ⟨v.const_le cU, K m, K m'⟩ f))
      (((v.tendsto_sizeOn pτ ((v.in_act y₀ a₀ u).mul f)).add_const (4 * ε)).const_mul (T.unit * α.area * (T'.unit * α.area)))
      ((cells S).mono fun E e => ?_) |>.trans (by grw [all u])
    refine (v.sizeOn_presents_le e m m' hT.2.2.1 hT'.2.2.1 y.1 a.1 k i f.ker oY oA oC dT dT' ⟨On.mono oQ.1 l, On.mono oQ.2 l, On.mono oQ.3 l⟩ u).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith only [v.sizeOn_act_le e y₀ a₀ y.1 a.1 f.ker u, αY, αA, nY, nA]) (by positivity)
  have main := turn (φ := (s / t) • φ) (φ' := φ) ps pt le pη (by linarith only [lη, le, ps]) cQ f oQ deep (by simpa using ⟨hT, hT'⟩)
    (dT'.mono_right Set.subset_union_left).symm cU (On.mono (v.on_presents oY oA oC) off) v.presents_le
    (by simpa only [List.forall_mem_cons] using ⟨(tsupport_smul_subset ..).trans sV, sV, sα, by simp⟩) (by simp [peak, st.le, pt.ne']) peak.le
    (fun g h => cover g (h.elim (inside g) id)) up
  have r : ρ - 5 * ε ≤ v.acts φ Y A - 3 * ε := by linarith only [(abs_le.1 (v.abs_acts_sub_le e a₀ a.1 Y₀ Y)).2, hφ, nY, nA]
  rw [eq] at low
  grw [← low, ← r, area, area] at main
  refine le_of_mul_le_mul_left (a := T.unit * T'.unit * φ.area ^ 2 * η ^ 4 / t ^ 4) ?_ (by positivity)
  convert main using 1 <;> field_simp <;> ring

theorem Turns.isotropic (h : v.Turns) : v.Isotropic := by
  obtain ⟨C, h⟩ := h.exists_le
  intro t τ b pt lt lb
  have pτ := pt.trans lt
  obtain ⟨s, ps, l, lb⟩ : ∃ s > 0, t + 3 * s < τ ∧ ((t + 3 * s) / τ) ^ 2 < b := Eventually.exists_gt <|
    (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)).and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa))
  have K : 0 < 16 * ((τ / s) ^ C * τ ^ 6) := by positivity
  refine ⟨s ^ 2 * t ^ 2 * τ ^ 2 / (16 * ((τ / s) ^ C * τ ^ 6)), by positivity, fun {R Y A Y' A' ρ} y a y' a' oY oA oY' oA' pρ often ε p => ?_⟩
  have f : JetPiece.In v.field.toClass ⟨⊤, Y', A'⟩ := ⟨Class.top _, y', a'⟩
  have eq {E} (e : S.IsCell E) : v.sizeOn E ⟨⊤, Y', A'⟩ = v.leaves E Y' A' := by
    rw [sizeOn, top_sup_eq, v.acts_const_left e a' (Class.top _), leaves]
  obtain ⟨u, k⟩ : ∃ u, s ^ 2 * t ^ 2 * τ ^ 2 / (16 * ((τ / s) ^ C * τ ^ 6)) * ρ * (v.sizeAt τ ⟨⊤, Y', A'⟩ - b * exc ⊤ A') - ε <
      v.sizeAt τ (⟨v.act u Y, ⊥, v.act u A⟩ * ⟨⊤, Y', A'⟩) := by
    by_contra! all
    have pos : 0 < v.sizeAt τ ⟨⊤, Y', A'⟩ - b * exc ⊤ A' :=
      pos_of_mul_pos_right (p.trans_le (sub_nonneg.1 ((v.zero_le_sizeAt pτ ((v.in_act y a 1).mul f)).trans (all 1)))) (by positivity)
    have pa : 0 < t + 3 * s := by positivity
    have := plateau_neBot (G := G) pa
    have top : v.sizeAt (t + 3 * s) ⟨⊤, Y', A'⟩ ≤ exc ⊤ A' :=
      le_of_tendsto (v.tendsto_sizeOn pa f) ((cells S).mono fun E e => (eq e).trans_le (sub_le_self _ (v.acts_nonneg ..)))
    rw [div_pow, div_lt_iff₀ (by positivity)] at lb
    have k := h ps pt l.le y a oY oA f ⟨Class.top _, oY', oA'⟩ (.inl ⟨rfl, by grw [top]; nlinarith [exc_nonneg ⊤ A']⟩) (mul_pos (pow_pos pτ 2) pos).le often all
    generalize 16 * ((τ / s) ^ C * τ ^ 6) = x, v.sizeAt τ ⟨⊤, Y', A'⟩ - b * exc ⊤ A' = d at K k
    field_simp at k
    nlinarith only [k, mul_pos K p]
  refine ⟨u, ?_⟩
  filter_upwards [cells S, ((((v.tendsto_sizeOn pτ f).sub_const _).const_mul _).sub_const ε).eventually_lt (v.tendsto_sizeOn pτ ((v.in_act y a u).mul f)) k]
    with E e k
  have o := (v.act u).on a oA
  have x : exc ⊤ (v.act u A) = exc ⊤ A := by simpa using (v.act u).exc_apply_apply (X := ⊤) (Class.top _) a
  have m := v.acts_mul (R := Rᶜ) (N := ⊤) e a' (Class.top _) (v.act.mem u a) oY' oA' (Class.top _) (by rwa [compl_compl])
  have n := Maass.excess_inf_sup_of_on_compl₂ (Class.top _) o (Class.top _) oA'
  rw [eq e] at k
  simp only [pow_unit, inf_top_eq, x, sup_comm A'] at m n
  simp only [sizeOn, leaves, JetPiece.mul_src, JetPiece.mul_rel, JetPiece.mul_ker, inf_top_eq, bot_sup_eq, m, n] at k ⊢
  linarith only [k]

theorem Turns.addsOrders (h : v.Turns) : v.AddsOrders := by
  obtain ⟨C, h⟩ := h.exists_le
  refine ⟨(C + 6) + (2 * C + 9), fun {s t t' τ ρ ρ' R Y A Y' A'} ps l l' le y a y' a' oY oA oY' oA' pρ pρ' often often' => ?_⟩
  have pt := ps.trans_le l
  have pt' := ps.trans_le l'
  have pτ : 0 < τ := by linarith
  have f : JetPiece.In v.field.toClass ⟨Y', ⊥, A'⟩ := ⟨y', Class.bot _, a'⟩
  have eq {E} {A : Ω.Sub Unit} (e : S.IsCell E) (a : v.field A) (Y) : v.sizeOn E ⟨Y, ⊥, A⟩ = v.acts E Y A := by simp [sizeOn, v.acts_bot e a]
  obtain ⟨u, k⟩ : ∃ u, (s / τ) ^ ((C + 6) + (2 * C + 9)) * ρ * ρ' < v.sizeAt τ (⟨v.act u Y, ⊥, v.act u A⟩ * ⟨Y', ⊥, A'⟩) := by
    by_contra! all
    have low : ρ' ≤ v.sizeAt t' ⟨Y', ⊥, A'⟩ :=
      ge_of_tendsto_of_frequently (v.tendsto_sizeOn pt' f) (often'.mp ((cells S).mono fun E e h => h.trans (eq e a' _).ge))
    have k := h (s := s / 4) (d := s ^ 2 * ρ') (by positivity) pt (by linarith) y a oY oA f ⟨oY', Class.bot _, oA'⟩
      (.inr ⟨rfl, t', pt', by linarith, by gcongr⟩) (by positivity) often all
    have half : (s / τ) ^ (2 * C + 9) ≤ (1 / 2) ^ (2 * C + 9) := pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ pτ]; linarith) _
    grw [pow_add _ (C + 6), half, ← l] at k
    have e : 16 * ((τ / (s / 4)) ^ C * τ ^ 6) * ((s / τ) ^ (C + 6) * (1 / 2) ^ (2 * C + 9) * ρ * ρ') = (s / 4) ^ 2 * s ^ 2 * ρ * (s ^ 2 * ρ') / 2 := by
      simp only [pow_add, div_pow, pow_mul]; field_simp; norm_num; ring
    exact (k.trans_eq e).not_gt (half_lt_self (by positivity))
  have := plateau_neBot (G := G) pτ
  refine ⟨u, Eventually.frequently ?_⟩
  filter_upwards [cells S, (v.tendsto_sizeOn pτ ((v.in_act y a u).mul f)).eventually (le_mem_nhds k)] with E e k
  simpa [sizeOn, v.acts_bot e (Class.sup _ (v.act.mem u a) a')] using k

end Surface.Var
end SteinbergRankThree
