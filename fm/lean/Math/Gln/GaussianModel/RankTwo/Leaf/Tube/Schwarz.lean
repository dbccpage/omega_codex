import Gln.GaussianModel.RankTwo.Leaf.Tube.LongLeaves
import Gln.GaussianModel.RankTwo.Leaf.Tube.ValueLengths
import Gln.GaussianModel.RankTwo.Leaf.Tube.DiscIntegralPolynomials

noncomputable section
namespace RankTwoForms.Leaf.Tube
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Lattices ValuedField MeasureTheory

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {ι : Type} [Finite ι] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {V : Place 𝓛.toFunctions K}
  {H : Heights 𝓛.toFunctions} {O : Origin V} {A : Pt → F.Sub ι} {P P' : Ultrafilter Pt} {M Z : K.Mod ι} {d o δ c ε : ℝ} {t t' : ℚ}

theorem length_inf_le (Y Y' : F.Sub ι) (p : 0 ≤ d) (l : twist d M ≤ Z) (w : M ≲ ball 0) (θ) :
    V.length A P (M ⊓ sub (V.emb Y)) Z θ ≤ V.length A P (M ⊓ sub (V.emb Y')) Z θ + d * dist Y Y' := by
  have this (Y) := V.tendsto_length A P (M ⊓ sub Y) Z θ (inf_le_left.trans_within ⟨d, l⟩)
  refine le_of_tendsto_of_tendsto' (this _) ((this _).add_const _) fun z => ?_
  grw [len_inf_sub_le _ (V.emb Y') p (le_sup_of_le_left l) w, excess_le_dist₂]; simp

theorem short_le_short (f : 𝓛.Fn A) (Y Y' : F.Sub ι) (p : 0 ≤ o) (θ) : O.short A Y o θ ≤ O.short A Y' o θ + o * dist Y Y' := by
  refine le_of_tendsto_of_tendsto (tendsto_ultrafilterLimitMean _ _ (.of_mem (length_div_mem O Y f p θ)))
    ((tendsto_ultrafilterLimitMean _ _ (.of_mem (length_div_mem O Y' f p θ))).add_const _) ?_
  filter_upwards [O.le (eventually_gt_atTop 0)] with t (n : 0 < t)
  simp only [lat, inf_comm _ (ball 0)]
  grw [length_inf_le (d := o * t) Y Y' (by positivity) (by simp) .rfl]
  apply le_of_eq; field_simp

theorem continuous_length_inf (f : 𝓛.Fn A) (g : (P : Filter Pt) ≤ generic) {Y : Angle → F.Sub ι} (c : Continuous Y) (l : M ≲ Z) (w : M ≲ ball 0) :
    Continuous fun θ => V.length A P (M ⊓ sub (V.emb (Y θ))) Z θ := by
  obtain ⟨d, p, k⟩ := l.exists_pos
  exact (continuous_prod_of_continuous_lipschitzWith (fun x : F.Sub ι × Angle => V.length A P (M ⊓ sub (V.emb x.1)) Z x.2) _
    (fun Y => V.continuous_length f g (M ⊓ sub (V.emb Y)) Z (inf_le_left.trans_within l)) fun θ => .of_le_add_mul' d fun Y Y' => length_inf_le Y Y' p.le k w θ).comp
    (c.prodMk continuous_id)

structure Discs (V : Place 𝓛.toFunctions K) (A : Pt → F.Sub ι) (P P' : Ultrafilter Pt) (L M : K.Mod ι) (v d : ℝ) : Prop where
  le : L ≤ M
  ge : twist (v * d) M ≤ L
  outer (θ) : ∀ᶠ z in P, L ≤ twist ((v - 1) * d) M ⊔ sub (V.emb (A (z + (θ, 0))))
  inner (θ) : ∀ᶠ z in P', twist d M ≤ L ⊔ sub (V.emb (A (z + (θ, 0))))

theorem Discs.le_rise {T : Term F K ι} {v k : ℝ} (h : Discs V A P P' T.L T.M v d) (f : 𝓛.Fn A) (g : (P : Filter Pt) ≤ generic)
    (g' : (P' : Filter Pt) ≤ generic) (p : 0 ≤ d) (n : 1 ≤ v) (e : T.o = v + k - 1) (θ) :
    V.length A P' (T.M ⊓ sub (V.emb T.Y)) (twist (k * d) T.M) θ ≤ T.rise A V P P' d θ + (k + 1) * d * target A := by
  have ⟨m, m'⟩ := T.lattice_M
  have ⟨l, l'⟩ := T.lattice_L
  have o := T.nonneg
  have s : span T.M = ⊤ := by simpa using m'.span_le
  have r := (V.tendsto_target f).comp (Leaf.tendsto_add (θ, 0))
  have a : (v - 1) * d * target A ≤ V.length A P T.M T.L θ :=
    le_of_tendsto_of_tendsto ((r.mono_left g).const_mul _) (V.tendsto_length A P T.M T.L θ) ((h.outer θ).mono fun z h =>
      (s ▸ len_twist_values T.M _ (mul_nonneg (sub_nonneg.2 n) p) m).ge.trans (len_mono_right _ (sup_le h le_sup_right) (by within)))
  have b : V.length A P' T.M (T.inner V d) θ + V.length A P' (T.M ⊓ sub (V.emb T.Y)) (twist (k * d) T.M) θ ≤ (v * d + k * d) * target A := by
    unfold Term.inner
    refine le_of_tendsto_of_tendsto ((V.tendsto_length A P' _ _ θ (by within)).add (V.tendsto_length A P' _ _ θ (by within))) ((r.mono_left g').const_mul _)
      ((h.inner θ).mono fun z i => ?_)
    dsimp only [Function.comp]
    generalize V.emb (A _) = B at i ⊢
    rw [← s, ← len_twist_values T.M B (by nlinarith), len_eq_of_le_left (X := T.M) (Y := twist (v * d) (T.M ⊓ sub (V.emb T.Y)))
      ((twist_le _ (by positivity)).trans inf_le_left) (twist (v * d + k * d) T.M ⊔ sub B), ← len_twist (v * d) (T.M ⊓ sub (V.emb T.Y)) (twist (k * d) T.M ⊔ sub B)]
    refine add_le_add (len_mono_right _ (sup_le ?_ (sup_le ?_ le_sup_right))) (by simp [twist_twist])
    · grw [Hom.map_inf, twist_sub, h.ge]; exact le_sup_of_le_left le_sup_left
    · grw [show v * d + k * d = T.o * d + d by rw [e]; ring, ← twist_twist, i, Hom.map_sup, twist_sub]; exact sup_le_sup_right le_sup_right _
  have := V.length_nonneg A P' (T.inner V d) T.M θ (by unfold Term.inner; within)
  rw [Term.rise, V.exponent_of_le A P h.le, Place.exponent]; linarith

theorem schwarz_of_discs (S : Sheets H O) {L M : K.Mod ι} (m : M ≲ ball 0 ∧ ball 0 ≲ M) (l : L ≲ ball 0 ∧ ball 0 ≲ L) {v k : ℝ} (n : 1 ≤ v) (z : 0 ≤ k)
    (a : S.critical < t) (b : t < t') : ∃ C, ∀ {A δ c e} {Y : Angle → F.Sub ι}, 𝓛.Fn A → H.Near A δ c →
    Discs V A (S.point t) (S.point t') L M v (t' - t) → Continuous Y → (∀ θ, O.short A (Y θ) (v + k - 1) θ ≤ e) →
    ∫ θ, V.length A (S.point t') (M ⊓ sub (V.emb (Y θ))) (twist (k * (t' - t)) M) θ / (t' - t) ≤ c + C * δ + e - (v - 2) * target A := by
  have o : 0 ≤ v + k - 1 := by linarith
  have d : (0 : ℝ) < t' - t := by simpa
  have g (t) := (S.over t).generic
  let T (Y) : Term F K ι := ⟨M, L, Y, _, o, m, l⟩
  obtain ⟨D, deep⟩ := (eventually_deep (T ⊥)).exists
  replace deep (Y) : (T Y).Deep D := ⟨deep.1, deep.2, deep.3⟩
  obtain ⟨C, h⟩ := S.inside_near ι D a b
  refine ⟨C, fun {A δ c e Y} f near discs y short => le_of_forall_pos_le_add fun η p => ?_⟩
  obtain ⟨ξ, q, u⟩ := exists_pos_mul_lt p (v + k - 1 + k)
  obtain ⟨s, net⟩ := isCompact_univ.elim_finite_subcover (fun i => Y ⁻¹' Metric.ball (Y i) ξ) (fun _ => Metric.isOpen_ball.preimage y)
    fun θ _ => Set.mem_iUnion.2 ⟨θ, by simpa⟩
  replace net (θ) : ∃ i : s, dist (Y θ) (Y i) < ξ := by simpa using net (Set.mem_univ θ)
  have : Nonempty s := (net 0).nonempty
  replace h := h (fun i : s => T (Y i)) (fun _ => deep _) f near
  have r : 0 < t - S.critical + (0 : ℕ) := by simpa
  have w := V.continuous_exponent f (g t) M (ball 0) m
  have w' := continuous_laplace (p := V.p) r w
  have x := continuous_length_inf (V := V) f (g t') y (within_twist (k * (t' - t)) M) m.1
  replace h := (integral_circle_mono (f := fun θ => V.length A (S.point t') (M ⊓ sub (V.emb (Y θ))) (twist (k * (t' - t)) M) θ / (t' - t) +
    ((v - 2) * target A - e - η) - laplace V.p 0 (t - S.critical) (V.exponent A (S.point t) M (ball 0)) θ) (fun θ => ?_) (by fun_prop)
    (continuous_max fun i : s => (((Steady.order O D).continuous ⟨_, deep (Y i)⟩ f).add
      (((Steady.rise (V := V) (g t) (g t') d.le D).continuous ⟨_, deep (Y i)⟩ f).div_const (t' - t))).sub w')).trans h
  · rw [integral_sub (integrable_circle _) (integrable_circle _), integral_add (integrable_circle _) (integrable_const _), integral_laplace r w,
      integral_const, volume_circle, one_smul] at h
    linarith
  obtain ⟨i, c⟩ := net θ
  replace c := c.le
  refine Finite.le_ciSup_of_le i (sub_le_sub_right ?_ _)
  have := short_le_short (O := O) f (Y i) (Y θ) o θ
  grw [dist_comm, c, short θ] at this
  grw [length_inf_le (d := k * (t' - t)) (Y θ) (Y i) (by positivity) le_rfl m.1, c, discs.le_rise (T := T (Y i)) f (g t) (g t') d.le n rfl θ]
  simp only [Pi.add_apply, Term.order, add_div, mul_right_comm _ (t' - t : ℝ), mul_div_cancel_right₀ _ d.ne']
  linarith

variable (𝒜) in
def withPolys (v : ℕ) (ε : ℝ) (A : Pt → F.Sub Unit) (z : Pt) : F.Sub (Fin v) := 𝒜.zeros v z.2 ε ⊔ (A z).pow (Fin v)

variable (X : Marked 𝓛) (g : G) {v : ℕ}

theorem fn_withPolys {A : Pt → F.Sub Unit} (f : 𝓛.Fn A) (v) (e : 0 < ε) : 𝓛.Fn (withPolys 𝒜 v ε A) := by
  unfold withPolys; simp only [← reindex_times]
  exact ⟨_, 𝓛.comap _ (fn_times (𝓛.poly v e) f).choose_spec⟩

theorem target_withPolys (e : ε ∈ Set.Icc (0 : ℝ) v) : target (withPolys 𝒜 v ε (X.fn g)) = ε * X.r g := by
  rw [target, rank_eq ((((X.tendsto_rk g).const_sub 1).const_mul ε).const_sub (v : ℝ) |>.congr fun z => ?_)]
  · simp
  rw [withPolys, rk_sup_pow (On.indep (on_zeros ..) (X.on_fn g z) X.disjoint), rk_zeros 𝒜 _ e]; simp; ring

theorem near_withPolys (h : H.Near (X.fn g) δ c) (e : 0 < ε) (l : ε ≤ v) : H.Near (withPolys 𝒜 v ε (X.fn g)) (ε * δ) (ε * ((X.r g + δ) * v + c)) := by
  obtain ⟨B, U, -, u, o, f, d, h⟩ := h.exists_off X.countable 𝒜.countable X.disjoint (X.on_fn g)
  refine ⟨_, fn_withPolys f v e, d.mono fun z d => ?_, ?_⟩
  · have r {B : F.Sub Unit} (o : On 𝒜.sitesᶜ B) := rk_sup_pow (On.indep_compl (on_zeros 𝒜 v z.2 ε) o)
    have a := On.compl (X.on_fn g z) X.disjoint
    have b := On.compl (o z) u
    grw [← d]
    simp only [withPolys, dist_eq_two_mul_excess, exc, ← sup_sup_distrib_left, ← pow_sup, r a, r b, r (Class.sup _ a b), rk_zeros 𝒜 _ ⟨e.le, l⟩, Nat.card_fin]
    linarith
  have p := Heights.Near.target_mem (X.fn_fn g) f d
  have : target (fun z => 𝒜.zeros v z.2 ε) = ε := by rw [target, rank_eq (r := v - ε)] <;> simp [rk_zeros 𝒜 _ ⟨e.le, l⟩]
  unfold withPolys; simp only [← reindex_times]
  refine (H.comap _ (fn_times (𝓛.poly v e) f)).trans ((H.mul (𝓛.poly v e) f (fun _ => on_zeros ..) fun z => On.compl (o z) u).trans ?_)
  have q := p.1
  grw [this, H.poly v e, p.2, h, X.target_fn]; linarith

variable (V) {I : K.Mod Unit}

theorem smul_polyLat_within (w : I ≲ ball 0 ∧ ball 0 ≲ I) (o : Lies 𝒜.sitesᶜ I) (v t) : I • V.polyLat v t ≲ ball 0 ∧ ball 0 ≲ I • V.polyLat v t :=
  have := V.lies_polyLat v t
  ⟨(smul_within (Y := V.polyLat v t) w.1).trans (V.polyLat_within v t).1, (V.polyLat_within v t).2.trans (within_smul w.2)⟩

theorem discs (o : Lies 𝒜.sitesᶜ I) (A) (p : V.Over P 0 t) (p' : V.Over P' 0 t') (l : t ≤ t') (e : ε ∈ Set.Icc 0 1) (n : 1 ≤ v) :
    Discs V (withPolys 𝒜 v ε A) P P' (I • V.polyLat v t) (I • V.polyLat v t') v (t' - t) := by
  have c := V.lies_polyLat v t
  have c' := V.lies_polyLat v t'
  have k {C C' : K.Mod (Fin v)} {z : Pt} (h : C ≤ C' ⊔ sub (V.emb (𝒜.zeros v z.2 ε))) (_ : Lies 𝒜.sites C) (_ : Lies 𝒜.sites C') (θ) :
      I • C ≤ I • C' ⊔ sub (V.emb (withPolys 𝒜 v ε A (z + (θ, 0)))) := by
    have := V.emb.on (on_zeros 𝒜 v z.2 ε)
    refine (smul_le_right h).trans ?_
    rw [smul_sup_eq, smul_sub_eq]; gcongr; simpa [withPolys] using inf_le_left.trans le_sup_left
  refine ⟨smul_le_right (V.polyLat_mono l), smul_twist _ I (V.polyLat v t') ▸ smul_le_right (V.twist_polyLat_le l), fun θ => ?_, fun θ => ?_⟩
  · filter_upwards [p.eventually (V.eventually_abs_eq 0 t)] with z a
    simpa using k (V.polyLat_le_twist_sup l (by simpa using a) e n) c (by simp [c']) θ
  · filter_upwards [p'.eventually (V.eventually_abs_eq 0 t')] with z a
    simpa using k (V.twist_polyLat_le_sup l (by simpa using a.le) e n) (by simp [c']) c θ

variable {V}

theorem schwarz (S : Sheets H O) (w : I ≲ ball 0 ∧ ball 0 ≲ I) (o : Lies 𝒜.sitesᶜ I) (n : 1 ≤ v) {k : ℝ} (z : 0 ≤ k) (a : S.critical < t) (b : t < t') :
    ∃ C, ∀ {X : Marked 𝓛} {g δ c ε η} {Y : Angle → F.Sub (Fin v)}, H.Near (X.fn g) δ c → 0 < ε → ε ≤ 1 → Continuous Y →
    (∀ θ, O.short (withPolys 𝒜 v ε (X.fn g)) (Y θ) (v + k - 1) θ ≤ η * ε) →
    ∫ θ, V.length (withPolys 𝒜 v ε (X.fn g)) (S.point t') (I • V.polyLat v t' ⊓ sub (V.emb (Y θ))) (twist (k * (t' - t)) (I • V.polyLat v t')) θ / (t' - t) ≤
      ε * (2 * X.r g + c + C * δ + η) := by
  obtain ⟨C, h⟩ := schwarz_of_discs S (smul_polyLat_within V w o v t') (smul_polyLat_within V w o v t) (Nat.one_le_cast.2 n) z a b
  refine ⟨C + v, fun {X g δ c ε η Y} near e l y short => ?_⟩
  have u : ε ≤ v := l.trans (mod_cast n)
  refine (h (fn_withPolys (X.fn_fn g) v e) (near_withPolys X g near e u) (discs V o _ (S.over t) (S.over t') b.le ⟨e.le, l⟩ n) y short).trans_eq ?_
  rw [target_withPolys X g ⟨e.le, u⟩]; ring

end RankTwoForms.Leaf.Tube
