import Gln.GaussianModel.RankTwo.SignComparison.Twist.CompleteLattice
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.LatticeInOwnTarget

noncomputable section
namespace RankTwoForms.Same.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Heights Heights.Complete Component ValuedField Filter Topology
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Surface K P} {N : Space K P} {X : Frame K P} {L L' Y : K.Mod Unit} {J R Γ : K.Sub Unit}
  {τ : Kind} {a b k θ ε η η' μ Λ : ℝ}

theorem add_share (w g : Weight P) (A) (R : K.Sub Unit) : (w + g).share A R = w.share A R + g.share A R := rfl

theorem mul_lenHull_le (v : Weight P) (i : L ≲ N.lat) (p : 0 ≤ θ) (l : 0 ≤ Λ) (k : ℝ) (n : ℕ) :
    n * (v.lenHull Λ L (N.vanish fun _ => k + θ) - Λ * v.lenShare (N.vanish fun _ => k) L) ≤ v.lenHull Λ L (N.vanish fun _ => k + n * θ) := by
  have e (t : ℝ) : (fun z => twist θ (N.vanish (fun _ => t) z)) = N.vanish fun _ => t + θ := by simp
  induction n with
  | zero => simpa using v.lenHull_nonneg L _
  | succ n h =>
    have a := v.lenHull_add_quot Λ (twist_le L p) (N.vanish fun _ => k + n * θ + θ)
    have b := v.lenHull_twist θ Λ L (N.vanish fun _ => k + n * θ)
    have c := v.lenHull_le_quot_add Λ L (twist θ L) (N.vanish fun _ => k + θ)
    have d := v.lenShare_twist θ (N.vanish fun _ => k) L
    have f : v.lenHull Λ L (fun z => N.vanish (fun _ => k + θ) z ⊔ twist θ L) ≤ v.lenHull Λ L fun z => N.vanish (fun _ => k + n * θ + θ) z ⊔ twist θ L :=
      v.lenHull_mono le_rfl le_rfl fun z => sup_le_sup_right (vanish_le_vanish (by simp; positivity)) _
    rw [e] at b d; rw [d] at c
    rw [Nat.cast_succ, add_one_mul _ θ, ← add_assoc]; linarith

theorem lenShare_le_share (v : Weight P) {M : K.Mod Unit} (A : P → K.Sub Unit) (m : P → ℝ) (i : L ≤ sub R) (p : 0 ≤ θ) (u : L ≲ M := by within)
    (w : L ≲ ball 0 := by within) (b : Bdd m := by fun_prop) :
    v.lenShare (vanish M A fun z => m z + θ) L ≤ v.lenShare (vanish M A m) L + θ * v.share A R := by
  have := bdd_len L (vanish M A m); have := bdd_len L (vanish M A fun z => m z + θ)
  rw [Weight.share, Weight.lenShare, Weight.lenShare, ← v.const_mul, ← v.map_add]
  refine v.mono (fun z => (len_target_le_add L M (A z) (m z) _).trans ?_)
  rw [add_sub_cancel_left, max_eq_left p, vanish_apply]; gcongr; exact span_le_iff.2 i

theorem lenHull_add_le (w g : Weight P) (m k : P → ℝ) (i : L' ≤ L) (j : L ≤ N.lat) (p : 0 ≤ θ) (l : 0 ≤ Λ) (b : Bdd m := by fun_prop) (b' : Bdd k := by fun_prop) :
    g.lenHull Λ L (N.vanish fun z => k z + θ) + w.lenHull Λ L' (N.vanish fun z => m z + θ) ≤ θ * (w + g).hull Λ (span L) N.kernel +
      Λ * (2 * (w.lenShare (N.vanish m) L + g.lenShare (N.vanish k) L) + g.lenShare (N.vanish fun z => k z + θ) L') := by
  obtain ⟨R, h⟩ : ∃ R, (w + g).IsMinimiser Λ (span L) N.kernel R := ⟨_, Weight.isMinimiser ..⟩
  set Z := L ⊓ sub R ⊔ twist θ L
  have z : Z ≤ L := sup_le inf_le_left (twist_le L p)
  have u : L ≲ Z := ⟨θ, le_sup_right⟩
  have s (v : Weight P) (e) (b : Bdd e) : v.lenShare (N.vanish fun z => e z + θ) Z ≤ 2 * v.lenShare (N.vanish e) L + θ * v.share N.kernel R := by
    have := v.lenShare_twist θ (N.vanish e) L
    simp only [twist_vanish] at this
    linarith [v.lenShare_sup_le (N.vanish fun z => e z + θ) (L ⊓ sub R) (twist θ L), v.lenShare_le_lenShare (N.vanish e) (inf_le_left (a := L) (b := sub R)),
      lenShare_le_share v (M := N.lat) N.kernel e (inf_le_right (a := L) (b := sub R)) p]
  have a : len L Z = θ * exc (span L) R := by
    rw [← len_target L R p]; exact len_congr_right (by rw [inf_of_le_right z, inf_comm, sup_inf_assoc_of_le _ (twist_le L p), inf_comm, sup_comm])
  clear_value Z
  have x := g.lenHull_le Λ (N.vanish fun z => k z + θ) (sup_le i z)
  have y := w.lenHull_le_inf Λ L' (N.vanish fun z => m z + θ) Z
  grw [g.lenShare_sup_le _ _ _, s g k b'] at x
  grw [w.lenShare_le_lenShare _ (inf_le_right (a := L') (b := Z)), s w m b] at y
  rw [← h.eq, add_share]
  linarith [len_eq_of_le_left i Z]

theorem len_saturated (y : N.IsFull Y) (r : On N.sites R) (o : On N.sitesᶜ Γ) (lo : Γ ⊓ R ≤ J) (hi : J ≤ Γ ⊓ N.source) (p : 0 ≤ θ) :
    len (sub J ⊓ Y) (twist θ Y ⊔ sub R) = θ * exc J R := by
  have := y.le; have := y.on_sites
  have s : span (sub J ⊓ Y) = J := by simpa [y.span_eq] using hi.trans inf_le_right
  have e : sub Γ ⊓ (twist θ Y ⊔ sub R) = sub (Γ ⊓ R) ⊔ sub Γ ⊓ twist θ Y := by
    rw [← ValuedField.lat_mul, mul_sup_eq, ValuedField.lat_mul, ValuedField.lat_mul, Hom.map_inf, sup_comm]
  rw [← s, ← len_target _ R p, s, Hom.map_inf, twist_sub]
  refine len_congr_right (le_antisymm (le_inf inf_le_left ?_) (by gcongr; simp))
  calc _ ≤ sub Γ ⊓ (twist θ Y ⊔ sub R) ⊓ sub J := by have := sub.mono (hi.trans inf_le_left); order
    _ ≤ _ := by rw [e, sup_inf_assoc_of_le _ (sub.mono lo), Hom.map_inf]; order

variable (𝓢) in
structure Relations (X : Frame K P) (μ η : ℝ) (R : K.Sub Unit) : Prop where
  le : R ≤ X.source
  on_sites : On X.sites R
  share : (𝓢.w + 𝓢.g).share X.kernel R ≤ η * X.rank
  excessLe : exc X.source R ≤ (μ + η) * (X.κ * X.rank)
  leExcess : (μ - η) * (X.κ * X.rank) ≤ exc X.source R

variable (𝓕 : Frames 𝓢)

theorem exists_relations (pa : 0 < a) (pb : 0 < b) (e : 0 < η) : ∀ᶠ X in 𝓕.frames a b, ∃ R, Relations 𝓢 X (a * b) η R := by
  obtain ⟨δ, d, h⟩ := exists_pos_mul_lt e (1 + a * b)
  have l : δ ≤ η := by nlinarith [mul_pos pa pb]
  filter_upwards [eventually_valid, tendsto_pair.eventually (𝓕.hull_le (Λ := (a * b + δ) / δ) pa pb (by positivity) d),
    tendsto_pair.eventually (𝓕.le_hull pa pb one_pos d)] with X x hi lo
  have := x.hasLim; have := x.κ_pos; have := x.rank_pos
  simp only [Frame.pair, x.mean_rank] at hi lo
  replace lo := lo.trans (Samp.hullAt_le_hull ..)
  have m := (𝓢.w + 𝓢.g).isMinimiser ((a * b + δ) / δ * X.κ) X.source X.kernel
  have o := (𝓢.w + 𝓢.g).on_minimiser ((a * b + δ) / δ * X.κ) x.source_on x.kernel_on
  generalize (𝓢.w + 𝓢.g).minimiser _ X.source X.kernel = R at m o
  rw [Space.toSample₂, Samp.hull_sampled (A := X.kernel)] at hi lo
  rw [← m.eq] at hi
  have s : (𝓢.w + 𝓢.g).share X.kernel R ≤ δ * X.rank := le_of_mul_le_mul_left (a := (a * b + δ) / δ * X.κ)
    (((le_add_of_nonneg_left (exc_nonneg ..)).trans hi).trans_eq (by field_simp)) (by positivity)
  refine ⟨R, m.le, o, by grw [s, l], by grw [← l, ← hi]; simp; have := (𝓢.w + 𝓢.g).share_nonneg X.kernel R; positivity, ?_⟩
  grw [𝓢.w.hull_le _ _ _ R, show 𝓢.w.share X.kernel R ≤ _ from (le_add_of_nonneg_right (𝓢.g.share_nonneg X.kernel R)).trans s] at lo
  grw [← h]; linarith

theorem exists_split [Counted 𝓢] (v : τ.Valid) : ∃ Λ > 0, ∀ θ ∈ Set.Ioc 0 1, ∀ ε > 0, ∃ η > 0, ∀ᶠ X in tame 𝓕 τ.a τ.b,
    ∀ Y, X.Holds 𝓢 τ.m τ.k (𝓕.colength τ) η Y → ∀ R, Relations 𝓢 X (τ.a * τ.b) η R → ∀ L ≤ Y, ∃ L' ≤ L, X.share 𝓢.g (fun _ => τ.k + θ) L' ≤ ε ∧
      X.len L (twist θ Y ⊔ sub R) ≤ X.hull 𝓢 (τ.k + θ) Λ L + 𝓢.w.lenHull (Λ * X.κ) L' (X.vanish fun z => τ.m (𝓢.plane z) + θ) / (X.κ * X.rank) + 2 * ε := by
  have ⟨pa, pb, pm, pk⟩ := v
  obtain ⟨H, H0, hm, hk⟩ := exists_height τ.m τ.k
  obtain ⟨Λ, Λ0, lo, hi⟩ : ∃ Λ > 0, τ.a * τ.b ≤ Λ ∧ (H + 1 + τ.a) * (H + 1 + τ.b) ≤ Λ := ⟨_, by positivity, by gcongr <;> linarith, le_rfl⟩
  refine ⟨Λ, Λ0, fun θ ⟨p, q⟩ ε e => ?_⟩
  obtain ⟨η₁, p₁, h₁⟩ := len_le_points 𝓕 (valid_shift v p.le) Λ0.le (fun x _ => le_trans (by
    have : τ.m x ≤ H := hm x
    unfold density; gcongr <;> refine max_le ?_ (by positivity) <;> simp <;> linarith) hi) e
  obtain ⟨η₂, p₂, h₂⟩ := 𝓕.len_le_share v p.le Λ0 (((𝓕.vol_le (v.raise p.le) p).trans (Ruzsa.dim_le_area 𝓕 (v.raise p.le) p)).trans lo) e
  obtain ⟨η, η0, le⟩ := exists_pos_mul_lt (lt_min p₁ p₂) (H + 2)
  obtain ⟨l₁, l₂⟩ := lt_min_iff.1 le
  have := mul_pos H0 η0
  refine ⟨η, η0, ?_⟩
  filter_upwards [h₁, tame_le (𝓕.eventually_exists (τ := τ.raise θ) (v.raise p.le) (h₂.and (𝓕.eventually_holds _ (lt_min e p₁))))] with X h₁ ⟨Z, _, h₂, x, z⟩ Y y R r L l
  have := y.le; have := y.within; have := z.le; have := z.within; have := x.κ_pos; have := x.rank_pos
  have d {J} (j : J ≤ L) : X.defect 𝓢 τ.m τ.k J ≤ η := (x.defect_mono 𝓢 (j.trans l) le_rfl le_rfl).trans y.defect
  have i := twist_le Y p.le
  have s (v : Weight P) (m : P → ℝ) (b : Bdd m) (h : ∀ z, m z ≤ H) :
      X.share v (fun z => m z + θ) (twist θ Y ⊔ X.lat ⊓ sub R) ≤ X.share v m Y + (H + 1) * (v.share X.kernel R / X.rank) := by
    refine (x.share_sup_le ..).trans (add_le_add (le_of_eq ?_) ((x.share_mono v le_sup_left fun _ => le_rfl).trans (x.share_rel_le v R fun z => add_le_add (h z) q)))
    simp only [Space.share, ← v.lenShare_twist θ (X.vanish m) Y, twist_vanish]
  have o : X.Holds 𝓢 (τ.m + θ) (τ.k + θ) (𝓕.colength (shift τ θ)) η₁ (twist θ Y ⊔ X.lat ⊓ sub R) := by
    refine ⟨by order, by within, (add_le_add (s 𝓢.w _ (by fun_prop) fun z => hm (𝓢.plane z)) (s 𝓢.g _ (by fun_prop) fun _ => hk)).trans ?_, ?_⟩
    · have t := mul_le_mul_of_nonneg_left ((div_le_iff₀ x.rank_pos).2 r.share) (show 0 ≤ H + 1 by positivity)
      rw [add_share, add_div] at t
      linarith [show _ + _ ≤ _ from y.defect]
    have a : len X.lat (twist θ X.lat ⊔ X.lat ⊓ sub R) = θ * exc X.source R := by
      rw [inf_comm, ← sup_inf_assoc_of_le _ (twist_le _ p.le), len_inf_of_le le_rfl, len_target _ _ p.le, span_lat]
    have b := y.len
    rw [Frame.len, div_le_iff₀ x.unit_pos] at b ⊢
    grw [len_triangle _ (twist θ X.lat ⊔ X.lat ⊓ sub R) _, a, len_sup_right _ _ _, len_twist θ _ _, b, r.excessLe, colength_shift 𝓕 v p.le,
      ← show θ * η + η ≤ η₁ by nlinarith]
    linarith
  have g := (x.gauss_le 𝓢 _ _ _).trans z.defect
  replace g := (x.share_mono 𝓢.g (inf_le_right (a := L) (b := Z)) fun _ => le_refl (τ.k + θ)).trans g
  have a : X.len L Z - ε ≤ X.hull 𝓢 (τ.k + θ) Λ L := x.le_hull 𝓢 fun J j w => by
    linarith [x.len_triangle L J Z, h₂ J (by order) (by linarith [d j])]
  have b : (X.len (L ⊓ Z) (twist θ Y ⊔ X.lat ⊓ sub R) - ε) * (X.κ * X.rank) ≤ 𝓢.w.lenHull (Λ * X.κ) (L ⊓ Z) (X.vanish fun z => τ.m (𝓢.plane z) + θ) := by
    refine 𝓢.w.le_lenHull fun J j w => ?_
    have k : J ≤ L := by order
    have t : X.defect 𝓢 0 (τ.k + θ) J ≤ η₁ := (x.defect_mono 𝓢 (show J ≤ Z by order) pm le_rfl).trans (z.defect.trans (min_le_right ..))
    grw [x.len_triangle (L ⊓ Z) J _, h₁ _ o J (by order) t, x.len_eq, x.lenShare_eq]
    simp; linarith
  refine ⟨_, inf_le_left, g.trans (min_le_left ..), ?_⟩
  have c : X.len L (twist θ Y ⊔ sub R) ≤ X.len L Z + X.len (L ⊓ Z) (twist θ Y ⊔ X.lat ⊓ sub R) := by
    simp only [Frame.len]; rw [← add_div, ← len_inf_eq _ _ _]; gcongr; order
  linarith [(le_div_iff₀ x.unit_pos).2 b]

end RankTwoForms.Same.Twist
