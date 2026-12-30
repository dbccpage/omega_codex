import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.ExactFrames.TermDimensions
import Gln.GaussianModel.RankTwo.MainComponent.Basic.Multiplication

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Lift Set Filter Topology MeasureTheory

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝓢 : Surface K P} {𝒰 : Ultrafilter I} {N V : Fam K P I} {S T : I → Set Site} {κ : I → ℝ}
  {a b A k θ δ ε : ℝ} {U : Set Lattices.Lat}

namespace Lift.Exact

theorem layers {N : Amb K P} {w : Weight P} {J : K.Mod Unit} {ρ u : ℝ} (v : N.Valid) (j : J ≤ N.source) (u₀ : 0 ≤ u) (r : 0 ≤ ρ) (d : 0 ≤ δ)
    (h : ∀ Y ≤ J, J ≲ Y → ρ * (δ - N.share w δ Y) ≤ len J Y / u + ε) (n : ℕ) :
    ∀ Y ≤ J, J ≲ Y → ρ * (n * δ - N.share w (n * δ) Y) ≤ len J Y / u + n * ε := by
  induction n with
  | zero => intro Y l _; simpa [Amb.share_eq_zero w ((l.trans j).trans (twist_zero _).ge)] using div_nonneg (len_nonneg J Y) u₀
  | succ n ih =>
    intro Y l y
    have t : twist (n * δ) J ≤ J := twist_le _ (by positivity)
    have p := ih (Y ⊔ twist (n * δ) J) (sup_le l t) (by within)
    have q := h (twist (-(n * δ)) Y ⊓ J) inf_le_right (by within)
    grw [N.share_le_share w _ (sup_le_sup_left ((twist (n * δ)).mono j) Y) v (sup_le (l.trans j) (twist_le _ (by positivity))), N.share_sup_twist] at p
    grw [N.share_le_share w _ (inf_le_inf_left _ j) v inf_le_right, len_inf', ← len_twist_left (n * δ) J Y] at q
    simp only [Nat.cast_succ, add_one_mul]
    grw [← N.share_slice w _ _ Y v (l.trans j) d, len_eq_of_le_left t Y, sup_comm, add_div]
    linarith

variable [Maximum 𝓢 𝒰]

theorem maximumAt (h : 𝓢.Rect 𝒰 N.familySample a b) (S) (u : MeasurableSet U) (t : 0 ≤ θ) (e : 0 < ε) :
    ∀ᶠ i in 𝒰, (term 𝓢 N S i).amb.MaximumAt 𝓢.w 𝓢.g (𝓢.plane ⁻¹' U) θ ε := by
  refine eventually_worst (fun _ => ⟨_, le_rfl⟩) fun X l => eventually_le_add (h.tendsto_gaussShare l _) (tendsto_level h.toEven l u S θ) ?_ e
  simpa [integral_level 𝓢 u θ fun x => x] using Maximum.gaussShare_le (m := level u θ) h l fun _ => (level_mem u ⟨t, le_rfl⟩ _).1

variable [Unbounded (𝒰 : Filter I)] [Component.Exact 𝓢 𝒰] (h : 𝓢.IsFrame 𝒰 N.familySample κ a b)
include h

theorem upperAt (S) (u : MeasurableSet U) (o : k ≤ min a b) (t : θ ∈ Icc 0 k) (e : 0 < ε) :
    ∀ᶠ i in 𝒰, (term 𝓢 N S i).amb.UpperAt 𝓢.w 𝓢.g (𝓢.plane ⁻¹' U) (κ i) a b k θ ε := by
  have z := h.sized
  have j := z.has_largest (level u θ) k
  filter_upwards [(tendsto_level z.toEven j.le u S θ).eventually_le_const (j.points.trans_lt e),
    (z.tendsto_gaussShare j.le k).eventually_le_const (j.gauss.trans_lt e),
    eventually_le_add (z.tendsto_dim le_rfl (level u θ) k) tendsto_const_nhds le_rfl e] with i p q r
  refine ⟨_, j.le i, z.within_largest .., p, q, r.trans_eq ?_⟩
  rw [dim_level h o (level_mem u t), integral_level 𝓢 u θ fun x => a * b * (k - x) - Lift.diagonal a b (k - x), sub_zero]; ring

variable [Lines 𝓢 𝒰]

theorem lowerAt [OppositeSectionBounds 𝓢 𝒰] (v : ∀ i, (term 𝓢 N S i).Valid) (p : 0 ≤ k) (o : k ≤ min a b) (t : 0 ≤ θ) (e : 0 < ε) :
    ∀ᶠ i in 𝒰, (term 𝓢 N S i).amb.LowerAt 𝓢.w 𝓢.g (κ i) a b k θ ε := by
  have e' : 0 < ε / 4 := by positivity
  have r : 0 ≤ (a - k) * (b - k) := mul_nonneg (by grind) (by grind)
  have : ∀ᶠ δ in 𝓝 0, (0 < k → δ ≤ k) ∧ θ * δ * (δ + (a - k) + (b - k)) ≤ ε / 4 :=
    (eventually_imp_distrib_left.2 eventually_le_nhds).and ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually_le_const e')
  obtain ⟨n, n₀, d, c⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat θ).eventually this)).exists
  filter_upwards [gauss_le h S p e', le_gauss h p o e', thin (ε := ε / 4 / n) h S p o (by positivity) d (by positivity)] with i x y z X l w
  have j := h.sized.largest_le 0 k i
  have j' := h.sized.within_largest 0 k i
  generalize h.sized.largest 0 k i = J at *
  change N.lat i ≲ X at w
  have z := layers (v i).amb j (h.sized.pos i).le r (by positivity) z n (J ⊓ X) inf_le_left (by within)
  grw [mul_div_cancel₀ _ (by positivity), len_inf, Amb.share_le_share _ _ _ inf_le_right (v i).amb l] at z
  have s := (len_inf_eq (N.lat i) J X).symm.trans (inf_comm J X ▸ len_inf_eq (N.lat i) X J)
  rw [inf_of_le_right j, inf_of_le_right (show X ≤ N.lat i from l)] at s
  have : n * ((θ / n) ^ 2 * (θ / n + (a - k) + (b - k)) + ε / 4 / n) = θ * (θ / n) * (θ / n + (a - k) + (b - k)) + ε / 4 := by field_simp
  change _ ≤ len (N.lat i) X / (κ i * 𝓢.w (N.familySample i).rank) + _ + _
  linear_combination x X l + y + z + c + this + s / (κ i * 𝓢.w (N.familySample i).rank)

theorem matchesAt (r : 𝓢.Rect 𝒰 V.familySample A 0) (f : 𝓢.IsFrame 𝒰 (N * V).familySample κ (a + A) b) (n : ∀ i, (term 𝓢 N S i).Valid)
    (v : ∀ i, (term 𝓢 V T i).Valid) (d : ∀ i, Disjoint (S i) (T i)) (p : 0 ≤ k) (o : k ≤ min a b) (e : 0 < ε) :
    ∀ᶠ i in 𝒰, (term 𝓢 N S i).amb.MatchesAt (term 𝓢 V T i).amb 𝓢.g (κ i) a b A k ε := by
  have n' : N.IsSupportedOn Tᶜ := .mono ⟨fun i => (n i).source_on, fun i => (n i).kernel_on⟩ fun i => (d i).subset_compl_right
  have v' : V.IsSupportedOn Tᶜᶜ := .mono ⟨fun i => (v i).source_on, fun i => (v i).kernel_on⟩ (compl_compl T).ge
  have a₀ := h.flat.fst_pos; have b₀ := h.flat.snd_pos; have A₀ := r.fst_nonneg
  obtain ⟨η, e', rfl⟩ : ∃ η > 0, (A + a + b + 1) * η = ε := ⟨_, by positivity, mul_div_cancel₀ _ (by positivity)⟩
  have m : ∀ᶠ i in 𝒰, ∀ X, X ≤ N.lat i ∧ Lies (T i)ᶜ X → A * (len X (h.sized.largest 0 k i) / (κ i * 𝓢.w (N.familySample i).rank)) ≤
      (a + b) * (len (X ⊓ V.lat i) (f.sized.largest 0 k i) / (κ i * 𝓢.w ((N * V).familySample i).rank)) + η :=
    eventually_worst (fun i => ⟨_, le_rfl, n'.lies i⟩) fun X x => have ⟨l, x⟩ := forall_and.1 x
      eventually_le_add ((h.sized.tendsto_dim l 0 k).const_mul _) ((f.sized.tendsto_dim (Fam.inf_le_lat l V) 0 k).const_mul _)
        (Lines.matching h r f n' v' x l p) e'
  filter_upwards [m, le_gauss h p o e', gauss_le f (S ⊔ T) p e'] with i m y z
  have q : term 𝓢 (N * V) (S ⊔ T) i = term 𝓢 N S i * term 𝓢 V T i := Heights.Space.ext rfl rfl rfl ((r.rank_mul n' v' i).trans (mul_comm ..))
  rw [Amb.MatchesAt, ← Heights.Space.ambient_mul_of_disjoint (n i) (v i) (d i), ← q]
  intro X J l w x j u
  have m := m X ⟨l, x⟩
  have := h.sized.pos i; have := f.sized.pos i
  grw [len_triangle (N.lat i) X (h.sized.largest 0 k i) w (l.trans_within (h.sized.within_largest ..))] at y
  grw [len_triangle (X ⊓ V.lat i) J (f.sized.largest 0 k i) ((le_of_le_of_eq (inf_le_inf_right _ l) (congrFun Fam.lat_mul i).symm).trans_within u)
    (j.trans_within (f.sized.within_largest ..)), v'.inf_lat x l, ← mul_eq_smul, mul_comm (V.lat i)] at m
  change A * (_ - len (N.lat i) X / (κ i * 𝓢.w (N.familySample i).rank)) ≤ _ * (len (X * V.lat i) J / (κ i * 𝓢.w ((N * V).familySample i).rank) + _) + _
  linear_combination m + A * y + (a + b) * z J j

end Lift.Exact

namespace Component.Surface
open Lift.Exact
variable {X Y : I → Samp K P} {𝒱 : Set (Set Lattices.Lat)} [Maximum 𝓢 𝒰]

theorem Rect.maximum (h : 𝓢.Rect 𝒰 X a b) (f : 𝒱.Finite) (u : ∀ U ∈ 𝒱, MeasurableSet U) (H) (e : 0 < ε) :
    ∀ᶠ i in 𝒰, (X i).Maximum 𝓢.w 𝓢.g (preimage 𝓢.plane '' 𝒱) H ε := by
  obtain ⟨N, S, c, -, o, -, rfl⟩ := Fam.exists_fresh X fun _ => countable_empty
  have v := valid_term h.toEven o c; have := 𝓢.w.nonempty
  filter_upwards [f.eventually_all.2 fun U m => eventually_net (fun i => (term 𝓢 N S i).amb.MaximumAt 𝓢.w 𝓢.g (𝓢.plane ⁻¹' U)) (Metric.isBounded_Icc 0 H)
    (fun _ t => maximumAt h S (u U m) t.1 (half_pos e)) (fun i _ _ p _ q d h => h.near (v i).amb (.of_mem p q d) p.1 q.1) e two_pos] with i h
  exact (v i).maximum_iff.2 (forall_mem_image.2 h)

variable [Unbounded (𝒰 : Filter I)] [Component.Exact 𝓢 𝒰] [Lines 𝓢 𝒰]

theorem IsFrame.hulls [OppositeSectionBounds 𝓢 𝒰] (h : 𝓢.IsFrame 𝒰 X κ a b) (f : 𝒱.Finite) (u : ∀ U ∈ 𝒱, MeasurableSet U) (H) (e : 0 < ε) :
    ∀ᶠ i in 𝒰, (X i).Hulls 𝓢.w 𝓢.g (preimage 𝓢.plane '' 𝒱) (κ i) a b H ε := by
  obtain ⟨N, S, c, -, o, -, rfl⟩ := Fam.exists_fresh X fun _ => countable_empty
  have v := valid_term h.flat.toEven o c; have := 𝓢.w.nonempty
  obtain ⟨M, l, o, a₁, b₁⟩ : ∃ M, H ≤ M ∧ 1 ≤ M ∧ a ≤ M ∧ b ≤ M := ⟨max (max H 1) (max a b), by simp⟩
  have a₁ {s} := (Close.const ⟨h.flat.fst_nonneg, a₁⟩).mono (f := s) le_rfl
  have b₁ {s} := (Close.const ⟨h.flat.snd_nonneg, b₁⟩).mono (f := s) le_rfl
  have B := (Metric.isBounded_Icc 0 M).prod (Metric.isBounded_Icc 0 M)
  have C {x y : ℝ × ℝ} {s} (p : x ∈ Icc 0 M ×ˢ Icc 0 M) (q : y ∈ Icc 0 M ×ˢ Icc 0 M) (d : dist x y ≤ s) : Close M s x.1 y.1 ∧ Close M s x.2 y.2 := by
    rw [Prod.dist_eq, max_le_iff] at d; exact ⟨.of_mem p.1 q.1 d.1, .of_mem p.2 q.2 d.2⟩
  have lo : ∀ᶠ i in 𝒰, ∀ x ∈ {x ∈ Icc 0 M ×ˢ Icc 0 M | x.1 ≤ min a b}, (term 𝓢 N S i).amb.LowerAt 𝓢.w 𝓢.g (κ i) a b x.1 x.2 ε := by
    refine eventually_net (c := 34 * M ^ 2) (fun i (x : ℝ × ℝ) => (term 𝓢 N S i).amb.LowerAt _ _ _ a b x.1 x.2) (B.subset (sep_subset ..)) ?_ ?_ e (by positivity)
    · exact fun _ p => lowerAt h v p.1.1.1 p.2 p.1.2.1 (half_pos e)
    · intro i s x ⟨p, _⟩ y ⟨q, _⟩ d h
      have ⟨k, t⟩ := C p q d
      exact h.near (v i).amb (a₁ k.nonneg) (b₁ k.nonneg) k t p.1.1 q.1.1 p.2.1 q.2.1
  have hi (U) (m : U ∈ 𝒱) : ∀ᶠ i in 𝒰, ∀ x ∈ {x ∈ Icc 0 M ×ˢ Icc 0 M | x.1 ≤ min a b ∧ x.2 ∈ Icc 0 x.1},
      (term 𝓢 N S i).amb.UpperAt 𝓢.w 𝓢.g (𝓢.plane ⁻¹' U) (κ i) a b x.1 x.2 ε := by
    refine eventually_net (c := 34 * M ^ 2) (fun i (x : ℝ × ℝ) => (term 𝓢 N S i).amb.UpperAt _ _ _ _ a b x.1 x.2) (B.subset (sep_subset ..)) ?_ ?_ e (by positivity)
    · exact fun _ p => upperAt h S (u U m) p.2.1 p.2.2 (half_pos e)
    · intro i s x ⟨p, _, z⟩ y ⟨q, _, z'⟩ d h
      have ⟨k, t⟩ := C p q d
      exact h.near (v i).amb (a₁ k.nonneg) (b₁ k.nonneg) k t z z' o
  filter_upwards [lo, f.eventually_all.2 hi] with i lo hi
  refine ((v i).hulls_iff.2 ⟨fun {k θ _} p o t x => lo (k, θ) ⟨⟨p, t⟩, o⟩ x, ?_⟩).mono l le_rfl
  rintro _ θ k ⟨U, m, rfl⟩ p o t
  exact hi U m (k, θ) ⟨⟨p, t.1, t.2.trans p.2⟩, o, t⟩

theorem IsFrame.matches (h : 𝓢.IsFrame 𝒰 X κ a b) (r : 𝓢.Rect 𝒰 Y A 0) (f : 𝓢.IsFrame 𝒰 (X * Y) κ (a + A) b) (H) (e : 0 < ε) :
    ∀ᶠ i in 𝒰, (X i).Matches (Y i) 𝓢.g (κ i) a b A H ε := by
  obtain ⟨N, S, c, -, o, -, rfl⟩ := Fam.exists_fresh X fun _ => countable_empty
  obtain ⟨V, T, c', d, o', -, rfl⟩ := Fam.exists_fresh Y c
  rw [← o.familySample_mul (o'.mono d)] at f
  have d (i) : Disjoint (S i) (T i) := subset_compl_iff_disjoint_left.1 (d i)
  have n := valid_term h.flat.toEven o c; have v := valid_term r.toEven o' c'; have := 𝓢.w.nonempty
  obtain ⟨M, l, o, a₁, b₁, A₁⟩ : ∃ M, H ≤ M ∧ 1 ≤ M ∧ a ≤ M ∧ b ≤ M ∧ A ≤ M := ⟨max (max H 1) (max (max a b) A), by simp⟩
  have a₀ := h.flat.fst_nonneg; have b₀ := h.flat.snd_nonneg
  refine (eventually_net (c := 40 * M ^ 3) (fun i => (term 𝓢 N S i).amb.MatchesAt (term 𝓢 V T i).amb 𝓢.g (κ i) a b A)
    ((Metric.isBounded_Icc 0 M).subset (sep_subset _ (· ≤ min a b))) (fun _ p => matchesAt h r f n v d p.1.1 p.2 (half_pos e))
    (fun i s _ ⟨p, _⟩ _ ⟨q, _⟩ k m => ?_) e (by positivity)).mono fun i m => (((n i).matches_iff (v i) (d i)).2 fun k _ _ p q x => m k ⟨p, q⟩ x).mono l le_rfl
  have c {x} (p : 0 ≤ x) (q : x ≤ M) := (Close.const ⟨p, q⟩).mono le_rfl (dist_nonneg.trans k)
  exact m.near (n i).amb ((n i).amb.mul (v i).amb (d i)) (h.flat.unit_pos i).le (by positivity) (c a₀ a₁) (c b₀ b₁) (c r.fst_nonneg A₁) (.of_mem p q k)
    p.1 q.1 (by positivity) r.fst_nonneg o

end Component.Surface
end RankTwoForms
