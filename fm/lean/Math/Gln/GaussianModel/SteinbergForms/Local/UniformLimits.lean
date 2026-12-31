import Gln.GaussianModel.SteinbergForms.Local.UniversalCoverEstimates
import Gln.GaussianModel.SteinbergForms.Leaf.FarguesFontaineCurve

noncomputable section
namespace SteinbergForms.Local
open SteinbergRankThree SteinbergRankThree.Half Filter Set Topology
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf SteinbergForms.Leaf.Roots
variable [SteinbergRankThree.Datum] {K L S T α : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[ℓ] K] [InC K] [NontriviallyNormedField L] [NormedAlgebra ℚ_[ℓ] L] [InC L]
  {A : Subalgebra K (S → K)} {B : Subalgebra L (T → L)} {Y : Set S} {Z : Set T} {f g : S → ℂ_[ℓ]} {x : S → Roots ℂ_[ℓ]} {ρ τ : S → ℝ} {ε c : ℝ} {φ : T → S}

variable (A Y) in
def limits : Subalgebra ℂ_[ℓ] (S → ℂ_[ℓ]) where
  carrier := {f | (∃ M > 0, ∀ s ∈ Y, ‖f s‖ ≤ M) ∧ ∀ ε > 0, ∃ g ∈ A, ∀ s ∈ Y, ‖toC (g s) - f s‖ ≤ ε}
  algebraMap_mem' c := ⟨⟨‖c‖ + 1, by positivity, by simp⟩, fun ε p =>
    let ⟨d, h⟩ := (InC.dense (K := K)).exists_dist_lt c p; ⟨_, A.algebraMap_mem d, fun _ _ => by simpa [dist_eq_norm'] using h.le⟩⟩
  add_mem' := fun ⟨⟨M, p, a⟩, h⟩ ⟨⟨N, q, b⟩, k⟩ => ⟨⟨M + N, by positivity, fun s m => norm_add_le_of_le (a s m) (b s m)⟩, fun ε p =>
    let ⟨_, a, h⟩ := h ε p; let ⟨_, b, k⟩ := k ε p; ⟨_, add_mem a b, fun s m => by simpa [add_sub_add_comm] using add_le (h s m) (k s m)⟩⟩
  mul_mem' {f g} := fun ⟨⟨M, p, a⟩, h⟩ ⟨⟨N, q, b⟩, k⟩ => ⟨⟨M * N, by positivity, fun s m => norm_mul_le_of_le (a s m) (b s m)⟩, fun ε o => by
    obtain ⟨F, i, h⟩ := h (ε / N) (by positivity)
    obtain ⟨G, j, k⟩ := k (min (ε / M) N) (by positivity)
    refine ⟨_, mul_mem i j, fun s m => ?_⟩
    have l := add_le ((k s m).trans (min_le_right ..)) (b s m)
    rw [sub_add_cancel] at l
    rw [show toC ((F * G) s) - (f * g) s = (toC (F s) - f s) * toC (G s) + (toC (G s) - g s) * f s by simp; ring]
    exact add_le (by grw [norm_mul, h s m, l, div_mul_cancel₀ _ q.ne']) (by grw [norm_mul, k s m, a s m, min_le_left, div_mul_cancel₀ _ p.ne'])⟩

namespace limits

theorem const (c : ℂ_[ℓ]) : (fun _ => c) ∈ limits A Y := Subalgebra.algebraMap_mem _ c

theorem of_near (h : ∀ ε > 0, ∃ g ∈ limits A Y, ∀ s ∈ Y, ‖g s - f s‖ ≤ ε) : f ∈ limits A Y := by
  refine ⟨?_, fun ε p => ?_⟩
  · obtain ⟨g, ⟨⟨M, p, a⟩, -⟩, k⟩ := h 1 one_pos
    exact ⟨M + 1, by positivity, fun s m => by grw [norm_le_insert (g s), a s m, k s m]⟩
  · obtain ⟨g, i, k⟩ := h ε p
    exact (i.2 ε p).imp fun _ => .imp_right fun a s m => by simpa using add_le (a s m) (k s m)

theorem congr (h : f ∈ limits A Y) (e : ∀ s ∈ Y, f s = g s) : g ∈ limits A Y := of_near fun _ p => ⟨f, h, fun s m => by simp [e s m, p.le]⟩

theorem of_mem {g : S → K} (h : g ∈ A) (l : ∀ s ∈ Y, ‖g s‖ ≤ c) : (fun s => toC (g s)) ∈ limits A Y :=
  ⟨⟨max c 1, by positivity, fun s m => by simp [l s m]⟩, fun _ p => ⟨g, h, by simp [p.le]⟩⟩

theorem sum {t : Finset α} {f : α → S → ℂ_[ℓ]} (h : ∀ a ∈ t, f a ∈ limits A Y) : (fun s => ∑ a ∈ t, f a s) ∈ limits A Y := Finset.sum_fn t f ▸ sum_mem h
theorem prod {t : Finset α} {f : α → S → ℂ_[ℓ]} (h : ∀ a ∈ t, f a ∈ limits A Y) : (fun s => ∏ a ∈ t, f a s) ∈ limits A Y := Finset.prod_fn t f ▸ prod_mem h
theorem mul (a : f ∈ limits A Y) (b : g ∈ limits A Y) : (fun s => f s * g s) ∈ limits A Y := mul_mem a b
theorem sub (a : f ∈ limits A Y) (b : g ∈ limits A Y) : (fun s => f s - g s) ∈ limits A Y := sub_mem a b

theorem apply (h : Family A Y x) (a) : (x · a) ∈ limits A Y := ⟨⟨1, one_pos, by simp⟩, h.near a⟩

protected theorem log (h : Family A Y x) : (fun s => log (x s)) ∈ limits A Y := of_near fun ε p => by
  obtain ⟨R, l, b⟩ := h.bdd
  obtain ⟨a, k⟩ := exists_near_log ℂ_[ℓ] l p
  exact ⟨_, mul (const (algebraMap ℚ_[ℓ] _ (a : ℚ_[ℓ])⁻¹)) (sub (apply h a) (const 1)), fun s m => by simpa only [Algebra.smul_def] using k _ (b s m)⟩

end limits

theorem family_sum {t : Finset α} {x : α → S → Roots ℂ_[ℓ]} (h : ∀ a, Family A Y (x a)) : Family A Y fun s => ∑ a ∈ t, x a s := by
  induction t using Finset.cons_induction with
  | empty => exact .const 0
  | cons a t _ i => simpa using (h a).add i

theorem family_sub {y} (a : Family A Y x) (b : Family A Y y) : Family A Y fun s => x s - y s := by simpa [sub_eq_add_neg] using a.add (b.smul (-1))

variable (A B Y Z φ) in
structure IsMap : Prop where
  maps : MapsTo φ Z Y
  mem : ∀ g ∈ A, (fun t => toC (g (φ t))) ∈ limits B Z

theorem IsMap.adjoin {G : Set (S → K)} (m : MapsTo φ Z Y) (h : ∀ g ∈ G, (fun t => toC (g (φ t))) ∈ limits B Z) : IsMap (Algebra.adjoin K G) B Y Z φ := ⟨m, fun g m => by
  induction m using Algebra.adjoin_induction with
  | mem g m => exact h g m
  | algebraMap c => exact limits.const (toC c)
  | add _ _ _ _ a b => exact limits.congr (add_mem a b) (by simp)
  | mul _ _ _ _ a b => exact limits.congr (mul_mem a b) (by simp)⟩

theorem IsMap.limit (h : IsMap A B Y Z φ) (m : f ∈ limits A Y) : (fun t => f (φ t)) ∈ limits B Z :=
  limits.of_near fun ε p => let ⟨g, i, k⟩ := m.2 ε p; ⟨_, h.mem g i, fun _ m => k _ (h.maps m)⟩

theorem IsMap.family (h : IsMap A B Y Z φ) (k : Family A Y x) : Family B Z fun t => x (φ t) :=
  ⟨k.bdd.imp fun _ => .imp_right fun b _ m => b _ (h.maps m), fun a => (h.limit (limits.apply k a)).2⟩

omit [SteinbergRankThree.Datum] in
theorem max_eq_max {a b : ℝ} : max a ε = max b ε ↔ a = b ∨ a ≤ ε ∧ b ≤ ε := by grind

theorem max_of_near {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {a b : E} (h : ‖a - b‖ ≤ ε) : max ‖a‖ ε = max ‖b‖ ε :=
  max_eq_max.2 ((lt_or_ge ε ‖b‖).imp (fun l => norm_eq_of_near (h.trans_lt l)) fun l => ⟨by simpa using add_le h l, l⟩)

variable (A Y ρ) in
def IsAbs : Prop := ∀ ε > 0, ∃ g ∈ limits A Y, ∀ s ∈ Y, max ‖g s‖ ε = max (ρ s) ε

theorem isAbs_norm (h : f ∈ limits A Y) : IsAbs A Y (‖f ·‖) := fun _ _ => ⟨f, h, by simp⟩

theorem IsMap.abs (h : IsMap A B Y Z φ) (k : IsAbs A Y ρ) : IsAbs B Z fun t => ρ (φ t) := fun ε p =>
  let ⟨_, i, e⟩ := k ε p; ⟨_, h.limit i, fun _ m => e _ (h.maps m)⟩

theorem IsAbs.exists_mem (h : IsAbs A Y ρ) (p : 0 < ε) : ∃ g ∈ A, ∀ s ∈ Y, max ‖g s‖ ε = max (ρ s) ε :=
  let ⟨_, i, e⟩ := h ε p; (i.2 ε p).imp fun _ => .imp_right fun k s m => by rw [← e s m, ← max_of_near (k s m), norm_toC]

theorem IsAbs.congr (h : IsAbs A Y ρ) (e : ∀ s ∈ Y, ρ s = τ s) : IsAbs A Y τ := fun ε p => (h ε p).imp fun _ => .imp_right fun k s m => e s m ▸ k s m

theorem IsAbs.bdd (h : IsAbs A Y ρ) : ∃ M > 0, ∀ s ∈ Y, ρ s ≤ M :=
  let ⟨g, ⟨⟨M, _, b⟩, _⟩, e⟩ := h 1 one_pos; ⟨max M 1, by positivity, fun s m => by grw [← b s m, e s m, ← le_max_left]⟩

theorem IsAbs.exists_eq (h : IsAbs A Y ρ) (p : 0 < c) (l : ∀ s ∈ Y, c ≤ ρ s) : ∃ g ∈ limits A Y, ∀ s ∈ Y, ‖g s‖ = ρ s :=
  (h _ (half_pos p)).imp fun _ => .imp_right fun e s m => (max_eq_max.1 (e s m)).resolve_right fun k => by linarith [l s m, k.2]

theorem IsAbs.mul (h : IsAbs A Y ρ) (k : IsAbs A Y τ) (p : ∀ s, 0 ≤ ρ s) (q : ∀ s, 0 ≤ τ s) : IsAbs A Y fun s => ρ s * τ s := fun ε o => by
  obtain ⟨⟨M, _, a⟩, N, _, b⟩ := And.intro h.bdd k.bdd
  obtain ⟨δ, d, l, e⟩ : ∃ δ > 0, δ ≤ M + N ∧ δ * (M + N) ≤ ε :=
    ⟨min (M + N) (ε / (M + N)), by positivity, min_le_left .., (le_div_iff₀ (by positivity)).1 (min_le_right ..)⟩
  obtain ⟨⟨f, i, h⟩, g, j, k⟩ := And.intro (h δ d) (k δ d)
  refine ⟨_, limits.mul i j, fun s m => max_eq_max.2 ?_⟩
  specialize a s m; specialize b s m; specialize p s; specialize q s
  have := norm_nonneg (f s); have := norm_nonneg (g s)
  rw [norm_mul]
  obtain h | ⟨h, _⟩ := max_eq_max.1 (h s m) <;> obtain k | ⟨k, _⟩ := max_eq_max.1 (k s m)
  · simp [h, k]
  all_goals right; constructor <;> nlinarith

theorem isAbs_family (h : Family A Y x) : IsAbs A Y (‖x ·‖) := fun ε p => by
  obtain ⟨k, l⟩ := ((tendsto_pow_pow inv_p_pos.le inv_p_lt).eventually_le_const p).exists
  refine ⟨_, pow_mem (limits.sub (limits.apply h ((ℓ : ℚ_[ℓ])⁻¹ ^ k)) (limits.const 1)) (ℓ ^ k), fun s _ => max_eq_max.2 ?_⟩
  have := max_eq_max.1 ((ℓ : ℚ_[ℓ])⁻¹ ^ k • x s).max_norm
  rw [Roots.smul_apply, mul_one] at this
  dsimp only; rw [Pi.pow_apply, norm_pow, ← norm_root_pow k (x s)]
  exact this.imp (by simp +contextual) fun ⟨a, b⟩ => ⟨by grw [a, l], by grw [b, l]⟩

theorem isAbs_leg (h : Family A Y x) (p : 0 < c) (l : ∀ s ∈ Y, c ≤ ‖x s‖) (i : g ∈ limits A Y) (e : ∀ s ∈ Y, ‖g s‖ = ‖x s‖⁻¹)
    (b : IsMap A A Y Y id) {f} (m : f ∈ families A Y) : IsAbs A Y fun s => (x s).leg (f s) := fun ε o => by
  lift ε to NNReal using o.le
  obtain ⟨G, j, d, -, k, H⟩ := h.approx p l m (ε := ε) o
  refine ⟨_, limits.mul (b.mem G j) (pow_mem i k), fun s m => ?_⟩
  obtain ⟨D, H⟩ := H s m
  have q : (x s).blur < 1 := NNReal.rpow_lt_one (inv_lt_one_of_one_lt₀ one_lt_ell) (by simpa using size_pos (norm_pos_iff.1 (p.trans_le (l s m))))
  have H : ‖toC (G s / d s) - (x s).sharp (f s)‖ < max (ε : ℝ) ‖(x s).sharp (f s)‖ := by
    rw [← nnnorm_sharp] at H; exact_mod_cast H.trans_lt (mul_lt_of_lt_one_left (lt_max_of_lt_left o) q)
  dsimp only; rw [← nnnorm_sharp, coe_nnnorm, show ‖toC (G (id s)) * (g ^ k) s‖ = ‖toC (G s / d s)‖ by simp [e s m, D, div_eq_mul_inv]]
  obtain H | H := lt_max_iff.1 H
  exacts [max_of_near H.le, by rw [norm_eq_of_near H]]

variable {u : α → S → Cl}

abbrev ring (u : α → S → Cl) : Subalgebra Cl (S → Cl) := Algebra.adjoin _ (range u)

theorem exists_of_mem_ring {g} (h : g ∈ ring u) : ∃ F : MvPolynomial α Cl, ∀ s, F.eval (u · s) = g s := by
  rw [ring, Algebra.adjoin_range_eq_range_aeval] at h
  obtain ⟨F, rfl⟩ := h
  exact ⟨F, fun s => (MvPolynomial.comp_aeval_apply u (Pi.evalAlgHom Cl _ s) F).symm⟩

theorem Saturated.isMap (h : Saturated Y u) : IsMap (ring u) (ring u) Y Y id :=
  .adjoin (mapsTo_id _) (forall_mem_range.2 fun a => limits.of_mem (Algebra.subset_adjoin ⟨a, rfl⟩) (h.le a))

theorem Saturated.inv_mem (h : Saturated Y u) (m : f ∈ limits (ring u) Y) (p : 0 < c) (l : ∀ s ∈ Y, c ≤ ‖f s‖) : f⁻¹ ∈ limits (ring u) Y := by
  refine ⟨⟨c⁻¹, by positivity, fun s m => by simpa using inv_anti₀ p (l s m)⟩, fun ε o => ?_⟩
  obtain ⟨g, i, k⟩ := m.2 (min (c / 2) (ε * (c * c))) (by positivity)
  have e (s m) : ‖g s‖ = ‖f s‖ := norm_toC (g s) ▸ norm_eq_of_near (by grw [k s m, min_le_left, ← l s m]; linarith)
  obtain ⟨F, E⟩ := exists_of_mem_ring i
  obtain ⟨G, H⟩ := h.exists_inv (f := F) p (fun s m => by rw [E, e s m]; exact l s m) (mul_pos o p)
  refine ⟨G.aeval u, by rw [ring, Algebra.adjoin_range_eq_range_aeval]; exact ⟨G, rfl⟩, fun s m => ?_⟩
  have q := p.trans_le (l s m)
  have a : f s ≠ 0 := norm_pos_iff.1 q
  have b : toC (g s) ≠ 0 := norm_pos_iff.1 (by rwa [norm_toC, e s m])
  specialize H s m; rw [E] at H
  rw [show G.aeval u s = G.eval (u · s) from MvPolynomial.comp_aeval_apply u (Pi.evalAlgHom Cl _ s) G]
  generalize G.eval (u · s) = w at H
  rw [show toC w - f⁻¹ s = -(toC (1 - g s * w) / toC (g s)) - (toC (g s) - f s) / (toC (g s) * f s) by simp; field_simp; ring]
  refine sub_le ?_ ?_
  · grw [norm_neg, norm_div, norm_toC, norm_toC, e s m, div_le_iff₀ q, H, l s m]
  · grw [norm_div, norm_mul, norm_toC, e s m, div_le_iff₀ (mul_pos q q), k s m, min_le_right]; gcongr <;> exact l s m

theorem Saturated.exists_norm_inv (h : Saturated Y u) (m : IsAbs (ring u) Y ρ) (p : 0 < c) (l : ∀ s ∈ Y, c ≤ ρ s) :
    ∃ g ∈ limits (ring u) Y, ∀ s ∈ Y, ‖g s‖ = (ρ s)⁻¹ :=
  let ⟨g, i, e⟩ := m.exists_eq p l; ⟨_, h.inv_mem i p fun s m => e s m ▸ l s m, fun s m => by simp [e s m]⟩

end SteinbergForms.Local
