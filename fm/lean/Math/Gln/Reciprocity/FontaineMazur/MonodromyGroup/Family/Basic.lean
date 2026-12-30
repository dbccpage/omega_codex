import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Degree
import Gln.Reciprocity.FontaineMazur.Ground.Product.Subspaces

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

variable {Λ : DepthSpace} {E E' : Bundle Λ} {P : PrimeDepths Λ} {ι ι' : Type*} {l l' : Filter ℝ} {𝓠 𝓠' : Filter ℕ}
  {F F' : Filter ι} {p : ℕ} {t t' ε ε' θ θ' h h' u : ℝ} {S T S' T' : E.Sub} {Q Q' : Set ℕ} {A B : ℝ → E.Sub}
  {X Y : ι → ℝ → E.Sub}

theorem log_prime_pos (hp : p.Prime) : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)

theorem depth_nonneg (P : PrimeDepths Λ) (p : ℕ) (h : 0 ≤ t) : 0 ≤ t • P p := smul_nonneg h (P.nonneg p)

theorem size_depth (hp : p.Prime) : size (t • P p) = t * log p := by rw [size_smul, P.size_eq hp]

theorem lengthMod_degenerate (h : ¬(p.Prime ∧ 0 < t)) : lengthMod (t • P p) S T = 0 := by
  by_cases hp : p.Prime
  · have : t • P p ≤ 0 := smul_nonpos_of_nonpos_of_nonneg (not_lt.1 fun k => h ⟨hp, k⟩) (P.nonneg p)
    exact le_antisymm ((lengthMod_mono this le_rfl le_rfl).trans_eq (by simp)) (lengthMod_nonneg ..)
  · simp [P.eq_zero hp]

theorem relAt_degenerate (h : ¬(p.Prime ∧ 0 < t)) : relAt P p t S T = 0 := by simp [relAt, lengthMod_degenerate h]

theorem lengthMod_eq_mul_relAt (P : PrimeDepths Λ) (p : ℕ) (t : ℝ) (S T : E.Sub) :
    lengthMod (t • P p) S T = t * log p * relAt P p t S T := by
  by_cases h : p.Prime ∧ 0 < t
  · rw [relAt, mul_div_cancel₀ _ (mul_pos h.2 (log_prime_pos h.1)).ne']
  · simp [relAt, lengthMod_degenerate h]

theorem dist_red_eq_mul_distAt (P : PrimeDepths Λ) (p : ℕ) (t : ℝ) (S T : E.Sub) :
    dist (S.red (t • P p)) (T.red (t • P p)) = t * log p * distAt P p t S T := by
  rw [dist_red, lengthMod_eq_mul_relAt, lengthMod_eq_mul_relAt, distAt, mul_add]

theorem relAt_le_iff (hp : p.Prime) (pos : 0 < t) : relAt P p t S T ≤ ε ↔ lengthMod (t • P p) S T ≤ ε * (t * log p) :=
  div_le_iff₀ (mul_pos pos (log_prime_pos hp))

theorem relAt_of_not_prime (h : ¬p.Prime) : relAt P p t S T = 0 := relAt_degenerate fun k => h k.1

theorem distAt_of_not_prime (h : ¬p.Prime) : distAt P p t S T = 0 := by simp [distAt, relAt_of_not_prime h]

theorem relAt_nonneg : 0 ≤ relAt P p t S T := by
  by_cases h : p.Prime ∧ 0 < t
  · exact div_nonneg (lengthMod_nonneg ..) (mul_pos h.2 (log_prime_pos h.1)).le
  · rw [relAt_degenerate h]

theorem relAt_le_relVal : relAt P p t S T ≤ relVal S T := by
  by_cases h : p.Prime ∧ 0 < t
  · rw [relAt_le_iff h.1 h.2, mul_comm, ← size_depth (P := P) h.1]
    exact lengthMod_le (depth_nonneg P p h.2.le) S T
  · rw [relAt_degenerate h]; exact relVal_nonneg ..

theorem relAt_of_le (h : S ≤ T) : relAt P p t S T = 0 := by simp [relAt, lengthMod_of_le h]

@[simp] theorem relAt_self : relAt P p t S S = 0 := relAt_of_le le_rfl

theorem relAt_triangle (S T U : E.Sub) : relAt P p t S U ≤ relAt P p t S T + relAt P p t T U := by
  by_cases h : p.Prime ∧ 0 < t
  · simp only [relAt, ← add_div]
    exact div_le_div_of_nonneg_right (lengthMod_triangle ..) (mul_pos h.2 (log_prime_pos h.1)).le
  · simp [relAt_degenerate h]

theorem relAt_le_add (S T S' T' : E.Sub) : relAt P p t S T ≤ relAt P p t S' T' + relVal S S' + relVal T' T := by
  linarith [relAt_triangle (P := P) (p := p) (t := t) S S' T, relAt_triangle (P := P) (p := p) (t := t) S' T' T,
    (relAt_le_relVal : relAt P p t S S' ≤ _), (relAt_le_relVal : relAt P p t T' T ≤ _)]

theorem relAt_mono (hS : S ≤ S') (hT : T' ≤ T) : relAt P p t S T ≤ relAt P p t S' T' := by
  simpa [relVal_eq_zero_iff.2 hS, relVal_eq_zero_iff.2 hT] using relAt_le_add (P := P) (p := p) (t := t) S T S' T'

theorem relAt_mono_depth (le : t ≤ t') : relAt P p t S T ≤ relAt P p t' S T := by
  by_cases h : p.Prime ∧ 0 < t
  · have := log_prime_pos h.1
    rw [relAt, relAt, div_le_div_iff₀ (mul_pos h.2 this) (mul_pos (h.2.trans_le le) this)]
    nlinarith [mul_lengthMod_smul_le (P.nonneg p) h.2.le le S T]
  · rw [relAt_degenerate h]; exact relAt_nonneg

theorem relAt_sub_relAt (hp : p.Prime) (pos : 0 < t) (S T : E.Sub) :
    relAt P p t S T - relAt P p t T S = val S - val T := by
  rw [relAt, relAt, ← sub_div, lengthMod_sub_lengthMod (depth_nonneg P p pos.le), size_depth hp,
    mul_div_cancel_left₀ _ (mul_pos pos (log_prime_pos hp)).ne']

@[simp] theorem relAt_map (e : Embedding E E') : relAt P p t (e.sub S) (e.sub T) = relAt P p t S T := by simp [relAt]

@[simp] theorem distAt_map (e : Embedding E E') : distAt P p t (e.sub S) (e.sub T) = distAt P p t S T := by simp [distAt]

theorem distAt_comm (S T : E.Sub) : distAt P p t S T = distAt P p t T S := add_comm ..

@[simp] theorem distAt_self : distAt P p t S S = 0 := by simp [distAt]

theorem distAt_nonneg : 0 ≤ distAt P p t S T := add_nonneg relAt_nonneg relAt_nonneg

theorem relAt_le_distAt : relAt P p t S T ≤ distAt P p t S T := le_add_of_nonneg_right relAt_nonneg

theorem relAt_le_distAt' : relAt P p t T S ≤ distAt P p t S T := le_add_of_nonneg_left relAt_nonneg

theorem distAt_le_dist : distAt P p t S T ≤ dist S T :=
  (add_le_add relAt_le_relVal relAt_le_relVal).trans (dist_eq_relVal_add_relVal S T).ge

theorem distAt_triangle (S T U : E.Sub) : distAt P p t S U ≤ distAt P p t S T + distAt P p t T U := by
  simp only [distAt]
  linarith [relAt_triangle (P := P) (p := p) (t := t) S T U, relAt_triangle (P := P) (p := p) (t := t) U T S]

theorem distAt_le_add (S T S' T' : E.Sub) : distAt P p t S T ≤ distAt P p t S' T' + dist S' S + dist T' T := by
  simp only [distAt, dist_eq_relVal_add_relVal]
  linarith [relAt_le_add (P := P) (p := p) (t := t) S T S' T', relAt_le_add (P := P) (p := p) (t := t) T S T' S']

theorem distAt_mono_depth (le : t ≤ t') : distAt P p t S T ≤ distAt P p t' S T :=
  add_le_add (relAt_mono_depth le) (relAt_mono_depth le)

theorem abs_val_sub_le_distAt (hp : p.Prime) (pos : 0 < t) : |val S - val T| ≤ distAt P p t S T := by
  rw [← relAt_sub_relAt (P := P) hp pos, distAt, abs_le]
  constructor <;> linarith [(relAt_nonneg : 0 ≤ relAt P p t S T), (relAt_nonneg : 0 ≤ relAt P p t T S)]

namespace NearHeight

theorem nonneg (hS : NearHeight S ε h) : 0 ≤ ε := dist_nonneg.trans hS.choose_spec.1

theorem of_degGE (hS : S.DegGE (-h)) (hε : 0 ≤ ε) : NearHeight S ε h := ⟨S, by simpa, hS⟩

theorem mono (hS : NearHeight S ε h) (hε : ε ≤ ε') (hh : h ≤ h') : NearHeight S ε' h' :=
  hS.imp fun _ k => ⟨k.1.trans hε, k.2.1, (neg_le_neg hh).trans k.2.2⟩

theorem of_dist_le (hS : NearHeight S ε h) (near : dist S T ≤ ε') : NearHeight T (ε + ε') h :=
  hS.imp fun _ k => ⟨(dist_triangle _ S _).trans (add_le_add k.1 near), k.2⟩

theorem map (hS : NearHeight S ε h) (e : Embedding E E') : NearHeight (e.sub S) ε h :=
  have ⟨T, d, k⟩ := hS
  ⟨e.sub T, by simpa, e.degGE_sub k⟩

variable [E.IsNeutral]

theorem sup_and_inf (hS : NearHeight S ε h) (hT : NearHeight T ε' h') :
    NearHeight (S ⊔ T) (ε + ε') (h + h') ∧ NearHeight (S ⊓ T) (ε + ε') (h + h') := by
  obtain ⟨S', dS, kS⟩ := hS
  obtain ⟨T', dT, kT⟩ := hT
  have a := liouville kS.1 kT.1 (le_refl (0 : Λ))
  have b := Bundle.IsNeutral.deg_nonpos (kS.1.sup kT.1)
  have c := Bundle.IsNeutral.deg_nonpos (kS.1.inf kT.1)
  rw [contact_zero] at a
  exact ⟨⟨S' ⊔ T', (dist_sup_sup_le_add ..).trans (add_le_add dS dT), kS.1.sup kT.1, by linarith [kS.2, kT.2]⟩,
    S' ⊓ T', (dist_inf_inf_le_add ..).trans (add_le_add dS dT), kS.1.inf kT.1, by linarith [kS.2, kT.2]⟩

theorem sup (hS : NearHeight S ε h) (hT : NearHeight T ε' h') : NearHeight (S ⊔ T) (ε + ε') (h + h') := (hS.sup_and_inf hT).1

theorem inf (hS : NearHeight S ε h) (hT : NearHeight T ε' h') : NearHeight (S ⊓ T) (ε + ε') (h + h') := (hS.sup_and_inf hT).2

theorem contact_le {δ : Λ} (hS : NearHeight S ε h) (hT : NearHeight T ε' h') (hδ : 0 ≤ δ) :
    contact δ S T ≤ size δ * (ε + ε') + (h + h') := by
  obtain ⟨S', dS, kS⟩ := hS
  obtain ⟨T', dT, kT⟩ := hT
  linarith [contact_le_of_degGE hδ kS kT, (abs_le.1 (abs_contact_sub_le hδ S' T' S T)).1,
    mul_le_mul_of_nonneg_left (add_le_add dS dT) (size_nonneg hδ)]

end NearHeight

namespace IsRange

variable (l) [k : IsRange l]

theorem atTop_le : atTop ≤ l := by rcases k.eq with rfl | rfl <;> simp

theorem neBot : l.NeBot := neBot_of_le (atTop_le l)

theorem tendsto_add (c : ℝ) : Tendsto (· + c) l l := by
  rcases k.eq with rfl | rfl
  exacts [tendsto_top, tendsto_atTop_add_const_right _ _ tendsto_id]

variable {l} in
theorem forall_ge {q : ℝ → Prop} (h : ∀ᶠ u in l, q u) : ∀ᶠ u in l, ∀ v, u ≤ v → q v := by
  rcases k.eq with rfl | rfl
  exacts [.of_forall fun _ v _ => h v, eventually_forall_ge_atTop.2 h]

end IsRange

theorem le_add_log (u : ℝ) (p : ℕ) : u ≤ u + log p := le_add_of_nonneg_right (log_natCast_nonneg p)

theorem InvariantAt.mono (h : InvariantAt P Q ε θ A u) (sub : Q' ⊆ Q) (le : ε ≤ ε') (pos : 0 < θ') (lower : θ' ≤ θ) :
    InvariantAt P Q' ε' θ' A u where
  dist_le v hv := (h.dist_le v ⟨hv.1, by linarith [hv.2]⟩).trans le
  height := h.height.mono le (by gcongr)
  distAt_le p hp large := (distAt_mono_depth (by gcongr)).trans
    ((h.distAt_le p (sub hp) ((inv_anti₀ pos lower).trans large)).trans le)

namespace Invariant

theorem nonneg [IsRange l] (h : Invariant P l Q ε A) : 0 ≤ ε :=
  have := IsRange.neBot l
  h.choose_spec.2.exists.choose_spec.height.nonneg

theorem mono (h : Invariant P l Q ε A) (sub : Q' ⊆ Q) (le : ε ≤ ε') : Invariant P l Q' ε' A :=
  h.imp fun _ h => ⟨h.1, h.2.mono fun _ k => k.mono sub le h.1 le_rfl⟩

theorem filter_mono (h : Invariant P l Q ε A) (le : l' ≤ l) : Invariant P l' Q ε A := h.imp fun _ h => ⟨h.1, le h.2⟩

theorem eventually (h : Invariant P l Q ε A) : ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ u in l, InvariantAt P Q ε θ A u := by
  obtain ⟨θ, pos, h⟩ := h
  filter_upwards [Ioo_mem_nhdsGT pos] with θ' k using h.mono fun _ h => h.mono le_rfl le_rfl k.1 k.2.le

theorem of_bounds {r k N : ℝ} (hr : 0 < r) (hθ : 0 < θ) (h : ∀ᶠ u in l, (∀ v ∈ Icc u (u + r), dist (A u) (A v) ≤ ε) ∧
    NearHeight (A u) ε (k * exp u) ∧ ∀ p ∈ Q, p.Prime → N ≤ p → distAt P p (θ * exp u) (A u) (A (u + log p)) ≤ ε) :
    Invariant P l Q ε A := by
  obtain ⟨s, ⟨pos, lt⟩, large⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT (lt_min hr hθ))
    (tendsto_inv_nhdsGT_zero.eventually_ge_atTop (max k N))).exists
  rw [lt_min_iff] at lt
  rw [max_le_iff] at large
  refine ⟨s, pos, h.mono fun u ⟨a, b, c⟩ => ⟨fun v hv => a v ⟨hv.1, by linarith [hv.2]⟩, b.mono le_rfl ?_, fun p hp le => ?_⟩⟩
  · rw [div_eq_inv_mul]; gcongr; exact large.1
  · by_cases prime : p.Prime
    · exact (distAt_mono_depth (by gcongr; exact lt.2.le)).trans (c p hp prime (large.2.trans le))
    · rw [distAt_of_not_prime prime]; exact b.nonneg

theorem of_congruent {N : ℝ} (h : Invariant P l Q' ε A) (hθ : 0 < θ)
    (near : ∀ᶠ u in l, ∀ p ∈ Q, p.Prime → N ≤ p → distAt P p (θ * exp u) (A u) (A (u + log p)) ≤ ε) : Invariant P l Q ε A :=
  have ⟨r, pos, h⟩ := h
  of_bounds (k := r⁻¹) pos hθ ((h.and near).mono fun _ h => ⟨h.1.dist_le, div_eq_inv_mul _ r ▸ h.1.height, h.2⟩)

theorem of_dist_le [IsRange l] (h : Invariant P l Q ε A) (near : ∀ᶠ u in l, dist (A u) (B u) ≤ ε') :
    Invariant P l Q (ε + 2 * ε') B := by
  refine h.imp fun θ h => ⟨h.1, ?_⟩
  filter_upwards [h.2, IsRange.forall_ge near] with u h near
  have here := near u le_rfl
  refine ⟨fun v hv => ?_, (h.height.of_dist_le here).mono (by linarith [dist_nonneg.trans here]) le_rfl, fun p hp le => ?_⟩
  · linarith [dist_triangle4 (B u) (A u) (A v) (B v), dist_comm (A u) (B u), near v hv.1, h.dist_le v hv]
  · refine (distAt_le_add _ _ (A u) (A (u + log p))).trans ?_
    linarith [h.distAt_le p hp le, near _ (le_add_log u p)]

theorem map (h : Invariant P l Q ε A) (e : Embedding E E') : Invariant P l Q ε fun u => e.sub (A u) :=
  h.imp fun _ h => ⟨h.1, h.2.mono fun _ h =>
    ⟨by simpa only [e.dist_sub] using h.dist_le, h.height.map e, by simpa only [distAt_map] using h.distAt_le⟩⟩

theorem shift [IsRange l] (h : Invariant P l Q ε A) (c : ℝ) : Invariant P l Q ε fun u => A (u + c) := by
  obtain ⟨θ, pos, h⟩ := h
  refine of_bounds (k := exp c / θ) (N := θ⁻¹) pos (mul_pos pos (exp_pos c)) ?_
  filter_upwards [(IsRange.tendsto_add l c).eventually h] with u h
  refine ⟨fun v hv => h.dist_le _ ⟨by linarith [hv.1], by linarith [hv.2]⟩,
    h.height.mono le_rfl (le_of_eq (by rw [exp_add]; ring)), fun p hp _ le => ?_⟩
  rw [add_right_comm, mul_assoc, ← exp_add, add_comm c]
  exact h.distAt_le p hp le

end Invariant

namespace Fine

theorem mono (h : Fine P l 𝓠 F X) (le : 𝓠' ≤ 𝓠) : Fine P l 𝓠' F X := fun ε pos => (h ε pos).imp fun _ h => ⟨le h.1, h.2⟩

theorem germ (h : Fine P ⊤ 𝓠 F X) : Fine P l 𝓠 F X := fun ε pos =>
  (h ε pos).imp fun _ h => ⟨h.1, h.2.mono fun _ h => h.filter_mono le_top⟩

theorem comp (h : Fine P l 𝓠 F X) {F' : Filter ι'} {f : ι' → ι} (lim : Tendsto f F' F) : Fine P l 𝓠 F' fun i => X (f i) :=
  fun ε pos => (h ε pos).imp fun _ h => ⟨h.1, lim.eventually h.2⟩

theorem tame (h : Fine P l 𝓠 F X) (pos : 0 < ε) : ∀ᶠ i in F, Invariant P l ∅ ε (X i) :=
  (h ε pos).choose_spec.2.mono fun _ h => h.mono (empty_subset _) le_rfl

theorem map (h : Fine P l 𝓠 F X) (e : ι → Embedding E E') : Fine P l 𝓠 F fun i u => (e i).sub (X i u) := fun ε pos =>
  (h ε pos).imp fun _ h => ⟨h.1, h.2.mono fun _ h => h.map _⟩

theorem shift [IsRange l] (h : Fine P l 𝓠 F X) (c : ι → ℝ) : Fine P l 𝓠 F fun i u => X i (u + c i) := fun ε pos =>
  (h ε pos).imp fun _ h => ⟨h.1, h.2.mono fun _ h => h.shift _⟩

theorem of_approx [IsRange l]
    (h : ∀ ε > (0 : ℝ), ∃ Y : ι → ℝ → E.Sub, Fine P l 𝓠 F Y ∧ ∀ᶠ i in F, ∀ᶠ u in l, dist (Y i u) (X i u) ≤ ε) :
    Fine P l 𝓠 F X := fun ε pos => by
  obtain ⟨Y, fine, near⟩ := h (ε / 3) (by positivity)
  exact (fine (ε / 3) (by positivity)).imp fun _ h =>
    ⟨h.1, (h.2.and near).mono fun _ h => (h.1.of_dist_le h.2).mono le_rfl (by linarith)⟩

end Fine

theorem fine_top_iff : Fine P l ⊤ F X ↔ ∀ ε > (0 : ℝ), ∀ᶠ i in F, Invariant P l univ ε (X i) := by simp [Fine]

theorem fine_bot_iff : Fine P l ⊥ F X ↔ ∀ ε > (0 : ℝ), ∀ᶠ i in F, Invariant P l ∅ ε (X i) :=
  ⟨fun h _ => h.tame, fun h ε pos => ⟨∅, trivial, h ε pos⟩⟩

theorem rational_iff : Rational P l A ↔ ∀ ε > (0 : ℝ), Invariant P l univ ε A := by simp [Algebraic]

theorem algebraic_iff_fine : Algebraic P l 𝓠 A ↔ Fine P l 𝓠 (⊤ : Filter Unit) fun _ => A := by simp [Algebraic, Fine]

theorem tame_iff : Tame P l A ↔ ∀ ε > (0 : ℝ), Invariant P l ∅ ε A := by
  rw [Tame, algebraic_iff_fine, fine_bot_iff]; simp

theorem fine_of_rational (h : ∀ᶠ i in F, Rational P l (X i)) : Fine P l 𝓠 F X := fun ε pos =>
  ⟨univ, univ_mem, h.mono fun _ h => rational_iff.1 h ε pos⟩

theorem fine_of_tame (h : ∀ᶠ i in F, Tame P l (X i)) : Fine P l ⊥ F X :=
  fine_bot_iff.2 fun ε pos => h.mono fun _ h => tame_iff.1 h ε pos

namespace Algebraic

theorem fine (h : Algebraic P l 𝓠 A) : Fine P l 𝓠 F fun _ => A := fun ε pos =>
  (h ε pos).imp fun _ h => ⟨h.1, .of_forall fun _ => h.2⟩

theorem mono (h : Algebraic P l 𝓠 A) (le : 𝓠' ≤ 𝓠) : Algebraic P l 𝓠' A := algebraic_iff_fine.2 (h.fine.mono le)

theorem of_rational (h : Rational P l A) : Algebraic P l 𝓠 A := mono h le_top

theorem tame (h : Algebraic P l 𝓠 A) : Tame P l A := h.mono bot_le

theorem germ (h : Algebraic P ⊤ 𝓠 A) : Algebraic P l 𝓠 A := algebraic_iff_fine.2 h.fine.germ

theorem map (h : Algebraic P l 𝓠 A) (e : Embedding E E') : Algebraic P l 𝓠 fun u => e.sub (A u) :=
  algebraic_iff_fine.2 (h.fine.map fun _ => e)

theorem shift [IsRange l] (h : Algebraic P l 𝓠 A) (c : ℝ) : Algebraic P l 𝓠 fun u => A (u + c) :=
  algebraic_iff_fine.2 (h.fine.shift fun _ => c)

theorem of_approx [IsRange l] (h : ∀ ε > (0 : ℝ), ∃ B : ℝ → E.Sub, Algebraic P l 𝓠 B ∧ ∀ᶠ u in l, dist (B u) (A u) ≤ ε) :
    Algebraic P l 𝓠 A := algebraic_iff_fine.2 <| .of_approx fun ε pos =>
  have ⟨_, h, near⟩ := h ε pos
  ⟨_, h.fine, .of_forall fun _ => near⟩

theorem of_tendsto [IsRange l] (h : Algebraic P l 𝓠 A) (lim : Tendsto (fun u => dist (A u) (B u)) l (𝓝 0)) :
    Algebraic P l 𝓠 B := of_approx fun _ pos => ⟨A, h, lim.eventually_le_const pos⟩

theorem congr [IsRange l] (h : Algebraic P l 𝓠 A) (eq : A =ᶠ[l] B) : Algebraic P l 𝓠 B :=
  of_approx fun _ pos => ⟨A, h, eq.mono fun _ eq => by simpa [eq] using pos.le⟩

theorem const (h : S.DegGE 0) : Algebraic P l 𝓠 fun _ => S := fun ε pos =>
  ⟨univ, univ_mem, .of_bounds (k := 0) (N := 0) one_pos one_pos (.of_forall fun _ =>
    ⟨by simp [pos.le], .of_degGE (by simpa) pos.le, by simp [pos.le]⟩)⟩

theorem const_germ (S : E.Sub) : Algebraic P atTop 𝓠 fun _ => S := fun ε pos => by
  obtain ⟨T, fin, near⟩ := E.dense_finDeg.exists_dist_lt S pos
  refine ⟨univ, univ_mem, .of_bounds (k := 1) (N := 0) one_pos one_pos ?_⟩
  filter_upwards [tendsto_exp_atTop.eventually_ge_atTop (-T.deg)] with u le
  exact ⟨by simp [pos.le], ⟨T, dist_comm S T ▸ near.le, fin, by linarith⟩, by simp [pos.le]⟩

protected theorem bot : Algebraic P l 𝓠 fun _ => (⊥ : E.Sub) := const ⟨.bot, by simp⟩

protected theorem top [E.IsNeutral] : Algebraic P l 𝓠 fun _ => (⊤ : E.Sub) := const ⟨.top, by simp⟩

end Algebraic

section Ground

variable {G : Ground Λ} {A : ℝ → G.Sub} {X : ι → ℝ → G.Sub}

theorem Invariant.left (h : Invariant P l Q ε A) : Invariant P l Q ε fun u => G.tensor.left (A u) := G.left_eq ▸ h.map _

theorem Invariant.right (h : Invariant P l Q ε A) : Invariant P l Q ε fun u => G.tensor.right (A u) := G.right_eq ▸ h.map _

theorem Fine.left (h : Fine P l 𝓠 F X) : Fine P l 𝓠 F fun i u => G.tensor.left (X i u) := G.left_eq ▸ h.map _

theorem Fine.right (h : Fine P l 𝓠 F X) : Fine P l 𝓠 F fun i u => G.tensor.right (X i u) := G.right_eq ▸ h.map _

theorem Algebraic.left (h : Algebraic P l 𝓠 A) : Algebraic P l 𝓠 fun u => G.tensor.left (A u) := G.left_eq ▸ h.map _

theorem Algebraic.right (h : Algebraic P l 𝓠 A) : Algebraic P l 𝓠 fun u => G.tensor.right (A u) := G.right_eq ▸ h.map _

end Ground

end FontaineMazurTheory.Monodromy
