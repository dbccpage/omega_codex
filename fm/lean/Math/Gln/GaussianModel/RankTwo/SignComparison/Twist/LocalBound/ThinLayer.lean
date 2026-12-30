import Gln.GaussianModel.RankTwo.SignComparison.Twist.LocalBound.LatticeProductHull
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.SampledSystems

noncomputable section
namespace RankTwoForms.Same.Twist
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Filter Topology
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {R S : Set Site} {N C C' : K.Sub Unit} {A E : P → K.Sub Unit} {v w : Weight P} {M Z : Samp K P}
  {Λ Λ' x c δ ε θ : ℝ}

variable (K P) in
structure LayerData₂ where
  sites : Set Site
  Y : K.Mod Unit
  B : P → K.Mod Unit
  (θ r κ : ℝ)
  layer : Layer sites Y B
  pos : 0 < θ ∧ 0 < r ∧ 0 < κ
  rank (z) : ∃ C, On sites C ∧ sub C ≤ B z ∧ exc (span Y) C ≤ r

namespace LayerData₂
variable (D : LayerData₂ K P)

def Thin (w : Weight P) (δ : ℝ) : Prop := D.θ < δ ∧ w.lenShare D.B (twist D.θ D.Y) ≤ δ * (D.θ * D.r)

def part (v : Weight P) (C : K.Sub Unit) (A : P → K.Sub Unit) (Λ : ℝ) : ℝ :=
  (v.lenHull (Λ * D.κ) (D.Y ⊓ sub C) fun z => D.B z ⊔ sub (A z)) / (D.κ * (D.θ * D.r))

def hull (v : Weight P) (M : Samp K P) (Λ : ℝ) : ℝ := tensHull D.Y D.B v M (Λ * D.κ) / (D.κ * (D.θ * D.r))

theorem hull_mono (v M) (o : Λ ≤ Λ') (p : 0 ≤ Λ := by positivity) : D.hull v M Λ ≤ D.hull v M Λ' := by
  have ⟨_, _, _⟩ := D.pos
  unfold hull; gcongr; exact D.layer.hull_mono _ _ (by gcongr)

theorem hull_nonneg (v M) (Λ : ℝ) (p : 0 ≤ Λ := by positivity) : 0 ≤ D.hull v M Λ :=
  have ⟨_, _, _⟩ := D.pos; div_nonneg (D.layer.hull_nonneg _ _ _) (by positivity)

theorem exists_mul {T : Set Site} (t : T.Countable) (d : Disjoint D.sites T) (n : On T N) (a : ∀ z, On T (A z)) (l : ∀ z, A z ≤ N)
    (r : ∀ z, (sampledSystem₂ N A).rank z = x) (p : 0 < x) (h : D.Thin w δ) : ∃ D' : LayerData₂ K P, D'.Thin w δ ∧ D'.sites = D.sites ∪ T ∧
      (D'.hull = fun v M Λ => D.hull v (M * sampledSystem₂ N A) Λ / x) ∧ ∀ v C E Λ, D'.part v C E Λ = D.part v (N ⊓ C) (fun z => A z ⊔ E z) Λ / x := by
  have := HasLim.of_on t a
  have ⟨_, _, _⟩ := D.pos
  have ⟨_, y, b, _, u⟩ := D.layer
  simp only [Samp.rank_sampledSystem] at r
  refine ⟨⟨_, _, _, D.θ, D.r * x, D.κ, D.layer.mul t n a, ⟨‹_›, by positivity, ‹_›⟩, fun z => ?_⟩, ⟨h.1, ?_⟩, rfl, ?_, fun v C E Λ => ?_⟩
  · obtain ⟨C, o, i, k⟩ := D.rank z
    have := a z
    refine ⟨C ⊔ A z, by sites, by rw [Hom.map_sup]; gcongr, ?_⟩
    rw [Hom.map_inf, span_sub, excess_inf_sup_of_on_compl₂ (Lies.span y) o (On.compl n d) (On.compl this d), r]; gcongr
  · have e z : len (twist D.θ (D.Y ⊓ sub N)) (D.B z ⊔ sub (A z)) = x * len (twist D.θ D.Y) (D.B z) := by
      have := u.within z
      rw [Hom.map_inf, twist_sub, len_inf_sub (l z) (twist D.θ D.Y) (D.B z) (On.compl n d) (On.compl (a z) d) (i := b z), r]
    simp only [Weight.lenShare, e, w.const_mul]
    exact (mul_le_mul_of_nonneg_left h.2 p.le).trans_eq (by ring)
  · funext v M Λ
    simp only [hull, D.layer.hull_mul t d n a l]; field_simp
  · simp only [part, Hom.map_inf, Hom.map_sup, inf_assoc, sup_assoc]; field_simp

theorem exists_off (c : R.Countable) (h : D.Thin w δ) : ∃ D' : LayerData₂ K P, D'.Thin w δ ∧ Disjoint R D'.sites ∧ D'.hull = D.hull := by
  obtain ⟨g, d⟩ := Site.exists_disjoint D.layer.countable c
  refine ⟨⟨_, _, _, D.θ, D.r, D.κ, D.layer.move g, D.pos, fun z => ?_⟩, ⟨h.1, ?_⟩, d, ?_⟩
  · obtain ⟨C, o, i, k⟩ := D.rank z
    exact ⟨_, On.image o g, move_sub g C ▸ (move g).mono i, by simpa⟩
  · dsimp only; rw [← move_twist, w.lenShare_move]; exact h.2
  · funext v M Λ; simp only [hull, D.layer.hull_move]

theorem Thin.mono {D : LayerData₂ K P} (h : D.Thin w δ) (l : δ ≤ ε) : D.Thin w ε := have ⟨_, _, _⟩ := D.pos; ⟨h.1.trans_le l, h.2.trans (by gcongr)⟩

theorem len_le {J : K.Mod Unit} {A : K.Sub Unit} (i : C' ≤ C) (j : J ≤ D.Y) (o : Lies D.sites J) (c : On D.sitesᶜ C) (c' : On D.sitesᶜ C') (a : On D.sitesᶜ A) (z) :
    len (J ⊓ sub C) (D.B z ⊔ sub A) ≤
      len (J ⊓ sub C') (D.B z ⊔ sub A) + (D.θ * D.r * (excMod D.θ C A - excMod D.θ C' A) + len (twist D.θ D.Y) (D.B z)) := by
  obtain ⟨G, g, le, k⟩ := D.rank z
  have ⟨_, _, _⟩ := D.pos
  have := D.layer.bounded; have := D.layer.within.within z
  have e := len_smul_target_left g a (lat C) (lat C' ⊔ ball D.θ) J
  have p : A.pow Unit = A := by ext x; simp
  rw [p, smul_eq_mul, smul_eq_mul, sup_mul_eq, ball_mul_eq, mul_comm _ J, mul_comm _ J, mul_lat, mul_lat, Hom.map_sup] at e
  have f := len_sup_eq (lat C) (lat C') (sub A ⊔ ball D.θ)
  have h := len_sup_eq (J ⊓ sub C) (J ⊓ sub C') (D.B z ⊔ sub A)
  rw [sup_of_le_left (by gcongr : lat C' ≤ lat C), sup_comm (sub A), ← sup_assoc, sup_comm (ball _)] at f
  rw [sup_of_le_left (inf_le_inf_left J (sub.mono i))] at h
  have t := (twist D.θ).mono j
  have u := len_triangle (J ⊓ sub C) (J ⊓ sub C' ⊔ twist D.θ J ⊔ (sub G ⊔ sub A)) (J ⊓ sub C' ⊔ (D.B z ⊔ sub A))
  have u' := len_mono_left (X := J ⊓ sub C' ⊔ twist D.θ J ⊔ (sub G ⊔ sub A)) (Y := twist D.θ D.Y ⊔ (J ⊓ sub C' ⊔ (D.B z ⊔ sub A))) (by order)
    (J ⊓ sub C' ⊔ (D.B z ⊔ sub A))
  rw [len_sup] at u'
  have u'' := len_mono_right (twist D.θ D.Y) (Z := D.B z) (Y := J ⊓ sub C' ⊔ (D.B z ⊔ sub A)) (by order)
  have m := mul_le_mul_of_nonneg_left ((excess_mono₃ (span.mono j) le_rfl).trans k) (len_nonneg (lat C) (lat C' ⊔ ball D.θ ⊔ sub A))
  rw [show D.θ * D.r * (excMod D.θ C A - excMod D.θ C' A) = D.r * (len (lat C) (sub A ⊔ ball D.θ) - len (lat C') (sub A ⊔ ball D.θ)) by
    unfold excMod; field_simp, f]
  linarith

end LayerData₂

variable (K) in
def thin (w : Weight P) : Filter (LayerData₂ K P) where
  sets := {s | ∃ δ > 0, ∃ R : Set Site, R.Countable ∧ ∀ D : LayerData₂ K P, D.Thin w δ → Disjoint R D.sites → D ∈ s}
  univ_sets := ⟨1, one_pos, ∅, by simp⟩
  sets_of_superset := fun ⟨δ, p, R, c, h⟩ l => ⟨δ, p, R, c, fun D a b => l (h D a b)⟩
  inter_sets := fun ⟨_, p, _, c, h⟩ ⟨_, p', _, c', h'⟩ => ⟨_, lt_min p p', _, c.union c', fun D a b =>
    ⟨h D (a.mono inf_le_left) (b.mono_left le_sup_left), h' D (a.mono inf_le_right) (b.mono_left le_sup_right)⟩⟩

theorem thin_le (s : Set P) : thin K w ≤ thin K (w.restrict s) := fun _ ⟨δ, p, R, c, h⟩ =>
  ⟨δ, p, R, c, fun D a => h D ⟨a.1, (w.lenShare_restrict_le s _ _ (by within_all [D.layer.within])).trans a.2⟩⟩

theorem exists_thin {p : (Weight P → Samp K P → ℝ → ℝ) → Prop} (h : ∀ᶠ D in thin K w, p D.hull) :
    ∃ δ > 0, ∀ D : LayerData₂ K P, D.Thin w δ → ∀ (Z : Samp K P) x, (∀ z, Z.rank z = x) → 0 < x → p fun v M Λ => D.hull v (M * Z) Λ / x := by
  obtain ⟨δ, q, R, c, h⟩ := h
  refine ⟨δ, q, fun D t Z x r q => ?_⟩
  obtain ⟨N, A, T, u, d, n, a, l, rfl⟩ := Z.exists_off D.layer.countable
  obtain ⟨D', t, -, e, -⟩ := D.exists_mul u d n a l r q t
  obtain ⟨D', t, d, e'⟩ := D'.exists_off c t
  exact e ▸ e' ▸ h D' t d

theorem thin_mul {p : (Weight P → Samp K P → ℝ → ℝ) → Prop} (h : ∀ᶠ D in thin K w, p D.hull) (r : ∀ z, Z.rank z = x) (q : 0 < x) :
    ∀ᶠ D in thin K w, p fun v M Λ => D.hull v (M * Z) Λ / x :=
  have ⟨δ, p, h⟩ := exists_thin h; ⟨δ, p, ∅, by simp, fun D t _ => h D t Z x r q⟩

theorem thin_off (N : K.Sub Unit) (A : P → K.Sub Unit) [HasLim A] : ∀ᶠ D in thin K w, On D.sitesᶜ N ∧ ∀ z, On D.sitesᶜ (A z) :=
  have ⟨R, c, n, a⟩ := exists_common_sites N A; ⟨1, one_pos, R, c, fun _ _ d => ⟨On.compl n d.symm, fun z => On.compl (a z) d.symm⟩⟩

theorem thin_eq [HasLim A] (l : ∀ z, A z ≤ N) : ∀ᶠ D in thin K w, ∀ v Λ, D.hull v (sampledSystem₂ N A) Λ = D.part v N A Λ :=
  (thin_off N A).mono fun D ⟨n, a⟩ v Λ => by rw [LayerData₂.hull, D.layer.eq l n a]; rfl

theorem thin_share [HasLim A] (i : C' ≤ C) (h : v.limShare A C < v.share (fun z => red (A z)) (red C') + c) : ∀ᶠ D in thin K v, ∀ J ≤ D.Y, Lies D.sites J →
    v.lenShare (fun z => D.B z ⊔ sub (A z)) (J ⊓ sub C) ≤ v.lenShare (fun z => D.B z ⊔ sub (A z)) (J ⊓ sub C') + c * (D.θ * D.r) := by
  obtain ⟨b, h, k⟩ := exists_between h
  obtain ⟨δ, p, h⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 ((v.tendsto_limShare A C).eventually_le_const h)
  have t {δ} (p : 0 < δ) : ∀ᶠ D in thin K v, D.Thin v δ := ⟨δ, p, ∅, by simp, fun _ t _ => t⟩
  filter_upwards [thin_off C A, thin_off C' A, t p, t (sub_pos.2 k)] with D ⟨n, a⟩ ⟨n', _⟩ ⟨t, _⟩ ⟨_, s⟩ J j o
  have ⟨q, _, _⟩ := D.pos
  have := D.layer.within
  have := bdd_len (J ⊓ sub C) fun z => D.B z ⊔ sub (A z); have := bdd_len (J ⊓ sub C') fun z => D.B z ⊔ sub (A z)
  have := bdd_len (twist D.θ D.Y) D.B
  have : Bdd fun z => excMod D.θ C (A z) := bdd_excMod D.θ _ _
  have : Bdd fun z => excMod D.θ C' (A z) := bdd_excMod D.θ _ _
  have m := v.mono fun z => D.len_le i j o n n' (a z) z
  rw [v.map_add, v.map_add, v.const_mul, v.map_sub] at m
  unfold Weight.lenShare at s ⊢
  linear_combination m + s + D.θ * D.r * (h ⟨q, t⟩ + v.share_red_le_excMod D.θ A C')

theorem _root_.RankTwoForms.Samp.Steady.limShare_le [HasLim A] (h : (sampledSystem₂ N A).Steady v) (C) : v.limShare A C ≤ v.share (fun z => red (N ⊓ A z)) (red C) := by
  obtain ⟨g, -, e⟩ := Samp.exists_perm N A
  have : v.SteadyUnderRelations fun z => N ⊓ A z := by simpa only [e, ← perm_mul, inv_mul_cancel, perm_one] using Weight.SteadyUnderRelations.perm h g⁻¹
  refine (v.le_limShare fun θ p => (v.limShare_le θ A C).trans (v.mono (fun z => ?_) (bdd_excMod θ _ _) (bdd_excMod θ _ _))).trans (this.steady C)
  exact div_le_div_of_nonneg_right (len_mono_right _ (sup_le_sup_right (sub.mono inf_le_right) _)) p.le

theorem thin_small [HasLim A] (h : v.limShare A C < c) : ∀ᶠ D in thin K v, v.lenShare (fun z => D.B z ⊔ sub (A z)) (D.Y ⊓ sub C) ≤ c * (D.θ * D.r) :=
  (thin_share bot_le (h.trans_le (le_add_of_nonneg_left (v.share_nonneg ..)))).mono fun D h => by simpa using h _ le_rfl D.layer.lies

theorem thin_generates [HasLim A] (s : (sampledSystem₂ N A).Steady v) (l : ∀ z, A z ≤ N) (r : ∀ z, exc N (A z) = x) (i : C ≤ N)
    (h : x * v.mass < v.share (fun z => red (A z)) (red C) + c) (Λ : ℝ) (p : 0 ≤ Λ := by positivity) (q : 0 ≤ x := by positivity) :
    ∀ᶠ D in thin K v, x * D.hull v 1 Λ ≤ D.part v C A Λ + Λ * c := by
  have k : v.limShare A N ≤ x * v.mass := (s.limShare_le N).trans_eq <| by
    have e (z) : exc (red N) (red (N ⊓ A z)) = x := by
      simpa only [Samp.map_sampled, Samp.rank_sampledSystem, r] using congrFun (Samp.rank_map (X := sampledSystem₂ N A) (x := red)) z
    simp [Weight.share, e, mul_comm]
  filter_upwards [thin_share i (k.trans_lt h), thin_off N A, thin_off C A] with D h ⟨n, a⟩ ⟨o, _⟩
  have ⟨_, _, _⟩ := D.pos
  have ⟨t, y, b, _, u⟩ := D.layer
  have := v.mul_lenHull_le_of_lenShare (Z := lat C) (B := D.B) (C := fun z => D.B z ⊔ sub (A z)) (M := D.Y) (y := x) (ε := c * (D.θ * D.r)) t (Λ * D.κ)
    (fun z => ?_) (fun J j o => ?_) (b := b)
  · rw [smul_eq_mul, mul_comm _ D.Y, mul_lat] at this
    grw [LayerData₂.hull, D.layer.hull_one, ← mul_div_assoc, this, LayerData₂.part]
    exact le_of_eq (by field_simp)
  · have := b z; rw [smul_eq_mul, lat_mul]; order
  · rw [smul_eq_mul, mul_comm _ J, mul_lat, Weight.lenShare, ← v.const_mul]
    refine (congrArg v (funext fun z => ?_)).trans_le (h J j o)
    rw [len_inf_sub (l z) J (D.B z) n (a z) (by have := u.within z; within) o (b z), r]

end RankTwoForms.Same.Twist
