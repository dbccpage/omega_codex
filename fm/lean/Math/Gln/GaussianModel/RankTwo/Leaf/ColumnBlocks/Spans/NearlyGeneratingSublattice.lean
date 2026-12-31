import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Spans.UniformDepthAndMass
import Gln.GaussianModel.RankTwo.Points.Cuts.YomdinForLengths
import Gln.GaussianModel.RankTwo.MainComponent.RaisingExponents.LatticeCost
import Gln.GaussianModel.RankTwo.Leaf.Columns.PointLengths

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Component Finset Filter
variable {K : Lin} [Tensor K] [ValuedField K] {P α : Type} {w : Weight P} {S : Set Site} {X Y J : K.Mod Unit} {M : K.Sub Unit} {a b v x θ τ η γ Λ : ℝ}

def lack (Y : K.Mod Unit) (θ : ℝ) (A : K.Sub Unit) : ℝ := θ * exc (span Y) A - len Y (ball θ ⊔ sub A)

theorem len_inf_ball_sup_eq_corank_mul_lack {A B : K.Sub Unit} (y : Y ≤ ball 0) (o : Lies S Y) (a : On S A) (b : On Sᶜ B) (p : 0 ≤ θ) :
    len (Y ⊓ (ball θ ⊔ sub (B ⊔ A))) (twist θ Y ⊔ sub (B ⊔ A)) = exc ⊤ B * lack Y θ A := by
  have e (Z : K.Mod Unit) (z : Lies S Z) (u : Y ≲ Z) : len Y (Z ⊔ sub (B ⊔ A)) = exc ⊤ B * len Y (Z ⊔ sub A) := by
    rw [sup_comm B, Hom.map_sup, ← sup_assoc, len_sup_sub_of_apart o (by sites) b (by within)]
  have := len_eq_of_le_right Y (sup_le_sup_right (show twist θ Y ≤ ball θ by simpa using (twist θ).mono y) (sub (B ⊔ A)))
  rw [e _ (by sites) (by within), e _ (by sites) (by within), len_target Y A p] at this
  rw [lack]; linarith

abbrev probe (e : Basis Y M) (A : P → K.Sub Unit) : Samp K P := sampledSystem₂ M fun z => e.rel.relPreimage (A z)

variable (e : Basis Y M) (y : Y ≤ ball 0)
include y

theorem len_down_le {A B : α → K.Sub Unit} {Z : α → K.Mod Unit} (s : Finset α) (r : On S e.rel) (o : Lies S Y) (a : ∀ c, On S (A c))
    (b : ∀ c, On Sᶜ (B c)) (l : ∀ c, A c ≤ span Y) (i : X ≤ Y) (p : 0 ≤ θ) (z : ∀ c, twist θ (lat M) ⊔ sub (B c ⊔ e.rel.relPreimage (A c)) ≤ Z c) :
    len (e.down X) (s.inf Z) ≤ len X (s.inf fun c => ball θ ⊔ sub (B c ⊔ A c)) + ∑ c ∈ s, exc ⊤ (B c) * lack Y θ (A c) := by
  let O c := twist θ Y ⊔ sub (B c ⊔ A c)
  have u : X ≲ s.inf O := ⟨θ, Finset.le_inf fun _ _ => le_sup_of_le_left ((twist θ).mono i)⟩
  have k (c) : e.down (O c) ≤ Z c := by
    have := relImage_inf_pow (Z := B c) (core_eq_bot y.within ▸ e.iso.symm) (by have := b c; have : On S e.rel.relSymm := Class.relSymm _ r; sites) ⊤
    refine le_trans ?_ (z c)
    simp only [O]
    rw [sup_comm, e.down_sup_twist, sup_comm (B c), Hom.map_sup, e.down_sup (sub.mono (l c)), sup_comm, sup_comm (B c), Hom.map_sup, e.down_sub, e.down_sub]
    gcongr
    simpa using this.trans_le inf_le_right
  refine (len_mono_right (Z := e.down (s.inf O)) _ (Finset.le_inf fun c m => (e.down_mono (inf_le m)).trans (k c)) (e.down_within u)).trans ?_
  rw [e.len_down (span.mono i) (by simp [core_eq_bot y.within]) u, len_eq_of_le_right (Y := s.inf fun c => ball θ ⊔ sub (B c ⊔ A c)) X
    (inf_mono_fun fun c _ => sup_le_sup_right (by simpa using (twist θ).mono y) _) u]
  refine add_le_add le_rfl ((len_finsetInf_le s _ O fun c _ => by simp only [O]; within).trans (sum_le_sum fun c m => ?_))
  rw [← len_inf_ball_sup_eq_corank_mul_lack y o (a c) (b c) p]
  exact len_mono_left (inf_le_inf i (inf_le m)) _ (by simp only [O]; within)

variable {A : P → K.Sub Unit} [HasLim A]

theorem iso_sample_span_testSystem : (sampledSystem₂ (span Y) A).Iso (probe e A) := by
  have := Samp.iso_sampled_relImage (core_eq_bot y.within ▸ e.iso.symm) A
  convert this using 2; ext; simp

omit [HasLim A] in
theorem bdd_lack : Bdd fun z => lack Y θ (A z) := Bdd.sub (by fun_prop) (bdd_len Y _)

variable (l : ∀ z, A z ≤ span Y)
include l

theorem hullAt_testSystem_le {B : P → K.Sub Unit} [HasLim B] (r : On S e.rel) (o : Lies S Y) (a : ∀ z, On S (A z)) (b : ∀ z, On Sᶜ (B z))
    (rank : ∀ z, exc ⊤ (B z) = v) (j : J ≤ ball 0) (u : Y ≲ J) (p : 0 < θ) (q : 0 ≤ Λ) :
    θ * (probe e A * sampledSystem₂ ⊤ B).hullAt w θ Λ ≤
      len Y J + Λ * ((w fun z => len J (ball θ ⊔ sub (B z ⊔ A z))) + v * w fun z => lack Y θ (A z)) := by
  have d := bdd_lack (θ := θ) (A := A) y
  have d' := bdd_len J fun z => ball θ ⊔ sub (B z ⊔ A z)
  have i : e.down (Y ⊓ J) ≤ lat M := (e.down_mono inf_le_left).trans e.down_self.le
  rw [sampledSystem_mul (S := S) (e.source ▸ Class.map _ r) (fun z => by have := a z; sites) (Class.top _) b, Samp.hullAt_sampled, Weight.hullAt,
    mul_div_cancel₀ _ p.ne', inf_top_eq]
  refine (w.lenHull_le Λ _ i (e.down_self ▸ e.down_within (by within))).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ q))
  · rw [← e.down_self, e.len_down le_rfl (by simp [core_eq_bot y.within]) (by within), len_inf]
  · rw [← w.const_mul, ← w.map_add]
    refine w.mono (fun z => ?_) (bdd_len _ _)
    have := len_down_le e y (Z := vanish (lat M) (fun z => e.rel.relPreimage (A z) ⊔ B z) fun _ => θ) {z} r o a b l (inf_le_left (b := J)) p.le
      fun z => by rw [sup_comm (B z)]; rfl
    rw [inf_singleton, inf_singleton, sum_singleton, rank] at this
    exact this.trans (add_le_add (len_mono_left inf_le_right _) le_rfl)

theorem wears_testSystem_map_red [w.IsMean] {G : Grids K w} {V : Samp K P} (f : G.FillsRow V a τ η) (size : V.size = 1) (rank : ∀ z, exc (span Y) (A z) = x)
    (x0 : 0 ≤ x) (g0 : 0 ≤ γ) (a0 : 0 < a) (p : 0 ≤ θ) (lt : τ < θ) (row : ∃ᶠ C in G.filter, ∃ r, G.mean (C.rowLen A Y θ r) ≤ b * x)
    (gen : (w fun z => lack Y θ (A z)) ≤ γ * x) : ((probe e A).map red).SampledCutSharesBounded w (V.map red) ((b + a * γ) / (θ - τ) / a) (η / a) := by
  have d := bdd_lack (θ := θ) (A := A) y
  refine f.wears_of_len (by simp) (fun z => by rw [← rank z, ← Samp.rank_sampledSystem (A := A) (z := z), (iso_sample_span_testSystem e y).rank_eq, Samp.rank_sampledSystem]) size a0 lt x0 fun ζ z0 => ?_
  obtain ⟨⟨S, cS, r, -⟩, ⟨T, cT, -, k⟩, U, cU, o⟩ := And.intro (exists_common_sites e.rel fun _ : Unit => ⊥) (And.intro (exists_common_sites ⊤ A) (exists_lies Y))
  refine row.mp ?_
  filter_upwards [G.law, G.off ((cS.union cT).union cU), G.fine z0, G.long a] with C law off fine long ⟨i, row⟩
  obtain ⟨t, -, m, m'⟩ := Axis.exists_subset (univ : Finset C.γ) a0.le
  refine ⟨i, t, ⟨by obtain rfl | m' := m' <;> linarith [fine.2, long.2], m⟩, ?_⟩
  have this (ω) : len (lat M) (C.van (fun z => e.rel.relPreimage (A z)) ω {i} t θ) ≤
      len Y (C.van A ω {i} univ θ) + ∑ c ∈ t, C.μ * lack Y θ (A (C.pt ω i c)) := by
    rw [← e.down_self, Grid.van, Cone.van, inf_singleton]
    refine (len_down_le (S := C.sitesᶜ) (A := fun c => A (C.pt ω i c)) (B := (C.cone ω).ker i) e y t (by sites) (by sites) (fun c => by sites [k (C.pt ω i c)])
      (by simpa using (C.cone ω).on_ker i) (fun _ => l _) le_rfl p fun _ => sup_le_sup_right ((twist_lat ..).trans_le inf_le_right) _).trans (add_le_add ?_ ?_)
    · exact len_mono_right _ (Finset.le_inf fun c _ => C.van_le (mem_singleton_self i) (mem_univ c)) (C.within_van y.within)
    · simp only [(C.cone ω).exc_ker, le_rfl]
  have u (Z : K.Mod Unit) (h : Z ≤ ball 0) (B t) : Bdd fun ω => len Z (C.van B ω {i} t θ) :=
    bdd_len _ _ ⟨θ, fun _ => le_trans (by simpa using (twist θ).mono h) C.ball_le_van⟩
  have d' (c) : Bdd fun ω => lack Y θ (A (C.pt ω i c)) := d.comp _
  have u' := u Y y A univ
  have := G.mean.mono this (u _ (lat_le_ball _) ..)
  simp only [Weight.map_add, Weight.map_sum, Weight.const_mul, law i _ _ d, sum_const, nsmul_eq_mul] at this
  unfold Grid.rowLen at row
  simp only [Grid.len, Weight.const_mul] at row ⊢
  have := C.pos; have := C.γ.pos
  grw [‹G.mean _ ≤ _ + _›, gen, ← m, Axis.mass]
  linear_combination row + z0.le + (div_mul_cancel₀ C.γ.ε C.pos.ne') * (#t * γ * x)

theorem len_add_hullAt_le {B : P → K.Sub Unit} [HasLim B] {N J : K.Sub Unit} (r : On S e.rel) (o : Lies S Y) (a : ∀ z, On S (A z)) (b : ∀ z, On Sᶜ (B z))
    (rank : ∀ z, exc ⊤ (B z) = v) (i : Y ≤ lat N) (j : J ≤ N) (p : 0 < θ) (q : 0 ≤ Λ) :
    len (lat N) (Y ⊔ (lat J ⊔ twist θ (lat N))) + θ * (probe e A * sampledSystem₂ ⊤ B).hullAt w θ Λ ≤
      θ * (exc N J + Λ * w.share (fun z => A z ⊔ B z) J) + Λ * v * w fun z => lack Y θ (A z) := by
  have deep : twist θ (lat N) ≤ ball θ := (twist_lat ..).trans_le inf_le_right
  have all : len (lat N) (lat J ⊔ twist θ (lat N)) = θ * exc N J := by
    rw [sup_comm, ← inf_of_le_right j, ← lat_inf_sub, inf_of_le_right j, inf_comm, ← sup_inf_assoc_of_le _ (twist_le _ p.le), len_inf',
      len_target (lat N) J p.le, span_lat]
  have small : (w fun z => len (lat J ⊔ twist θ (lat N)) (ball θ ⊔ sub (B z ⊔ A z))) ≤ θ * w.share (fun z => A z ⊔ B z) J := by
    simpa only [len_sup_of_le (deep.trans le_sup_left), span_lat, Weight.lenShare, vanish_ball, sup_comm (A _)] using
      w.lenShare_vanish_le (m := fun _ => θ) (lat_le_ball J) (fun z => A z ⊔ B z) (fun _ => le_rfl) p.le
  rw [len_eq_of_le_left i _] at all
  linear_combination all + Λ * small + hullAt_testSystem_le (w := w) e y l r o a b rank
    (sup_le (lat_le_ball J) (deep.trans (ball_le_ball p.le))) (by within) p q

omit y l

theorem exists_flat_lack [w.IsMean] {s : ℝ} (y : Y ≤ lat M) (l : ∀ z, A z ≤ M) (rank : ∀ z, exc M (A z) = x) (o : Lies S Y) (a : ∀ z, On S (A z))
    (full : lat M ≲ Y) (p : 0 < θ) (q : 0 < Λ) (x0 : 0 ≤ x) (g0 : 0 ≤ γ) (thin : θ ≤ γ * s) (half : 2 * θ ≤ s)
    (h : (1 - γ) * Λ * x * θ ≤ w.lenHull Λ Y (vanish (lat M) A fun _ => θ)) : ∃ X ≤ Y, span X = M ∧ Lies S X ∧
      (∀ s > 0, (1 - γ) * Λ * x ≤ w.hullAt s Λ X A) ∧ ∀ t ≥ s, (w fun z => lack X t (A z)) ≤ 2 * γ * t * x := by
  obtain ⟨X, i, j, flat, on⟩ := w.exists_flat θ Λ Y A
  have e : span X = M := le_antisymm (by simpa using span.mono (i.trans y)) (by simpa using (full.trans ⟨θ, j⟩).span_le)
  refine ⟨X, i, e, lies_of_countable on o a, fun s s0 => le_trans ?_ (flat s s0), fun t le => ?_⟩
  · exact (le_div_iff₀ p).2 (h.trans (w.lenHull_mono le_rfl le_rfl fun z => vanish_mono y (fun _ => le_rfl) fun _ => le_rfl))
  replace h := h.trans (w.lenHull_le_mul ..)
  rw [w.lenShare_vanish_lat (y.trans (lat_le_sub M)) l] at h
  have t0 : 0 < t - θ := by linarith
  have : w.lenShare (vanish (ball 0) A fun _ => θ) Y ≤ θ / (t - θ) * w fun z => len X (ball t ⊔ sub (A z)) := by
    rw [← w.const_mul]
    refine w.mono (fun z => (Column.vanishes_mono (t := t - θ) (y.trans (lat_le_ball M)) _ p (by linarith)).trans ?_) (bdd_len ..) ((Bdd.const _).mul (bdd_len ..))
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (len_mono_left j _)) (by positivity)
    rw [len_twist_left θ Y _]; simp [neg_add_eq_sub]
  grw [this] at h
  simp only [lack, e, rank, w.map_sub, w.const, Weight.IsMean.mass_eq]
  field_simp at h
  linear_combination h + x * thin + γ * x * le + mul_nonneg (mul_nonneg g0 x0) p.le

end RankTwoForms.Leaf.Near
