import Gln.GaussianModel.FormsAsCovers.Period.FarTests
import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.ShtukaSatakeRecurrence
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Main

namespace FormsAsCovers.Period

open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Cusp FormsAsCovers.Tests.Hecke NumberField Filter Space Real
open Grand (HasField Fld frank)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair graph)
open GaussianFoundations.Ideles (Place pnorm)

theorem exists_countable_rounding : ∃ γ : ℝ → ℝ, (Set.range γ).Countable ∧ (∀ s, |γ s - s| ≤ 1 / 16) ∧ ∀ s (j q : ℕ), γ (s + j * log q) = γ s + j * log q := by
  let Γ := Submodule.span ℚ (Set.range fun q : Option ℕ => q.elim 1 (log ·))
  have (x : ℝ ⧸ Γ) : ∃ y, |y| ≤ 1 / 16 ∧ Γ.mkQ y = x := by
    obtain ⟨x, rfl⟩ := Γ.mkQ_surjective x
    obtain ⟨q, l⟩ := exists_rat_near x (ε := 1 / 16) (by simp)
    exact ⟨_, l.le, (Submodule.Quotient.eq Γ).2 (by simpa using Γ.smul_mem q (Submodule.subset_span ⟨none, rfl⟩))⟩
  choose y l e using this
  refine ⟨fun s => s - y (Γ.mkQ s), (Set.countable_coe_iff (s := (Γ : Set ℝ)).1 (inferInstanceAs (Countable Γ))).mono
    (Set.range_subset_iff.2 fun s => (Submodule.Quotient.eq Γ).1 (e _).symm), fun s => by simpa using l _, fun s j q => ?_⟩
  have : Γ.mkQ (s + j * log q) = Γ.mkQ s := (Submodule.Quotient.eq Γ).2 (by simpa using nsmul_mem (S := Γ) (Submodule.subset_span ⟨some q, rfl⟩) j)
  simp only [this]; ring

noncomputable def snap : ℝ → ℝ := exists_countable_rounding.choose

noncomputable def plateau (x : ℝ) : ℝ := max 0 (min 1 (2 - 8 * |x|))

variable {n N : ℕ} {P ι : Type} [Divisors P] {Ω : Set P}

variable (P) in
def total : Space P := ⟨⟨⟨⟨{u | IsConvex u}, Divisors.add_mem⟩, Divisors.unit_mem (zero_mem _)⟩, fun c _ => Divisors.smul_mem c.2⟩, Divisors.sup_mem⟩

theorem total_comp (u) (h : u ∈ (total P).Div) : u ∘ Subtype.val ∈ (space Ω).Div :=
  let ⟨v, a, b⟩ := mem_span_cone.1 h; mem_span_cone.2 ⟨_, ⟨v, a, rfl⟩, _, b, rfl⟩

theorem total_lift (u) (h : u ∈ (space Ω).Div) : ∃ v ∈ (total P).Div, v ∘ Subtype.val = u := by
  obtain ⟨_, ⟨v, a, rfl⟩, w, b, e⟩ := mem_span_cone.1 h
  exact ⟨w - v, sub_mem (mem_div b) (mem_div a), (eq_sub_of_add_eq' e).symm⟩

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {s : ℝ} {a : ℂ}

variable (N φ) in
noncomputable def weightAt (a : ℂ) (s : ℝ) : Lattices n N → ℝ := weight N φ fun σ => a * (plateau (σ + snap s) * rexp ((frank n - 1) / 2 * σ) : ℝ)

omit [NeZero n] in
theorem weightAt_near {z} (h : weightAt N φ a s z ≠ 0) : |spot z - -snap s| ≤ 1 / 4 := by
  contrapose! h
  rw [sub_neg_eq_add] at h
  simp [weightAt, weight, show plateau (spot z + snap s) = 0 from max_eq_left (min_le_of_right_le (by linarith))]

theorem isWeight_weightAt (t : IsTame N φ) (a s) : IsWeight (weightAt N φ a s) := by
  refine t.isWeight ?_ (.intro (isCompact_closedBall (-snap s) 1) fun σ h => ?_)
  · have p : LocallyLipschitz fun σ => plateau (σ + snap s) := (((show ContDiff ℝ 1 fun x : ℝ => 2 - 8 * x by fun_prop).locallyLipschitz.comp
      (lipschitzWith_one_norm.locallyLipschitz.comp (LocallyLipschitz.id.add (.const (snap s))))).const_min 1).const_max 0
    have := (show ContDiff ℝ 1 fun x : ℝ × ℝ => a * Complex.ofRealCLM (x.1 * rexp ((frank n - 1) / 2 * x.2)) by fun_prop).locallyLipschitz.comp (p.prodMk .id)
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, id] using this
  replace h : 1 < |σ + snap s| := by simpa [dist_eq] using h
  simp [show plateau (σ + snap s) = 0 from max_eq_left (min_le_of_right_le (by linarith))]

namespace Base

variable [Graph.IsGauss (Fld n)] {Z : GaussianFoundations.Flow} {B : Boxes (Fld n) Z ι} {𝒯 : AddSubmonoid (Z → ℝ)} {ψ : Z → ℝ} {S : Finset (Place (Fld n))} {A : Set ι}
  (D : Base B (total P) 𝒯) {x : P → Pair n}

variable (N Ω S x) in
structure LiesOver : Prop where
  places : Places Ω (fun p => (x p).chain) fun p => graph (x p).det
  good : ∀ 𝔭 ∉ S, ∃ G : Good n N, G.v = 𝔭
  legs (G : Good n N) : D.z G.v ∘ (↑) = G.Z Ω (fun p => (x p).chain) ∧ D.z' G.v ∘ (↑) = G.Z' Ω fun p => (x p).chain
  band {ψ : Z → ℝ} : ψ ∈ 𝒯 → ∃ C > 0, ∀ p : Ω, 0 < D.band ψ p → ∃ σ ∈ tsupport ψ, D.band ψ p ≤ C * graph (x p).det (-Z.pos σ)

namespace LiesOver

variable {D} (h : D.LiesOver N Ω S x) (K : Charts Ω (fun p => (x p).chain) (fun p => graph (x p).det) N)
include h

omit [NeZero N] [Graph.IsGauss (Fld n)] in
theorem special (G : Good n N) : D.special G.v ∘ (↑) = G.S Ω fun p => (x p).chain := congr($((h.legs G).1) ⊓ $((h.legs G).2))

omit [NeZero N] in
theorem band_le_mul_graph (m : ψ ∈ 𝒯) (w : Window (1 / 16) s ψ) : ∃ C > 0, ∀ (p : Ω) σ, |σ + s| ≤ 1 / 2 → 0 < graph (x p).det σ → 0 < D.band ψ p →
    D.band ψ p ≤ C * graph (x p).det σ ∧ ∀ s', Window (1 / 16) s' ψ → |σ + s'| ≤ 1 / 16 := by
  refine (h.band m).imp fun C ⟨pos, l⟩ => ⟨pos, fun p σ near g b => ?_⟩
  obtain ⟨y, k, l⟩ := l p b
  have u {s} (w : Window (1 / 16) s ψ) : |Z.pos y - s| ≤ 1 / 16 := closure_minimal (fun _ z => (w.near z).le) (isCompact_abs_pos_sub_le _ s).isClosed k
  obtain rfl := graph_apart (x p).det_fixed g.ne' (right_ne_zero_of_mul (b.trans_le l).ne')
    (abs_lt.2 (by constructor <;> linarith [abs_le.1 (u w), abs_le.1 near, log_two_gt_d9]))
  exact ⟨l, fun s' w => by rw [neg_add_eq_sub, abs_sub_comm]; exact u w⟩

omit [NeZero N] in
theorem under (m : ψ ∈ 𝒯) (w : Window (1 / 16) s ψ) (V) : Hecke.Under (Ω := Ω) (fun p => graph (x p).det) V (D.band ψ ∘ (↑)) (-snap s) := by
  obtain ⟨C, pos, l⟩ := h.band_le_mul_graph m w
  filter_upwards [eventually_ge_atTop C] with C' le p σ _ near g
  have := abs_le.1 (show |snap s - s| ≤ _ from exists_countable_rounding.choose_spec.2.1 s)
  grw [← le]
  exact (le_or_gt (D.band ψ p) 0).elim (·.trans (by positivity)) fun b => (l p σ (abs_le.2 (by constructor <;> linarith [abs_le.1 near])) g b).1

omit [Graph.IsGauss (Fld n)] [NeZero N] in
theorem isFibre : IsFibre N (fun p => (x p).chain) (fun p => graph (x p).det) (0 : Ω → ℝ) :=
  ⟨h.places, zero_mem _, ⟨0, zero_mem _, fun _ => by simp⟩, le_rfl, by simp, fun _ => .of_forall (by simp)⟩

theorem hasTest (t : IsTame N φ) {𝔭} (o : 𝔭 ∉ S) (a s) : D.HasTest Subtype.val K.net 𝔭 (weightAt N φ a s) := by
  obtain ⟨G, rfl⟩ := h.good 𝔭 o
  have f := G.fibre h.places
  rw [← h.special] at f
  obtain ⟨C, k⟩ := f.admits K (-snap s)
  exact ⟨⟨C, k.1, k.2, k.3, fun i p a b c => k.le i p a b (weightAt_near c)⟩, f.convexOn, (isWeight_weightAt t a s).rapid K le_rfl⟩

theorem isOwn (m : ψ ∈ 𝒯) (w : Window (1 / 16) s ψ) : D.IsOwn Subtype.val S K.atlas ψ (weightAt N φ a s) := by
  obtain ⟨C, pos, l⟩ := ((eventually_gt_atTop 0).and (h.under m w 1)).exists
  refine ⟨(D.band ψ ∘ Subtype.val - C • fun p : Ω => (x p).chain.zp N) ⊔ 0, C, ⟨sup_div (sub_mem (total_comp _ (D.band_mem_div m))
    (Submodule.smul_mem _ C (mem_div ⟨_, K.units.isConvex_zp₂ N, rfl⟩))) (zero_mem _), le_sup_right, pos, fun i p q core z => ?_⟩, fun J o p q => le_max_of_le_left ?_⟩
  · have lt := h.isFibre.lt_graph K q
    have a := (K.of_core q core).1
    have b : _ = graph (x p).det (spot (K.point i p)) - _ := (K.isChart i).main q
    rw [Tube.view_zParameter] at a
    rw [show (K.atlas.patch i).e p + (K.atlas.patch i).main p = graph (x p).det (spot (K.point i p)) - (x p).chain.zp N by
      change (K.patch i).e p + (K.patch i).main p = _; linarith]
    exact max_le (by simpa [mul_sub] using l p (spot (K.point i p)) one_pos (weightAt_near z) (((x p).chain.fibreWeight_nonneg N).trans_lt lt)) (mul_pos pos (sub_pos.2 lt)).le
  obtain ⟨⟨G, e⟩, c, n, le⟩ := And.intro (h.good _ o) (D.fibre_le J)
  obtain ⟨E, zero, k⟩ := G.exists_zp_eq_mul_fieldAnomaly (NeZero.ne N)
  have := (pos_of_mul_pos_right (q.trans_le (le_of_abs_le (le p))) n).trans_eq (e ▸ congrFun (h.legs G).1 p)
  simp [k _ (h.places.fixed p) (h.places.sharp p) this, of_not_not (mt zero.1 G.not_mem)]

theorem primeTests_cuspForm (t : IsTame N φ) (supply : IsDenseProfileMonoid 𝒯) [Countable 𝒯] (count : A.Countable) (good : ∀ J ∈ A, B.prime J ∉ S) :
    ∀ᶠ T in (total P).rich ×ˢ (space Ω).rich, ∀ ⦃ρ χ χ₀⦄, D.Localises Subtype.val T.1 T.2 ρ χ χ₀ →
      D.ArePrimeTests A (1 / 16) T.1 fun 𝔭 s => K.net.test T.2 (weightAt N φ 1 s) (D.special 𝔭 ∘ Subtype.val) χ ∘ ρ := by
  obtain ⟨_, _, b⟩ := K.net_bounded
  refine D.primeTests_far K.net total_lift total_comp supply b count good ((exists_countable_rounding.choose_spec.1.image fun s =>
    weight N φ fun σ => 1 * (plateau (σ + s) * rexp ((frank n - 1) / 2 * σ) : ℝ)).mono (Set.range_subset_iff.2 fun s => by exact ⟨_, ⟨s, rfl⟩, rfl⟩))
    (fun _ o => h.hasTest K t o 1) (fun _ _ => h.isOwn K) fun s s' ψ m w w' j p b q => ?_
  have near (s) := abs_le.1 (show |snap s - s| ≤ _ from exists_countable_rounding.choose_spec.2.1 s)
  wlog z : weightAt N φ 1 s (K.point j p) ≠ 0 generalizing s s'
  · exact (eq_or_ne (weightAt N φ 1 s' (K.point j p)) 0).elim (fun o => (of_not_not z).trans o.symm) fun o => (this s' s w' w o).symm
  obtain ⟨_, -, l⟩ := h.band_le_mul_graph m w
  replace l := (l p (spot (K.point j p)) (abs_le.2 (by constructor <;> linarith [near s, abs_le.1 (weightAt_near z)]))
    (((x p).chain.fibreWeight_nonneg N).trans_lt (h.isFibre.lt_graph K q)) b).2
  have one {s} (w : Window (1 / 16) s ψ) : plateau (spot (K.atlas.point j p) + snap s) = 1 := by
    have : |spot (K.point j p) + snap s| ≤ 1 / 8 := abs_le.2 (by constructor <;> linarith [near s, abs_le.1 (l s w)])
    exact (congrArg _ (min_eq_left (by change 1 ≤ 2 - 8 * |spot (K.point j p) + _|; linarith))).trans (max_eq_right zero_le_one)
  simp only [weightAt, weight, one w, one w']

end LiesOver

end Base

end FormsAsCovers.Period
