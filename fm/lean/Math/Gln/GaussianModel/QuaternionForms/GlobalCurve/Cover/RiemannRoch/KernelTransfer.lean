import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.Defs
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.RiemannRoch.Realisation
import Gln.GaussianModel.QuaternionForms.Completion.OrbitVolume.Main
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Transfer

noncomputable section
namespace QuaternionForms.Global.Export
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Integers GaussianFoundations.Motives.GaloisCurveConstruction Lin.Sub Filter Topology TopologicalSpace
open Set (range)
open GaussianFoundations.Sheaf (sheaf)
variable {Λ Λ' : Lin} [World Λ] [World Λ'] {Θ : Theta Λ} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {ι : Type} [Finite ι] {j k w : ℕ} {P Q : Profile Z}

theorem _root_.QuaternionForms.Profile.isOpenProfile (P : Profile Z) : GaussianFoundations.Rules.IsOpenProfile P :=
  ⟨P.nonneg, P.continuous.lowerSemicontinuous, P.continuous.bddAbove_range_of_hasCompactSupport P.compact, P.compact⟩

theorem _root_.QuaternionForms.Profile.mass_eq (P : Profile Z) : P.mass = ∫ σ, P σ := by simp [Profile.mass]

namespace Basic

theorem isProfile (P : Profile Z) : IsProfile P := ⟨P.nonneg, P.integrable _, P.compact⟩

theorem separable_K (c : Curve Λ Z) (k) : IsSeparable (range fun P : Profile Z => c.K k P) := by
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  refine isSeparable_of_le (fun P => (isProfile P).integrable.toL1 _) fun P Q => (c.dist_K_le (isProfile P) (isProfile Q) k).trans_eq ?_
  rw [dist_eq_norm, ← MeasureTheory.Integrable.toL1_sub, MeasureTheory.L1.norm_of_fun_eq_integral_norm]; rfl

theorem separable_Γ (c : Curve Λ Z) (k) {S : Set (Λ.Sub ι)} (s : IsSeparable S) (h : ∀ X ∈ S, c.Alg X ∧ On c.σ.sitesᶜ X) :
    IsSeparable ((fun X => c.σ.Γ k (sheaf X)) '' S) := by
  let T := {x : Λ.Sub ι × ℝ | x.1 ∈ S ∧ Bdl x.1 ∧ rk (c.σ.Γ k (sheaf x.1)) = x.2}
  have t : IsSeparable T := (s.prod (.of_separableSpace .univ)).mono fun _ m => ⟨m.1, trivial⟩
  have : ContinuousOn (fun x : Λ.Sub ι × ℝ => c.σ.Γ k (sheaf x.1)) T := fun ⟨X, r⟩ ⟨m, b, e⟩ => Metric.tendsto_nhds.2 fun ε p => by
    obtain ⟨a, l⟩ := GaussianFoundations.Rules.exists_hp_le X k (ε := ε / 4) (by positivity)
    have : ∀ᶠ x : Λ.Sub ι × ℝ in 𝓝 (X, r), 2 * (|a| * exc (x.1 ⊔ X) X) + (r - x.2) < ε / 2 :=
      ContinuousAt.eventually_lt (Continuous.continuousAt (by fun_prop)) continuousAt_const (by simpa)
    filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with ⟨Y, r'⟩ near ⟨m', b', e'⟩
    have d {X} (m : c.Alg X ∧ On c.σ.sitesᶜ X) : c.σ.Dom (sheaf (ι := ι) X) := c.σ.dom_sheaf (c.reg_of_alg m.1) m.2
    have u := d ⟨Class.sup _ (h _ m').1 (h _ m).1, Class.sup _ (h _ m').2 (h _ m).2⟩
    have v := Bdl.sup b' b
    have r₁ := rk_mono (sup_le (c.σ.Γ_mono (k := k) (d (h _ m')) u (Sheaf.sheaf_mono v le_sup_left)) (c.σ.Γ_mono (d (h _ m)) u (Sheaf.sheaf_mono v le_sup_right)))
    have r₂ := c.σ.rk_Γ (k := k) (d (h _ m))
    rw [c.σ.rk_Γ u, Sheaf.H0_bot_sheaf v] at r₁; rw [Sheaf.H0_bot_sheaf b] at r₂
    have r₃ := GaussianFoundations.Rules.h0_le_hp a (Y ⊔ X) k
    have r₄ := GaussianFoundations.Rules.hp_le_hp_add_mul_exc a (Y ⊔ X) X k
    rw [dist_eq_two_mul_excess, exc]; dsimp only at *; linarith
  refine ((this.isSeparable_image t).union (Set.finite_singleton ⊥).isSeparable).mono (Set.image_subset_iff.2 fun X m => ?_)
  by_cases b : Bdl X
  exacts [.inl ⟨(X, rk (c.σ.Γ k (sheaf X))), ⟨m, b, rfl⟩, rfl⟩, .inr (by simp [Sheaf.sheaf_of_not_isBundle b])]

theorem eventually_all {A X : Type*} [PseudoMetricSpace X] {l : Filter A} [CountableInterFilter l] {p : A → X → Prop} {S : Set X} (s : IsSeparable S)
    (c : ∀ a, IsClosed {x | p a x}) (h : ∀ x ∈ S, ∀ᶠ a in l, p a x) : ∀ᶠ a in l, ∀ x ∈ S, p a x :=
  let ⟨_, m, n, d⟩ := s.exists_countable_dense_subset
  ((eventually_countable_ball n).2 fun x k => h x (m k)).mono fun a k _ x => closure_minimal k (c a) (d x)

theorem exists_swap (a : Laurent.Frame) : ∃ g : 𝔖, g * g = 1 ∧ a ⫫ g • a := by
  obtain ⟨b, h⟩ := Laurent.Frame.exists_fresh a
  let e : ℕ ⊕ ℕ ↪ Site := ⟨_, a.injective.sumElim b.injective (Laurent.Frame.apart_frame.1 h.symm)⟩
  refine ⟨Equiv.Perm.viaEmbeddingHom e (.sumComm ℕ ℕ), by rw [← map_mul, ← map_one (Equiv.Perm.viaEmbeddingHom e)]; congr 1; ext; simp, ?_⟩
  convert h.symm
  exact Laurent.Frame.smul_eq_iff.2 fun n => Equiv.Perm.viaEmbedding_apply _ e (.inl n)

variable {s : Span Λ' Λ} {X Y : Λ.Sub ι} {X' Y' : Λ'.Sub ι}

theorem rel_rk : s.Rel X' X → rk X = rk X' := by rintro ⟨_, rfl, rfl⟩; simp
theorem isBundle_of_rel : s.Rel X' X → (Bdl X ↔ Bdl X') := by rintro ⟨_, rfl, rfl⟩; simp [Ext.bdl_iff]
theorem rel_unique (h : s.Rel X' X) (k : s.Rel X' Y) : X = Y := h.eq.symm.trans k.eq
theorem rel_perm (g) : s.Rel X' X → s.Rel (perm g X') (perm g X) := by rintro ⟨U, rfl, rfl⟩; exact ⟨perm g U, by simp [Ext.map_perm]⟩

theorem rel_neutral : s.Rel X' X → Neutral X' → Neutral X := by
  rintro ⟨_, rfl, rfl⟩ ⟨b, h⟩; rw [Ext.bdl_iff] at b; exact ⟨s.j.bdl_iff.2 b, by rwa [Ext.ht_eq _ b] at h ⊢⟩

theorem rel_on {S} (h : s.Rel X' X) (o : On S X') : On S X :=
  let ⟨_, l, c, o⟩ := On.exists_countable o
  On.mono ((on_iff c).2 fun g e => rel_unique (rel_perm g h) ((On.fixed o e).symm ▸ h)) l

theorem rel_h0 (h : s.Rel X' X) (k : s.Rel Y' Y) (q : IsSubbundlePair X' Y') (t) : h0 X Y t ≤ h0 X' Y' t := by
  obtain ⟨X, rfl, rfl⟩ := h; obtain ⟨Y, rfl, rfl⟩ := k
  have p : IsSubbundlePair X Y := ⟨s.i.bdl_iff.1 q.1, s.i.bdl_iff.1 q.2, s.i.le_iff.1 q.3⟩
  have := Ext.keepsSlopes_iff.1 s.keeps 0 p t
  rw [show (fun i => s.j.div ((0 : ι → s.P.Div) i)) = 0 from funext fun _ => s.j.div.map_zero] at this
  refine this.trans_le (h0_le p fun U b l m => ?_)
  simpa [Ext.ht_eq, b, p.1] using le_h0 q (s.i.bdl_iff.2 b) (s.i.mono l) (s.i.mono m) t

end Basic
open Basic

variable (N) in
theorem nonempty_model [Large Λ] : Nonempty (Model N) := by
  obtain ⟨Λ', _, ⟨R⟩⟩ := exists_realisation N
  obtain ⟨f, sites⟩ : ∃ f : Laurent.Frame, R.curve.σ.sites ⊆ range f := by
    have := (R.curve.σ.countable.union (Set.countable_range (default : Laurent.Frame))).to_subtype
    have := ((Set.infinite_range_of_injective (default : Laurent.Frame).injective).mono (Set.subset_union_right (s := R.curve.σ.sites))).to_subtype
    obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := ↑(R.curve.σ.sites ∪ range (default : Laurent.Frame)))
    exact ⟨⟨_, Subtype.val_injective.comp e.injective⟩, fun s m => ⟨e.symm ⟨s, .inl m⟩, by simp⟩⟩
  obtain ⟨g, inv, ap⟩ := exists_swap f
  have off k P : On R.curve.σ.sitesᶜ (perm g (R.curve.K k P)) := On.mono (On.image (R.curve.on_K k P) g) (by
    rintro _ ⟨_, m, rfl⟩ n; obtain ⟨i, rfl⟩ := sites m; obtain ⟨j, e⟩ := sites n; exact Laurent.Frame.apart_frame.1 ap j i e)
  have dom {ι : Type} [Finite ι] {S : Set (Λ'.Sub ι)} (h : IsSeparable S) : ∀ᶠ s in spans R.ext, ∀ Y ∈ S, ∃ X, s.Rel Y X :=
    (eventually_all h (fun s : Span Λ' Λ => (s.i.isometry (ι := ι)).isClosedEmbedding.isClosed_range) fun Y _ => eventually_range R.ext Y).mono
      fun _ h Y m => let ⟨U, e⟩ := h Y m; ⟨_, U, e, rfl⟩
  obtain ⟨A, a, e⟩ := R.code
  have := neBot_spans R.ext R.keeps R.swaps
  have h₁ := eventually_countable_forall.2 fun k => eventually_all (separable_K R.curve k) (fun s : Span Λ' Λ => s.closed_algebraic R _)
    (Set.forall_mem_range.2 fun P => eventually_algebraic R (R.curve.alg_K k P))
  have h₂ := eventually_countable_forall.2 fun k => eventually_countable_forall.2 fun w =>
    dom (separable_Γ R.curve k ((separable_K R.curve w).image (perm g).continuous) (by simp [off]))
  have h₃ := eventually_countable_forall.2 fun k => dom (separable_Γ R.curve k (isSeparable_range R.curve.continuous) (by simp [R.curve.off]))
  have h₄ := eventually_all (p := fun (s : Span Λ' Λ) X => s.Rel (R.ext X) X) (isSeparable_range (N.act.continuous a))
    (fun s => s.isClosed_rel.preimage (R.ext.continuous.prodMk continuous_id)) fun X _ => (eventually_spans R.ext ⟨0, ⊥⟩ X 0).mono fun _ h => h.2.1
  obtain ⟨s, h₁, h₂, h₃, h₄⟩ := (h₁.and (h₂.and (h₃.and h₄))).exists
  choose K m r using fun k P => (h₁ k _ ⟨P, rfl⟩).2
  have rel k (P : Profile Z) : s.Rel (R.curve.K k P) (K k P) := by simpa [m] using r k P 1
  exact ⟨Λ', R, s, f, sites, g, inv, ap, K, rel, m, fun k P u => rel_unique (r k P u) (R.curve.K_shift (isProfile P) k u ▸ rel k (P.shift u)),
    fun k w P => h₂ k w _ ⟨_, ⟨_, ⟨P, rfl⟩, rfl⟩, rfl⟩,
    fun z => ⟨_, N.act.mem z a, (e z).symm, e z ▸ h₄ _ ⟨z, rfl⟩, fun k => h₃ k _ ⟨_, ⟨z, rfl⟩, rfl⟩⟩⟩

end QuaternionForms.Global.Export
