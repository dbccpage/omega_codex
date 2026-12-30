import Gln.GaussianModel.FiniteCovers.MainTheoremPart01
import Gln.GaussianModel.QuaternionForms.LocalFactors.Statements.WeilExplicitFormula

noncomputable section

namespace QuaternionForms.Sig

section Maps
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Cone Translations
open GaussianFoundations (Flow)
variable {K : Type} [CField K] {α : Translations K Flow.line} {Z : Flow}

def weil (ι : WeilReal →ₜ* Z) (j : ∀ p : Nat.Primes, WeilGroup p × S3 →ₜ* Z) (f : Z → ENNReal) : ENNReal :=
  ∑' s : Option Nat.Primes, Option.elim s (∫⁻ x, f (ι x) ∂WeilReal.measure) fun p => ∫⁻ x, f (j p x) ∂WeilGroup.measure p

theorem lintegral_equiv {D W : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
    [Group W] [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W] (w : D ≃ₜ* W) {μ : Measure D} {ν : Measure W}
    (e : μ.map w = ν) (g : D → ENNReal) : ∫⁻ σ, g σ ∂μ = ∫⁻ x, g (w.symm x) ∂ν := by
  have emb : MeasurableEmbedding w := w.toHomeomorph.measurableEmbedding
  simp only [← e, emb.lintegral_map, w.symm_apply_apply]

section One
variable {o : α.Place} {C : o.Completion} {M : C.S.Covering} {X : α.Extension Z}

def localMap {W : Type} [Group W] [TopologicalSpace W] (l : Localisation X M) (w : M.G ≃ₜ* W) : W →ₜ* Z :=
  ⟨.mk' (fun x => l.r (w.symm x)) (by simp), continuous_subtype_val.comp ((map_continuous l.r).comp w.symm.continuous)⟩

theorem localMap_apply {W : Type} [Group W] [TopologicalSpace W] (l : Localisation X M) (w : M.G ≃ₜ* W) (σ : M.G) :
    localMap l w (w σ) = (l.r σ).1 :=
  congrArg (fun τ : M.G => (l.r τ).1) (w.symm_apply_apply σ)

theorem pos_localMap {W : Type} [Group W] [TopologicalSpace W] (l : Localisation X M) (w : M.G ≃ₜ* W) (σ : M.G) :
    Z.pos (localMap l w (w σ)) = pos σ := by
  rw [localMap_apply]; exact l.r.pos_map σ

theorem conj_localisation (l : Localisation X M) (e : X.L →ₒ M.L) (r : M.G → Z) (base : ∀ a, e (X.i a) = M.φ (C.ι a))
    (act : ∀ σ a, M.T σ (e a) = e (X.β (r σ) a)) : ∃ g : Z, ∀ σ, r σ = g * (l.r σ).1 * g⁻¹ := by
  obtain ⟨g, -, c⟩ := X.out.conjugate l.e e fun a => by rw [base, l.base]
  refine ⟨g, fun σ => ?_⟩
  have same (a) : X.β (r σ * g) a = X.β (g * (l.r σ).1) a := l.e.injective (by
    simpa only [c, l.equivariant, X.β.mul_apply] using (act σ a).symm)
  exact eq_mul_inv_of_mul_eq (Translations.eq_of_apply X.β same)

theorem lintegral_localisation (l : Localisation X M) (Δ : Disc M.T.hat) (s : Spot) {f : Z → ENNReal} (m : Measurable f)
    (one : f 1 = 0) : ∫⁻ z, f z ∂(l.B.measure s) = ∫⁻ σ, f (l.r σ).1 ∂(ENNReal.ofReal s.vol • Δ.crossing) := by
  have m' : Measurable fun x : l.o.D => f x.1 := m.comp measurable_subtype_coe
  have sub : Function.support (fun x : l.o.D => f x.1) ⊆ {(1 : l.o.D)}ᶜ := by
    rintro x n rfl; exact n one
  have key : ∫⁻ z, f z ∂(l.B.disc.crossing.map (Subtype.val : l.o.D → Z)) = ∫⁻ σ, f (l.r σ).1 ∂Δ.crossing := by
    refine (lintegral_map m measurable_subtype_coe).trans ?_
    rw [l.crossing Δ]
    exact (setLIntegral_eq_of_support_subset sub).trans (lintegral_map m' (map_continuous l.r).measurable)
  rw [Place.Completion.measure, lintegral_smul_measure, lintegral_smul_measure]
  exact congrArg _ key

end One

set_option maxHeartbeats 800000 in
theorem exists_maps [α.Integral] (H : α.Hypothesis) (X : α.Extension Z) :
    ∃ (ι : WeilReal →ₜ* Z) (j : ∀ p : Nat.Primes, WeilGroup p × S3 →ₜ* Z), (∀ x, Z.pos (ι x) = WeilReal.pos x) ∧
      (∀ (p : Nat.Primes) (x : WeilGroup p × S3), Z.pos (j p x) = WeilGroup.deg x.1 * Real.log p) ∧
      (∀ p : Nat.Primes, ∃ o : X.β.Place, o.IsOver p ∧ (∀ x, j p x ∈ o.D) ∧ ∀ z ∈ o.D, ∃ x, j p x = z) ∧
      ∀ (Y : Flow) (X' : α.Extension Y) (q : Z → Y) (k : X'.L →ₒ X.L), (∀ a, k (X'.i a) = X.i a) →
        (∀ z a, X.β z (k a) = k (X'.β (q z) a)) → ∀ κ : Measure Y, Cone.Arithmetic X'.β κ →
          ∀ f : Y → ENNReal, Measurable f → (∀ x y, f (x * y) = f (y * x)) → f 1 = 0 →
            ∫⁻ y, f y ∂κ = weil ι j fun z => f (q z) := by
  obtain ⟨κ₀, A⟩ := α.arithmetic
  choose o h using A.exists_place
  have C (v : Spot) := (A.nonempty_completion (o v)).some
  obtain ⟨T₀, w₀, im, u₀⟩ := exists_largest_infinity (C none) H.infinity (h none)
  obtain ⟨T, rfl⟩ : ∃ T : ∀ v, Largest (C v), T none = T₀ := ⟨Option.rec T₀ fun p => (H.largest _ (h p)).some, rfl⟩
  obtain ⟨E, numbers : E.IsNumbers⟩ := H.numbers
  choose w _ rot u _ atPrime using fun p : Nat.Primes => numbers.exists_product (T p) ((T p).localisation E) (h p)
  have atReal : (ENNReal.ofReal (Spot.vol none) • (T none).disc.crossing).map w₀ = WeilReal.measure := by
    simpa [Spot.vol, (T none).obeys.crossing_eq ((T _).line (h _)) ((T _).ne_top (h _))] using
      Stated.map_real ((T _).line (h _)) (T _).bot w₀ u₀
  have l (v : Spot) := (T v).localisation X
  refine ⟨localMap (l none) w₀, fun p => localMap (l p) (w p), fun x => ?_, fun p x => ?_, fun p => ?_, ?_⟩
  · obtain ⟨σ, rfl⟩ := w₀.surjective x
    exact (pos_localMap (l none) w₀ σ).trans (Factors.pos_eq (u₀ σ)).symm
  · obtain ⟨σ, rfl⟩ := (w p).surjective x
    exact (pos_localMap (l p) (w p) σ).trans (Stated.pos_eq_deg (u p σ))
  · refine ⟨(l p).o, (l p).above.isOver.2 (h p), fun x => ((l p).r ((w p).symm x)).2, fun z m => ?_⟩
    obtain ⟨σ, e⟩ := (l p).surjective ⟨z, m⟩
    exact ⟨w p σ, (localMap_apply (l p) (w p) σ).trans (congrArg Subtype.val e)⟩
  intro Y X' q k base act κ B f m c one
  have l' (v : Spot) := (T v).localisation X'
  have key (v : Spot) : ∫⁻ y, f y ∂((l' v).B.measure v) =
      ∫⁻ σ, f (q ((l v).r σ).1) ∂(ENNReal.ofReal v.vol • (T v).disc.crossing) := by
    obtain ⟨g, e⟩ := conj_localisation (l' v) ((l v).e.comp k) (fun σ => q ((l v).r σ).1)
      (fun a => by simp only [OpHom.comp_apply, base, (l v).base])
      (fun σ a => by simp only [OpHom.comp_apply, (l v).equivariant, act])
    refine (lintegral_localisation (l' v) (T v).disc v m one).trans (lintegral_congr fun σ => ?_)
    exact ((congrArg f (e σ)).trans ((c _ _).trans (congrArg f (inv_mul_cancel_left _ _)))).symm
  have S := B.splits (fun v => (l' v).above.isOver.2 (h v)) fun v => (l' v).B
  unfold weil
  refine (S.lintegral_eq m c).trans (tsum_congr fun v => (key v).trans ?_)
  rcases v with _ | p
  · exact lintegral_equiv w₀ atReal fun σ => f (q ((l none).r σ).1)
  · exact lintegral_equiv (w p) (atPrime p) fun σ => f (q ((l p).r σ).1)

end Maps

section Worlds
open GaussianFoundations Laurent Integers Set Function Filter Topology MeasureTheory Cone Translations
variable {K : Type} [CField K] {α : Translations K Flow.line} {Z Y : Flow} {Λ : Lin} [World Λ] [Large Λ] {Θ : Integers.Theta Λ}

theorem exists_extension {φ : OpsIn K Λ} (h : φ.PresentsCover Θ.cover α) (N : Integers.Cover Θ Z) :
    ∃ (X : α.Extension Z) (ψ : OpsIn X.L Λ), ψ.PresentsCover N X.β ∧ ∀ a, ψ (X.i a) = φ a := by
  obtain ⟨L, _, β, ψ, k⟩ := exists_presentsCover N
  obtain ⟨i, e⟩ : ∃ i : K →ₒ L, ∀ a, ψ (i a) = φ a := OpHom.exists_factor (C := Op Λ) ⟨φ.1, φ.2, φ.3⟩ ⟨ψ.1, ψ.2, ψ.3⟩
    fun a => k.mem_range.2 (N.le (h.mem_range.1 ⟨a, rfl⟩))
  have inj : Injective ψ := OpHom.injective (⟨ψ.1, ψ.2, ψ.3⟩ : L →ₒ Op Λ)
  have back {a} (m : Θ.field (ψ a).graph) : a ∈ range i := (h.mem_range.2 m).imp fun b f => inj ((e b).trans f)
  have const (a) : i a ∈ QuaternionForms.consts L ↔ a ∈ QuaternionForms.consts K := by rw [k.mem_consts, e, h.mem_consts]
  refine ⟨⟨L, β, i, Z.toLine.surjective, Z.isCompact_ker, ⟨fun m => ?_, fun ⟨a, m, e⟩ => e ▸ (const a).2 m⟩, fun σ a => inj (Op.graph_inj.1 ?_),
    fun {a} f => back (N.fixed (k.mem_range.1 ⟨a, rfl⟩) fun g z => by rw [← k.act, f g z])⟩, ψ, k, e⟩
  · obtain ⟨a, rfl⟩ := back (Θ.cover.act.constants_le (k.mem_consts.1 m)); exact ⟨a, (const a).1 m, rfl⟩
  rw [k.act, e, e, h.act]; exact N.apply_eq Θ.cover.toAbove rfl (h.mem_range.1 ⟨a, rfl⟩)

theorem exists_inclusion {N : Integers.Cover Θ Z} {M : Integers.Cover Θ Y} {q : GaussianFoundations.Motives.Onto Z Y}
    (r : GaussianFoundations.Motives.GaloisCurveConstruction.Restricts N M q) {X : α.Extension Z} {X' : α.Extension Y} {ψ : OpsIn X.L Λ} {ψ' : OpsIn X'.L Λ}
    (k : ψ.PresentsCover N X.β) (k' : ψ'.PresentsCover M X'.β) (same : ∀ a, ψ' (X'.i a) = ψ (X.i a)) :
    ∃ i : X'.L →ₒ X.L, (∀ a, i (X'.i a) = X.i a) ∧ ∀ z a, X.β z (i a) = i (X'.β (q z) a) := by
  obtain ⟨i, e⟩ : ∃ i : X'.L →ₒ X.L, ∀ a, ψ (i a) = ψ' a := OpHom.exists_factor (C := Op Λ) ⟨ψ'.1, ψ'.2, ψ'.3⟩ ⟨ψ.1, ψ.2, ψ.3⟩
    fun a => k.mem_range.2 (r.mem.1 (k'.mem_range.1 ⟨a, rfl⟩)).1
  have inj : Injective ψ := OpHom.injective (⟨ψ.1, ψ.2, ψ.3⟩ : X.L →ₒ Op Λ)
  refine ⟨i, fun a => inj ((e _).trans (same a)), fun z a => inj (Op.graph_inj.1 ?_)⟩
  rw [k.act, e, e, k'.act]; exact (r.act (k'.mem_range.1 ⟨a, rfl⟩) z).symm

end Worlds
end QuaternionForms.Sig

namespace QuaternionForms.Sig
open Filter MeasureTheory
open GaussianFoundations (Flow Lin World)

structure HasFormula {L : Lin} [World L] {Θ : GaussianFoundations.Integers.Theta L} {Z : Flow} (N : GaussianFoundations.Integers.Cover Θ Z)
    (ι : WeilReal →ₜ* Z) (j : ∀ p : Nat.Primes, WeilGroup p × S3 →ₜ* Z) : Prop where
  pos_real : ∀ x, Z.pos (ι x) = WeilReal.pos x
  pos_prime : ∀ (p : Nat.Primes) (x : WeilGroup p × S3), Z.pos (j p x) = WeilGroup.deg x.1 * Real.log p
  stable : ∀ (p : Nat.Primes) (z z' : Z), LanglandsGroupTheory.IsFrobenius N p z → IsConj z z' → LanglandsGroupTheory.IsFrobenius N p z'
  unramified : ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H] (f : Z →ₜ* H),
    GaussianFoundations.Galois.NoSmallSubgroups H → ∀ᶠ p : Nat.Primes in cofinite, (∀ x, Z.pos (j p x) = 0 → f (j p x) = 1) ∧
      ∃ x, Z.pos (j p x) = Real.log p ∧ ∀ z, LanglandsGroupTheory.IsFrobenius N p z → IsConj (f z) (f (j p x))
  formula : ∀ V ∈ nhds (1 : Z), ∃ (Y : Flow) (_ : FiniteCoverTheory.Linear Y) (q : Z.Hom Y) (S : GaussianFoundations.Zeros.Spectrum Y) (κ : Measure Y),
    (∀ z, q z = 1 → z ∈ V) ∧ S.Integral ∧ FiniteCoverTheory.Diffusion.Explicit S κ ∧
      ∀ f : Y → ENNReal, Measurable f → (∀ x y, f (x * y) = f (y * x)) → f 1 = 0 → ∫⁻ y, f y ∂κ = weil ι j fun z => f (q z)

end QuaternionForms.Sig

namespace FiniteCoverTheory.Sig
open GaussianFoundations GaussianFoundations.Integers Filter

set_option maxHeartbeats 800000 in
theorem hasFormula {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Integers.Cover Θ Z}
    (equipped : LanglandsGroupTheory.Equipped L) (absolute : LanglandsGroupTheory.IsAbsolute N) : ∃ ι j, QuaternionForms.Sig.HasFormula N ι j := by
  obtain ⟨L', _, _, _, S, -, same, -⟩ := Join.exists_stage equipped absolute
  have large := S.ground.large
  obtain ⟨K, _, α, φ, h⟩ := QuaternionForms.exists_presentsCover S.Θ.cover
  have integral := h.integral
  obtain ⟨X, ψ, k, base⟩ := QuaternionForms.Sig.exists_extension h S.E.toCover
  obtain ⟨ι, j, a, b, stab, parts⟩ := QuaternionForms.Sig.exists_maps (h.hypothesis S.ground.mainTheorems) X
  refine ⟨ι, j, ⟨a, b, fun _ _ _ f c => f.of_isConj c, ?_, ?_⟩⟩
  · intro H _ _ _ _ _ f lie
    obtain ⟨_, _, R, κ, c, A⟩ := Infinity.exists_arithmetic k
    filter_upwards [Infinity.ae_slice R c f lie, same.frobenius f lie] with p powers agree
    obtain ⟨o, above, into, onto⟩ := stab p
    obtain ⟨one, θ, m, e, cls⟩ := A.stabiliser f powers above
    obtain ⟨x, rfl⟩ := onto θ m
    refine ⟨fun y => one _ (into y), x, e, fun z frob => ?_⟩
    obtain ⟨g, eq⟩ := agree z _ frob (LanglandsGroupTheory.isFrobenius_frob S.E.toCover p)
    have eq' : f (LanglandsGroupTheory.frob S.E.toCover p) = f (g * z * g⁻¹) := eq
    exact IsConj.trans (isConj_iff.2 ⟨f g, by rw [eq', map_mul, map_mul, map_inv]⟩) cls
  intro V n
  obtain ⟨Y₀, f, lie, small⟩ := exists_lie_hom n
  obtain ⟨Y, linear, g, inj⟩ := exists_linear_of_lie lie
  obtain ⟨M, r⟩ := Motives.GaloisCurveConstruction.exists_quotient S.E.toCover (.ofHom (g.comp f))
  obtain ⟨X', ψ', k', base'⟩ := QuaternionForms.Sig.exists_extension h M
  obtain ⟨i, square, act⟩ := QuaternionForms.Sig.exists_inclusion r k k' fun a => (base' a).trans (base a).symm
  obtain ⟨_, _, R, κ, c, A⟩ := Infinity.exists_arithmetic k'
  have U := FiniteCoverTheory.Main.coversHaveVanishingQuadraticPart.out R
  obtain rfl := Infinity.crosses_unique c U.crosses fun _ fin => ⟨fin, rfl⟩
  obtain ⟨Sp, gives, int⟩ := U.zeros
  exact ⟨Y, linear, g.comp f, Sp, _, fun z e => small z (inj (e.trans (map_one g).symm)), int, U.explicit gives,
    parts Y X' (fun z => g.comp f z) i square act _ A⟩

end FiniteCoverTheory.Sig
