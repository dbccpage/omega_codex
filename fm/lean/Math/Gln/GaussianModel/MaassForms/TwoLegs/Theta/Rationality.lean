import Gln.GaussianModel.MaassForms.TwoLegs.Theta.Values
import Gln.GaussianModel.MaassForms.TwoLegs.Theta.Algebraicity

noncomputable section
namespace Maass.Legs
open GaussianFoundations GaussianFoundations.Galois Filter Topology Finset Line Adelic
open GaussianFoundations.Integers (Cover)

theorem IsFormula.comp {ι κ : Type} {Ω : Lin} {Φ : (ι → Ω.Sub Unit) → Ω.Sub Unit} (h : IsFormula Φ) (f : ι → κ) :
    IsFormula fun A : κ → _ => Φ fun i => A (f i) := by
  induction h with
  | const Y => exact .const Y
  | var i => exact .var _
  | inf _ _ a b => exact a.inf b
  | sup _ _ a b => exact a.sup b

namespace Theta
variable {ℓ : ℕ} [Fact ℓ.Prime] {τ σ : Scale} {F E : Type} [Field F] [NumberField F] [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E]
  {L k : Lin} [World L] [Tensor k] [Complete k] [IsRich k] {𝒱 : Ultrafilter ℕ} {Q : Quadratic ℓ E} {𝓦 : Wide τ F L} {hat : Point (FieldUltrapower 𝒱 L) k}
  {emb : SitedFieldEmbedding L k} {C : Curve k (Shift ℓ) (Plane ℓ)} {𝒜 : Adic σ E k} {r : σ → ℤ} {c : ℝ} {Θ : Integers.Theta L} {Z : Flow}

theorem dist_sup_indep {R : Set Site} {X Y K : L.Sub Unit} (x : On R X) (y : On R Y) (o : On Rᶜ K) : dist (X ⊔ K) (Y ⊔ K) ≤ dist X Y * (1 - rk K) := by
  have {X Y : L.Sub Unit} (x : On R X) (y : On R Y) : exc (X ⊔ K) (Y ⊔ K) ≤ exc X Y * (1 - rk K) := by
    grw [excess_sup_le₂, excess_eq_zero₂.2 (le_sup_right (b := K)), ← inf_top_eq X, excess_product₂ x y (Class.top _) o]; simp [excess_of_ge₂ (le_top (a := K))]
  rw [dist_eq_excess_add_excess, dist_eq_excess_add_excess]; linarith [this x y, this y x]

theorem twoLegs_of_dense {ι : Type} {I : Set ι} {N : Cover Θ Z} {H π} {V : ι → Cl F → L.Sub Unit} {R : Set Site} (h : TwoLegs N H 𝒱 π fun i : I => V i)
    (cR : R.Countable) (o : ∀ i c, On R (V i c)) (d : ∀ i, ∀ ε > 0, ∃ j : I, ∀ c, ∀ᶠ m in 𝒱, dist (V i (c * π m)) (V j (c * π m)) ≤ ε) :
    TwoLegs N H 𝒱 π V := fun J R' c' ε e => by
  classical
  choose j near using fun i => d i _ (half_pos e)
  obtain ⟨S, K, s, m, n, off, h⟩ := h (J.image j) _ (cR.union c') _ (half_pos e)
  refine ⟨S ∘ j, K, fun _ => s _, m, n, by sites, fun c => ?_⟩
  filter_upwards [h c, J.eventually_all.2 fun i _ => near i c] with a h near z r i b
  have := dist_sup_indep (o i (c * π a)) (o (j i) (c * π a)) ((N.act z).on m (S := Rᶜ) (by sites))
  rw [PartialRankEmbedding.rk_eq _ m] at this
  have := this.trans (mul_le_mul_of_nonneg_right (near i b) (sub_nonneg.2 (rk_le_one K)))
  exact (dist_triangle_right ..).trans ((add_le_add (h z r _ (mem_image_of_mem j b)) this).trans (by linarith))

namespace Setting
variable [ExactLines] [Boxes] [TwoLines] (S : Setting Q 𝓦 hat emb C) (line : IsLine Q 𝒜 r C) (c0 : 0 ≤ c) (big : S.Big c) (lt : S.δ < c ^ 2)

include c0 big in
theorem exists_isTheta_one : ∃ O, ∀ j : ℤ, IsTheta C emb S.μ (height S.integral) 1 c (S.R ∪ S.dial.sites) O S.B fun v => S.Θ v ((S.π : Cl F) ^ j) 1 :=
  (S.exists_isTheta c0 big 1).imp fun _ h j => by
    simpa only [OneMemClass.coe_one, one_smul, map_one, div_one, QuotientGroup.mk_one, one_mul, Set.ofPred_mem_eq] using h j 1 one_pos

include line c0 big lt

theorem eq_of_same (𝒲 : Ultrafilter ℕ) {u : Cl F} (h : ∀ Φ, IsFormula Φ → Tendsto (fun j : ℕ =>
    rk (Φ fun v : S.B => S.Θ v ((S.π : Cl F) ^ j * u) 1) - rk (Φ fun v => S.Θ v ((S.π : Cl F) ^ j) 1)) 𝒲 (𝓝 0)) :
    ∃ m : ℤ, Ideles.pos u = m * (2 * Real.log ℓ) ∧ (m = 0 → u ∈ unitsAt F ℓ) := by
  obtain ⟨t, u, unit, rfl⟩ := S.exists_idele u
  obtain ⟨O, a⟩ := S.exists_isTheta_one c0 big
  obtain ⟨O', b⟩ := S.exists_isTheta c0 big t
  obtain ⟨γ, e⟩ := two_lines 𝒲 (A' := fun j v => S.Θ v (S.idele t * (S.π : Cl F) ^ (j : ℤ)) 1) line t (fun j => a j) (fun j => b j 1 one_pos) S.marking lt
    (S.marking.pull t.1).pos fun J x Φ i f => by
      simpa only [← mul_assoc, S.Θ_unit (i _) one_pos unit, zpow_natCast, mul_comm _ (S.idele t : Cl F)] using h _ (f.comp fun j => ⟨x j, i j⟩)
  have : γ.det ≠ 0 := fun z => by simpa [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det, z] using t.1.det_ne_zero
  obtain ⟨m, u', unit', e⟩ := (S.class_eq_iff (t := t)).2 ⟨.mkOfDetNeZero γ this, Units.ext e⟩
  obtain ⟨x, ⟨x₁, x₂⟩, rfl⟩ := S.mem_unitsAt.1 unit
  obtain ⟨y, ⟨y₁, y₂⟩, rfl⟩ := S.mem_unitsAt.1 unit'
  refine ⟨m, ?_, fun z => S.mem_unitsAt.2 ⟨y * x, by simp [x₁, x₂, y₁, y₂], by simp [e, z]⟩⟩
  rw [e]; simp [Ideles.pos_mk x, Ideles.pos_mk y, S.inorm_eq, x₁, x₂, y₁, y₂]

theorem mem_of_same (𝒲 : Ultrafilter ℕ) {u : Cl F} (h : ∀ Φ, IsFormula Φ → Tendsto (fun j : ℕ =>
    rk (Φ fun v : S.B => S.Θ v ((S.π : Cl F) ^ j * u) 1) - rk (Φ fun v => S.Θ v ((S.π : Cl F) ^ j) 1)) 𝒲 (𝓝 0))
    (p : Ideles.pos u = 0 ∨ ∃ p : ℕ, p.Prime ∧ Ideles.pos u = Real.log p) : u ∈ unitsAt F ℓ := by
  obtain ⟨m, e, z⟩ := S.eq_of_same line c0 big lt 𝒲 h
  have l := Real.log_pos (one_lt_prime (ℓ := ℓ))
  obtain p | ⟨p, prime, q⟩ := p
  · exact z (Int.cast_eq_zero.1 (eq_zero_of_ne_zero_of_mul_right_eq_zero (by positivity) (e ▸ p)))
  lift m to ℕ using Int.cast_nonneg_iff.1 (nonneg_of_mul_nonneg_left (e ▸ q ▸ Real.log_natCast_nonneg p) (by positivity))
  have : (p : ℝ) = (ℓ ^ m) ^ 2 := Real.log_injOn_pos (by simpa using prime.pos) (by have := prime_pos (ℓ := ℓ); simp; positivity) (by simp [← q, e]; ring)
  exact (Nat.Prime.not_prime_pow (x := ℓ ^ m) le_rfl (by rwa [← show p = (ℓ ^ m) ^ 2 from mod_cast this])).elim

theorem eventually_rational [Sheaves L] [Places L] [Integers.Large L] [HasFlows] [Squares] [Frozen] (f : Factors Θ.primes fun 𝔭 => 𝓦.div (some 𝔭)) :
    ∀ᶠ N in covers Θ, ∃ A : Artin F N.2 ℓ, ∀ v ∈ S.B, ∃ X, N.2.field X ∧ ∀ z c, (z, c) ∈ A.rel → emb (N.2.act z X) = S.Θ v c⁻¹ (N.1.exp z) := by
  obtain ⟨I, cI, dense'⟩ := S.exists_dense
  have dense (v : S.B) (ε : ℝ) (e : 0 < ε) := (dense' v ε e).imp fun _ h => h.mono fun _ h => h 1 one_pos
  have := cI.to_subtype
  have t := tendsto_pow S.toAutomorphicFormDictionary
  have t₁ : Tendsto (fun m : ℕ => (S.π : Cl F) ^ m) atTop (fine F) := by simpa using t 1
  have flows := HasFlows.out Θ 𝓦 S.dial (fun p : S.B × Cl F => S.P.line p.2.out (S.lift p.1)) S.finrank f
    (S.P.countable_line.mono (by rintro _ ⟨p, rfl⟩; exact ⟨(p.2.out, S.lift p.1), rfl⟩))
    fun p => ⟨by simpa [Ideles.site] using S.unmarked p.1.2, fun _ => S.P.class_mark S.off _⟩
  refine (flows.and (Squares.out (V := fun v : I => S.V v) (ℓ := ℓ) S.finrank S.isTotallyComplex f S.le t₁
    (fun v => Boxes.isBox 𝓦 _ _ S.finrank S.off (S.unmarked v.1.2))
    (flows.mono fun N ⟨Z₁, h⟩ => ⟨Z₁, fun p => h.mem (p.1, p.2), h.closed, h.index, fun z m p => h.act z m (p.1, p.2), h.frob⟩) Fact.out
    (fun u m v c s p => S.V_unit v.1.2 p m c) fun u z h => ?_)).mono ?_
  · have (v : S.B) : S.Θ v u 1 = S.Θ v 1 1 := congrArg (hat ·) <| eq_of_forall_dist_le fun ε e => dist_ultralimit_le <| by
      obtain ⟨w, near⟩ := dense v (ε / 3) (by positivity)
      filter_upwards [((t u).eventually near).filter_mono S.le, ((t 1).eventually near).filter_mono S.le,
        (h w 1).eventually_le_const (u := ε / 3) (by positivity)] with m a b d
      rw [one_mul u] at d; rw [dist_comm] at b
      exact (dist_triangle4 ..).trans ((add_le_add (add_le_add a d) b).trans (add_thirds ε).le)
    exact S.mem_of_same line c0 big lt (pure 0) (fun Φ _ => tendsto_nhds_of_eventually_eq (by simp [this])) (.inl z)
  rintro ⟨Z, N⟩ ⟨⟨Z₁, all⟩, A, some, legs⟩
  have near (v : S.B) (ε : ℝ) (e : 0 < ε) := (dense v ε e).imp fun _ h c => ((t c).eventually h).filter_mono S.le
  have cR := S.spec.1.union S.dial.countable
  have mem (v : S.B) (c) : N.field (S.V v c 1) := all.mem (v, c) 1 one_pos
  obtain h | ⟨u, n, p, h⟩ := Frozen.out A (V := fun (v : S.B) c => S.V v c 1) (FieldUltraproduct.ultra 𝒱 _) hat emb S.const S.le t₁ cR
    (fun v c => ⟨S.on_V v.2 one_pos c, mem v c⟩) (twoLegs_of_dense legs cR (fun v => S.on_V v.2 one_pos) near)
  swap; exact (n (S.mem_of_same line c0 big lt 𝒱 (fun Φ f => (h Φ f).comp (t₁.mono_left S.le)) p)).elim
  refine ⟨A, fun v b => (h ⟨v, b⟩).imp fun X h => ⟨h.1, fun z c r => (h.2 z c r).symm.trans (congrArg (hat ·) ?_)⟩⟩
  refine eq_of_forall_dist_le fun ε e => dist_ultralimit_le (𝒰 := 𝒱) (K := fun _ => L) ?_
  obtain ⟨w, near⟩ := dense' ⟨v, b⟩ (ε / 2) (by positivity)
  filter_upwards [((t c⁻¹).eventually near).filter_mono S.le] with m near
  grw [dist_triangle_right _ _ (N.act z (S.V w (c⁻¹ * (S.π : Cl F) ^ m) 1)), PartialRankEmbedding.dist_eq _ (mem ⟨v, b⟩ _) (mem w _),
    some.act z (A.mem_group.2 ⟨c, r⟩) (w, _) 1 one_pos, mul_one, near 1 one_pos, near _ (Z.exp_pos z), add_halves]

end Setting
end Theta
end Maass.Legs
