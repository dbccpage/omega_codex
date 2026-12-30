import Gln.GaussianModel.SteinbergForms.Deformation.Sections.MatrixFibre
import Gln.GaussianModel.SteinbergForms.Deformation.Sections.AlongIsogeny
import Gln.GaussianModel.SteinbergForms.Theta.Adic.Family

noncomputable section
namespace SteinbergForms.Deform
open Sections SteinbergRankThree.Half MvPowerSeries Theta Maass GaussianFoundations Topology
open Abelian hiding weight
open Filter hiding Germ map_map
open Finsupp (weight)
open Fintype (card)
open scoped Classical Matrix

variable [Datum] {σ : Scale} {κ μ : σ → Type} [∀ i, Fintype (κ i)] {ι α : Type} [Fintype ι] {ω : ι → ℝ} {ν : ℝ}

namespace Sections

variable (ω ν) in
def rowsOf (g : ∀ i, κ i → MvPowerSeries ι Cl) (i : σ) : Matrix (ι →₀ ℕ) (κ i) Cl := .of fun d u => if weight ω d < ν * σ.N i then coeff d (g i u) else 0

variable {g g' : ∀ i, κ i → MvPowerSeries ι Cl}

omit [Fintype ι] in
theorem controls_of (Φ : σ → MvPowerSeries ι Cl →ₗ[Cl] MvPowerSeries ι Cl) (C : ℝ) (e : ∀ᶠ i in σ.𝒰, ∀ u, Φ i (g i u) = g' i u)
    (h : ∀ i f, ∀ ε > 0, (∀ d, weight ω d < ν * σ.N i → ‖coeff d f‖ ≤ ε) → ∀ d, weight ω d < ν * σ.N i → ‖coeff d (Φ i f)‖ ≤ Real.exp (C * σ.N i) * ε) :
    Controls (rowsOf ω ν g) (rowsOf ω ν g') := ⟨C, e.mono fun i e x ε p l d => by
  have k (g : ∀ i, κ i → _) (d) : (rowsOf ω ν g i *ᵥ x) d = if weight ω d < ν * σ.N i then coeff d (∑ u, x u • g i u) else 0 := by
    simp [rowsOf, Matrix.mulVec, dotProduct, mul_comm (x _)]
  rw [k]; split_ifs with m
  · simpa [e] using h i (∑ u, x u • g i u) ε p (fun d m => by simpa only [k, m, ite_true] using l d) d m
  · simp; positivity⟩

theorem controls_mul (p : ∀ i, 0 < ω i) {v : σ → MvPowerSeries ι Cl} (l : ∀ i, GaussLe 1 1 (v i)) (e : ∀ᶠ i in σ.𝒰, ∀ u, v i * g i u = g' i u) :
    Controls (rowsOf ω ν g) (rowsOf ω ν g') := controls_of (fun i => .mulLeft Cl (v i)) 0 e fun i f ε o h d m => by
  rw [LinearMap.mulLeft_apply, coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x a => ?_
  grw [norm_mul, h _ ((weight_mono p (le_add_self.trans_eq (show x.1 + x.2 = d by simpa using a))).trans_lt m), show ‖coeff x.1 (v i)‖ ≤ 1 by simpa [← NNReal.coe_le_one] using l i x.1]
  simp

theorem controls_linear (p : ∀ i, 0 < ω i) {A : Matrix ι ι Cl} (z : ∀ j k, ω j ≠ ω k → A j k = 0)
    (e : ∀ᶠ i in σ.𝒰, ∀ u, (Germ.ofMatrix A).pull (g i u) = g' i u) : Controls (rowsOf ω ν g) (rowsOf ω ν g') := by
  obtain ⟨c, l, o⟩ := ((eventually_all.2 fun j => eventually_all.2 fun k =>
    (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (p j))).eventually_ge_atTop ‖A j k‖).and (eventually_ge_atTop 0)).exists
  have (e d : ι →₀ ℕ) : ‖coeff d ((Germ.ofMatrix A).mono e)‖ ≤ if weight ω d = weight ω e then Real.exp (c * weight ω e) else 0 := by
    induction e using exponent_induction generalizing d with
    | zero => by_cases h : d = 0 <;> simp [coeff_one, h]; positivity
    | step e j i =>
      rw [Germ.mono_add, Germ.mono_single, pow_one, Germ.ofMatrix_apply, Finset.mul_sum, map_sum]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
      by_cases q : ω j = ω k
      swap; simp [z _ _ q]; positivity
      rw [mul_smul_comm, map_smul, X, coeff_mul_monomial]
      by_cases m : Finsupp.single k 1 ≤ d
      swap; rw [ite_eq_right m]; simp; positivity
      obtain ⟨d, rfl⟩ := le_iff_exists_add'.1 m
      grw [ite_eq_left m, add_tsub_cancel_right, mul_one, norm_smul, i, l]
      simp [Finsupp.weight_single, q, mul_add, Real.exp_add, mul_comm (Real.exp (c * ω k))]
  refine controls_of (fun _ => (Germ.ofMatrix A).pull.toLinearMap) (c * ν) e fun i f ε p h d m => ?_
  rw [AlgHom.toLinearMap_apply, Germ.coeff_pull]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x _ => ?_
  grw [norm_mul, this]; split_ifs with q
  · grw [h x (q ▸ m), ← q, m, mul_comm, mul_assoc]
  · simp; positivity

theorem exists_spanning {R J I : Type} [CommRing R] [IsLocalRing R] [AddCommGroup J] [Module R J] {U : Submodule R J} {d} (B : Module.Basis (Fin d) R U)
    {v : I → J} (m : ∀ i, v i ∈ U) (s : U ≤ .span R (.range v)) : ∃ q : Fin d → I, .span R (.range fun u => v (q u)) = U := by
  have := Module.Free.of_basis B
  have := Module.Finite.of_basis B
  have := Module.finitePresentation_of_projective R U
  obtain ⟨_, a, b, k⟩ := Module.exists_basis_of_span_of_flat _ ((Submodule.span_range_subtype_eq_top_iff _ m).2
    (s.antisymm' (Submodule.span_le.2 (Set.range_subset_iff.2 m))))
  exact ⟨fun u => a (B.indexEquiv b u), (Submodule.span_range_subtype_eq_top_iff _ fun _ => m _).1 (by convert (b.reindex (B.indexEquiv b).symm).span_eq; simp [k])⟩

theorem exists_monomials {A : Torus D Ix} [A.Algebraic] {Λ : Submodule ℤ D} {P} [Λ.IsLattice ℚ] (X : Model A Λ P) (ρ : Ray A Λ) {y : Polarised A} {w t : ℝ} (e : y.Λ = Λ) (o : 0 < t)
    (pol : w • y.pol = t • ρ.pol) : ∃ (b : y.Basis σ w) (f : ∀ i, Fin (b.dim i) → _) (T : Set _), T.Finite ∧ (∀ f ∈ T, ∃ H, A.Ample Λ H ∧ f ∈ X.Θ H) ∧ ∀ᶠ i in σ.𝒰,
      Submodule.span _ (.range (f i)) = X.Θ (ρ.cls (t * σ.N i)) ∧ ∀ u, f i u ∈ Submonoid.closure T ∧ X.Rel (ρ.cls (t * σ.N i)) (f i u) (b.sec i u) := by
  subst e
  obtain ⟨H₀, h₀, g⟩ := ρ.exists_generators X.toScheme
  let H (j : Option _) := j.elim H₀ ρ.gen
  have h : ∀ j, A.Ample y.Λ (H j) := Option.rec h₀ ρ.ample_gen
  choose r f F rel using fun j => X.exists_bases (h j)
  let Z := Σ j, Fin (r j)
  let Mon (K) (n : ℕ) := {m : Multiset Z | m.card = n + 1 ∧ (m.map (H ·.1)).sum = K ∧ (m.map fun z => (f z.1 z.2).1).prod ∈ X.Θ K ∧
    X.Rel K (m.map fun z => (f z.1 z.2).1).prod (m.map fun z => (F z.1 z.2).1).prod}
  have sp (j : Option _) : X.Θ (H j) = .span _ (.range fun u => (f j u).1) :=
    ((Submodule.span_range_subtype_eq_top_iff _ fun u => (f j u).2).1 (f j).span_eq).symm
  have N : Tendsto (fun i => t * σ.N i) σ.𝒰 atTop := σ.tendsto_cast.const_mul_atTop o
  choose d B _ vol _ using fun i => X.exists_basis (ρ.ample (t * σ.N i))
  have : ∀ᶠ i in σ.𝒰, ∃ (m : Fin (d i) → Multiset Z) (n : ℕ), n ≤ (∑ j, ρ.weight j) * (t * σ.N i) ∧ (∀ u, m u ∈ Mon (ρ.cls (t * σ.N i)) n) ∧
      .span _ (.range fun u => ((m u).map fun z => (f z.1 z.2).1).prod) = X.Θ (ρ.cls (t * σ.N i)) := (N.eventually g).mono fun i g => by
    obtain ⟨n, l, s⟩ := g (fun K n => X.Θ K ≤ .span _ (.range fun m : Mon K n => (m.1.map fun z => (f z.1 z.2).1).prod))
      ((sp none).trans_le (Submodule.span_mono (Set.range_subset_iff.2 fun u => ⟨⟨{⟨none, u⟩}, rfl, by simpa using ⟨rfl, (f none u).2, rel none u⟩⟩, by simp⟩)))
      fun K n j a q l => by
        grw [q, l, show X.Θ (ρ.gen j) = _ from sp (some j), Submodule.span_mul_span]
        refine Submodule.span_mono ?_
        rintro _ ⟨_, ⟨⟨m, c, s, k, r⟩, rfl⟩, _, ⟨u, rfl⟩, rfl⟩
        refine ⟨⟨m + {⟨some j, u⟩}, by simpa, by simp [s]; rfl, by simpa using X.mul_mem a (ρ.ample_gen j) k (f (some j) u).2, fun v z => ?_⟩, by simp⟩
        simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_singleton, Multiset.prod_singleton, X.triv_add a (ρ.ample_gen j), Pi.mul_apply, map_mul,
          r v z, rel (some j) u v z]
        exact mul_mul_mul_comm ..
    obtain ⟨q, e⟩ := exists_spanning (B i) (fun m : Mon _ n => m.2.2.2.1) s
    exact ⟨(q ·), n, l, fun u => (q u).2, e⟩
  obtain ⟨m, k⟩ := skolem.1 this
  have grow := ρ.grows.scale o
  refine ⟨⟨d, fun i => ρ.cls (t * σ.N i), fun i u => ((m i u).map fun z => (F z.1 z.2).1).prod, pol ▸ grow.2.comp σ.tendsto_cast, ?_,
    ⟨.range fun z : Z => (H z.1, F z.1 z.2), (∑ j, ρ.weight j + 1) * t, Set.finite_range _, Set.forall_mem_range.2 fun z => ⟨h _, (F _ _).2⟩, ?_⟩, ?_⟩,
    fun i u => ((m i u).map fun z => (f z.1 z.2).1).prod, .range fun z : Z => (f z.1 z.2).1, Set.finite_range _, Set.forall_mem_range.2 fun z => ⟨_, h _, (f _ _).2⟩,
    k.mono fun i ⟨_, _, a, s⟩ => ⟨s, fun u => ⟨multiset_prod_mem _ (Multiset.forall_mem_map_iff.2 fun z _ => Submonoid.subset_closure ⟨z, rfl⟩), (a u).2.2.2⟩⟩⟩
  · simp only [vol, ← Torus.vol_smul, pol]; exact grow.vol.comp σ.tendsto_cast
  · filter_upwards [k, N.eventually_ge_atTop 1] with i ⟨n, l, a, _⟩ one u
    exact ⟨(m i u).map fun z => (H z.1, F z.1 z.2), Multiset.forall_mem_map_iff.2 fun z _ => ⟨z, rfl⟩, by rw [Multiset.card_map, (a u).1]; push_cast; linarith,
      by rw [Multiset.map_map]; exact (a u).2.1, by rw [Multiset.map_map]; rfl⟩
  filter_upwards [k] with i ⟨_, _, a, s⟩
  have ind : LinearIndependent Qbar fun u => mapJets P.ring.subtype ((m i u).map fun z => (f z.1 z.2).1).prod := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Set.range_comp' (mapJets _), ← mapSys_span, s, Fintype.card_fin]
    exact Nat.cast_injective ((vol i).trans ((X.map P.ring.subtype).finrank_Θ (ρ.ample _)).symm)
  refine Fintype.linearIndependent_iff.2 fun z q => Fintype.linearIndependent_iff.1 ind z (funext fun ⟨v, p⟩ => ?_)
  obtain ⟨v, rfl⟩ := y.Λ.mkQ_surjective v
  simpa only [Finset.sum_apply, Pi.smul_apply, mapJets_apply, (a _).2.2.2 v p, map_sum, map_smul, Finset.mul_sum, mul_smul_comm, Pi.zero_apply, map_zero, mul_zero]
    using congr(X.triv (ρ.cls (t * σ.N i)) v * X.log.pull ($q v))

end Sections

theorem Setup.controls {c : Col} (S : Setup c) {L : Lat} {ω : Ix → ℝ} (p : ∀ i, 0 < ω i) {χ : Germ Ix Ix Cl} (int : χ.IsInt) {A : GL Ix Cl}
    (log : (S.X.log.map S.e).comp χ = .ofMatrix A.1) (block : ∀ j k, ω j ≠ ω k → A.1 j k = 0) {H} {F : ∀ i, κ i → _} (m : Monomials (point {c}) L.Λ H F) {a}
    {f : ∀ i, κ i → MvPowerSeries Ix S.P.ring}
    (h : ∀ᶠ i in σ.𝒰, (∃ u, IsUnit (f i u)) ∧ ∃ v, ∀ u, (f i u).map S.P.ring.subtype = v * (S.model L).log.pull (F i u a)) :
    Controls (jetRows S.e ω ν fun i u => F i u a) (rowsOf ω ν fun i u => χ.pull ((f i u).map S.toCl)) ∧
      Controls (rowsOf ω ν fun i u => χ.pull ((f i u).map S.toCl)) (jetRows S.e ω ν fun i u => F i u a) := by
  obtain ⟨z, k⟩ : ∃ z : σ → _ × _ × _, ∀ᶠ i in σ.𝒰, ∃ u, F i u a = (z i).1 ∧ f i u = (z i).2.1 ∧ (z i).2.2 * (z i).2.1 = 1 :=
    (skolem (P := fun i (z : _ × _ × _) => ∃ u, F i u a = z.1 ∧ f i u = z.2.1 ∧ z.2.2 * z.2.1 = 1)).1 (h.mono fun i ⟨⟨u, k⟩, _⟩ => ⟨⟨_, _, _⟩, u, rfl, rfl, k.val_inv_mul⟩)
  have mild (φ c) : Mild S.e fun i (_ : Unit) => (φ : _ →* _) (z i).1 := (m.mild S.e a φ c).of_mem (k.mono fun i ⟨u, e, _⟩ _ l _ => e ▸ l u)
  have e : ∀ᶠ i in σ.𝒰, (z i).1 * (z i).1⁻¹ = 1 ∧ ∀ u,
      χ.pull ((z i).2.1.map S.toCl) * (Germ.ofMatrix A.1).pull (((z i).1⁻¹ * F i u a).map S.e) = χ.pull ((f i u).map S.toCl) := by
    filter_upwards [h, k] with i ⟨_, v, r⟩ ⟨j, x, y, o⟩
    have : (z i).1 * (z i).1⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ fun q => by
      simpa [← y, r, x, q] using congr(constantCoeff ($(o).map S.P.ring.subtype))
    refine ⟨this, fun u => ?_⟩
    rw [← log, Germ.comp_pull, ← Germ.map_pull, ← map_mul, ← y, Setup.toCl, ← map_map, ← map_map, r, r, ← map_mul, S.log_eq L, mul_assoc, ← map_mul, x,
      ← mul_assoc, this, one_mul]
  have l (g : MvPowerSeries Ix S.P.ring) : GaussLe 1 1 (χ.pull (g.map S.toCl)) := int.gaussLe_pull le_rfl fun d => by rw [one_pow, mul_one]; exact S.P.v_le (coeff d g)
  have inv (j k) (n : ω j ≠ ω k) : A⁻¹.1 j k = 0 := by
    have : Commute A.1 (.diagonal fun i => if ω i = ω k then 1 else 0) := Matrix.ext fun x y => by by_cases e : ω x = ω y <;> simp [e, block]
    simpa [n, -Matrix.coe_units_inv] using congr($this.units_inv_left.eq j k)
  let M (i u) := ((z i).1⁻¹ * F i u a).map S.e
  exact ⟨((leads_self₂ S.e ω ν _).mul p (mild ⟨⟨Inv.inv, inv_one⟩, by simp [mul_comm]⟩ fun _ => .inv)).controls.trans <|
      (controls_linear (g := M) p block (.of_forall fun _ _ => rfl)).trans (controls_mul p (fun _ => l _) (e.mono fun _ => And.right)),
    (controls_mul p (fun i => l (z i).2.2) (g' := fun i u => (Germ.ofMatrix A.1).pull (M i u)) (by
      filter_upwards [e, k] with i e ⟨_, _, _, o⟩ u; rw [← e.2, ← mul_assoc, ← map_mul, ← map_mul, o, map_one, map_one, one_mul])).trans <|
    (controls_linear (g' := M) p inv (.of_forall fun _ _ => by rw [← Germ.comp_pull, Germ.ofMatrix_comp]; simp)).trans
      (((leads_self₂ S.e ω ν fun i u => (z i).1⁻¹ * F i u a).mul p (mild (.id _) fun _ => id)).congr (e.mono fun i e _ u => by simp [← mul_assoc, e.1])).controls⟩

namespace Member
variable {c : Col} (S : Setup c) (x : Member c α) {y : Polarised (point {c})} {w t : ℝ}

variable [Fintype α]

theorem eventually_span {T : Set _} (fin : T.Finite) (h : ∀ f ∈ T, ∃ H, (point {c}).Ample x.Λ H ∧ f ∈ (S.model x.toLat).Θ H) :
    ∀ᶠ 𝕜 : Coef in atTop, ∀ᶠ t in atTop, ∀ {I : Type} (f : I → _), Submodule.span _ (.range f) = (S.model x.toLat).Θ (x.ray.cls t) →
      (∀ u, f u ∈ Submonoid.closure T) → Submodule.span 𝕜.int ((x.series S).set 0 t) = .span _ (.range fun u a => (f u (x.sites S 0 a)).map S.toCl) := by
  filter_upwards [eventually_ge_atTop (x.series S).field, eventually_descends (α := α) S, fin.eventually_all.2 fun f m =>
    let ⟨_, a, n⟩ := h f m; eventually_up S (f := restrict (x.sites S 0) f) fun _ => (S.model x.toLat).overNumberField a n _] with 𝕜 l d k
  filter_upwards [x.defined S 0] with t df I f s m
  choose g e using fun u => (Submonoid.closure_le (S := (up (O := 𝕜.int) Whole).range.toSubmonoid.comap ((mapJets S.toInt).comp (restrict (x.sites S 0)).toRingHom))).2 k (m u)
  have : mapSys (algebraMap 𝕜.int Whole) (.span _ (.range g)) = x.Θ S 0 t := by
    rw [Θ, sec, Scheme.map_Θ, ← s, mapSys_span, mapSys_span, Submodule.map_span]; simp only [← Set.range_comp]; congr 2; exact funext e
  refine ((congrArg _ (by simp [series])).trans (span_jets l df d)).trans ?_
  rw [← this, d.down_mapSys, Submodule.map_span, ← Set.range_comp]; congr 2; exact funext fun u => congr(mapJets Whole.subtype $(e u))

variable {K : Lin} [Tensor K] [RankTwoForms.ValuedField K] [SteinbergRankThree.AdicField σ K] [Nonempty α] [DecidableEq α]

theorem computes (e : y.Λ = x.Λ) (o : 0 < t) (w0 : 0 < w) (pol : w • y.pol = t • x.ray.pol) (frame : y.frame = 1) {s : α → D}
    (site : ∀ a, x.Λ.mkQ (s a) = (toTame x.Λ ℓ (x.site a)).1) {χ : Germ Ix Ix Cl} (int : χ.IsInt) {A : GL Ix Cl} (log : (S.X.log.map S.e).comp χ = .ofMatrix A.1)
    (block : ∀ j k, y.weight j ≠ y.weight k → A.1 j k = 0) {p : Fibre σ (Option α)} {ν : α → ℝ}
    (h : (x.series S).IsPlain p χ y.weight ν t (t ^ card Ix * x.vol)) : p.Computes ((y.adic K S.e w).comap fun a => (s a, ν a)) := by
  have := h.free
  obtain ⟨b, f, T, fin, m, k⟩ := exists_monomials (σ := σ) (S.model x.toLat) x.ray e o pol
  obtain ⟨R, full⟩ := (b.sized w0).exists_full K
  obtain ⟨𝕜, gen, sp⟩ := (h.gen.and (x.eventually_span S fin m)).exists
  let G (a i u) := χ.pull ((f i u (x.sites S 0 a)).map S.toCl)
  obtain ⟨q, z⟩ : ∃ q : ∀ i, p.Row i → α × (Ix →₀ ℕ), ∀ᶠ i in σ.𝒰, (∀ v, v ∈ Set.range (q i) ↔ weight y.weight v.2 < ν v.1 * σ.N i) ∧ ∀ o,
      𝕜.columns (p.gen o i) = 𝕜.columns (.of fun j u => if ∀ a ∈ o, a = (q i j).1 then coeff (q i j).2 (G (q i j).1 i u) else 0) := by
    refine skolem (P := fun i (q : p.Row i → α × (Ix →₀ ℕ)) => (∀ v, v ∈ Set.range q ↔ weight y.weight v.2 < ν v.1 * σ.N i) ∧ ∀ o,
      𝕜.columns (p.gen o i) = 𝕜.columns (.of fun j u => if ∀ a ∈ o, a = (q j).1 then coeff (q j).2 (G (q j).1 i u) else 0)) |>.1 ?_
    filter_upwards [gen, k, (σ.tendsto_cast.const_mul_atTop o).eventually sp] with i ⟨e, g⟩ k sp
    refine ⟨fun j => ((e j).1, (e j).2), fun v => ⟨by rintro ⟨j, rfl⟩; exact (e j).2.2, fun l => ⟨e.symm ⟨v.1, v.2, l⟩, by dsimp only; rw [e.apply_symm_apply]⟩⟩,
      fun o => (g o).trans ?_⟩
    let Φ : (α → MvPowerSeries Ix Cl) →ₗ[Cl] p.Row i → Cl :=
      ⟨⟨fun f j => if ∀ a ∈ o, a = (e j).1 then coeff (e j).2.1 (χ.pull (f (e j).1)) else 0, fun _ _ => by ext; simp [ite_add_ite]⟩, fun _ _ => by ext; simp⟩
    have := congrArg (Submodule.map (Φ.restrictScalars 𝕜.int)) (sp _ k.1 fun u => (k.2 u).1)
    rw [Submodule.map_span, Submodule.map_span, ← Set.range_comp] at this
    exact .trans (by congr 2; ext; simp [Φ]) (this.trans (by rw [Coef.columns]; congr 2))
  have rows (a : α) : y.rows S.e (y.framed b.sec) (s a, ν a) = jetRows S.e y.weight (ν a) fun i u => b.sec i u (s a) := by
    simp [Polarised.rows, Polarised.framed, Polarised.pull, frame]
  refine .equiv (Fibre.computes_ofRows (𝕜 := 𝕜) full (fun i j => (q i j).1) (B := fun i => .of fun j u => coeff (q i j).2 (G (q i j).1 i u))
    (z.mono fun i z => ⟨by simpa using z.2 none, fun a => (z.2 _).trans (by congr 1; ext; simp [Fibre.mask])⟩) ?_
    (Q := fun a => y.rows S.e (y.framed b.sec) (s a, ν a)) (fun a => ((b.sections S.e).mild _).isRows y.weight_pos _) fun a => ?_)
    ((b.adic_equiv w0 full S.e).comap _)
  · have v := x.vol_pos
    have := Sized.ratio (κ := p.Row) (g := card Ix) (v := t ^ card Ix * x.vol * p.size)
      ⟨by have := p.size_pos; positivity, (h.size.const_mul _).congr fun i => by field_simp⟩ (b.sized w0)
    rwa [e, pol, Torus.vol_smul, ← vol, mul_div_cancel_left₀ _ (by positivity)] at this
  suffices c : Controls (jetRows S.e y.weight (ν a) fun i u => b.sec i u (s a)) (rowsOf y.weight (ν a) (G a)) ∧
      Controls (rowsOf y.weight (ν a) (G a)) (jetRows S.e y.weight (ν a) fun i u => b.sec i u (s a)) by
    rw [rows]
    refine ⟨c.1.trans (.of_rows (z.mono fun i z j => ?_)), .trans (.of_rows (z.mono fun i z d => ?_)) c.2⟩
    · by_cases e : a = (q i j).1
      · exact .inr ⟨(q i j).2, by ext; simp [Fibre.mask, rowsOf, e, (z.1 _).1 ⟨j, rfl⟩]⟩
      · exact .inl (by ext; simp [Fibre.mask, e])
    by_cases l : weight y.weight d < ν a * σ.N i
    · exact .inr (((z.1 (a, d)).2 l).imp fun j e => by ext; simp [Fibre.mask, rowsOf, e, l])
    · exact .inl (by ext; simp [rowsOf, l])
  have tame : x.Λ.mkQ (s a) ∈ tame x.Λ ℓ := site a ▸ Subtype.prop _
  have eq : x.sites S 0 a = ⟨_, tame⟩ := by rw [sites, pow_zero, one_smul]; exact Subtype.ext (site a).symm
  refine S.controls (L := x.toLat) y.weight_pos int log block (e ▸ b.monomials) (f := fun i u => f i u (x.sites S 0 a))
    (k.mono fun i k => ⟨?_, _, fun u => eq ▸ (k.2 u).2 _ tame⟩)
  obtain ⟨g, m, u⟩ := (S.model x.toLat).exists_unit (x.ray.ample (t * σ.N i)) {x.sites S 0 a}
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (k.1.ge m)
  replace u := u _ (Finset.mem_singleton_self _)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_C_mul] at u
  exact (IsLocalRing.exists_of_isUnit_sum u).imp fun _ h => isUnit_of_mul_isUnit_right h.2

end Member
end SteinbergForms.Deform
