import Gln.GaussianModel.MaassForms.Line.Frames.AdmissibleBasis
import Gln.GaussianModel.MaassForms.Line.Frames.StandardTower
import Gln.GaussianModel.MaassForms.TwoLegs.Theta.FrameReduction
import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.Basic

noncomputable section
namespace Maass.Line
open GaussianFoundations GaussianFoundations.Galois Adic Filter Topology Polynomial Matrix Fractions
open GaussianFoundations.Nullstellensatz (SitedUltraproduct supported_of_on)
open Legs (Polys)
variable {ℓ : ℕ} [Fact ℓ.Prime] {τ : Scale} {𝒱 : Ultrafilter ℕ} {E F : Type} [NontriviallyNormedField E] [CharZero E] {Q : Quadratic ℓ E}
  [Field F] [NumberField F] {L Ω k : Lin} [World L] [Tensor Ω] [Tensor k] {f : F →+* E} {z : F}

namespace Poles
variable {r : τ.outer 𝒱 → ℤ} {w : ℝ} {ι : τ.outer 𝒱 → Type} [∀ i, Fintype (ι i)] (P : Poles ℓ r w ι) (e : f z = Q.z) (m : ℕ)
  (fin : ∃ S C, ∀ i, (P.order (m, i)).support ⊆ S ∧ (P.order (m, i)).degree ≤ C * τ.N i)
include e fin

omit [∀ i, Fintype (ι i)] in
theorem admissible_jets {j} (q : ∀ i, r (m, i) = j) (D) : ∃ a, Adic.Admissible a ∧ ∀ i : τ, (a i).map f = P.jets Q D (m, i) := by
  obtain ⟨S, C, h⟩ := fin
  obtain ⟨B, b⟩ := exists_orders_le D
  refine Quadratic.Built.admissible (S := S ∪ (finite_sites (hasCompactSupport_div D) j 0).toFinset) e (3 * (C + B)) fun i p u => ?_
  have l : (P.coord _ u).2 < P.order (m, i) (P.coord _ u).1 := P.mem_range.1 ⟨u, rfl⟩
  obtain ⟨x, y⟩ := of_orders_ne_zero (Nat.ne_zero_of_lt p.2)
  have : p.1.2 < B * τ.N i := p.2.trans_le (by simpa using b _ _ 1 _)
  exact (Q.built_series l (Finset.mem_union_left _ ((h i).1 (by simp; omega))) (Finset.mem_union_right _ (by
    simpa using ⟨q i ▸ x, subset_tsupport _ y.ne'⟩)) p.1.2).mono (by linarith [(h i).2]) |> (PowerSeries.coeff_mk ..).subst

theorem exists_polys [∀ i, DecidableEq (ι i)] (𝓜 : Matrices τ F Adic.Admissible L) (R : Chart fun i : τ => ι (m, i)) {W : ℝ} (p : 0 < W)
    (t : Tendsto (fun i => (Fintype.card (ι (m, i)) / τ.N i : ℝ)) τ.𝒰 (𝓝 W)) (n : 𝓜.act (R.kernel fun _ => 1) ≠ 0) :
    ∃ T : Polys 𝓜, T.sites = R.sites ∧ T.width = W ∧ (𝓜.act (R.kernel fun _ => 1)).range ≤ T.K 0 ∧ ∀ (d : F →₀ ℝ) a, Adic.Admissible a →
      (∀ i x, (∀ b, (X - C (Q.pos b)) ^ ⌊d (b 0 - z * b 1) * τ.N i⌋₊ ∣ P.numerator Q (m, i) x) → (a i).map f *ᵥ x = 0) → T.K d ≤ (𝓜.act (R.kernel a)).ker := by
  obtain ⟨S, B, h⟩ := fin
  have sub (i) := (h i).1.trans (S.subset_insert 0)
  have (n : (Fin 2 → ℚ) →₀ ℕ) : ∃ g : F[X], g.map f = Q.zeros n := ⟨n.prod fun a j => (X - C (a 0 - z * a 1)) ^ j, by
    simp [Quadratic.zeros, Finsupp.prod, Polynomial.map_prod, Q.pos_apply, e]⟩
  choose g hg using fun (i : τ) (u : ι (m, i)) => this (P.order (m, i) - .single (P.coord _ u).1 ((P.coord _ u).2 + 1))
  have sum (i) (x : ι (m, i) → F) : (∑ u, x u • g i u).map f = P.numerator Q (m, i) fun u => f (x u) := by
    simp [Polynomial.map_sum, hg, numerator, Fintype.linearCombination_apply]
  refine ⟨⟨_, R, g, W, p, t, fun i u => ?_, ?_, ?_, by convert n⟩, rfl, rfl, le_iSup₂_of_le _ Adic.Admissible.one (le_iSup_of_le (by simp) le_rfl),
    fun d a ha q => iSup₂_le fun b hb => iSup_le fun dvd => ?_⟩
  · rw [← natDegree_map f, hg, natDegree_lt_iff_degree_lt (by simp), P.card_eq]
    simpa [numerator] using P.degree_numerator Q (m, i) (Pi.single u 1)
  · obtain ⟨b, x, y⟩ := Quadratic.Built.admissible (S := insert 0 S) (a := fun i => .of fun (n : ℕ) u => ((g i u).map f).coeff n) e (6 * B) fun i n u => by
      rw [of_apply, hg]
      exact (Q.built_zeros (Finsupp.support_tsub.trans (sub i)) (by simp) n).mono (by grw [Finsupp.degree_mono tsub_le_self, (h i).2, mul_assoc])
    exact x.congr (.of_forall fun i => Matrix.map_injective f.injective ((y i).trans (by ext; simp)))
  · have (i : τ) (n : ℕ) : ∃ x : ι (m, i) → E, (∀ u, Q.Built (insert 0 S) (9 * B * τ.N i) (x u)) ∧ (n < Fintype.card (ι (m, i)) → P.numerator Q (m, i) x = X ^ n) := by
      rw [P.card_eq]; by_cases l : n < (P.order (m, i)).degree
      · obtain ⟨x, e⟩ := (P.range_numerator Q (m, i)).ge (x := X ^ n) (by simpa [mem_degreeLT])
        exact ⟨x, fun u => (Q.built_of_numer P.mem_range (sub i) (by simp) l.le e u).mono (by linarith [(h i).2]), fun _ => e⟩
      · exact ⟨0, fun _ => .zero, (absurd · l)⟩
    choose x built eq using this
    obtain ⟨b, adm, y⟩ := Quadratic.Built.admissible (a := fun i => .of fun u n => x i n u) e _ fun i u n => built i n u
    refine ⟨b, adm, .of_forall fun i n l => Polynomial.map_injective f f.injective ?_⟩
    rw [sum, Polynomial.map_pow, map_X, ← eq i n l]; exact congrArg _ (funext fun u => congr($(y i) u n))
  · have : 𝓜.act (R.kernel a) * 𝓜.act (R.kernel b) = 0 := by
      rw [← 𝓜.act_mul R ha hb, ← 𝓜.act_zero R]; congr 2; ext i u v
      refine (map_eq_zero f).1 ((f.map_matrix_mul ..).trans (congrFun (q i (fun u => f (b i u v)) fun c => ?_) u))
      rw [← sum]; refine dvd_trans ?_ (Polynomial.map_dvd f (dvd i v (c 0 - z * c 1))); simp [Q.pos_apply, e]
    intro x m
    obtain ⟨y, rfl⟩ : ∃ y, 𝓜.act (R.kernel b) y = x := by simpa using m
    simpa using congr($this y)

end Poles

section
variable (Λ : SitedUltraproduct 𝒱 (fun _ => L) Ω) {hat : Point Ω k} {S : Finset Site} {a : ℕ → L.Map Unit Unit} {b : k.Map Unit Unit}
  (o : ∀ m, (On S).HasMap (a m)) (e : hat (Λ.lim fun m => (a m).graph) = b.graph)
include o e

theorem Fractions.hat_le_ker {Y : ℕ → L.Sub Unit} (s : ∀ m, On S (Y m)) (l : ∀ᶠ m in 𝒱, Y m ≤ (a m).ker) : hat (Λ.lim Y) ≤ b.ker := by
  have q {L : Lin} (f : L.Map Unit Unit) : f.ker = f.graph.comap .inl := by ext; simp [Lin.Map.mem_graph, Pi.zero_def]
  have o := supported_of_on (K := fun _ => L) S.countable_toSet o
  grw [q, ← e, ← hat.comap_le, ← Λ.lim_comap _ o]
  exact hat.mono (Λ.lim_mono (supported_of_on S.countable_toSet s) (Families.comap _ o) (by simpa only [q] using l))

theorem Fractions.range_le_hat {Y : ℕ → L.Sub Unit} (s : ∀ m, On S (Y m)) (l : ∀ᶠ m in 𝒱, (a m).range ≤ Y m) : b.range ≤ hat (Λ.lim Y) := by
  have q {L : Lin} (f : L.Map Unit Unit) : f.range = f.graph.map .snd := by simp [Lin.Map.image, Lin.Sub.relImage]
  have o := supported_of_on (K := fun _ => L) S.countable_toSet o
  grw [q, ← e, hat.map_le, ← Λ.lim_map _ o]
  exact hat.mono (Λ.lim_mono (Families.map _ o) (supported_of_on S.countable_toSet s) (by simpa only [q] using l))
end

theorem Quadratic.bijective_sites (e : f z = Q.z) (two : Module.finrank ℚ F = 2) : Function.Bijective fun a : Fin 2 → ℚ => (a 0 - z * a 1 : F) := by
  let p : (Fin 2 → ℚ) →ₗ[ℚ] F := (AddMonoidHom.mk' (fun a : Fin 2 → ℚ => (a 0 - z * a 1 : F)) fun a b => by simp; ring).toRatLinearMap
  have : Function.Injective p := fun a b h => Q.pos_injective (by simpa [p, e, Q.pos_apply] using congrArg f h)
  exact ⟨this, (p.injective_iff_surjective_of_finrank_eq_finrank (by simp [two])).1 this⟩

variable [IsUltrametricDist E]

theorem IsLine.bridge [Complete k] {𝒜 : Adic (τ.outer 𝒱) E k} {C} (h : IsLine Q 𝒜 (·.1) C) (e : f z = Q.z) (two : Module.finrank ℚ F = 2)
    (Λ : SitedUltraproduct 𝒱 (fun _ => L) Ω) (hat : Point Ω k) {𝓜 : Matrices τ F Adic.Admissible L} (line : Legs.ExactLine 𝓜)
    (act : ∀ {ι : τ.outer 𝒱 → Type} (R : Chart ι) (a : ∀ i, Matrix (ι i) (ι i) F), (∀ m, Adic.Admissible fun i => a (m, i)) → (Bounded fun i => (a i).map f) →
      hat (Λ.lim fun m => (𝓜.act ((R.slice m).kernel fun i => a (m, i))).graph) = (𝒜.op R fun i => (a i).map f).graph) : Legs.Bridge Λ hat 𝓜 z C := by
  intro j S c w p
  have pos := prime_pos (ℓ := ℓ)
  have top : Tendsto (fun m : ℕ => m + j) 𝒱 atTop := tendsto_atTop.2 fun n =>
    (Scale.eventually_outer.1 ((h.level.add j).tendsto.eventually_ge_atTop n)).mono fun _ h => h.exists.choose_spec
  let P := Poles.standard (h.level.add j) (tendsto_floor p.le)
  obtain ⟨R, dis, full⟩ := 𝒜.exists_chart (P.poly (h.level.add j))
    (((P.tendsto_card (h.level.add j).tendsto).eventually_ne p.ne').mono fun i z => by contrapose! z; simp [-card_slots]) c
  have fin (m) : ∃ S C, ∀ i, (P.order (m, i)).support ⊆ S ∧ (P.order (m, i)).degree ≤ C * τ.N i := ⟨centres ℓ 0 (m + j), ℓ ^ (2 * (m + j).toNat) * ⌈w⌉₊, fun i =>
    ⟨fun a => by simp +contextual [P, standardOrder_apply], by
      rw [Poles.standard_order, degree_standardOrder, mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.floor_le_of_le (by push_cast; gcongr; apply Nat.le_ceil))⟩⟩
  have one {Y : ℕ → L.Sub Unit} (s : ∀ m, On R.sites (Y m)) (l : ∀ᶠ m in 𝒱, (𝓜.act ((R.slice m).kernel fun _ => 1)).range ≤ Y m) :
      Tendsto (fun m => rk (Y m)) 𝒱 (𝓝 1) := by
    have := range_le_hat Λ (fun m => 𝓜.on_act (R.slice m) Adic.Admissible.one) (act R (fun _ => 1) (by simp) (by simp)) s l
    rw [funext fun _ => Matrix.map_one f f.map_zero f.map_one, ← 𝒜.top_eq, full, top_le_iff] at this
    convert Λ.tendsto_rk (supported_of_on R.sites.countable_toSet s); simpa using congrArg rk this.symm
  have ne : ∀ᶠ m in 𝒱, 𝓜.act ((R.slice m).kernel fun _ => 1) ≠ 0 := 𝒱.eventually_not.2 fun z => by
    simpa using one (Y := fun _ => ⊥) (fun _ => Class.bot _) (z.mono fun m z x => by rw [z]; simp [eq_comm])
  have polys := ne.mono fun m => P.exists_polys e m (fin m) 𝓜 (R.slice m) (W := ℓ ^ (2 * (m + j).toNat) * w) (by positivity)
    (((tendsto_floor (σ := τ) p.le).const_mul _).congr fun i => by rw [card_slots, degree_standardOrder]; simp [mul_div_assoc])
  have : Nonempty {T : Polys 𝓜 // T.sites = R.sites} := let ⟨_, T, s, _⟩ := polys.exists; ⟨T, s⟩
  simp only [Chart.slice_sites, ← exists_prop (a := Polys.sites _ = _), Subtype.exists'] at polys
  obtain ⟨U, u⟩ := polys.choice
  have on (d m) : On R.sites ((U m).1.K d) := by simpa only [(U m).2] using line.on_K (U m).1 d
  obtain ⟨T, mem, width, sites, ker⟩ := h.frame (j := j) P R (by simp) p fun z => by simpa using congrArg rk (full.symm.trans z)
  have wide : ∀ᶠ m : ℕ in 𝒱, (U m).1.width = (ℓ : ℝ) ^ (2 * (m + j)) * w := by
    filter_upwards [u, top.eventually_ge_atTop 0] with m u l; simp [u.1, ← zpow_natCast, l]
  refine ⟨T, mem, width, sites ▸ dis, (U ·), fun m => ((U m).2.trans sites.symm).le,
    tendsto_const_nhds.congr' (wide.mono fun m e => by simp [e, width, (radius_pos _).ne']), @fun D d hd => ?_⟩
  have bij := Q.bijective_sites e two
  have rank : rk (T.K D) = rk (Λ.lim fun m => (U m).1.K (d m)) := by
    have unit := T.rk_K 0
    rw [ker, 𝒜.ker_eq_top R fun _ _ _ => .of_forall fun _ p => by simpa using p.2] at unit
    rw [T.rk_K, width, show T.unit = 1 / w from eq_div_of_mul_eq p.ne' (by simpa [full, width, p.le] using unit.symm), mass_div]
    refine tendsto_nhds_unique ((((one (on 0) (u.mono fun _ u => u.2.1)).div_const w).mul (((tendsto_sum_sites (continuous_div D) (hasCompactSupport_div D)
      top 0).const_sub w).max tendsto_const_nhds)).congr' (wide.mono fun m e => ?_)) (Λ.tendsto_rk (supported_of_on R.sites.countable_toSet fun m => on _ m))
    have s : ((d m).sum fun _ t => t) = ∑ᶠ a ∈ disc ℓ (m + j), D (addr ℓ a) := by
      rw [Finsupp.sum, ← finsum_eq_sum_of_support_subset _ (by simp), ← finsum_comp _ bij]
      exact finsum_congr fun a => by rw [hd]; split <;> simp [*]
    have q := radius_pos (ℓ := ℓ) (2 * (m + j))
    rw [line.rk_K (d := d m) _ (bij.2.forall.2 fun a => by rw [hd]; split <;> simp), Polys.unit, e, s, sub_div' q.ne', ← zero_div (_ ^ (2 * (m + j))),
      max_div_div_right q.le]
    simp [mul_comm w]; ring
  refine (eq_of_le_of_rk_le ?_ (by simp [rank])).symm
  obtain l | l := le_or_gt w D.mass
  · exact (rk_eq_zero.1 (by simp [← rank, T.rk_K, width, l])).trans_le bot_le
  choose a adm eq using fun m => P.admissible_jets e m (fin m) (j := m + j) (fun _ => rfl) D
  obtain ⟨g, onto⟩ := Filter.skolem.1 ((Density.le (tendsto_degree_orders (h.level.add j).tendsto D) (P.tendsto_degree (h.level.add j).tendsto) l).mono fun i l =>
    let ⟨g⟩ := Function.Embedding.nonempty_of_card_le ((card_slots _).trans_le (l.trans (card_slots _).ge))
    (⟨_, fun s => ⟨_, Function.partialInv_left g.injective s⟩⟩ : ∃ g : Slots (standardOrder ℓ (i.1 + j) ⌊w * τ.N i.2⌋₊) →
      Option (Slots (orders (i.1 + j) (τ.N i.2) D)), ∀ s, ∃ u, g u = some s))
  let b (i) : Matrix _ _ F := .of fun u v => (g i u).elim 0 (a i.1 i.2 · v)
  have rows (i u) : (b i).map f u = fun v => (g i u).elim 0 (P.jets Q D i · v) := by
    rw [← eq i.1 i.2]; ext; cases q : g i u <;> simp [b, q]
  have adm (m) : Adic.Admissible fun i => b (m, i) := (adm m).of_entries (.of_forall fun i u v => by
    simp only [b, of_apply]; cases g (m, i) u; exacts [.inl rfl, .inr ⟨_, _, rfl⟩])
  have bd : Bounded fun i => (b i).map f := (P.bounded_jets Q D).imp fun _ h => h.mono fun i h u v => by
    dsimp only; rw [rows]; cases g i u; exacts [by simp [Real.exp_nonneg], h ..]
  refine (hat_le_ker Λ (fun m => 𝓜.on_act (R.slice m) (adm m)) (act R b adm bd) (fun m => on _ m) (u.mono fun m u => u.2.2 _ _ (adm m) fun i x dvd => ?_)).trans ?_
  · have : P.jets Q D (m, i) *ᵥ x = 0 := (P.jets_eq_zero Q).2 (Q.zeros_dvd_iff.2 fun a => (pow_dvd_pow _ (by rw [hd, orders_apply]; split <;> simp)).trans (dvd a))
    ext u; change (b (m, i)).map f u ⬝ᵥ x = 0
    rw [rows]; cases g (m, i) u; exacts [zero_dotProduct x, congrFun this _]
  · rw [← top_inf_eq (Lin.Map.ker _), ← full, ← 𝒜.ker_kills R bd, ker]
    refine 𝒜.ker_mono R fun x _ n C => ((n C).and onto).mono fun i h s => ?_
    obtain ⟨u, q⟩ := h.2 s
    exact (congrArg (‖· ⬝ᵥ x i‖) ((rows i u).trans (by rw [q]; rfl))).ge.trans (h.1 u)

attribute [local instance] Adic.Completion.tensor Adic.Completion.complete in
theorem exists_bridge [Legs.ExactLines] {𝓦 : Wide τ ℚ L} {Λ : SitedUltraproduct 𝒱 (fun _ => L) Ω} (𝒞 : Adic.Completion 𝓦 Λ E) (Q : Quadratic ℓ E) (𝓜 : Wide τ F L)
    (ext : 𝓜.Extends 𝓦.toMatrices (algebraMap ℚ F)) (two : Module.finrank ℚ F = 2) (root : ∃ z : F, z ^ 2 = Q.tr * z - Q.nm) :
    ∃ z : F, z ^ 2 = Q.tr * z - Q.nm ∧ ∀ C, IsLine Q 𝒞.adic (·.1) C → Legs.Bridge Λ 𝒞.hat 𝓜.toMatrices z C := by
  obtain ⟨y, root⟩ := root
  have : Algebra.IsQuadraticExtension ℚ F := ⟨two⟩
  have both {x : E} (h : x ^ 2 = Q.tr * x - Q.nm) : x = Q.z ∨ Q.tr - x = Q.z := by have := Q.root; grind
  have irr (q : ℚ) : (q : E) ≠ Q.z := fun h => by have := Q.norm_eq q 1; simp [h] at this; grind
  have deg : 2 ≤ (minpoly ℚ y).natDegree := (minpoly.two_le_natDegree_iff (.of_finite ℚ y)).2 fun ⟨q, h⟩ => by
    have : q ^ 2 = Q.tr * q - Q.nm := (algebraMap ℚ F).injective (by simpa [← h] using root)
    exact (both (x := q) (mod_cast this)).elim (irr q) (mod_cast irr (Q.tr - q))
  have : Nonempty (F →+* E) := by
    have monic : (X ^ 2 - C (Q.tr : ℚ) * X + C (Q.nm : ℚ)).Monic := by monicity!
    have min := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (.of_finite ℚ y)) monic (minpoly.dvd ℚ y (by simp [root])) (le_trans (by compute_degree) deg)
    have top := (Field.primitive_element_iff_minpoly_natDegree_eq ℚ y).2 ((minpoly.natDegree_le y).antisymm (two ▸ deg))
    exact ⟨(((IntermediateField.algHomAdjoinIntegralEquiv ℚ (K := E) (.of_finite ℚ y)).symm ⟨Q.z, min ▸ mem_aroots.2 ⟨monic.ne_zero, by simp [Q.root]⟩⟩).comp
      ((IntermediateField.equivOfEq top).trans IntermediateField.topEquiv).symm.toAlgHom).toRingHom⟩
  obtain ⟨f, act⟩ := 𝒞.hat_act 𝓜.toMatrices ext this
  obtain ⟨z, e⟩ : ∃ z, f z = Q.z := (both (x := f y) (by simpa using congrArg f root)).elim (⟨y, ·⟩) fun h => ⟨Q.tr - y, by simpa⟩
  exact ⟨z, f.injective (by simpa [e] using Q.root), fun C h => h.bridge e two Λ _ (Legs.ExactLines.out 𝓜) act⟩

end Maass.Line
