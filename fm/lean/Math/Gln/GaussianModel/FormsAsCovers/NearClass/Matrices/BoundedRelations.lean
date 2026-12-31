import Gln.GaussianModel.FormsAsCovers.NearClass.Matrices.Module
import Gln.GaussianModel.FormsAsCovers.NearClass.Matrices.Hall

noncomputable section
namespace FormsAsCovers.Near.Cells
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Grand Grand.Variety
open GaussianFoundations.TestsBoundedBy (even odd)

variable {K F R F' G : Type} [OpField K] [OpField F] [OpField R] [OpField F'] [Consts K F] [Consts R F'] [AddCommGroup G] {C : Cells K F G} {t v w : G} {η : ℝ}
  {j : K →ₒ R} {φ : F →ₒ F'} {σ : F →+* R} {O : Set Site}

variable (C j φ) in
@[simps] abbrev map : Cells R F' G :=
  { C with
    V v := j (C.V v), p i := j (C.p i), e i := φ (C.e i), lies_V v := j.lies_iff.2 (C.lies_V v), lies_p i := j.lies_iff.2 (C.lies_p i)
    lies_e i := φ.lies_iff.2 (C.lies_e i), idem_V v := by rw [← map_mul, C.idem_V]
    idem_p i := by rw [← map_mul, C.idem_p] }

theorem Swaps.map (e : ∀ a, φ (emb K F a) = emb R F' (j a)) {i m θ} (h : C.Swaps i η m θ v w) : (C.map j φ).Swaps i η (j m) (j θ) v w := by
  obtain ⟨z, l, b⟩ := h.acts
  refine ⟨?_, ⟨j z, by simpa, b.mono fun k ⟨y, b⟩ => ⟨φ y, ?_⟩⟩, ?_⟩
  · simpa only [pairs, map_mul, map_sub, map_one, map_smul, j.rank_map] using (j.rank_map _).trans_le h.deg
  · rw [← φ.rank_map] at b
    simp only [pairs, map_mul, map_sub, map_smul, e] at b ⊢; simpa only [j.rank_map] using b
  · simpa only [pairs, map_mul, map_sub, map_one, map_smul, j.rank_map] using (j.rank_map _).trans_le h.symm

variable [PartialOrder G]

theorem Symmetric.map (h : C.Symmetric) (e : ∀ a, φ (emb K F a) = emb R F' (j a))
    (faithful : ∀ {z : R} {c : ℝ}, 0 ≤ c → (∀ᶠ i in C.thin, ‖φ (C.e i) * emb R F' z‖ ≤ c * ‖C.p i‖) → ‖z‖ ≤ c) : (C.map j φ).Symmetric where
  target i := by simpa [e] using congrArg φ (h.target i)
  pos := by simpa using h.pos
  nonneg n := h.nonneg fun z => n (by simp [z])
  narrow n p := by simpa [map_eq_zero_iff j j.injective] using h.narrow (fun z => n (by simp [z])) p
  faithful p k := faithful p (by simpa using k)
  sample {t _} n p := (h.sample (t := t) (fun z => n (by simp [z])) p).mono fun i ⟨c, l⟩ => ⟨j c, by simpa only [← map_mul, ← e, OpHom.rank_map] using l⟩
  swaps D _ l p := (h.swaps D l p).mono fun i ⟨m, θ, a, b⟩ => ⟨j m, j θ, by simpa using congrArg j a, fun q k => (b q k).map e⟩

theorem Symmetric.generates [Serves K F] (h : C.Symmetric) (rich : C.ShareGeRelativeRank) (n : C.V t ≠ 0) (p : 0 < η) : ∀ᶠ i in C.thin, ∀ ⦃v m θ⦄, C.Swaps i η m θ v t →
    C.Swaps i η m θ t v → ∀ ⦃Q X : K⦄ ⦃ρ⦄, Lies (C.S ∪ C.g '' C.S)ᶜ Q → Q ⫫ m → 0 < ρ → ‖Q‖ ≤ ρ → Lies C.Sᶜ X → Q * X = X → C.g • C.V v * X = X →
      ∃ y, Lies C.Sᶜ y ∧ ‖y‖ ≤ ‖C.p i‖ * ρ / (η * ‖C.V t‖) ∧ ‖C.p i‖ * ‖X‖ ≤ ‖m * C.pairs v t * X * y‖ + 16 * η * (‖C.p i‖ * ρ) := by
  have t0 := norm_pos_iff.2 n
  filter_upwards [rich t _ (mul_pos p t0), h.pos] with i rich μ0 v m θ s s' Q X ρ oQ ⟨Y', oY', om⟩ ρ0 nQ oX eQ eV
  obtain ⟨Y, sY, cY, oY⟩ := (oQ.inter oY').exists_countable
  obtain ⟨Z, sZ, cZ, oZ⟩ := oX.exists_countable
  simp only [Set.subset_inter_iff, Set.subset_compl_iff_disjoint_right, Set.disjoint_union_right] at sY sZ
  have cW := (cZ.union cY).union (C.countable.image C.g)
  have dW := (sZ.union_left sY.1.1).union_left C.disjoint.symm
  obtain ⟨y, z, oy, oz, ny, l⟩ := hall cW C.countable dW (m * C.pairs v t * X) (r := ‖C.p i‖ * ρ / (η * ‖C.V t‖)) (ε := η * (‖C.p i‖ * ρ)) (by positivity) (by positivity)
  refine ⟨y, oy, ny, ?_⟩
  have : 0 < η * (‖C.p i‖ * ρ) := by positivity
  obtain big | small := le_total (η * ‖C.V t‖) (1 - ‖z‖)
  · grw [← big, div_mul_cancel₀ _ (by positivity)] at l
    linarith [mul_le_mul_of_nonneg_left ((eQ ▸ rank_mul_le_left Q X).trans nQ) μ0.le, norm_nonneg (m * C.pairs v t * X * z)]
  have off {A : Type} [OpField A] {a : A} (o : Lies C.S a) := o.mono dW.subset_compl_left
  obtain ⟨c, oc, gen⟩ : ∃ c, Lies (Z ∪ Y ∪ C.g '' C.S)ᶜ c ∧ (1 - 3 * η) * ‖C.p i‖ ≤ ‖C.e i * emb K F (C.V t * (z * (c * C.p i)))‖ := by
    obtain ⟨c, k⟩ := exists_general (C.e i * emb K F (C.V t * z)) (C.p i) ((rank_mul_le_left ..).trans (h.rank_le i)) (mul_pos p μ0)
    obtain ⟨g, f, o⟩ := (lies_prod.2 ⟨on_mul (off (C.lies_e i)) (on_emb (on_mul (off (C.lies_V t)) oz)), off (C.lies_p i)⟩).exists_copy cW (Nominal.lies c)
    simp only [Prod.smul_mk, Prod.mk.injEq] at f
    rw [← Laurent.rank_smul g (_ * emb K F (c * _)), smul_mul', f.1, ← map_smul, smul_mul', f.2, mul_assoc, ← map_mul, mul_assoc] at k
    refine ⟨_, o, le_of_mul_le_mul_left ?_ t0⟩
    nlinarith [rich z, rank_sylvester (C.V t) z, mul_le_mul_of_nonneg_left k t0.le]
  have ob := on_mul oz (on_mul oc (off (C.lies_p i)))
  have ob' := on_mul (off (C.lies_V t)) ob
  have sc : C.Sample i (3 * η) t (C.g • (C.V t * (z * (c * C.p i)))) :=
    ⟨(ob'.image _).mono (by rintro _ ⟨a, k, rfl⟩ m; exact k (.inr ⟨_, m, C.smul_smul a⟩)), by rw [← smul_mul', ← mul_assoc, C.idem_V],
      by simp only [← smul_mul', mul_assoc, C.idem_p], by rwa [map_smul, ← smul_mul', Laurent.rank_smul]⟩
  have pV : C.pairs v t * C.V t = C.pairs v t := by rw [pairs, mul_assoc, C.idem_V]
  obtain ⟨a, inj⟩ := h.injective (s'.mono (by linarith)) sc
  rw [← Laurent.rank_smul C.g, ← sc.pairs] at inj
  simp only [smul_sub, smul_mul', smul_pairs, smul_smul] at inj
  rw [← mul_assoc (C.pairs v t), pV] at inj
  have drop := rank_mul_le_left (m * C.pairs v t * X * z) (c * C.p i)
  rw [mul_assoc _ z, mul_assoc _ X, ← (ob.apart oZ (disjoint_compl_left.mono_right (by grind))).commute, ← mul_assoc] at drop
  generalize z * (c * C.p i) = b at ob inj drop
  have near : ‖C.p i * C.g • C.V v - C.g • a * θ * (m * C.pairs v t * b)‖ ≤ 13 * η * ‖C.p i‖ := by
    rw [norm_sub_rev]
    exact le_trans (le_of_eq (congrArg _ (by simp only [mul_sub, sub_mul, mul_assoc]; abel)))
      ((norm_add_le_of_le inj ((rank_mul_le_mid (C.g • a) _ b).trans s.symm)).trans (by linarith))
  have oV := ((C.lies_V v).image C.g).mono sY.1.2.subset_compl_left
  have o₁ := on_mul ((C.lies_p i).mono sY.1.1.subset_compl_left) oV
  have o₂ : Lies Yᶜ (m * C.pairs v t * b) :=
    on_mul (on_mul (om.mono (Set.compl_subset_compl.2 sY.2)) (on_mul oV ((C.lies_V t).mono sY.1.1.subset_compl_left))) (ob.mono (by grind))
  obtain ⟨g, f, o⟩ := (lies_prod.2 ⟨o₁, o₂⟩).exists_copy cY (Nominal.lies (C.g • a * θ))
  simp only [Prod.smul_mk, Prod.mk.injEq] at f
  rw [← Laurent.rank_smul g, smul_sub, f.1, smul_mul', f.2] at near
  have k := (rank_mul_le_left _ X).trans_eq ((on_sub o₁ (on_mul o o₂)).apart oY disjoint_compl_left).rank_mul
  grw [near, nQ, mul_assoc _ Q, eQ, sub_mul, ← norm_sub_norm_le, mul_assoc (C.p i), eV, mul_assoc (g • _), rank_mul_le_right (g • _), drop,
    ((C.lies_p i).apart oX disjoint_compl_right).rank_mul] at k
  linarith [mul_nonneg ((norm_nonneg _).trans ny) (sub_nonneg.2 (rank_le_one z))]

variable (C j) in
def Extends : Prop := ∃ (F' : Type) (_ : OpField F') (_ : Consts R F') (_ : Serves R F') (φ : F →ₒ F'),
  (∀ a, φ (emb K F a) = emb R F' (j a)) ∧ (C.map j φ).Symmetric ∧ (C.map j φ).ShareGeRelativeRank

theorem Extends.generates (h : C.Extends j) (A : IsAmbient j σ O) (n : C.V t ≠ 0) (p : 0 < η) : ∀ᶠ i in C.thin, ∀ ⦃v m θ⦄, C.Swaps i η m θ v t →
    C.Swaps i η m θ t v → ∀ ⦃Q X : R⦄ ⦃ρ⦄, Lies (Set.range odd) Q → 0 < ρ → ‖Q‖ ≤ ρ → Lies (even '' C.S)ᶜ X → Q * X = X → cst σ (C.g • C.V v) * X = X →
      ∃ y, Lies (even '' C.S)ᶜ y ∧ ‖y‖ ≤ ‖C.p i‖ * ρ / (η * ‖C.V t‖) ∧ ‖C.p i‖ * ‖X‖ ≤ ‖cst σ (m * C.pairs v t) * (X * y)‖ + 16 * η * (‖C.p i‖ * ρ) := by
  obtain ⟨F', _, _, _, φ, e, h, rich⟩ := h
  filter_upwards [h.generates (t := t) rich (by simpa [map_eq_zero_iff j j.injective]) p] with i gen v m θ s s' Q X ρ oQ ρ0 nQ oX eQ eV
  obtain ⟨T, cT, om⟩ := exists_lies m
  obtain ⟨g, eg, move⟩ : ∃ g : 𝔖, (∀ t ∈ C.S ∪ C.g '' C.S ∪ T, g t = even t) ∧ ∀ a : R, Lies (C.S ∪ C.g '' C.S ∪ T) a → ev a = g • a := by
    obtain ⟨g, e⟩ := Site.exists_extend ((C.countable.union (C.countable.image C.g)).union cT) even.injective.injOn
    exact ⟨g, e, fun a l => move_eq even l e⟩
  have c {a : K} (o : Lies (C.S ∪ C.g '' C.S ∪ T) a) : cst σ a = g • j a := (A.const a).trans (move _ (j.lies_iff.2 o))
  have back {U} (l : U ⊆ C.S ∪ C.g '' C.S ∪ T) {a : R} (o : Lies (even '' U)ᶜ a) : Lies Uᶜ (g⁻¹ • a) :=
    (o.image _).mono (by rintro _ ⟨a, k, rfl⟩ m; exact k ⟨_, m, (eg _ (l m)).symm.trans (by simp)⟩)
  have oV : Lies (C.S ∪ C.g '' C.S ∪ T) (C.g • C.V v) := ((C.lies_V v).image _).mono (by grind)
  obtain ⟨y, o, ny, l⟩ := gen (s.map e) (s'.map e) (back (U := C.S ∪ C.g '' C.S) (by grind) (oQ.mono odd_off))
    ((back (U := T) (by grind) (oQ.mono odd_off)).apart (j.lies_iff.2 om) disjoint_compl_left) ρ0 (by simpa) (back (U := C.S) (by grind) oX) (by rw [← smul_mul', eQ])
    (by rw [c oV] at eV; simpa using congr(g⁻¹ • $eV))
  refine ⟨g • y, (o.image g).mono ?_, by simpa using ny, ?_⟩
  · rintro _ ⟨a, k, rfl⟩ ⟨b, m, f⟩; exact k (g.injective ((eg b (by grind)).trans f) ▸ m)
  rw [c (a := m * C.pairs v t) (on_mul (om.mono (by grind)) (on_mul oV ((C.lies_V t).mono (by grind)))), ← Laurent.rank_smul g⁻¹ (_ * _)]
  simpa [pairs, mul_assoc] using l

end FormsAsCovers.Near.Cells
