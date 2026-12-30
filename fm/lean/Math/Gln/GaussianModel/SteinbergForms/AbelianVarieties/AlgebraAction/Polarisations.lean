import Gln.GaussianModel.SteinbergForms.AbelianVarieties.AlgebraAction.ActionUpToIsogeny
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.AlgebraAction.PositiveFunctional

noncomputable section
namespace SteinbergForms.Abelian.Generator
open Module Function Scheme Scheme.Hom NumberField
open scoped ComplexOrder
set_option linter.unusedSectionVars false

variable [Datum] {P : QPlace} {c : Col} {h : P.Over c} {X : Model (point {c}) order P} (G : Generator h X) {H H' : Matrix Ix Ix ℂ}

structure Form where
  Q : Matrix Ix Ix ℂ →+ G.ring → ℝ
  inner {H : Matrix Ix Ix ℂ} : (point {c}).Ample order H → ∃ B : Inner G.ring, ∀ x, B.form x x = Q H x
  pull {α : G.ring} {H H' : Matrix Ix Ix ℂ} {k φ} : (point {c}).Rational H' → (point {c}).Rational H →
    (∀ a, quad {c} H (realMat a) = quad {c} H' (realMat (α.1 a))) → 0 < k →
    Times h X φ k α → (∀ d : X.fibre.State, (d.push φ).cls H' = k ^ 2 * d.cls H) → ∀ x, Q H' (α * x) = Q H x

def pointForm (a : Alg D Scal) : G.Form where
  Q := .mk' (fun H x => quad {c} H (realMat (x.1 a))) fun _ _ => by ext; simp [quad, herm, Matrix.add_mulVec]
  inner {H} p :=
    let f : G.ring →+ Ix → ℂ := .mk' (fun x => coords {c} (realMat (x.1 a))) fun x y => by rw [← map_add, ← map_add]; rfl
    ⟨⟨.mk' (fun x => .mk' (fun y => (herm H (f x) (f y)).re) (by simp)) fun _ _ => by ext; simp, fun _ _ => re_herm_comm p.1.1 .., fun _ => re_herm_nonneg p.1 _⟩,
      fun _ => rfl⟩
  pull _ _ e _ _ _ _ := (e _).symm

theorem exists_stateForm (d : X.fibre.State) : ∃ f : G.Form, ∀ {α : G.ring} {k φ H}, Times h X φ k α → (point {c}).Rational H → (d.push φ).cls H = k ^ 2 * f.Q H α := by
  choose k z φ t using G.exists_hom
  obtain ⟨Q, e⟩ : ∃ Q : Matrix Ix Ix ℂ →+ G.ring → ℝ, ∀ {α : G.ring} {k φ H}, Times h X φ k α → (point {c}).Rational H → (d.push φ).cls H = k ^ 2 * Q H α :=
    ⟨.mk' (fun H α => (d.push (φ α)).cls H / k α ^ 2) fun _ _ => by ext; simp [add_div], fun {α l ψ H} s r => by
      rw [AddMonoidHom.mk'_apply, ← mul_div_assoc, ← d.push_nsmul _ _ r, ext_tame (φ := l • φ α) (φ' := k α • ψ) fun a => by
        rw [← h.omits.point_of, (t α).nsmul, s.nsmul, mul_comm], d.push_nsmul _ _ r, mul_div_cancel_left₀ _ (by positivity [z α])]⟩
  refine ⟨⟨Q, fun {H} a => ?_, fun r r' _ w s l x => ?_⟩, e⟩
  · have q {α : G.ring} {k φ} (t : Times h X φ k α) := (d.pair_self a φ).trans ((d.sys_eq φ a).trans (e t a.rational))
    have par (x y) : Q H (x + y) + Q H (x - y) = 2 * Q H x + 2 * Q H y := by
      have u := (t x).nsmul (k y)
      have v := mul_comm (k y) _ ▸ (t y).nsmul (k x)
      have p := q (α := x + y) (u.add v)
      have m := q (α := x + -y) (u.add v.neg)
      simp only [map_add, map_neg, AddMonoidHom.add_apply, AddMonoidHom.neg_apply, q u, q v] at p m
      rw [sub_eq_add_neg]; exact mul_left_cancel₀ (a := ((k x * k y : ℕ) : ℝ) ^ 2) (by positivity [z x, z y]) (by linarith)
    obtain ⟨B, c, s⟩ := exists_bilinear (fun x y => (par x y).le) fun x => by have := par x x; have := par 0 0; simp only [sub_self, add_zero] at *; linarith
    exact ⟨⟨B, c, fun x => s x ▸ nonneg_of_mul_nonneg_right ((d.pair_nonneg a _).trans_eq (q (t x))) (by positivity [z x])⟩, s⟩
  · have := e (α := _ * x) (s.comp (t x)) r
    rw [d.push_comp, l, e (t x) r', ← mul_assoc, Nat.cast_mul, mul_pow] at this
    exact (mul_left_cancel₀ (by positivity [z x]) this).symm

variable {G} (amp : (point {c}).Ample order H) (col : Columns H)

theorem Form.pull_linear (f : G.Form) {α : G.ring} {u : (point {c}).Hom (point {c})} (e : ∀ a, α.1 (Alg.of _ a) = Alg.of _ (u.map a)) (r : (point {c}).Rational H) (x) :
    f.Q H (α * x) = f.Q (u.cls H) x := by
  obtain ⟨k, z, φ, t⟩ := exists_times (h := h) (X := X) u (G.continuous α) e
  have q (H) : Continuous fun a : Alg D Scal => quad {c} H (realMat a) := by
    have : Continuous (coords {c}) := (coords {c}).toContinuousLinearEquiv.continuous
    unfold quad herm; fun_prop
  exact f.pull r (r.pull u.emb_map) (fun a => (Alg.denseRange_of ⟨_, lam_mem 0⟩).induction_on a (isClosed_eq (q _) ((q _).comp (G.continuous α))) fun a => by
    simp only [e, realMat_of_eq, quad, ← emb_point, u.emb_map, Torus.Hom.cls, herm_conj_mul]) z t
    (Is.nsmul_cls (fun a => by rw [← h.omits.point_of, t, e, Omits.point_of, map_nsmul]) r) x

def Form.B (f : G.Form) : Inner G.ring := (f.inner amp).choose

theorem Form.Q_eq (f : G.Form) (x) : f.Q H x = (f.B amp).form x x := ((f.inner amp).choose_spec x).symm

theorem Form.polar (f : G.Form) {α : G.ring} {e} (m : e ∈ commutingEndomorphisms) (t : ∀ a, α.1 (Alg.of _ a) = Alg.of _ (e a))
    (k : ∀ a b, (point {c}).form H (e a) b + (point {c}).form H a (e b) = (point {c}).form H' a b) (x) : f.Q H' x = (f.B amp).form x ((α + α) * x) := by
  obtain ⟨u, rfl⟩ := exists_linear {c} m
  rw [(point {c}).ext_form (H := H') (G := ((Torus.Hom.id _).add u).cls H - H - u.cls H) fun a b => by simp [Torus.Hom.form_cls, ← k]; ring]
  simp only [map_sub, Pi.sub_apply, ← f.pull_linear t amp.rational, f.Q_eq amp,
    ← f.pull_linear (α := 1 + α) (u := (Torus.Hom.id _).add u) (fun a => (congrArg (Alg.of Scal a + ·) (t a)).trans (map_add (Alg.of Scal) ..).symm) amp.rational]
  simp only [add_mul, one_mul, map_add, AddMonoidHom.add_apply, Inner.comm _ (α * x) x]; ring

include col

variable (G) in
theorem exists_operator (k : Columns H') (r : (point {c}).Rational H') : ∃ S : G.ring, ∀ (f : G.Form) x, f.Q H' x = (f.B amp).form x (S * x) := by
  obtain ⟨e, m, k⟩ := col.exists_linear amp.rational amp.1 k r
  obtain ⟨α, t⟩ := G.exists_extension m
  exact ⟨_, fun f => f.polar amp m t fun a b => by simp [← k]; ring⟩

set_option maxHeartbeats 800000 in
theorem exists_adjoint (α : G.ring) : ∃ α', ∀ (f : G.Form) x y, (f.B amp).form (α * x) y = (f.B amp).form x (α' * y) := by
  let E : Subring G.ring := {
    carrier := {α | ∃ α', ∀ (f : G.Form) x y, (f.B amp).form (α * x) y = (f.B amp).form x (α' * y)}, one_mem' := ⟨1, by simp⟩, zero_mem' := ⟨0, by simp⟩
    add_mem' := fun ⟨α, a⟩ ⟨β, b⟩ => ⟨α + β, fun f x y => by simp only [add_mul, map_add, AddMonoidHom.add_apply, a, b]⟩
    neg_mem' := fun ⟨α, a⟩ => ⟨-α, fun f x y => by simp only [neg_mul, map_neg, AddMonoidHom.neg_apply, a]⟩
    mul_mem' := fun ⟨α, a⟩ ⟨β, b⟩ => ⟨β * α, fun f x y => by simp only [mul_assoc, a, b]⟩ }
  have skew {z} (s : Skew {c} H z) : ∃ α ∈ E, ∀ a, α.1 (Alg.of _ a) = Alg.of _ (z a) := (G.exists_extension s.1).imp fun α t => ⟨⟨-α, fun f x y => by
    have k := f.polar amp (H' := 0) s.1 t (by simp [s.2])
    simp only [map_zero, Pi.zero_apply, add_mul, map_add] at k
    have := k (x + y)
    simp only [mul_add, map_add, AddMonoidHom.add_apply] at this
    rw [neg_mul, map_neg, Inner.comm]; linarith [k x, k y]⟩, t⟩
  have lin {e} (m : e ∈ commutingEndomorphisms) {ε : G.ring} (t : ∀ a, ε.1 (Alg.of _ a) = Alg.of _ (e a)) : ε ∈ E := by
    obtain ⟨_, _, _, u, v, w, rfl⟩ := col.exists_skew amp.rational amp.1 m
    obtain ⟨α, a, u⟩ := skew u; obtain ⟨β, b, v⟩ := skew v; obtain ⟨γ, g, w⟩ := skew w
    convert add_mem a (mul_mem b g)
    refine Subtype.ext (DFunLike.coe_injective ((Alg.denseRange_of ⟨_, lam_mem 0⟩).equalizer (G.continuous _) (G.continuous _) (funext fun y => ?_)))
    show ε.1 _ = α.1 _ + β.1 (γ.1 _)
    simp [t, u, v, w]
  obtain ⟨β, m, e⟩ := G.ring_le (E := E.map G.ring.subtype)
    (fun d x => ⟨⟨_, G.two_mem ..⟩, lin (mul_mem (act_mem (s := ∅) x) (mulLeft_mem d)) (by simp), rfl⟩) (by
    obtain ⟨K, k, r, p, e⟩ := G.real H col amp.rational
    obtain ⟨S, m, k⟩ := col.exists_linear amp.rational amp.1 k r
    obtain ⟨α, t⟩ := G.exists_extension m
    obtain ⟨α', adj⟩ := lin m t
    let u : G.ring := ⟨_, G.two_mem Cyclic.gen G.pres.j⟩
    obtain ⟨v, inv⟩ : ∃ v, u * v = 1 := ⟨⟨_, G.two_mem Cyclic.gen⁻¹ G.pres.j⁻¹⟩, Subtype.ext ((G.two_mul ..).trans (by
      rw [mul_inv_cancel₀ gen_ne_zero, (G.pres.isUnit Hasse.generates_inv (div_ne_zero G.root_ne_zero Cyclic.param_ne_zero)).inv_mul_cancel]; exact G.two_one))⟩
    refine ⟨u, ⟨(α + α') * v, fun f x y => ?_⟩, rfl⟩
    have s (x) := ((f.Q_eq amp _).symm.trans (f.pull (α := u) (φ := G.hom) amp.rational r (by simp [u, e]) one_pos (fun a => (G.realises a).trans (one_smul ..).symm)
      (by simpa using! p) x)).trans (f.polar amp m t (fun a b => by simp [← k]; ring) x)
    have := s (x + v * y)
    simp only [mul_add, add_mul, map_add, AddMonoidHom.add_apply, s] at this
    rw [← mul_assoc u, inv, one_mul, Inner.comm _ y, Inner.comm _ (v * y) (α * x), adj] at this
    simp only [add_mul, mul_assoc, map_add]; linarith) α.2
  exact Subtype.ext e ▸ m

omit col
include amp

variable (G) in
theorem exists_real : ∃ (I : Type) (_ : Fintype I) (b : I → G.ring) (T : (I → ℝ) →ₗ[ℝ] (Ix → ℂ) →L[ℝ] Ix → ℂ), Injective T ∧ ∀ α : G.ring, ∃ t : I → ℝ,
    (∀ f : G.ring →+ ℝ, f α = ∑ i, t i * f (b i)) ∧ ∀ a, coords {c} (realMat (α.1 a)) = T t (coords {c} (realMat a)) := by
  have := (point ∅).finite
  let b := finBasis ℚ D
  let N : (Fin (n ^ 2) → D) →+ G.ring := G.normal.codRestrict G.ring fun z => ⟨z, rfl⟩
  let R : (Fin (n ^ 2) → Mats) →ₗ[ℝ] (Ix → ℂ) →ₗ[ℝ] Ix → ℂ := .mk₂ ℝ (fun z a => ∑ k, coords {c} (z k * (coords {c}).symm a * realMat (G.rep (basisD D' k))))
    (by simp [add_mul, Finset.sum_add_distrib]) (by simp [Finset.smul_sum]) (by simp [add_mul, mul_add, Finset.sum_add_distrib]) (by simp [Finset.smul_sum])
  let J : ((Σ _ : Fin (n ^ 2), Fin (finrank ℚ D)) → ℝ) →ₗ[ℝ] Fin (n ^ 2) → Mats := .pi fun k => Fintype.linearCombination ℝ (mats ∘ b) ∘ₗ .funLeft ℝ ℝ (⟨k, ·⟩)
  refine ⟨_, inferInstance, N ∘ Pi.basis fun _ => b, LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ R ∘ₗ J, (injective_iff_map_eq_zero _).2 fun t e => ?_, ?_⟩
  · have := G.eq_zero_of_real (z := J t) fun a => (coords {c}).injective (by simpa [R] using congr($e (coords {c} a)))
    exact funext fun ⟨k, i⟩ => Fintype.linearIndependent_iff.1 ((point ∅).realBasis b).linearIndependent (t ⟨k, ·⟩)
      (by simpa [J, Fintype.linearCombination_apply, emb_point] using congr(coords ∅ ($this k))) i
  rintro ⟨_, z, rfl⟩
  refine ⟨fun i => (Pi.basis fun _ => b).repr z i, fun f => ?_, fun a => ?_⟩
  · exact (congrArg (f.comp N) ((Pi.basis fun _ => b).sum_repr z).symm).trans (by simp only [map_sum, map_rat_smul, Rat.smul_def]; rfl)
  · have : J (fun i => (Pi.basis fun _ => b).repr z i) = mats ∘ z := funext fun k => .trans
      (by rw [map_sum]; exact Fintype.sum_congr _ _ fun i => (map_ratCast_smul (mats (B := D)) ℚ ℝ (b.repr (z k) i) (b i)).symm) (congrArg mats (b.sum_repr (z k)))
    rw [LinearMap.comp_apply, LinearMap.comp_apply, this]; simp [R, normal_apply]

theorem exists_bounds (b : Inner G.ring) : (∀ α, ∃ r, Inner.Bounds (fun a => (G.pointForm a).B amp) α r) ∧
    ∃ C, ∀ α r, Inner.Bounds (fun a => (G.pointForm a).B amp) α r → b.form α α ≤ C * r := by
  obtain ⟨I, _, g, T, inj, e⟩ := G.exists_real amp
  obtain ⟨l, zl, lo⟩ := exists_le_re_herm amp.1
  obtain ⟨u, zu, up⟩ := exists_norm_herm_le H
  have up (x) : (herm H x x).re ≤ u * ‖x‖ ^ 2 := sq ‖x‖ ▸ (Complex.re_le_norm _).trans (up x x)
  have q (a x) : ((G.pointForm a).B amp).form x x = quad {c} H (realMat (x.1 a)) := (Form.Q_eq ..).symm
  obtain ⟨K, -, anti⟩ := T.injective_iff_antilipschitz.1 inj
  refine ⟨fun α => ?_, (∑ j, ∑ i, |b.form (g i) (g j)|) * (K ^ 2 * u / l), fun α r ⟨z, bd⟩ => ?_⟩ <;> obtain ⟨t, lin, e⟩ := e α
  · refine ⟨u * ‖T t‖ ^ 2 / l + 1, by positivity, fun a x => ?_⟩
    rw [q, q, quad, quad, show (α * x).1 a = α.1 (x.1 a) from rfl, e]
    generalize coords {c} _ = y
    calc _ ≤ u * (‖T t‖ * ‖y‖) ^ 2 := (up _).trans (by gcongr; exact (T t).le_opNorm y)
      _ = (u * ‖T t‖ ^ 2 / l + 0) * (l * ‖y‖ ^ 2) := by field_simp; ring
      _ ≤ _ := by gcongr; exacts [zero_le_one, lo y]
  have op : ‖T t‖ ≤ √(u * r / l) := (T t).opNorm_le_bound (by positivity) fun y => le_of_sq_le_sq (by
    have := bd (Adelic.real D lams ((coords {c}).symm y)) 1
    simp only [q, quad, mul_one, e, OneMemClass.coe_one, AddMonoid.End.coe_one, id_eq, realMat_realAddr, LinearEquiv.apply_symm_apply] at this
    rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ zl]
    linarith [lo (T t y), mul_le_mul_of_nonneg_left (up y) z.le]) (by positivity)
  have s (i) : |t i| ≤ K * √(u * r / l) := (norm_le_pi_norm t i).trans ((anti.le_mul_norm (map_zero T) t).trans (by gcongr))
  calc _ = ∑ j, ∑ i, t j * (t i * b.form (g i) (g j)) := by
        rw [lin]; exact Fintype.sum_congr _ _ fun j => by rw [← Finset.mul_sum]; exact congrArg _ (lin (b.form.flip (g j)))
    _ ≤ ∑ j, ∑ i, K * √(u * r / l) * (K * √(u * r / l) * |b.form (g i) (g j)|) := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => (le_abs_self _).trans <| by
        rw [abs_mul, abs_mul]; gcongr <;> apply s
    _ = _ := by simp only [← Finset.mul_sum]; rw [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (by positivity)]; ring

omit amp

variable (G) in
theorem positive {Λ : Submodule ℤ D} [Λ.IsLattice ℚ] {Z : Model (point {c}) Λ P} {I : Type} [Fintype I] {L : I → Submodule ℤ D} [∀ i, (L i).IsLattice ℚ]
    {Y : ∀ i, Model (point {c}) (L i) P} (φ : ∀ i, Z.fibre.Hom (Y i).fibre) (δ : I → D') (H : I → Matrix Ix Ix ℂ) (k : I → ℤ)
    (mul : ∀ i, Multiplies (G.rep (δ i)) (φ i).addr) (a : ∀ i, (point {c}).Ample (L i) (H i)) (cols : ∀ i, Columns (H i))
    (pos : ∀ a, 0 ≤ ∑ i, k i * quad {c} (H i) (a * realMat (G.rep (δ i)))) (d : Z.fibre.State) : 0 ≤ ∑ i, k i * d ((φ i).sys (H i)) := by
  obtain ⟨K, dg, amp⟩ := exists_ample_diag {c} order
  have col : Columns K := fun _ _ z => dg fun e => z (e ▸ rfl)
  obtain ⟨l, ι, z, is⟩ := Z.exists_nsmul_is X (.id _)
  obtain ⟨f, spec⟩ := G.exists_stateForm (d.push ι)
  let α (i) : G.ring := ⟨_, G.two_mem 1 (δ i)⟩
  obtain ⟨S, e⟩ : ∃ S, ∀ (f : G.Form) x, (f.B amp).form x (S * x) = ∑ i, k i * f.Q (H i) (α i * x) := by
    choose S s using fun i => G.exists_operator amp col (cols i) (a i).rational
    choose β t using fun i => exists_adjoint amp col (α i)
    exact ⟨∑ i, k i • (β i * S i * α i), fun f x => by simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_zsmul, mul_assoc, s, t, zsmul_eq_mul (α := ℝ)]⟩
  obtain ⟨ex, C, bd⟩ := exists_bounds amp (f.B amp)
  have := Inner.nonneg_of _ (f.B amp) (fun α => (exists_adjoint amp col α).imp fun _ h => ⟨h f, fun _ => h _⟩) bd (ex S).choose_spec fun y x => by
    rw [e]; simpa [pointForm, α] using pos (realMat (x.1 y))
  refine nonneg_of_mul_nonneg_right (a := (l : ℝ) ^ 2) (this.trans_eq ?_) (by positivity)
  rw [← mul_one S, e, Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun i => ?_
  obtain ⟨j, w, ψ, t⟩ := G.exists_hom (α i)
  have := push_eq (ψ := ψ) (k := j) h.omits (mul i) (h.omits.multiplies_iff.2 fun a => by
    rw [← h.omits.point_of, t, mul_smul_comm, map_nsmul]; simp [α]) is (a i).rational d
  rw [spec t (a i).rational, mul_pow, mul_assoc, mul_right_inj' (by positivity)] at this
  rw [mul_one, this, d.sys_eq _ (a i), mul_left_comm]

end SteinbergForms.Abelian.Generator
