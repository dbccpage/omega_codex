import Gln.GaussianModel.SteinbergForms.AbelianVarieties.InertPrimes.Isogeny
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Points.IsogenyAction

noncomputable section
namespace SteinbergForms.Abelian
open Module Function Scheme Scheme.Hom NumberField
open scoped ComplexOrder
set_option linter.unusedSectionVars false

variable [Datum] {s s' : Set Col} {P : QPlace} {σ : Qbar →+* Qbar} {H G : Matrix Ix Ix ℂ}

def rankOne (v : D) : End ℚ D := (AddMonoidHom.mk' (fun a => v * ofM (ofParts.symm a 0)) (by simp [mul_add])).toRatLinearMap

theorem rankOne_apply (v a) : rankOne v a = v * ofM (ofParts.symm a 0) := rfl

@[simp] theorem rankOne_one (v) : rankOne v 1 = v := by
  rw [show (1 : D) = ofParts (Pi.single 0 1) by simp [ofParts_single], rankOne_apply]; simp

theorem rankOne_mem (v) : rankOne v ∈ commutingEndomorphisms := mem_linears.2 fun x => ofParts.surjective.forall.2 fun a => by simp [ofParts_mul, rankOne_apply, mul_comm x, mul_assoc]

theorem rankOne_mem_order {v a} (h : v ∈ order) (k : a ∈ order) : rankOne v a ∈ order := mul_mem_order h (mem_order.1 (by simpa) 0)

def Skew (s : Set Col) (H : Matrix Ix Ix ℂ) (z : End ℚ D) : Prop := z ∈ commutingEndomorphisms ∧ ∀ a b, (point s).form H a (z b) = -(point s).form H (z a) b

theorem Columns.exists_skew (c : Columns H) (r : (point s).Rational H) (p : H.PosDef) {e} (m : e ∈ commutingEndomorphisms) :
    ∃ x y z, Skew s H x ∧ Skew s H y ∧ Skew s H z ∧ e = x + y * z := by
  obtain ⟨inj, f, k⟩ := r.exists_end p r e
  have k' (a b) : (point s).form H a (f b) = (point s).form H (e a) b := by rw [Torus.form_comm p.1, k, ← Torus.form_comm p.1]
  have l : f ∈ commutingEndomorphisms := mem_linears.2 fun x a => inj _ _ fun b => by
    obtain ⟨x, rfl⟩ := (IsCMField.complexConj M).surjective x
    simp only [← c.form_mul, k, mem_linears.1 m]
  obtain ⟨i, n, j⟩ : ∃ i : M, i ≠ 0 ∧ IsCMField.complexConj M i = -i :=
    let ⟨x, h⟩ := DFunLike.ne_iff.1 (IsCMField.complexConj_ne_one M); ⟨_, sub_ne_zero.2 h, by simp⟩
  refine ⟨(2 : ℚ)⁻¹ • (e - f), (action s).act i⁻¹, (2 : ℚ)⁻¹ • ((action s).act i * (e + f)), ⟨commutingEndomorphisms.smul_mem (sub_mem m l) _, fun a b => ?_⟩, ⟨act_mem _, fun a b => ?_⟩,
    ⟨commutingEndomorphisms.smul_mem (mul_mem (act_mem _) (add_mem m l)) _, fun a b => ?_⟩, ?_⟩
  · simp [k, k']; ring
  · simp only [action_act, c.form_mul]; simp [j]
  · simp only [LinearMap.smul_apply, End.mul_apply, action_act, Torus.form_rat_left, Torus.form_rat_right, c.form_mul, ← mem_linears.1 (add_mem m l) i a]
    simp [j, k, k']; ring
  · rw [mul_smul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel₀ n, map_one, one_mul]; module

theorem Columns.exists_transfer (c : Columns H) (r : (point s').Rational H) (p : H.PosDef) (g : (point s).Rational G) (q : G.PosDef)
    (h : ∀ z, Skew s' H z → ∀ a b, (point s).form G a (z b) = -(point s).form G (z a) b) :
    ∃ η, IsCMField.complexConj M η = η ∧ (∀ c, 0 < signed s s' η c) ∧ G = transfer s s' (signed s s' η) H := by
  obtain ⟨inj, S, k⟩ := r.exists_end p g 1
  have comm {z} (w : Skew s' H z) : Commute S z := LinearMap.ext fun a => inj _ _ fun b => neg_injective <| by
    simp only [End.mul_apply, ← w.2, k, End.one_apply, h z w]
  obtain ⟨η, e⟩ : ∃ η, ∀ a b, (point s).form G a b = (point s').form H (a * ofM η) b := ⟨ofParts.symm (S 1) 0, fun a b => by
    obtain ⟨x, y, z, u, v, w, e⟩ := c.exists_skew r p (rankOne_mem a)
    have := congr($((e ▸ (comm u).add_right ((comm v).mul_right (comm w)) : Commute S (rankOne a)).eq) 1)
    rw [End.mul_apply, rankOne_one] at this
    exact (k a b).symm.trans (by rw [this]; rfl)⟩
  have real : IsCMField.complexConj M η = η := (ofM : M →ₐ[F] D).injective <| inj _ _ fun b => by
    have := Torus.form_comm (A := point s) q.1 1 b
    rw [e, e, ← Torus.form_comm p.1, c.form_mul] at this
    simpa using this.symm
  obtain rfl := (point s).ext_form fun a b => (e a b).trans (c.form_transfer real a b).symm
  refine ⟨η, real, fun c => ?_, rfl⟩
  have a := (Complex.pos_iff.1 (q.diag_pos (i := (c, 0)))).1
  simp only [transfer, Matrix.of_apply, Complex.re_ofReal_mul, re_flip, mul_div_assoc] at a
  exact pos_of_mul_pos_left (pos_of_mul_pos_left a (Complex.pos_iff.1 p.diag_pos).1.le) (by positivity)

theorem Torus.Conjugate.exists_equiv {B : Torus D Ix} {Λ : Submodule ℤ D} [Λ.IsLattice ℚ] (c : (point s).Conjugate order σ B Λ) (p : ℕ) [Fact p.Prime] :
    ∃ (j : D ≃ₗ[ℚ] D) (k : ℕ), k.Coprime p ∧ (∀ a ∈ order, j a ∈ Λ) ∧ (∀ b ∈ Λ, k • j.symm b ∈ order) ∧
      ∀ e ∈ commutingEndomorphisms, (∀ a ∈ order, e a ∈ order) → ∀ e' : End ℚ D, (∀ a b, c.Rel a b → c.Rel (e a) (e' b)) → ∀ a, j (e a) = e' (j a) := by
  have ext {e u w : End ℚ D} (h : ∀ a b, c.Rel a b → c.Rel (e a) (u b)) (k : ∀ a b, c.Rel a b → c.Rel (e a) (w b)) : u = w := Tame.map_ext p Λ fun b => by
    obtain ⟨a, r⟩ := (c.addr.surjective.comp order.mkQ_surjective) (Λ.mkQ b)
    rw [← sub_eq_zero, ← map_sub]; exact toTame_of_mem ((Submodule.Quotient.eq _).1 ((h a b r).symm.trans (k a b r)))
  have mem {a b} (r : c.Rel ((p : ℚ)⁻¹ • a) ((p : ℚ)⁻¹ • b)) : a ∈ order ↔ b ∈ Λ := by
    have := congr(p • $r)
    simp only [← map_nsmul, Tame.nsmul_div (NeZero.pos p)] at this
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.Quotient.mk_eq_zero, ← c.addr.map_eq_zero_iff]; exact this.congr_left
  have (v : order) : ∃ w : End ℚ D, ∀ a b, c.Rel a b → c.Rel (rankOne v a) (w b) := by
    obtain ⟨u, e⟩ := exists_linear s (rankOne_mem v)
    obtain ⟨w, -, h, -⟩ := c.exists_hom c u fun a m => e ▸ rankOne_mem_order v.2 m
    exact ⟨w.map, e ▸ h⟩
  choose w rel using this
  obtain ⟨y, hy⟩ : ∃ y, c.Rel ((p : ℚ)⁻¹ • 1) ((p : ℚ)⁻¹ • y) :=
    let ⟨y, e⟩ := Λ.mkQ_surjective (c.addr (order.mkQ ((p : ℚ)⁻¹ • 1))); ⟨(p : ℚ) • y, by rw [inv_smul_smul₀ (NeZero.ne _)]; exact e.symm⟩
  obtain ⟨j, hj⟩ : ∃ j : End ℚ D, ∀ v : order, j v = w v y := by
    let f : order →+ D := .mk' (w · y) fun u v => LinearMap.congr_fun (ext (w := w u + w v) (rel (u + v)) fun a b r => by
      rw [Rel, rankOne_apply, Submodule.coe_add, add_mul, map_add, map_add]; exact congr($(rel u a b r) + $(rel v a b r))) y
    let b := Free.chooseBasis ℤ order
    refine ⟨(b.extendOfIsLattice ℚ).constr ℚ (f ∘ b), LinearMap.congr_fun (b.ext (f₂ := f.toIntLinearMap)
      (f₁ := ((b.extendOfIsLattice ℚ).constr ℚ (f ∘ b)).restrictScalars ℤ ∘ₗ order.subtype) fun i => ?_)⟩
    simpa only [Basis.extendOfIsLattice_apply] using! (b.extendOfIsLattice ℚ).constr_basis ℚ (f ∘ b) i
  have near {v} (m : v ∈ order) : c.Rel ((p : ℚ)⁻¹ • v) ((p : ℚ)⁻¹ • j v) := by simpa only [hj ⟨v, m⟩, map_smul, rankOne_one] using rel ⟨v, m⟩ _ _ hy
  obtain ⟨k, one, le⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := .span {(p : ℤ)}) (N := order.map (j.restrictScalars ℤ))
    (Submodule.IsLattice.fg (A := ℚ) (M := Λ)) le_rfl fun b m => by
    obtain ⟨a, r⟩ := (c.addr.surjective.comp order.mkQ_surjective) (Λ.mkQ ((p : ℚ)⁻¹ • b))
    rw [← inv_smul_smul₀ (NeZero.ne (p : ℚ)) a] at r
    have l := (mem r).2 m
    refine Submodule.mem_sup.2 ⟨_, ⟨_, l, rfl⟩, _, Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) ((Submodule.Quotient.eq _).1 (r.symm.trans (near l))), ?_⟩
    rw [← smul_sub, natCast_zsmul, Tame.nsmul_div (NeZero.pos p)]; exact add_sub_cancel ..
  have co : k.natAbs.Coprime p := let ⟨t, e⟩ := Ideal.mem_span_singleton.1 one; Int.isCoprime_iff_nat_coprime.1 (show IsCoprime k p from ⟨1, -t, by linarith⟩)
  have le {b} (m : b ∈ Λ) : ∃ a ∈ order, j a = k.natAbs • b := by
    rw [← natCast_zsmul, ← Int.mul_sign_self, mul_smul]; exact le (Submodule.smul_mem_pointwise_smul _ _ _ (zsmul_mem m _))
  have := (point s).finite
  have onto : Surjective j := LinearMap.range_eq_top.1 <| top_unique <| (Submodule.IsLattice.span_eq_top (M := Λ)).ge.trans <| Submodule.span_le.2 fun b m =>
    let ⟨a, _, e⟩ := le m; ⟨(k.natAbs : ℚ)⁻¹ • a, by rw [map_smul, e, smul_comm, Tame.nsmul_div (Tame.pos_of_coprime co)]⟩
  refine ⟨.ofBijective j ⟨j.injective_iff_surjective.2 onto, onto⟩, _, co, fun a m => (mem (near m)).1 m, fun b m => ?_, fun e m st e' r => ?_⟩
  · obtain ⟨a, m, e⟩ := le m
    rw [← map_nsmul, ← e]; exact (LinearEquiv.symm_apply_apply (.ofBijective j _) a).symm.subst m
  refine LinearMap.congr_fun (LinearMap.ext_on (f := j * e) (g := e' * j) (Submodule.IsLattice.span_eq_top (M := order)) fun v h => ?_)
  rw [End.mul_apply, End.mul_apply, hj ⟨_, st v h⟩, hj ⟨v, h⟩, ext (w := e' * w ⟨v, h⟩) (rel ⟨_, st v h⟩) fun a b k => by
    simpa only [rankOne_apply, mem_linears.1 m] using! r _ _ (rel ⟨v, h⟩ a b k)]
  rfl

set_option maxHeartbeats 400000 in
theorem exists_twist (X : Model (point s) order P) (Y : Model (point s') order P) (f : P.Frobenius 1 σ) (n : ∀ x ∈ P.K, σ x ∈ P.K) (τ : Col ≃ Col)
    (t : ∀ c, σ.comp (type s c) = type s' (τ c)) : ∃ (φ : X.fibre.Hom Y.fibre) (r : _), φ.Frob 1 ∧ Scales φ r := by
  classical
  obtain ⟨B, Λ, _, _, ⟨c⟩⟩ := (point s).exists_conjugate order σ
  obtain ⟨β, ty, act⟩ := c.exists_action (action s)
  simp only [action_type, t] at ty
  obtain ⟨Z, conj⟩ := X.exists_conj c f n
  obtain ⟨φ, addr, -, frob, cls⟩ := conj.exists_frob
  obtain ⟨j, k, co, into, back, lin⟩ := c.exists_equiv P.p
  have comm (x a) : j ((action s').act x a) = β.act x (j a) := by
    obtain ⟨l, z, h⟩ := Tame.exists_nsmul_map order order ((action s).act x)
    have h : ∀ a ∈ order, (action s).act (l • x) a ∈ order := by rw [map_nsmul]; exact h
    exact nsmul_right_injective z.ne' (by simpa only [map_nsmul, LinearMap.smul_apply] using! lin _ (act_mem _) h _ (act _ h) a)
  obtain ⟨u, hu⟩ := (action s').exists_hom β (action_pure s') (Set.range_subset_iff.2 fun i => ⟨(_, 0), (ty i).symm⟩) j comm
  obtain ⟨w, hw⟩ := β.exists_hom (action s') (fun _ _ => by rw [ty, ty]; exact type_ne_conj _ _ _) (Set.range_subset_iff.2 fun i => ⟨(τ.symm i.1, 0), by simp [ty]⟩)
    (k • j.symm.toLinearMap) fun x => j.surjective.forall.2 fun a => by simp only [← comm, LinearMap.smul_apply, LinearEquiv.coe_coe, j.symm_apply_apply, map_nsmul]
  have wj (a) : w.map (j a) = k • a := by simp only [hw, LinearMap.smul_apply, LinearEquiv.coe_coe, j.symm_apply_apply]
  have back : ∀ b ∈ Λ, w.map b ∈ order := hw ▸ back
  obtain ⟨χ, is⟩ := Z.exists_is Y w back
  obtain ⟨χ', is'⟩ := Y.exists_is Z u (hu ▸ into)
  have val {a b} (r : c.Rel a b) : (χ.comp φ).addr (toTame _ _ a) = toTame _ _ (w.map b) := by
    obtain ⟨i, e⟩ := (toTame_eq_iff (Λ := order) (p := P.p) (a := a)).1 rfl
    rw [← is, comp_addr, addr]
    exact congrArg χ.addr (toTame_eq_iff.2 ⟨i, by rw [← r]; simpa only [map_nsmul, map_sub, map_zero] using! congrArg c.addr e⟩).symm
  have key (e) (m : e ∈ commutingEndomorphisms) (st : ∀ a ∈ order, e a ∈ order) : ∃ (u : (point s).Hom (point s)) (ψ : B.Hom B), u.map = e ∧ (∀ b, w.map (ψ.map b) = e (w.map b)) ∧
      (∀ a b, c.Rel a b → c.Rel (e a) (ψ.map b)) ∧ ∀ H, (point s).Rational H → c.cls (u.cls H) = ψ.cls (c.cls H) := by
    obtain ⟨u, rfl⟩ := exists_linear s m
    obtain ⟨ψ, -, r, h⟩ := c.exists_hom c u st
    exact ⟨u, ψ, rfl, j.surjective.forall.2 fun a => by rw [← lin _ m st _ r, wj, wj, map_nsmul], r, h⟩
  obtain ⟨H, dg, amp⟩ := exists_ample_diag s' order
  have col : Columns H := fun _ _ z => dg fun e => z (e ▸ rfl)
  obtain ⟨G, eG⟩ := c.bijective.2 (w.cls H)
  have g : (point s).Ample order G := c.of_ample <| eG ▸ ⟨amp.1.conjTranspose_mul_mul_same <| Matrix.mulVec_injective_iff_isUnit.2 <| Matrix.mulVec_surjective_iff_isUnit.1 fun z =>
    (point s').denseRange_emb.induction_on z (w.mat.map toC).mulVecLin.range.closed_of_finiteDimensional fun a =>
      ⟨B.emb (j ((k : ℚ)⁻¹ • a)), by rw [← w.emb_map, wj, Tame.nsmul_div (Tame.pos_of_coprime co)]⟩,
    fun a x b y => by rw [Torus.Hom.form_cls]; exact amp.2 _ (back a x) _ (back b y)⟩
  obtain ⟨η, real, pos, eq⟩ := col.exists_transfer amp.rational amp.1 (g.nsmul P.prime.pos).rational (g.nsmul P.prime.pos).1 fun z sk a b => by
    obtain ⟨l, p, st⟩ := Tame.exists_nsmul_map order order z
    obtain ⟨u, ψ, hu, x, -, e⟩ := key (l • z) (nsmul_mem sk.1 l) st
    obtain ⟨v, ψ', hv, y, -, e'⟩ := key (1 + l • z) (add_mem (one_mem _) (nsmul_mem sk.1 l)) fun a m => add_mem m (st a m)
    have : v.cls G = G + u.cls G := c.bijective.1 <| B.ext_form fun a b => by
      simp only [map_add c.cls, e _ g.rational, e' _ g.rational, eG, Torus.add_form, Torus.Hom.form_cls, x, y]
      simp only [LinearMap.add_apply, End.one_apply, LinearMap.smul_apply, Torus.form_add_left, Torus.form_add_right, Torus.form_nsmul_left, Torus.form_nsmul_right, map_add, map_nsmul, sk.2]; ring
    have := congr((point s).form $this a b)
    simp only [Torus.add_form, Torus.Hom.form_cls, hu, hv, LinearMap.add_apply, End.one_apply, LinearMap.smul_apply, Torus.form_add_left, Torus.form_add_right,
      Torus.form_nsmul_left, Torus.form_nsmul_right, Torus.nsmul_form] at this ⊢
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 p.ne') (by linear_combination P.p * this)
  refine ⟨χ.comp φ, _, (Frob.of_inverse (ψ := χ') co (ext_tame fun a => ?_)).comp frob, Pull.scales (fun d => ?_) real col amp.rational amp.1 pos fun e m => ?_⟩
  · rw [is'.comp is, nsmul_addr]; simp only [hu, hw, LinearMap.smul_apply, map_nsmul, LinearEquiv.coe_coe, j.apply_symm_apply]; rfl
  · rw [← eq, d.push_comp, is.cls amp.rational, ← eG, cls _ g.rational, map_nsmul]; simp
  obtain ⟨t, gen, span⟩ := exists_generators
  refine .of_mem_span (fun e m => ⟨1, one_pos, fun a b h => ?_⟩) (span e m)
  obtain ⟨-, ψ, -, x, y, -⟩ := id (key e (gen e m).1 (gen e m).2.2)
  obtain ⟨l, hl⟩ := Tame.exists_lift (Λ := order) ((toTame order P.p).comp e.toAddMonoidHom) fun a h => toTame_of_mem ((gen e m).2.2 a h)
  obtain ⟨a', r⟩ := Λ.mkQ_surjective (c.addr (order.mkQ a))
  rw [val (y _ _ r.symm), x]
  exact congrArg _ ((hl _).symm.trans ((congrArg l ((val r.symm).symm.trans h)).trans (hl _)))

end SteinbergForms.Abelian
