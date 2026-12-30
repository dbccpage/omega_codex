import Gln.GaussianModel.Ramanujan.Tube.Display.SquareZeroDeformation

noncomputable section
namespace RamanujanBound.Tube.Setup
open RamanujanBound.Witt Matrix Gauge
variable {𝔖 : Setup} {S S' : Type} [CommRing S] [Algebra 𝔖.k S] [CommRing S'] [Algebra 𝔖.k S'] {J : Ideal S}

section
variable {ι : 𝔖.F.𝔽 →+* S} {κ : 𝔖.F.𝔽 →+* S'} {g : S →+* S'} (h : ∀ c, g (ι c) = κ c) {A B : Matrix 𝔖.N 𝔖.N (Witt ι)}

theorem tiny_of_map (k : ∀ f, g f = 0 → f ∈ J) (e : A.map (Witt.map g h) = B.map (Witt.map g h)) : Tiny J (A - B) := fun i j =>
  mem_ideal.2 fun l => k _ congr(($((map_sub (Witt.map g h) (A i j) (B i j)).trans (sub_eq_zero.2 congr($e i j)))).coeff l)

theorem tiny_map (t : Tiny J (A - B)) : Tiny (J.map g) (A.map (Witt.map g h) - B.map (Witt.map g h)) := fun i j => by
  rw [← Matrix.map_sub _ (map_sub _)]; exact mem_ideal.2 fun l => Ideal.mem_map_of_mem _ (mem_ideal.1 (t i j) l)

theorem eq_of_tiny (t : Tiny ⊥ (A - B)) : A = B := sub_eq_zero.1 (by ext i j l; exact mem_ideal.1 (t i j) l)

theorem isUnit_of_nil (sur : Function.Surjective g) (nil : ∀ f, g f = 0 → IsNilpotent f) {f : S} (u : IsUnit (g f)) : IsUnit f := by
  obtain ⟨b, e⟩ := sur.exists.1 u.exists_right_inv
  exact isUnit_of_mul_isUnit_left (y := b) (by simpa using (nil (f * b - 1) (by simp [e])).isUnit_add_one)

theorem parahoric_units_map_surjective₂ (T : Finset 𝔖.N) (sur : Function.Surjective g) (nil : ∀ f, g f = 0 → IsNilpotent f) :
    Function.Surjective (Units.map (ParahoricSubring.map (T := T) g h).toMonoidHom) := fun u => by
  have (b : S') : ∃ a, g a = b ∧ (b = 0 → a = 0) := by
    obtain rfl | n := eq_or_ne b 0
    exacts [⟨0, by simp⟩, by simpa [n] using sur b]
  choose l e z using this
  let M : ParahoricSubring ι T := ⟨.of fun i j => ⟨fun n => l ((u.1.1 i j).coeff n)⟩, fun i a j b => z _ (u.1.2 i a j b)⟩
  have : IsUnit M := by
    have := u.isUnit
    rw [ParahoricSubring.isUnit_iff, isUnit_matrix_iff, isUnit_iff_isUnit_det] at this ⊢
    refine isUnit_of_nil sur nil ?_
    rw [g.map_det]; convert this; ext; exact e _
  exact ⟨this.unit, by ext; exact e _⟩
end

theorem Gauge.map_surjective {a : S →ₐ[𝔖.k] S'} (sur : Function.Surjective a) (nil : ∀ f, a f = 0 → IsNilpotent f) :
    Function.Surjective (Gauge.map (𝔖 := 𝔖) a) := (parahoric_units_map_surjective₂ (𝔖.map_ι₀ a) _ sur nil).prodMap (parahoric_units_map_surjective₂ (𝔖.map_ι₁ a) _ sur nil)

theorem small_quotient (l : J ≤ nilradical S) : SqZero (J.map (Ideal.Quotient.mk (J * nilradical S))) ∧
    ∀ n, IsNilpotent n → ∀ b ∈ J.map (Ideal.Quotient.mk (J * nilradical S)), n * b = 0 := by
  simp only [SqZero, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨fun a m b n => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_mul m (l n)), Ideal.Quotient.mk_surjective.forall.2 fun n ⟨e, z⟩ b m => ?_⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at z
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_mul_rev m (IsNilpotent.of_pow (Ideal.mul_le_inf z).2))

variable (𝔖) in
theorem nil_induction [Algebra.FiniteType 𝔖.k S] {Q : Ideal S → Prop} (base : Q J) (step : ∀ I ≤ J, Q I → Q (I * nilradical S)) : Q ⊥ := by
  have := Algebra.FiniteType.isNoetherianRing 𝔖.k S
  have (e : ℕ) : Q (J * nilradical S ^ e) := by
    induction e with
    | zero => rwa [pow_zero, mul_one]
    | succ e ih => rw [pow_succ, ← mul_assoc]; exact step _ (Ideal.mul_le_inf.trans inf_le_left) ih
  obtain ⟨e, h⟩ := IsNoetherianRing.isNilpotent_nilradical S
  simpa [h] using this e

namespace Display
variable {x y : 𝔖.Display S}

variable (J x y) in
structure Cong : Prop where
  g : y.g = x.g
  U : Tiny J (y.U.1 - x.U.1)
  V : Tiny J (y.V.1 - x.V.1)

theorem cong_of_map {a : S →ₐ[𝔖.k] S'} (sur : Function.Surjective a) (nil : ∀ f, a f = 0 → IsNilpotent f) (k : ∀ f, a f = 0 → f ∈ J)
    {g : 𝔖.Gauge S'} (e : y.map a = g • x.map a) : ∃ h : 𝔖.Gauge S, Cong J x (h • y) := by
  obtain ⟨h, l⟩ := map_surjective sur nil g⁻¹
  replace e : (h • y).map a = x.map a := by rw [map_smul, l, e, inv_smul_smul]
  refine ⟨h, funext fun s => ?_, tiny_of_map (𝔖.map_ι₁ a) k congr(($e).U.1), tiny_of_map (𝔖.map_ι₀ a) k congr(($e).V.1)⟩
  obtain ⟨t, rfl⟩ : ∃ t : S' →ₐ[𝔖.k] 𝔖.k, t.comp a = s := ⟨_, a.liftOfSurjective_comp sur s fun f z => apply_nil s (nil f z)⟩
  exact congr(($e).g t)

theorem shift_shift {u v w : 𝔖.Dir → S} (e : ∀ i, u i = v i + w i) (z : ∀ i, v i * w i = 0) (n n' n'') :
    (x.shift v n).shift w n' = x.shift u n'' := by
  have key {ι : 𝔖.F.𝔽 →+* S} (d : Fin 𝔖.m → 𝔖.Dir) :
      lower (fun i => teich ι (u (d i))) = lower (fun i => teich ι (v (d i))) + lower fun i => teich ι (w (d i)) := by
    ext1 i j; cases i using Fin.cases <;> simp [lower, vecMulVec_apply, e, teich_add (z _), add_mul]
  refine Display.ext ?_ ?_ rfl <;> simp only [shift_U, shift_V, ← mul_assoc] <;> congr 1 <;> ext1 <;>
    simp [move₀, move₁, key, mul_add, add_mul, ← transpose_mul, lower_mul_lower] <;> abel

theorem shift_smul (x : 𝔖.Display S) (h : 𝔖.Gauge S) {v : 𝔖.Dir → S} (sq : ∀ i j, v i * v j = 0) (n n') :
    ∃ g : 𝔖.Gauge S, (h • x).shift ((Gauge.tangent h).mulVec v) n' = g • x.shift v n := by
  have m (i) : v i ∈ Ideal.span (.range v) := Ideal.subset_span ⟨i, rfl⟩
  replace sq : SqZero (.span (.range v)) := fun a m b n => (show Ideal.span (.range v) * .span (.range v) ≤ ⊥ by
    rw [Ideal.span_mul_span, Ideal.span_le]; rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩; exact sq i j) (Ideal.mul_mem_mul m n)
  have key {ι : 𝔖.F.𝔽 →+* S} (A B : Matrix 𝔖.N 𝔖.N (Witt ι)) {M : Matrix 𝔖.N 𝔖.N (Witt ι)}
      (t : ∀ i j, ∃ a ∈ Ideal.span (.range v), M i j = teich ι a) (i j) : ∃ a, (A * M * B) i j = teich ι a := by
    let T : Ideal (Witt ι) := ⟨⟨⟨{x | ∃ a ∈ Ideal.span (.range v), x = teich ι a}, by
      rintro _ _ ⟨a, m, rfl⟩ ⟨b, n, rfl⟩; exact ⟨_, add_mem m n, (teich_add (sq a m b n)).symm⟩⟩, 0, by simp⟩, by
      rintro c _ ⟨a, m, rfl⟩; exact ⟨_, Ideal.mul_mem_left _ _ m, sq.mul_teich c m⟩⟩
    have : (A * M * B) i j ∈ T := T.sum_mem (t := .univ) fun l _ => T.mul_mem_right (B l j) (T.sum_mem (t := .univ) fun r _ => T.mul_mem_left (A i r) (t r l))
    exact Exists.imp (fun _ => And.right) this
  have a := ((tiny_col m).mul_left (lin₀ h).1).mul_right (lin₀ h⁻¹).1
  have b := ((tiny_row m).mul_left (lin₁ h).1).mul_right (lin₁ h⁻¹).1
  obtain ⟨g, e⟩ := Crystal.exists_gauge (x := h • x) (y := h • x.shift v n) ⟨funext fun s => by rw [smul_g, smul_g, shift_g],
    by rw [sq.conj_eq_zero _ a fun i _ j _ => key _ _ (lower_teich fun _ => m _) i j]
       simp [-coe_units_inv, smul_U, move₁, moveRow, mul_add, add_mul, mul_assoc],
    by rw [sq.conj_eq_zero _ b fun i _ j _ => key _ _ (fun i j => lower_teich (fun _ => m _) j i) i j]
       simp [-coe_units_inv, smul_V, move₀, moveCol, mul_add, add_mul, mul_assoc]⟩ sq a b
  refine ⟨g⁻¹ * h, ?_⟩
  have cong (y : 𝔖.Display S) {v w n n'} (e : v = w) : y.shift v n = y.shift w n' := by subst e; rfl
  rw [mul_smul, e, inv_smul_smul]; apply cong
  ext (i | i) <;> simp [-map_inv, off, tangent, mulVec, dotProduct, mul_apply, Fin.sum_univ_succ, moveCol, moveRow, lower, vecMulVec_apply,
    Finset.sum_mul] <;> exact Finset.sum_congr rfl fun _ _ => by ring

variable [Algebra.FiniteType 𝔖.k S]

theorem exists_shift (a : S →ₐ[𝔖.k] S') (sur : Function.Surjective a) (nil : ∀ f, a f = 0 → IsNilpotent f)
    {g : 𝔖.Gauge S'} (e : y.map a = g • x.map a) :
    ∃ (v : 𝔖.Dir → S) (z : ∀ i, a (v i) = 0) (h : 𝔖.Gauge S), y = h • x.shift v fun i => nil _ (z i) := by
  obtain ⟨v, z, h, c⟩ := 𝔖.nil_induction (J := RingHom.ker a)
    (Q := fun J => ∃ (v : 𝔖.Dir → S) (z : ∀ i, a (v i) = 0) (h : 𝔖.Gauge S), Cong J (x.shift v fun i => nil _ (z i)) (h • y))
    ⟨0, by simp, by rw [shift_eq_self _ 0 _ fun _ => rfl]; exact cong_of_map sur nil (fun _ => id) e⟩ fun J l ⟨v, z, h, c⟩ => by
      let π := Ideal.Quotient.mkₐ 𝔖.k (J * nilradical S)
      have sur : Function.Surjective π := Ideal.Quotient.mk_surjective
      obtain ⟨sq, small⟩ := small_quotient (J := J) fun f m => nil f (l m)
      obtain ⟨X, Y, s, t, k⟩ := exists_crystal (x := (x.shift v fun i => nil _ (z i)).map π) (y := (h • y).map π) sq small
        (funext fun s => congr($c.g (s.comp π))) (tiny_map (𝔖.map_ι₁ π) c.U) (tiny_map (𝔖.map_ι₀ π) c.V)
      obtain ⟨g, e⟩ := k.exists_gauge sq s t
      choose w m k using fun i => (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (off_mem s t i)
      have z' (i) : a (v i + w i) = 0 := by rw [map_add, z, zero_add]; exact l (m i)
      have n (i) := (nil _ (z i)).map π
      rw [map_shift, shift_shift (u := fun i => π (v i + w i)) (fun i => by rw [← k, map_add]; rfl) (fun i => small _ (n i) _ (off_mem s t i)) _ _
        fun i => (nil _ (z' i)).map π, ← map_shift π x _ fun i => nil _ (z' i)] at e
      obtain ⟨h', c⟩ := cong_of_map sur (fun _ z => (Ideal.mul_le_inf (Ideal.Quotient.eq_zero_iff_mem.1 z)).2)
        (fun _ => Ideal.Quotient.eq_zero_iff_mem.1) e
      exact ⟨_, z', h' * h, by rwa [mul_smul]⟩
  exact ⟨v, z, h⁻¹, eq_inv_smul_iff.2 (Display.ext (Units.ext (eq_of_tiny c.U)) (Units.ext (eq_of_tiny c.V)) c.g)⟩

omit [Algebra.FiniteType 𝔖.k S] in
theorem _root_.RamanujanBound.Tube.Setup.Gauge.eq_one {h : 𝔖.Gauge S} (a : (lin₀ h).1 = 1) (b : (lin₁ h).1 = 1) : h = 1 :=
  Prod.ext (Units.ext (Subtype.ext a)) (Units.ext (Subtype.ext b))

theorem eq_one_of_reduced [IsReduced S] {h : 𝔖.Gauge S} (e : h • x = x) : h = 1 := by
  have a : (lin₀ h⁻¹).1 = 1 := Matrix.ext fun i j => eq_of_val fun s => by
    have := (x.isUnit_g s).mul_eq_left.1 congr(($e).g s)
    rw [← Matrix.map_one (𝔖.val s) (map_zero _) (map_one _)] at this; exact congr($this i j)
  have b : Φ₀ h⁻¹ = 1 := Units.ext (by rw [coe_Φ₀, a]; exact map_one (𝔖.step₀ S).Φ)
  have c : lin₁ h = 1 := by simpa only [smul_U, b, mul_one, mul_eq_right] using congr(($e).U)
  exact inv_eq_one.1 (eq_one a (by simp [c]))

theorem shift_unique {v w : 𝔖.Dir → S} {n n'} {h : 𝔖.Gauge S} (e : h • x.shift v n = x.shift w n') : v = w ∧ h = 1 := by
  have key {T : Type} [CommRing T] [Algebra 𝔖.k T] (a : S →ₐ[𝔖.k] T) {J : Ideal S} (k : ∀ f, a f = 0 → f ∈ J) (e : Gauge.map a h = 1) :
      Tiny J ((lin₀ h).1 - 1) ∧ Tiny J ((lin₁ h).1 - 1) := by
    rw [← map_one (Gauge.map a)] at e
    exact ⟨tiny_of_map (𝔖.map_ι₀ a) k congr((lin₀ $e).1), tiny_of_map (𝔖.map_ι₁ a) k congr((lin₁ $e).1)⟩
  obtain ⟨z, a, b⟩ := 𝔖.nil_induction (J := nilradical S)
    (Q := fun J => (∀ i, v i - w i ∈ J) ∧ Tiny J ((lin₀ h).1 - 1) ∧ Tiny J ((lin₁ h).1 - 1))
    ⟨fun i => sub_mem (n i) (n' i), by
      have : IsReduced (S ⧸ nilradical S) := (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
      have e := congr(($e).map (Ideal.Quotient.mkₐ 𝔖.k (nilradical S)))
      rw [map_smul, map_shift, map_shift, shift_eq_self _ _ _ fun i => Ideal.Quotient.eq_zero_iff_mem.2 (n i),
        shift_eq_self _ _ _ fun i => Ideal.Quotient.eq_zero_iff_mem.2 (n' i)] at e
      exact key _ (fun _ => Ideal.Quotient.eq_zero_iff_mem.1) (eq_one_of_reduced e)⟩ fun J l ⟨z, a, b⟩ => by
      let π := Ideal.Quotient.mkₐ 𝔖.k (J * nilradical S)
      obtain ⟨sq, small⟩ := small_quotient l
      have m (i) : π (v i - w i) ∈ J.map (Ideal.Quotient.mk _) := Ideal.mem_map_of_mem _ (z i)
      replace a := tiny_map (𝔖.map_ι₀ π) a
      replace b := tiny_map (𝔖.map_ι₁ π) b
      rw [Matrix.map_one _ (map_zero _) (map_one _)] at a b
      have c := crystal_smul_shift (X := (lin₀ (Gauge.map π h)).1 - 1) (Y := (lin₁ (Gauge.map π h)).1 - 1) (h := Gauge.map π h) sq
        ((x.shift w n').map π) a b m (by simp) (by simp)
      conv at c => arg 2; rw [map_shift, shift_shift (u := fun i => π (v i)) (by simp) (fun i => small _ ((n' i).map π) _ (m i)) _ _
        fun i => (n i).map π, ← map_shift π x v n, ← map_smul, e]
      obtain ⟨s, t⟩ := c.eq_zero sq small (b.add (tiny_row m))
      have z : ∀ i, π (v i - w i) = 0 := by
        rintro (i | i)
        · simpa [moveCol, lower, vecMulVec_apply] using congr(res ($s i.succ 0))
        · simpa [moveRow, lower, vecMulVec_apply, (Fin.succ_ne_zero i).symm] using congr(res ($t 0 i.succ))
      simp only [moveCol, moveRow, z, map_zero, lower_zero, transpose_zero, add_zero, sub_eq_zero] at s t
      exact ⟨fun i => Ideal.Quotient.eq_zero_iff_mem.1 (z i), key π (fun _ => Ideal.Quotient.eq_zero_iff_mem.1) (eq_one s t)⟩
  exact ⟨funext fun i => sub_eq_zero.1 (z i), eq_one (eq_of_tiny a) (eq_of_tiny b)⟩

theorem smul_injective (x : 𝔖.Display S) : Function.Injective fun h : 𝔖.Gauge S => h • x := fun g h e =>
  inv_mul_eq_one.1 (shift_unique (x := x) (v := 0) (w := 0) (n := by simp) (n' := by simp)
    (by rw [shift_eq_self _ 0 _ fun _ => rfl, mul_smul, inv_smul_eq_iff]; exact e.symm)).2

end Display
end RamanujanBound.Tube.Setup
