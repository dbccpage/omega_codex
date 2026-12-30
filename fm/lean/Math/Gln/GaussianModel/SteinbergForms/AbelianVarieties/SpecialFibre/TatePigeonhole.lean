import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.WeilNumber
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.FunctionField
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.FiniteField

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries Module Function Filter
open scoped Pointwise
set_option linter.unusedSectionVars false

variable {V ι σ T T' K : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype σ] [Field K] {A : Torus V ι} {Λ : Submodule ℤ V} {H : Matrix ι ι ℂ} {p : ℕ}

namespace Tate
variable {S S' : Submodule K (T → MvPowerSeries σ K)} {a : T} {s t : Set (MvPowerSeries σ K)}

def Ratios (S : Submodule K (T → MvPowerSeries σ K)) (a : T) (s : Set (MvPowerSeries σ K)) : Prop :=
  ∃ g ∈ S, IsUnit (g a) ∧ ∀ z ∈ s, ∃ f ∈ S, f a = z * g a

theorem Ratios.mul : Ratios S a s → Ratios S' a t → Ratios (S * S') a (s ∪ t) := fun ⟨_, m, u, h⟩ ⟨_, n, v, k⟩ =>
  ⟨_, Submodule.mul_mem_mul m n, u.mul v, fun z o => o.elim
    (fun o => let ⟨_, m, e⟩ := h z o; ⟨_, Submodule.mul_mem_mul m n, by simp [e, mul_assoc]⟩)
    fun o => let ⟨_, n, e⟩ := k z o; ⟨_, Submodule.mul_mem_mul m n, by simp [e, mul_left_comm]⟩⟩

theorem Ratios.below : Ratios S a s → Below S S' → Ratios S' a s := fun ⟨_, m, u, h⟩ b => let ⟨_, v, l⟩ := b {a}
  ⟨_, l _ m, (v a (by simp)).mul u, fun z o => let ⟨_, m, e⟩ := h z o; ⟨_, l _ m, by simp [e, mul_left_comm]⟩⟩

theorem Ratios.pull (h : Ratios S a s) (φ : T' → T) (ψ : Germ ι σ K) (b) (e : φ b = a) : Ratios (pullSys φ ψ S) b (ψ.pull '' s) := by
  subst e
  obtain ⟨g, m, u, h⟩ := h
  exact ⟨_, Submodule.mem_map_of_mem m, u.map ψ.pull, Set.forall_mem_image.2 fun z o => let ⟨_, m, e⟩ := h z o; ⟨_, Submodule.mem_map_of_mem m, by simp [e]⟩⟩

variable {X : Scheme A Λ p K} {s : Set (MvPowerSeries ι K)}

theorem Ratios.small (r : Ratios (X.Θ H) 0 s) (h : A.Ample Λ H) : Small (A.vol Λ H) s := let ⟨_, m, u, l⟩ := r
  (small_ratios (fun j z => ⟨_, X.pow_le h z, Module.Finite.iff_fg.1 (X.finite_Θ (h.nsmul z)), by
    rw [X.finrank_Θ (h.nsmul z), Torus.vol_nsmul, mul_comm]⟩) m u).mono l

theorem Ratios.small_law (r : Ratios (X.Θ H) 0 s) (h : A.Ample Λ H) :
    Small (A.vol Λ (3 • H) ^ 2) (X.law.add.pull '' s ∪ ((Germ.proj .inl).pull '' s ∪ (Germ.proj .inr).pull '' s)) := by
  obtain ⟨u, i, l⟩ := X.square h
  have b := (Below.of_smul_le i l).mul (.refl (pullSys Prod.fst (.proj .inl) (X.Θ H) * pullSys Prod.snd (.proj .inr) (X.Θ H)))
  have c : Below (X.Θ (2 • H) * X.Θ H) (X.Θ (3 • H)) := .of_le (succ_nsmul H 2 ▸ X.mul_le (h.nsmul two_pos) h)
  rw [mul_mul_mul_comm (pullSys Prod.fst _ _), ← pullSys_mul, ← pullSys_mul] at b
  obtain ⟨g, m, v, k⟩ := (((r.pull _ _ 0 (by simp)).mul (r.pull _ _ 0 (by simp))).mul ((r.pull Prod.fst _ 0 rfl).mul (r.pull Prod.snd _ 0 rfl))).below
    (b.trans ((c.pull _ _).mul (c.pull _ _)))
  refine ((small_ratios (fun j z => ?_) m v).mono k).mono (Set.union_subset_union_left _ Set.subset_union_left)
  have a := h.nsmul three_pos
  have := X.finite_Θ (a.nsmul z)
  have fg := Module.Finite.iff_fg.1 this
  rw [mul_pow, ← pullSys_pow, ← pullSys_pow]
  refine ⟨_, mul_le_mul' (Submodule.map_mono (X.pow_le a z)) (Submodule.map_mono (X.pow_le a z)), (fg.map _).mul (fg.map _), ?_⟩
  rw [← Submodule.mulMap_range]
  refine (Nat.cast_le.2 ((LinearMap.finrank_range_le _).trans (finrank_tensorProduct.trans_le
    (Nat.mul_le_mul (Submodule.finrank_map_le ..) (Submodule.finrank_map_le ..))))).trans_eq ?_
  rw [Nat.cast_mul, X.finrank_Θ (a.nsmul z), Torus.vol_nsmul j, Fintype.card_sum]; ring

theorem exists_ratios {P : QPlace} (X : Scheme A Λ P.p P.Res) (h : A.Ample Λ H) {k : ℕ} (z : 0 < k) {u} (i : IsUnit u)
    (st : ∀ g ∈ X.Θ H, ∃ f ∈ X.Θ H, f 0 = u * (g 0).map (iterateFrobenius _ P.p k)) :
    ∃ S : Submodule P.Res (MvPowerSeries ι P.Res), S ≤ .span P.Res {f ∈ S | f.map (iterateFrobenius _ P.p k) = f} ∧
      ∃ g ∈ X.Θ H, IsUnit (g 0) ∧ ∀ z, z ∈ S ↔ ∃ f ∈ X.Θ H, f 0 = z * g 0 := by
  let N := (X.Θ H).map (LinearMap.proj 0)
  have l := span_fixed (Nat.one_lt_pow z.ne' P.prime.one_lt) (iterateFrobenius_def P.p k) P.p (dvd_pow_self _ z.ne') P.exists_pow_eq_self (S := N)
    ⟨⟨fun f => u * f.map (iterateFrobenius _ P.p k), by simp [mul_add]⟩, by simp [smul_eq_C_mul, mul_left_comm]⟩
    (fun _ _ e => MvPowerSeries.ext fun d => (iterateFrobenius P.Res P.p k).injective (congrArg (coeff d) (i.mul_left_cancel e)))
    ((Module.Finite.iff_fg.1 (X.finite_Θ h)).map _) (by rintro _ ⟨g, m, rfl⟩; exact st g m)
  obtain ⟨f, m, v⟩ := X.exists_unit h {0}
  obtain ⟨_, ⟨⟨g, m, rfl⟩, e⟩, n⟩ := Set.not_subset.1 fun h => ((v 0 (by simp)).map constantCoeff).ne_zero
    ((Submodule.span_le (p := (coeff 0).ker)).2 h (l ⟨f, m, rfl⟩))
  have v : IsUnit (g 0) := isUnit_iff_constantCoeff.2 (Ne.isUnit n)
  refine ⟨N.comap (.mulRight _ (g 0)), ?_, g, m, v, fun _ => .rfl⟩
  refine (Submodule.map_le_map_iff_of_injective (f := .mulRight P.Res (g 0)) v.mul_left_injective ..).1 ((Submodule.map_comap_le ..).trans (l.trans (Submodule.span_le.2 ?_)))
  rintro f ⟨m, h⟩
  obtain ⟨f, rfl⟩ := exists_eq_mul_left_of_dvd (v.dvd (a := f))
  refine ⟨f, Submodule.subset_span ⟨m, v.mul_right_cancel (.trans ?_ h)⟩, rfl⟩
  exact (congrArg _ e.symm).trans (by simp [mul_left_comm])

end Tate

open Scheme Scheme.Hom Tate
variable [A.Algebraic] [Λ.IsLattice ℚ] {P : QPlace} (X : Model A Λ P)

theorem Model.exists_frequently (odd : P.p ≠ 2) {s i : ℕ} (pos : 0 < s) (scalar : (P.p ^ i • Hom.id X.fibre).germ = .pow (P.p ^ s))
    {L : ℕ → Submodule ℤ V} [∀ j, (L j).IsLattice ℚ] (le : ∀ j, Λ ≤ L j) (ge : ∀ j, LeAt P.p (L j) Λ) (Y : ∀ j, Model A (L j) P) (log : ∀ j, (Y j).log = X.log)
    {H : ℕ → Matrix ι ι ℂ} (amp : ∀ j, A.Ample (L j) (H j)) {C} (vol : ∀ j, A.vol (L j) (H j) = C) {I : Type} [Finite I] (e : I → A.Hom A)
    (st : ∀ j k, ∀ a ∈ L j, (e k).map a ∈ L j) (amp' : ∀ j k, A.Ample (L j) ((e k).cls (H j))) {C' : I → ℝ}
    (vol' : ∀ j k, A.vol (L j) ((e k).cls (H j) + H j) = C' k) :
    ∃ i, ∃ᶠ j in atTop, ∃ φ : (Y i).fibre.Hom (Y j).fibre, (∀ d : (Y i).fibre.State, d (φ.sys (H j)) = d ((Y i).fibre.Θ (H i))) ∧
      ∀ k a b, φ.addr (toTame _ _ a) = toTame _ _ b → φ.addr (toTame _ _ ((e k).map a)) = toTame _ _ ((e k).map b) := by
  classical
  have law (j) : (Y j).fibre.law.add = X.fibre.law.add := by
    obtain ⟨ψ, x⟩ := X.exists_extends (Y j) (.id A) (le j)
    have := ψ.isHom
    simp only [Law.IsHom, x.germ_eq_id (log j), Germ.id_comp, Law.sum] at this
    rw [show Germ.pair (.proj .inl) (.proj .inr) = (.id : Germ (ι ⊕ ι) _ P.ring) by ext1 i; cases i <;> rfl, Germ.comp_id] at this
    exact congrArg (Germ.map P.res) this.symm
  choose ε ext using fun j k => (Y j).exists_extends (Y j) (e k) (st j k)
  have same (j k) : (ε j k).germ = (ε 0 k).germ := Germ.map_injective P.ring.subtype_injective <| Germ.comp_cancel X.isUnit_jacobian <| by
    have h (j) := (ext j k).log
    simp only [log] at h; rw [h, h]
  obtain ⟨t, z, σ, f, fr, fix, fl, fa, fe⟩ := P.exists_fixing (X.eventually_frobenius.and ((eventually_fix P.K).and
    ((eventually_all.2 fun i => (X.log_field i).eventually_fixed).and ((P.eventually_fixed X.overNumberField_add).and
      (eventually_all.2 fun k => P.eventually_fixed (ext 0 k).overNumberField))))) s
  obtain ⟨c, φ, cls, addr, germ, -⟩ := fr _ f
  have rel {a} (m : Λ.mkQ a ∈ tame Λ P.p) : c.Rel a ((P.p ^ i) ^ t • a) := by
    rw [ext_germ (germ.trans (pow_germ scalar t).symm), ← one_def, smul_pow, one_pow, nsmul_addr] at addr
    exact congr(($addr ⟨_, m⟩).1).symm
  have semi (j) : ∃ d : A.Conjugate (L j) σ A (L j), d.cls (H j) = H j := by
    obtain ⟨L', d, _, e⟩ := c.exists_level (L j)
    obtain ⟨l, r, -⟩ := c.compat d (le j)
    have iff {a b} (h : c.Rel a b) : a ∈ L j ↔ b ∈ L' := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.Quotient.mk_eq_zero, ← d.addr.map_eq_zero_iff]; exact Eq.congr_left (r a b h)
    obtain rfl : L' = L j := Submodule.ext fun b => by
      refine ⟨fun m => ?_, fun m => ?_⟩
      · obtain ⟨a, h⟩ := (c.addr.surjective.comp Λ.mkQ_surjective) (Λ.mkQ b)
        have m := (iff h).2 m
        simpa using add_mem (le j ((Submodule.Quotient.eq _).1 (h.symm.trans (rel (ge j a m))))) (nsmul_mem m ((P.p ^ i) ^ t))
      · exact (Submodule.Quotient.mk_eq_zero _).1 (Tame.eq_zero_of_pow (j := i * t) (Tame.mem_iff.2 ((Tame.mem_iff.1 (ge j b m)).imp fun _ h => ⟨h.1, l h.2⟩))
          (by rw [pow_mul]; exact (Submodule.Quotient.mk_eq_zero L').2 ((iff (rel (ge j b m))).1 m)))
    exact ⟨d, e ▸ cls _ (amp j).rational⟩
  choose d hd using semi
  choose u iu hu using fun j => (Y j).exists_semilinear (d j) f (fun x m => by rwa [fix x m]) (log j ▸ Germ.ext fl) (amp j) (hd j)
  choose S span g mg ug mem using fun j => exists_ratios (Y j).fibre (amp j) (mul_pos pos z) (iu j) (hu j)
  have rat (j) : Ratios ((Y j).fibre.Θ (H j)) 0 (S j) := ⟨_, mg j, ug j, fun z => (mem j z).1⟩
  obtain ⟨i, h⟩ := Tate.exists_frequently (Nat.one_lt_pow (mul_pos pos z).ne' P.prime.one_lt) (iterateFrobenius_def P.p _) X.fibre.law
    (fun k => (ε 0 k).germ.map P.res) S ((3 ^ Fintype.card ι * C) ^ 2) C C' (fa _ f) (fe · _ f) span
    (fun j i => by
      obtain ⟨f, m, a, b⟩ := (Y j).fibre.exists_coords (amp j) 0 i
      obtain ⟨z, e⟩ := exists_eq_mul_left_of_dvd ((ug j).dvd (a := f 0))
      have o : constantCoeff z = 0 := by simpa [e, ((ug j).map constantCoeff).ne_zero] using a
      refine ⟨constantCoeff (g j 0) • z, Submodule.smul_mem _ _ ((mem j z).2 ⟨f, m, e⟩), by simp [o], fun k => ?_⟩
      have := (mem_deep_two.1 (mul_mem_deep (mem_deep_one.2 o) (mem_deep_one (f := g j 0 - .C (constantCoeff (g j 0))) |>.2 (by simp)))).2 k
      rw [mul_sub, ← e, map_sub, sub_eq_zero, b, coeff_mul_C] at this
      simpa [mul_comm] using this.symm)
    (fun j => vol j ▸ (rat j).small (amp j)) (fun j => by simpa only [law, Torus.vol_nsmul, vol, Nat.cast_ofNat] using (rat j).small_law (amp j)) fun j k => by
      obtain ⟨u, i, l, -⟩ := ((ext j k).pulls (amp j)).map P.res
      rw [← vol' j k, ← same j]
      exact ((((rat j).pull (ε j k).addr _ 0 (map_zero _)).mul (rat j)).below
        (((Below.of_smul_le i (l (amp' j k))).mul (.refl _)).trans (.of_le ((Y j).fibre.mul_le (amp' j k) (amp j))))).small ((amp' j k).add (amp j))
  refine ⟨i, h.mono fun j ⟨ψ, un, hom, comm, eq⟩ => ?_⟩
  obtain ⟨v, hv⟩ := exists_eq_mul_left_of_dvd (((ug j).map ψ.pull).dvd (a := g i 0))
  obtain ⟨φ, rfl, states⟩ := exists_hom_of_germ (X := (Y i).fibre) (Y := (Y j).fibre) (ψ := ψ) (u := v) (amp i) (amp j)
    (fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, mul_nsmul, map_Θ, ← (Y j).mul_self ((amp j).nsmul (by positivity)) odd, mapSys_mul, pow_mul, sq]; exact mul_le_mul' ih ih)
    (by simpa only [Law.IsHom, Law.sum, law] using hom) (LeftInverse.injective (g := ψ.inv.pull) fun _ => by rw [← Germ.comp_pull, Germ.comp_inv un, Germ.id_pull])
    (left_ne_zero_of_mul (hv ▸ (ug i).ne_zero))
    (fun f m => by
      obtain ⟨z, e⟩ := exists_eq_mul_left_of_dvd ((ug j).dvd (a := f 0))
      rw [e, map_mul, mul_left_comm, ← hv]; exact (mem i _).1 (eq.le ⟨z, (mem j z).2 ⟨f, m, e⟩, rfl⟩))
    fun f m => by
      obtain ⟨z, e⟩ := exists_eq_mul_left_of_dvd ((ug i).dvd (a := f 0))
      obtain ⟨z, m, rfl⟩ := eq.ge ((mem i z).2 ⟨f, m, e⟩)
      exact ((mem j z).1 m).imp fun _ h => ⟨h.1, by rw [h.2, map_mul, mul_left_comm, ← hv]; exact e⟩
  refine ⟨φ, states, fun k a b h => ?_⟩
  have : ((ε j k).map P.res).comp φ = φ.comp ((ε i k).map P.res) := ext_germ (by simp only [comp_germ, map_germ, same j, same i, comm])
  rw [← (ext i k).is, ← (ext j k).is, ← h]; exact congr(($this).addr _).symm

end SteinbergForms.Abelian
