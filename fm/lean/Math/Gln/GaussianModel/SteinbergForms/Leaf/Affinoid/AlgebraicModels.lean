import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.BoundedDenominators
import Gln.GaussianModel.SteinbergForms.Local.Residue.JetsNearBase

noncomputable section

namespace SteinbergForms.Leaf.Rigid

open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl Coef)
open Filter
open scoped NNReal Topology

variable [SteinbergRankThree.Datum] {S ι : Type} {𝕜 : Coef} {Y V : Set S} {A B : Subalgebra 𝕜.int (S → Cl)} {T : Set (S → Cl)} {d f : S → Cl} {g : ι → S → Cl} {c : ℝ≥0}

variable (A) in
def ev (z : S) : A →ₐ[𝕜.int] Cl := (Pi.evalAlgHom _ _ z).comp A.val

@[simp] theorem ev_apply (z a) : ev A z a = a.1 z := rfl

variable (Y A) in
def null : Ideal A := ⨅ z ∈ Y, RingHom.ker (ev A z)

@[simp] theorem mem_null {a} : a ∈ null Y A ↔ ∀ z ∈ Y, a.1 z = 0 := by simp [null]

variable (A T) in
def join := A ⊔ Algebra.adjoin 𝕜.int T

theorem le_join : A ≤ join A T := le_sup_left

theorem mem_join (h : f ∈ T) : f ∈ join A T := Algebra.mem_sup_right (Algebra.subset_adjoin h)

theorem join_le (l : A ≤ B) (h : ∀ f ∈ T, f ∈ B) : join A T ≤ B := sup_le l (Algebra.adjoin_le h)

variable (Y A) in
structure Full : Prop where
  fg : A.FG
  point (φ : A →ₐ[𝕜.int] Cl) : (∀ a, ‖φ a‖₊ ≤ 1) → (∀ a ∈ null Y A, φ a = 0) → ∃ z ∈ Y, ∀ a, φ a = a.1 z

variable (Y A) in
structure Model : Prop extends Full Y A where
  le : A ≤ integralFunctions₃ 𝕜 Y

namespace Full

variable (h : Full Y A)
include h

theorem finiteType : Algebra.FiniteType 𝕜.int A := A.fg_iff_finiteType.1 h.fg

theorem noetherian : IsNoetherianRing A := have := h.finiteType; Algebra.FiniteType.isNoetherianRing 𝕜.int A

theorem extend (i : T.Finite) (a : d ∈ frac A) (b : d⁻¹ ∈ frac (join A T)) (k : ∀ t ∈ T, ∃ g ∈ frac A, ∀ z, d z ≠ 0 → t z * d z = g z) :
    Full {z ∈ Y | d z ≠ 0} (join A T) := by
  refine ⟨h.fg.sup (Subalgebra.fg_def.2 ⟨T, i, rfl⟩), fun φ l o => ?_⟩
  obtain ⟨z, m, e⟩ := h.point (φ.comp (Subalgebra.inclusion le_join)) (fun _ => l _) fun a m => o _ (mem_null.2 fun z k => mem_null.1 m z k.1)
  have key {a c b} (u : a ∈ A) (v : c ∈ A) (w : b ∈ join A T) (k : ∀ y, d y ≠ 0 → b y * c y = a y) : φ ⟨b, w⟩ * c z = a z := by
    have := o (⟨b, w⟩ * ⟨c, le_join v⟩ - ⟨a, le_join u⟩) (mem_null.2 fun y m => sub_eq_zero.2 (k y m.2))
    rw [map_sub, map_mul, sub_eq_zero] at this
    exact (congrArg _ (e ⟨c, v⟩).symm).trans (this.trans (e ⟨a, u⟩))
  have p : d z ≠ 0 := fun e => by
    obtain ⟨⟨i, a⟩, j, b⟩ := And.intro a b
    simpa [e] using (key (ell_pow_mem (j + i)) a b fun y p => by simp [field, pow_add]).symm
  suffices join A T ≤ (AlgHom.equalizer φ (ev _ z)).map (Subalgebra.val _) from ⟨z, ⟨m, p⟩, fun a => let ⟨_, m, e⟩ := this a.2; Subtype.ext e ▸ m⟩
  refine join_le (fun a m => ⟨⟨a, le_join m⟩, e ⟨a, m⟩, rfl⟩) fun t m => ⟨⟨t, mem_join m⟩, ?_, rfl⟩
  obtain ⟨g, b, k⟩ := k t m
  obtain ⟨i, a, b⟩ := ((eventually_frac a).and (eventually_frac b)).exists
  simpa [← k z p, p, mul_left_comm _ (t z)] using key b a (mem_join m) fun y p => by simp [← k y p, mul_left_comm]

theorem model (l : V ⊆ Y) (i : A ≤ integralFunctions₃ 𝕜 V) (k : ∀ z ∈ Y, (∀ a ∈ A, ‖a z‖₊ ≤ 1) → z ∈ V) : Model V A :=
  ⟨⟨h.fg, fun φ b o => (h.point φ b fun a m => o a (mem_null.2 fun z k => mem_null.1 m z (l k))).imp fun z ⟨m, e⟩ =>
    ⟨k z m fun a m => (congrArg _ (e ⟨a, m⟩)).ge.trans (b _), e⟩⟩, i⟩

theorem uniform : ∃ c > (0 : ℝ≥0), ∀ f ∈ frac A, (∀ z ∈ Y, (∀ a ∈ A, ‖a z‖₊ ≤ 1) → ‖f z‖₊ ≤ c) → ∃ a ∈ A, ∀ z ∈ Y, f z = a z := by
  have := h.finiteType
  obtain ⟨c, k⟩ := Rigid.uniform 𝕜 (I := null Y A) fun a ⟨n, m⟩ => mem_null.2 fun z k => eq_zero_of_pow_eq_zero (n := n) (mem_null.1 m z k)
  refine ⟨_, pow_pos inv_ell_pos c, fun f ⟨m, a⟩ l => ?_⟩
  obtain ⟨b, e⟩ := k ⟨_, a⟩ (m + c) fun φ b o => by
    obtain ⟨z, u, e⟩ := h.point φ b o
    grw [e, pow_add, ← l z u fun a m => by simpa [e] using b ⟨a, m⟩]; simp
  refine ⟨b, b.2, fun z u => mul_left_cancel₀ (a := (ℓ : Cl) ^ (m + c)) (by simp) ?_⟩
  have e : ℓ ^ c * (ℓ ^ m * f z) - ℓ ^ (m + c) * b.1 z = 0 := mem_null.1 e z u
  linear_combination e

theorem adjoin (i : T.Finite) (k : ∀ t ∈ T, t ∈ frac A) : Full Y (join A T) := by
  simpa using h.extend i (d := 1) (one_mem _) (by simp) fun t m => ⟨t, k t m, by simp⟩

end Full

namespace Model

variable (h : Model Y A)
include h

theorem frac_le : frac A ≤ hull Y A := le_near (frac_le_bdd (h.le.trans integralFunctions_le_boundedFunctions))

theorem le_near : A ≤ near Y A := Rigid.le_near (h.le.trans integralFunctions_le_boundedFunctions)

theorem le_hull : A ≤ hull Y A := le_frac.trans h.frac_le

theorem subset (k : Full V (join A T)) (l : V ⊆ Y) : Model {z ∈ V | ∀ t ∈ T, ‖t z‖₊ ≤ 1} (join A T) :=
  k.model (fun _ => And.left) (join_le (fun _ a z m => h.le a z (l m.1)) fun t a _ m => m.2 t a) fun _ m b => ⟨m, fun t m => b t (mem_join m)⟩

theorem adjoin (i : T.Finite) (k : ∀ t ∈ T, t ∈ frac A ⊓ integralFunctions₃ 𝕜 Y) : Model Y (join A T) :=
  ⟨h.toFull.adjoin i fun t m => (k t m).1, join_le h.le fun t m => (k t m).2⟩

theorem dense : ∃ c > (0 : ℝ≥0), ∀ f ∈ hull Y A, (∀ z ∈ Y, ‖f z‖₊ ≤ c) → f ∈ near Y A := h.uniform.imp fun c ⟨p, k⟩ => ⟨p, fun f m l => ⟨m.1, fun ε o => by
  obtain ⟨g, a, b⟩ := m.2 _ (lt_min o p)
  simp only [le_min_iff] at b
  obtain ⟨a, m, e⟩ := k g a fun z m _ => (le_iff (b z m).2).1 (l z m)
  exact ⟨a, m, fun z m => e z m ▸ (b z m).1⟩⟩⟩

theorem approx (m : f ∈ hull Y A) (N : ℕ) : ∃ g ∈ frac A, ∃ e ∈ near Y A, g = f + ℓ ^ N * e := by
  obtain ⟨c, p, k⟩ := h.dense
  obtain ⟨g, a, l⟩ := m.2 _ (mul_pos (pow_pos inv_ell_pos N) p)
  refine ⟨g, a, _, k _ (mul_mem (pow_mem (const_hull (c := (ℓ : Cl)⁻¹) (by simp)) N) (sub_mem (h.frac_le a) m)) fun z m => ?_, by ext; simp⟩
  simpa [le_inv_mul_iff₀ (pow_pos ell_pos N)] using flip_le (l z m)

theorem exists_one [Fintype ι] (k : ∀ i, g i ∈ hull Y A) (p : 0 < c) (l : ∀ z ∈ Y, ∃ i, c ≤ ‖g i z‖₊) :
    ∃ u : ι → S → Cl, (∀ i, u i ∈ hull Y A) ∧ ∀ z ∈ Y, ∑ i, u i z * g i z = 1 := by
  obtain ⟨N, o⟩ := NNReal.exists_pow_lt_of_lt_one p inv_ell_lt
  choose G a e b E using fun i => h.approx (k i) N
  have u := const_frac (A := A) (c := (ℓ : Cl)⁻¹) (by simp)
  obtain ⟨_, -, U⟩ := (h.toFull.adjoin (Set.finite_range _) (Set.forall_mem_range.2 fun i => mul_mem (pow_mem u N) (a i))).uniform
  obtain ⟨x, m, X⟩ := U _ (frac_mono le_join u) fun z m B => by
    obtain ⟨i, l⟩ := l z m
    refine absurd ((le_iff (a := G i z) ?_).1 ?_) (o.trans_le l).not_ge
    · simpa [E, field] using uniformLimits_le_integralFunctions h.le (b i) z m
    · simpa [← le_div_iff₀' (pow_pos ell_pos N)] using B _ (mem_join ⟨i, rfl⟩)
  let I : Ideal (hull Y A) := .span (.range fun i => ⟨_, k i⟩)
  let π := Ideal.Quotient.mkₐ 𝕜.int I
  let C := ((π.comp (Subalgebra.inclusion near_le_hull)).range.comap π).map (hull Y A).val
  obtain ⟨x, ⟨y, e⟩, rfl⟩ : x ∈ C := join_le (B := C) (fun a m => ⟨⟨a, h.le_hull m⟩, ⟨⟨a, h.le_near m⟩, rfl⟩, rfl⟩) (Set.forall_mem_range.2 fun i =>
    ⟨⟨_, h.frac_le (mul_mem (pow_mem u N) (a i))⟩, ⟨⟨_, b i⟩, (Ideal.Quotient.eq.2 <| I.mem_of_dvd ⟨⟨_, h.frac_le (pow_mem u N)⟩, by
      ext; simp [E, field]⟩ (Ideal.subset_span ⟨i, rfl⟩)).symm⟩, rfl⟩) m
  obtain ⟨v, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 (Ideal.Quotient.eq.1 e.symm)
  have s (z) (m : z ∈ Y) : ‖ℓ * y.1 z‖₊ ≤ (ℓ : ℝ≥0)⁻¹ := by simpa [field] using uniformLimits_le_integralFunctions h.le y.2 z m
  have w := inv_near (sub_mem (one_mem _) (mul_mem (natCast_mem _ ℓ) y.2)) inv_ell_lt (by simpa using s)
  refine ⟨_, fun i => mul_mem (near_le_hull (mul_mem w (natCast_mem _ ℓ))) (v i).2, fun z m => ?_⟩
  have e : ∑ i, (v i).1 z * g i z = (ℓ : Cl)⁻¹ - y.1 z := by simpa [X z m] using congr(($e).1 z)
  have : 1 - ℓ * y.1 z ≠ 0 := sub_ne_zero.2 fun e => by simpa [← e] using (s z m).trans_lt inv_ell_lt
  simp [mul_assoc, ← Finset.mul_sum, e]; field_simp

theorem inv_mem (k : f ∈ hull Y A) (p : 0 < c) (l : ∀ z ∈ Y, c ≤ ‖f z‖₊) : f⁻¹ ∈ hull Y A :=
  let ⟨_, m, e⟩ := h.exists_one (fun _ : Unit => k) p (by simpa); near_congr (m ()) fun z m => eq_inv_of_mul_eq_one_left (by simpa using e z m)

theorem sep [Finite ι] (a : f ∈ hull Y A) (b : ∀ i, g i ∈ hull Y A) (p : 0 < c) (l : ∀ z ∈ Y, c ≤ ‖f z‖₊ ∨ ∃ i, c ≤ ‖g i z‖₊) (v : V = {z ∈ Y | ∀ i, ‖g i z‖₊ ≤ ‖f z‖₊}) :
    ∃ B, Model V B ∧ A ≤ B ∧ B ≤ near V (join A (.range (g · / f))) := by
  have := Fintype.ofFinite ι
  have s {z} (m : z ∈ V) := v.le m
  have k {z} (m : z ∈ Y) (k : ∀ i, ‖g i z‖₊ ≤ ‖f z‖₊) : c ≤ ‖f z‖₊ := (l z m).elim id fun ⟨i, l⟩ => l.trans (k i)
  have n {z} (m : z ∈ V) : f z ≠ 0 := nnnorm_pos.1 (p.trans_le (k (s m).1 (s m).2))
  set C := near V (join A (.range (g · / f)))
  have L : near Y A ≤ C := (near_subset fun _ m => (s m).1).trans (near_mono le_join)
  have r (i) : g i / f ∈ C := mem_near (mem_join ⟨i, rfl⟩) (mem_bdd fun z m => (nnnorm_div ..).trans_le (div_le_one_of_le₀ ((s m).2 i) zero_le))
  obtain ⟨u, U, e⟩ := h.exists_one (g := (Option.elim · f g)) (Option.rec a b) p (by simpa [Option.exists])
  replace U (i) : u i ∈ frac C := frac_mono L <| by
    obtain ⟨g, a, e, b, rfl⟩ := h.approx (U i) 0
    simpa using sub_mem (frac_mono h.le_near a) (le_frac b)
  obtain ⟨N, o, w⟩ := ((eventually_pow_lt inv_ell_lt 1 p).and (eventually_frac (add_mem (U none) (sum_mem (t := .univ) fun i _ => mul_mem (U (some i)) (le_frac (r i)))))).exists
  rw [mul_one] at o
  replace w : ℓ ^ N / f ∈ C := near_congr w fun z m => eq_div_of_mul_eq (n m) (by simpa [mul_assoc, add_mul, Finset.sum_mul, n m] using e z (s m).1)
  obtain ⟨F, a, e, x, X⟩ := h.approx a (N + 1)
  choose G b d y E using fun i => h.approx (b i) (N + 1)
  have small {f F e : S → Cl} {z} (m : z ∈ Y) (x : e ∈ near Y A) (X : F = f + ℓ ^ (N + 1) * e) : ‖f z - F z‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ (N + 1) := by
    simpa [X, field] using uniformLimits_le_integralFunctions h.le x z m
  have I := inv_near (add_mem (one_mem _) (mul_mem (natCast_mem _ ℓ) (mul_mem w (L x)))) inv_ell_lt fun z m => by
    have := uniformLimits_le_integralFunctions (join_le (fun a i z m => h.le i z (s m).1) (Set.forall_mem_range.2 fun i z m =>
      (nnnorm_div ..).trans_le (div_le_one_of_le₀ ((s m).2 i) zero_le))) (mul_mem w (L x)) z m
    simpa [field] using this
  have key {t} (i : t / f ∈ C) : t / F ∈ C := near_congr (mul_mem i I) fun z m => by
    have := n m
    simp only [Pi.mul_apply, Pi.inv_apply, Pi.div_apply, ← div_eq_mul_inv, div_div]; congr 1; simp [X, field, pow_succ']
  refine ⟨join A (insert (ℓ ^ N / F) (.range (G · / F))), ?_, le_join, join_le (h.le_near.trans L) (Set.forall_mem_insert.2 ⟨key w, Set.forall_mem_range.2 fun i =>
    key (near_congr (add_mem (r i) (mul_mem (natCast_mem _ ℓ) (mul_mem w (L (y i))))) fun z _ => by simp [E]; ring)⟩)⟩
  convert h.subset (h.extend (T := insert (ℓ ^ N / F) (.range (G · / F))) (Set.toFinite _) a ⟨N, mem_join (.inl (div_eq_mul_inv ..).symm)⟩
    (Set.forall_mem_insert.2 ⟨⟨_, ell_pow_mem N, fun _ => div_mul_cancel₀ _⟩, Set.forall_mem_range.2 fun i => ⟨_, b i, fun _ => div_mul_cancel₀ _⟩⟩)) (fun _ => And.left) using 1
  ext z; simp only [v, Set.mem_ofPred_eq, and_assoc]
  refine and_congr_right fun m => (perturb (small m x X) (fun i => small m (y i) (E i)) (pow_lt_pow_right_of_lt_one₀ inv_ell_pos inv_ell_lt N.lt_succ_self)
    fun l => o.le.trans (k m l)).trans ?_
  by_cases e : F z = 0 <;> simp [e, div_le_one]

end Model

end SteinbergForms.Leaf.Rigid
