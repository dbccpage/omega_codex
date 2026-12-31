import Gln.GaussianModel.Varieties.Fibre.Cubic.BoundedFamily

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Fibre
open RamanujanBound RamanujanBound.Variety Function Finset CategoryTheory Filter Topology TensorProduct
open Jets (rlen)

variable {k σ : Type} [Field k] {X : Variety k} (x : X.System σ) (y z : σ)

def origin : Ideal X.A := .span (x.val '' {y}ᶜ)

instance : X.Homog (origin x y) := homog_span _ (Set.forall_mem_image.2 fun j _ => ⟨_, x.mem j⟩)

structure IsCubic : Prop where
  domain : IsDomain X.A
  ne : x.val z ≠ 0
  cube {j} : j ≠ y → x.val z ∣ x.val j ^ 3
  regular {f} : x.val z ∣ x.val y * f → x.val z ∣ f
  neg {b : ℤ} : b < 0 → X.deg (b • x.deg) = ⊥
  finrank {b : ℤ} : 3 ≤ b → Module.finrank k (X.deg (b • x.deg)) = 3 * b
  mem_pow {n : ℕ} {f} : f ∈ X.deg ((n : ℤ) • x.deg) → f ∈ Ideal.span (.range x.val) ^ n
  point : ∃ o : X.A →ₐ[k] k, o (x.val y) = 1 ∧ origin x y ≤ RingHom.ker o ∧ ∀ n : ℕ, ∀ f ∈ X.deg ((n : ℤ) • x.deg), f - o f • x.val y ^ n ∈ origin x y
  field : ∃ D : Derivation k X.A X.A, (∀ g, ∀ f ∈ X.deg g, D f ∈ X.deg (g + x.deg)) ∧
    ∀ φ : X.A →ₐ[k] k, φ (x.val z) ≠ 0 → ∃ τ ∈ X.deg x.deg, φ τ = 0 ∧ φ (D τ) ≠ 0

variable {x y z} {Λ : ℕ → Type} [∀ t, Ring (Λ t)] [∀ t, Algebra k (Λ t)] [∀ t, BigLength (Λ t)] {𝒰 : Ultrafilter ℕ} {E F G : Fam x Λ 𝒰} {ε : ℝ}

namespace Fam

variable (y z E) in
structure Deep : Prop where
  inj (t) : Injective (E.mul z t).hom
  dvd {t} {m n : E.obj t} : x.val z • n = x.val y • m → ∃ w : E.obj t, x.val z • w = m

theorem short_mul (i : ∀ t, Injective (E.mul z t).hom) : Short (E.tw (-1)) E (coker (E.mul z)) := fun t => short_of_injective _ (i t)

theorem dim_quot (i : ∀ t, Injective (E.mul z t).hom) (b) : (coker (E.mul z)).dim b = E.dim b - E.dim (b - 1) := by
  simp [(short_mul i).dim b, sub_eq_add_neg]

theorem smul_quot (t) (m : (coker (E.mul z)).obj t) : x.val z • m = 0 := by
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨m, rfl⟩

theorem Deep.null (h : E.Deep y z) (b) : (coker (E.mul z)).null y b = 0 := by
  refine (le_of_tendsto' (lim_null ..) fun t => (realLength_bot fun m e => ?_).le).antisymm (null_nonneg ..)
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
  obtain ⟨n, e⟩ := (Submodule.Quotient.mk_eq_zero _).1 e.2
  exact (Submodule.Quotient.mk_eq_zero _).2 (h.dvd e)

end Fam

open Fam
variable (H : IsCubic x y z) (Q : Vals k Λ 𝒰)
include H

variable (x y) in
def skyscraperRep (t : ℕ) := (X.O.quot (origin x y)).times (Λ t) (Q.obj t)

namespace IsCubic

theorem range_tmul (t) (n : ℕ) : ∃ f : Q.obj t →ₗ[Λ t] skyscraperRep x y Q t, Injective f ∧
    f.range = piece x _ n ∧ ∀ q, f q = (origin x y).mkQ (x.val y ^ n) ⊗ₜ[k] q := by
  obtain ⟨o, one, l, e⟩ := H.point
  refine ⟨⟨⟨fun q => (origin x y).mkQ (x.val y ^ n) ⊗ₜ[k] q, tmul_add _⟩, fun _ _ => rfl⟩, fun a b h => ?_, le_antisymm ?_ fun m h => ?_, fun _ => rfl⟩
  · have : o (x.val y ^ n) • a = o (x.val y ^ n) • b :=
      congrArg (TensorProduct.lift (LinearMap.lsmul k (Q.obj t) ∘ₗ (Ideal.Quotient.liftₐ _ o l).toLinearMap)) h
    simpa [one] using this
  · rintro _ ⟨q, rfl⟩
    exact Mod.tmul_mem_times (M := X.O.quot (origin x y)) ⟨_, by simpa using X.pow_mem (x.mem y) n, rfl⟩ q
  · refine Mod.times_induction (M := X.O.quot (origin x y)) h ?_ fun _ _ => add_mem
    rintro _ ⟨f, h, rfl⟩ q
    exact ⟨o f • q, (smul_tmul ..).symm.trans (congrArg (· ⊗ₜ[k] q) ((Submodule.Quotient.eq _).2 (e n f h)).symm)⟩

abbrev skyscraperFamily : Fam x Λ 𝒰 := .ofLE x (skyscraperRep x y Q) fun b => ⟨1, Q, fun t => by
  obtain n | n := b
  · obtain ⟨f, -, e, -⟩ := H.range_tmul Q t n
    simpa using (moduleLength_mono e.ge).trans (moduleLength_range_le f)
  · refine (moduleLength_mono (A := piece x (skyscraperRep x y Q t) _) (B := ⊥) fun m h => Mod.times_induction (M := X.O.quot (origin x y)) h ?_ fun _ _ => add_mem).trans (by simp)
    rintro _ ⟨f, h, rfl⟩ q
    simp [show f = 0 from (H.neg (Int.negSucc_lt_zero n)).le h]⟩

theorem len_skyscraperFamily (t) {b : ℤ} (h : 0 ≤ b) : len x ((H.skyscraperFamily Q).obj t) b = rlen (Λ t) (Q.obj t) := by
  lift b to ℕ using h
  obtain ⟨f, i, e, -⟩ := H.range_tmul Q t b
  exact (relLength_eq e.symm).trans (congrArg _ (moduleLength_congr (LinearEquiv.ofInjective f i).symm))

theorem dim_skyscraperFamily {b : ℤ} (h : 0 ≤ b) : (H.skyscraperFamily Q).dim b = limUnder 𝒰 fun t => rlen (Λ t) (Q.obj t) :=
  ((H.skyscraperFamily Q).lim_dim b |>.congr fun t => H.len_skyscraperFamily Q t h).limUnder_eq.symm

theorem null_skyscraperFamily {b : ℤ} (h : 0 ≤ b) : (H.skyscraperFamily Q).null y b = 0 := by
  have := (H.skyscraperFamily Q).dim_eq_null y b fun t m hm => by
    lift b to ℕ using h
    obtain ⟨f, -, e, hf⟩ := H.range_tmul Q t b
    obtain ⟨g, -, e', hg⟩ := H.range_tmul Q t (b + 1)
    obtain ⟨q, rfl⟩ := e'.ge hm
    exact ⟨f q, e.le ⟨q, rfl⟩, by rw [hf, hg, pow_succ']; rfl⟩
  linarith [H.dim_skyscraperFamily Q h, H.dim_skyscraperFamily Q (b := b + 1) (by omega)]

variable [X.Projective]

theorem deep_free : (Q.free x).Deep y z := by
  have := H.domain
  refine ⟨fun t => smul_right_injective (X.A ⊗[k] Q.obj t) H.ne, fun {t m n} e => ?_⟩
  let B := Module.Free.chooseBasis X.A (X.A ⊗[k] Q.obj t)
  choose w e using fun i => H.regular (f := B.repr m i) ⟨B.repr n i, by simpa using congr(B.repr $e.symm i)⟩
  exact ⟨(B.repr m).sum fun i _ => w i • B i, .trans (by simp [Finsupp.sum, smul_sum, smul_smul, ← e, Finsupp.linearCombination_apply]) (B.linearCombination_repr m)⟩

theorem dim_free {b : ℤ} (h : 3 ≤ b) : (Q.free x).dim b = 3 * b * limUnder 𝒰 fun t => rlen (Λ t) (Q.obj t) :=
  (((tendsto_nhds_limUnder Q.bdd).const_mul (3 * b : ℝ)).congr fun t => .symm <| (congrArg ENNReal.toReal (mlen_piece_times_eq_finrank_mul Q t b)).trans <| by
    simp [rlen, show (Module.finrank k (X.deg (b • x.deg)) : ℝ) = 3 * b from mod_cast H.finrank h]).limUnder_eq

theorem tame_free {b : ℤ} {n : ℕ} (h : n + 4 ≤ b) : (coker ((Q.free x).mul z)).Tame y b n 0 := fun i l => by
  simp (disch := omega) only [(H.deep_free Q).null, dim_quot (H.deep_free Q).inj, H.dim_free]
  exact ⟨le_rfl, by push_cast; linarith⟩

variable [Fintype σ] [LinearOrder σ]

theorem defect_free {b : ℤ} (h : Fintype.card σ + 4 ≤ b) : (Q.free x).defect b ≤ 0 :=
  (Fam.defect_le_quot (H.deep_free Q).inj b).trans (by simpa using (H.tame_free Q h).defect_le b (by omega))

theorem defect_skyscraperFamily_nonpos {b : ℤ} (h : 0 ≤ b) : (H.skyscraperFamily Q).defect b ≤ 0 := by
  have : (H.skyscraperFamily Q).Tame y (b + Fintype.card σ) (Fintype.card σ) 0 := fun i l => by simp (disch := omega) [H.null_skyscraperFamily, H.dim_skyscraperFamily]
  simpa using this.defect_le b (by omega)

end IsCubic

variable [X.Projective] [Fintype σ] [LinearOrder σ] {ν : Fam x Λ 𝒰 → ℝ} {L : ℕ} (T : IsTest ν L)
include T

theorem skyscraper_twist_add_of_exact {P Q R : Vals k Λ 𝒰} (h : ∀ t, ∃ (u : P.obj t →ₗ[Λ t] Q.obj t) (v : Q.obj t →ₗ[Λ t] R.obj t), Injective u ∧ Exact u v ∧ Surjective v) :
    ν ((H.skyscraperFamily Q).tw L) = ν ((H.skyscraperFamily P).tw L) + ν ((H.skyscraperFamily R).tw L) := by
  refine sub_eq_zero.1 <| (sub_add_eq_sub_sub ..).trans <| abs_nonpos_iff.1 <|
    T.additive_tw (fun t => ?_) L fun i l => ⟨H.defect_skyscraperFamily_nonpos _ (by omega), H.defect_skyscraperFamily_nonpos _ (by omega)⟩
  obtain ⟨u, v, i, e, s⟩ := h t
  exact ⟨Mod.timesMap (𝟙 _) u, Mod.timesMap (𝟙 _) v, Module.Flat.lTensor_preserves_injective_linearMap (u.restrictScalars k) i,
    Module.Flat.lTensor_exact _ (f := u.restrictScalars k) (g := v.restrictScalars k) e, LinearMap.lTensor_surjective _ (g := v.restrictScalars k) s⟩

theorem abs_sub_skyscraper_twist_le : ∃ C, ∀ (E : Fam x Λ 𝒰) ε, (∀ j ≠ y, ∀ t (m : E.obj t), x.val j • m = 0) → E.Tame y 0 (L + Fintype.card σ) ε →
    |ν E - ν ((H.skyscraperFamily (E.val (-L))).tw L)| ≤ C * ε := by
  refine ⟨(2 * 2 ^ Fintype.card σ + 2) * (2 * (2 * L + Fintype.card σ : ℕ)), fun E ε kill tame => ?_⟩
  let f (t) : (E.val (-L)).obj t →ₗ[k] E.obj t := ⟨⟨(·.1), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let g (t) := AlgebraTensorModule.lift ((origin x y).liftQ (.toSpanSingleton X.A _ (f t))
    (Ideal.span_le.2 (Set.image_subset_iff.2 fun j n => LinearMap.ext fun m => kill j n t m.1)))
  let u (t) : ((H.skyscraperFamily (E.val (-L))).tw L).obj t ⟶ E.obj t := ⟨⟨g t, fun h => Mod.times_induction (M := X.O.quot (origin x y)) h
      (by rintro _ ⟨a, h, rfl⟩ q; exact (E.obj t).smul_mem' h q.2 (by module)) fun _ _ a b => by rw [map_add]; exact add_mem a b⟩,
    fun r m => m.inductionOn (by rintro ⟨a⟩ q; exact (((E.obj t).act r).map_smul a q.1).symm) fun _ _ a b => by simp only [map_add, a, b]⟩
  have zero := (coker u).dim_eq_zero (-L) <| by
    rintro t _ ⟨m, h, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨(origin x y).mkQ 1 ⊗ₜ ⟨m, h⟩, one_smul X.A m⟩
  have grow (i : ℕ) (l : i ≤ 2 * L + Fintype.card σ) : E.dim (-L) - i * ε ≤ (image u).dim (-L + i) ∧ E.dim (-L + i) ≤ E.dim (-L) + i * ε := by
    induction i with
    | zero => simp [(Fam.short_coker u).dim, zero]
    | succ i ih =>
      obtain ⟨a, b⟩ := ih (by omega)
      obtain ⟨c, d⟩ := tame (-L + i) (by omega)
      push_cast [← add_assoc]
      constructor <;> linarith [(image u).dim_le_null y (-L + i), (Fam.short_coker u).null_le y (-L + i), E.null_nonneg y (-L + i)]
  set δ := 2 * (2 * L + Fintype.card σ : ℕ) * ε with hδ
  have small (i : ℤ) (l : -L ≤ i ∧ i ≤ L + Fintype.card σ) : (ker u).dim i ≤ δ ∧ (coker u).dim i ≤ δ := by
    obtain ⟨i, rfl⟩ := Int.le.dest l.1
    obtain ⟨a, b⟩ := grow i (by omega)
    have c := (Fam.short_ker u).dim (-L + i)
    rw [dim_tw, H.dim_skyscraperFamily _ (by omega), ← dim_val] at c
    have := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega : i ≤ 2 * L + Fintype.card σ)) tame.nonneg
    constructor <;> linarith [(Fam.short_coker u).dim (-L + i), mul_nonneg i.cast_nonneg tame.nonneg]
  have dk (i : ℤ) (l : -L ≤ i ∧ i ≤ L) := defect_le (b := i) fun j _ => (small j (by omega)).1
  have di (i : ℤ) (l : -L ≤ i ∧ i ≤ L) : (image u).defect i ≤ 2 ^ Fintype.card σ * δ := by
    have := neg_le_of_abs_le ((Fam.short_ker u).defect i).1
    rw [Fam.defect_tw] at this
    linarith [dk i l, H.defect_skyscraperFamily_nonpos (E.val (-L)) (b := i + L) (by omega)]
  have a := T.additive (Fam.short_ker u) fun i l => ⟨dk i l, di i l⟩
  have b := T.additive (Fam.short_coker u) fun i l => ⟨di i l, defect_le fun j _ => (small j (by omega)).2⟩
  have c := T.bounded fun i l => (small i (by omega)).1
  have d := T.bounded fun i l => (small i (by omega)).2
  rw [mul_assoc, ← hδ]
  rw [abs_le] at *
  constructor <;> linarith

theorem abs_sub_skyscraper_twist_le_of_nilpotent (l : List σ) : ∃ C, ∀ (E : Fam x Λ 𝒰) ε, (∀ j ≠ y, ∀ t (m : E.obj t), x.val j ^ (l.count j + 1) • m = 0) →
    E.Tame y 0 (L + Fintype.card σ + l.length) ε → |ν E - ν ((H.skyscraperFamily (E.val (-L))).tw L)| ≤ C * ε := by
  induction l with
  | nil => simpa using abs_sub_skyscraper_twist_le H T
  | cons j l ih =>
    obtain ⟨C, ih⟩ := ih
    refine ⟨3 * C + 2 ^ Fintype.card σ * 4, fun E ε kill tame => ?_⟩
    rw [List.length_cons] at tame
    have s := Fam.short_coker (E.mul j)
    have ti : (image (E.mul j)).Tame y 0 (L + Fintype.card σ + l.length) ε := fun i h => ⟨(s.null_le y i).trans (tame i (by omega)).1,
      ((Fam.short_ker (E.mul j)).conull_le y i).trans (by simpa using (tame (i + -1) (by omega)).2)⟩
    have tc : (coker (E.mul j)).Tame y 0 (L + Fintype.card σ + l.length) (2 * ε) := fun i h => by
      obtain ⟨a, b⟩ := tame i (by omega)
      constructor <;> linarith [s.conull_le y i, s.dim i, s.dim (i + 1), (ti i h).2, (image (E.mul j)).null_nonneg y i, tame.nonneg]
    have a := ih _ _ (by
      rintro i n t ⟨_, m, rfl⟩
      refine Subtype.ext (show x.val i ^ _ • x.val j • (m : E.obj t) = 0 from ?_)
      by_cases e : j = i
      · simpa [e, pow_succ _ (_ + 1), mul_smul] using kill i n t m
      · simpa [e] using kill i n t (x.val j • m)) ti
    have b := ih _ _ (fun i n t m => by
      by_cases e : j = i
      · rw [pow_succ, mul_smul, ← e, smul_quot, smul_zero]
      · obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
        exact congrArg (Submodule.mkQ _) (by simpa [e] using kill i n t m : x.val i ^ (l.count i + 1) • m = 0)) tc
    have c := T.additive (ε := 2 ^ Fintype.card σ * (2 * (2 * ε))) s fun i h =>
      ⟨(ti.defect_le i (by omega)).trans (by gcongr; linarith [tame.nonneg]), tc.defect_le i (by omega)⟩
    rw [skyscraper_twist_add_of_exact H T (P := (image (E.mul j)).val (-L)) (R := (coker (E.mul j)).val (-L)) fun t => have ⟨u, v, i, e, s⟩ := s t
      ⟨u.part _, v.part _, Rep.part_injective i _, Rep.part_exact e _, Rep.part_surjective s _⟩]
    rw [abs_le] at *
    constructor <;> linarith

theorem skyscraper_twist_pi_eq_mul (r : ℕ) (P : Vals k Λ 𝒰) (e : ∀ t, P.obj t ≃ₗ[Λ t] Fin r → Q.obj t) : ν ((H.skyscraperFamily P).tw L) = r * ν ((H.skyscraperFamily Q).tw L) := by
  induction r generalizing P with
  | zero => simpa using skyscraper_twist_add_of_exact H T (P := P) (Q := P) (R := P) fun t =>
      have := (e t).subsingleton; ⟨.id, .id, injective_id, fun m => by simp [Subsingleton.elim m 0], surjective_id⟩
  | succ r ih =>
    let R : Vals k Λ 𝒰 := ⟨fun t => Fin r → Q.obj t, fun t => ⟨by simp [moduleLength_pi₂, ENNReal.mul_eq_top, (Q.fin t).1]⟩,
      _, by simpa [rlen, moduleLength_pi₂] using Q.bdd.choose_spec.const_mul (r : ℝ)⟩
    rw [skyscraper_twist_add_of_exact H T (P := Q) (R := R) fun t => ?_, ih R fun _ => .refl ..]
    · push_cast; ring
    let f := Fin.consLinearEquiv (Λ t) (fun _ => Q.obj t) ≪≫ₗ (e t).symm
    exact ⟨f.toLinearMap ∘ₗ .inl .., .snd .. ∘ₗ f.symm.toLinearMap, f.injective.comp LinearMap.inl_injective, (f.conj_exact_iff_exact ..).2 .inl_snd,
      Prod.snd_surjective.comp f.symm.surjective⟩

omit T in
theorem IsCubic.kills {N : ℕ} (h : ∀ t (m : E.obj t), x.val z ^ N • m = 0) (j) (n : j ≠ y) (t) (m : E.obj t) :
    x.val j ^ (((3 * N) • univ.val).toList.count j + 1) • m = 0 := by
  obtain ⟨f, e⟩ := H.cube n
  rw [← Multiset.coe_count, Multiset.coe_toList, Multiset.count_nsmul, Multiset.count_univ, mul_one, pow_succ, pow_mul, e, mul_pow, mul_assoc, mul_smul, h]

variable (free : ∀ Q : Vals k Λ 𝒰, ∀ᶠ a in atTop, ν ((Q.free x).tw a) = 0)
include free

theorem skyscraper_twist_eq_zero : ν ((H.skyscraperFamily Q).tw L) = 0 := by
  obtain ⟨C, h⟩ := abs_sub_skyscraper_twist_le_of_nilpotent H T ((3 * 1) • univ.val).toList
  generalize hn : L + Fintype.card σ + ((3 * 1) • (univ : Finset σ).val).toList.length = n at h
  obtain ⟨a, f, l⟩ := ((eventually_window (free Q) 1).and (eventually_ge_atTop (n + 5 : ℤ))).exists
  have s := short_mul (H.deep_free Q).inj
  have tame := H.tame_free Q (b := a) (n := n) (by omega)
  have e := T.additive_tw (ε := 0) s a fun i _ => ⟨by simpa using H.defect_free Q (b := i + -1) (by omega), by simpa using tame.defect_le i (by omega)⟩
  replace h := h ((coker ((Q.free x).mul z)).tw a) 0 (H.kills fun t m => (pow_one (x.val z)).symm ▸ smul_quot t m) tame.tw
  have v (b : ℤ) (l : 3 ≤ -L + b) : ν ((H.skyscraperFamily (((Q.free x).tw b).val (-L))).tw L) = 3 * (-L + b) * ν ((H.skyscraperFamily Q).tw L) := by
    rw [skyscraper_twist_pi_eq_mul H Q T _ _ fun t => Rep.twistPart .. ≪≫ₗ (nonempty_free ..).some, ← add_smul]
    exact congrArg (· * _) (mod_cast H.finrank l)
  have w := skyscraper_twist_add_of_exact H T (P := (((Q.free x).tw (-1)).tw a).val (-L)) (Q := ((Q.free x).tw a).val (-L)) (R := ((coker ((Q.free x).mul z)).tw a).val (-L))
    fun t => have ⟨u, v, i, e, s⟩ := (s t).twist x a
      ⟨u.part _, v.part _, Rep.part_injective i _, Rep.part_exact e _, Rep.part_surjective s _⟩
  rw [Fam.tw_tw, v _ (by omega), v _ (by omega)] at w
  rw [Fam.tw_tw, f _ (by omega), f _ (by omega)] at e
  rw [abs_le] at e h
  push_cast at w
  linarith

theorem torsion_le (N : ℕ) : ∃ C n, L + Fintype.card σ < n ∧
    ∀ (E : Fam x Λ 𝒰) b ε, (∀ t (m : E.obj t), x.val z ^ N • m = 0) → E.Tame y b n ε → |ν (E.tw b)| ≤ C * ε :=
  have ⟨C, h⟩ := abs_sub_skyscraper_twist_le_of_nilpotent H T ((3 * N) • univ.val).toList
  ⟨C, L + Fintype.card σ + ((3 * N) • (univ : Finset σ).val).toList.length + 1, by omega, fun E b ε kill tame => by
    simpa only [skyscraper_twist_eq_zero H _ T free, sub_zero] using h (E.tw b) ε (H.kills kill) fun i l => tame.tw i (by omega)⟩

theorem twist_le : ∃ C n, ∀ (E : Fam x Λ 𝒰) b ε, (∀ t, Injective (E.mul z t).hom) → (coker (E.mul z)).Tame y b n ε → |ν (E.tw b) - ν (E.tw (b - 1))| ≤ C * ε := by
  obtain ⟨C, n, l, h⟩ := torsion_le H T free 1
  refine ⟨C + 2 ^ Fintype.card σ * 2, n, fun E b ε inj tame => ?_⟩
  have a := h _ b ε (fun t m => (pow_one (x.val z)).symm ▸ smul_quot t m) tame
  have c := T.additive_tw (short_mul inj) b fun i _ =>
    ⟨(Fam.defect_tw ..).trans_le ((Fam.defect_le_quot inj _).trans (tame.defect_le _ (by omega))), tame.defect_le i (by omega)⟩
  rw [Fam.tw_tw, ← sub_eq_add_neg] at c
  rw [abs_le] at *
  constructor <;> linarith

end GaussianVarieties.Fibre
