import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.NumericalClasses.Functoriality
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.NumericalClasses.ProjectionFormula
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Lemmas
import Gln.GaussianModel.RankTwo.Multipliers.Nagata.HammingIdeal

noncomputable section
namespace RankTwoForms.Hybrid.Multi
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Surf
variable (A : Multi) {B C : Multi} (u : ℕ → ℕ) {n : ℕ} [NeZero n]

@[irreducible] def lift (j : Fin n) : ((A.S j).V.family.scale u).Cl →ₗ[ℝ] NS (A.scaled u n) := (A.pull u j).toNeronSeveri

@[irreducible] def pullback (j : Fin n) : (A.S j).SystemClass₂ →ₗ[ℝ] NS (A.scaled u n) := Classical.epsilon fun g => ∀ a ξ, IsLine a ξ → A.lift u j ξ = g a

def pt (j : Fin n) : Cyc (A.scaled u n) := ∏ i, (NS.ruling (A.scaled u n) (j, i) : Cyc (A.scaled u n))

variable {A u}

@[irreducible] def Hom.ns (f : A.Hom B) : NS (A.scaled u n) →ₗ[ℝ] NS (B.scaled u n) := (f.arrow u n).exists_neronSeveri_map.choose

def Steady (ξ : NS (A.scaled u n)) : Prop := ξ ∈ closure {η | ∃ Z, A.Fixed Z ∧ ∃ r ≥ (0 : ℝ), r • NS.mk (A.line u Z) = η}

def powCurve (ξ : NS (A.scaled u n)) (t : A.Test n) : ℝ :=
  Cyc.deg (t.B.scaled u n) (t.f.ns ξ ^ (2 * n - 1) * NS.cls (t.B.scaled u n) t.X)

variable {ξ η : NS (A.scaled u n)} {t : ℝ} {α : Type*} {s : Finset α} {j : Fin n}

namespace Hom
variable (f : A.Hom B) (g : B.Hom C)

theorem neronSeveri_mk (ξ) : f.ns (NS.mk ξ) = (f.arrow u n).toNeronSeveri ξ := by rw [ns]; exact (f.arrow u n).exists_neronSeveri_map.choose_spec ξ

theorem numericalMap_cls {X} (x : (A.scaled u n).Rational X) : f.ns (NS.cls (A.scaled u n) X) = NS.cls (B.scaled u n) fun i => f.sys (X i) := by
  rw [neronSeveri_mk, Arrow.toNeronSeveri_cls _ x]
@[simp] theorem numericalMap_ruling (i) : f.ns (NS.ruling (A.scaled u n) i) = NS.ruling (B.scaled u n) i := (f.neronSeveri_mk _).trans (Arrow.toNeronSeveri_ruling _ i)
@[simp] theorem numericalMap_H : f.ns (NS.H (A.scaled u n)) = NS.H (B.scaled u n) := by simp [NS.H_eq]
@[simp] theorem neronSeveri_comp (ξ : NS (A.scaled u n)) : (g.comp f).ns ξ = g.ns (f.ns ξ) := by
  obtain ⟨ξ, rfl⟩ := NS.mk_surjective ξ
  induction ξ using Varieties.Cl.induction with
  | of X x t =>
    simp only [map_smul]; rw [numericalMap_cls _ x, numericalMap_cls _ x, numericalMap_cls _ ((f.arrow u n).rational x)]
    congr! 3 with i
    obtain ⟨N, K, e⟩ := (X i).exists_rep; simp [← e, MultiSurfaceFunctions.map_map]
  | _ => simp [*]
@[simp] theorem numericalMap_id (ξ : NS (A.scaled u n)) : A.id.ns ξ = ξ := by
  obtain ⟨ξ, rfl⟩ := NS.mk_surjective ξ
  induction ξ using Varieties.Cl.induction with
  | of X x t =>
    simp only [map_smul]; rw [numericalMap_cls _ x, NS.cls]
    congr! 4 with i
    obtain ⟨N, K, e⟩ := (X i).exists_rep; simp [← e]
  | _ => simp [*]

inductive Same : Cyc (A.scaled u n) → Cyc (B.scaled u n) → Prop
  | one : Same 1 1
  | of (ξ : NS (A.scaled u n)) : Same ξ (f.ns ξ)
  | add {a b a' b'} : Same a b → Same a' b' → Same (a + a') (b + b')
  | mul {a b a' b'} : Same a b → Same a' b' → Same (a * a') (b * b')
  | smul (t : ℝ) {a b} : Same a b → Same (t • a) (t • b)

section
variable {f} {a : Cyc (A.scaled u n)} {b : Cyc (B.scaled u n)}

theorem Same.pow (h : f.Same a b) (m : ℕ) : f.Same (a ^ m) (b ^ m) := by
  induction m with
  | zero => simpa using .one
  | succ m ih => simpa only [pow_succ] using ih.mul h
theorem Same.prod {a : α → Cyc (A.scaled u n)} {b : α → _} (h : ∀ i ∈ s, f.Same (a i) (b i)) : f.Same (∏ i ∈ s, a i) (∏ i ∈ s, b i) :=
  Finset.prod_hom_rel (r := f.Same) (s := s.attach) .one (fun i _ _ => (h i i.2).mul) |> (by simpa only [Finset.prod_attach] using ·)
theorem Same.pt (j : Fin n) : f.Same (A.pt u j) (B.pt u j) := .prod fun i _ => by simpa using Same.of (f := f) (NS.ruling (A.scaled u n) (j, i))
theorem Same.deg (h : f.Same a b) : Cyc.deg _ b = Cyc.deg _ a := by
  suffices ∃ c, a = Cyc.mk c ∧ b = Cyc.ofNum ((f.arrow u n).chow c) by obtain ⟨c, rfl, rfl⟩ := this; simp [Arrow.deg_ofNum]
  induction h with
  | one => exact ⟨1, by simp⟩
  | of ξ => obtain ⟨ξ, rfl⟩ := NS.mk_surjective ξ; exact ⟨ξ, rfl, by rw [neronSeveri_mk, Arrow.coe_toNeronSeveri]⟩
  | add _ _ x y => obtain ⟨⟨c, rfl, rfl⟩, k, rfl, rfl⟩ := And.intro x y; exact ⟨c + k, by simp⟩
  | mul _ _ x y => obtain ⟨⟨c, rfl, rfl⟩, k, rfl, rfl⟩ := And.intro x y; exact ⟨c * k, by simp⟩
  | smul t _ x => obtain ⟨c, rfl, rfl⟩ := x; exact ⟨t • c, by simp⟩

end

@[simp] theorem vol_neronSeveri (ξ : NS (A.scaled u n)) : (f.ns ξ).vol = ξ.vol := congrArg (· / _) ((Same.of (f := f) ξ).pow _).deg
@[simp] theorem degree_neronSeveri (i) (ξ : NS (A.scaled u n)) : NS.degree i (f.ns ξ) = NS.degree i ξ := by
  rw [NS.degree_apply, NS.degree_apply]
  exact ((Same.of ξ).mul (.prod fun i _ => by simpa using Same.of (f := f) (NS.ruling (A.scaled u n) i))).deg

theorem nef_neronSeveri (h : ξ.Nef) : (f.ns ξ).Nef := by obtain ⟨ξ, rfl⟩ := NS.mk_surjective ξ; rw [neronSeveri_mk]; exact Arrow.nef_toNeronSeveri_of_nef_mk _ h

theorem tendsto_neronSeveri {l : Filter α} {x : α → NS (A.scaled u n)} (h : ∀ᶠ a in l, (x a).Nef) (t : Tendsto x l (𝓝 ξ)) :
    Tendsto (fun a => f.ns (x a)) l (𝓝 (f.ns ξ)) := by
  obtain ⟨⟨ξ, rfl⟩, x, rfl⟩ := And.intro (NS.mk_surjective ξ) (NS.mk_surjective.comp_left x)
  simp only [Function.comp, neronSeveri_mk]
  exact Arrow.tendsto_toNeronSeveri _ (h.mono fun _ h => ⟨h, Arrow.nef_toNeronSeveri_of_nef_mk _ h⟩) t

theorem continuousOn_neronSeveri : ContinuousOn f.ns {ξ : NS (A.scaled u n) | ξ.Nef} := fun _ _ => f.tendsto_neronSeveri self_mem_nhdsWithin nhdsWithin_le_nhds

theorem curve_powCurve (ξ : NS (A.scaled u n)) : f.curve (powCurve ξ) = powCurve (f.ns ξ) := by
  ext t; simp [curve, powCurve]

end Hom

omit [NeZero n] in
theorem prod_pt_eq (s : Finset (Fin n)) : ∏ j ∈ s, A.pt u j = ∏ i ∈ s ×ˢ .univ, (NS.ruling (A.scaled u n) i).cyc := by
  rw [Finset.prod_product]; rfl

theorem pow_eq_smul_pt {s : Finset (Fin n)} (x : ξ.Nef) (z : ∀ j ∉ s, ∀ i, NS.degree (j, i) ξ = 0) : (ξ : Cyc (A.scaled u n)) ^ (2 * s.card) =
    Cyc.deg (A.scaled u n) (ξ ^ (2 * s.card) * ∏ j ∈ sᶜ, A.pt u j) • ∏ j ∈ s, A.pt u j := by
  have := (NS.Along.mk (s := s ×ˢ .univ) x fun i m => z i.1 (by simpa using m) i.2).pow_card
  rwa [show (s ×ˢ .univ : Finset (_ × Fin 2))ᶜ = sᶜ ×ˢ .univ by ext; simp, ← prod_pt_eq, ← prod_pt_eq, Finset.card_product, mul_comm s.card] at this

theorem deg_prod_pt : Cyc.deg _ (∏ j : Fin n, A.pt u j) = 1 := by rw [prod_pt_eq]; exact NS.deg_prod_ruling

theorem isClosed_steady : IsClosed {ξ : NS (A.scaled u n) | Steady ξ} := isClosed_closure
theorem steady_line {Z} (z : A.Fixed (n := n) Z) : Steady (NS.mk (A.line u Z)) := subset_closure ⟨Z, z, 1, zero_le_one, one_smul ..⟩

@[elab_as_elim] theorem Steady.induction {P : NS (A.scaled u n) → Prop} (h : Steady ξ) (closed : IsClosed {ξ | P ξ})
    (of : ∀ Z, A.Fixed Z → ∀ r ≥ (0 : ℝ), P (r • NS.mk (A.line u Z))) : P ξ :=
  closure_minimal (by rintro _ ⟨Z, z, r, p, rfl⟩; exact of Z z r p) closed h

theorem Steady.exists_tendsto (h : Steady ξ) : ∃ (Z : ℕ → _) (r : ℕ → ℝ), (∀ m, A.Fixed (Z m)) ∧ (∀ m, 0 ≤ r m) ∧
    Tendsto (fun m => r m • NS.mk (A.line u (Z m))) atTop (𝓝 ξ) := by
  obtain ⟨x, m, t⟩ := mem_closure_iff_seq_limit.1 h
  choose Z z r p e using m
  exact ⟨Z, r, z, p, t.congr fun m => (e m).symm⟩

theorem Hom.numericalMap_line (f : A.Hom B) {Z} (z : A.Fixed (n := n) Z) : f.ns (NS.mk (A.line u Z)) = NS.mk (B.line u (f.sys Z)) := by
  simpa using f.numericalMap_cls (rational_line z u)

theorem Steady.nef (h : Steady ξ) : ξ.Nef := h.induction NS.isClosed_nef fun _ _ _ p => .smul p (NS.nef_cls _)
theorem Steady.zero : Steady (0 : NS (A.scaled u n)) := subset_closure ⟨1, Varieties.Rational.one, 0, le_rfl, zero_smul ..⟩
theorem Steady.smul (p : 0 ≤ t) (h : Steady ξ) : Steady (t • ξ) :=
  h.induction (isClosed_steady.preimage (continuous_const_smul t)) fun Z z _ q => subset_closure ⟨Z, z, _, mul_nonneg p q, mul_smul ..⟩

theorem lift_cls {X} (x : ((A.S j).V.family.scale u).Rational X) :
    A.lift u j (((A.S j).V.family.scale u).cls X) = NS.cls (A.scaled u n) fun i => (Fun.value A.k j).sysMap (X i) := by
  rw [lift, Arrow.toNeronSeveri_cls _ x]

theorem lift_ruling (j : Fin n) (i) : A.lift u j (((A.S j).V.family.scale u).ruling i) = NS.ruling (A.scaled u n) (j, i) := by
  rw [lift]; exact (A.pull u j).toNeronSeveri_ruling i

theorem lift_mono {ξ η} (l : ξ ≤ η) : A.lift u j ξ ≤ A.lift u j η := by rw [lift]; exact Arrow.toNeronSeveri_mono _ l

theorem lift_nonneg {ξ} : letI 𝓕 := (A.S j).V.family.scale u; 0 ≤ 𝓕.dot 𝓕.rulings ξ → 0 ≤ 𝓕.dot ξ ξ → 0 ≤ A.lift u j ξ := by
  intro p q
  obtain ⟨_, _, a, b, e⟩ := ξ.exists_sub
  obtain ⟨⟨Y, y, rfl⟩, X, x, rfl⟩ := And.intro a.exists_cls b.exists_cls
  rw [Varieties.dot_apply, mul_comm] at p q
  rw [e, map_sub, sub_nonneg, lift_cls x, lift_cls y]
  intro c m
  simpa only [NS.coe_mk, ← map_mul, Cyc.deg_mk] using
    ((A.pull u j).precedes (Varieties.riemann rfl x y e p q).1 x y).inter_le ((A.pull u j).rational x) ((A.pull u j).rational y) m

theorem lift_mul (j : Fin n) (ξ η) :
    (A.lift u j ξ : Cyc (A.scaled u n)) * A.lift u j η = ((A.S j).V.family.scale u).dot ξ η • A.pt u j := by
  simpa [lift, Arrow.coe_toNeronSeveri, pt, NS.coe_mk, Varieties.dot_apply] using congr(Cyc.ofNum $((A.pull u j).chow_prod (t := .univ) ![ξ, η] rfl))

theorem degree_lift (j : Fin n) (ξ) (i) : NS.degree i (A.lift u j ξ) = if i.1 = j then ((A.S j).V.family.scale u).degree i.2 ξ else 0 := by
  induction ξ using Varieties.Cl.induction with
  | zero => simp
  | add _ _ x y => simp only [map_add, x, y, ite_add_ite, add_zero]
  | of X x t =>
    simp only [map_smul, lift_cls x, NS.degree_mk, Varieties.degree_cls x, Varieties.degree_cls ((A.pull u j).rational x)]
    split_ifs with e
    · subst e; exact congrArg _ ((A.pull u _).deg x i.2)
    · rw [(A.pull u j).other x (by grind), smul_zero]

theorem Hom.numericalMap_lift (f : A.Hom B) {X} (x : ((A.S j).V.family.scale u).Rational X) : f.ns (A.lift u j (Varieties.cls _ X)) =
    B.lift u j (Varieties.cls _ fun i => (Fun.map f.emb).sysMap (X i)) := by
  rw [lift_cls x, lift_cls (((f.change j).arrow u).rational x), f.numericalMap_cls ((A.pull u j).rational x)]
  congr! 2 with i
  obtain ⟨N, K, e⟩ := (X i).exists_rep; simp [← e]

theorem lift_nonneg_of_isLine {a : (A.S j).SystemClass₂} {ξ} (h : IsLine a ξ) (p : 0 ≤ a.1 0 + a.1 1) (q : 0 ≤ dot a a) : 0 ≤ A.lift u j ξ :=
  lift_nonneg (by rwa [Varieties.dot_rulings, ← project_fst, ← project_fst, h.eq]) (by rwa [Varieties.dot_apply, h.inter, h.eq])

def lines (u : ℕ → ℕ) (S : Surf A.k) : Submodule ℝ (S.SystemClass₂ × (S.V.family.scale u).Cl) where
  carrier := {p | IsLine p.1 p.2}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' x y := ⟨by simp [x.eq, y.eq], fun η => by simp [add_mul, x.inter, y.inter]⟩
  smul_mem' t _ x := ⟨by simp [x.eq], fun η => by simp [x.inter]⟩

theorem pullback_eq {ξ a} (h : IsLine a ξ) : A.pullback u j a = A.lift u j ξ := by
  have le (p : lines u (A.S j)) (e : p.1.1 = 0) : 0 ≤ A.lift u j p.1.2 := lift_nonneg_of_isLine p.2 (by simp [e]) (by simp [e])
  obtain ⟨g, e⟩ := NS.exists_factor (.fst .. ∘ₗ (lines u (A.S j)).subtype) (A.lift u j ∘ₗ .snd .. ∘ₗ (lines u (A.S j)).subtype)
    fun p e => (le p e).antisymm' (by simpa using le (-p) (by simpa using e))
  rw [pullback]
  exact (Classical.epsilon_spec (p := fun g : _ →ₗ[ℝ] _ => ∀ a ξ, IsLine a ξ → A.lift u j ξ = g a) ⟨g, fun a ξ h => (e ⟨(a, ξ), h⟩).symm⟩ a ξ h).symm

variable (pos : ∀ i, 0 < u i)
include pos

set_option linter.unusedSectionVars false in
theorem Steady.add (x : Steady ξ) (y : Steady η) : Steady (ξ + η) := by
  refine x.induction (isClosed_steady.preimage (continuous_add_const η)) fun Z z r p =>
    y.induction (isClosed_steady.preimage (continuous_const_add _)) fun W w s q => ?_
  have lim {r : ℝ} (p : 0 ≤ r) := (tendsto_nat_floor_mul_div_atTop p).comp tendsto_natCast_atTop_atTop
  refine mem_closure_of_tendsto (((lim p).smul_const _).add ((lim q).smul_const _)) <| .of_forall fun m =>
    ⟨Z ^ ⌊r * m⌋₊ * W ^ ⌊s * m⌋₊, (Varieties.Rational.pow z _).mul (.pow w _), (m : ℝ)⁻¹, by positivity, ?_⟩
  have ⟨a, b⟩ := And.intro (rational_line z u) (rational_line w u)
  simp only [Function.comp, div_eq_inv_mul, mul_smul, ← smul_add]
  rw [← NS.cls_pow a, ← NS.cls_pow b, ← NS.cls_mul (a.pow _) (b.pow _), line, NS.cls]
  congr! 4 with i; simp [mul_pow, pow_right_comm]
theorem Steady.sum {ξ : α → NS (A.scaled u n)} (h : ∀ a ∈ s, Steady (ξ a)) : Steady (∑ a ∈ s, ξ a) :=
  Finset.sum_induction _ _ (fun _ _ => add pos) zero h
set_option linter.unusedSectionVars false in
theorem Steady.map (h : Steady ξ) (f : A.Hom B) : Steady (f.ns ξ) := by
  obtain ⟨Z, r, z, p, t⟩ := h.exists_tendsto
  exact mem_closure_of_tendsto (f.tendsto_neronSeveri (.of_forall fun m => .smul (p m) (NS.nef_cls _)) t) <| .of_forall fun m =>
    ⟨_, (z m).map f, _, p m, by rw [map_smul, f.numericalMap_line (z m)]⟩
set_option linter.unusedSectionVars false in
theorem Steady.mem_curves (h : Steady ξ) : powCurve ξ ∈ A.curves u n := by
  obtain ⟨Z, r, z, p, l⟩ := h.exists_tendsto
  have nef (m) := ((steady_line (u := u) (z m)).smul (p m)).nef
  refine mem_closure_of_tendsto (b := atTop) (f := fun m => powCurve (r m • NS.mk (A.line u (Z m)))) (tendsto_pi_nhds.2 fun t =>
    (((Cyc.Tends.of (.of_forall fun m => t.f.nef_neronSeveri (nef m)) (t.f.tendsto_neronSeveri (.of_forall nef) l)).pow _).mul (.const _)).deg) (.of_forall fun m => ?_)
  refine Set.mem_of_eq_of_mem (funext fun t => ?_)
    (Submodule.smul_mem _ (⟨r m ^ (2 * n - 1), pow_nonneg (p m) _⟩ : {c : ℝ // 0 ≤ c}) (Submodule.subset_span ⟨Z m, z m, rfl⟩))
  simp only [powCurve, map_smul, t.f.numericalMap_line (z m), NS.coe_smul, smul_pow, smul_mul_assoc, NS.coe_mk, ← map_pow, ← map_mul, Cyc.deg_mk]; rfl

theorem pullback_cls {Y} (y : (A.S j).Fixed Y) : A.pullback u j ((A.S j).cls Y) = NS.mk (A.line u ((Fun.value A.k j).sysMap Y)) := by
  simp [pullback_eq (isLine_cls pos y), lift_cls (rational_line y u)]
theorem pullback_rulings (j : Fin n) (a) : A.pullback u j (a, 0) = ∑ i, a i • NS.ruling (A.scaled u n) (j, i) := by
  simp only [← lift_ruling, ← pullback_eq (isLine_ruling pos _), ← map_smul, ← map_sum]
  congr 1; ext i
  · fin_cases i <;> simp
  · simp
theorem sum_pullback_one : ∑ j, A.pullback u j (1, 0) = NS.H (A.scaled u n) := by simp [pullback_rulings pos, NS.H_eq, Fintype.sum_prod_type]

set_option linter.unusedSectionVars false in
theorem lift_of_isLine {ξ a} (h : IsLine a ξ) : A.lift u j ξ = A.pullback u j a := (pullback_eq h).symm

omit [NeZero n] in
theorem isLine_one (S : Surf A.k) : IsLine (1, 0) (S.V.family.scale u).rulings := by
  have := (lines u S).sum_mem (t := .univ) (f := fun i => ((Pi.single i 1, 0), (S.V.family.scale u).ruling i)) fun i _ => isLine_ruling pos i
  rw [← prod_mk_sum, ← prod_mk_sum, Finset.sum_const_zero, Finset.univ_sum_single] at this
  exact this

theorem pullback_le_of_isLine {a b : (A.S j).SystemClass₂} {ξ η} (x : IsLine (u := u) a ξ) (y : IsLine (u := u) b η) :
    A.pullback u j a ≤ A.pullback u j b + (2 * ‖a - b‖) • A.pullback u j (1, 0) := by
  have l : IsLine ((2 * ‖a - b‖) • (1, 0) - (a - b)) _ := (lines u (A.S j)).sub_mem (Submodule.smul_mem _ (2 * ‖a - b‖) (x := (_, _)) (isLine_one pos _))
    (Submodule.sub_mem _ (x := (_, _)) (y := (_, _)) x y)
  rw [← sub_le_iff_le_add', ← sub_nonneg, ← map_sub, ← map_smul, ← map_sub, pullback_eq l]
  generalize a - b = c at l ⊢
  have d (i) : ‖c‖ ≤ 2 * ‖c‖ - c.1 i := by linarith [(Real.le_norm_self _).trans ((norm_le_pi_norm c.1 i).trans (norm_fst_le c))]
  have := norm_nonneg c
  refine lift_nonneg_of_isLine l (by simpa using add_nonneg (this.trans (d 0)) (this.trans (d 1))) ?_
  rw [dot_self]
  simpa [sq] using mul_le_mul ((norm_snd_le c).trans (d 0)) ((norm_snd_le c).trans (d 1)) (norm_nonneg _) (this.trans (d 0))

theorem pullback_one_le (j : Fin n) : A.pullback u j (1, 0) ≤ NS.H (A.scaled u n) := by
  rw [← sum_pullback_one pos]
  exact Finset.single_le_sum (f := fun j => A.pullback u j (1, 0)) (fun j _ => by
    rw [pullback_rulings pos]; exact (NS.Nef.sum (by simp)).nonneg) (Finset.mem_univ j)

theorem steady_of_isLine {a : (A.S j).SystemClass₂} {ξ} (x : IsLine (u := u) a ξ) (h : Nef a) : Steady (A.pullback u j a) := by
  obtain ⟨Y, y, t⟩ := h.exists_tendsto
  refine isClosed_steady.mem_of_tendsto (b := atTop) (f := fun m => A.pullback u j ((A.S j).cls (Y m))) ?_
    (.of_forall fun m => by rw [pullback_cls pos (y m)]; exact steady_line (fixed_value (y m)))
  rw [tendsto_iff_norm_sub_tendsto_zero] at t ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) (by simpa using t.const_mul 2)
  have l := isLine_cls pos (y m)
  rw [NS.norm_le_iff, neg_le, neg_sub, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨by grw [pullback_le_of_isLine pos x l, pullback_one_le pos, norm_sub_rev], by grw [pullback_le_of_isLine pos l x, pullback_one_le pos]⟩

theorem steady_H : Steady (NS.H (A.scaled u n)) := by
  rw [← sum_pullback_one pos]; exact .sum pos fun j _ => steady_of_isLine pos (isLine_one pos _) (Surf.nef_rulings _ zero_le_one)

variable (top : Tendsto u (hyperfilter ℕ) atTop) {a b : (A.S j).SystemClass₂}
include top

theorem lift_of_hasTerms {ξ} (h : Nagata.HasTerms (K := A.ground j) (u := u) ξ fun _ => a) (x : Nef a) : A.lift u j ξ = A.pullback u j a := by
  obtain ⟨X, -, l⟩ := exists_isLine pos top x
  have e : project u (A.S j) ξ = a := ext_dot (funext fun i => by simpa [eq_comm] using h.fst top i) fun Y => by
    by_cases y : (A.S j).Fixed Y
    · rw [← (isLine_cls pos y).inter, ← Varieties.dot_apply]
      exact (Nagata.hasTerms_pow (K := A.ground j) top y).dot_eq top h
    · simp [Surf.cls_of_not y]
  have s := h.dot_eq top h
  rw [Varieties.dot_apply] at s
  have d : ((A.S j).V.family.scale u).dot (Varieties.rulings _) ξ = ((A.S j).V.family.scale u).dot (Varieties.rulings _) (Varieties.cls _ X) := by
    simp only [Varieties.dot_rulings, ← project_fst, e, l.eq]
  rw [pullback_eq l]
  apply le_antisymm <;> rw [← sub_nonneg, ← map_sub] <;> refine lift_nonneg (by rw [map_sub, d, sub_self]) ?_ <;>
    simp [Varieties.dot_apply, mul_sub, sub_mul, mul_comm ξ.toChow, l.inter, l.eq, e, s]

theorem degree_pullback (j : Fin n) {a} (x : Nef a) (i) : NS.degree i (A.pullback u j a) = if i.1 = j then a.1 i.2 else 0 := by
  obtain ⟨X, -, l⟩ := exists_isLine pos top x
  rw [pullback_eq l, degree_lift, ← project_fst, l.eq]

theorem steady_pullback (x : Nef a) : Steady (A.pullback u j a) := let ⟨_, _, l⟩ := exists_isLine pos top x; steady_of_isLine pos l x

theorem pullback_le (x : Nef a) (y : Nef b) : A.pullback u j a ≤ A.pullback u j b + (2 * ‖a - b‖) • A.pullback u j (1, 0) :=
  let ⟨_, _, l⟩ := exists_isLine pos top x; let ⟨_, _, m⟩ := exists_isLine pos top y; pullback_le_of_isLine pos l m

theorem norm_pullback_sub (x : Nef a) (y : Nef b) : ‖A.pullback u j a - A.pullback u j b‖ ≤ 2 * ‖a - b‖ := by
  rw [NS.norm_le_iff, neg_le, neg_sub, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨by grw [pullback_le pos top y x, pullback_one_le pos, norm_sub_rev], by grw [pullback_le pos top x y, pullback_one_le pos]⟩

theorem tendsto_pullback {l : Filter α} {f : α → (A.S j).SystemClass₂} (h : ∀ m, Nef (f m)) (x : Nef a) (t : Tendsto f l (𝓝 a)) :
    Tendsto (fun m => A.pullback u j (f m)) l (𝓝 (A.pullback u j a)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at t ⊢
  exact squeeze_zero (fun _ => norm_nonneg _) (fun m => norm_pullback_sub pos top (h m) x) (by simpa using t.const_mul 2)

theorem Hom.numericalMap_pullback (f : A.Hom B) (j : Fin n) {a} (x : Nef a) : f.ns (A.pullback u j a) = B.pullback u j (f.cl j a) := by
  obtain ⟨Y, y, t⟩ := x.exists_tendsto
  refine tendsto_nhds_unique (f.tendsto_neronSeveri (.of_forall fun m => (steady_pullback pos top (nef_cls _)).nef) (tendsto_pullback pos top (by simp) x t))
    ((tendsto_pullback pos top (fun m => (f.change j).nef (nef_cls (Y m))) ((f.change j).nef x) (((f.cl j).continuous.tendsto _).comp t)).congr fun m => ?_)
  have e : f.cl j ((A.S j).cls (Y m)) = (B.S j).cls ((Fun.map f.emb).sysMap (Y m)) := (Nagata.cls_map (f.ground j) (y m)).symm
  rw [e, pullback_eq (isLine_cls (S := B.S j) (X := (Fun.map f.emb).sysMap (Y m)) pos (Nagata.fixed_map (f.ground j) (y m))),
    pullback_eq (isLine_cls pos (y m)), f.numericalMap_lift (rational_line (y m) u)]
  simp

theorem pullback_mul_pullback (j : Fin n) {a b} (x : Nef a) (y : Nef b) :
    (A.pullback u j a : Cyc (A.scaled u n)) * (A.pullback u j b : Cyc (A.scaled u n)) = dot a b • A.pt u j := by
  obtain ⟨⟨X, -, l⟩, Y, -, m⟩ := And.intro (exists_isLine pos top x) (exists_isLine pos top y)
  rw [pullback_eq l, pullback_eq m, lift_mul, Varieties.dot_apply, l.inter, m.eq]

theorem slot_eq (j : Fin n) {a} (x : Nef a) (t : A.Test n) : slot u j a t =
    Cyc.deg (t.B.scaled u n) (t.B.pullback u j (t.f.cl j a) * (∏ i ∈ {j}ᶜ, t.B.pt u i) * NS.cls (t.B.scaled u n) t.X) := by
  obtain ⟨X, r, l⟩ := exists_isLine pos top ((t.f.change j).nef x)
  rw [slot, ← inter_fibre pos l ((t.B.pull u j).chow_cls r), pullback_eq l, lift_cls r, prod_pt_eq, mul_right_comm,
    rest_eq _ ({j}ᶜ ×ˢ .univ) (by simp; grind)]
  simp only [NS.coe_mk, ← map_prod, ← map_mul, Cyc.deg_mk]

end RankTwoForms.Hybrid.Multi
