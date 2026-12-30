import Gln.Motives.WeilConjectures.Cohomology.Multiplicity
import Gln.Motives.WeilConjectures.CompactSupport.Systems

open Finset Function MvPolynomial Sum

universe u
noncomputable section
namespace Weil
open Point Weil.System Classical
variable {k : Type u} [CommRing k] {σ τ ρ G : Type}

attribute [local instance low] Fintype.ofFinite
attribute [local simp] proj comp_def aeval_rename lagrange Set.ext_iff _root_.funext_iff Bijective
  Injective Surjective

variable [CommGroup G] {δ 𝕃 : G} (𝓗 : Rules k δ 𝕃) (a : Line) (f : MvPolynomial σ k)
  (S S' : Set (Point k σ)) [T : System S] (h : ρ → MvPolynomial σ k)

instance : System (a.space : Set (Point k σ)) :=
  { one a ![] with inside := a.pick ∅ .univ, mem := by cases a <;> simp }

instance [Finite ρ] : System (a.null h) := by simpa [Line.null] using one a h

instance : System (a.null ![f])ᶜ := by simpa using! one a ![f] ⊥

instance (v : σ) : System {x : Point k σ | x.val v ∉ x.O} :=
  { one 𝔻 ![] with outside := {v}, mem := by simp }

instance [System S'] : System (S ∩ S') := T.inter ‹_›

instance (e : σ → τ) : System (proj e ⁻¹' S) := by simpa using! T.comap e

scoped notation "𝓉" => X (inr (0 : Fin 1))

variable [Fintype ρ]

abbrev pinned := lagrange (𝓉 * f.rename inl) (Sum.elim ![1 - 𝓉] (rename inl ∘ h))

namespace Rules
variable [Finite σ] [Finite τ]

def Hc : Mult G := ⨆ T : System (atOne S), 𝓗.SystemCohomology T (𝓉 * f.rename inl)

theorem Hc_eq [Fintype σ] {f S'} {S : Set (Point k σ)} (T : System S') (eq : S' = atOne S) :
    𝓗.Hc f S = 𝓗.SystemCohomology T (𝓉 * f.rename inl) := by
  subst eq
  have := Nonempty.intro T
  refine .trans (iSup_congr fun _ ↦ ?_) ciSup_const
  convert 𝓗.systemCohomology_congr rfl

theorem Hc_eq_graph [Fintype σ] : 𝓗.Hc f S =
    a.pick 1 𝕃⁻¹ • 𝓗.SystemCohomology ((one a ![f.rename inl - 𝓉]).inter (T.comap inl)) 𝓉 := by
  rw [𝓗.Hc_eq ((one 𝔸 ![1 - 𝓉]).inter (T.comap inl (a.pick ∅ {inr 0}))) ?integral,
    SystemCohomology, SystemCohomology, smul_smul]
  case integral =>
    cases a <;> simp +contextual [sub_eq_zero, iff_def]
  apply 𝓗.forms_rename _ (Equiv.sumSumSumComm ..).bijective
  ·
    cases a <;> simp [div_eq_mul_inv]
    ac_rfl
  ·
    cases a <;> simp
  ·
    simp
    ring

theorem Hc_null [Fintype σ] {S} (eq : S = a.space ∩ a.null h := by simp) : 𝓗.Hc f S =
    a.pick (δ ^ (Nat.card σ + Nat.card ρ + 2) / 𝕃 ^ (1 + Nat.card ρ)) 𝕃⁻¹ •
      𝓗.forms a.box (pinned f h) := by
  subst eq
  let T := (one a (Sum.elim ![f.rename inl - 𝓉] (rename inl ∘ h))).comap id (a.pick ∅ .univ)
  have integral x (small : x ∈ tube ![f.rename inl - 𝓉]) (hx : x.proj inl ∈ disc) :
      x.val (inr (0 : Fin 1)) ∈ x.O := by
    simpa using sub_mem (𝔻.aeval_mem hx f) <| x.O.nonunits_le (small 0)
  rw [𝓗.Hc_eq_graph a, 𝓗.systemCohomology_congr (T' := T) (by cases a <;> simp +contextual [iff_def, integral]),
    SystemCohomology, smul_smul]
  apply 𝓗.forms_rename _ (Equiv.sumSumSumComm ..).bijective
  ·
    cases a <;> simp [T, mul_div]
    group
  ·
    cases a <;> simp [T]
  ·
    simp [T]
    ring

variable {f S} in
theorem small {f'} (lt : ∀ x ∈ S, x.O.valuation (aeval x.val (f - f')) < 1) :
    𝓗.Hc f S = 𝓗.Hc f' S := by
  rw [𝓗.Hc_eq_graph 𝔻, 𝓗.Hc_eq_graph 𝔻, 𝓗.systemCohomology_congr]
  ext x
  simpa using fun hx ↦ (x.O.valuation.ltAddSubgroup 1).add_mem_cancel_left
    (y := aeval (x.val ∘ inl) f' - x.val (inr 0)) (lt (x.proj inl) hx)

theorem Hc_empty {f S} (empty : ∀ x : Point k σ, x ∉ S) : 𝓗.Hc f S = 0 := by
  simp [Hc, systemCohomology_eq_zero, empty]

theorem rename_eq (e : σ → τ) (bij : Bijective e := by simp) :
    𝓗.Hc (f.rename e) (proj e ⁻¹' S) = 𝓗.Hc f S := by
  have T : System (atOne S) := inferInstance
  rw [𝓗.Hc_eq (T.comap (Sum.map e id)) (by simp), 𝓗.Hc_eq T rfl]
  apply 𝓗.forms_rename _ ((bij.sumMap bijective_id).sumMap bijective_id) <;>
    simp [← bij.prod_comp, bij.1.eq_iff]

theorem localisation (h : MvPolynomial σ k) : Triangle (a.pick δ δ⁻¹)
    (𝓗.Hc f (S ∩ (a.null ![h])ᶜ)) (𝓗.Hc f S) (𝓗.Hc f (S ∩ a.null ![h])) := by
  convert 𝓗.systemCohomology_cut (S := atOne S) inferInstance (𝓉 * f.rename inl) a (h.rename inl) <;>
    apply 𝓗.Hc_eq
  all_goals simp [Line.null] <;> tauto

theorem localisation_disc (v : σ) : Triangle δ (𝓗.Hc f (S ∩ {x | x.val v ∉ x.O})) (𝓗.Hc f S)
    (𝓗.Hc f (S ∩ {x | x.val v ∈ x.O})) := by
  convert 𝓗.systemCohomology_cut_disc (S := atOne S) inferInstance (𝓉 * f.rename inl) (inl v) <;>
    apply 𝓗.Hc_eq
  all_goals simp [and_right_comm]

theorem exists_sum_eq {n t} {A : Fin n → Mult G} (C : Fin n → Set (Point k σ)) [∀ i, System (C i)]
    (last : ∀ x ∈ S, ∃ i, x ∉ C i) (step : ∀ i R [System R], R = {x ∈ S | ∀ j < i, x ∈ C j} →
      Triangle t (A i) (𝓗.Hc f R) (𝓗.Hc f (R ∩ C i))) :
    ∃ b, ∑ i, A i = 𝓗.Hc f S + (b + t • b) := by
  induction n generalizing S with
  | zero => exact ⟨0, by simp [𝓗.Hc_empty (by simpa using last)]⟩
  | succ n ih =>
    obtain ⟨h, first⟩ := (step 0 S (by simp)).exists_add_eq
    obtain ⟨b, rest⟩ := ih (S ∩ C 0) (C ·.succ) (by grind [Fin.exists_fin_succ])
      fun i R _ eq ↦ step i.succ R (by simp [eq, Fin.forall_fin_succ, and_assoc])
    exact ⟨h + b, by rw [Fin.sum_univ_succ, rest, ← add_assoc, first, smul_add]; abel⟩

theorem Hc_lagrange : 𝓗.Hc (lagrange f h) (times S a.space) =
    a.pick 𝕃 1 ^ Fintype.card ρ • 𝓗.Hc f (S ∩ a.null h) := by
  have T : System (atOne S) := inferInstance
  rw [𝓗.Hc_eq (T.comap (Sum.map inl id) (a.pick ∅ (.range (inl ∘ inr))))
      (by cases a <;> simp +contextual [iff_def]),
    𝓗.Hc_eq ((one a fun j ↦ 𝓉 * (h j).rename inl).inter T) ?null, SystemCohomology, SystemCohomology, smul_smul]
  case null =>
    cases a <;> simp [sub_eq_zero] <;> grind
  apply 𝓗.forms_rename (Sum.elim (inl ∘ Sum.map inl id) (Sum.map (inl ∘ inr) id))
  ·
    cases a <;> simp [div_mul_eq_mul_div, mul_div] <;> ac_rfl
  ·
    cases a <;> simp <;> grind
  ·
    simp [mul_add, mul_sum, add_assoc, mul_left_comm]

end Rules

variable {F : Type u} [Field F] [Finite F] [Algebra k F] {K : Type} [Field K] [CharZero K]

structure Rules.Frobenius (𝓗 𝓗' : Rules k 𝕋 (lefschetz K F)) : Prop where
  duality {σ ρ : Type} [Finite σ] [Finite ρ] (f) (h : ρ → MvPolynomial σ k) :
    𝓗.Hc f (zeros h) = 𝓗'.Hc (-f) (disc ∩ tube h) ∘ (lefschetz K F ^ Nat.card σ / ·)
  agree {σ : Type} [Finite σ] {f : MvPolynomial σ k} {S} :
    𝓗.Hc f S ≠ ⊤ → 𝓗'.Hc f S ≠ ⊤ → 𝓗.Hc f S = 𝓗'.Hc f S
  trace (E : Type u) [Field E] [Fintype E] [Algebra F E] [Algebra k E] [IsScalarTower k F E] :
    ∃ χ ≠ (1 : AddChar E K),
    ∀ {σ ρ : Type} [Fintype σ] [DecidableEq σ] [Finite ρ] {f} {h : ρ → MvPolynomial σ k} {M},
      𝓗.Hc f (zeros h) = .of M →
      tr M (Module.finrank F E) = ∑ x : σ → E with ∀ i, aeval x (h i) = 0, χ (aeval x f)
  vanish {σ : Type} [Finite σ] (f h : MvPolynomial σ k) : ∀ 𝓖 ∈ [𝓗, 𝓗'],
    let H := 𝓖.Hc f (tube ![h])ᶜ
    H ≠ ⊤ → ∃ n, ∀ x, deg(x) ∉ Icc (Nat.card σ : ℤ) n → H x = 0
  finite_lowest {σ : Type} [Finite σ] (f : MvPolynomial σ k) :
    ∃ M, ∀ x, deg(x) = Nat.card σ → 𝓗.Hc f .univ x = Mult.of M x
  kunneth {σ : Type} [Finite σ] {f : MvPolynomial σ k} {x} (hx : 𝓗.Hc f .univ x ≠ 0)
    (low : deg(x) = Nat.card σ) (n : ℕ) :
    𝓗.Hc (∑ j : Fin (n + 1), f.rename (j, ·)) .univ (x ^ (n + 1)) ≠ 0

end Weil
