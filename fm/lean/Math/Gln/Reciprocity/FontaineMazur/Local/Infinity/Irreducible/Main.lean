import Gln.Reciprocity.FontaineMazur.Local.Infinity.Algebraic
import Gln.Reciprocity.FontaineMazur.Local.Infinity.Irreducible.CharacterProducts
import Gln.Reciprocity.FontaineMazur.Local.Infinity.Irreducible.Diagonal

noncomputable section

open MeasureTheory Matrix
open FontaineMazurTheory.Character (IsArithmetic IsIrreducibleTrace)
open scoped ComplexConjugate

namespace FontaineMazurTheory.Local.Infinity

open Member (expUnit)

structure HasExponents {r : ℕ} (w : ℕ) (U : ℂˣ → Matrix (Fin r) (Fin r) ℂ) (a : Fin r → ℕ) : Prop where
  le : ∀ i, a i ≤ w
  exists_unitary : ∃ Q ∈ unitaryGroup (Fin r) ℂ, ∀ z, U z = Q * diagonal (fun i => unitaryChar (2 * a i - w, 0) z) * star Q

theorem HasExponents.trace_eq {r w : ℕ} {U} {a : Fin r → ℕ} (h : HasExponents w U a) (z) :
    (U z).trace = parameterTrace (Finset.univ.val.map fun i => (2 * a i - w, 0)) z := by
  obtain ⟨Q, hQ, e⟩ := h.exists_unitary
  rw [e, trace_mul_cycle, hQ.1, one_mul, trace_diagonal, parameterTrace, Multiset.map_map]; rfl

theorem HasExponents.parameter_eq {r w : ℕ} {U P} {a : Fin r → ℕ} (h : HasExponents w U a) (eq : ∀ z, (U z).trace = parameterTrace P z) :
    P = Finset.univ.val.map fun i => ((2 * a i - w, 0) : ℤ × ℝ) :=
  Member.parameterTrace_injective (funext fun z => (eq z).symm.trans (h.trace_eq z))

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} [Registers G] {T : Tower K Ω G} {ℓ : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ →+* ℂ} {bad : Finset ℕ}
  {H H₀ : Subgroup Gal(Ω/ℚ)} {w r : ℕ} {τ Ψ : Gal(Ω/ℚ) → PadicAlgCl ℓ} {U : K → Matrix (Fin r) (Fin r) ℂ} {ψ ψ' : K → ℂ}

theorem exists_boxed (conductor : T.LogConductor) (ar : IsArithmetic bad H w τ) (irr : IsIrreducibleTrace H τ) (hU : T.Realises σ H w τ U) :
    ∃ X : Boxed T, X.w = w ∧ ∀ {h}, IsPlane T h → ∀ a : ℂ × ℂ, ∀ l ≠ 0,
      (∀ s, l ᵥ* U (h s).sheet = character (a.1 - w / 2, a.2 - w / 2) s • l) → X.Has h a := by
  obtain ⟨B, ⟨ι, emb⟩, R, form⟩ := ((frequently_embedding σ).and_eventually (eventually_isForm ar irr hU.rank_eq)).exists
  have : NeZero r := ⟨form.pos.ne'⟩
  obtain ⟨F⟩ := form.nonempty_far_real hU conductor emb
  refine ⟨⟨F, w, rfl⟩, rfl, fun {h} plane a l ne e => ⟨l, ne, fun s => ?_⟩⟩
  change l ᵥ* (((Real.exp (w / 2 * (h s).u) : ℝ) : ℂ) • U (h s).sheet) = character a s • l
  rw [vecMul_smul, e, smul_smul, plane.u_eq, character, character, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  push_cast [Complex.re_eq_add_conj]; ring

variable [IsAlgClosed Ω] (conductor : T.LogConductor) (line : IsLine T σ H₀ 1 Ψ ψ) (agree : ∀ k, T.gal k = 1 → ψ k = ψ' k)
  (ar : IsArithmetic bad H w τ) (irr : IsIrreducibleTrace H τ) (hU : T.Realises σ H w τ U)
include conductor line agree ar irr hU

theorem ae_hasExponents : ∀ᵐ v, T.IsRealPlace v → ∀ h, T.IsComplexChart v ψ' h → ∃ a, HasExponents w (fun z => U (h z).sheet) a := by
  choose H' Ψ' mono using fun p : triangle w => line.exists_monomial p.1.1 p.1.2
  simp only [one_mul] at mono
  choose X weight hX using fun p => exists_boxed conductor (mono p).arithmetic (mono p).isIrreducible (mono p).realises
  obtain ⟨Y, rfl, hY⟩ := exists_boxed conductor ar irr hU
  filter_upwards [ae_monomial conductor X Y] with v key real h chart
  have c := isChart_plane real chart
  have mem z : T.gal (h z).sheet ∈ H := ((chart.mem_range _).1 ⟨z, rfl⟩).2 ▸ H.one_mem
  have cont : Continuous U := by
    obtain ⟨C, le⟩ := hU.lipschitz
    refine continuous_matrix fun i j => continuous_iff_continuousAt.2 fun b => tendsto_iff_norm_sub_tendsto_zero.2 ?_
    exact squeeze_zero (fun _ => norm_nonneg _) (le · b i j) (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  obtain ⟨Q, hQ, a, e⟩ := Member.exists_characters ⟨⟨fun z => U (h z).sheet, by simpa using IsForm.realised_one hU⟩,
    fun y z => by simpa using hU.map_mul (mem y) (mem z)⟩ (cont.comp (TowerGroup.continuous_sheet.comp chart.continuous)) fun z => hU.unitary (mem z)
  replace e s : U (plane h s).sheet = Q * diagonal (fun i => character (a i) s) * star Q := e s
  have row s : star Q * U (plane h s).sheet = diagonal (fun i => character (a i) s) * star Q := by simp only [e, ← mul_assoc, hQ.1, one_mul]
  have angle s : ψ (plane h s).sheet = Complex.exp (s - s.re) := by
    rw [agree _ (c.gal_eq s), plane, chart.character]; simp [Complex.norm_exp, Complex.exp_sub]
  replace key := key _ c fun p m => ⟨⟨p, m⟩, weight _, hX _ c.1 _ 1 one_ne_zero fun s => funext fun _ => by
    simp only [vecMul, dotProduct, Fin.sum_univ_one, Pi.one_apply, one_mul, of_apply, Pi.smul_apply, smul_eq_mul, mul_one, angle,
      ← Complex.exp_conj, map_sub, Complex.conj_ofReal, ← Complex.exp_nat_mul, ← Complex.exp_add, character]
    congr 1
    push_cast [Complex.re_eq_add_conj]; ring⟩
  choose p _ eq using fun i => key ((a i).1 + Y.w / 2, (a i).2 + Y.w / 2) <| hY c.1 _ (star Q i)
    (fun z => by have := congrFun₂ hQ.1 i i; rw [mul_apply, z] at this; simp at this)
    fun s => funext fun j => (congrFun₂ (row s) i j).trans (by rw [diagonal_mul, add_sub_cancel_right, add_sub_cancel_right]; rfl)
  replace eq i : a i = (((p i).1 - Y.w / 2, (p i).2 - Y.w / 2) : ℂ × ℂ) :=
    Prod.ext (eq_sub_of_add_eq (congrArg Prod.fst (eq i))) (eq_sub_of_add_eq (congrArg Prod.snd (eq i)))
  have sum i : (p i).1 + (p i).2 = Y.w := by
    have le s : ‖character (a i) s‖ ≤ 1 := by
      have := entry_norm_bound_of_unitary (mul_mem (mul_mem (Unitary.star_mem hQ) (hU.unitary (a := (plane h s).sheet) (mem _))) hQ) i i
      rwa [row, mul_assoc, hQ.1, mul_one, diagonal_apply_eq] at this
    have up := le 1
    have down := le (-1)
    simp [character, Complex.norm_exp, eq] at up down
    exact_mod_cast (by linarith : ((p i).1 + (p i).2 : ℝ) = Y.w)
  refine ⟨fun i => (p i).1, fun i => Nat.le.intro (sum i), Q, hQ, Member.expUnit_surjective.forall.2 fun s => (e s).trans ?_⟩
  congr 3; funext i
  rw [Member.unitaryChar_expUnit, eq, ← sum i]
  congr 2 <;> push_cast <;> ring

theorem parameter_algebraic {P : Multiset (ℤ × ℝ)}
    (places : ∃ᵐ v, T.IsRealPlace v ∧ ∃ h, T.IsComplexChart v ψ' h ∧ ∀ z, (U (h z).sheet).trace = parameterTrace P z) :
    ∀ n ∈ P, n.2 = 0 ∧ ∃ a b : ℕ, a + b = w ∧ n.1 = a - b := by
  obtain ⟨v, ⟨real, h, chart, eq⟩, key⟩ := (places.and_eventually (ae_hasExponents conductor line agree ar irr hU)).exists
  obtain ⟨a, ha⟩ := key real h chart
  rw [ha.parameter_eq eq]
  exact Multiset.forall_mem_map_iff.2 fun i _ => ⟨rfl, a i, w - a i, by have := ha.le i; dsimp only; omega⟩

end FontaineMazurTheory.Local.Infinity
