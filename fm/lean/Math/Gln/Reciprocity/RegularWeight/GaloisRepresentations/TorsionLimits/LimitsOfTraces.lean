import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Statements
section

open NumberField Filter
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace SequenceLimitDefs
def GaloisSequenceGroup (L : Fld) : Subgroup (ℕ → G) := Subgroup.pi Set.univ fun _ => Gal L
lemma mem_galoisSequenceGroup {L : Fld} {γ : ℕ → G} : γ ∈ GaloisSequenceGroup L ↔ ∀ n, γ n ∈ Gal L := by
  simp [GaloisSequenceGroup, Subgroup.mem_pi]
def cst {L : Fld} (g : G) (hg : g ∈ Gal L) : GaloisSequenceGroup L := ⟨fun _ => g, mem_galoisSequenceGroup.2 fun _ => hg⟩
def SeqCheb : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (p : ℕ) [Fact p.Prime] (U : Ultrafilter ℕ)
  (S : ℕ → Finset (Pl L)) (S' : ℕ → Set (Pl L)) (N : ℕ) (ψ : G → (Ql p)ˣ) (r : ℕ → (ℕ → G) → GL (Fin N) (Ql p))
  (r₀ : (ℕ → G) → GL (Fin N) (Ql p)) (A : Set (Pl L)), (U : Filter ℕ) ≤ cofinite → 0 < N →
  (∀ (Z : Finset (Pl L)), ∀ g ∈ Gal L, ∀ M : Fld, FiniteDimensional ℚ M → ∃ w φ, w ∉ Z ∧ cP w ≠ w ∧ (ψ g ≠ 1 → w ∈ A) ∧
    FrAt w φ ∧ g⁻¹ * φ ∈ Gal M) →
  (∀ k, IsInternalSequenceRep L U (fun n => S n) (r k)) → IsInternalSequenceRep L U S' r₀ →
  ∀ γ : ℕ → G, (∀ n, γ n ∈ Gal L) → ∃ (w : ∀ n, UnitaryTraceFormula.Ix N (S n)) (φ : ℕ → G),
    (∀ n, (w n).2.val = 1 ∧ (ψ ((γ n)⁻¹) ≠ 1 → (w n).1.1 ∈ A) ∧ FrAt (w n).1.1 (φ n)) ∧
    (∀ k, r k (fun n => (φ n)⁻¹) = r k γ) ∧ r₀ (fun n => (φ n)⁻¹) = r₀ γ
def LimChar : Prop := ∀ (L : Fld) (p : ℕ) [Fact p.Prime] (U : Ultrafilter ℕ) (ψ : G → (Ql p)ˣ),
  IsHom (Gal L) ψ → LocalLiftingRing.Sm (Gal L) ψ →
  ∃ χ : GaloisSequenceGroup L →* (Ql p)ˣ, (∀ g (hg : g ∈ Gal L), χ (cst g hg) = ψ g) ∧
    ∀ γ : GaloisSequenceGroup L, χ γ ≠ 1 → ∀ᶠ n in (U : Filter ℕ), ψ ((γ : ℕ → G) n) ≠ 1
def Tay : Prop := ∀ (p : ℕ) [Fact p.Prime] (Γ : Type) [Group Γ] (N : ℕ) (s : ℕ → Γ →* Matrix (Fin N) (Fin N) (Ql p))
  (t : Γ → Ql p), (∀ g, Tendsto (fun k => (s k g).trace) atTop (nhds (t g))) →
  ∃ ρ : Γ →* Matrix (Fin N) (Fin N) (Ql p), (∀ g, (ρ g).trace = t g) ∧ AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep ρ
end SequenceLimitDefs
end Classicality
end
end
section

open Filter
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open scoped Classical Matrix

noncomputable section
namespace Classicality
namespace SequenceHomSemisimple
open SequenceLimitDefs
variable {l : ℕ} [Fact l.Prime]

lemma norm_l : ‖(l : Ql l)‖ < 1 := by
  have : (l : Ql l) = ((l : ℚ_[l]) : Ql l) := by simp
  rw [this, PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one

lemma int_norm {x : Ql l} : x ∈ Ol l ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← PadicAlgCl.valuation_coe]; exact_mod_cast Iff.rfl

lemma eq_zero_of_small {x : Ql l} (h : ∀ K : ℕ, ‖x‖ ≤ ‖(l : Ql l)‖ ^ K) : x = 0 := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_l (l := l))
  exact norm_le_zero_iff.1 (ge_of_tendsto' ht h)

lemma sub_le_max (x y : Ql l) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

variable {L : Fld} {U : Ultrafilter ℕ} {S : ℕ → Set (Pl L)} {N : ℕ} {r : (ℕ → G) → GL (Fin N) (Ql l)}

lemma seq_ae [NumberField L] (h : IsInternalSequenceRep L U S r) {a b : ℕ → G} (ha : ∀ n, a n ∈ Gal L) (hb : ∀ n, b n ∈ Gal L)
    (hab : ∀ᶠ n in (U : Filter ℕ), a n = b n) : r a = r b := by
  apply Units.ext; ext i j
  rw [← sub_eq_zero]
  refine eq_zero_of_small fun K => ?_
  obtain ⟨ρ, -, h1⟩ := h.int K
  obtain ⟨n, hna, hnb, he⟩ := ((h1 a ha).and ((h1 b hb).and hab)).exists
  rw [he] at hna
  have e : (r a).val i j - (r b).val i j =
      (((ρ n (b n)).map (↑) : Matrix _ _ (Ql l)) - (r b).val) i j - (((ρ n (b n)).map (↑) : Matrix _ _ (Ql l)) - (r a).val) i j := by
    simp only [Matrix.sub_apply]; ring
  rw [e]; exact (sub_le_max _ _).trans (max_le (hnb i j) (hna i j))

lemma seq_int [NumberField L] (h : IsInternalSequenceRep L U S r) {a : ℕ → G} (ha : ∀ n, a n ∈ Gal L) (i j : Fin N) : ‖(r a).val i j‖ ≤ 1 := by
  obtain ⟨ρ, -, h1⟩ := h.int 0
  obtain ⟨n, hn⟩ := (h1 a ha).exists
  have e1 := hn i j
  rw [pow_zero] at e1
  have e2 : ‖(((ρ n (a n)).map (↑) : Matrix _ _ (Ql l))) i j‖ ≤ 1 := int_norm.1 (ρ n (a n) i j).2
  have e : (r a).val i j = ((ρ n (a n)).map (↑) : Matrix _ _ (Ql l)) i j - (((ρ n (a n)).map (↑) : Matrix _ _ (Ql l)) - (r a).val) i j := by
    simp only [Matrix.sub_apply]; ring
  rw [e]; exact (sub_le_max _ _).trans (max_le e2 e1)

lemma seq_one [NumberField L] (h : IsInternalSequenceRep L U S r) : r 1 = 1 := by
  have h1 : ∀ n, (1 : ℕ → G) n ∈ Gal L := fun n => (Gal L).one_mem
  have := h.mul 1 1 h1 h1
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)

def hom [NumberField L] (h : IsInternalSequenceRep L U S r) : GaloisSequenceGroup L →* Matrix (Fin N) (Fin N) (Ql l) where
  toFun g := (r g).val
  map_one' := by rw [show ((1 : GaloisSequenceGroup L) : ℕ → G) = 1 from rfl, seq_one h]; rfl
  map_mul' a b := by
    rw [show ((a * b : GaloisSequenceGroup L) : ℕ → G) = a * b from rfl, h.mul _ _ (mem_galoisSequenceGroup.1 a.2) (mem_galoisSequenceGroup.1 b.2)]; rfl

lemma hom_apply [NumberField L] (h : IsInternalSequenceRep L U S r) (g : GaloisSequenceGroup L) : hom h g = (r g).val := rfl

lemma hom_semisimple_of_isSemisimpleOnSequences [NumberField L] (h : IsInternalSequenceRep L U S r) (hs : IsSemisimpleOnSequences L r) : AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep (hom h) := fun V hV => by
  obtain ⟨W, h1, h2⟩ := hs V fun a ha => hV ⟨a, mem_galoisSequenceGroup.2 ha⟩
  exact ⟨W, fun g => h1 g (mem_galoisSequenceGroup.1 g.2), h2⟩
end SequenceHomSemisimple
end Classicality
end
end
section

open Filter
open AutomorphyLiftingStatement hiding Pl

noncomputable section
namespace Classicality
namespace TaylorForLimits

theorem tay (hT : WeightedShifting.TaylorZ) : SequenceLimitDefs.Tay := by
  intro p _ Γ _ N s t hs
  refine hT (Ql p) Γ N t fun Q hQ => ?_
  have h0 : ∀ k, MvPolynomial.eval (fun g => (s k g).trace) (Q.map (Int.castRingHom (Ql p))) = 0 :=
    fun k => hQ (Ql p) (s k)
  have hc : Tendsto (fun k => MvPolynomial.eval (fun g => (s k g).trace) (Q.map (Int.castRingHom (Ql p)))) atTop
      (nhds (MvPolynomial.eval t (Q.map (Int.castRingHom (Ql p))))) :=
    ((MvPolynomial.continuous_eval _).tendsto t).comp (tendsto_pi_nhds.2 hs)
  simp only [h0] at hc
  exact (tendsto_nhds_unique tendsto_const_nhds hc).symm
end TaylorForLimits
end Classicality
end
end
section

open Filter
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open scoped Classical Matrix Topology

noncomputable section
namespace Classicality
namespace SequenceLimitAssembly
open SequenceLimitDefs SequenceHomSemisimple

lemma tend_of_le {p : ℕ} [Fact p.Prime] {a : ℕ → Ql p} {b : Ql p} (h : ∀ k, ‖a k - b‖ ≤ ‖(p : Ql p)‖ ^ k) :
    Tendsto a atTop (𝓝 b) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) h
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_l)

lemma inv_ne {p : ℕ} [Fact p.Prime] {L : Fld} {ψ : G → (Ql p)ˣ} (hψ : IsHom (Gal L) ψ) {x : G} (hx : x ∈ Gal L)
    (h : ψ x ≠ 1) : ψ x⁻¹ ≠ 1 := fun e => h (by
  have h1 := hψ 1 (Gal L).one_mem 1 (Gal L).one_mem
  rw [mul_one] at h1
  have h2 : ψ 1 = 1 := (mul_eq_left.1 h1.symm)
  have h3 := hψ x hx x⁻¹ ((Gal L).inv_mem hx)
  rw [mul_inv_cancel, h2, e, mul_one] at h3
  exact h3.symm)

theorem asm (hC : SeqCheb) (hX : LimChar) : T.SeqLim := by
  intro hD hT L _ _ p _ U S S' N ψ r y r₀ y₀ A hP hU hN hψ hψs hψe hch hr hr₀ hr₀s hy₀ hy
  have hc := hC L p U S (fun n => S' n) N ψ r r₀ A hU hN hch (fun k => (hr k).1) hr₀
  obtain ⟨χ, hχ1, hχ2⟩ := hX L p U ψ hψ hψs
  choose w φ hw hrk hr0 using fun γ : GaloisSequenceGroup L => hc γ (mem_galoisSequenceGroup.1 γ.2)
  have hb : ∀ k (γ : GaloisSequenceGroup L), ‖(r k γ).val.trace - y₀ (w γ)‖ ≤ ‖(p : Ql p)‖ ^ k := by
    intro k γ
    have := (hr k).2 (w γ) (φ γ) (fun n => ⟨(hw γ n).1, Set.mem_univ _, (hw γ n).2.2⟩)
    rw [hrk γ k] at this; rw [this]; exact hy k _
  obtain ⟨ρ, hρt, hρs⟩ := TaylorForLimits.tay hT p (GaloisSequenceGroup L) N (fun k => hom (hr k).1) (fun γ => y₀ (w γ))
    fun γ => tend_of_le (hb · γ)
  obtain ⟨g0, hg0, hg0ψ⟩ := hψe 1 one_pos (Nat.one_le_iff_ne_zero.2 (by positivity))
  rw [pow_one] at hg0ψ
  have hA : ∀ g : GaloisSequenceGroup L, χ g ≠ 1 → (ρ g).trace = (hom hr₀ g).trace := by
    intro g hg
    set γ : ℕ → G := fun n => if ψ ((g : ℕ → G) n) ≠ 1 then (g : ℕ → G) n else g0 with hγ
    have hγL : ∀ n, γ n ∈ Gal L := fun n => by
      simp only [hγ]; split_ifs
      · exact mem_galoisSequenceGroup.1 g.2 n
      · exact hg0
    have hγψ : ∀ n, ψ (γ n) ≠ 1 := fun n => by
      simp only [hγ]; split_ifs with h
      · exact h
      · exact hg0ψ
    have hγe : ∀ᶠ n in (U : Filter ℕ), γ n = (g : ℕ → G) n := (hχ2 g hg).mono fun n hn => by
      simp only [hγ, if_pos hn]
    obtain ⟨w', φ', hw', hk', h0'⟩ := hc γ hγL
    have hT' : ∀ n, (w' n).2.val = 1 ∧ (w' n).1.1 ∈ A ∧ FrAt (w' n).1.1 (φ' n) := fun n =>
      ⟨(hw' n).1, (hw' n).2.1 (inv_ne hψ (hγL n) (hγψ n)), (hw' n).2.2⟩
    have e0 := hy₀ w' φ' hT'
    rw [h0', seq_ae hr₀ hγL (mem_galoisSequenceGroup.1 g.2) hγe] at e0
    have ek : ∀ k, (r k g).val.trace = y k w' := fun k => by
      have := (hr k).2 w' φ' fun n => ⟨(hT' n).1, Set.mem_univ _, (hT' n).2.2⟩
      rwa [hk', seq_ae (hr k).1 hγL (mem_galoisSequenceGroup.1 g.2) hγe] at this
    have t1 : Tendsto (fun k => (r k g).val.trace) atTop (𝓝 (r₀ g).val.trace) :=
      tend_of_le fun k => by rw [ek, e0]; exact hy k w'
    rw [hρt, hom_apply]
    exact tendsto_nhds_unique (tend_of_le (hb · g)) t1
  have hDv := hD (Ql p) (GaloisSequenceGroup L) N N χ ρ (hom hr₀) (fun e he1 he2 h => by
      obtain ⟨g, hg, hge⟩ := hψe e he1 he2
      apply hge
      have := congrArg (fun f : GaloisSequenceGroup L →* (Ql p)ˣ => f (cst g hg)) h
      simpa [MonoidHom.pow_apply, hχ1] using this) hρs (hom_semisimple_of_isSemisimpleOnSequences hr₀ hr₀s) hA
  obtain ⟨X, ε', hε', hXb⟩ := hP (GaloisSequenceGroup L) ⊤ N (fun g => r₀ g) (fun j g => r j g) (fun j => ‖(p : Ql p)‖ ^ j)
    (fun a _ b _ => hr₀.mul a b (mem_galoisSequenceGroup.1 a.2) (mem_galoisSequenceGroup.1 b.2))
    (fun j a _ b _ => (hr j).1.mul a b (mem_galoisSequenceGroup.1 a.2) (mem_galoisSequenceGroup.1 b.2))
    (fun g _ i k => seq_int hr₀ (mem_galoisSequenceGroup.1 g.2) i k) (fun j g _ i k => seq_int (hr j).1 (mem_galoisSequenceGroup.1 g.2) i k)
    (fun V hV => by
      obtain ⟨W, h1, h2⟩ := hr₀s V fun a ha => hV ⟨a, mem_galoisSequenceGroup.2 ha⟩ trivial
      exact ⟨W, fun g _ => h1 g (mem_galoisSequenceGroup.1 g.2), h2⟩)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_l)
    (fun j g _ => by
      have := hb j g
      rwa [← hρt g, hDv g, hom_apply] at this)
  refine ⟨X, fun ε hε => ?_⟩
  filter_upwards [hε'.eventually (eventually_le_nhds hε)] with k hk γ hγ a b
  have := hXb k ⟨γ, mem_galoisSequenceGroup.2 hγ⟩ trivial a b
  rw [Matrix.sub_apply] at this
  exact this.trans hk
end SequenceLimitAssembly
end Classicality
end
end
section

open Filter
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Classical

noncomputable section
namespace Classicality
namespace LimitCharacterConstruction
open SequenceLimitDefs
variable {L : Fld} {p : ℕ} [Fact p.Prime] {ψ : G → (Ql p)ˣ}

def res (N : Fld) (g : G) : N →ₐ[ℚ] Qb := (g : Qb →ₐ[ℚ] Qb).comp N.val

lemma hom_one (hψ : IsHom (Gal L) ψ) : ψ 1 = 1 := by
  have h1 := hψ 1 (Gal L).one_mem 1 (Gal L).one_mem
  rw [mul_one] at h1
  exact mul_eq_left.1 h1.symm

lemma img_fin (hψ : IsHom (Gal L) ψ) (hs : LocalLiftingRing.Sm (Gal L) ψ) : (ψ '' (Gal L : Set G)).Finite := by
  obtain ⟨N, hN, hN1⟩ := hs
  have key : ∀ g ∈ Gal L, ∀ g' ∈ Gal L, res N g = res N g' → ψ g = ψ g' := by
    intro g hg g' hg' e
    have hm : g⁻¹ * g' ∈ Gal N := by
      rw [Gal, IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have : g x = g' x := congrArg (fun f : N →ₐ[ℚ] Qb => f ⟨x, hx⟩) e
      rw [AlgEquiv.mul_apply, ← this, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    have h1 := hN1 _ (mul_mem ((Gal L).inv_mem hg) hg') hm
    have h2 := hψ g hg (g⁻¹ * g') (mul_mem ((Gal L).inv_mem hg) hg')
    rw [mul_inv_cancel_left, h1, mul_one] at h2
    exact h2.symm
  let F : (N →ₐ[ℚ] Qb) → (Ql p)ˣ := fun f => if h : ∃ g ∈ Gal L, res N g = f then ψ h.choose else 1
  refine (Set.finite_range F).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨res N g, ?_⟩
  have h : ∃ g' ∈ Gal L, res N g' = res N g := ⟨g, hg, rfl⟩
  simp only [F, dif_pos h]
  exact key _ h.choose_spec.1 _ hg h.choose_spec.2

lemma ev_const (hψ : IsHom (Gal L) ψ) (hs : LocalLiftingRing.Sm (Gal L) ψ) (U : Ultrafilter ℕ) (γ : GaloisSequenceGroup L) :
    ∃ c, ∀ᶠ n in (U : Filter ℕ), ψ ((γ : ℕ → G) n) = c := by
  have hf := img_fin hψ hs
  have hu : (⋃ c ∈ ψ '' (Gal L : Set G), {n | ψ ((γ : ℕ → G) n) = c}) ∈ U := by
    refine Filter.univ_mem' fun n => ?_
    exact Set.mem_biUnion ⟨_, mem_galoisSequenceGroup.1 γ.2 n, rfl⟩ (show ψ ((γ : ℕ → G) n) = ψ ((γ : ℕ → G) n) from rfl)
  obtain ⟨c, -, hc⟩ := (Ultrafilter.finite_biUnion_mem_iff hf).1 hu
  exact ⟨c, hc⟩

def lim (U : Ultrafilter ℕ) (ψ : G → (Ql p)ˣ) (γ : GaloisSequenceGroup L) : (Ql p)ˣ :=
  if h : ∃ c, ∀ᶠ n in (U : Filter ℕ), ψ ((γ : ℕ → G) n) = c then h.choose else 1

lemma lim_ev (hψ : IsHom (Gal L) ψ) (hs : LocalLiftingRing.Sm (Gal L) ψ) (U : Ultrafilter ℕ) (γ : GaloisSequenceGroup L) :
    ∀ᶠ n in (U : Filter ℕ), ψ ((γ : ℕ → G) n) = lim U ψ γ := by
  have h := ev_const hψ hs U γ
  rw [lim, dif_pos h]; exact h.choose_spec

lemma lim_eq (hψ : IsHom (Gal L) ψ) (hs : LocalLiftingRing.Sm (Gal L) ψ) {U : Ultrafilter ℕ} {γ : GaloisSequenceGroup L} {c : (Ql p)ˣ}
    (h : ∀ᶠ n in (U : Filter ℕ), ψ ((γ : ℕ → G) n) = c) : lim U ψ γ = c := by
  obtain ⟨n, h1, h2⟩ := ((lim_ev hψ hs U γ).and h).exists
  exact h1.symm.trans h2

theorem limChar : LimChar := by
  intro L p _ U ψ hψ hs
  have h1 : lim U ψ (1 : GaloisSequenceGroup L) = 1 := lim_eq hψ hs (Eventually.of_forall fun n => hom_one hψ)
  have h2 : ∀ a b : GaloisSequenceGroup L, lim U ψ (a * b) = lim U ψ a * lim U ψ b := fun a b =>
    lim_eq hψ hs (((lim_ev hψ hs U a).and (lim_ev hψ hs U b)).mono fun n h => by
      rw [← h.1, ← h.2]; exact hψ _ (mem_galoisSequenceGroup.1 a.2 n) _ (mem_galoisSequenceGroup.1 b.2 n))
  refine ⟨MonoidHom.mk ⟨lim U ψ, h1⟩ h2, fun g hg => lim_eq hψ hs (Eventually.of_forall fun n => rfl),
    fun γ hγ => (lim_ev hψ hs U γ).mono fun n hn e => hγ (hn.symm.trans e)⟩
end LimitCharacterConstruction
end Classicality
end
end
section

open Filter
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open scoped Classical Matrix

noncomputable section
namespace Classicality
namespace DiagonalGaloisSequence
open SequenceLimitDefs SequenceHomSemisimple
variable {l : ℕ} [Fact l.Prime] {N : ℕ}

def Good (L : Fld) (ρ : G → Matrix (Fin N) (Fin N) (Ol l)) (K : ℕ) (M : Fld) : Prop :=
  FiniteDimensional ℚ M ∧ ∀ g ∈ Gal L, ∀ h ∈ Gal L ⊓ Gal M, FramedDeformation.CrystallineBox.Small K ((ρ (g * h) - ρ g).map (↑) : Matrix _ _ (Ql l))

lemma add_le_max' (x y : Ql l) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := IsUltrametricDist.norm_add_le_max x y

lemma gal_anti {M M' : Fld} (h : M ≤ M') : Gal M' ≤ Gal M := fun g hg => by
  rw [Gal, IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  exact fun x hx => hg x (h hx)

theorem diag {L : Fld} [NumberField L] {U : Ultrafilter ℕ} (R : ℕ → (ℕ → G) → GL (Fin N) (Ql l))
    (hR : ∀ i, ∃ T, IsInternalSequenceRep L U T (R i)) (hU : (U : Filter ℕ) ≤ cofinite) :
    ∃ M : ℕ → Fld, (∀ n, FiniteDimensional ℚ (M n)) ∧ ∀ a b : ℕ → G, (∀ n, a n ∈ Gal L) → (∀ n, b n ∈ Gal L) →
      (∀ n, (a n)⁻¹ * b n ∈ Gal (M n)) → ∀ i, R i b = R i a := by
  have hρ : ∀ i K, ∃ ρ : ℕ → G → Matrix (Fin N) (Fin N) (Ol l), (∀ᶠ n in (U : Filter ℕ), ∃ M, Good L (ρ n) K M) ∧
      ∀ a, (∀ n, a n ∈ Gal L) → ∀ᶠ n in (U : Filter ℕ),
        FramedDeformation.CrystallineBox.Small K ((ρ n (a n)).map (↑) - (R i a).val : Matrix _ _ (Ql l)) := fun i K => by
    obtain ⟨T, hT⟩ := hR i
    obtain ⟨ρ, h1, h2⟩ := hT.int K
    exact ⟨ρ, h1.mono fun n hn => hn.1, h2⟩
  choose ρ hρev hρapp using hρ
  have hM : ∀ i K n, ∃ M : Fld, FiniteDimensional ℚ M ∧ ((∃ M', Good L (ρ i K n) K M') → Good L (ρ i K n) K M) :=
    fun i K n => by
      by_cases h : ∃ M', Good L (ρ i K n) K M'
      · exact ⟨h.choose, h.choose_spec.1, fun _ => h.choose_spec⟩
      · exact ⟨⊥, inferInstance, fun h' => (h h').elim⟩
  choose Mc hMc1 hMc2 using hM
  refine ⟨fun n => ⨆ (i : Fin (n + 1)) (K : Fin (n + 1)), Mc i K n, fun n => ?_, ?_⟩
  · have : ∀ i : Fin (n + 1), FiniteDimensional ℚ ↥(⨆ K : Fin (n + 1), Mc i K n) := fun i => by
      have := fun K : Fin (n + 1) => hMc1 i K n
      exact IntermediateField.finiteDimensional_iSup_of_finite
    exact IntermediateField.finiteDimensional_iSup_of_finite
  intro a b ha hb hab i
  apply Units.ext; ext x y
  rw [← sub_eq_zero]
  refine eq_zero_of_small fun K => ?_
  have hcof : ∀ᶠ n in (U : Filter ℕ), max i K ≤ n :=
    hU (Nat.cofinite_eq_atTop ▸ eventually_ge_atTop (max i K))
  obtain ⟨n, hn, hg, ha', hb'⟩ := (hcof.and ((hρev i K).and ((hρapp i K a ha).and (hρapp i K b hb)))).exists
  have hG := hMc2 i K n hg
  have hsub : Gal (⨆ (i : Fin (n + 1)) (K : Fin (n + 1)), Mc i K n) ≤ Gal (Mc i K n) :=
    gal_anti (le_iSup_of_le (⟨i, by omega⟩ : Fin (n + 1)) (le_iSup_of_le (⟨K, by omega⟩ : Fin (n + 1)) le_rfl))
  have hsm := hG.2 (a n) (ha n) ((a n)⁻¹ * b n) ⟨(Gal L).mul_mem ((Gal L).inv_mem (ha n)) (hb n), hsub (hab n)⟩
  rw [mul_inv_cancel_left] at hsm
  have e : (R i b).val x y - (R i a).val x y =
      (((ρ i K n (a n)).map (↑) : Matrix _ _ (Ql l)) - (R i a).val) x y -
        (((ρ i K n (b n)).map (↑) : Matrix _ _ (Ql l)) - (R i b).val) x y +
      ((ρ i K n (b n) - ρ i K n (a n)).map (↑) : Matrix _ _ (Ql l)) x y := by
    simp only [Matrix.sub_apply, Matrix.map_apply, AddSubgroupClass.coe_sub]; ring
  rw [e]
  exact (add_le_max' _ _).trans (max_le ((sub_le_max _ _).trans (max_le (ha' x y) (hb' x y))) (hsm x y))
end DiagonalGaloisSequence
end Classicality
end
end
section

open Filter
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open scoped Classical Matrix

noncomputable section
namespace Classicality
namespace ChebotarevAlongSequence
open SequenceLimitDefs

theorem seqCheb : SeqCheb := by
  intro L _ _ p _ U S S' N ψ r r₀ A hU hN hch hr hr₀ γ hγ
  let R : ℕ → (ℕ → G) → GL (Fin N) (Ql p) := fun i => Nat.casesOn i r₀ fun k => r k
  obtain ⟨M, hM, hMR⟩ := DiagonalGaloisSequence.diag R (fun i => by
    cases i with
    | zero => exact ⟨_, hr₀⟩
    | succ k => exact ⟨_, hr k⟩) hU
  have hn : ∀ n, ∃ (w : Pl L) (φ : G), w ∉ S n ∧ cP w ≠ w ∧ (ψ ((γ n)⁻¹) ≠ 1 → w ∈ A) ∧ FrAt w φ ∧
      (γ n)⁻¹⁻¹ * φ ∈ Gal ((M n).map (γ n : Qb →ₐ[ℚ] Qb)) := fun n => by
    have : FiniteDimensional ℚ ((M n).map (γ n : Qb →ₐ[ℚ] Qb)) := by
      have := hM n
      exact LinearEquiv.finiteDimensional (IntermediateField.equivMap (M n) (γ n : Qb →ₐ[ℚ] Qb)).toLinearEquiv
    exact hch (S n) _ ((Gal L).inv_mem (hγ n)) _ this
  choose w φ hwS hwc hwA hwF hwM using hn
  have hφL : ∀ n, φ n ∈ Gal L := fun n => by
    obtain ⟨P, -, hP⟩ := hwF n
    exact hP.1
  have key : ∀ n, (γ n)⁻¹ * (φ n)⁻¹ ∈ Gal (M n) := fun n => by
    have h := hwM n
    rw [inv_inv, Gal, IntermediateField.mem_fixingSubgroup_iff] at h
    rw [Gal, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have h1 := h ((γ n) x) ((IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩)
    rw [AlgEquiv.mul_apply] at h1
    have h2 : (φ n) ((γ n) x) = x := (γ n).injective h1
    rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, AlgEquiv.symm_apply_eq]
    exact h2.symm
  have hφi : ∀ n, (φ n)⁻¹ ∈ Gal L := fun n => (Gal L).inv_mem (hφL n)
  refine ⟨fun n => (⟨w n, hwS n, hwc n⟩, ⟨1, by omega⟩), φ, fun n => ⟨rfl, hwA n, hwF n⟩,
    fun k => hMR γ _ hγ hφi key (k + 1), hMR γ _ hγ hφi key 0⟩
end ChebotarevAlongSequence
end Classicality
end
end
section

namespace Classicality
theorem seqLim_holds : Classicality.T.SeqLim := SequenceLimitAssembly.asm ChebotarevAlongSequence.seqCheb LimitCharacterConstruction.limChar
end Classicality

end
