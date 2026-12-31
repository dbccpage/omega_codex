import Gln.GaussianModel.RankTwo.Square.FunctionField.Basic
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields
import Gln.GaussianModel.MaassForms.RichFields.Subfield

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Maass Lin.Sub Filter Topology

variable {L Ω : Lin} [World L] {I ι κ : Type} [Finite ι] [Finite κ] {Θ : Integers.Theta L}
  {P : SubField L} {A B : Posn → L.Sub ι} {X : L.Sub ι} {𝒰 : Ultrafilter I} {τ : I → Posn}

instance : Unbounded (cocompact Posn) := .of_tendsto tendsto_norm_cocompact_atTop

variable (Θ P 𝒰 τ) in
def legField : SubField (FieldUltrapower 𝒰 L) := P.image (udiag 𝒰 L) ⊔ (PartialFieldEmb.ulim 𝒰 fun i => Θ.tr (τ i)).range

theorem legField_const (x : P X) : legField Θ P 𝒰 τ (udiag 𝒰 L X) := SubField.sup_left ⟨X, x, rfl⟩
theorem legField_tr (x : Θ.field X) : legField Θ P 𝒰 τ (ulim 𝒰 fun i => Θ.tr (τ i) X) := SubField.sup_right ⟨X, x, rfl⟩

variable (Θ P) in
abbrev FnField : Lin := (legField Θ P (.of (cocompact Posn)) fun t => t).lin

variable (Θ P) in
def germ (A : Posn → L.Sub ι) : (FnField Θ P).Sub ι := SubField.toLin _ (ulim (.of (cocompact Posn)) A)

variable [Sheaves L] [Places L] {Q : Square Θ}

namespace IsFn

theorem exists_limit {A : ℕ → Posn → L.Sub ι} {d : ℕ → ℝ} (a : ∀ n, Q.IsFn P (A n)) (z : Tendsto d atTop (𝓝 0))
    (h : ∀ n, ∀ m ≤ n, ∀ᶠ t in cocompact Posn, dist (A n t) (A m t) ≤ d m) (l : Θ.field ≤ P := by field_le) :
    ∃ n : Posn → ℕ, Tendsto n (cocompact Posn) atTop ∧ (Q.IsFn P fun t => A (n t) t) ∧ ∀ m, ∀ᶠ t in cocompact Posn, dist (A (n t) t) (A m t) ≤ d m := by
  obtain ⟨n, u, k⟩ := exists_slow fun n => (Set.finite_Iic n).eventually_all.2 (h n)
  have near (m) : ∀ᶠ t in cocompact Posn, dist (A (n t) t) (A m t) ≤ d m := (k.and (u.eventually_ge_atTop m)).mono fun t k => k.1 _ le_rfl m k.2
  choose S c o using fun n => (a n).sites
  refine ⟨n, u, of_near ⟨_, Set.countable_iUnion c, fun t => On.mono (o _ t) (Set.subset_iUnion S _)⟩ fun ε e => ?_, near⟩
  obtain ⟨m, s⟩ := (z.eventually_le_const e).exists
  exact ⟨_, a m, (near m).mono fun _ h => h.trans s⟩

theorem exists_mem (a : Q.IsFn P A) (l : Θ.field ≤ P := by field_le) :
    ∃ B, Q.IsFn P B ∧ (∀ t, P (B t)) ∧ Tendsto (fun t => dist (A t) (B t)) (cocompact Posn) (𝓝 0) := by
  choose R r h using fun n : ℕ => a.exists_rat (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨n, u, k⟩ := exists_slow h
  have z := squeeze_zero' (.of_forall fun _ => dist_nonneg) (k.mono fun t k => k _ le_rfl) (tendsto_one_div_add_atTop_nhds_zero_nat.comp u)
  choose S c o using fun n => (r n).sites
  refine ⟨_, of_near ⟨_, Set.countable_iUnion c, fun t => On.mono (o _ t) (Set.subset_iUnion S _)⟩
    fun ε e => ⟨A, a, by simpa only [dist_comm] using z.eventually_le_const e⟩, fun t => ?_, z⟩
  obtain ⟨_, _, X, Y, f, x, y, e⟩ := r (n t)
  exact e t ▸ Class.map _ (Class.inf _ x (l (Θ.tr_mem t y)))

theorem hasLim (a : Q.IsFn P A) (τ : I → Posn) : HasLim fun i => A (τ i) := let ⟨_, c, o⟩ := a.sites; .of_on c fun _ => o _

variable (a : Q.IsFn P A) (h : Tendsto τ 𝒰 (cocompact Posn))
include a h

theorem rk_ulim_eq_grk : rk (ulim 𝒰 fun i => A (τ i)) = grk A := have := a.hasLim τ; rk_ultralimit_eq (a.tendsto_rk.comp h)

theorem excess_ulim_eq_genericExcess (b : Q.IsFn P B) : exc (ulim 𝒰 fun i => A (τ i)) (ulim 𝒰 fun i => B (τ i)) = genericExcess A B :=
  have := a.hasLim τ; have := b.hasLim τ; tendsto_nhds_unique (tendsto_exc_ultralimit ..) ((a.tendsto_excess₂ b).comp h)

theorem legField_ulim : legField Θ P 𝒰 τ (ulim 𝒰 fun i => A (τ i)) := by
  refine ((legField Θ P 𝒰 τ).closed ι).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
  obtain ⟨R, r, d⟩ := a.exists_rat (half_pos e)
  have := a.hasLim τ; have := ((r.mono le_top).isFn (Q := Q)).hasLim τ
  refine ⟨ulim 𝒰 fun i => R (τ i), ?_, (dist_ultralimit_le (h.eventually d)).trans_lt (half_lt_self e)⟩
  obtain ⟨_, _, X, Y, f, x, y, e⟩ := r
  have := (tr (Q := Q) (P := ⊤) y).hasLim τ
  simp only [e, ultralimit_map₂, ultralimit_inf, ulim_const_eq_ultrapowerDiagonal]
  exact Class.map _ (Class.inf _ (legField_const x) (legField_tr y))

end IsFn

variable (Q) in
theorem legField_iff (l : Θ.field ≤ P) (h : Tendsto τ 𝒰 (cocompact Posn)) {Y : (FieldUltrapower 𝒰 L).Sub ι} :
    legField Θ P 𝒰 τ Y ↔ ∃ A, Q.IsFn P A ∧ (∀ t, P (A t)) ∧ ulim 𝒰 (fun i => A (τ i)) = Y := by
  refine ⟨fun y => ?_, fun ⟨A, a, _, e⟩ => e ▸ a.legField_ulim h⟩
  let k : SubField (FieldUltrapower 𝒰 L) :=
    { Mem Y := ∃ A, Q.IsFn P A ∧ ulim 𝒰 (fun i => A (τ i)) = Y
      top := ⟨_, .const (Class.top _), ultralimit_top₂⟩
      inf := by rintro _ _ _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩; have := a.hasLim τ; have := b.hasLim τ; exact ⟨_, a.inf b, ultralimit_inf ..⟩
      map := by rintro _ _ _ _ f _ ⟨A, a, rfl⟩; have := a.hasLim τ; exact ⟨_, a.map f, ultralimit_map₂ ..⟩
      comap := by rintro _ _ _ _ f _ ⟨A, a, rfl⟩; have := a.hasLim τ; exact ⟨_, a.comap f, ultralimit_comap ..⟩
      perm_mem := by rintro _ _ g _ ⟨A, a, rfl⟩; have := a.hasLim τ; exact ⟨_, a.perm g, ultralimit_perm ..⟩
      closed ι _ := isClosed_of_closure_subset fun Y m => by
        obtain ⟨Z, z, t⟩ := mem_closure_iff_seq_limit.1 m
        obtain ⟨d, -, c, d₀⟩ := cauchySeq_iff_le_tendsto_0.1 t.cauchySeq
        choose A a e using z
        have d₁ : Tendsto (fun n => d n + 1 / (n + 1)) atTop (𝓝 0) := by simpa only [add_zero] using d₀.add tendsto_one_div_add_atTop_nhds_zero_nat
        obtain ⟨n, -, b, near⟩ := IsFn.exists_limit a d₁ fun n m l => ((a n).tendsto_dist (a m)).eventually_le_const (by
          rw [← (a n).excess_ulim_eq_genericExcess h (a m), ← (a m).excess_ulim_eq_genericExcess h (a n), e, e]; exact (c n m m l le_rfl).trans_lt (lt_add_of_pos_right _ (by positivity)))
        refine ⟨_, b, tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) d₁)) t⟩
        have := b.hasLim τ; have := (a m).hasLim τ
        rw [dist_comm, ← e]; exact dist_ultralimit_le (h.eventually (near m)) }
  have m : legField Θ P 𝒰 τ ≤ k :=
    sup_le (fun _ _ _ ⟨X, x, e⟩ => ⟨_, .const x, (ulim_const_eq_ultrapowerDiagonal X).trans e⟩) fun _ _ _ ⟨X, x, e⟩ => ⟨_, .tr x, e⟩
  obtain ⟨A, a, rfl⟩ := m y
  obtain ⟨B, b, m, z⟩ := a.exists_mem
  have := a.hasLim τ; have := b.hasLim τ
  exact ⟨B, b, m, (ultralimit_eq_iff.2 (z.comp h)).symm⟩

private theorem ends : Tendsto (fun t => t) (Ultrafilter.of (cocompact Posn) : Filter Posn) (cocompact Posn) := Ultrafilter.of_le _

variable (Q) in
theorem exists_germ (Y : (FnField Θ P).Sub ι) (l : Θ.field ≤ P := by field_le) : ∃ A, Q.IsFn P A ∧ (∀ t, P (A t)) ∧ germ Θ P A = Y :=
  ((Q.legField_iff l ends).1 (SubField.incl_mem _ Y)).imp fun A ⟨a, m, e⟩ => ⟨a, m, (congrArg _ e).trans (SubField.toLin_incl ..)⟩

namespace IsFn
variable (a : Q.IsFn P A) (b : Q.IsFn P B)
include a

theorem incl_germ : SubField.incl _ (germ Θ P A) = ulim (.of (cocompact Posn)) A := SubField.incl_toLin (a.legField_ulim ends)
theorem rk_germ : rk (germ Θ P A) = grk A := (PartialRankEmbedding.rk_eq _ (a.legField_ulim ends)).trans (a.rk_ulim_eq_grk ends)

theorem germ_map (f : Mat ι κ) : germ Θ P (fun t => (A t).map f) = (germ Θ P A).map f :=
  have := a.hasLim fun t => t; (congrArg _ (ultralimit_map₂ A f)).trans (PHom.map_map _ f (a.legField_ulim ends))

theorem germ_comap (f : Mat κ ι) : germ Θ P (fun t => (A t).comap f) = (germ Θ P A).comap f :=
  have := a.hasLim fun t => t; (congrArg _ (ultralimit_comap A f)).trans (PHom.map_comap _ f (a.legField_ulim ends))

theorem germ_perm (g) : germ Θ P (fun t => perm g (A t)) = perm g (germ Θ P A) :=
  have := a.hasLim fun t => t; (congrArg _ (ultralimit_perm A g)).trans (PartialFieldEmb.map_perm _ g (a.legField_ulim ends))

theorem on_germ {S} (o : ∀ᶠ t in cocompact Posn, On S (A t)) : On S (germ Θ P A) :=
  have := a.hasLim fun t => t; (SubField.incl _).on_iff.1 (a.incl_germ ▸ on_ultralimit (ends.eventually o))

include b

theorem germ_inf : germ Θ P (fun t => A t ⊓ B t) = germ Θ P A ⊓ germ Θ P B :=
  have := a.hasLim fun t => t; have := b.hasLim fun t => t; (congrArg _ (ultralimit_inf A B)).trans (PHom.map_inf _ (a.legField_ulim ends) (b.legField_ulim ends))

theorem germ_sup : germ Θ P (fun t => A t ⊔ B t) = germ Θ P A ⊔ germ Θ P B :=
  have := a.hasLim fun t => t; have := b.hasLim fun t => t; (congrArg _ (ultralimit_sup A B)).trans (PHom.map_sup _ (a.legField_ulim ends) (b.legField_ulim ends))

theorem exc_germ_eq_genericExcess : exc (germ Θ P A) (germ Θ P B) = genericExcess A B := (PartialRankEmbedding.exc_apply_apply _ (a.legField_ulim ends) (b.legField_ulim ends)).trans (a.excess_ulim_eq_genericExcess ends b)

theorem tendsto_dist_germ : Tendsto (fun t => dist (A t) (B t)) (cocompact Posn) (𝓝 (dist (germ Θ P A) (germ Θ P B))) := by
  rw [dist_eq_excess_add_excess, a.exc_germ_eq_genericExcess b, b.exc_germ_eq_genericExcess a]; exact a.tendsto_dist b

theorem germ_eq_iff : germ Θ P A = germ Θ P B ↔ Tendsto (fun t => dist (A t) (B t)) (cocompact Posn) (𝓝 0) :=
  ⟨fun e => by simpa [e] using a.tendsto_dist_germ b, fun h => dist_eq_zero.1 (tendsto_nhds_unique (a.tendsto_dist_germ b) h)⟩

end IsFn

variable (Q) (l : Θ.field ≤ P)
include l

theorem exists_fEmb [Sited Ω] (Φ : ∀ {ι : Type} [Finite ι], (Posn → L.Sub ι) → Ω.Sub ι)
    (inf : ∀ {ι : Type} [Finite ι] {A B : Posn → L.Sub ι}, Q.IsFn P A → Q.IsFn P B → Φ (fun t => A t ⊓ B t) = Φ A ⊓ Φ B)
    (map : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {A}, Q.IsFn P A → Φ (fun t => (A t).map f) = (Φ A).map f)
    (comap : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {A}, Q.IsFn P A → Φ (fun t => (A t).comap f) = (Φ A).comap f)
    (copy : ∀ {ι : Type} [Finite ι] (g) {A : Posn → L.Sub ι}, Q.IsFn P A → Φ (fun t => perm g (A t)) = perm g (Φ A))
    (rank : ∀ {ι : Type} [Finite ι] {A : Posn → L.Sub ι}, Q.IsFn P A → rk (Φ A) = grk A) :
    ∃ σ : SitedFieldEmbedding (FnField Θ P) Ω, ∀ {ι : Type} [Finite ι] {A : Posn → L.Sub ι}, Q.IsFn P A → σ (germ Θ P A) = Φ A := by
  have mono {ι : Type} [Finite ι] {A B : Posn → L.Sub ι} (a : Q.IsFn P A) (b : Q.IsFn P B) (e : germ Θ P A = germ Θ P B) : Φ A ≤ Φ B := by
    rw [← excess_eq_zero₂, excess_eq_rank_sub_rank_inf₂, ← inf a b, rank a, rank (a.inf b), ← a.rk_germ, ← (a.inf b).rk_germ, a.germ_inf b, e, inf_idem, sub_self]
  have (ι : Type) [Finite ι] (Y : (FnField Θ P).Sub ι) : ∃ Z, ∀ A, Q.IsFn P A → germ Θ P A = Y → Z = Φ A :=
    let ⟨B, b, _, e⟩ := Q.exists_germ Y; ⟨Φ B, fun A a k => (mono b a (e.trans k.symm)).antisymm (mono a b (k.trans e.symm))⟩
  choose σ h using this
  replace h {ι : Type} [Finite ι] {A : Posn → L.Sub ι} (a) := h ι _ A a rfl
  refine ⟨⟨⟨.mk' (fun Y => σ _ Y) (fun X Y => ?_) (fun f X => ?_) fun f X => ?_, fun X => ?_⟩, fun g X => ?_⟩, h⟩ <;>
    obtain ⟨A, a, -, rfl⟩ := Q.exists_germ X
  · obtain ⟨B, b, -, rfl⟩ := Q.exists_germ Y
    rw [← a.germ_inf b, h (a.inf b), inf a b, h a, h b]
  · rw [← a.germ_map, h (a.map f), map f a, h a]
  · rw [← a.germ_comap, h (a.comap f), comap f a, h a]
  · exact (congrArg rk (h a)).trans ((rank a).trans a.rk_germ.symm)
  · show σ _ _ = perm g (σ _ _)
    rw [← a.germ_perm, h (a.perm g), copy g a, h a]

variable (h : Tendsto τ 𝒰 (cocompact Posn))
include h

theorem exists_atLegs : ∃ σ : SitedFieldEmbedding (FnField Θ P) (FieldUltrapower 𝒰 L),
    ∀ {ι : Type} [Finite ι] {A : Posn → L.Sub ι}, Q.IsFn P A → σ (germ Θ P A) = ulim 𝒰 fun i => A (τ i) :=
  Q.exists_fEmb l (fun A => ulim 𝒰 fun i => A (τ i)) (fun a b => have := a.hasLim τ; have := b.hasLim τ; ultralimit_inf ..)
    (fun _ _ a => have := a.hasLim τ; ultralimit_map₂ ..) (fun _ _ a => have := a.hasLim τ; ultralimit_comap ..)
    (fun _ _ a => have := a.hasLim τ; ultralimit_perm ..) (·.rk_ulim_eq_grk h)

def atLegs : SitedFieldEmbedding (FnField Θ P) (FieldUltrapower 𝒰 L) := (Q.exists_atLegs l h).choose

theorem atLegs_germ (a : Q.IsFn P A) : Q.atLegs l h (germ Θ P A) = ulim 𝒰 fun i => A (τ i) := (Q.exists_atLegs l h).choose_spec a

theorem range_atLegs : (Q.atLegs l h).range = legField Θ P 𝒰 τ := by
  refine le_antisymm ((SitedFieldEmbedding.range_le _).2 fun _ _ Y => ?_) fun _ _ Y y => ?_
  · obtain ⟨A, a, -, rfl⟩ := Q.exists_germ Y
    exact Q.atLegs_germ l h a ▸ a.legField_ulim h
  · obtain ⟨A, a, -, rfl⟩ := (Q.legField_iff l h).1 y
    exact Q.atLegs_germ l h a ▸ SitedFieldEmbedding.range_self ..

variable {I' : Type} {𝒰' : Ultrafilter I'} {τ' : I' → Posn} (h' : Tendsto τ' 𝒰' (cocompact Posn))

def moveLegs : PartialFieldEmb (legField Θ P 𝒰 τ) (FieldUltrapower 𝒰' L) := ((Q.atLegs l h).transfer (Q.atLegs l h')).restrict (Q.range_atLegs l h).ge

theorem moveLegs_ultralimit (a : Q.IsFn P A) : Q.moveLegs l h h' (ulim 𝒰 fun i => A (τ i)) = ulim 𝒰' fun i => A (τ' i) := by
  simp [moveLegs, ← Q.atLegs_germ l h a, ← Q.atLegs_germ l h' a]

end RankTwoForms.Square
