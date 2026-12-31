import Gln.Motives.AbelianVarieties.Weights.Representation.Semisimple

noncomputable section
set_option linter.unusedSectionVars false
namespace Weights.Purity
open Weights.Statement Weights.Rep Module TensorProduct
open Motives.Galois (Coeff trace_eq_add)

variable {k G G' V U : Type} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Group G']
  [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup U] [Module k U] [FiniteDimensional k U]
  {ρ : Representation k G V} {τ : Representation k G U} {m m' a : G → Multiset k}

def spec (ρ : Representation k G V) (σ : G) : Multiset k := eigs (ρ σ)

def IsSpec (m : G → Multiset k) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V) (_ : FiniteDimensional k V) (ρ : Representation k G V), spec ρ = m

def IsIrr (m : G → Multiset k) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V) (_ : FiniteDimensional k V) (ρ : Representation k G V),
    ρ.IsIrreducible ∧ spec ρ = m

def tr (m : G → Multiset k) (σ : G) : k := (m σ).sum
def tensor (m m' : G → Multiset k) (σ : G) : Multiset k := (m σ ×ˢ m' σ).map fun a => a.1 * a.2
def dual (m : G → Multiset k) (σ : G) : Multiset k := (m σ).map (·⁻¹)
def wedge (n : ℕ) (m : G → Multiset k) (σ : G) : Multiset k := ((m σ).powersetCard n).map Multiset.prod

theorem isSpec (ρ : Representation k G V) : IsSpec (spec ρ) := ⟨V, _, _, ‹_›, ρ, rfl⟩

theorem IsIrr.isSpec (h : IsIrr m) : IsSpec m := by
  obtain ⟨V, _, _, _, ρ, -, rfl⟩ := h; exact Purity.isSpec ρ

@[simp] theorem tr_spec (ρ : Representation k G V) : tr (spec ρ) = ρ.character :=
  funext fun _ => (trace_eq_sum _).symm

@[simp] theorem tr_zero : tr (0 : G → Multiset k) = 0 := rfl

@[simp] theorem tr_add : tr (m + m') = tr m + tr m' := funext fun _ => Multiset.sum_add _ _

@[simp] theorem tr_tensor : tr (tensor m m') = tr m * tr m' := by
  ext σ
  simp only [tr, tensor, Pi.mul_apply]
  induction m σ using Multiset.induction with
  | empty => simp
  | cons x s ih => simpa [ih, add_mul] using Multiset.sum_map_mul_left (s := m' σ) (a := x) (f := id)

theorem dual_add : dual (m + m') = dual m + dual m' := funext fun _ => Multiset.map_add _ _ _

theorem mem_spec {σ : G} {z : k} : z ∈ spec ρ σ ↔ ∃ v, v ≠ 0 ∧ ρ σ v = z • v := by
  rw [spec, eigs, Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
    ← End.hasEigenvalue_iff_isRoot_charpoly, End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  simp [and_comm]

theorem spec_eq_add {W : Type} [AddCommGroup W] [Module k W] [FiniteDimensional k W] {π : Representation k G W}
    (h : ∀ σ, LinearMap.trace k _ (π σ) = LinearMap.trace k _ (ρ σ) + LinearMap.trace k _ (τ σ)) :
    spec π = spec ρ + spec τ :=
  funext fun σ => multiset_eq_of_sum_pow fun j => by simpa [spec, trace_eq_sum, eigs_pow] using h (σ ^ j)

theorem spec_congr (f : V →ₗ[k] U) (hf : Function.Bijective f) (h : ∀ σ x, f (ρ σ x) = τ σ (f x)) :
    spec ρ = spec τ := by
  funext σ
  let e := LinearEquiv.ofBijective f hf
  have : e.conj (ρ σ) = τ σ := LinearMap.ext fun x => (h σ _).trans (congrArg _ (e.apply_symm_apply x))
  rw [spec, spec, eigs, eigs, ← this, e.charpoly_conj]

theorem spec_sub_quot (ρ : Representation k G V) (W : Submodule k V) (h : ∀ g, W ≤ W.comap (ρ g)) :
    spec ρ = spec (ρ.subrepresentation W h) + spec (ρ.quotient W h) :=
  spec_eq_add fun σ => trace_eq_add W (ρ σ) (h σ)

theorem spec_of_surjective (f : V →ₗ[k] U) (hf : Function.Surjective f) (h : ∀ σ x, f (ρ σ x) = τ σ (f x)) :
    ∃ m, IsSpec m ∧ spec ρ = spec τ + m := by
  have hk (g) : f.ker ≤ f.ker.comap (ρ g) := fun x hx => by simp_all
  refine ⟨_, isSpec (ρ.subrepresentation _ hk), ?_⟩
  rw [spec_sub_quot ρ _ hk, add_comm, spec_congr (τ := τ) _ (f.quotKerEquivOfSurjective hf).bijective]
  rintro σ ⟨x⟩
  exact h σ x

theorem spec_of_injective (f : V →ₗ[k] U) (hf : Function.Injective f) (h : ∀ σ x, f (ρ σ x) = τ σ (f x)) :
    ∃ m, IsSpec m ∧ spec τ = spec ρ + m := by
  have hk (g) : f.range ≤ f.range.comap (τ g) := by rintro _ ⟨x, rfl⟩; exact ⟨_, h g x⟩
  refine ⟨_, isSpec (τ.quotient _ hk), ?_⟩
  rw [spec_sub_quot τ _ hk, spec_congr (ρ := ρ) (τ := τ.subrepresentation _ hk) _ (LinearEquiv.ofInjective f hf).bijective]
  exact fun σ x => Subtype.ext (h σ x)

theorem spec_eq_zero [Subsingleton V] (ρ : Representation k G V) : spec ρ = 0 :=
  funext fun _ => Multiset.card_eq_zero.1 ((card_eigs _).trans finrank_zero_of_subsingleton)

namespace IsSpec

theorem zero : IsSpec (0 : G → Multiset k) := spec_eq_zero (Representation.trivial k G (Fin 0 → k)) ▸ isSpec _

theorem add (h : IsSpec m) (h' : IsSpec m') : IsSpec (m + m') := by
  obtain ⟨V, _, _, _, ρ, rfl⟩ := h
  obtain ⟨U, _, _, _, τ, rfl⟩ := h'
  exact ⟨_, _, _, inferInstance, ρ.prod τ, spec_eq_add fun σ => LinearMap.trace_prodMap' _ _⟩

theorem sum {l : Multiset (G → Multiset k)} (h : ∀ a ∈ l, IsSpec a) : IsSpec l.sum :=
  Multiset.sum_induction _ _ (fun _ _ => add) zero h

theorem tensor (h : IsSpec m) (h' : IsSpec m') : IsSpec (tensor m m') := by
  obtain ⟨V, _, _, _, ρ, rfl⟩ := h
  obtain ⟨U, _, _, _, τ, rfl⟩ := h'
  exact ⟨_, _, _, inferInstance, ρ.tprod τ, funext (eigs_tprod ρ τ)⟩

theorem dual (h : IsSpec m) : IsSpec (dual m) := by
  obtain ⟨V, _, _, _, ρ, rfl⟩ := h
  exact ⟨_, _, _, inferInstance, ρ.dual, funext (eigs_dual ρ)⟩

theorem wedge (h : IsSpec m) (n : ℕ) : IsSpec (wedge n m) := by
  obtain ⟨V, _, _, _, ρ, rfl⟩ := h
  exact ⟨_, _, _, inferInstance, extPow ρ n, funext (eigs_extPow ρ n)⟩

theorem comp (h : IsSpec m) (f : G' →* G) : IsSpec (m ∘ f) := by
  obtain ⟨V, _, _, _, ρ, rfl⟩ := h
  exact isSpec (ρ.comp f)

theorem pow (h : IsSpec m) (σ : G) (n : ℕ) : m (σ ^ n) = (m σ).map (· ^ n) := by
  obtain ⟨V, _, _, _, ρ, rfl⟩ := h
  simp [spec, eigs_pow]

theorem ne_zero (h : IsSpec m) {σ z} (hz : z ∈ m σ) : z ≠ 0 := by
  obtain ⟨V, _, _, _, ρ, rfl⟩ := h
  obtain ⟨v, hv, e⟩ := mem_spec.1 hz
  rintro rfl
  exact hv (by simpa using congrArg (ρ σ⁻¹) e)

theorem card (h : IsSpec m) : ∃ d, ∀ σ, (m σ).card = d := by
  obtain ⟨V, _, _, _, ρ, rfl⟩ := h
  exact ⟨_, fun _ => card_eigs _⟩

theorem wedge_succ (h : IsSpec m) (n : ℕ) :
    ∃ m', IsSpec m' ∧ Purity.tensor m (Purity.wedge n m) = Purity.wedge (n + 1) m + m' := by
  obtain ⟨V, _, _, _, ρ, rfl⟩ := h
  have e (n) : Purity.wedge n (spec ρ) = spec (extPow ρ n) := (funext (eigs_extPow ρ n)).symm
  rw [e, e, ← show spec (ρ.tprod (extPow ρ n)) = Purity.tensor (spec ρ) (spec (extPow ρ n)) from funext (eigs_tprod _ _)]
  let f : V ⊗[k] ⋀[k]^n V →ₗ[k] ⋀[k]^(n + 1) V :=
    lift (exteriorPower.alternatingMapLinearEquiv.toLinearMap ∘ₗ (exteriorPower.ιMulti k (n + 1)).curryLeft)
  have hf (v w) : f (v ⊗ₜ exteriorPower.ιMulti k n w) = exteriorPower.ιMulti k (n + 1) (Matrix.vecCons v w) := by
    simp [f]
  refine spec_of_surjective f ?_ fun σ => LinearMap.congr_fun (f := f ∘ₗ ρ.tprod (extPow ρ n) σ)
    (g := extPow ρ (n + 1) σ ∘ₗ f) ?_
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← exteriorPower.ιMulti_span, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    exact ⟨_, (hf _ _).trans (congrArg _ (Matrix.cons_head_tail w))⟩
  · refine TensorProduct.ext (LinearMap.ext fun v => exteriorPower.linearMap_ext (AlternatingMap.ext fun w => ?_))
    change f (ρ σ v ⊗ₜ exteriorPower.map n (ρ σ) (exteriorPower.ιMulti k n w)) =
      exteriorPower.map (n + 1) (ρ σ) (f (v ⊗ₜ exteriorPower.ιMulti k n w))
    rw [hf, exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti, hf]
    exact congrArg _ (Fin.comp_cons _ _ _).symm

end IsSpec

def From (ρ : Representation k G V) (m : G → Multiset k) : Prop :=
  ∃ (U : Type) (_ : AddCommGroup U) (_ : Module k U) (_ : FiniteDimensional k U) (τ : Representation k G U)
    (L : End k V →ₗ[k] End k U), spec τ = m ∧ ∀ σ, τ σ = L (ρ σ)

theorem From.isSpec (h : From ρ m) : IsSpec m := by
  obtain ⟨V, _, _, _, ρ, -, rfl, -⟩ := h; exact Purity.isSpec ρ

theorem From.zero : From ρ 0 :=
  ⟨Fin 0 → k, _, _, inferInstance, .trivial k G _, 0, spec_eq_zero _, fun _ => Subsingleton.elim _ _⟩

theorem From.add (h : From ρ m) (h' : From ρ m') : From ρ (m + m') := by
  obtain ⟨U, _, _, _, τ, L, rfl, h⟩ := h
  obtain ⟨U', _, _, _, τ', L', rfl, h'⟩ := h'
  exact ⟨_, _, _, inferInstance, τ.prod τ', LinearMap.prodMapLinear k U U' U U' k ∘ₗ L.prod L',
    spec_eq_add fun σ => LinearMap.trace_prodMap' _ _, fun σ => congrArg₂ LinearMap.prodMap (h σ) (h' σ)⟩

theorem From.exists_rep (h : From ρ m) {d : ℕ} {σ : G} (hd : (m σ).card = d) :
    ∃ (τ : Representation k G (Fin d → k)) (L : End k V →ₗ[k] End k (Fin d → k)), spec τ = m ∧ ∀ σ, τ σ = L (ρ σ) := by
  obtain ⟨U, _, _, _, τ, L, rfl, h⟩ := h
  let e := (finBasisOfFinrankEq k U ((card_eigs _).symm.trans hd)).equivFun
  exact ⟨(e.conjRingEquiv : End k U →* End k (Fin d → k)).comp τ, e.conj.toLinearMap ∘ₗ L,
    (spec_congr e.toLinearMap e.bijective fun σ x => by simp).symm, fun σ => congrArg e.conj (h σ)⟩

theorem exists_subquotient {A B : Subrepresentation ρ} (h : A ⋖ B) :
    ∃ a, IsIrr a ∧ From ρ a ∧ spec B.toRepresentation = spec A.toRepresentation + a ∧
      ∀ σ z, z ∈ a σ ↔ ∃ v ∈ B, v ∉ A ∧ ρ σ v - z • v ∈ A := by
  let W := A.toSubmodule.comap B.toSubmodule.subtype
  have hW (g) : W ≤ W.comap (B.toRepresentation g) := fun x hx => A.apply_mem_toSubmodule g hx
  have zero (x : B.toSubmodule) : W.mkQ x = 0 ↔ x.1 ∈ A := Submodule.Quotient.mk_eq_zero W
  let π := B.toRepresentation.quotient W hW
  refine ⟨spec π, ⟨_, _, _, inferInstance, π, ?_, rfl⟩, ?_, ?_, fun σ z => ?_⟩
  · obtain ⟨v, vB, vA⟩ := SetLike.exists_of_lt h.lt
    have : Nontrivial (Subrepresentation π) := ⟨⊥, ⊤, fun e => vA ((zero ⟨v, vB⟩).1
      (show _ ∈ (⊥ : Subrepresentation π) from e ▸ trivial))⟩
    refine ⟨fun X => ?_⟩
    let Y : Subrepresentation ρ := ⟨(X.toSubmodule.comap W.mkQ).map B.toSubmodule.subtype, by
      rintro g _ ⟨x, hx, rfl⟩
      exact ⟨B.toRepresentation g x, X.apply_mem_toSubmodule g hx, rfl⟩⟩
    refine (h.eq_or_eq (c := Y) (fun x hx => ⟨⟨x, h.le hx⟩, ?_, rfl⟩) (by rintro _ ⟨x, -, rfl⟩; exact x.2)).imp
      (fun e => eq_bot_iff.2 ?_) fun e => eq_top_iff.2 ?_
    · change W.mkQ _ ∈ X.toSubmodule
      rw [(zero _).2 hx]; exact zero_mem _
    · rintro ⟨x⟩ hx
      exact (zero x).2 (e.le ⟨x, hx, rfl⟩)
    · rintro ⟨x⟩ -
      obtain ⟨y, hy, e⟩ := e.ge x.2
      exact (Subtype.ext e : y = x) ▸ hy
  · obtain ⟨s, hs⟩ := W.mkQ.exists_rightInverse_of_surjective W.range_mkQ
    obtain ⟨r, hr⟩ := B.toSubmodule.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
    refine ⟨_, _, _, inferInstance, π, LinearMap.llcomp k _ _ _ (W.mkQ ∘ₗ r) ∘ₗ
      LinearMap.lcomp k V (B.toSubmodule.subtype ∘ₗ s), rfl, fun σ => LinearMap.ext fun x => ?_⟩
    exact (congrArg (π σ) (LinearMap.congr_fun hs x)).symm.trans
      (congrArg W.mkQ (LinearMap.congr_fun hr (B.toRepresentation σ (s x)))).symm
  · rw [spec_sub_quot _ W hW]
    exact congrArg (· + _) (spec_congr _ (Submodule.comapSubtypeEquivOfLe (p := A.toSubmodule) h.le).bijective
      fun _ _ => rfl)
  · have (x : B.toSubmodule) : π σ (W.mkQ x) = z • W.mkQ x ↔ ρ σ x - z • x.1 ∈ A := Submodule.Quotient.eq W
    rw [mem_spec, W.mkQ_surjective.exists]
    simp only [this, Ne, zero]
    exact ⟨fun ⟨x, h⟩ => ⟨x, x.2, h⟩, fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩⟩

theorem exists_series (ρ : Representation k G V) : ∃ l : Multiset (G → Multiset k), spec ρ = l.sum ∧
    ∀ a ∈ l, IsIrr a ∧ From ρ a ∧
      ∃ A B : Subrepresentation ρ, A ⋖ B ∧ ∀ σ z, z ∈ a σ ↔ ∃ v ∈ B, v ∉ A ∧ ρ σ v - z • v ∈ A := by
  have mono : StrictMono (Subrepresentation.toSubmodule (ρ := ρ)) := fun _ _ h => h
  have := mono.wellFoundedLT
  have := mono.wellFoundedGT
  rw [← spec_congr (ρ := (⊤ : Subrepresentation ρ).toRepresentation) (τ := ρ) _ Submodule.topEquiv.bijective
    fun _ _ => rfl]
  induction (⊤ : Subrepresentation ρ) using WellFoundedLT.induction with | _ B ih
  rcases (bot_le (a := B)).eq_or_lt with rfl | h
  · have : Subsingleton (⊥ : Subrepresentation ρ).toSubmodule := inferInstanceAs (Subsingleton (⊥ : Submodule k V))
    exact ⟨0, spec_eq_zero _, by simp⟩
  obtain ⟨A, -, h⟩ := exists_le_covBy_of_lt h
  obtain ⟨l, e, hl⟩ := ih A h.lt
  obtain ⟨a, ha, fr, e', mem⟩ := exists_subquotient h
  exact ⟨a ::ₘ l, by rw [e', e, Multiset.sum_cons, add_comm], Multiset.forall_mem_cons.2 ⟨⟨ha, fr, A, B, h, mem⟩, hl⟩⟩

theorem IsSpec.exists_sum (h : IsSpec m) : ∃ l : Multiset (G → Multiset k), m = l.sum ∧ ∀ a ∈ l, IsIrr a := by
  obtain ⟨V, _, _, _, ρ, rfl⟩ := h
  exact (exists_series ρ).imp fun l h => ⟨h.1, fun a ha => (h.2 a ha).1⟩

def Misses (f : G → k) : Prop := IsClassFun f ∧ Coeff 1 f 0

theorem misses_iff (ρ : Representation k G V) : Misses ρ.character ↔ multiplicityOf ρ (1 : G →* k) = 0 :=
  ⟨fun h => Nat.cast_eq_zero.1 (coeff_unique h.1 (coeff_character ρ 1) h.2),
    fun h => ⟨isClassFun_character ρ, by simpa only [h, Nat.cast_zero] using coeff_character ρ 1⟩⟩

theorem Misses.zero : Misses (0 : G → k) :=
  ⟨fun _ _ => rfl, coeff_sum (∅ : Finset Unit) 0 (f := 0) (a := 0) (by simp) (by simp)⟩

theorem Misses.add {f g : G → k} (hf : Misses f) (hg : Misses g) : Misses (f + g) :=
  ⟨fun σ τ => congrArg₂ (· + ·) (hf.1 σ τ) (hg.1 σ τ), by simpa using hf.2.add hg.2 hf.1⟩

theorem Misses.of_add (h : Misses (tr m + tr m')) (hm : IsSpec m) (hm' : IsSpec m') : Misses (tr m) := by
  obtain ⟨V, _, _, _, ρ, rfl⟩ := hm
  obtain ⟨U, _, _, _, τ, rfl⟩ := hm'
  simp only [tr_spec] at h ⊢
  have := coeff_unique h.1 ((coeff_character ρ 1).add (coeff_character τ 1) (isClassFun_character ρ)) h.2
  exact (misses_iff ρ).2 (Nat.eq_zero_of_add_eq_zero_right (by exact_mod_cast this))

theorem Misses.sum {l : Multiset (G → Multiset k)} {f : G → k} (h : ∀ a ∈ l, Misses (tr a * f)) :
    Misses (tr l.sum * f) :=
  Multiset.sum_induction (fun a => Misses (tr a * f)) _ (fun a b ha hb => by simpa [add_mul] using ha.add hb)
    (by simpa using Misses.zero) h

theorem IsSpec.not_misses (h : IsSpec m) (h0 : m 1 ≠ 0) : ¬ Misses (tr m * tr (Purity.dual m)) := by
  obtain ⟨V, _, _, _, ρ, rfl⟩ := h
  have : Nontrivial V := nontrivial_of_finrank_pos (card_eigs (ρ 1) ▸ Multiset.card_pos.2 h0)
  have e : tr (spec ρ) * tr (Purity.dual (spec ρ)) = (ρ.linHom ρ).character := by
    rw [← show spec ρ.dual = Purity.dual (spec ρ) from funext (eigs_dual ρ)]
    ext σ; simp [mul_comm]
  rw [e, misses_iff]
  exact Nat.one_le_iff_ne_zero.1 (one_le_multiplicityOf_linHom ρ)

theorem IsIrr.ne_zero (h : IsIrr a) (σ : G) : a σ ≠ 0 := by
  obtain ⟨V, _, _, _, ρ, h, rfl⟩ := h
  intro e
  have : Subsingleton V := finrank_zero_iff.1 ((card_eigs (ρ σ)).symm.trans (congrArg Multiset.card e))
  exact bot_ne_top (α := Subrepresentation ρ) (Subrepresentation.ext (Subsingleton.elim _ _))

theorem IsIrr.inv_mem (ha : IsIrr a) (hm : IsSpec m) (h : ¬ Misses (tr a * tr m)) {σ z} (hz : z ∈ a σ) :
    z⁻¹ ∈ m σ := by
  obtain ⟨l, rfl, hl⟩ := hm.exists_sum
  obtain ⟨b, mem, h⟩ : ∃ b ∈ l, ¬ Misses (tr b * tr a) := by
    by_contra! n; exact h (mul_comm (tr a) _ ▸ Misses.sum n)
  clear * - h hl hz ha mem
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem mem
  rw [Multiset.sum_cons]
  refine Multiset.mem_add.2 (.inl ?_)
  obtain ⟨V, _, _, _, ρ, iρ, rfl⟩ := ha
  obtain ⟨U, _, _, _, τ, iτ, rfl⟩ := hl b mem
  rw [tr_spec, tr_spec, ← Representation.char_tensor, misses_iff,
    multiplicityOf_semisimple (semisimple_tprod inferInstance inferInstance), Submodule.finrank_eq_zero] at h
  obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff _).1 h
  have fix (g) : τ.tprod ρ g x = x := by simpa using End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hx g)
  let F : U ⊗[k] V ≃ₗ[k] Dual k U →ₗ[k] V := ((evalEquiv k U).rTensor V).trans (dualTensorHomEquiv k _ V)
  have hF (u v l) : F (u ⊗ₜ v) l = l u • v := by simp [F]
  have comm (g l) : F x (τ.dual g l) = ρ g (F x l) := by
    have (y : U ⊗[k] V) : F (τ.tprod ρ g y) (τ.dual g l) = ρ g (F y l) := by
      induction y with
      | tmul u v => simp [hF, Dual.transpose_apply]
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    rw [← this, fix]
  let Y : Subrepresentation ρ := ⟨(F x).range, by rintro g _ ⟨l, rfl⟩; exact ⟨_, comm g l⟩⟩
  have top : Y = ⊤ := (eq_bot_or_eq_top Y).resolve_left fun e =>
    x0 (F.map_eq_zero_iff.1 (LinearMap.range_eq_bot.1 (congrArg Subrepresentation.toSubmodule e)))
  obtain ⟨c, -, e⟩ := spec_of_surjective (ρ := τ.dual) (F x)
    (LinearMap.range_eq_top.1 (congrArg Subrepresentation.toSubmodule top)) comm
  have : z ∈ spec τ.dual σ := e ▸ Multiset.mem_add.2 (.inl hz)
  rw [spec, eigs_dual] at this
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 this
  rwa [inv_inv]

variable {ι ι' : Type} {P : ι → G → k → Prop}

def Mixed (P : ι → G → k → Prop) (m : G → Multiset k) : Prop :=
  ∃ l : Multiset (G → Multiset k), m = l.sum ∧ ∀ a ∈ l, IsSpec a ∧ ∃ w, ∀ σ, ∀ z ∈ a σ, P w σ z

theorem Mixed.zero : Mixed P 0 := ⟨0, rfl, by simp⟩

theorem Mixed.cons (h : Mixed P m) (ha : IsSpec a) {w} (hw : ∀ σ, ∀ z ∈ a σ, P w σ z) : Mixed P (a + m) := by
  obtain ⟨l, rfl, hl⟩ := h
  exact ⟨a ::ₘ l, by simp, Multiset.forall_mem_cons.2 ⟨⟨ha, w, hw⟩, hl⟩⟩

theorem Mixed.irr (h : Mixed P (a + m)) (ha : IsIrr a) (hm : IsSpec m) : ∃ w, ∀ σ, ∀ z ∈ a σ, P w σ z := by
  obtain ⟨l, e, hl⟩ := h
  by_contra n
  have : Misses (tr a * tr (dual l.sum)) := by
    refine Multiset.sum_induction (fun b => Misses (tr a * tr (dual b))) _
      (fun b c hb hc => by simpa [dual_add, mul_add] using hb.add hc)
      (by simpa [show dual (0 : G → Multiset k) = 0 from rfl] using Misses.zero) fun b hb => ?_
    obtain ⟨sb, w, hw⟩ := hl b hb
    exact by_contra fun h => n ⟨w, fun σ z hz => hw σ z (by simpa [dual] using ha.inv_mem sb.dual h hz)⟩
  rw [← e, dual_add, tr_add, mul_add, ← tr_tensor, ← tr_tensor] at this
  exact ha.isSpec.not_misses (ha.ne_zero 1)
    (by simpa using this.of_add (ha.isSpec.tensor ha.isSpec.dual) (ha.isSpec.tensor hm.dual))

theorem Mixed.of_add (h : Mixed P (m + m')) (hm : IsSpec m) (hm' : IsSpec m') : Mixed P m := by
  obtain ⟨l, rfl, hl⟩ := hm.exists_sum
  refine ⟨l, rfl, fun a ha => ⟨(hl a ha).isSpec, ?_⟩⟩
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.sum_cons, add_assoc] at h
  exact h.irr (hl a ha) ((IsSpec.sum fun b hb => (hl b (Multiset.mem_cons_of_mem hb)).isSpec).add hm')

theorem mixed_iff : Mixed P (spec ρ) ↔ ∀ A B : Subrepresentation ρ, A ⋖ B →
    ∃ w, ∀ σ z, (∃ v ∈ B, v ∉ A ∧ ρ σ v - z • v ∈ A) → P w σ z := by
  refine ⟨fun h A B hAB => ?_, fun h => ?_⟩
  · obtain ⟨a, ha, -, e, mem⟩ := exists_subquotient hAB
    obtain ⟨c, hc, e'⟩ := spec_of_injective (ρ := B.toRepresentation) (τ := ρ) _ B.toSubmodule.injective_subtype
      fun _ _ => rfl
    rw [e', e, add_comm _ a, add_assoc] at h
    simpa only [mem] using h.irr ha ((isSpec _).add hc)
  · obtain ⟨l, e, hl⟩ := exists_series ρ
    refine ⟨l, e, fun a ha => ?_⟩
    obtain ⟨ia, -, A, B, hAB, mem⟩ := hl a ha
    exact ⟨ia.isSpec, by simpa only [mem] using h A B hAB⟩

end Weights.Purity
