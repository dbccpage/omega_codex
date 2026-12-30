import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Gln.Reciprocity.RegularWeight.Families.Patching.ChainMapCohomology
import Gln.Reciprocity.RegularWeight.Families.Patching.TorsionFreeFiniteness
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.OneParameterDatum
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.EndPoint
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.LocalizationQuotient
import Gln.Reciprocity.RegularWeight.Families.Patching.HeckeActionTransfer
section

noncomputable section
namespace ChangeOfWeight
namespace CohomologyPowerIso

section
variable (U : Ultrafilter ℕ) (H : ℕ → Type) [∀ n, CommRing (H n)] {X Y : ℕ → Type}
  [∀ n, AddCommGroup (X n)] [∀ n, Module (H n) (X n)] [∀ n, AddCommGroup (Y n)] [∀ n, Module (H n) (Y n)]
  (k : ℕ) (ψ : ∀ n, X n →+ (Fin k → Y n))

def ultraproductPowerRepMap : (∀ n, X n) →+ (Fin k → UPr U H Y) where
  toFun x i := Submodule.Quotient.mk (fun n => ψ n (x n) i)
  map_zero' := funext fun i => by
    simp only [Pi.zero_apply, map_zero]
    exact Submodule.Quotient.mk_zero _
  map_add' x y := funext fun i => by
    simp only [Pi.add_apply, map_add]
    exact Submodule.Quotient.mk_add _

def upFmap : UPr U H X →+ (Fin k → UPr U H Y) :=
  QuotientAddGroup.lift (UPz U H X).toAddSubgroup (ultraproductPowerRepMap U H k ψ) (by
    intro x hx
    have hx' : ∀ᶠ n in (U : Filter ℕ), x n = 0 := hx
    funext i
    show (Submodule.Quotient.mk (fun n => ψ n (x n) i) : UPr U H Y) = 0
    rw [Pk.up_mk_eq_zero]
    filter_upwards [hx'] with n h
    simp [h])

theorem ultraproductPowerMap_mk (x : ∀ n, X n) (i : Fin k) :
    upFmap U H k ψ (Submodule.Quotient.mk x) i = Submodule.Quotient.mk (fun n => ψ n (x n) i) := rfl

variable (hψ : ∀ᶠ n in (U : Filter ℕ), Function.Bijective (ψ n))
include hψ

theorem ultraproductPowerMap_injective : Function.Injective (upFmap U H k ψ) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  induction z using Submodule.Quotient.induction_on with
  | H x =>
    have h1 : ∀ i, ∀ᶠ n in (U : Filter ℕ), ψ n (x n) i = 0 := fun i => by
      have := congrFun hz i
      rw [ultraproductPowerMap_mk, Pi.zero_apply, Pk.up_mk_eq_zero] at this
      exact this
    have h2 : ∀ᶠ n in (U : Filter ℕ), ∀ i, ψ n (x n) i = 0 := Filter.eventually_all.mpr h1
    rw [Pk.up_mk_eq_zero]
    filter_upwards [h2, hψ] with n hn hb
    apply hb.1
    rw [map_zero]
    exact funext hn

theorem ultraproductPowerMap_surjective : Function.Surjective (upFmap U H k ψ) := by
  intro z
  choose w hw using fun i => Submodule.Quotient.mk_surjective _ (z i)
  classical
  let x : ∀ n, X n := fun n => if h : Function.Bijective (ψ n) then Function.surjInv h.2 (fun i => w i n) else 0
  refine ⟨Submodule.Quotient.mk x, funext fun i => ?_⟩
  rw [ultraproductPowerMap_mk, ← hw i, Pk.up_mk_eq]
  filter_upwards [hψ] with n hb
  simp only [x, dif_pos hb]
  rw [Function.surjInv_eq hb.2]

def upEqv : UPr U H X ≃+ (Fin k → UPr U H Y) :=
  AddEquiv.ofBijective (upFmap U H k ψ) ⟨ultraproductPowerMap_injective U H k ψ hψ, ultraproductPowerMap_surjective U H k ψ hψ⟩

theorem ultraproductPowerEquiv_mk (x : ∀ n, X n) (i : Fin k) :
    upEqv U H k ψ hψ (Submodule.Quotient.mk x) i = Submodule.Quotient.mk (fun n => ψ n (x n) i) := rfl

omit hψ in
theorem ultraproductPowerMap_smul (g : ∀ n, H n) (hg : ∀ᶠ n in (U : Filter ℕ), ∀ v, ψ n (g n • v) = fun i => g n • ψ n v i)
    (z : UPr U H X) (i : Fin k) : upFmap U H k ψ (g • z) i = g • upFmap U H k ψ z i := by
  induction z using Submodule.Quotient.induction_on with
  | H x =>
    rw [← Submodule.Quotient.mk_smul, ultraproductPowerMap_mk, ultraproductPowerMap_mk, ← Submodule.Quotient.mk_smul, Pk.up_mk_eq]
    filter_upwards [hg] with n hn
    simp [hn]

omit hψ in
theorem ultraproductPowerMap_smul_eq_shift (r : ∀ n, H n)
    (hr : ∀ᶠ n in (U : Filter ℕ), ∀ v i, ψ n (r n • v) i = if hi : (i : ℕ) = 0 then 0 else ψ n v ⟨i - 1, by omega⟩)
    (z : UPr U H X) (i : Fin k) :
    upFmap U H k ψ (r • z) i = if hi : (i : ℕ) = 0 then 0 else upFmap U H k ψ z ⟨i - 1, by omega⟩ := by
  induction z using Submodule.Quotient.induction_on with
  | H x =>
    rw [← Submodule.Quotient.mk_smul, ultraproductPowerMap_mk]
    split_ifs with hi
    · rw [Pk.up_mk_eq_zero]
      filter_upwards [hr] with n hn
      simp [hn, hi]
    · rw [ultraproductPowerMap_mk, Pk.up_mk_eq]
      filter_upwards [hr] with n hn
      simp [hn, hi]
end

end CohomologyPowerIso
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace CohomologyPowerIso

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ}

def VariableExtensionClause (𝔇 : PatchedFunctor A Δ Tp U) (yA : A) (A₀ : Subring A) (B : ∀ n, Subring (𝔇.H n)) : Prop :=
  ∀ n (a b : FiniteCoefficientModule A Δ) (k : ℕ) (e : b.X ≃+ (Fin k → a.X)), (∀ v : a.X, yA • v = 0) →
      (∀ δ' v, e (b.act δ' v) = fun i => a.act δ' (e v i)) → (∀ c ∈ A₀, ∀ v, e (c • v) = fun i => c • e v i) →
      (∀ v i, e (yA • v) i = if h : (i : ℕ) = 0 then 0 else e v ⟨i - 1, by omega⟩) →
      (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule A b.X) = ⊥ → (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule A a.X) = ⊥ →
      ∃ E : ∀ j, (𝔇.D n b).X j ≃+ (Fin k → (𝔇.D n a).X j),
        (∀ j v, E (j + 1) ((𝔇.D n b).d j v) = fun i => (𝔇.D n a).d j (E j v i)) ∧
        (∀ j (h : 𝔇.H n), h ∈ B n ∨ h ∈ Set.range (𝔇.ut n) → ∀ v, E j (h • v) = fun i => h • E j v i) ∧
        ∀ j v i, E j (𝔇.s n yA • v) i = if h : (i : ℕ) = 0 then 0 else E j v ⟨i - 1, by omega⟩

def IsShiftCompatiblePowerEquiv (yA : A) (A₀ : Subring A) (a b : FiniteCoefficientModule A Δ) (k : ℕ) (e : b.X ≃+ (Fin k → a.X)) : Prop :=
  (∀ v : a.X, yA • v = 0) ∧ (∀ δ' v, e (b.act δ' v) = fun i => a.act δ' (e v i)) ∧
    (∀ c ∈ A₀, ∀ v, e (c • v) = fun i => c • e v i) ∧
    (∀ v i, e (yA • v) i = if h : (i : ℕ) = 0 then 0 else e v ⟨i - 1, by omega⟩)

def VariableFreeHeckeElements (𝔇 : PatchedFunctor A Δ Tp U) (B : ∀ n, Subring (𝔇.H n)) : Set (∀ n, 𝔇.H n) :=
  {g | ∀ n, g n ∈ Algebra.adjoin (B n) (Set.range (𝔇.ut n))}

variable (𝔇 : PatchedFunctor A Δ Tp U) (yA : A) (A₀ : Subring A) (B : ∀ n, Subring (𝔇.H n))

theorem adj_comm (n : ℕ) {C C' : NonnegCochainComplex (𝔇.H n)} (k : ℕ) (E : ∀ j, C.X j ≃+ (Fin k → C'.X j))
    (hE : ∀ j (h : 𝔇.H n), h ∈ B n ∨ h ∈ Set.range (𝔇.ut n) → ∀ v, E j (h • v) = fun i => h • E j v i)
    (h : 𝔇.H n) (hh : h ∈ Algebra.adjoin (B n) (Set.range (𝔇.ut n))) :
    ∀ j v, E j (h • v) = fun i => h • E j v i := by
  induction hh using Algebra.adjoin_induction with
  | mem x hx => exact fun j v => hE j x (Or.inr hx) v
  | algebraMap r => exact fun j v => hE j _ (Or.inl r.2) v
  | add x y _ _ hx hy => intro j v; funext i; simp [add_smul, hx j v, hy j v]
  | mul x y _ _ hx hy => intro j v; funext i; simp [mul_smul, hx j, hy j]

variable (hY : VariableExtensionClause 𝔇 yA A₀ B) {a b : FiniteCoefficientModule A Δ} {k : ℕ} {e : b.X ≃+ (Fin k → a.X)} (he : IsShiftCompatiblePowerEquiv yA A₀ a b k e)

open Classical in
def psiL (j n : ℕ) : (𝔇.D n b).H j →+ (Fin k → (𝔇.D n a).H j) :=
  if h : Pk.killedAtLevel 𝔇 b n ∧ Pk.killedAtLevel 𝔇 a n then
    (hEqv (𝔇.D n b) (𝔇.D n a) k (hY n a b k e he.1 he.2.1 he.2.2.1 he.2.2.2 h.1 h.2).choose
      (hY n a b k e he.1 he.2.1 he.2.2.1 he.2.2.2 h.1 h.2).choose_spec.1 j).toAddMonoidHom
  else 0

theorem psi_prop (j : ℕ) : ∀ᶠ n in (U : Filter ℕ), Function.Bijective (psiL 𝔇 yA A₀ B hY he j n) ∧
    (∀ h : 𝔇.H n, h ∈ Algebra.adjoin (B n) (Set.range (𝔇.ut n)) →
      ∀ v, psiL 𝔇 yA A₀ B hY he j n (h • v) = fun i => h • psiL 𝔇 yA A₀ B hY he j n v i) ∧
    (∀ v i, psiL 𝔇 yA A₀ B hY he j n (𝔇.s n yA • v) i =
      if hi : (i : ℕ) = 0 then 0 else psiL 𝔇 yA A₀ B hY he j n v ⟨i - 1, by omega⟩) := by
  filter_upwards [Pk.eventually_kil 𝔇 b, Pk.eventually_kil 𝔇 a] with n hb ha
  have h : Pk.killedAtLevel 𝔇 b n ∧ Pk.killedAtLevel 𝔇 a n := ⟨hb, ha⟩
  have hp : psiL 𝔇 yA A₀ B hY he j n = (hEqv (𝔇.D n b) (𝔇.D n a) k (hY n a b k e he.1 he.2.1 he.2.2.1 he.2.2.2 h.1 h.2).choose
      (hY n a b k e he.1 he.2.1 he.2.2.1 he.2.2.2 h.1 h.2).choose_spec.1 j).toAddMonoidHom := by
    simp only [psiL, dif_pos h]
  rw [hp]
  have hs := (hY n a b k e he.1 he.2.1 he.2.2.1 he.2.2.2 h.1 h.2).choose_spec
  refine ⟨AddEquiv.bijective _, fun g hg v => funext fun i => ?_, fun v i => ?_⟩
  · exact hEq_smul _ _ _ _ _ j g (adj_comm 𝔇 B n k _ hs.2.1 g hg j) v i
  · exact hEq_shift _ _ _ _ _ j _ (hs.2.2 j) v i

def ultraproductCohomologyPowerEquiv (j : ℕ) : Pk.PlainCohomologyUltraproduct 𝔇 b j ≃+ (Fin k → Pk.PlainCohomologyUltraproduct 𝔇 a j) :=
  upEqv U 𝔇.H k (psiL 𝔇 yA A₀ B hY he j) ((psi_prop 𝔇 yA A₀ B hY he j).mono fun _ h => h.1)

theorem phi_smul (j : ℕ) (g : ∀ n, 𝔇.H n) (hg : g ∈ VariableFreeHeckeElements 𝔇 B) (z : Pk.PlainCohomologyUltraproduct 𝔇 b j) (i : Fin k) :
    ultraproductCohomologyPowerEquiv 𝔇 yA A₀ B hY he j (g • z) i = g • ultraproductCohomologyPowerEquiv 𝔇 yA A₀ B hY he j z i :=
  ultraproductPowerMap_smul U 𝔇.H k _ g ((psi_prop 𝔇 yA A₀ B hY he j).mono fun n h => h.2.1 (g n) (hg n)) z i

theorem phi_shift (j : ℕ) (z : Pk.PlainCohomologyUltraproduct 𝔇 b j) (i : Fin k) :
    ultraproductCohomologyPowerEquiv 𝔇 yA A₀ B hY he j ((fun n => 𝔇.s n yA) • z) i =
      if hi : (i : ℕ) = 0 then 0 else ultraproductCohomologyPowerEquiv 𝔇 yA A₀ B hY he j z ⟨i - 1, by omega⟩ :=
  ultraproductPowerMap_smul_eq_shift U 𝔇.H k _ _ ((psi_prop 𝔇 yA A₀ B hY he j).mono fun n h => h.2.2) z i
end

end CohomologyPowerIso
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace CohomologyPowerIso

section
variable {A Δ : Type} [CommRing A] [Monoid Δ]

def IsPowerSeriesCoeffEquiv (yA : A) (A₀ : Subring A) (Vy V₀ : ProfiniteCoefficientModule A Δ) (eV : Vy.X ≃+ (ℕ → V₀.X)) : Prop :=
  (∀ v : V₀.X, yA • v = 0) ∧ (∀ δ' v, eV (Vy.act δ' v) = fun m => V₀.act δ' (eV v m)) ∧
    (∀ c ∈ A₀, ∀ v, eV (c • v) = fun m => c • eV v m) ∧
    (∀ v m, eV (yA • v) m = if m = 0 then 0 else eV v (m - 1)) ∧ (∀ a : A, ∃ b ∈ A₀, ∃ c : A, a = b + yA * c)

variable {yA : A} {A₀ : Subring A} {Vy V₀ : ProfiniteCoefficientModule A Δ} {eV : Vy.X ≃+ (ℕ → V₀.X)} (hV : IsPowerSeriesCoeffEquiv yA A₀ Vy V₀ eV)
include hV

theorem coef_mem (S : Submodule A V₀.X) : ∀ m (a : A) v, (∀ m' ≤ m, eV v m' ∈ S) → eV (a • v) m ∈ S := by
  intro m
  induction m with
  | zero =>
    intro a v hv
    obtain ⟨b, hb, c, rfl⟩ := hV.2.2.2.2 a
    rw [add_smul, mul_smul, map_add, Pi.add_apply, hV.2.2.1 b hb, hV.2.2.2.1]
    simpa using S.smul_mem (b : A) (hv 0 le_rfl)
  | succ m ih =>
    intro a v hv
    obtain ⟨b, hb, c, rfl⟩ := hV.2.2.2.2 a
    rw [add_smul, mul_smul, map_add, Pi.add_apply, hV.2.2.1 b hb, hV.2.2.2.1]
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    exact S.add_mem (S.smul_mem _ (hv _ le_rfl)) (ih c v fun m' h => hv m' (by omega))

theorem coeff_zero_smul (a : A) (v : Vy.X) : eV (a • v) 0 = a • eV v 0 := by
  obtain ⟨b, hb, c, rfl⟩ := hV.2.2.2.2 a
  rw [add_smul, mul_smul, map_add, Pi.add_apply, hV.2.2.1 b hb, hV.2.2.2.1, add_smul, mul_smul, hV.1]
  simp

omit hV in
def wSet (ℓ : ℕ) : Set Vy.X := {v | ∀ m ≤ ℓ, eV v m ∈ V₀.F ℓ}

def wSub (ℓ : ℕ) : Submodule A Vy.X where
  carrier := wSet (eV := eV) ℓ
  add_mem' := fun {v w} hv hw m hm => by rw [map_add]; exact (V₀.F ℓ).add_mem (hv m hm) (hw m hm)
  zero_mem' := fun m _ => by rw [map_zero]; exact (V₀.F ℓ).zero_mem
  smul_mem' := fun c v hv m hm => coef_mem hV (V₀.F ℓ) m c v fun m' h => hv m' (by omega)

theorem mem_truncationSubmodule (ℓ : ℕ) (v : Vy.X) : v ∈ wSub hV ℓ ↔ ∀ m ≤ ℓ, eV v m ∈ V₀.F ℓ := Iff.rfl

def truncationOpenSubmodule (h8 : ∀ i, ∃ k, ∀ v ∈ Vy.F k, ∀ m < i, eV v m ∈ V₀.F i) (ℓ : ℕ) : Pk.OpenStableSubmodule Vy :=
  ⟨wSub hV ℓ, ⟨(h8 (ℓ + 1)).choose, fun v hv m hm =>
      V₀.anti (Nat.le_succ ℓ) ((h8 (ℓ + 1)).choose_spec v hv m (by omega))⟩,
    fun δ v hv m hm => by rw [hV.2.1]; exact V₀.stab ℓ δ _ (hv m hm)⟩

variable (h8 : ∀ i, ∃ k, ∀ v ∈ Vy.F k, ∀ m < i, eV v m ∈ V₀.F i)

theorem truncationOpenSubmodule_anti {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') : truncationOpenSubmodule hV h8 ℓ' ≤ truncationOpenSubmodule hV h8 ℓ := fun v hv m hm =>
  V₀.anti h (hv m (by omega))

omit h8 in
theorem exists_truncationOpenSubmodule_le (h8 : ∀ i, ∃ k, ∀ v ∈ Vy.F k, ∀ m < i, eV v m ∈ V₀.F i)
    (h9 : ∀ i, ∃ k, ∀ v, (∀ m < k, eV v m ∈ V₀.F k) → v ∈ Vy.F i) (W : Pk.OpenStableSubmodule Vy) :
    ∃ ℓ, truncationOpenSubmodule hV h8 ℓ ≤ W := by
  obtain ⟨i, hi⟩ := W.2.1
  obtain ⟨k, hk⟩ := h9 i
  exact ⟨k, fun v hv => hi (hk v fun m hm => hv m (by omega))⟩
end

theorem exists_filtrationOpen_le {A Δ : Type} [CommRing A] [Monoid Δ] (V₀ : ProfiniteCoefficientModule A Δ) (W : Pk.OpenStableSubmodule V₀) :
    ∃ ℓ, Pk.filtrationOpen V₀ ℓ ≤ W := by
  obtain ⟨i, hi⟩ := W.2.1
  exact ⟨i, hi⟩

end CohomologyPowerIso
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace CohomologyPowerIso

section
variable {A Δ : Type} [CommRing A] [Monoid Δ]
variable {yA : A} {A₀ : Subring A} {Vy V₀ : ProfiniteCoefficientModule A Δ} {eV : Vy.X ≃+ (ℕ → V₀.X)} (hV : IsPowerSeriesCoeffEquiv yA A₀ Vy V₀ eV)
  (h8 : ∀ i, ∃ k, ∀ v ∈ Vy.F k, ∀ m < i, eV v m ∈ V₀.F i)

abbrev truncatedQuotientModule (ℓ : ℕ) : FiniteCoefficientModule A Δ := Pk.finiteQuotientModule Vy (truncationOpenSubmodule hV h8 ℓ)
abbrev levelQuotientModule (V₀ : ProfiniteCoefficientModule A Δ) (ℓ : ℕ) : FiniteCoefficientModule A Δ := Pk.finiteQuotientModule V₀ (Pk.filtrationOpen V₀ ℓ)

omit hV in
def coeffModFiltration (eV : Vy.X ≃+ (ℕ → V₀.X)) (ℓ : ℕ) : Vy.X →+ (Fin (ℓ + 1) → (levelQuotientModule V₀ ℓ).X) where
  toFun v i := (Submodule.Quotient.mk (eV v i) : V₀.X ⧸ V₀.F ℓ)
  map_zero' := funext fun i => by
    show (Submodule.Quotient.mk (eV 0 i) : V₀.X ⧸ V₀.F ℓ) = 0
    rw [map_zero]; exact Submodule.Quotient.mk_zero _
  map_add' v w := funext fun i => by
    show (Submodule.Quotient.mk (eV (v + w) i) : V₀.X ⧸ V₀.F ℓ) =
      Submodule.Quotient.mk (eV v i) + Submodule.Quotient.mk (eV w i)
    rw [map_add]; exact Submodule.Quotient.mk_add _

def truncatedCoeffMap (ℓ : ℕ) : (truncatedQuotientModule hV h8 ℓ).X →+ (Fin (ℓ + 1) → (levelQuotientModule V₀ ℓ).X) :=
  QuotientAddGroup.lift (wSub hV ℓ).toAddSubgroup (coeffModFiltration eV ℓ) (by
    intro v hv
    funext i
    show (Submodule.Quotient.mk (eV v i) : V₀.X ⧸ V₀.F ℓ) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact hv i (by omega))

theorem truncatedCoeffMap_mk (ℓ : ℕ) (v : Vy.X) (i : Fin (ℓ + 1)) :
    truncatedCoeffMap hV h8 ℓ (Submodule.Quotient.mk v) i = (Submodule.Quotient.mk (eV v i) : V₀.X ⧸ V₀.F ℓ) := rfl

theorem truncatedCoeffMap_bijective (ℓ : ℕ) : Function.Bijective (truncatedCoeffMap hV h8 ℓ) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    induction z using Submodule.Quotient.induction_on with
    | H v =>
      show (Submodule.Quotient.mk v : Vy.X ⧸ wSub hV ℓ) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      intro m hm
      have := congrFun hz ⟨m, by omega⟩
      rw [truncatedCoeffMap_mk] at this
      exact (Submodule.Quotient.mk_eq_zero _).mp this
  · intro f
    choose w hw using fun i => Submodule.Quotient.mk_surjective (V₀.F ℓ) (f i)
    refine ⟨Submodule.Quotient.mk (eV.symm fun m => if h : m < ℓ + 1 then w ⟨m, h⟩ else 0), funext fun i => ?_⟩
    rw [truncatedCoeffMap_mk, ← hw i]
    simp only [AddEquiv.apply_symm_apply, dif_pos i.2]
    rfl

def truncatedCoeffEquiv (ℓ : ℕ) : (truncatedQuotientModule hV h8 ℓ).X ≃+ (Fin (ℓ + 1) → (levelQuotientModule V₀ ℓ).X) := AddEquiv.ofBijective _ (truncatedCoeffMap_bijective hV h8 ℓ)

theorem truncatedCoeffEquiv_mk (ℓ : ℕ) (v : Vy.X) (i : Fin (ℓ + 1)) :
    truncatedCoeffEquiv hV h8 ℓ (Submodule.Quotient.mk v) i = (Submodule.Quotient.mk (eV v i) : V₀.X ⧸ V₀.F ℓ) := rfl

theorem truncatedCoeffEquiv_isShiftCompatible (ℓ : ℕ) : IsShiftCompatiblePowerEquiv yA A₀ (levelQuotientModule V₀ ℓ) (truncatedQuotientModule hV h8 ℓ) (ℓ + 1) (truncatedCoeffEquiv hV h8 ℓ) := by
  refine ⟨fun v => ?_, fun δ' v => ?_, fun c hc v => ?_, fun v i => ?_⟩
  · induction v using Submodule.Quotient.induction_on with
    | H w =>
      show yA • (Submodule.Quotient.mk w : V₀.X ⧸ V₀.F ℓ) = 0
      rw [← Submodule.Quotient.mk_smul, hV.1, Submodule.Quotient.mk_zero]
  · induction v using Submodule.Quotient.induction_on with
    | H w =>
      funext i
      show truncatedCoeffEquiv hV h8 ℓ (Submodule.Quotient.mk (Vy.act δ' w)) i = _
      rw [truncatedCoeffEquiv_mk, truncatedCoeffEquiv_mk, hV.2.1]
      rfl
  · induction v using Submodule.Quotient.induction_on with
    | H w =>
      funext i
      change (Submodule.Quotient.mk (eV (c • w) i) : V₀.X ⧸ V₀.F ℓ) =
        c • (Submodule.Quotient.mk (eV w i) : V₀.X ⧸ V₀.F ℓ)
      rw [hV.2.2.1 c hc]
      rfl
  · induction v using Submodule.Quotient.induction_on with
    | H w =>
      change (Submodule.Quotient.mk (eV (yA • w) i) : V₀.X ⧸ V₀.F ℓ) = _
      rw [hV.2.2.2.1]
      split_ifs with h1
      · exact Submodule.Quotient.mk_zero _
      · rfl

def constCoeffLinearMap : Vy.X →ₗ[A] V₀.X where
  toFun v := eV v 0
  map_add' v w := by simp
  map_smul' c v := coeff_zero_smul hV c v

def constCoeffHom (ℓ : ℕ) : FiniteCoefficientModule.Hom (truncatedQuotientModule hV h8 ℓ) (levelQuotientModule V₀ ℓ) :=
  ⟨Submodule.mapQ (wSub hV ℓ) (V₀.F ℓ) (constCoeffLinearMap hV) fun v hv => hv 0 (Nat.zero_le ℓ), fun δ v => by
    induction v using Submodule.Quotient.induction_on with
    | H w =>
      show (Submodule.Quotient.mk (eV (Vy.act δ w) 0) : V₀.X ⧸ V₀.F ℓ) = Submodule.Quotient.mk (V₀.act δ (eV w 0))
      rw [hV.2.1]⟩

theorem c0_eq (ℓ : ℕ) (z : (truncatedQuotientModule hV h8 ℓ).X) : (constCoeffHom hV h8 ℓ).1 z = truncatedCoeffEquiv hV h8 ℓ z 0 := by
  induction z using Submodule.Quotient.induction_on with
  | H w => rfl

theorem c0_surj (ℓ : ℕ) : Function.Surjective (constCoeffHom hV h8 ℓ).1 := by
  intro z
  obtain ⟨f, hf⟩ := (truncatedCoeffEquiv hV h8 ℓ).surjective (fun _ => z)
  exact ⟨f, by rw [c0_eq, hf]⟩
end

end CohomologyPowerIso
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace CohomologyPowerIso

section
variable {A Δ : Type} [CommRing A] [Monoid Δ]
variable {yA : A} {A₀ : Subring A} {Vy V₀ : ProfiniteCoefficientModule A Δ} {eV : Vy.X ≃+ (ℕ → V₀.X)} (hV : IsPowerSeriesCoeffEquiv yA A₀ Vy V₀ eV)
  (h8 : ∀ i, ∃ k, ∀ v ∈ Vy.F k, ∀ m < i, eV v m ∈ V₀.F i)

theorem ker_stab (ℓ : ℕ) (δ : Δ) (v : (truncatedQuotientModule hV h8 ℓ).X) (hv : v ∈ LinearMap.ker (constCoeffHom hV h8 ℓ).1) :
    (truncatedQuotientModule hV h8 ℓ).act δ v ∈ LinearMap.ker (constCoeffHom hV h8 ℓ).1 := by
  rw [LinearMap.mem_ker] at hv ⊢
  rw [(constCoeffHom hV h8 ℓ).2 δ v, hv, map_zero]

def kAct (ℓ : ℕ) : Δ →* Module.End A (LinearMap.ker (constCoeffHom hV h8 ℓ).1) where
  toFun δ := ((truncatedQuotientModule hV h8 ℓ).act δ).restrict (ker_stab hV h8 ℓ δ)
  map_one' := LinearMap.ext fun v => Subtype.ext (by simp)
  map_mul' δ δ' := LinearMap.ext fun v => Subtype.ext (by simp)

def constCoeffKernelModule (ℓ : ℕ) : FiniteCoefficientModule A Δ where
  X := LinearMap.ker (constCoeffHom hV h8 ℓ).1
  fin := by haveI := (truncatedQuotientModule hV h8 ℓ).fin; exact Subtype.finite
  act := kAct hV h8 ℓ

def kernelInclusion (ℓ : ℕ) : FiniteCoefficientModule.Hom (constCoeffKernelModule hV h8 ℓ) (truncatedQuotientModule hV h8 ℓ) := ⟨(LinearMap.ker (constCoeffHom hV h8 ℓ).1).subtype, fun _ _ => rfl⟩

theorem shortExact_kernelInclusion_constCoeffHom (ℓ : ℕ) : FiniteCoefficientModule.IsShortExact₂ (kernelInclusion hV h8 ℓ) (constCoeffHom hV h8 ℓ) :=
  ⟨Subtype.val_injective, c0_surj hV h8 ℓ, Submodule.range_subtype _⟩

def kernelCoeffMap (ℓ : ℕ) : (constCoeffKernelModule hV h8 ℓ).X →+ (Fin ℓ → (levelQuotientModule V₀ ℓ).X) where
  toFun v i := truncatedCoeffEquiv hV h8 ℓ v.1 i.succ
  map_zero' := funext fun i => by
    show truncatedCoeffEquiv hV h8 ℓ (0 : (truncatedQuotientModule hV h8 ℓ).X) i.succ = 0
    simp
  map_add' v w := funext fun i => by
    show truncatedCoeffEquiv hV h8 ℓ (v.1 + w.1 : (truncatedQuotientModule hV h8 ℓ).X) i.succ = _
    simp

theorem kernelCoeffMap_bijective (ℓ : ℕ) : Function.Bijective (kernelCoeffMap hV h8 ℓ) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro v hv
    have h0 : truncatedCoeffEquiv hV h8 ℓ v.1 = 0 := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [← c0_eq]; exact v.2
      · exact congrFun hv i
    rw [(truncatedCoeffEquiv hV h8 ℓ).map_eq_zero_iff] at h0
    exact Subtype.ext h0
  · intro f
    have hm : (truncatedCoeffEquiv hV h8 ℓ).symm (Fin.cons 0 f) ∈ LinearMap.ker (constCoeffHom hV h8 ℓ).1 := by
      rw [LinearMap.mem_ker, c0_eq]; simp
    exact ⟨⟨_, hm⟩, funext fun i => by simp [kernelCoeffMap]⟩

def kernelCoeffEquiv (ℓ : ℕ) : (constCoeffKernelModule hV h8 ℓ).X ≃+ (Fin ℓ → (levelQuotientModule V₀ ℓ).X) := AddEquiv.ofBijective _ (kernelCoeffMap_bijective hV h8 ℓ)

theorem kernelCoeffEquiv_isShiftCompatible (ℓ : ℕ) : IsShiftCompatiblePowerEquiv yA A₀ (levelQuotientModule V₀ ℓ) (constCoeffKernelModule hV h8 ℓ) ℓ (kernelCoeffEquiv hV h8 ℓ) := by
  obtain ⟨o1, o2, o3, o4⟩ := truncatedCoeffEquiv_isShiftCompatible hV h8 ℓ
  refine ⟨o1, fun δ' v => funext fun i => ?_, fun c hc v => funext fun i => ?_, fun v i => ?_⟩
  · exact congrFun (o2 δ' v.1) i.succ
  · exact congrFun (o3 c hc v.1) i.succ
  · show truncatedCoeffEquiv hV h8 ℓ (yA • v.1) i.succ = _
    rw [o4]
    rw [dif_neg (by simp)]
    split_ifs with hi
    · have h0 : truncatedCoeffEquiv hV h8 ℓ v.1 0 = 0 := (c0_eq hV h8 ℓ v.1).symm.trans (LinearMap.mem_ker.mp v.2)
      convert h0 using 2
      exact Fin.ext (by simp only [Fin.val_succ, Fin.val_zero]; omega)
    · show _ = truncatedCoeffEquiv hV h8 ℓ v.1 (Fin.succ ⟨(i : ℕ) - 1, by omega⟩)
      exact congrArg (truncatedCoeffEquiv hV h8 ℓ v.1) (Fin.ext (by simp only [Fin.val_succ]; omega))
end

end CohomologyPowerIso
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace CohomologyPowerIso

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ}
variable (𝔇 : PatchedFunctor A Δ Tp U) (yA : A) (A₀ : Subring A) (B : ∀ n, Subring (𝔇.H n)) (hY : VariableExtensionClause 𝔇 yA A₀ B)
variable {Vy V₀ : ProfiniteCoefficientModule A Δ} {eV : Vy.X ≃+ (ℕ → V₀.X)} (hV : IsPowerSeriesCoeffEquiv yA A₀ Vy V₀ eV)
  (h8 : ∀ i, ∃ k, ∀ v ∈ Vy.F k, ∀ m < i, eV v m ∈ V₀.F i) (j ℓ : ℕ)

def levelPowerEquiv : Pk.PlainCohomologyUltraproduct 𝔇 (truncatedQuotientModule hV h8 ℓ) j ≃+ (Fin (ℓ + 1) → Pk.PlainCohomologyUltraproduct 𝔇 (levelQuotientModule V₀ ℓ) j) :=
  ultraproductCohomologyPowerEquiv 𝔇 yA A₀ B hY (truncatedCoeffEquiv_isShiftCompatible hV h8 ℓ) j

def kernelPowerEquiv : Pk.PlainCohomologyUltraproduct 𝔇 (constCoeffKernelModule hV h8 ℓ) j ≃+ (Fin ℓ → Pk.PlainCohomologyUltraproduct 𝔇 (levelQuotientModule V₀ ℓ) j) :=
  ultraproductCohomologyPowerEquiv 𝔇 yA A₀ B hY (kernelCoeffEquiv_isShiftCompatible hV h8 ℓ) j

theorem zero_sub (z : Pk.PlainCohomologyUltraproduct 𝔇 (truncatedQuotientModule hV h8 ℓ) j) (hz : levelPowerEquiv 𝔇 yA A₀ B hY hV h8 j ℓ z 0 = 0) :
    Pk.plainUltraproductMap 𝔇 (constCoeffHom hV h8 ℓ) j z = 0 := by
  set z' := (levelPowerEquiv 𝔇 yA A₀ B hY hV h8 j ℓ).symm
    (fun i => if h : (i : ℕ) + 1 < ℓ + 1 then levelPowerEquiv 𝔇 yA A₀ B hY hV h8 j ℓ z ⟨i + 1, h⟩ else 0) with hz'
  have hr : (fun n => 𝔇.s n yA) • z' = z := by
    apply (levelPowerEquiv 𝔇 yA A₀ B hY hV h8 j ℓ).injective
    funext i
    rw [levelPowerEquiv, phi_shift, ← levelPowerEquiv]
    split_ifs with hi
    · rw [← hz]; exact congrArg _ (Fin.ext hi).symm
    · rw [hz', AddEquiv.apply_symm_apply, dif_pos (by show (i : ℕ) - 1 + 1 < ℓ + 1; omega)]
      exact congrArg _ (Fin.ext (by show (i : ℕ) - 1 + 1 = i; omega))
  rw [← hr, map_smul]
  exact LocalizedLimitAnnihilation.smul_plainUltraproduct_quotient_eq_zero 𝔇 V₀ (Pk.filtrationOpen V₀ ℓ) yA hV.1 j _

theorem ker_sub (hS : Pk.T.Snake) (z : Pk.PlainCohomologyUltraproduct 𝔇 (truncatedQuotientModule hV h8 ℓ) j) (hz : Pk.plainUltraproductMap 𝔇 (constCoeffHom hV h8 ℓ) j z = 0) :
    levelPowerEquiv 𝔇 yA A₀ B hY hV h8 j ℓ z 0 = 0 := by
  haveI := Pk.finite_plainCohomologyUltraproduct 𝔇 (truncatedQuotientModule hV h8 ℓ) j
  haveI := Pk.finite_plainCohomologyUltraproduct 𝔇 (constCoeffKernelModule hV h8 ℓ) j
  haveI := Pk.finite_plainCohomologyUltraproduct 𝔇 (levelQuotientModule V₀ ℓ) j
  let S : Set (Pk.PlainCohomologyUltraproduct 𝔇 (truncatedQuotientModule hV h8 ℓ) j) := {z | levelPowerEquiv 𝔇 yA A₀ B hY hV h8 j ℓ z 0 = 0}
  let Kr : Set (Pk.PlainCohomologyUltraproduct 𝔇 (truncatedQuotientModule hV h8 ℓ) j) := {z | Pk.plainUltraproductMap 𝔇 (constCoeffHom hV h8 ℓ) j z = 0}
  have hSK : S ⊆ Kr := fun z hz => zero_sub 𝔇 yA A₀ B hY hV h8 j ℓ z hz
  have hKr : Kr = Set.range (Pk.plainUltraproductMap 𝔇 (kernelInclusion hV h8 ℓ) j) := by
    have := ((Pk.plainUltraproductMap_long_exact 𝔇 hS (kernelInclusion hV h8 ℓ) (constCoeffHom hV h8 ℓ) (shortExact_kernelInclusion_constCoeffHom hV h8 ℓ)).2 j).1
    ext w
    have h2 := congrArg (fun P => w ∈ P) this
    simp only [LinearMap.mem_range, LinearMap.mem_ker] at h2
    exact Eq.to_iff h2.symm
  have hS1 : S = (fun x : Fin ℓ → Pk.PlainCohomologyUltraproduct 𝔇 (levelQuotientModule V₀ ℓ) j => (levelPowerEquiv 𝔇 yA A₀ B hY hV h8 j ℓ).symm (Fin.cons 0 x)) ''
      Set.univ := by
    ext w
    constructor
    · intro hw
      refine ⟨Fin.tail (levelPowerEquiv 𝔇 yA A₀ B hY hV h8 j ℓ w), trivial, ?_⟩
      apply (levelPowerEquiv 𝔇 yA A₀ B hY hV h8 j ℓ).injective
      rw [AddEquiv.apply_symm_apply]
      rw [← hw]
      exact Fin.cons_self_tail _
    · rintro ⟨x, _, rfl⟩
      show levelPowerEquiv 𝔇 yA A₀ B hY hV h8 j ℓ _ 0 = 0
      rw [AddEquiv.apply_symm_apply]
      rfl
  have hinj : Function.Injective
      (fun x : Fin ℓ → Pk.PlainCohomologyUltraproduct 𝔇 (levelQuotientModule V₀ ℓ) j => (levelPowerEquiv 𝔇 yA A₀ B hY hV h8 j ℓ).symm (Fin.cons 0 x)) := by
    intro x x' h
    have := (levelPowerEquiv 𝔇 yA A₀ B hY hV h8 j ℓ).symm.injective h
    exact (Fin.cons_right_injective _ this)
  have c1 : S.ncard = Nat.card (Fin ℓ → Pk.PlainCohomologyUltraproduct 𝔇 (levelQuotientModule V₀ ℓ) j) := by
    rw [hS1, Set.ncard_image_of_injective _ hinj, Set.ncard_univ]
  have c2 : Kr.ncard ≤ Nat.card (Pk.PlainCohomologyUltraproduct 𝔇 (constCoeffKernelModule hV h8 ℓ) j) := by
    rw [hKr, ← Set.image_univ, ← Set.ncard_univ]
    exact Set.ncard_image_le (Set.toFinite _)
  have c3 : Nat.card (Pk.PlainCohomologyUltraproduct 𝔇 (constCoeffKernelModule hV h8 ℓ) j) = Nat.card (Fin ℓ → Pk.PlainCohomologyUltraproduct 𝔇 (levelQuotientModule V₀ ℓ) j) :=
    Nat.card_congr (kernelPowerEquiv 𝔇 yA A₀ B hY hV h8 j ℓ).toEquiv
  have heq : S = Kr := Set.eq_of_subset_of_ncard_le hSK (by omega) (Set.toFinite _)
  have : z ∈ Kr := hz
  rw [← heq] at this
  exact this

end

end CohomologyPowerIso
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace CohomologyPowerIso

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ}
variable (𝔇 : PatchedFunctor A Δ Tp U) (yA : A) (A₀ : Subring A) (B : ∀ n, Subring (𝔇.H n)) (hY : VariableExtensionClause 𝔇 yA A₀ B)
variable {Vy V₀ : ProfiniteCoefficientModule A Δ} {eV : Vy.X ≃+ (ℕ → V₀.X)} (hV : IsPowerSeriesCoeffEquiv yA A₀ Vy V₀ eV)
  (h8 : ∀ i, ∃ k, ∀ v ∈ Vy.F k, ∀ m < i, eV v m ∈ V₀.F i) (hS : Pk.T.Snake) (j ℓ : ℕ)

def thMap : Pk.PlainCohomologyUltraproduct 𝔇 (levelQuotientModule V₀ ℓ) j →+ Pk.PlainCohomologyUltraproduct 𝔇 (levelQuotientModule V₀ ℓ) j where
  toFun x := Pk.plainUltraproductMap 𝔇 (constCoeffHom hV h8 ℓ) j ((levelPowerEquiv 𝔇 yA A₀ B hY hV h8 j ℓ).symm (Pi.single 0 x))
  map_zero' := by simp
  map_add' x x' := by rw [Pi.single_add, map_add, map_add]

theorem th0_key (z : Pk.PlainCohomologyUltraproduct 𝔇 (truncatedQuotientModule hV h8 ℓ) j) :
    Pk.plainUltraproductMap 𝔇 (constCoeffHom hV h8 ℓ) j z = thMap 𝔇 yA A₀ B hY hV h8 j ℓ (levelPowerEquiv 𝔇 yA A₀ B hY hV h8 j ℓ z 0) := by
  have h := zero_sub 𝔇 yA A₀ B hY hV h8 j ℓ
    (z - (levelPowerEquiv 𝔇 yA A₀ B hY hV h8 j ℓ).symm (Pi.single 0 (levelPowerEquiv 𝔇 yA A₀ B hY hV h8 j ℓ z 0))) (by
      rw [map_sub, AddEquiv.apply_symm_apply, Pi.sub_apply, Pi.single_eq_same, sub_self])
  rw [map_sub, sub_eq_zero] at h
  exact h

include hS in
theorem thetaMap_bijective : Function.Bijective (thMap 𝔇 yA A₀ B hY hV h8 j ℓ) := by
  haveI := Pk.finite_plainCohomologyUltraproduct 𝔇 (levelQuotientModule V₀ ℓ) j
  have hi : Function.Injective (thMap 𝔇 yA A₀ B hY hV h8 j ℓ) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have := ker_sub 𝔇 yA A₀ B hY hV h8 j ℓ hS _ hx
    rwa [AddEquiv.apply_symm_apply, Pi.single_eq_same] at this
  exact ⟨hi, Finite.injective_iff_surjective.mp hi⟩

def thEqv : Pk.PlainCohomologyUltraproduct 𝔇 (levelQuotientModule V₀ ℓ) j ≃+ Pk.PlainCohomologyUltraproduct 𝔇 (levelQuotientModule V₀ ℓ) j :=
  AddEquiv.ofBijective _ (thetaMap_bijective 𝔇 yA A₀ B hY hV h8 hS j ℓ)

theorem thetaEquiv_smul (g : ∀ n, 𝔇.H n) (hg : g ∈ VariableFreeHeckeElements 𝔇 B) (x : Pk.PlainCohomologyUltraproduct 𝔇 (levelQuotientModule V₀ ℓ) j) :
    thEqv 𝔇 yA A₀ B hY hV h8 hS j ℓ (g • x) = g • thEqv 𝔇 yA A₀ B hY hV h8 hS j ℓ x := by
  show thMap 𝔇 yA A₀ B hY hV h8 j ℓ (g • x) = g • thMap 𝔇 yA A₀ B hY hV h8 j ℓ x
  have : (levelPowerEquiv 𝔇 yA A₀ B hY hV h8 j ℓ).symm (Pi.single 0 (g • x)) =
      g • (levelPowerEquiv 𝔇 yA A₀ B hY hV h8 j ℓ).symm (Pi.single 0 x) := by
    apply (levelPowerEquiv 𝔇 yA A₀ B hY hV h8 j ℓ).injective
    funext i
    rw [AddEquiv.apply_symm_apply, levelPowerEquiv, phi_smul 𝔇 yA A₀ B hY _ j g hg, ← levelPowerEquiv, AddEquiv.apply_symm_apply]
    by_cases h : i = 0
    · subst h; simp
    · simp [Pi.single_apply, h]
  simp only [thMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [this, map_smul]

def normalizedPowerEquiv : Pk.PlainCohomologyUltraproduct 𝔇 (truncatedQuotientModule hV h8 ℓ) j ≃+ (Fin (ℓ + 1) → Pk.PlainCohomologyUltraproduct 𝔇 (levelQuotientModule V₀ ℓ) j) :=
  (levelPowerEquiv 𝔇 yA A₀ B hY hV h8 j ℓ).trans (AddEquiv.piCongrRight fun _ => thEqv 𝔇 yA A₀ B hY hV h8 hS j ℓ)

theorem normalizedPowerEquiv_apply (z : Pk.PlainCohomologyUltraproduct 𝔇 (truncatedQuotientModule hV h8 ℓ) j) (i : Fin (ℓ + 1)) :
    normalizedPowerEquiv 𝔇 yA A₀ B hY hV h8 hS j ℓ z i = thEqv 𝔇 yA A₀ B hY hV h8 hS j ℓ (levelPowerEquiv 𝔇 yA A₀ B hY hV h8 j ℓ z i) := rfl

theorem normalizedPowerEquiv_zero (z : Pk.PlainCohomologyUltraproduct 𝔇 (truncatedQuotientModule hV h8 ℓ) j) :
    normalizedPowerEquiv 𝔇 yA A₀ B hY hV h8 hS j ℓ z 0 = Pk.plainUltraproductMap 𝔇 (constCoeffHom hV h8 ℓ) j z :=
  (th0_key 𝔇 yA A₀ B hY hV h8 j ℓ z).symm

theorem normalizedPowerEquiv_smul (g : ∀ n, 𝔇.H n) (hg : g ∈ VariableFreeHeckeElements 𝔇 B) (z : Pk.PlainCohomologyUltraproduct 𝔇 (truncatedQuotientModule hV h8 ℓ) j) (i : Fin (ℓ + 1)) :
    normalizedPowerEquiv 𝔇 yA A₀ B hY hV h8 hS j ℓ (g • z) i = g • normalizedPowerEquiv 𝔇 yA A₀ B hY hV h8 hS j ℓ z i := by
  rw [normalizedPowerEquiv_apply, normalizedPowerEquiv_apply, levelPowerEquiv, phi_smul 𝔇 yA A₀ B hY _ j g hg, thetaEquiv_smul 𝔇 yA A₀ B hY hV h8 hS j ℓ g hg]

theorem normalizedPowerEquiv_smul_eq_shift (z : Pk.PlainCohomologyUltraproduct 𝔇 (truncatedQuotientModule hV h8 ℓ) j) (i : Fin (ℓ + 1)) :
    normalizedPowerEquiv 𝔇 yA A₀ B hY hV h8 hS j ℓ ((fun n => 𝔇.s n yA) • z) i =
      if hi : (i : ℕ) = 0 then 0 else normalizedPowerEquiv 𝔇 yA A₀ B hY hV h8 hS j ℓ z ⟨i - 1, by omega⟩ := by
  rw [normalizedPowerEquiv_apply, levelPowerEquiv, phi_shift]
  split_ifs
  · exact map_zero _
  · rfl
end

end CohomologyPowerIso
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace CohomologyPowerIso

open OrderDual

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ}
variable (𝔇 : PatchedFunctor A Δ Tp U) {yA : A} {A₀ : Subring A} (B : ∀ n, Subring (𝔇.H n)) (hY : VariableExtensionClause 𝔇 yA A₀ B)
variable {Vy V₀ : ProfiniteCoefficientModule A Δ} {eV : Vy.X ≃+ (ℕ → V₀.X)} (hV : IsPowerSeriesCoeffEquiv yA A₀ Vy V₀ eV)
  (h8 : ∀ i, ∃ k, ∀ v ∈ Vy.F k, ∀ m < i, eV v m ∈ V₀.F i) (hS : Pk.T.Snake) (j : ℕ)

theorem monotone_truncationOpenSubmodule_ofDual : Monotone fun k : ℕᵒᵈ => truncationOpenSubmodule hV h8 (ofDual k) := fun _ _ h => truncationOpenSubmodule_anti hV h8 h

theorem s0_mono (V₀ : ProfiniteCoefficientModule A Δ) : Monotone fun k : ℕᵒᵈ => Pk.filtrationOpen V₀ (ofDual k) := fun _ _ h => V₀.anti h

abbrev truncationInverseSystem : Pk.ModuleInverseSystem (∀ n, 𝔇.H n) ℕᵒᵈ := (Pk.plainCohomologySystem 𝔇 Vy j).comp _ (monotone_truncationOpenSubmodule_ofDual hV h8)
abbrev filtrationInverseSystem (V₀ : ProfiniteCoefficientModule A Δ) : Pk.ModuleInverseSystem (∀ n, 𝔇.H n) ℕᵒᵈ := (Pk.plainCohomologySystem 𝔇 V₀ j).comp _ (s0_mono V₀)

def constCoeffSystemMap (ℓ : ℕ) : (truncationInverseSystem 𝔇 hV h8 j).X (toDual ℓ) →ₗ[∀ n, 𝔇.H n] (filtrationInverseSystem 𝔇 j V₀).X (toDual ℓ) :=
  Pk.plainUltraproductMap 𝔇 (constCoeffHom hV h8 ℓ) j

def cCoef0 (ℓ : ℕ) : Pk.PlainCohomologyUltraproduct 𝔇 (truncatedQuotientModule hV h8 ℓ) j →+ (ℕ → Pk.PlainCohomologyUltraproduct 𝔇 (levelQuotientModule V₀ ℓ) j) where
  toFun z i := if h : i ≤ ℓ then normalizedPowerEquiv 𝔇 yA A₀ B hY hV h8 hS j ℓ z ⟨i, by omega⟩ else 0
  map_zero' := funext fun i => by by_cases h : i ≤ ℓ <;> simp [h]
  map_add' z z' := funext fun i => by by_cases h : i ≤ ℓ <;> simp [h]

def cCoef (ℓ : ℕ) : (truncationInverseSystem 𝔇 hV h8 j).X (toDual ℓ) →+ (ℕ → (filtrationInverseSystem 𝔇 j V₀).X (toDual ℓ)) := cCoef0 𝔇 B hY hV h8 hS j ℓ

theorem cCf_apply (ℓ : ℕ) (z : (truncationInverseSystem 𝔇 hV h8 j).X (toDual ℓ)) (i : ℕ) :
    cCoef 𝔇 B hY hV h8 hS j ℓ z i =
      if h : i ≤ ℓ then normalizedPowerEquiv 𝔇 yA A₀ B hY hV h8 hS j ℓ z ⟨i, by omega⟩ else 0 := rfl

def cSec (ℓ : ℕ) : Pk.PlainCohomologyUltraproduct 𝔇 (levelQuotientModule V₀ ℓ) j →+ Pk.PlainCohomologyUltraproduct 𝔇 (truncatedQuotientModule hV h8 ℓ) j where
  toFun x := (normalizedPowerEquiv 𝔇 yA A₀ B hY hV h8 hS j ℓ).symm (Pi.single 0 x)
  map_zero' := by simp
  map_add' x x' := by rw [Pi.single_add, map_add]

theorem constCoeffSection_smul (ℓ : ℕ) (g : ∀ n, 𝔇.H n) (hg : g ∈ VariableFreeHeckeElements 𝔇 B) (x : Pk.PlainCohomologyUltraproduct 𝔇 (levelQuotientModule V₀ ℓ) j) :
    cSec 𝔇 B hY hV h8 hS j ℓ (g • x) = g • cSec 𝔇 B hY hV h8 hS j ℓ x := by
  apply (normalizedPowerEquiv 𝔇 yA A₀ B hY hV h8 hS j ℓ).injective
  funext i
  show normalizedPowerEquiv 𝔇 yA A₀ B hY hV h8 hS j ℓ ((normalizedPowerEquiv 𝔇 yA A₀ B hY hV h8 hS j ℓ).symm (Pi.single 0 (g • x))) i =
    normalizedPowerEquiv 𝔇 yA A₀ B hY hV h8 hS j ℓ (g • (normalizedPowerEquiv 𝔇 yA A₀ B hY hV h8 hS j ℓ).symm (Pi.single 0 x)) i
  rw [normalizedPowerEquiv_smul 𝔇 yA A₀ B hY hV h8 hS j ℓ g hg, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  by_cases h : i = 0
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem constCoeffHom_constCoeffSection (ℓ : ℕ) (x : Pk.PlainCohomologyUltraproduct 𝔇 (levelQuotientModule V₀ ℓ) j) :
    Pk.plainUltraproductMap 𝔇 (constCoeffHom hV h8 ℓ) j (cSec 𝔇 B hY hV h8 hS j ℓ x) = x := by
  show Pk.plainUltraproductMap 𝔇 (constCoeffHom hV h8 ℓ) j ((normalizedPowerEquiv 𝔇 yA A₀ B hY hV h8 hS j ℓ).symm (Pi.single 0 x)) = x
  rw [← normalizedPowerEquiv_zero 𝔇 yA A₀ B hY hV h8 hS j ℓ, AddEquiv.apply_symm_apply, Pi.single_eq_same]

theorem c0_sq (ℓ L : ℕ) (h : ℓ ≤ L) (v : (truncatedQuotientModule hV h8 L).X) :
    (Pk.qHom V₀ (show Pk.filtrationOpen V₀ L ≤ Pk.filtrationOpen V₀ ℓ from V₀.anti h)).1 ((constCoeffHom hV h8 L).1 v) =
      (constCoeffHom hV h8 ℓ).1 ((Pk.qHom Vy (truncationOpenSubmodule_anti hV h8 h)).1 v) := by
  induction v using Submodule.Quotient.induction_on with
  | H w => rfl

theorem concrete_ax : AxSet (VariableFreeHeckeElements 𝔇 B) (fun n => 𝔇.s n yA) (truncationInverseSystem 𝔇 hV h8 j) (filtrationInverseSystem 𝔇 j V₀) (constCoeffSystemMap 𝔇 hV h8 j)
    (cCoef 𝔇 B hY hV h8 hS j) := by
  refine ⟨fun ℓ L h z => ?_, fun ℓ g hg z i => ?_, fun ℓ z i hi => ?_, fun ℓ z => ?_, fun ℓ z hz => ?_,
    fun ℓ z i hi => ?_, fun ℓ f => ?_, fun ℓ => ?_, fun ℓ => Pk.finite_plainCohomologyUltraproduct 𝔇 (truncatedQuotientModule hV h8 ℓ) j⟩
  · exact (Pk.plainUltraproductMap_comm 𝔇 (constCoeffHom hV h8 L) (constCoeffHom hV h8 ℓ) _ _ (c0_sq hV h8 ℓ L h) j z).symm
  · rw [cCf_apply, cCf_apply]
    split_ifs
    · exact normalizedPowerEquiv_smul 𝔇 yA A₀ B hY hV h8 hS j ℓ g hg z _
    · show (0 : Pk.PlainCohomologyUltraproduct 𝔇 (levelQuotientModule V₀ ℓ) j) = g • (0 : Pk.PlainCohomologyUltraproduct 𝔇 (levelQuotientModule V₀ ℓ) j)
      rw [smul_zero]
  · rw [cCf_apply, dif_pos hi]
    refine (normalizedPowerEquiv_smul_eq_shift 𝔇 yA A₀ B hY hV h8 hS j ℓ z ⟨i, by omega⟩).trans ?_
    by_cases h0 : i = 0
    · rw [dif_pos h0, if_pos h0]; rfl
    · rw [dif_neg h0, if_neg h0, cCf_apply, dif_pos (by omega)]
  · rw [cCf_apply, dif_pos (Nat.zero_le ℓ)]
    exact normalizedPowerEquiv_zero 𝔇 yA A₀ B hY hV h8 hS j ℓ z
  · apply (normalizedPowerEquiv 𝔇 yA A₀ B hY hV h8 hS j ℓ).injective
    funext i
    have := hz i (by omega)
    rw [cCf_apply, dif_pos (by omega)] at this
    have h0 : normalizedPowerEquiv 𝔇 yA A₀ B hY hV h8 hS j ℓ (0 : Pk.PlainCohomologyUltraproduct 𝔇 (truncatedQuotientModule hV h8 ℓ) j) = 0 := map_zero _
    exact this.trans (congrFun h0 i).symm
  · rw [cCf_apply, dif_neg (by omega)]; rfl
  · refine ⟨(normalizedPowerEquiv 𝔇 yA A₀ B hY hV h8 hS j ℓ).symm fun i => f i, fun i hi => ?_⟩
    exact (cCf_apply 𝔇 B hY hV h8 hS j ℓ _ i).trans ((dif_pos hi).trans
      (congrFun ((normalizedPowerEquiv 𝔇 yA A₀ B hY hV h8 hS j ℓ).apply_symm_apply _) ⟨i, by omega⟩))
  · exact ⟨cSec 𝔇 B hY hV h8 hS j ℓ, fun g hg x => constCoeffSection_smul 𝔇 B hY hV h8 hS j ℓ g hg x,
      fun x => constCoeffHom_constCoeffSection 𝔇 B hY hV h8 hS j ℓ x⟩
end

end CohomologyPowerIso
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {A Δ Tp : Type}
  [CommRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp] (F : FixedWeightSetting E m q k D U A Δ Tp)
def FixedWeightSetting.ιS : F.S.R →+* F.𝒜.𝔇.Tr l := (F.𝒜.𝔇.alg l).comp (F.sA : F.S.R →+* A)
def FixedWeightSetting.OccursInFibreSupport (Φ : ModuleCat.{0} F.S.R → ProfiniteCoefficientModule A Δ) (𝔫 : Ideal F.S.R) (a l₀ : ℕ) (z : F.𝒜.𝔇.Tr l →+* Ql l) : Prop :=
  (RingHom.ker z).comap F.ιS = 𝔫 ∧ F.𝒜.𝒦.Sup (RingHom.ker z) (Φ (ModuleCat.of F.S.R (F.S.R ⧸ 𝔫))) ∧
    ∀ j, (j < a ∨ a + l₀ < j) → lgP (RingHom.ker z) (F.𝒜.𝒦.K j (Φ (ModuleCat.of F.S.R (F.S.R ⧸ 𝔫)))) = 0
def FixedWeightSetting.CoefficientFunctorLaws (Φ : ModuleCat.{0} F.S.R → ProfiniteCoefficientModule A Δ) (I : Ideal (F.𝒜.𝔇.Tr l)) : Prop :=
  (∀ (N' N N'' : ModuleCat.{0} F.S.R) (f : N' ⟶ N) (g : N ⟶ N''), Module.Finite F.S.R N →
    Function.Injective f → Function.Surjective g → LinearMap.range f.hom = LinearMap.ker g.hom → F.𝒜.𝒦.Ses (Φ N') (Φ N) (Φ N'')) ∧
  (∀ (N : ModuleCat.{0} F.S.R) (s : F.S.R), Module.Finite F.S.R N → (∀ n : N, s • n = 0) → Kills F.𝒜.𝒦 (F.ιS s) (Φ N)) ∧
  (∀ (N : ModuleCat.{0} F.S.R) (s : F.S.R), Module.Finite F.S.R N → (∀ n : N, s • n = 0 → n = 0) →
    F.𝒜.𝒦.SesX (F.ιS s) (Φ N) (Φ (ModuleCat.of F.S.R (N ⧸ (Ideal.span {s} • ⊤ : Submodule F.S.R N))))) ∧
  (∀ N : ModuleCat.{0} F.S.R, Module.Finite F.S.R N → ∃ I' : Ideal (F.𝒜.𝔇.Tr l), IsFiniteKilledBy F.𝒜.𝒦 I' (Φ N)) ∧
  IsFiniteKilledBy F.𝒜.𝒦 I F.V ∧
  ∀ j, Nonempty (F.𝒜.𝒦.K j (Φ (ModuleCat.of F.S.R F.S.R)) ≃ₗ[F.𝒜.𝔇.Tr l] F.𝒜.𝒦.K j F.V)
end

namespace T
def SeedGood : Prop := OneDegF → OneGlue → OneGood → ClFib → ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ}
  {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ} {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A Δ Tp : Type} [CommRing A]
  [Algebra (OE E) A] [Monoid Δ] [One Tp] (F : FixedWeightSetting E m q k D U A Δ Tp) (δ : ℕ) (c₀ : G)
  (hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L) (a : (ℕ → G) → OE E) (ε₀ : ℝ) (ξs : OPt F.Z.R) (a₀ : OPt F.A₀)
  (Φ : ModuleCat.{0} F.S.R → ProfiniteCoefficientModule A Δ) (𝔫 : Ideal F.S.R) (I : Ideal (F.𝒜.𝔇.Tr l)) (a' l₀ dS : ℕ),
  F.Ok ex Q Dn δ c₀ a ε₀ → F.CoefficientFunctorLaws Φ I →
  (∀ 𝔭 : Ideal F.S.R, 𝔭.IsPrime → ∃ s : List F.S.R, (∀ x ∈ s, x ∈ 𝔭) ∧ (s.length : ℕ∞) = 𝔭.height ∧
    RingTheory.Sequence.IsWeaklyRegular F.S.R s) →
  (∃ s : List F.S.R, Ideal.ofList s = 𝔫 ∧ RingTheory.Sequence.IsWeaklyRegular F.S.R s) →
  (∀ (P : Ideal (F.𝒜.𝔇.Tr l)) (_ : P.IsPrime), I ≤ P →
    ringKrullDim (F.𝒜.𝔇.Tr l ⧸ P) + ((P.comap F.ιS).height : WithBot ℕ∞) = dS) →
  δ = dS - l₀ → l₀ ≤ dS →
  (∃ z, F.OccursInFibreSupport Φ 𝔫 a' l₀ z ∧ F.At ex Q Dn c₀ hc a ε₀ z ξs a₀) →
  ∃ zs : F.𝒜.𝔇.Tr l →+* Ql l, F.At ex Q Dn c₀ hc a ε₀ zs ξs a₀ ∧ Good F.𝒜.𝒦 F.V (RingHom.ker zs) δ
end T

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {A Δ Tp : Type}
  [CommRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp] (F : FixedWeightSetting E m q k D U A Δ Tp)
abbrev FixedWeightSetting.algS : Algebra F.S.R A := (F.sA : F.S.R →+* A).toAlgebra
def FixedWeightSetting.Phi (𝔪 : Ideal A) : ModuleCat.{0} F.S.R → ProfiniteCoefficientModule A Δ :=
  letI := F.algS
  KillingAfterLocalization.tens F.S.R 𝔪 F.V
end

def QuotientIntegralAwayFrom {S T : Type} [CommRing S] [CommRing T] (ι : S →+* T) (I : Ideal T) (p : ℕ) : Prop :=
  ∀ t : T, ∃ N : ℕ, ((Ideal.Quotient.mk I).comp ι).IsIntegralElem (Ideal.Quotient.mk I ((p : T) ^ N * t))

namespace T
def PhFin : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (Δ : Type) [Monoid Δ] (S : Type)
  [CommRing S] [Algebra S A] (V : ProfiniteCoefficientModule A Δ) (N : ModuleCat.{0} S),
  Finite (A ⧸ IsLocalRing.maximalIdeal A) → Module.Finite A V.X → Module.Finite S N →
  ∀ i, Finite (KillingAfterLocalization.CoefficientTensorProduct S V N ⧸ ((IsLocalRing.maximalIdeal A) ^ i • ⊤ : Submodule A (KillingAfterLocalization.CoefficientTensorProduct S V N)))
def CoefficientFunctorExact : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (Δ : Type) [Monoid Δ] (S : Type)
  [CommRing S] [IsNoetherianRing S] [Algebra S A] (V : ProfiniteCoefficientModule A Δ) (N' N N'' : ModuleCat.{0} S) (f : N' ⟶ N) (g : N ⟶ N''),
  Finite (A ⧸ IsLocalRing.maximalIdeal A) → Module.Finite A V.X → Module.Flat S (KillingAfterLocalization.RestrictedScalarsCarrier S V) → Module.Finite S N →
  Function.Injective f → Function.Surjective g → LinearMap.range f.hom = LinearMap.ker g.hom →
  ProfiniteCoefficientModule.ShortExactExists (KillingAfterLocalization.tens S (IsLocalRing.maximalIdeal A) V N') (KillingAfterLocalization.tens S (IsLocalRing.maximalIdeal A) V N)
    (KillingAfterLocalization.tens S (IsLocalRing.maximalIdeal A) V N'')
def CoefficientFunctorMul : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (Δ : Type) [Monoid Δ] (S : Type)
  [CommRing S] [IsNoetherianRing S] [Algebra S A] (V : ProfiniteCoefficientModule A Δ) (N : ModuleCat.{0} S) (s : S),
  Finite (A ⧸ IsLocalRing.maximalIdeal A) → Module.Finite A V.X → Module.Flat S (KillingAfterLocalization.RestrictedScalarsCarrier S V) → Module.Finite S N →
  (∀ n : N, s • n = 0 → n = 0) →
  ProfiniteCoefficientModule.IsCokernelOfSmul (algebraMap S A s) (KillingAfterLocalization.tens S (IsLocalRing.maximalIdeal A) V N)
    (KillingAfterLocalization.tens S (IsLocalRing.maximalIdeal A) V (ModuleCat.of S (N ⧸ (Ideal.span {s} • ⊤ : Submodule S N))))
def CoefficientFiniteIdeal : Prop := Fin0 → PlainLimitFinite → AnchoredAnnihilation → ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (Δ : Type)
  [Monoid Δ] (Tp : Type) [One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ), p.Prime →
  Finite (A ⧸ IsLocalRing.maximalIdeal A) → IsAdicComplete (IsLocalRing.maximalIdeal A) A →
  ∀ (S : Type) [CommRing S] [IsNoetherianRing S] (sA : S →+* A) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (M : ProfiniteCoefficientModule A Δ),
  IsAnchoredToPlainComplexes 𝔇 p 𝒦 → Module.Finite A M.X → (∀ a : A, ∃ s : S, ∀ v : M.X, (a - sA s) • v = 0) →
  ∃ I, IsFiniteKilledBy 𝒦 I M ∧ QuotientIntegralAwayFrom ((𝔇.alg p).comp sA) I p
def CoefficientIsoInvariance : Prop := AnchoredAnnihilation → ∀ (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] (Tp : Type) [One Tp] (U : Ultrafilter ℕ)
  (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (M M' : ProfiniteCoefficientModule A Δ) (e : M.X ≃ₗ[A] M'.X),
  p.Prime → IsAnchoredToPlainComplexes 𝔇 p 𝒦 → (∀ a b c, ProfiniteCoefficientModule.ShortExactExists a b c → 𝒦.Ses a b c) → (∀ δ v, e (M.act δ v) = M'.act δ (e v)) → (∀ i, ∃ j, ∀ v ∈ M.F j, e v ∈ M'.F i) →
  (∀ i, ∃ j, ∀ v ∈ M'.F j, e.symm v ∈ M.F i) → ∀ j, Nonempty (𝒦.K j M ≃ₗ[𝔇.Tr p] 𝒦.K j M')
def PhiEx : Prop := PhFin → CoefficientFunctorExact → CoefficientFunctorMul → CoefficientFiniteIdeal → CoefficientIsoInvariance → Fin0 → PlainLimitFinite → AnchoredAnnihilation →
  ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {A Δ Tp : Type} [CommRing A]
  [IsLocalRing A] [IsNoetherianRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp] (F : FixedWeightSetting E m q k D U A Δ Tp),
  IsAnchoredToPlainComplexes F.𝒜.𝔇 l F.𝒜.𝒦 → (∀ a b c, ProfiniteCoefficientModule.ShortExactExists a b c → F.𝒜.𝒦.Ses a b c) →
  (∀ (x : A) a c, ProfiniteCoefficientModule.IsCokernelOfSmul x a c → F.𝒜.𝒦.SesX (F.𝒜.𝔇.alg l x) a c) →
  Finite (A ⧸ IsLocalRing.maximalIdeal A) → IsAdicComplete (IsLocalRing.maximalIdeal A) A → Module.Finite A F.V.X →
  (∀ a : A, ∃ s : F.S.R, ∀ v : F.V.X, (a - F.sA s) • v = 0) →
  (letI := F.algS; Module.Flat F.S.R (KillingAfterLocalization.RestrictedScalarsCarrier F.S.R F.V)) →
  (∀ i, ∃ j, ((IsLocalRing.maximalIdeal A) ^ j • ⊤ : Submodule A F.V.X) ≤ F.V.F i) →
  (∀ i, ∃ j, F.V.F j ≤ ((IsLocalRing.maximalIdeal A) ^ i • ⊤ : Submodule A F.V.X)) →
  ∃ I, F.CoefficientFunctorLaws (F.Phi (IsLocalRing.maximalIdeal A)) I ∧ QuotientIntegralAwayFrom F.ιS I l
def PowerSeriesCohenMacaulay₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (h : ℕ) (S : Type) [CommRing S] (e : PS E h ≃+* S),
  FiniteDimensional ℚ_[l] E →
  (∀ 𝔭 : Ideal S, 𝔭.IsPrime → ∃ s : List S, (∀ x ∈ s, x ∈ 𝔭) ∧ (s.length : ℕ∞) = 𝔭.height ∧
    RingTheory.Sequence.IsWeaklyRegular S s) ∧
  (∃ s : List S, Ideal.ofList s = Ideal.span (Set.range fun i => e (MvPowerSeries.X i)) ∧
    RingTheory.Sequence.IsWeaklyRegular S s) ∧
  ∀ (T : Type) [CommRing T] (ι : S →+* T) (I : Ideal T), IsUnit ((l : ℕ) : T) → QuotientIntegralAwayFrom ι I l →
    ∀ (P : Ideal T) (_ : P.IsPrime), I ≤ P → ringKrullDim (T ⧸ P) + ((P.comap ι).height : WithBot ℕ∞) = h
end T
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation TensorProduct

noncomputable section
namespace ChangeOfWeight
namespace KillingAfterLocalization

def zeroProfiniteModule (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] : ProfiniteCoefficientModule A Δ where
  X := PUnit
  act := 1
  F := fun _ => ⊤
  anti := fun _ _ _ => le_rfl
  stab := fun _ _ _ _ => trivial
  fin := fun _ => Finite.of_subsingleton

theorem bijective_of_longExact_subsingleton {T : Type} [CommRing T] (L : LongExactSequence₂ T) (h : ∀ j, Subsingleton (L.X (3 * j + 2))) (j : ℕ) :
    Function.Bijective (L.f (3 * j)) := by
  constructor
  · cases j with
    | zero => exact L.inj
    | succ i =>
      have e := L.ex (3 * i + 2)
      have := h i
      rw [← LinearMap.ker_eq_bot]
      refine e.symm.trans (eq_bot_iff.2 ?_)
      rintro _ ⟨v, rfl⟩
      rw [Subsingleton.elim v 0, map_zero]
      exact Submodule.zero_mem _
  · intro y
    have : Subsingleton (L.X (3 * j + 1 + 1)) := h j
    have hy : y ∈ LinearMap.ker (L.f (3 * j + 1)) := Subsingleton.elim _ _
    rw [← L.ex (3 * j)] at hy
    exact hy

theorem coefficientIsoInvariance_holds : ChangeOfWeight.T.CoefficientIsoInvariance := by
  intro hK A _ Δ _ Tp _ U 𝔇 p 𝒦 M M' e hp hA hS hact h1 h2 j
  have hz : ∀ j, Subsingleton (𝒦.K j (zeroProfiniteModule A Δ)) := by
    intro j
    have h := (hK A Δ Tp U 𝔇 p hp 1 0 𝒦 (Or.inr hA)).2.1 1 (zeroProfiniteModule A Δ) (fun v => rfl) j
    refine ⟨fun x y => ?_⟩
    have hx := h x
    have hy := h y
    rw [map_one, one_smul] at hx hy
    rw [hx, hy]
  have hses : ProfiniteCoefficientModule.ShortExactExists M M' (zeroProfiniteModule A Δ) := by
    refine ⟨⟨e.toLinearMap, hact, h1⟩, ⟨0, fun _ _ => rfl, fun i => ⟨0, fun _ _ => trivial⟩⟩, e.injective,
      fun y => ⟨0, rfl⟩, ?_, fun i => ?_, fun i => ⟨0, fun w _ => ⟨0, Submodule.zero_mem _, rfl⟩⟩⟩
    · show LinearMap.range e.toLinearMap = LinearMap.ker 0
      rw [LinearEquiv.range, LinearMap.ker_zero]
    · obtain ⟨k, hk⟩ := h2 i
      exact ⟨k, fun v hv => by simpa using hk (e v) hv⟩
  obtain ⟨L, hL⟩ := 𝒦.existsLongExactSequence _ _ _ (hS _ _ _ hses)
  have hb := bijective_of_longExact_subsingleton L (fun j => by have := hz j; exact (hL j).2.2.some.toEquiv.subsingleton) j
  exact ⟨((hL j).1.some.symm.trans (LinearEquiv.ofBijective _ hb)).trans (hL j).2.1.some⟩

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] (S : Type) [CommRing S] [Algebra S A] (V : ProfiniteCoefficientModule A Δ)
  (N : ModuleCat.{0} S)

theorem tensor_module_finite (hV : Module.Finite A V.X) (hN : Module.Finite S N) : Module.Finite A (CoefficientTensorProduct S V N) := by
  have : Module.Finite A (RestrictedScalarsCarrier S V) := hV
  exact Module.Finite.equiv (AlgebraTensorModule.cancelBaseChange S A A (RestrictedScalarsCarrier S V) N)

theorem tensor_smul_eq_zero_left (x : A) (h : ∀ v : V.X, x • v = 0) (w : CoefficientTensorProduct S V N) : x • w = 0 := by
  induction w using TensorProduct.induction_on with
  | zero => exact smul_zero _
  | tmul v n =>
    have h1 : x • v = 0 := h v
    rw [smul_tmul', h1, zero_tmul]
  | add a b ha hb => rw [smul_add, ha, hb, add_zero]

theorem tensor_smul_eq_zero_right (s : S) (h : ∀ n : N, s • n = 0) (w : CoefficientTensorProduct S V N) : algebraMap S A s • w = 0 := by
  induction w using TensorProduct.induction_on with
  | zero => exact smul_zero _
  | tmul v n => rw [algebraMap_smul, ← tmul_smul, h, tmul_zero]
  | add a b ha hb => rw [smul_add, ha, hb, add_zero]

def tensorRightUnit : CoefficientTensorProduct S V (ModuleCat.of S S) ≃ₗ[A] V.X := AlgebraTensorModule.rid S A (RestrictedScalarsCarrier S V)

theorem tensorRightUnit_act (δ : Δ) (w : CoefficientTensorProduct S V (ModuleCat.of S S)) :
    tensorRightUnit S V (tAct S V (ModuleCat.of S S) δ w) = V.act δ (tensorRightUnit S V w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul v s => exact ((V.act δ).map_smul (algebraMap S A s) v).symm
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

theorem tF_eq_pow_smul_top (𝔪 : Ideal A) (h : ∀ i, Finite (CoefficientTensorProduct S V N ⧸ (𝔪 ^ i • ⊤ : Submodule A (CoefficientTensorProduct S V N)))) (i : ℕ) :
    tF S 𝔪 V N i = 𝔪 ^ i • ⊤ := if_pos h
end

theorem mapAdic {A M M' : Type} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
    (f : M →ₗ[A] M') (I : Ideal A) (v : M) (hv : v ∈ (I • ⊤ : Submodule A M)) : f v ∈ (I • ⊤ : Submodule A M') :=
  Submodule.smul_induction_on hv (fun a ha w _ => by rw [map_smul]; exact Submodule.smul_mem_smul ha trivial)
    (fun x y hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)

theorem phiExHolds : ChangeOfWeight.T.PhiEx := by
  intro h1 h2 h3 h5 h6 hF0 hQ hK l _ E m q k D U A Δ Tp _ _ _ _ _ _ F hA hS hX hres hcpl hV hthr hflat hF₁ hF₂
  letI := F.algS
  have hp : l.Prime := Fact.out
  obtain ⟨I, hI, hint⟩ := h5 hF0 hQ hK A Δ Tp U F.𝒜.𝔇 l hp hres hcpl F.S.R (F.sA : F.S.R →+* A) F.𝒜.𝒦 F.V hA hV hthr
  refine ⟨I, ⟨fun N' N N'' f g hN hf hg hfg => hS _ _ _ (h2 A Δ F.S.R F.V N' N N'' f g hres hV hflat hN hf hg hfg),
    fun N s _ hs => (hK A Δ Tp U F.𝒜.𝔇 l hp 1 0 F.𝒜.𝒦 (Or.inr hA)).2.1 (F.sA s) _ (tensor_smul_eq_zero_right F.S.R F.V N s hs),
    fun N s hN hs => hX _ _ _ (h3 A Δ F.S.R F.V N s hres hV hflat hN hs), fun N hN => ?_, hI, ?_⟩, hint⟩
  · obtain ⟨I', hI', -⟩ := h5 hF0 hQ hK A Δ Tp U F.𝒜.𝔇 l hp hres hcpl F.S.R (F.sA : F.S.R →+* A) F.𝒜.𝒦
      (F.Phi (IsLocalRing.maximalIdeal A) N) hA (tensor_module_finite F.S.R F.V N hV hN) (fun a => by
        obtain ⟨s, hs⟩ := hthr a
        exact ⟨s, tensor_smul_eq_zero_left F.S.R F.V N _ hs⟩)
    exact ⟨I', hI'⟩
  · have hq := tF_eq_pow_smul_top F.S.R F.V (ModuleCat.of F.S.R F.S.R) _
      (h1 A Δ F.S.R F.V (ModuleCat.of F.S.R F.S.R) hres hV (Module.Finite.self _))
    refine h6 hK A Δ Tp U F.𝒜.𝔇 l F.𝒜.𝒦 (F.Phi (IsLocalRing.maximalIdeal A) (ModuleCat.of F.S.R F.S.R)) F.V
      (tensorRightUnit F.S.R F.V) hp hA hS (tensorRightUnit_act F.S.R F.V) (fun i => ?_) (fun i => ?_)
    · obtain ⟨j, hj⟩ := hF₁ i
      exact ⟨j, fun v hv => hj (mapAdic (tensorRightUnit F.S.R F.V).toLinearMap _ v (hq j ▸ hv))⟩
    · obtain ⟨j, hj⟩ := hF₂ i
      refine ⟨j, fun v hv => ?_⟩
      have h := mapAdic (tensorRightUnit F.S.R F.V).symm.toLinearMap _ v (hj hv)
      rw [← hq i] at h
      exact h

end KillingAfterLocalization
end ChangeOfWeight

end
end
section

open MvPolynomial

noncomputable section
namespace ChangeOfWeight

theorem coefficientFiniteIdeal_holds : ChangeOfWeight.T.CoefficientFiniteIdeal := by
  intro hF0 hFc hAK A _ _ _ Δ _ Tp _ U 𝔇 p hp hfin hcomp S _ _ sA 𝒦 M hanch hM hact
  obtain ⟨hA, hB⟩ := hF0 hFc hAK A Δ Tp U 𝔇 p hp hfin hcomp S sA 𝒦 M hanch hM hact
  let I : Ideal (𝔇.Tr p) := ⨅ j, Module.annihilator (𝔇.Tr p) (𝒦.K j M)
  have hI : ∀ x : 𝔇.Tr p, (∀ j (v : 𝒦.K j M), x • v = 0) → x ∈ I := fun x hx =>
    Submodule.mem_iInf _ |>.2 fun j => Module.mem_annihilator.2 (hx j)
  obtain ⟨s, hs⟩ := hB (∀ n, 𝔇.H n) (algebraMap _ (𝔇.Tr p)) (fun i => ⟨i, rfl⟩)
  have hs' : ∀ g : MvPolynomial (∀ n, 𝔇.H n) S, ∃ c : MvPolynomial (∀ n, 𝔇.H n) S → S,
      eval₂Hom ((𝔇.alg p).comp sA) (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p)) (g - ∑ x ∈ s, C (c x) * x) ∈ I :=
    fun g => let ⟨c, hc⟩ := hs g; ⟨c, hI _ hc⟩
  have hu : IsUnit ((p : 𝔇.Tr p)) := by
    have := IsLocalization.map_units (𝔇.Tr p)
      (⟨((p : ℕ) : ∀ n, 𝔇.H n), Submonoid.mem_powers _⟩ : Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n))
    simpa [map_natCast] using this
  refine ⟨I, ⟨LocalizationQuotientNoetherian.noethQ p ((𝔇.alg p).comp sA) I s hs', fun j => ⟨?_, fun f hf v => ?_⟩⟩,
    fun t => LocalizationQuotientNoetherian.exists_isIntegralElem_mk_pow_mul₂ p ((𝔇.alg p).comp sA) I s hs' t⟩
  · obtain ⟨s0, h0⟩ := hA j
    refine ⟨⟨s0, eq_top_iff.2 fun x _ => ?_⟩⟩
    obtain ⟨N, c, hx⟩ := h0 x
    have hN : IsUnit ((p : 𝔇.Tr p) ^ N) := hu.pow N
    have hx' : x = (↑(hN.unit⁻¹) : 𝔇.Tr p) • (((p : 𝔇.Tr p) ^ N) • x) := by
      rw [smul_smul, IsUnit.val_inv_mul, one_smul]
    rw [hx', hx]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ (Submodule.subset_span hy))
  · exact Module.mem_annihilator.1 ((Submodule.mem_iInf _).1 hf j) v

end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace KillingAfterLocalization

theorem localLength_congr₂ {T : Type} [CommRing T] (𝔭 : Ideal T) [𝔭.IsPrime] {M M' : Type} [AddCommGroup M] [Module T M]
    [AddCommGroup M'] [Module T M'] (e : M ≃ₗ[T] M') : lgP 𝔭 M = lgP 𝔭 M' := by
  unfold lgP
  exact LinearEquiv.length_eq (IsLocalizedModule.mapEquiv 𝔭.primeCompl (LocalizedModule.mkLinearMap 𝔭.primeCompl M)
    (LocalizedModule.mkLinearMap 𝔭.primeCompl M') (Localization.AtPrime 𝔭) e)

theorem seedGoodHolds : ChangeOfWeight.T.SeedGood := by
  intro hOD hOG hGd hCF l _ E m q k D U ex Q Dn A Δ Tp _ _ _ _ F δ c₀ hc a ε₀ ξs a₀ Φ 𝔫 I a' l₀ dS hOk hΦ hcm hreg
    hdim hδ hl hex
  obtain ⟨zs, hocc, hA⟩ := hex
  refine ⟨zs, hA, ?_⟩
  obtain ⟨hses, hkill, hsx, hfin, hfinV, hV⟩ := hΦ
  obtain ⟨hcom, hsup, hdeg⟩ := hocc
  obtain ⟨ξ, hξ, hξm, hfinξ, hsupξ, -, hht, hdg⟩ :=
    hOD (F.𝒜.𝔇.Tr l) (ProfiniteCoefficientModule A Δ) F.𝒜.𝒦 F.S.R F.ιS Φ 𝔫 (RingHom.ker zs) a' l₀ hses hkill hsx hfin hcm hreg hcom
      hdeg hsup
  have := hξ
  have hlg : ∀ j, lgP ξ (F.𝒜.𝒦.K j (Φ (ModuleCat.of F.S.R F.S.R))) = lgP ξ (F.𝒜.𝒦.K j F.V) :=
    fun j => localLength_congr₂ ξ (hV j).some
  have hfinξ' : F.𝒜.𝒦.Fin ξ F.V := fun j => (hlg j) ▸ hfinξ j
  have hsupξ' : F.𝒜.𝒦.Sup ξ F.V := by
    obtain ⟨j, hj⟩ := hsupξ
    exact ⟨j, (hlg j) ▸ hj⟩
  have hdg' : ∀ j, lgP ξ (F.𝒜.𝒦.K j F.V) ≠ 0 → (a' : ℕ∞) + (ξ.comap F.ιS).height ≤ j ∧ j ≤ a' + l₀ :=
    fun j hj => hdg j ((hlg j) ▸ hj)
  have hbound := hCF F δ c₀ hc a ε₀ zs ξs a₀ hOk hA ξ hξ hξm hsupξ'
  rw [hδ] at hbound
  have h1 := hOG (F.𝒜.𝔇.Tr l) (ProfiniteCoefficientModule A Δ) F.𝒜.𝒦 I F.S.R F.ιS F.V (RingHom.ker zs) ξ a' l₀ dS hfinV hξm hfinξ'
    hsupξ' hht hdg' hdim hbound hl
  rw [hδ]
  exact hGd _ _ _ _ _ _ h1

end KillingAfterLocalization
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace CohomologyPowerIso

open OrderDual

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ}
variable (𝔇 : PatchedFunctor A Δ Tp U) {yA : A} {A₀ : Subring A} (B : ∀ n, Subring (𝔇.H n)) (hY : VariableExtensionClause 𝔇 yA A₀ B)
variable {Vy V₀ : ProfiniteCoefficientModule A Δ} {eV : Vy.X ≃+ (ℕ → V₀.X)} (hV : IsPowerSeriesCoeffEquiv yA A₀ Vy V₀ eV)
  (h8 : ∀ i, ∃ k, ∀ v ∈ Vy.F k, ∀ m < i, eV v m ∈ V₀.F i)
  (h9 : ∀ i, ∃ k, ∀ v, (∀ m < k, eV v m ∈ V₀.F k) → v ∈ Vy.F i) (j : ℕ)

theorem nat_orderDual_codirected : ∀ a b : ℕᵒᵈ, ∃ c, c ≤ a ∧ c ≤ b := fun a b =>
  ⟨toDual (max (ofDual a) (ofDual b)), show ofDual a ≤ max (ofDual a) (ofDual b) from le_max_left _ _,
    show ofDual b ≤ max (ofDual a) (ofDual b) from le_max_right _ _⟩

include h9 in
theorem restr_truncationSystem_bijective : Function.Bijective ((Pk.plainCohomologySystem 𝔇 Vy j).restr _ (monotone_truncationOpenSubmodule_ofDual hV h8)) :=
  limit_cofinal_holds _ _ _ _ _ _ nat_orderDual_codirected fun W => by
    obtain ⟨ℓ, hℓ⟩ := exists_truncationOpenSubmodule_le hV h8 h9 W
    exact ⟨toDual ℓ, hℓ⟩

theorem restr_filtrationSystem_bijective (V₀ : ProfiniteCoefficientModule A Δ) : Function.Bijective ((Pk.plainCohomologySystem 𝔇 V₀ j).restr _ (s0_mono V₀)) :=
  limit_cofinal_holds _ _ _ _ _ _ nat_orderDual_codirected fun W => by
    obtain ⟨ℓ, hℓ⟩ := exists_filtrationOpen_le V₀ W
    exact ⟨toDual ℓ, hℓ⟩

include hY hV h8 h9 in
theorem theta_exists (hS : Pk.T.Snake) : ∃ Θ : LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 Vy j ≃+ (ℕ → LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 V₀ j),
    (∀ g ∈ VariableFreeHeckeElements 𝔇 B, ∀ v m, Θ (g • v) m = g • Θ v m) ∧
    ∀ v, Θ ((fun n => 𝔇.s n yA) • v) = fun m => if m = 0 then 0 else Θ v (m - 1) := by
  obtain ⟨Φ, hΦ1, hΦ2⟩ := abs_iso (concrete_ax 𝔇 B hY hV h8 hS j)
  let rY := LinearEquiv.ofBijective _ (restr_truncationSystem_bijective 𝔇 hV h8 h9 j)
  let r0 := LinearEquiv.ofBijective _ (restr_filtrationSystem_bijective 𝔇 j V₀)
  refine ⟨rY.toAddEquiv.trans (Φ.trans (AddEquiv.piCongrRight fun _ => r0.toAddEquiv.symm)),
    fun g hg v m => ?_, fun v => funext fun m => ?_⟩
  · show r0.symm (Φ (rY (g • v)) m) = g • r0.symm (Φ (rY v) m)
    rw [LinearEquiv.map_smul, hΦ1 g hg, LinearEquiv.map_smul]
  · show r0.symm (Φ (rY ((fun n => 𝔇.s n yA) • v)) m) = if m = 0 then 0 else r0.symm (Φ (rY v) (m - 1))
    rw [LinearEquiv.map_smul, hΦ2]
    unfold shSeq
    split_ifs
    · exact map_zero _
    · rfl
end

end CohomologyPowerIso
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace CohomologyPowerIso

section
variable {H : Type} [CommRing H] {Q : Type} [CommRing Q] [Algebra Q H]

theorem poly_split (y : H) (p : Polynomial Q) (m : ℕ) : ∃ q : Polynomial Q,
    Polynomial.aeval y p = ∑ i ∈ Finset.range (m + 1), algebraMap Q H (p.coeff i) * y ^ i + y ^ (m + 1) *
      Polynomial.aeval y q := by
  induction m generalizing p with
  | zero =>
    refine ⟨Polynomial.divX p, ?_⟩
    have h := congrArg (Polynomial.aeval y) (Polynomial.X_mul_divX_add p)
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h
    rw [← h]
    simp only [Finset.sum_range_one, pow_zero, mul_one, zero_add, pow_one]
    ring
  | succ m ih =>
    obtain ⟨q, hq⟩ := ih (Polynomial.divX p)
    refine ⟨q, ?_⟩
    have h := congrArg (Polynomial.aeval y) (Polynomial.X_mul_divX_add p)
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h
    rw [← h, hq, Finset.sum_range_succ' _ (m + 1)]
    simp only [Polynomial.coeff_divX, pow_zero, mul_one, pow_succ]
    rw [mul_add, Finset.mul_sum]
    have : ∀ i ∈ Finset.range (m + 1), y * (algebraMap Q H (p.coeff (i + 1)) * y ^ i) =
        algebraMap Q H (p.coeff (i + 1)) * (y ^ i * y) := fun i _ => by ring
    rw [Finset.sum_congr rfl this]
    ring
end

section
variable {R X Y : Type} [CommRing R] [AddCommGroup X] [AddCommGroup Y] [Module R Y]

theorem shift_pow (r : R) (T : (ℕ → X) → (ℕ → X))
    (hT : ∀ w m, T w m = if m = 0 then 0 else w (m - 1)) (F : Y → ℕ → X) (v : Y)
    (hF : ∀ v, F (r • v) = T (F v)) (k m : ℕ) :
    F (r ^ k • v) m = if k ≤ m then F v (m - k) else 0 := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_smul, hF, hT]
    by_cases h0 : m = 0
    · simp [h0]
    · rw [if_neg h0, ih]
      by_cases hk : k + 1 ≤ m
      · rw [if_pos (show k ≤ m - 1 by omega), if_pos hk, Nat.sub_sub, Nat.add_comm 1 k]
      · rw [if_neg (show ¬ k ≤ m - 1 by omega), if_neg hk]
end

theorem poly_rep {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (s : Set S) (y : S)
    (hadj : Algebra.adjoin R (insert y s) = ⊤) (h : S) :
    ∃ p : Polynomial (Algebra.adjoin R s), Polynomial.aeval y p = h := by
  have h1 : h ∈ Algebra.adjoin R (s ∪ {y}) := by rw [Set.union_singleton, hadj]; trivial
  rw [Algebra.adjoin_union_eq_adjoin_adjoin, Subalgebra.mem_restrictScalars,
    Algebra.adjoin_singleton_eq_range_aeval] at h1
  exact h1

end CohomologyPowerIso
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight

theorem piPowHolds : ChangeOfWeight.T.PiPow := by
  intro A Δ Tp _ _ _ U 𝔇 p _ 𝒦₀ 𝒦 t u₀ yA Vy V₀ A₀ B eV hH j
  obtain ⟨_, _, _, h4, h5, h6, h7, h8, h9, _, h11, _, _, h14, h15⟩ := hH
  have hV : CohomologyPowerIso.IsPowerSeriesCoeffEquiv yA A₀ Vy V₀ eV := ⟨h4, h5, h6, h7, h11⟩
  obtain ⟨Θ, hΘ1, hΘ2⟩ := CohomologyPowerIso.theta_exists 𝔇 B h15 hV h8 h9 j snake_lemma_holds
  have hpow : ∀ (v : LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 Vy j) (k m : ℕ), Θ ((fun n => 𝔇.s n yA) ^ k • v) m =
      if k ≤ m then Θ v (m - k) else 0 := fun v k m =>
    CohomologyPowerIso.shift_pow (fun n => 𝔇.s n yA) (fun w m => if m = 0 then 0 else w (m - 1)) (fun _ _ => rfl)
      (fun v => Θ v) v hΘ2 k m
  refine ⟨Θ, fun g hg v m => hΘ1 g hg v m, fun v => ?_, fun g => ?_⟩
  · rw [hΘ2]
    rfl
  · choose pp hpp using fun n => CohomologyPowerIso.poly_rep (Set.range (𝔇.ut n)) (𝔇.s n yA) (h14 n) (g n)
    let P : ℕ → ∀ n, 𝔇.H n := fun i n => ((pp n).coeff i : 𝔇.H n)
    have hP : ∀ i, P i ∈ CohomologyPowerIso.VariableFreeHeckeElements 𝔇 B := fun i n => ((pp n).coeff i).2
    refine ⟨P, fun i n => hP i n, fun v => funext fun m => ?_⟩
    choose qq hqq using fun n => CohomologyPowerIso.poly_split (𝔇.s n yA) (pp n) m
    have hg : g = ∑ i ∈ Finset.range (m + 1), P i * (fun n => 𝔇.s n yA) ^ i +
        (fun n => 𝔇.s n yA) ^ (m + 1) * (fun n => Polynomial.aeval (𝔇.s n yA) (qq n)) := by
      funext n
      rw [← hpp n, hqq n]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, P]
      rfl
    rw [hg, add_smul, Finset.sum_smul, map_add, map_sum, Pi.add_apply, Finset.sum_apply, mul_smul,
      hpow, if_neg (by omega), add_zero]
    show _ = ∑ i ∈ Finset.range (m + 1), P i • Θ v (m - i)
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_smul, hΘ1 _ (hP i), hpow, if_pos (by rw [Finset.mem_range] at hi; omega)]

end ChangeOfWeight
end
end
section

open scoped Classical
open TensorProduct IsLocalRing

noncomputable section
namespace ChangeOfWeight

theorem tensor_quotient_finite_holds : T.PhFin := by
  intro A _ _ _ Δ _ S _ _ V N hk hV hN i
  have := TensorCoefficientFunctor.finite_tensor_coefficient S V N hV hN
  exact TensorCoefficientFunctor.finite_quotient_maximalIdeal_pow_smul hk i

theorem coefficientFunctorExact_holds : T.CoefficientFunctorExact := by
  intro A _ _ _ Δ _ S _ _ _ V N' N N'' f g hk hV hfl hN hf hg hfg
  have hN' : Module.Finite S N' := Module.Finite.of_injective f.hom hf
  have hN'' : Module.Finite S N'' := Module.Finite.of_surjective g.hom hg
  have hX : Module.Finite A (KillingAfterLocalization.tens S (maximalIdeal A) V N).X := TensorCoefficientFunctor.finite_tensor_coefficient S V N hV hN
  refine ⟨TensorCoefficientFunctor.adicHom (maximalIdeal A) (AlgebraTensorModule.lTensor A (KillingAfterLocalization.RestrictedScalarsCarrier S V) f.hom)
      (fun δ v => TensorCoefficientFunctor.lTEquiv S V f.hom δ v) (TensorCoefficientFunctor.tensor_filtration_eq_maximalIdeal_pow_smul S V N' hk hV hN') (TensorCoefficientFunctor.tensor_filtration_eq_maximalIdeal_pow_smul S V N hk hV hN),
    TensorCoefficientFunctor.adicHom (maximalIdeal A) (AlgebraTensorModule.lTensor A (KillingAfterLocalization.RestrictedScalarsCarrier S V) g.hom)
      (fun δ v => TensorCoefficientFunctor.lTEquiv S V g.hom δ v) (TensorCoefficientFunctor.tensor_filtration_eq_maximalIdeal_pow_smul S V N hk hV hN) (TensorCoefficientFunctor.tensor_filtration_eq_maximalIdeal_pow_smul S V N'' hk hV hN''), ?_⟩
  refine TensorCoefficientFunctor.shortExact_adic_filtration (maximalIdeal A) _ _ (TensorCoefficientFunctor.tensor_filtration_eq_maximalIdeal_pow_smul S V N' hk hV hN') (TensorCoefficientFunctor.tensor_filtration_eq_maximalIdeal_pow_smul S V N hk hV hN)
    (TensorCoefficientFunctor.tensor_filtration_eq_maximalIdeal_pow_smul S V N'' hk hV hN'') ?_ ?_ ?_
  · exact Module.Flat.lTensor_preserves_injective_linearMap f.hom hf
  · exact LinearMap.lTensor_surjective _ hg
  · have hex : Function.Exact f.hom g.hom := LinearMap.exact_iff.2 hfg.symm
    have hE := lTensor_exact (KillingAfterLocalization.RestrictedScalarsCarrier S V) hex hg
    ext y
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    exact (hE y).symm

theorem coefficientFunctorMul_holds : T.CoefficientFunctorMul := by
  intro A _ _ _ Δ _ S _ _ _ V N s hk hV hfl hN hs
  have hQ : Module.Finite S (ModuleCat.of S (N ⧸ (Ideal.span {s} • ⊤ : Submodule S N))) :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  have hX : Module.Finite A (KillingAfterLocalization.tens S (maximalIdeal A) V N).X := TensorCoefficientFunctor.finite_tensor_coefficient S V N hV hN
  let q : N →ₗ[S] ModuleCat.of S (N ⧸ (Ideal.span {s} • ⊤ : Submodule S N)) := Submodule.mkQ _
  refine ⟨TensorCoefficientFunctor.adicHom (maximalIdeal A) (AlgebraTensorModule.lTensor A (KillingAfterLocalization.RestrictedScalarsCarrier S V) q)
      (fun δ v => TensorCoefficientFunctor.lTEquiv S V q δ v) (TensorCoefficientFunctor.tensor_filtration_eq_maximalIdeal_pow_smul S V N hk hV hN) (TensorCoefficientFunctor.tensor_filtration_eq_maximalIdeal_pow_smul S V _ hk hV hQ), ?_⟩
  refine TensorCoefficientFunctor.shortExact_adic_filtration (maximalIdeal A) _ _ (TensorCoefficientFunctor.tensor_filtration_eq_maximalIdeal_pow_smul S V N hk hV hN) (TensorCoefficientFunctor.tensor_filtration_eq_maximalIdeal_pow_smul S V N hk hV hN)
    (TensorCoefficientFunctor.tensor_filtration_eq_maximalIdeal_pow_smul S V _ hk hV hQ) ?_ ?_ ?_
  · intro a b h
    have h' := h
    simp only [LinearMap.smul_apply, LinearMap.id_apply] at h'
    refine Module.Flat.lTensor_preserves_injective_linearMap _ (TensorCoefficientFunctor.mulInj S N s hs) ?_
    have e1 := TensorCoefficientFunctor.smulEq S V N s a
    have e2 := TensorCoefficientFunctor.smulEq S V N s b
    exact e1.symm.trans (h'.trans e2)
  · exact LinearMap.lTensor_surjective _ (Submodule.mkQ_surjective _)
  · have hE := lTensor_exact (KillingAfterLocalization.RestrictedScalarsCarrier S V) (TensorCoefficientFunctor.mulExact S N s) (Submodule.mkQ_surjective _)
    ext y
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    refine Iff.trans ?_ (hE y).symm
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, (TensorCoefficientFunctor.smulEq S V N s z).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, TensorCoefficientFunctor.smulEq S V N s z⟩

end ChangeOfWeight

end
end
