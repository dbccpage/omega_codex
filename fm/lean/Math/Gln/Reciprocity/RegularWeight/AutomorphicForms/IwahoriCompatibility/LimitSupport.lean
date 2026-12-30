import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedCohomology.DiagonalUnitDecomposition
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Gln.Reciprocity.RegularWeight.Families.Patching.HeckeActionTransfer
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Mathlib.RingTheory.Support
import Mathlib.RingTheory.Localization.Finiteness
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriCompatibility.LocalEmbeddings
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.GroupCohomology.PolynomialResolution
section

open ChangeOfWeight IsLocalRing

noncomputable section
namespace NonPolarizableAndCovers.LimitAnnihilatorBound

section
variable {A Δ Tp F : Type} [CommRing A] [Monoid Δ] [_root_.One Tp] [Field F] {U : Ultrafilter ℕ}
  (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (V : ProfiniteCoefficientModule A Δ) (j : ℕ)
  (χ : (∀ n, 𝔇.H n) →+* F)

theorem isU (hp : (p : F) ≠ 0) : IsUnit (χ ((p : ℕ) : ∀ n, 𝔇.H n)) := by
  rw [map_natCast]
  exact isUnit_iff_ne_zero.2 hp

def characterOnActingRing (hp : (p : F) ≠ 0) : 𝔇.Tr p →+* F :=
  _root_.IsLocalization.Away.lift ((p : ℕ) : ∀ n, 𝔇.H n) (_root_.NonPolarizableAndCovers.LimitAnnihilatorBound.isU 𝔇 p χ hp)

theorem zL_algebraMap (hp : (p : F) ≠ 0) (h : ∀ n, 𝔇.H n) : _root_.NonPolarizableAndCovers.LimitAnnihilatorBound.characterOnActingRing 𝔇 p χ hp (algebraMap _ (𝔇.Tr p) h) = χ h :=
  _root_.IsLocalization.lift_eq _ _

theorem exists_pow_mul_smul_eq_zero (hA : IsAnchoredToPlainComplexes 𝔇 p 𝒦) (f : ∀ n, 𝔇.H n)
    (hf : ∀ v : 𝒦.K j V, algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) f • v = 0) (y : Pk.PlainCohomologyLimit 𝔇 V j) :
    ∃ m : ℕ, (((p : ℕ) : ∀ n, 𝔇.H n) ^ m * f) • y = 0 := by
  obtain ⟨e⟩ := hA V j
  have h1 : algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) f •
      (_root_.LocalizedModule.mk y 1 : LocalizedModule (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (Pk.PlainCohomologyLimit 𝔇 V j)) = 0 := by
    have h2 := hf (e.symm (_root_.LocalizedModule.mk y 1))
    rw [← e.symm.map_smul] at h2
    exact e.symm.map_eq_zero_iff.1 h2
  rw [algebraMap_smul, LocalizedModule.smul'_mk, ← LocalizedModule.zero_mk 1, _root_.LocalizedModule.mk_eq] at h1
  obtain ⟨⟨c, m, rfl⟩, hc⟩ := h1
  refine ⟨m, ?_⟩
  rw [mul_smul]
  simpa only [_root_.Submonoid.smul_def, one_smul, smul_zero] using hc

theorem killAll (hA : IsAnchoredToPlainComplexes 𝔇 p 𝒦) (s : Finset (Pk.PlainCohomologyLimit 𝔇 V j))
    (hs : ∀ x : Pk.PlainCohomologyLimit 𝔇 V j, ∃ coef : Pk.PlainCohomologyLimit 𝔇 V j → A, x = ∑ y ∈ s, (_root_.RingHom.pi fun n => 𝔇.s n) (coef y) • y)
    (f : ∀ n, 𝔇.H n) (hf : ∀ v : 𝒦.K j V, algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) f • v = 0) :
    ∃ N : ℕ, ∀ x : Pk.PlainCohomologyLimit 𝔇 V j, (((p : ℕ) : ∀ n, 𝔇.H n) ^ N * f) • x = 0 := by
  classical
  choose m hm using exists_pow_mul_smul_eq_zero 𝔇 p 𝒦 V j hA f hf
  refine ⟨∑ y ∈ s, m y, fun x => ?_⟩
  obtain ⟨coef, rfl⟩ := hs x
  rw [Finset.smul_sum]
  refine Finset.sum_eq_zero fun y hy => ?_
  have hle : m y ≤ ∑ y ∈ s, m y := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) hy
  rw [smul_comm, ← Nat.sub_add_cancel hle, pow_add, mul_assoc, mul_smul, hm y, smul_zero, smul_zero]
end

section
variable {A Δ Tp F : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Monoid Δ] [_root_.One Tp] [Field F]
  {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (V : ProfiniteCoefficientModule A Δ) (j : ℕ)
  (χ : (∀ n, 𝔇.H n) →+* F)

theorem fin_K (hres : Finite (A ⧸ maximalIdeal A)) (hcpl : IsAdicComplete (maximalIdeal A) A)
    (hV : Module.Finite A V.X) (hA : IsAnchoredToPlainComplexes 𝔇 p 𝒦) : Module.Finite (𝔇.Tr p) (𝒦.K j V) := by
  obtain ⟨s, hs⟩ := plainLimit_finite_holds A Δ Tp U 𝔇 hres hcpl V hV j
  have : Module.Finite (∀ n, 𝔇.H n) (Pk.PlainCohomologyLimit 𝔇 V j) := ⟨⟨s, eq_top_iff.2 fun x _ => by
    obtain ⟨coef, hx⟩ := hs x
    rw [hx]
    exact _root_.Submodule.sum_mem _ fun y hy => _root_.Submodule.smul_mem _ _ (Submodule.subset_span hy)⟩⟩
  obtain ⟨e⟩ := hA V j
  exact _root_.Module.Finite.equiv e.symm

theorem ann_le (hres : Finite (A ⧸ maximalIdeal A)) (hcpl : IsAdicComplete (maximalIdeal A) A)
    (hV : Module.Finite A V.X) (hA : IsAnchoredToPlainComplexes 𝔇 p 𝒦) (hp : (p : F) ≠ 0)
    (hχ : ∀ h ∈ (𝔇.PatchedCohomologyLimit V j).annihilator, χ h = 0) :
    Module.annihilator (𝔇.Tr p) (𝒦.K j V) ≤ _root_.RingHom.ker (_root_.NonPolarizableAndCovers.LimitAnnihilatorBound.characterOnActingRing 𝔇 p χ hp) := by
  intro s hs
  rw [Module.mem_annihilator] at hs
  obtain ⟨⟨h, q⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) s
  have hsp := IsLocalization.mk'_spec (𝔇.Tr p) h q
  have hf : ∀ v : 𝒦.K j V, algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) h • v = 0 := fun v => by
    rw [← hsp, _root_.mul_comm, mul_smul, hs v, smul_zero]
  obtain ⟨s0, hs0⟩ := plainLimit_finite_holds A Δ Tp U 𝔇 hres hcpl V hV j
  obtain ⟨N, hN⟩ := killAll 𝔇 p 𝒦 V j hA s0 hs0 h hf
  have hmem : ((p : ℕ) : ∀ n, 𝔇.H n) ^ N * h ∈ (𝔇.PatchedCohomologyLimit V j).annihilator := by
    rw [IntegralDuality.LimitAnnihilatorEquality.ann_eq 𝔇 V j, Submodule.mem_annihilator]
    intro x hx
    exact congrArg _root_.Subtype.val (hN ⟨x, hx⟩)
  have h0 := hχ _ hmem
  rw [map_mul, map_pow, map_natCast] at h0
  have hh : χ h = 0 := (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hp)
  rw [_root_.RingHom.mem_ker]
  have h1 := congrArg (_root_.NonPolarizableAndCovers.LimitAnnihilatorBound.characterOnActingRing 𝔇 p χ hp) hsp
  rw [map_mul, zL_algebraMap, zL_algebraMap, hh] at h1
  obtain ⟨k, hk⟩ := q.2
  rw [← hk, map_pow, map_natCast] at h1
  exact (mul_eq_zero.1 h1).resolve_right (pow_ne_zero _ hp)
end
end NonPolarizableAndCovers.LimitAnnihilatorBound
end
end
section

open ChangeOfWeight Filter IsLocalRing

noncomputable section
namespace NonPolarizableAndCovers.EigenPointInSupport

section
variable {A Δ Tp : Type} [CommRing A] [IsLocalRing A] [Monoid Δ] [_root_.One Tp] {U : Ultrafilter ℕ}
  (𝔇 : PatchedFunctor A Δ Tp U) (V : ProfiniteCoefficientModule A Δ) (j e : ℕ) (v : ∀ n k, (𝔇.D n (V.q k)).H j)

def Cmp : Prop := ∀ n k, k + 1 ≤ 𝔇.κ n → (𝔇.map n (V.tr k)).hmap j (v n (k + 1)) = v n k
def Eig : Prop := ∀ n k, k ≤ 𝔇.κ n → ∀ h : 𝔇.H n, ∃ c, h • v n k = 𝔇.s n c • v n k
def Tor : Prop := ∀ n k, k ≤ 𝔇.κ n → ∀ c, 𝔇.s n c • v n k = 0 → c ∈ maximalIdeal A ^ (k - e)

def ev0 (hE : _root_.NonPolarizableAndCovers.EigenPointInSupport.Eig 𝔇 V j v) (n : ℕ) (x : 𝔇.H n) : A := Classical.choose (hE n (𝔇.κ n) le_rfl x)

theorem smul_eigenvector_eq_of_add_eq (hC : _root_.NonPolarizableAndCovers.EigenPointInSupport.Cmp 𝔇 V j v) (hE : _root_.NonPolarizableAndCovers.EigenPointInSupport.Eig 𝔇 V j v) (n : ℕ) (x : 𝔇.H n) :
    ∀ d k, k + d = 𝔇.κ n → x • v n k = 𝔇.s n (_root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n x) • v n k := by
  intro d
  induction d with
  | zero =>
    intro k hk
    rw [_root_.Nat.add_zero] at hk
    subst hk
    exact Classical.choose_spec (hE n (𝔇.κ n) le_rfl x)
  | succ d ih =>
    intro k hk
    have h1 := ih (k + 1) (by omega)
    rw [← hC n k (by omega), ← _root_.LinearMap.map_smul, h1, _root_.LinearMap.map_smul]

theorem ev_spec (hC : _root_.NonPolarizableAndCovers.EigenPointInSupport.Cmp 𝔇 V j v) (hE : _root_.NonPolarizableAndCovers.EigenPointInSupport.Eig 𝔇 V j v) (n k : ℕ) (hk : k ≤ 𝔇.κ n) (x : 𝔇.H n) :
    x • v n k = 𝔇.s n (_root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n x) • v n k :=
  smul_eigenvector_eq_of_add_eq 𝔇 V j v hC hE n x (𝔇.κ n - k) k (by omega)

theorem sep (hC : _root_.NonPolarizableAndCovers.EigenPointInSupport.Cmp 𝔇 V j v) (hE : _root_.NonPolarizableAndCovers.EigenPointInSupport.Eig 𝔇 V j v) (hT : _root_.NonPolarizableAndCovers.EigenPointInSupport.Tor 𝔇 V j e v) (h : ∀ n, 𝔇.H n) (c : ℕ → A)
    (hc : ∀ n k, k ≤ 𝔇.κ n → h n • v n k = 𝔇.s n (c n) • v n k) (r : ℕ) :
    ∀ᶠ n in (U : Filter ℕ), c n - _root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n (h n) ∈ maximalIdeal A ^ r := by
  filter_upwards [𝔇.lim.eventually (eventually_ge_atTop (r + e))] with n hn
  have h1 := hT n (r + e) hn (c n - _root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n (h n)) (by
    rw [map_sub, _root_.sub_smul, ← hc n _ hn, ← _root_.NonPolarizableAndCovers.EigenPointInSupport.ev_spec 𝔇 V j v hC hE n _ hn, sub_self])
  rwa [Nat.add_sub_cancel] at h1
end

section
variable {A Δ Tp : Type} [CommRing A] [IsLocalRing A] [Monoid Δ] [_root_.One Tp] {U : Ultrafilter ℕ}
  (𝔇 : PatchedFunctor A Δ Tp U) (V : ProfiniteCoefficientModule A Δ) (j e : ℕ) (v : ∀ n k, (𝔇.D n (V.q k)).H j)
  (hC : _root_.NonPolarizableAndCovers.EigenPointInSupport.Cmp 𝔇 V j v) (hE : _root_.NonPolarizableAndCovers.EigenPointInSupport.Eig 𝔇 V j v) (hT : _root_.NonPolarizableAndCovers.EigenPointInSupport.Tor 𝔇 V j e v)

def Gd (h : ∀ n, 𝔇.H n) (a : A) : Prop :=
  ∀ r, ∀ᶠ n in (U : Filter ℕ), a - _root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n (h n) ∈ maximalIdeal A ^ r

theorem mem_of_smod {x y : A} {r : ℕ} : x ≡ y [SMOD (maximalIdeal A ^ r • ⊤ : Submodule A A)] ↔
    x - y ∈ maximalIdeal A ^ r := by
  rw [_root_.SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]

theorem limitEigenvalue_unique [IsHausdorff (maximalIdeal A) A] {h : ∀ n, 𝔇.H n} {a b : A}
    (ha : _root_.NonPolarizableAndCovers.EigenPointInSupport.Gd 𝔇 V j v hE h a) (hb : _root_.NonPolarizableAndCovers.EigenPointInSupport.Gd 𝔇 V j v hE h b) : a = b := by
  rw [IsHausdorff.eq_iff_smodEq (I := maximalIdeal A)]
  intro r
  rw [mem_of_smod]
  obtain ⟨n, h1, h2⟩ := ((ha r).and (hb r)).exists
  have e1 : a - b = (a - _root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n (h n)) - (b - _root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n (h n)) := by ring
  rw [e1]
  exact _root_.Ideal.sub_mem _ h1 h2

theorem step (hfin : ∀ r, Finite (A ⧸ maximalIdeal A ^ r)) (h : ∀ n, 𝔇.H n) (r : ℕ) :
    ∃ a : A, ∀ᶠ n in (U : Filter ℕ), a - _root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n (h n) ∈ maximalIdeal A ^ r := by
  have := hfin r
  let f : ℕ → A ⧸ maximalIdeal A ^ r := fun n => _root_.Ideal.Quotient.mk _ (_root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n (h n))
  obtain ⟨b, hb⟩ := Ultrafilter.eq_pure_of_finite (U.map f)
  have h1 : ({b} : Set (A ⧸ maximalIdeal A ^ r)) ∈ U.map f := by
    rw [hb]; exact Ultrafilter.mem_pure.2 (Set.mem_singleton b)
  have h2 : ∀ᶠ n in (U : Filter ℕ), f n = b := h1
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨a, h2.mono fun n hn => ?_⟩
  rw [← _root_.Ideal.Quotient.eq]
  exact hn.symm

theorem limitEigenvalue_exists [IsAdicComplete (maximalIdeal A) A] (hfin : ∀ r, Finite (A ⧸ maximalIdeal A ^ r))
    (h : ∀ n, 𝔇.H n) : ∃ a, Gd 𝔇 V j v hE h a := by
  choose g hg using _root_.NonPolarizableAndCovers.EigenPointInSupport.step 𝔇 V j v hE hfin h
  have hp : ∀ {m n : ℕ}, m ≤ n → g m ≡ g n [SMOD (maximalIdeal A ^ m • ⊤ : Submodule A A)] := by
    intro m n hmn
    rw [mem_of_smod]
    obtain ⟨k, h1, h2⟩ := ((hg m).and (hg n)).exists
    have e1 : g m - g n = (g m - _root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE k (h k)) - (g n - _root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE k (h k)) := by ring
    rw [e1]
    exact _root_.Ideal.sub_mem _ h1 (Ideal.pow_le_pow_right hmn h2)
  obtain ⟨L, hL⟩ := _root_.IsPrecomplete.prec (I := maximalIdeal A) inferInstance hp
  refine ⟨L, fun r => (hg r).mono fun n hn => ?_⟩
  have h3 := mem_of_smod.1 (hL r)
  have e1 : L - _root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n (h n) = (g r - _root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n (h n)) - (g r - L) := by ring
  rw [e1]
  exact _root_.Ideal.sub_mem _ hn h3
end

section
variable {A Δ Tp : Type} [CommRing A] [IsLocalRing A] [Monoid Δ] [_root_.One Tp] {U : Ultrafilter ℕ}
  (𝔇 : PatchedFunctor A Δ Tp U) (V : ProfiniteCoefficientModule A Δ) (j e : ℕ) (v : ∀ n k, (𝔇.D n (V.q k)).H j)
  (hC : _root_.NonPolarizableAndCovers.EigenPointInSupport.Cmp 𝔇 V j v) (hE : _root_.NonPolarizableAndCovers.EigenPointInSupport.Eig 𝔇 V j v) (hT : _root_.NonPolarizableAndCovers.EigenPointInSupport.Tor 𝔇 V j e v)
  [IsAdicComplete (maximalIdeal A) A] (hfin : ∀ r, Finite (A ⧸ maximalIdeal A ^ r))

def chi (h : ∀ n, 𝔇.H n) : A := Classical.choose (limitEigenvalue_exists 𝔇 V j v hE hfin h)

theorem chi_spec (h : ∀ n, 𝔇.H n) : _root_.NonPolarizableAndCovers.EigenPointInSupport.Gd 𝔇 V j v hE h (_root_.NonPolarizableAndCovers.EigenPointInSupport.chi 𝔇 V j v hE hfin h) :=
  Classical.choose_spec (limitEigenvalue_exists 𝔇 V j v hE hfin h)

theorem chi_eq {h : ∀ n, 𝔇.H n} {a : A} (ha : _root_.NonPolarizableAndCovers.EigenPointInSupport.Gd 𝔇 V j v hE h a) : _root_.NonPolarizableAndCovers.EigenPointInSupport.chi 𝔇 V j v hE hfin h = a :=
  limitEigenvalue_unique 𝔇 V j v hE (_root_.NonPolarizableAndCovers.EigenPointInSupport.chi_spec 𝔇 V j v hE hfin h) ha

include hC hT in
theorem chi_one : _root_.NonPolarizableAndCovers.EigenPointInSupport.chi 𝔇 V j v hE hfin 1 = 1 := by
  refine _root_.NonPolarizableAndCovers.EigenPointInSupport.chi_eq 𝔇 V j v hE hfin fun r => _root_.NonPolarizableAndCovers.EigenPointInSupport.sep 𝔇 V j e v hC hE hT 1 (fun _ => 1) (fun n k _ => ?_) r
  rw [map_one, Pi.one_apply]

include hC hT in
theorem chi_zero : _root_.NonPolarizableAndCovers.EigenPointInSupport.chi 𝔇 V j v hE hfin 0 = 0 := by
  refine _root_.NonPolarizableAndCovers.EigenPointInSupport.chi_eq 𝔇 V j v hE hfin fun r => _root_.NonPolarizableAndCovers.EigenPointInSupport.sep 𝔇 V j e v hC hE hT 0 (fun _ => 0) (fun n k _ => ?_) r
  simp

include hC hT in
theorem chi_add (h h' : ∀ n, 𝔇.H n) :
    _root_.NonPolarizableAndCovers.EigenPointInSupport.chi 𝔇 V j v hE hfin (h + h') = _root_.NonPolarizableAndCovers.EigenPointInSupport.chi 𝔇 V j v hE hfin h + _root_.NonPolarizableAndCovers.EigenPointInSupport.chi 𝔇 V j v hE hfin h' := by
  refine _root_.NonPolarizableAndCovers.EigenPointInSupport.chi_eq 𝔇 V j v hE hfin fun r => ?_
  have hs := _root_.NonPolarizableAndCovers.EigenPointInSupport.sep 𝔇 V j e v hC hE hT (h + h') (fun n => _root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n (h n) + _root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n (h' n))
    (fun n k hk => by
      rw [Pi.add_apply, add_smul, _root_.map_add, add_smul, ← _root_.NonPolarizableAndCovers.EigenPointInSupport.ev_spec 𝔇 V j v hC hE n k hk,
        ← _root_.NonPolarizableAndCovers.EigenPointInSupport.ev_spec 𝔇 V j v hC hE n k hk]) r
  filter_upwards [_root_.NonPolarizableAndCovers.EigenPointInSupport.chi_spec 𝔇 V j v hE hfin h r, _root_.NonPolarizableAndCovers.EigenPointInSupport.chi_spec 𝔇 V j v hE hfin h' r, hs] with n h1 h2 h3
  have e1 : _root_.NonPolarizableAndCovers.EigenPointInSupport.chi 𝔇 V j v hE hfin h + _root_.NonPolarizableAndCovers.EigenPointInSupport.chi 𝔇 V j v hE hfin h' - _root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n ((h + h') n) =
      (_root_.NonPolarizableAndCovers.EigenPointInSupport.chi 𝔇 V j v hE hfin h - _root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n (h n)) + (_root_.NonPolarizableAndCovers.EigenPointInSupport.chi 𝔇 V j v hE hfin h' - _root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n (h' n)) +
      (_root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n (h n) + _root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n (h' n) - _root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n ((h + h') n)) := by ring
  rw [e1]
  exact _root_.Ideal.add_mem _ (_root_.Ideal.add_mem _ h1 h2) h3

include hC hT in
theorem chi_mul (h h' : ∀ n, 𝔇.H n) :
    _root_.NonPolarizableAndCovers.EigenPointInSupport.chi 𝔇 V j v hE hfin (h * h') = _root_.NonPolarizableAndCovers.EigenPointInSupport.chi 𝔇 V j v hE hfin h * _root_.NonPolarizableAndCovers.EigenPointInSupport.chi 𝔇 V j v hE hfin h' := by
  refine _root_.NonPolarizableAndCovers.EigenPointInSupport.chi_eq 𝔇 V j v hE hfin fun r => ?_
  have hs := _root_.NonPolarizableAndCovers.EigenPointInSupport.sep 𝔇 V j e v hC hE hT (h * h') (fun n => _root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n (h n) * _root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n (h' n))
    (fun n k hk => by
      rw [_root_.Pi.mul_apply, mul_smul, _root_.NonPolarizableAndCovers.EigenPointInSupport.ev_spec 𝔇 V j v hC hE n k hk (h' n), smul_comm,
        _root_.NonPolarizableAndCovers.EigenPointInSupport.ev_spec 𝔇 V j v hC hE n k hk (h n), ← mul_smul, ← map_mul, _root_.mul_comm]) r
  filter_upwards [_root_.NonPolarizableAndCovers.EigenPointInSupport.chi_spec 𝔇 V j v hE hfin h r, _root_.NonPolarizableAndCovers.EigenPointInSupport.chi_spec 𝔇 V j v hE hfin h' r, hs] with n h1 h2 h3
  have e1 : _root_.NonPolarizableAndCovers.EigenPointInSupport.chi 𝔇 V j v hE hfin h * _root_.NonPolarizableAndCovers.EigenPointInSupport.chi 𝔇 V j v hE hfin h' - _root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n ((h * h') n) =
      _root_.NonPolarizableAndCovers.EigenPointInSupport.chi 𝔇 V j v hE hfin h * (_root_.NonPolarizableAndCovers.EigenPointInSupport.chi 𝔇 V j v hE hfin h' - _root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n (h' n)) +
      _root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n (h' n) * (_root_.NonPolarizableAndCovers.EigenPointInSupport.chi 𝔇 V j v hE hfin h - _root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n (h n)) +
      (_root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n (h n) * _root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n (h' n) - _root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n ((h * h') n)) := by ring
  rw [e1]
  exact _root_.Ideal.add_mem _ (_root_.Ideal.add_mem _ (Ideal.mul_mem_left _ _ h2) (Ideal.mul_mem_left _ _ h1)) h3

include hC hT in
def eigenCharacter : (∀ n, 𝔇.H n) →+* A where
  toFun := _root_.NonPolarizableAndCovers.EigenPointInSupport.chi 𝔇 V j v hE hfin
  map_one' := _root_.NonPolarizableAndCovers.EigenPointInSupport.chi_one 𝔇 V j e v hC hE hT hfin
  map_mul' := _root_.NonPolarizableAndCovers.EigenPointInSupport.chi_mul 𝔇 V j e v hC hE hT hfin
  map_zero' := _root_.NonPolarizableAndCovers.EigenPointInSupport.chi_zero 𝔇 V j e v hC hE hT hfin
  map_add' := _root_.NonPolarizableAndCovers.EigenPointInSupport.chi_add 𝔇 V j e v hC hE hT hfin

include hC hT in
theorem chi_ann (h : ∀ n, 𝔇.H n) (hh : h ∈ (𝔇.PatchedCohomologyLimit V j).annihilator) : _root_.NonPolarizableAndCovers.EigenPointInSupport.chi 𝔇 V j v hE hfin h = 0 := by
  let x : ∀ k, _root_.ChangeOfWeight.UPr U 𝔇.H (fun n => (𝔇.D n (V.q k)).H j) := fun k => _root_.Submodule.Quotient.mk (fun n => v n k)
  have hx : x ∈ 𝔇.PatchedCohomologyLimit V j := by
    intro k
    show _root_.ChangeOfWeight.upMap U _ (_root_.Submodule.Quotient.mk _) = _root_.Submodule.Quotient.mk _
    rw [_root_.ChangeOfWeight.upMap, Submodule.mapQ_apply, _root_.Submodule.Quotient.eq]
    show ∀ᶠ n in (U : Filter ℕ), _
    filter_upwards [𝔇.lim.eventually (eventually_ge_atTop (k + 1))] with n hn
    show (𝔇.map n (V.tr k)).hmap j (v n (k + 1)) - v n k = 0
    rw [hC n k hn, sub_self]
  have h0 := Submodule.mem_annihilator.1 hh x hx
  have hk : ∀ k, ∀ᶠ n in (U : Filter ℕ), h n • v n k = 0 := by
    intro k
    have h2 : h • x k = 0 := congrFun h0 k
    rw [← _root_.Submodule.Quotient.mk_smul, _root_.Submodule.Quotient.mk_eq_zero] at h2
    exact h2
  refine _root_.NonPolarizableAndCovers.EigenPointInSupport.chi_eq 𝔇 V j v hE hfin fun r => ?_
  filter_upwards [𝔇.lim.eventually (eventually_ge_atTop (r + e)), hk (r + e)] with n hn h3
  have h4 := hT n (r + e) hn (_root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n (h n)) (by rw [← _root_.NonPolarizableAndCovers.EigenPointInSupport.ev_spec 𝔇 V j v hC hE n _ hn]; exact h3)
  rw [Nat.add_sub_cancel] at h4
  rw [_root_.zero_sub]
  exact _root_.NegMemClass.neg_mem h4

include hC hE hT hfin in
theorem ptMain : ∃ χ : (∀ n, 𝔇.H n) →+* A, (∀ h ∈ (𝔇.PatchedCohomologyLimit V j).annihilator, χ h = 0) ∧
    ∀ (h : ∀ n, 𝔇.H n) (c : ℕ → A), (∀ n k, k ≤ 𝔇.κ n → h n • v n k = 𝔇.s n (c n) • v n k) →
      ∀ r, ∀ᶠ n in (U : Filter ℕ), χ h - c n ∈ maximalIdeal A ^ r := by
  refine ⟨_root_.NonPolarizableAndCovers.EigenPointInSupport.eigenCharacter 𝔇 V j e v hC hE hT hfin, fun h hh => chi_ann 𝔇 V j e v hC hE hT hfin h hh, fun h c hc r => ?_⟩
  filter_upwards [_root_.NonPolarizableAndCovers.EigenPointInSupport.chi_spec 𝔇 V j v hE hfin h r, _root_.NonPolarizableAndCovers.EigenPointInSupport.sep 𝔇 V j e v hC hE hT h c hc r] with n h1 h2
  show _root_.NonPolarizableAndCovers.EigenPointInSupport.chi 𝔇 V j v hE hfin h - c n ∈ _
  have e1 : _root_.NonPolarizableAndCovers.EigenPointInSupport.chi 𝔇 V j v hE hfin h - c n =
      (_root_.NonPolarizableAndCovers.EigenPointInSupport.chi 𝔇 V j v hE hfin h - _root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n (h n)) - (c n - _root_.NonPolarizableAndCovers.EigenPointInSupport.ev0 𝔇 V j v hE n (h n)) := by ring
  rw [e1]
  exact _root_.Ideal.sub_mem _ h1 h2
end
end NonPolarizableAndCovers.EigenPointInSupport
end
end
section
open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localComponentGL prodGL localToAdelicGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IxS sphericalHeckeMultiset IsSys)
open NonPolarizableAndCovers.X NonPolarizableAndCovers.X.P
open scoped Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.ComplexVectorFunctions
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 0)] {L : Fld} [NumberField L]
  [IsCMField L] {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} (b : UltrafilterLevelFrame l E L J S) (ι : Ql l ≃+* ℂ) (V : ProfiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid)
  {d : ℕ} (eV : V.X ≃+ (Fin d → OE E)) (ρp : b.W.LA.G b.LB.m →* Matrix (Fin d) (Fin d) (Ql l))
def complexCoords : V.X →+ (Fin d → ℂ) where
  toFun v := fun i => ι (eV v i : Ql l)
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp
theorem complexCoords_apply (v : V.X) : complexCoords b ι V eV v = fun i => ι (eV v i : Ql l) := rfl
theorem complexCoords_inj {v v' : V.X} (h : complexCoords b ι V eV v = complexCoords b ι V eV v') : v = v' := by
  apply eV.injective; funext i
  have := congrFun h i
  simp only [complexCoords_apply] at this
  exact Subtype.val_injective (ι.injective this)
def complexValueAt (g : GLa L Rank.r) : V.X →+ (Fin d → ℂ) :=
  (Matrix.mulVecLin ((ρp (b.W.j g)).map ι)).toAddMonoidHom.comp (complexCoords b ι V eV)
theorem complexValueAt_apply (g : GLa L Rank.r) (v : V.X) : complexValueAt b ι V eV ρp g v = ((ρp (b.W.j g)).map ι) *ᵥ complexCoords b ι V eV v := rfl
theorem map_mulι (x y : b.W.LA.G b.LB.m) : (ρp (x * y)).map ι = (ρp x).map ι * (ρp y).map ι := by
  rw [map_mul]; exact Matrix.map_mul (f := (ι : Ql l →+* ℂ))
theorem map_oneι : (ρp 1).map ι = 1 := by
  rw [map_one]; exact Matrix.map_one (ι : Ql l →+* ℂ) (map_zero ι) (map_one ι)
theorem complexValueAt_inj (g : GLa L Rank.r) {v v' : V.X} (h : complexValueAt b ι V eV ρp g v = complexValueAt b ι V eV ρp g v') : v = v' := by
  apply complexCoords_inj b ι V eV
  have h2 := congrArg (fun w => (ρp (b.W.j g⁻¹)).map ι *ᵥ w) h
  simp only [complexValueAt_apply, Matrix.mulVec_mulVec, ← map_mulι, ← map_mul, inv_mul_cancel] at h2
  rwa [map_one, map_oneι, Matrix.one_mulVec, Matrix.one_mulVec] at h2
theorem mulVec_complexCoords (nn : b.W.P.Δ → Ql l) (hact : ∀ (δ : b.W.P.Δ) v, (ρp δ).mulVec (fun i => (eV v i : Ql l)) =
    nn δ • fun i => (eV (V.act (b.W.e δ) v) i : Ql l)) (δ : b.W.P.Δ) (v : V.X) :
    (ρp δ).map ι *ᵥ complexCoords b ι V eV v = ι (nn δ) • complexCoords b ι V eV (V.act (b.W.e δ) v) := by
  funext i
  have h1 := RingHom.map_mulVec (ι : Ql l →+* ℂ) (ρp δ) (fun i => (eV v i : Ql l)) i
  rw [hact] at h1
  simp only [complexCoords_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Pi.smul_apply, smul_eq_mul, RingHom.coe_coe, map_mul] at h1
  rw [h1]; rfl
theorem kDel (k : prodGL J) : b.W.j k.1 ∈ b.W.P.Δ := b.W.P.le _ ((b.W.generalLinearAtP₂.lev _).1 k.2).2
theorem levelGroupRep_eq (k : prodGL J) : levelGroupRep b V.act k = V.act (b.W.e ⟨b.W.j k.1, kDel b k⟩) := rfl
theorem complexValueAt_k (nn : b.W.P.Δ → Ql l) (hact : ∀ (δ : b.W.P.Δ) v, (ρp δ).mulVec (fun i => (eV v i : Ql l)) =
    nn δ • fun i => (eV (V.act (b.W.e δ) v) i : Ql l)) (hone : ∀ δ : b.W.P.Δ, (δ : b.W.LA.G b.LB.m) ∈ b.W.P.K → nn δ = 1)
    (g : GLa L Rank.r) (k : prodGL J) (v : V.X) :
    complexValueAt b ι V eV ρp (g * k) v = complexValueAt b ι V eV ρp g (levelGroupRep b V.act k v) := by
  have h1 := mulVec_complexCoords b ι V eV ρp nn hact ⟨b.W.j k.1, kDel b k⟩ v
  rw [hone ⟨b.W.j k.1, kDel b k⟩ ((b.W.generalLinearAtP₂.lev k.1).1 k.2).2, map_one, one_smul] at h1
  have hj : b.W.j (g * k.1) = b.W.j g * b.W.j k.1 := map_mul b.W.j g k.1
  have hm : (ρp (b.W.j (g * k.1))).map ι = (ρp (b.W.j g)).map ι * (ρp (b.W.j k.1)).map ι :=
    (congrArg (fun x => (ρp x).map ι) hj).trans (map_mulι b ι ρp _ _)
  calc complexValueAt b ι V eV ρp (g * k) v = (ρp (b.W.j (g * k.1))).map ι *ᵥ complexCoords b ι V eV v := rfl
    _ = ((ρp (b.W.j g)).map ι * (ρp (b.W.j k.1)).map ι) *ᵥ complexCoords b ι V eV v := congrArg (· *ᵥ complexCoords b ι V eV v) hm
    _ = (ρp (b.W.j g)).map ι *ᵥ ((ρp (b.W.j k.1)).map ι *ᵥ complexCoords b ι V eV v) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = complexValueAt b ι V eV ρp g (levelGroupRep b V.act k v) := congrArg _ h1
theorem triv_sub {f : GLa L Rank.r → Fin d → ℂ} : f ∈ (Level.triv ℂ (prodGL J)).sub (Fin d → ℂ) ↔
    ∀ (k : prodGL J) g, f (g * k) = f g := by
  refine ⟨fun h k g => ?_, fun h k g => ?_⟩
  · have := h k g
    rwa [show ((Level.triv ℂ (prodGL J)).χ k) = 1 from rfl, Units.val_one, one_smul] at this
  · rw [show ((Level.triv ℂ (prodGL J)).χ k) = 1 from rfl, Units.val_one, one_smul]; exact h k g
theorem complexValueAt_mul (g x : GLa L Rank.r) (v : V.X) :
    complexValueAt b ι V eV ρp (g * x) v = (ρp (b.W.j g)).map ι *ᵥ ((ρp (b.W.j x)).map ι *ᵥ complexCoords b ι V eV v) := by
  have hj : b.W.j (g * x) = b.W.j g * b.W.j x := map_mul b.W.j g x
  have hm : (ρp (b.W.j (g * x))).map ι = (ρp (b.W.j g)).map ι * (ρp (b.W.j x)).map ι :=
    (congrArg (fun y => (ρp y).map ι) hj).trans (map_mulι b ι ρp _ _)
  calc complexValueAt b ι V eV ρp (g * x) v = (ρp (b.W.j (g * x))).map ι *ᵥ complexCoords b ι V eV v := rfl
    _ = ((ρp (b.W.j g)).map ι * (ρp (b.W.j x)).map ι) *ᵥ complexCoords b ι V eV v := congrArg (· *ᵥ complexCoords b ι V eV v) hm
    _ = _ := (Matrix.mulVec_mulVec _ _ _).symm
theorem kap_inv (k : prodGL J) (v : V.X) : levelGroupRep b V.act k⁻¹ (levelGroupRep b V.act k v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
theorem kap_inv' (k : prodGL J) (v : V.X) : levelGroupRep b V.act k (levelGroupRep b V.act k⁻¹ v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
theorem actionExtendZero_of_coe_eq {N : Type} [AddCommGroup N] [Module (PS E 0) N] (act : b.LB.IwahoriTorusMonoid →* Module.End (PS E 0) N)
    (δ : b.W.P.Δ) (y : b.W.LA.G b.LB.m) (h : (δ : b.W.LA.G b.LB.m) = y) : actionExtendZero b act y = act (b.W.e δ) := by
  subst h; unfold actionExtendZero; rw [dif_pos δ.2]
theorem actionExtendZero_map_one {N : Type} [AddCommGroup N] [Module (PS E 0) N] (act : b.LB.IwahoriTorusMonoid →* Module.End (PS E 0) N) :
    actionExtendZero b act 1 = 1 := by
  rw [actionExtendZero_of_coe_eq b act 1 1 rfl, map_one, map_one]
theorem sum_complexValueAt (Z : Multiset (GLa L Rank.r)) (c : Ql l)
    (hZ : ∀ z ∈ Z, ∀ v, (ρp (b.W.j z)).map ι *ᵥ complexCoords b ι V eV v = ι c • complexCoords b ι V eV (actionExtendZero b V.act (b.W.j z) v))
    (f : GLa L Rank.r → V.X) (g : GLa L Rank.r) :
    (Z.map fun z => complexValueAt b ι V eV ρp (g * z) (f (g * z))).sum = ι c • complexValueAt b ι V eV ρp g (opF b V.act Z f g) := by
  have h1 : ∀ z ∈ Z, complexValueAt b ι V eV ρp (g * z) (f (g * z)) = ι c • complexValueAt b ι V eV ρp g (actionExtendZero b V.act (b.W.j z) (f (g * z))) :=
    fun z hz => (complexValueAt_mul b ι V eV ρp g z _).trans ((congrArg _ (hZ z hz _)).trans (Matrix.mulVec_smul _ _ _))
  calc _ = (Z.map fun z => ι c • complexValueAt b ι V eV ρp g (actionExtendZero b V.act (b.W.j z) (f (g * z)))).sum :=
        congrArg Multiset.sum (Multiset.map_congr rfl h1)
    _ = ι c • (Z.map fun z => complexValueAt b ι V eV ρp g (actionExtendZero b V.act (b.W.j z) (f (g * z)))).sum := by
        rw [Multiset.smul_sum, Multiset.map_map]; rfl
    _ = _ := by rw [opF, map_multiset_sum, Multiset.map_map]; rfl
theorem transl_sum {N : Type} [AddCommGroup N] [Module ℂ N] (X : Multiset (GLa L Rank.r)) (φ : GLa L Rank.r → N)
    (g : GLa L Rank.r) : ArithmeticGroupCohomology.transl N (NormFunctor.opS ℂ X) φ g = (X.map fun h => φ (g * h)).sum := by
  induction X using Multiset.induction_on with
  | empty => simp [NormFunctor.opS]
  | cons h X ih =>
    have : NormFunctor.opS ℂ (h ::ₘ X) = MonoidAlgebra.single h 1 + NormFunctor.opS ℂ X := by simp [NormFunctor.opS]
    rw [this, map_add, LinearMap.add_apply, Pi.add_apply, ArithmeticGroupCohomology.transl_single, one_smul, ih, Multiset.map_cons,
      Multiset.sum_cons]
variable (nn : b.W.P.Δ → Ql l) (hact : ∀ (δ : b.W.P.Δ) v, (ρp δ).mulVec (fun i => (eV v i : Ql l)) =
    nn δ • fun i => (eV (V.act (b.W.e δ) v) i : Ql l)) (hone : ∀ δ : b.W.P.Δ, (δ : b.W.LA.G b.LB.m) ∈ b.W.P.K → nn δ = 1)
include hact hone
theorem complexValueAt_mem_of_mem_induced {f : GLa L Rank.r → V.X} (hf : f ∈ inducedSubmodule (levelGroupRep b V.act)) :
    (fun g => complexValueAt b ι V eV ρp g (f g)) ∈ (Level.triv ℂ (prodGL J)).sub (Fin d → ℂ) := by
  refine triv_sub.2 fun k g => ?_
  have h1 : f (g * k) = levelGroupRep b V.act k⁻¹ (f g) := hf k g
  exact (complexValueAt_k b ι V eV ρp nn hact hone g k (f (g * k))).trans
    ((congrArg (fun v => complexValueAt b ι V eV ρp g (levelGroupRep b V.act k v)) h1).trans (congrArg _ (kap_inv' b V k (f g))))
theorem mem_induced_of_complexValueAt_mem {f : GLa L Rank.r → V.X} (hf : (fun g => complexValueAt b ι V eV ρp g (f g)) ∈ (Level.triv ℂ (prodGL J)).sub (Fin d → ℂ)) :
    f ∈ inducedSubmodule (levelGroupRep b V.act) := fun k g => by
  have h1 : complexValueAt b ι V eV ρp g (levelGroupRep b V.act k (f (g * k))) = complexValueAt b ι V eV ρp g (f g) :=
    (complexValueAt_k b ι V eV ρp nn hact hone g k (f (g * k))).symm.trans (triv_sub.1 hf k g)
  exact (kap_inv b V k (f (g * k))).symm.trans (congrArg _ (complexValueAt_inj b ι V eV ρp g h1))
end
end NonPolarizableAndCovers.ComplexVectorFunctions
end
end
section
open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localComponentGL prodGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open NonPolarizableAndCovers.ComplexVectorFunctions
open NonPolarizableAndCovers.X NonPolarizableAndCovers.X.P
open scoped Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.ComplexComparisonOperators
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 0)] {L : Fld} [NumberField L]
  [IsCMField L] {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} (b : UltrafilterLevelFrame l E L J S) (ι : Ql l ≃+* ℂ) (V : ProfiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid)
  {d : ℕ} (eV : V.X ≃+ (Fin d → OE E)) (ρp : b.W.LA.G b.LB.m →* Matrix (Fin d) (Fin d) (Ql l))
  (nn : b.W.P.Δ → Ql l) (hact : ∀ (δ : b.W.P.Δ) v, (ρp δ).mulVec (fun i => (eV v i : Ql l)) =
    nn δ • fun i => (eV (V.act (b.W.e δ) v) i : Ql l)) (hone : ∀ δ : b.W.P.Δ, (δ : b.W.LA.G b.LB.m) ∈ b.W.P.K → nn δ = 1)
  {T : Type} [CommRing T] [Algebra ℂ T] (aU : (Level.triv ℂ (prodGL J)).Act T)
def bMap : (inducedModel b V.act).V →+ ArithmeticGroupCohomology.Fn aU (Fin d → ℂ) where
  toFun x := ⟨fun g => complexValueAt b ι V eV ρp g (x.1 g), complexValueAt_mem_of_mem_induced b ι V eV ρp nn hact hone x.2⟩
  map_zero' := ArithmeticGroupCohomology.Fn.ext fun g => map_zero (complexValueAt b ι V eV ρp g)
  map_add' x y := ArithmeticGroupCohomology.Fn.ext fun g => map_add (complexValueAt b ι V eV ρp g) (x.1 g) (y.1 g)
theorem bMap_val (x : (inducedModel b V.act).V) (g : GLa L Rank.r) :
    (bMap b ι V eV ρp nn hact hone aU x).val g = complexValueAt b ι V eV ρp g (x.1 g) := rfl
theorem bMap_eqv (ρC : Representation ℂ (GLq L Rank.r) (Fin d → ℂ))
    (hglo : ∀ γ v, ρC γ v = ((ρp (b.W.j (rationalToAdelicGL₅ L Rank.r γ))).map ι).mulVec v) (γ : GLq L Rank.r) (x : (inducedModel b V.act).V) :
    bMap b ι V eV ρp nn hact hone aU ((inducedModel b V.act).ρ γ x) = (AutomorphicCohomology.coefficientModule aU ρC (rationalToAdelicGL₅ L Rank.r)).ρ γ (bMap b ι V eV ρp nn hact hone aU x) :=
  ArithmeticGroupCohomology.Fn.ext fun g => by
    show complexValueAt b ι V eV ρp g (x.1 ((rationalToAdelicGL₅ L Rank.r γ)⁻¹ * g)) =
      ρC γ (complexValueAt b ι V eV ρp ((rationalToAdelicGL₅ L Rank.r γ)⁻¹ * g) (x.1 ((rationalToAdelicGL₅ L Rank.r γ)⁻¹ * g)))
    rw [hglo, complexValueAt_apply b ι V eV ρp ((rationalToAdelicGL₅ L Rank.r γ)⁻¹ * g), ← complexValueAt_mul]
    exact congrArg (fun h => complexValueAt b ι V eV ρp h _) (mul_inv_cancel_left _ g).symm
theorem opF_add (Z : Multiset (GLa L Rank.r)) (f f' : GLa L Rank.r → V.X) (g : GLa L Rank.r) :
    opF b V.act Z (f + f') g = opF b V.act Z f g + opF b V.act Z f' g := by
  simp only [opF, Pi.add_apply, map_add, Multiset.sum_map_add]
theorem opF_smul (Z : Multiset (GLa L Rank.r)) (c : PS E 0) (f : GLa L Rank.r → V.X) (g : GLa L Rank.r) :
    opF b V.act Z (c • f) g = c • opF b V.act Z f g := by
  simp only [opF, Pi.smul_apply, map_smul, Multiset.smul_sum, Multiset.map_map]; rfl
theorem opF_mul_left (Z : Multiset (GLa L Rank.r)) (f : GLa L Rank.r → V.X) (x g : GLa L Rank.r) :
    opF b V.act Z (fun y => f (x * y)) g = opF b V.act Z f (x * g) := by
  simp only [opF, mul_assoc]
def opHom (Z : Multiset (GLa L Rank.r)) (hmem : ∀ F ∈ inducedSubmodule (levelGroupRep b V.act), opF b V.act Z F ∈ inducedSubmodule (levelGroupRep b V.act)) :
    inducedModel b V.act ⟶ inducedModel b V.act := _root_.Rep.ofHom
  ⟨{ toFun := fun F => (⟨opF b V.act Z (show inducedSubmodule (levelGroupRep b V.act) from F).1, hmem _ (show inducedSubmodule (levelGroupRep b V.act) from F).2⟩ :
        inducedSubmodule (levelGroupRep b V.act))
     map_add' := fun F F' => Subtype.ext (funext fun g => opF_add b V Z _ _ g)
     map_smul' := fun c F => Subtype.ext (funext fun g => opF_smul b V Z c _ g) },
   fun γ => LinearMap.ext fun F => Subtype.ext (funext fun g =>
     opF_mul_left b V Z (show inducedSubmodule (levelGroupRep b V.act) from F).1 (rationalToAdelicGL₅ L Rank.r γ)⁻¹ g)⟩
include hact hone
theorem opF_mem_inducedSubmodule (t : T) (Z : Multiset (GLa L Rank.r)) (c : Ql l) (hc : c ≠ 0)
    (hZ : ∀ z ∈ Z, ∀ v, (ρp (b.W.j z)).map ι *ᵥ complexCoords b ι V eV v = ι c • complexCoords b ι V eV (actionExtendZero b V.act (b.W.j z) v))
    (hS : aU.op t - NormFunctor.opS ℂ Z ∈ (Level.triv ℂ (prodGL J)).ideal)
    {F : GLa L Rank.r → V.X} (hF : F ∈ inducedSubmodule (levelGroupRep b V.act)) : opF b V.act Z F ∈ inducedSubmodule (levelGroupRep b V.act) := by
  apply mem_induced_of_complexValueAt_mem b ι V eV ρp nn hact hone
  have hB := complexValueAt_mem_of_mem_induced b ι V eV ρp nn hact hone hF
  have hιc : ι c ≠ 0 := (map_ne_zero ι).2 hc
  have h2 : (fun g => complexValueAt b ι V eV ρp g (opF b V.act Z F g)) =
      (ι c)⁻¹ • ArithmeticGroupCohomology.transl (Fin d → ℂ) (aU.op t) (fun g => complexValueAt b ι V eV ρp g (F g)) := by
    funext g
    rw [Pi.smul_apply, Level.Act.congr (Fin d → ℂ) hS hB, transl_sum, sum_complexValueAt b ι V eV ρp Z c hZ, smul_smul,
      inv_mul_cancel₀ hιc, one_smul]
  rw [h2]
  exact Submodule.smul_mem _ _ (Level.transl_mem _ (aU.mem t) hB)
theorem op_main (t : T) (Z : Multiset (GLa L Rank.r)) (c : Ql l) (hc : c ≠ 0)
    (hZ : ∀ z ∈ Z, ∀ v, (ρp (b.W.j z)).map ι *ᵥ complexCoords b ι V eV v = ι c • complexCoords b ι V eV (actionExtendZero b V.act (b.W.j z) v))
    (hS : aU.op t - NormFunctor.opS ℂ Z ∈ (Level.triv ℂ (prodGL J)).ideal) :
    ∃ φ, IsOp b V.act Z φ ∧ ∀ x, algebraMap ℂ T (ι c) • bMap b ι V eV ρp nn hact hone aU (φ.hom x) =
      t • bMap b ι V eV ρp nn hact hone aU x := by
  refine ⟨opHom b V Z fun F hF => opF_mem_inducedSubmodule b ι V eV ρp nn hact hone aU t Z c hc hZ hS hF, fun F => rfl,
    fun x => ArithmeticGroupCohomology.Fn.ext fun g => ?_⟩
  rw [algebraMap_smul]
  show ι c • complexValueAt b ι V eV ρp g (opF b V.act Z x.1 g) =
    ArithmeticGroupCohomology.transl (Fin d → ℂ) (aU.op t) (bMap b ι V eV ρp nn hact hone aU x).val g
  refine Eq.trans ?_ (congrFun (Level.Act.congr (Fin d → ℂ) hS (bMap b ι V eV ρp nn hact hone aU x).2) g).symm
  rw [transl_sum]
  exact (sum_complexValueAt b ι V eV ρp Z c hZ _ g).symm
end
end NonPolarizableAndCovers.ComplexComparisonOperators
end
end
section
open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localComponentGL prodGL localToAdelicGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IxS sphericalHeckeMultiset IsSys)
open NonPolarizableAndCovers.ComplexVectorFunctions NonPolarizableAndCovers.ComplexComparisonOperators
open NonPolarizableAndCovers.X NonPolarizableAndCovers.X.P
open scoped Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.LocalOperatorComparison
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 0)] {L : Fld} [NumberField L]
  [IsCMField L] {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} (b : UltrafilterLevelFrame l E L J S)
theorem cmp_loc_ne {w w' : AdelicSymplecticBasics.Pl L} (h : w' ≠ w) (x : GL (Fin Rank.r) (AdelicSymplecticBasics.Fv L w)) : localComponentGL w' (localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a c => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))
theorem j_ops {n₀ : ℕ → ℕ} (hb : b.Ok n₀) (x : IxS Rank.r S) (z : GLa L Rank.r) (hz : z ∈ sphericalHeckeMultiset Rank.r S x) : b.W.j z = 1 := by
  unfold NormFunctor.sphericalHeckeMultiset NormFunctor.sphX at hz
  split_ifs at hz with h
  · obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hz
    refine (b.W.generalLinearAtP₂.ker _).2 fun w hw => cmp_loc_ne ?_ _
    rintro rfl; exact x.1.2 (hb.gl.gj.ell _ hw)
  · simp at hz
theorem nn_ne {n₀ : ℕ → ℕ} (hb : b.Ok n₀) {ι : Ql l ≃+* ℂ} {lam : b.LB.Emb → Fin b.LB.m → ℤ}
    {wt : (L →+* ℂ) → Fin Rank.r → ℤ} {V : ProfiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid} {d : ℕ} {eV : V.X ≃+ (Fin d → OE E)}
    {ρp : b.W.LA.G b.LB.m →* Matrix (Fin d) (Fin d) (Ql l)} {nn : b.W.P.Δ → Ql l}
    {ρC : Representation ℂ (GLq L Rank.r) (Fin d → ℂ)} (hL : b.Lat ι lam wt V eV ρp nn ρC) (t : b.LB.IwahoriDoubleCoset₃) :
    nn (b.W.P.t t) ≠ 0 := by
  obtain ⟨a, -, ha⟩ := b.W.tor t
  rw [hL.tor t a ha]
  refine Finset.prod_ne_zero_iff.2 fun e _ => Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ ?_
  intro h
  exact hb.gl.loc.hyp.hτ e (by simpa [UltrafilterLevelFrame.pi] using h)
theorem exists_rep_of_mem_lifted {XU : b.LB.IwahoriDoubleCoset₃ → Multiset (GLa L Rank.r)} (hXU : b.LiftsDoubleCosetReps XU) (t : b.LB.IwahoriDoubleCoset₃) (z : GLa L Rank.r) (hz : z ∈ XU t) :
    ∃ δ : b.W.P.Δ, δ ∈ b.W.P.rep t ∧ (δ : b.W.LA.G b.LB.m) = b.W.j z := by
  have hm := Multiset.mem_map_of_mem b.W.j hz
  rw [(hXU t).1] at hm
  simp only [Multiset.map_id'] at hm
  obtain ⟨δ, hδ, h⟩ := Multiset.mem_bind.1 hm
  exact ⟨δ, hδ, (Multiset.mem_singleton.1 h).symm⟩
theorem mulVec_complexCoords_actionExtendZero (ι : Ql l ≃+* ℂ) (V : ProfiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid) {d : ℕ} (eV : V.X ≃+ (Fin d → OE E))
    (ρp : b.W.LA.G b.LB.m →* Matrix (Fin d) (Fin d) (Ql l)) (nn : b.W.P.Δ → Ql l)
    (hact : ∀ (δ : b.W.P.Δ) v, (ρp δ).mulVec (fun i => (eV v i : Ql l)) = nn δ • fun i => (eV (V.act (b.W.e δ) v) i : Ql l))
    (δ : b.W.P.Δ) (z : GLa L Rank.r) (he : (δ : b.W.LA.G b.LB.m) = b.W.j z) (c : Ql l) (hc : nn δ = c) (v : V.X) :
    (ρp (b.W.j z)).map ι *ᵥ complexCoords b ι V eV v = ι c • complexCoords b ι V eV (actionExtendZero b V.act (b.W.j z) v) := by
  have h1 := mulVec_complexCoords b ι V eV ρp nn hact δ v
  rw [hc, ← actionExtendZero_of_coe_eq b V.act δ _ he, he] at h1
  exact h1
end
end NonPolarizableAndCovers.LocalOperatorComparison
theorem NonPolarizableAndCovers.X.P.opC_holds : NonPolarizableAndCovers.X.P.OpC := by
  intro _ l _ E _ _ L _ _ J S b ι n₀ hb lam wt V d eV ρp nn ρC XU aU hL hXU hS
  refine ⟨NonPolarizableAndCovers.LocalOperatorComparison.nn_ne b hb hL, bMap b ι V eV ρp nn hL.act hL.one aU, fun x g => rfl,
    bMap_eqv b ι V eV ρp nn hL.act hL.one aU ρC hL.glo, fun i => ?_⟩
  rcases i with x | t
  · have hZ : ∀ z ∈ sphericalHeckeMultiset Rank.r S x, ∀ v, (ρp (b.W.j z)).map ι *ᵥ complexCoords b ι V eV v =
        ι 1 • complexCoords b ι V eV (actionExtendZero b V.act (b.W.j z) v) := fun z hz v => by
      rw [NonPolarizableAndCovers.LocalOperatorComparison.j_ops b hb x z hz, map_oneι, Matrix.one_mulVec, actionExtendZero_map_one, Module.End.one_apply, ι.map_one, one_smul]
    have t1 := op_main b ι V eV ρp nn hL.act hL.one aU
    have t2 := hS (Sum.inl x)
    have t3 := t1 (X (Sum.inl x)) (sphericalHeckeMultiset Rank.r S x) 1 one_ne_zero hZ
    have t4 : aU.op (X (Sum.inl x)) - NormFunctor.opS ℂ (sphericalHeckeMultiset Rank.r S x) ∈ (Level.triv ℂ (prodGL J)).ideal := t2
    have t5 := t3 t4
    obtain ⟨φ, h1, h2⟩ := t5
    refine ⟨φ, h1, fun y => ?_⟩
    have hc : (C (Sum.elim (fun _ => (1 : ℂ)) (fun t => ι (nn (b.W.P.t t))) (Sum.inl x)) :
        MvPolynomial (IxS Rank.r S ⊕ b.LB.IwahoriDoubleCoset₃) ℂ) = algebraMap ℂ _ (ι 1) := by rw [ι.map_one]; rfl
    exact (congrArg (· • bMap b ι V eV ρp nn hL.act hL.one aU (φ.hom y)) hc).trans (h2 y)
  · have hZ : ∀ z ∈ XU t, ∀ v, (ρp (b.W.j z)).map ι *ᵥ complexCoords b ι V eV v =
        ι (nn (b.W.P.t t)) • complexCoords b ι V eV (actionExtendZero b V.act (b.W.j z) v) := fun z hz v => by
      obtain ⟨δ, hδ, he⟩ := NonPolarizableAndCovers.LocalOperatorComparison.exists_rep_of_mem_lifted b hXU t z hz
      exact NonPolarizableAndCovers.LocalOperatorComparison.mulVec_complexCoords_actionExtendZero b ι V eV ρp nn hL.act δ z he _ (hL.rep t δ hδ) v
    have t1 := op_main b ι V eV ρp nn hL.act hL.one aU
    have t2 := hS (Sum.inr t)
    have t3 := t1 (X (Sum.inr t)) (XU t) (nn (b.W.P.t t)) (NonPolarizableAndCovers.LocalOperatorComparison.nn_ne b hb hL t) hZ
    have t4 : aU.op (X (Sum.inr t)) - NormFunctor.opS ℂ (XU t) ∈ (Level.triv ℂ (prodGL J)).ideal := t2
    have t5 := t3 t4
    obtain ⟨φ, h1, h2⟩ := t5
    exact ⟨φ, h1, fun y => h2 y⟩
end
end
section
open CategoryTheory
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.X.P
namespace InducedReductionSequence
theorem shortExact_of_injective_of_surjective {T Γ : Type} [CommRing T] [Group Γ] (X : ShortComplex (Rep T Γ)) (hf : Function.Injective X.f.hom)
    (hex : ∀ y, X.g.hom y = 0 → ∃ x, X.f.hom x = y) (hg : Function.Surjective X.g.hom) : X.ShortExact where
  exact := by
    rw [← ShortComplex.exact_map_iff_of_faithful X (forget₂ (Rep T Γ) (ModuleCat T)), ShortComplex.moduleCat_exact_iff]
    exact hex
  mono_f := (Rep.mono_iff_injective _).2 hf
  epi_g := (Rep.epi_iff_surjective _).2 hg
variable {Λ Γ G N N' : Type} [CommRing Λ] [Group Γ] [Group G] [AddCommGroup N] [Module Λ N] [AddCommGroup N']
  [Module Λ N'] (ι : Γ →* G) (K : Subgroup G) (κ : Representation Λ K N) (κ' : Representation Λ K N')
  (u : N →ₗ[Λ] N') (hu : ∀ k v, u (κ k v) = κ' k (u v)) (p : Λ)
def inducedReductionComplex (hker : ∀ v, u v = 0 ↔ ∃ w, v = p • w) : ShortComplex (Rep Λ Γ) :=
  ShortComplex.mk (p • 𝟙 (inducedRep ι κ)) (inducedRepMap ι κ κ' u hu) (by
    apply Rep.hom_ext
    ext F
    refine Subtype.ext (funext fun g => ?_)
    show u (p • F.1 g) = 0
    exact (hker _).2 ⟨_, rfl⟩)
def cosRep (g : G) : G := (QuotientGroup.mk g : G ⧸ K).out
theorem cosRep_mem (g : G) : (cosRep K g)⁻¹ * g ∈ K := QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
theorem cosRep_mul (g : G) (k : K) : cosRep K (g * k) = cosRep K g :=
  congrArg (fun q : G ⧸ K => q.out) (QuotientGroup.mk_mul_of_mem g k.2)
theorem inducedReductionComplex_exact (hs : Function.Surjective u) (hker : ∀ v, u v = 0 ↔ ∃ w, v = p • w) (hp : ∀ v : N, p • v = 0 → v = 0) :
    (inducedReductionComplex ι K κ κ' u hu p hker).ShortExact := by
  refine shortExact_of_injective_of_surjective _ (fun F F' h => Subtype.ext (funext fun g => ?_)) (fun F hF => ?_) (fun G' => ?_)
  · have h1 : p • F.1 g = p • F'.1 g := congrArg (fun H : inducedSubmodule κ => H.1 g) h
    rw [← sub_eq_zero]
    exact hp _ (by rw [smul_sub, h1, sub_self])
  · have hm : ∀ g, ∃ w : N, F.1 g = p • w := fun g =>
      (hker _).1 (congrArg (fun H : inducedSubmodule κ' => H.1 g) hF)
    choose w hw using hm
    refine ⟨⟨w, (fun k g => ?_ : ∀ (k : K) g, w (g * k) = κ k⁻¹ (w g))⟩, Subtype.ext (funext fun g => (hw g).symm)⟩
    rw [← sub_eq_zero]
    refine hp _ ?_
    rw [smul_sub, ← map_smul, ← hw, ← hw, sub_eq_zero]
    exact F.2 k g
  · let s := Function.surjInv hs
    let t : G → K := fun g => ⟨(cosRep K g)⁻¹ * g, cosRep_mem K g⟩
    have ht : ∀ g (k : K), t (g * k) = t g * k := fun g k => Subtype.ext (by
      show (cosRep K (g * k))⁻¹ * (g * k) = (cosRep K g)⁻¹ * g * k
      rw [cosRep_mul, mul_assoc])
    refine ⟨⟨fun g => κ (t g)⁻¹ (s (G'.1 (cosRep K g))), (fun k g => ?_ : ∀ (k : K) g,
      κ (t (g * k))⁻¹ (s (G'.1 (cosRep K (g * k)))) = κ k⁻¹ (κ (t g)⁻¹ (s (G'.1 (cosRep K g)))))⟩,
      Subtype.ext (funext fun g => ?_)⟩
    · rw [ht, cosRep_mul, mul_inv_rev, map_mul, Module.End.mul_apply]
    · show u (κ (t g)⁻¹ (s (G'.1 (cosRep K g)))) = G'.1 g
      rw [hu, Function.surjInv_eq hs, ← G'.2 (t g) (cosRep K g)]
      exact congrArg G'.1 (mul_inv_cancel_left (cosRep K g) g)
theorem red_thm : Red := by
  intro Λ Γ G N N' _ _ _ _ _ _ _ ι K κ κ' u hu p j hs hker hp y hy
  have ex := groupCohomology.mapShortComplex₂_exact (inducedReductionComplex_exact ι K κ κ' u hu p hs hker hp) j
  rw [ShortComplex.moduleCat_exact_iff] at ex
  obtain ⟨z, hz⟩ := ex y hy
  refine ⟨z, hz.symm.trans ?_⟩
  exact AutomorphicCohomology.FunctionModuleMaps.mapSmul (inducedRep ι κ) (p • 𝟙 (inducedRep ι κ)) p (fun v => rfl) j z
end InducedReductionSequence
end NonPolarizableAndCovers.X.P
end
end
section
open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.X.P
namespace ConstantCoeffEquivFractionField
variable {l : ℕ} [Fact l.Prime] {E : Cf l}
def ccEqv : PS E 0 ≃+* OE E :=
  { (MvPowerSeries.constantCoeff : PS E 0 →+* OE E) with
    invFun := fun a => MvPowerSeries.C a
    left_inv := fun f => by
      ext n
      have hn : n = 0 := Subsingleton.elim _ _
      subst hn
      simp
    right_inv := fun a => by simp }
theorem ccEqv_apply (f : PS E 0) : ccEqv f = MvPowerSeries.constantCoeff f := rfl
theorem ccEqv_C (a : OE E) : ccEqv (MvPowerSeries.C a : PS E 0) = a := by simp [ccEqv_apply]
theorem irr_C [IsDiscreteValuationRing (OE E)] {ϖ : OE E} (h : Irreducible ϖ) : Irreducible (MvPowerSeries.C ϖ : PS E 0) := by
  rw [← MulEquiv.irreducible_iff (ccEqv (E := E)).toMulEquiv]
  simpa [ccEqv_C] using h
theorem exists_isDiscreteValuationRing_powerSeries_zero [IsDiscreteValuationRing (OE E)] : ∃ _ : IsDomain (PS E 0), IsDiscreteValuationRing (PS E 0) := by
  have hd : IsDomain (PS E 0) := Function.Injective.isDomain (ccEqv (E := E)).toRingHom (ccEqv (E := E)).injective
  refine ⟨hd, IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ?_⟩
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible (OE E)
  refine ⟨ccEqv.symm p, (MulEquiv.irreducible_iff (ccEqv (E := E)).toMulEquiv).1 (by simpa using hp), fun {x} hx => ?_⟩
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible (x := ccEqv x) (by simpa using hx) hp
  refine ⟨n, ?_⟩
  have := hn.symm.map (ccEqv (E := E)).symm.toMulEquiv
  simpa using this
theorem smodEq_pow_smul_top_iff {R : Type} [CommRing R] (I : Ideal R) (n : ℕ) (x y : R) :
    x ≡ y [SMOD (I ^ n • ⊤ : Submodule R R)] ↔ x - y ∈ I ^ n := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
variable [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 0)] {ϖ : OE E}
theorem mem_pow (h : Irreducible ϖ) (n : ℕ) (x : PS E 0) :
    x ∈ maximalIdeal (PS E 0) ^ n ↔ ccEqv x ∈ maximalIdeal (OE E) ^ n := by
  obtain ⟨hd, hv⟩ := exists_isDiscreteValuationRing_powerSeries_zero (E := E)
  rw [(irr_C h).maximalIdeal_eq, h.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, Ideal.mem_span_singleton, ← map_dvd_iff (ccEqv (E := E)), map_pow, ccEqv_C]
theorem finRes (hf : Finite (ResidueField (OE E))) : Finite (ResidueField (PS E 0)) :=
  Finite.of_equiv _ (ResidueField.mapEquiv (ccEqv (E := E))).symm.toEquiv
theorem adic (h : Irreducible ϖ) (hc : IsAdicComplete (maximalIdeal (OE E)) (OE E)) :
    IsAdicComplete (maximalIdeal (PS E 0)) (PS E 0) := by
  have hH := hc.toIsHausdorff
  have hP := hc.toIsPrecomplete
  have h1 : IsHausdorff (maximalIdeal (PS E 0)) (PS E 0) := ⟨fun x hx => ccEqv.injective (by
    rw [map_zero]
    refine hH.haus' (ccEqv x) fun n => ?_
    rw [smodEq_pow_smul_top_iff, sub_zero, ← mem_pow h]
    simpa using (smodEq_pow_smul_top_iff _ n x 0).1 (hx n))⟩
  have h2 : IsPrecomplete (maximalIdeal (PS E 0)) (PS E 0) := ⟨fun f hf => by
    obtain ⟨L', hL⟩ := hP.prec' (fun n => ccEqv (f n)) fun {m n} hmn => by
      rw [smodEq_pow_smul_top_iff, ← map_sub, ← mem_pow h, ← smodEq_pow_smul_top_iff]; exact hf hmn
    refine ⟨ccEqv.symm L', fun n => ?_⟩
    rw [smodEq_pow_smul_top_iff, mem_pow h, map_sub, RingEquiv.apply_symm_apply, ← smodEq_pow_smul_top_iff]
    exact hL n⟩
  exact {}
theorem norm_lt (h : Irreducible ϖ) : ‖(ϖ : Ql l)‖ < 1 := not_not.1 (mt LocalLiftingRing.unit_iff.2 h.not_isUnit)
theorem conv (h : Irreducible ϖ) (x : PS E 0) (c : ℕ → PS E 0) (F : Filter ℕ)
    (hx : ∀ r, ∀ᶠ n in F, x - c n ∈ maximalIdeal (PS E 0) ^ r) :
    Tendsto (fun n => ((MvPowerSeries.constantCoeff (c n) : OE E) : Ql l)) F
      (nhds ((MvPowerSeries.constantCoeff x : OE E) : Ql l)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε (norm_lt h)
  filter_upwards [hx r] with n hn
  rw [mem_pow h, h.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, map_sub] at hn
  have hle := LocalLiftingRing.norm_of_dvd hn
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt ?_ hr
  simpa [ccEqv_apply] using hle
theorem frac [IsFractionRing (OE E) E] (x : Ql l) (hx : x ∈ E) :
    ∃ a a' : OE E, a' ≠ 0 ∧ x * (a' : Ql l) = a := by
  obtain ⟨⟨a, a'⟩, ha⟩ := IsLocalization.surj (nonZeroDivisors (OE E)) (⟨x, hx⟩ : E)
  exact ⟨a, a', nonZeroDivisors.coe_ne_zero a', congrArg Subtype.val ha⟩
end ConstantCoeffEquivFractionField
end NonPolarizableAndCovers.X.P
end
end
section
noncomputable section
namespace NonPolarizableAndCovers.X.P
theorem red_holds : Red := InducedReductionSequence.red_thm
theorem constantsRingProperties_holds : ConstantsRingProperties := by
  intro _ l _ E _ _ L _ _ J S b ι n₀ hb
  have ok := hb.gl.coefficientConditions
  have := ok.frac
  exact ⟨ConstantCoeffEquivFractionField.ccEqv.bijective, ConstantCoeffEquivFractionField.exists_isDiscreteValuationRing_powerSeries_zero, ConstantCoeffEquivFractionField.irr_C ok.irr, ConstantCoeffEquivFractionField.finRes ok.fin, ConstantCoeffEquivFractionField.adic ok.irr ok.cpl,
    ConstantCoeffEquivFractionField.frac, ConstantCoeffEquivFractionField.conv ok.irr⟩
end NonPolarizableAndCovers.X.P
end
end
section

open IsLocalRing

noncomputable section
namespace NonPolarizableAndCovers.X.P

theorem characterOfCompatibleEigenclasses_holds : CharacterOfCompatibleEigenclasses := by
  intro A Δ Tp _ _ _ _ U 𝔇 V j e v hres hfg hcpl hC hE hT
  have hfin : ∀ r, Finite (A ⧸ maximalIdeal A ^ r) := fun r => by
    have : Finite (A ⧸ maximalIdeal A) := hres
    exact Ideal.finite_quotient_pow hfg r
  exact NonPolarizableAndCovers.EigenPointInSupport.ptMain 𝔇 V j e v hC hE hT hfin

theorem limitPointInSupport_holds : LimitPointInSupport := by
  intro A Δ Tp F _ _ _ _ _ _ U 𝔇 p 𝒦 V j χ hres hcpl hV hA hp hχ
  refine ⟨NonPolarizableAndCovers.LimitAnnihilatorBound.characterOnActingRing 𝔇 p χ hp, NonPolarizableAndCovers.LimitAnnihilatorBound.zL_algebraMap 𝔇 p χ hp, ?_⟩
  intro hP
  refine ⟨j, ?_⟩
  have := NonPolarizableAndCovers.LimitAnnihilatorBound.fin_K 𝔇 p 𝒦 V j hres hcpl hV hA
  intro h0
  have h1 : (⟨RingHom.ker (NonPolarizableAndCovers.LimitAnnihilatorBound.characterOnActingRing 𝔇 p χ hp), hP⟩ : PrimeSpectrum (𝔇.Tr p)) ∈
      Module.support (𝔇.Tr p) (𝒦.K j V) :=
    Module.mem_support_iff_of_finite.2 (NonPolarizableAndCovers.LimitAnnihilatorBound.ann_le 𝔇 p 𝒦 V j χ hres hcpl hV hA hp hχ)
  exact Module.notMem_support_iff'.2 (fun v => (ChangeOfWeight.PlainFunctorLocalLength.lengthAtPrime_eq_zero_iff _ _).1 h0 v) h1

end NonPolarizableAndCovers.X.P
end
end
section
open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation MvPolynomial CategoryTheory
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localComponentGL prodGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel IxS sphericalHeckeMultiset IsSys)
open NonPolarizableAndCovers.X NonPolarizableAndCovers.X.P
open scoped Classical Matrix
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace EvaluationCompatibility
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 0)] {L : Fld} [NumberField L]
  [IsCMField L] {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} (b : UltrafilterLevelFrame l E L J S)
def IsFunctionModel (n : ℕ) (ev : ∀ a : FiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid, (levelInducedModule b n a).V →+ (GLa L Rank.r → a.X)) : Prop := ∀ a, IsAnnihilatedAtLevel b n a →
    Function.Injective (ev a) ∧ (∀ f, f ∈ Set.range (ev a) ↔ f ∈ inducedSubmodule (levelGroupRep b a.act)) ∧
    (∀ γ x g, ev a ((levelInducedModule b n a).ρ γ x) g = ev a x ((rationalToAdelicGL₅ L Rank.r γ)⁻¹ * g)) ∧
    (∀ c x, ev a ((C (b.W.Pk.𝒟.s n c) : MvPolynomial b.LB.IwahoriDoubleCoset₃ _) • x) = c • ev a x) ∧
    (∀ i x, ev a ((C (b.𝒬.tW (maximalIdeal (PS E 0)) n (X i)) : MvPolynomial b.LB.IwahoriDoubleCoset₃ (b.𝒬.WeylInvariantLevelRing (maximalIdeal (PS E 0)) n)) • x) = opF b a.act (sphericalHeckeMultiset Rank.r S (b.dn n i)) (ev a x)) ∧
    (∀ XU, b.LiftsDoubleCosetReps XU → ∀ t x, ev a ((X t : MvPolynomial b.LB.IwahoriDoubleCoset₃ (b.𝒬.WeylInvariantLevelRing (maximalIdeal (PS E 0)) n)) • x) = opF b a.act (XU t) (ev a x)) ∧
    ∀ a' (f : FiniteCoefficientModule.Hom a a'), IsAnnihilatedAtLevel b n a' → ∀ x g, ev a' ((Classicality.indMap b.W.P (b.W.Pk.𝒟.F n) (M := Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a)
      (M' := Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a') ⟨f.1, fun δ w => f.2 _ w⟩).hom x) g = f.1 (ev a x g)
def toM {n : ℕ} {a : FiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid} (e : (levelInducedModule b n a).V →+ (GLa L Rank.r → a.X))
    (h : ∀ f, f ∈ Set.range e ↔ f ∈ inducedSubmodule (levelGroupRep b a.act)) : (levelInducedModule b n a).V →+ (inducedModel b a.act).V where
  toFun x := (⟨e x, (h _).1 ⟨x, rfl⟩⟩ : inducedSubmodule (levelGroupRep b a.act))
  map_zero' := Subtype.ext (map_zero e)
  map_add' x y := Subtype.ext (map_add e x y)
variable {b}
theorem inducedToFun_inj (a : FiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid) : Function.Injective (inducedToFun (rationalToAdelicGL₅ L Rank.r) (levelGroupRep b a.act)) :=
  Subtype.val_injective
theorem inducedToFun_toM {n : ℕ} {a : FiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid} (e : (levelInducedModule b n a).V →+ (GLa L Rank.r → a.X))
    (h : ∀ f, f ∈ Set.range e ↔ f ∈ inducedSubmodule (levelGroupRep b a.act)) (x) : inducedToFun (rationalToAdelicGL₅ L Rank.r) (levelGroupRep b a.act) (toM b e h x) = e x := rfl
theorem toM_bijective₂ {n : ℕ} {a : FiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid} (e : (levelInducedModule b n a).V →+ (GLa L Rank.r → a.X))
    (h : ∀ f, f ∈ Set.range e ↔ f ∈ inducedSubmodule (levelGroupRep b a.act)) (hi : Function.Injective e) : Function.Bijective (toM b e h) := by
  refine ⟨fun x y hxy => hi ?_, fun f => ?_⟩
  · exact (inducedToFun_toM e h x).symm.trans ((congrArg (inducedToFun (rationalToAdelicGL₅ L Rank.r) (levelGroupRep b a.act)) hxy).trans (inducedToFun_toM e h y))
  · obtain ⟨x, hx⟩ := (h (inducedToFun (rationalToAdelicGL₅ L Rank.r) (levelGroupRep b a.act) f)).2 f.2
    exact ⟨x, inducedToFun_inj a ((inducedToFun_toM e h x).trans hx)⟩
def eqv {n : ℕ} {ev : ∀ a : FiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid, (levelInducedModule b n a).V →+ (GLa L Rank.r → a.X)} (hev : IsFunctionModel b n ev)
    (a : FiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid) (hK : IsAnnihilatedAtLevel b n a) : (levelInducedModule b n a).V ≃+ (inducedModel b a.act).V :=
  AddEquiv.ofBijective (toM b (ev a) (hev a hK).2.1) (toM_bijective₂ _ _ (hev a hK).1)
variable {n : ℕ} {ev : ∀ a : FiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid, (levelInducedModule b n a).V →+ (GLa L Rank.r → a.X)} (hev : IsFunctionModel b n ev)
theorem eqv_val (a : FiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid) (hK : IsAnnihilatedAtLevel b n a) (x) :
    inducedToFun (rationalToAdelicGL₅ L Rank.r) (levelGroupRep b a.act) (eqv hev a hK x) = ev a x := rfl
theorem eqv_rho (a : FiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid) (hK : IsAnnihilatedAtLevel b n a) (γ) (x) :
    eqv hev a hK ((levelInducedModule b n a).ρ γ x) = (inducedModel b a.act).ρ γ (eqv hev a hK x) :=
  inducedToFun_inj a (funext fun g => (hev a hK).2.2.1 γ x g)
theorem symm_rho (a : FiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid) (hK : IsAnnihilatedAtLevel b n a) (γ) (y) :
    (eqv hev a hK).symm ((inducedModel b a.act).ρ γ y) = (levelInducedModule b n a).ρ γ ((eqv hev a hK).symm y) := by
  refine (eqv hev a hK).injective (((eqv hev a hK).apply_symm_apply _).trans ?_)
  exact ((congrArg _ ((eqv hev a hK).apply_symm_apply y)).symm.trans (eqv_rho hev a hK γ _).symm)
theorem symm_smul (a : FiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid) (hK : IsAnnihilatedAtLevel b n a) (c : PS E 0) (y) :
    (eqv hev a hK).symm (c • y) = (C (b.W.Pk.𝒟.s n c) : MvPolynomial b.LB.IwahoriDoubleCoset₃ _) • (eqv hev a hK).symm y := by
  refine (eqv hev a hK).injective (((eqv hev a hK).apply_symm_apply _).trans (inducedToFun_inj a ?_))
  refine Eq.trans ?_ (eqv_val hev a hK _).symm
  refine Eq.trans ?_ ((hev a hK).2.2.2.1 c _).symm
  exact (congrArg (c • ·) ((eqv_val hev a hK _).symm.trans (congrArg _ ((eqv hev a hK).apply_symm_apply y)))).symm
end
end EvaluationCompatibility
end NonPolarizableAndCovers
end
end
