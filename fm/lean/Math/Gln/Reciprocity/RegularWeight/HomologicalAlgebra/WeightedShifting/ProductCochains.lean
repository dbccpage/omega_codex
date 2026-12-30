import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.CocyclesAsFunctions
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.HeckeActionStatements
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.MultilinearCocycle
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.CoboundaryAntisymmetrisation
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.LatticeMonomialCochains
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.AlternatingMaps
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace CoefficientMapCochains
section maps
variable {T Γ : Type} [CommRing T] [Group Γ]

theorem d_map {A B : Rep.{0} T Γ} (u : A.V →ₗ[T] B.V) (hu : ∀ γ v, u (A.ρ γ v) = B.ρ γ (u v)) (n : ℕ)
    (c : (Fin n → Γ) → A.V) :
    (inhomogeneousCochains.d B n).hom (fun γ => u (c γ)) = fun γ => u ((inhomogeneousCochains.d A n).hom c γ) := by
  funext g
  rw [ArithmeticGroupCohomology.CocyclesAsFunctions.d_int, ArithmeticGroupCohomology.CocyclesAsFunctions.d_int]
  simp [map_add, map_sum, map_zsmul, hu]

theorem isCoc_map_equivariant₂ {A B : Rep.{0} T Γ} (u : A.V →ₗ[T] B.V) (hu : ∀ γ v, u (A.ρ γ v) = B.ρ γ (u v)) (n : ℕ)
    {c : (Fin n → Γ) → A.V} (h : ArithmeticGroupCohomology.IsCoc A n c) : ArithmeticGroupCohomology.IsCoc B n (fun γ => u (c γ)) := by
  show (inhomogeneousCochains.d B n).hom _ = 0
  rw [d_map u hu, show (inhomogeneousCochains.d A n).hom c = 0 from h]
  funext γ
  exact map_zero u

theorem cob_map {A B : Rep.{0} T Γ} (u : A.V →ₗ[T] B.V) (hu : ∀ γ v, u (A.ρ γ v) = B.ρ γ (u v)) (n : ℕ)
    {c : (Fin n → Γ) → A.V} (h : ArithmeticGroupCohomology.IsCob A n c) : ArithmeticGroupCohomology.IsCob B n (fun γ => u (c γ)) := by
  cases n with
  | zero =>
    have h0 : c = 0 := h
    subst h0
    funext γ
    exact map_zero u
  | succ n =>
    obtain ⟨b, rfl⟩ := h
    exact ⟨fun γ => u (b γ), d_map u hu n b⟩

end maps
section fn
variable {S T 𝒢 Γ : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] {L : ArithmeticGroupCohomology.Level S 𝒢}
  (a : L.Act T)

theorem transl_lin {N N' : Type} [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S N'] (u : N →ₗ[S] N')
    (t : MonoidAlgebra S 𝒢) (f : 𝒢 → N) (g : 𝒢) :
    ArithmeticGroupCohomology.transl N' t (fun y => u (f y)) g = u (ArithmeticGroupCohomology.transl N t f g) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c => simp [ArithmeticGroupCohomology.transl_single]

def inducedCoeffMap₂ {N N' : Type} [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S N'] (u : N →ₗ[S] N') :
    ArithmeticGroupCohomology.Fn a N →ₗ[T] ArithmeticGroupCohomology.Fn a N' where
  toFun f := ⟨fun g => u (f.val g), fun k g => by
    show u (f.val _) = _ • u (f.val _)
    rw [← map_smul]; exact congrArg u (f.2 k g)⟩
  map_add' f f' := ArithmeticGroupCohomology.Fn.ext fun g => map_add u _ _
  map_smul' t f := ArithmeticGroupCohomology.Fn.ext fun g => by
    show u (ArithmeticGroupCohomology.transl N _ f.val g) = ArithmeticGroupCohomology.transl N' _ (fun y => u (f.val y)) g
    rw [transl_lin]; rfl

theorem inducedCoeffMap_val₂ {N N' : Type} [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S N'] (u : N →ₗ[S] N')
    (f : ArithmeticGroupCohomology.Fn a N) (g : 𝒢) : (inducedCoeffMap₂ a u f).val g = u (f.val g) := rfl

theorem inducedCoeffMap_equivariant {N N' : Type} [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S N'] (u : N →ₗ[S] N')
    (ι : Γ →* 𝒢) (γ : Γ) (f : ArithmeticGroupCohomology.Fn a N) :
    inducedCoeffMap₂ a u ((AutomorphicCohomology.coefficientModule a (1 : Representation S Γ N) ι).ρ γ f) =
      (AutomorphicCohomology.coefficientModule a (1 : Representation S Γ N') ι).ρ γ (inducedCoeffMap₂ a u f) :=
  ArithmeticGroupCohomology.Fn.ext fun _ => rfl

def pack {N X : Type} [AddCommGroup N] [Module S N] (c : X → ArithmeticGroupCohomology.Fn a N) : ArithmeticGroupCohomology.Fn a (X → N) :=
  ⟨fun g x => (c x).val g, fun k g => by
    show (fun x => (c x).val (g * k)) = (L.χ k).val • (fun x => (c x).val g)
    funext x; exact (c x).2 k g⟩

end fn
end CoefficientMapCochains
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace ProductCoefficientAnnihilation
open CoefficientMapCochains
variable {S T 𝒢 Γ : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] {L : ArithmeticGroupCohomology.Level S 𝒢}
  (a : L.Act T) (ι : Γ →* 𝒢)

abbrev ev {N X : Type} [AddCommGroup N] [Module S N] (x : X) : ArithmeticGroupCohomology.Fn a (X → N) →ₗ[T] ArithmeticGroupCohomology.Fn a N :=
  inducedCoeffMap₂ a (LinearMap.proj (R := S) (φ := fun _ : X => N) x)

theorem cob_pi {N X : Type} [AddCommGroup N] [Module S N] (j : ℕ) (Z : (Fin j → Γ) → ArithmeticGroupCohomology.Fn a (X → N))
    (h : ∀ x, ArithmeticGroupCohomology.IsCob (AutomorphicCohomology.coefficientModule a (1 : Representation S Γ N) ι) j (fun γ => ev a x (Z γ))) :
    ArithmeticGroupCohomology.IsCob (AutomorphicCohomology.coefficientModule a (1 : Representation S Γ (X → N)) ι) j Z := by
  cases j with
  | zero =>
    show Z = 0
    funext γ
    refine ArithmeticGroupCohomology.Fn.ext fun g => ?_
    funext x
    exact congrArg (fun F : (Fin 0 → Γ) → ArithmeticGroupCohomology.Fn a N => (F γ).val g) (h x)
  | succ n =>
    choose G hG using h
    refine ⟨fun γ => pack a (fun x => G x γ), ?_⟩
    funext γ
    refine ArithmeticGroupCohomology.Fn.ext fun g => ?_
    funext x
    have e1 := d_map (A := AutomorphicCohomology.coefficientModule a (1 : Representation S Γ (X → N)) ι)
      (B := AutomorphicCohomology.coefficientModule a (1 : Representation S Γ N) ι) (ev a x) (inducedCoeffMap_equivariant a _ ι) n (fun γ => pack a (fun x => G x γ))
    have e2 : (fun γ => ev a x (pack a (fun x => G x γ))) = G x := rfl
    rw [e2, hG x] at e1
    exact congrArg (fun F : (Fin (n + 1) → Γ) → ArithmeticGroupCohomology.Fn a N => (F γ).val g) e1.symm

theorem kill {N : Type} [AddCommGroup N] [Module S N] (I : Ideal T) (j : ℕ)
    (hK : ∀ t ∈ I, ∀ y : AutomorphicCohomology.coefficientCohomology a (1 : Representation S Γ N) ι j, t • y = 0)
    {X N' : Type} [AddCommGroup N'] [Module S N'] (s : N' →ₗ[S] (X → N)) (r : (X → N) →ₗ[S] N')
    (hrs : ∀ x, r (s x) = x) : ∀ t ∈ I, ∀ y : AutomorphicCohomology.coefficientCohomology a (1 : Representation S Γ N') ι j, t • y = 0 := by
  intro t ht y
  refine groupCohomology_induction_on (C := fun y => t • y = 0) y fun z => ?_
  have hc : ArithmeticGroupCohomology.IsCoc (AutomorphicCohomology.coefficientModule a (1 : Representation S Γ N') ι) j
      (iCocycles (AutomorphicCohomology.coefficientModule a (1 : Representation S Γ N') ι) j z) := ArithmeticGroupCohomology.CocyclesAsFunctions.d_hom_iCocycles_eq_zero _ j z
  have hZ := isCoc_map_equivariant₂ (A := AutomorphicCohomology.coefficientModule a (1 : Representation S Γ N') ι)
    (B := AutomorphicCohomology.coefficientModule a (1 : Representation S Γ (X → N)) ι) (inducedCoeffMap₂ a s) (inducedCoeffMap_equivariant a s ι) j hc
  have hx : ∀ x, ArithmeticGroupCohomology.IsCob (AutomorphicCohomology.coefficientModule a (1 : Representation S Γ N) ι) j
      (fun γ => ev a x (t • inducedCoeffMap₂ a s (iCocycles (AutomorphicCohomology.coefficientModule a (1 : Representation S Γ N') ι) j z γ))) := by
    intro x
    have hcx := isCoc_map_equivariant₂ (B := AutomorphicCohomology.coefficientModule a (1 : Representation S Γ N) ι) (ev a x) (inducedCoeffMap_equivariant a _ ι) j hZ
    have h1 : π (AutomorphicCohomology.coefficientModule a (1 : Representation S Γ N) ι) j (t • cocyclesMk _ hcx) = 0 := by
      rw [map_smul]; exact hK t ht _
    have h2 := ArithmeticGroupCohomology.CocyclesAsFunctions.cob_of_pi _ j _ h1
    rw [map_smul, iCocycles_mk _ hcx] at h2
    convert h2 using 1
    funext γ
    exact map_smul (ev a x) t _
  have hP := cob_pi a ι j _ hx
  have hR := cob_map (A := AutomorphicCohomology.coefficientModule a (1 : Representation S Γ (X → N)) ι)
    (B := AutomorphicCohomology.coefficientModule a (1 : Representation S Γ N') ι) (inducedCoeffMap₂ a r) (inducedCoeffMap_equivariant a r ι) j hP
  have e : (fun γ => inducedCoeffMap₂ a r (t • inducedCoeffMap₂ a s (iCocycles (AutomorphicCohomology.coefficientModule a (1 : Representation S Γ N') ι) j z γ))) =
      iCocycles (AutomorphicCohomology.coefficientModule a (1 : Representation S Γ N') ι) j (t • z) := by
    rw [map_smul]
    funext γ
    rw [map_smul]
    exact congrArg (t • ·) (ArithmeticGroupCohomology.Fn.ext fun g => hrs _)
  rw [← map_smul]
  exact ArithmeticGroupCohomology.CocyclesAsFunctions.pi_of_cob _ j _ (e ▸ hR)

end ProductCoefficientAnnihilation
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
namespace WeightedShifting

theorem piKill_holds : PiKill := by
  intro S T 𝒢 Γ N _ _ _ _ _ _ _ L a ι I j hK X N' _ _ s r hrs
  exact ProductCoefficientAnnihilation.kill a ι I j hK s r hrs

end WeightedShifting
end
section
open CategoryTheory groupCohomology
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace MonomialCocycleBilinear

def zmodValCast (T : Type) [CommRing T] (n : ℕ) (c : ZMod n) : T := ((c.val : ℕ) : T)

theorem nsmul_mod {V : Type} [AddCommGroup V] {n : ℕ} (h : ∀ v : V, n • v = 0) (m : ℕ) (v : V) :
    (m % n) • v = m • v := by
  conv_rhs => rw [← Nat.mod_add_div m n]
  rw [add_nsmul, mul_nsmul', h, add_zero]

theorem via {T V : Type} [CommRing T] [AddCommGroup V] [Module T V] {n : ℕ} [NeZero n] (h1 : 1 < n)
    (h : ∀ v : V, n • v = 0) : Via (zmodValCast T n) V := by
  refine ⟨fun x => ?_, fun a b x => ⟨?_, ?_⟩⟩
  · have : Fact (1 < n) := ⟨h1⟩
    simp [zmodValCast, ZMod.val_one]
  · simp only [zmodValCast, Nat.cast_smul_eq_nsmul, ZMod.val_add, nsmul_mod h, add_nsmul]
  · simp only [zmodValCast, Nat.cast_smul_eq_nsmul, ZMod.val_mul, nsmul_mod h, mul_nsmul']

theorem kill_quot (S : Type) [CommRing S] (p k : ℕ) (x : quotientByPow S p k) : (p ^ k) • x = 0 := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_nsmul]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨s, by simp [nsmul_eq_mul]⟩)

theorem kill_fn {S T 𝒢 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] {L : ArithmeticGroupCohomology.Level S 𝒢} (a : L.Act T)
    (p k : ℕ) (v : ArithmeticGroupCohomology.Fn a (quotientByPow S p k)) : (p ^ k) • v = 0 :=
  ArithmeticGroupCohomology.Fn.ext fun g => kill_quot S p k (v.val g)

theorem headProd_succ {Γ : Type} [Group Γ] {n : ℕ} (γ : Fin (n + 1) → Γ) (j : ℕ) :
    ArithmeticGroupCohomology.headProd γ (j + 1) = γ 0 * ArithmeticGroupCohomology.headProd (fun i : Fin n => γ i.succ) j := by
  simp [ArithmeticGroupCohomology.headProd, List.ofFn_succ]

theorem headProd_split {Γ : Type} [Group Γ] {n N : ℕ} (h : n = N + 1) (γ : Fin n → Γ) (j : ℕ) :
    ArithmeticGroupCohomology.headProd γ (j + 1) = γ (Fin.cast h.symm 0) * ArithmeticGroupCohomology.headProd (fun i : Fin N => γ (Fin.cast h.symm i.succ)) j := by
  subst h; exact headProd_succ γ j

theorem headProd_zero {Γ : Type} [Group Γ] {n : ℕ} (γ : Fin n → Γ) : ArithmeticGroupCohomology.headProd γ 0 = 1 := by
  simp [ArithmeticGroupCohomology.headProd]

theorem mono_succ {Γ Λ : Type} [CommRing Λ] {R b : ℕ} (y : Γ → Fin R → Λ) (e : Fin (b + 1) → Fin R)
    (g : Fin (b + 1) → Γ) : mono y e g = y (g 0) (e 0) * mono y (fun j => e j.succ) (fun j => g j.succ) := by
  simp only [mono]; exact Fin.prod_univ_succ _

theorem headProd_cast {Γ : Type} [Group Γ] {m n : ℕ} (h : m = n) (γ : Fin n → Γ) (j : ℕ) :
    ArithmeticGroupCohomology.headProd (fun i : Fin m => γ (Fin.cast h i)) j = ArithmeticGroupCohomology.headProd γ j := by
  subst h; rfl

theorem cocycles_eq {T Γ : Type} [CommRing T] [Group Γ] (M : Rep.{0} T Γ) {n : ℕ} (w w' : cocycles M n)
    (h : ∀ γ, (iCocycles M n w : (Fin n → Γ) → M.V) γ = (iCocycles M n w' : (Fin n → Γ) → M.V) γ) : w = w' :=
  (ModuleCat.mono_iff_injective (iCocycles M n)).1 inferInstance (funext h)

theorem shift {T Γ : Type} [CommRing T] [Group Γ] (M : Rep.{0} T Γ) {m n : ℕ} (h : m = n) (t : T)
    (w : cocycles M m) (w' : cocycles M n)
    (hw : ∀ γ : Fin n → Γ, (iCocycles M n w' : (Fin n → Γ) → M.V) γ =
      (iCocycles M m w : (Fin m → Γ) → M.V) fun i => γ (Fin.cast h i))
    (h0 : t • groupCohomology.π M m w = 0) : t • groupCohomology.π M n w' = 0 := by
  subst h
  rw [cocycles_eq M w' w hw]
  exact h0

theorem isCoc_trivial_mono {Λ Γ : Type} [CommRing Λ] [Group Γ] {R b : ℕ} (y : Γ → Fin R → Λ)
    (hy : ∀ g h, y (g * h) = y g + y h) (e : Fin b → Fin R) :
    ArithmeticGroupCohomology.IsCoc (Rep.trivial Λ Γ Λ) b (mono y e) := by
  have h := ArithmeticGroupCohomology.InitialProductCocycle.isCocycle_multilinear_translates (Rep.trivial Λ Γ Λ) (Representation.trivial Λ Γ (Fin R → Λ)) y
    (fun g h => by simp [hy]) ((MultilinearMap.mkPiAlgebra Λ (Fin b) Λ).compLinearMap fun j => LinearMap.proj (e j))
    (fun g v => by simp)
  have e' : (fun γ : Fin b → Γ => ((MultilinearMap.mkPiAlgebra Λ (Fin b) Λ).compLinearMap
      fun j => LinearMap.proj (e j)) fun j =>
      Representation.trivial Λ Γ (Fin R → Λ) (ArithmeticGroupCohomology.headProd γ j) (y (γ j))) = mono y e := by
    funext γ
    simp [mono]
  rwa [e'] at h


def bil {T V : Type} [CommRing T] [AddCommGroup V] [Module T V] {n : ℕ} (h : Via (zmodValCast T n) V) :
    ZMod n →+ V →+ V where
  toFun w := scalarMulAddHom (zmodValCast T n) V w
  map_zero' := AddMonoidHom.ext fun v => by
    have := (h.2 0 0 v).1
    simp only [add_zero] at this
    show zmodValCast T n 0 • v = 0
    have h2 : zmodValCast T n 0 • v + zmodValCast T n 0 • v = zmodValCast T n 0 • v + 0 := by rw [add_zero]; exact this.symm
    exact add_left_cancel h2
  map_add' a b := AddMonoidHom.ext fun v => (h.2 a b v).1

end MonomialCocycleBilinear

open MonomialCocycleBilinear in
theorem interiorDegreeShifting_holds (hBock : BocksteinConnectingMap) (hCmp : Cmp) (hRes : ResSec) (hCup : CupInj) (hAlt : AltCoh)
    (hN1 : IntegralDuality.InteriorMapNaturality) (hN3 : IntegralDuality.InteriorCupNaturality) : InteriorDegreeShifting := by
  intro S T Γu ΓP ΓM 𝔊 𝔓 𝔐 YP YM _ _ _ _ _ _ _ _ _ _ _ _ i π ιu ιP ιM j pr K au o aM p k R D y lam ρA 𝒜P 𝒜M m gS gL Q
    hp hk hpS hi hj hιj hau haM hy hPar hR hlam hA hmφ hS hL q b hb1 hbR hD x hx
  subst hmφ
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  subst hD
  have h1 : 1 < p ^ k := Nat.one_lt_pow hk.ne' hp.one_lt
  have : NeZero (p ^ k) := ⟨by omega⟩
  have hpk : ((p : ZMod (p ^ k))) ^ k = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hHasMonomialCohomologyBasis : HasMonomialCohomologyBasis (ZMod (p ^ k)) m.φ.ker y := hAlt ΓP (ZMod (p ^ k)) p k R m.φ.ker y hp hpk hPar.hasLatticeOfIndexPrimeTo₂
  have vT : ∀ {𝒢 : Type} [Group 𝒢] {L : ArithmeticGroupCohomology.Level S 𝒢} (a : L.Act T), Via (zmodValCast T (p ^ k)) (ArithmeticGroupCohomology.Fn a (quotientByPow S p k)) :=
    fun a => via h1 (kill_fn a p k)
  have vS : Via (zmodValCast S (p ^ k)) (quotientByPow S p k) := via h1 (kill_quot S p k)
  have hι : j.comp ιP = ιu.comp i := MonoidHom.ext hιj
  obtain ⟨a', ha'o, hRS⟩ := hRes S T ΓP 𝔊 𝔓 K au j ιP o hj hau
  rw [hι] at hRS
  obtain ⟨r, e, -, hre, heq, -⟩ := hRS (quotientByPow S p k) 1
  obtain ⟨u, -, hu⟩ := hCmp S T (ZMod (p ^ k)) ΓP ΓM 𝔓 𝔐 (quotientByPow S p k) ιP ιM m.φ pr (K.comap j) p k R y
    (zmodValCast S (p ^ k)) a' aM 1 hp hpk vS hPar (fun t => by rw [ha'o]; exact haM t)
  obtain ⟨β, red, αl, hβI, hαC, hβα⟩ := hBock S T 𝔊 ΓP YP K au (ιu.comp i) p k (lam.comp i) (ρA.comp i) 𝒜P (b' + q)
    hp hk hpS (fun γ v => hA (i γ) v)
  let eF : Fin (b' + 1) → Fin R := fun c => ⟨c, by omega⟩
  let eP : Fin b' → Fin R := fun c => ⟨c + 1, by omega⟩
  obtain ⟨αF, hαFi, hαFC⟩ := hCup T (ZMod (p ^ k)) ΓP ΓM m.φ R (b' + 1) q y eF (zmodValCast T (p ^ k)) (AutomorphicCohomology.coefficientModule aM (1 : Representation S ΓM (quotientByPow S p k)) ιM)
    hPar.surj.1 (fun c d h => h) hy hHasMonomialCohomologyBasis (vT aM)
  obtain ⟨α', -, hα'C⟩ := hCup T (ZMod (p ^ k)) ΓP ΓM m.φ R b' q y eP (zmodValCast T (p ^ k)) (AutomorphicCohomology.coefficientModule aM (1 : Representation S ΓM (quotientByPow S p k)) ιM)
    hPar.surj.1 (fun c d h => by simp only [eP, Fin.mk_lt_mk]; exact Nat.add_lt_add_right h 1) hy hHasMonomialCohomologyBasis (vT aM)
  obtain ⟨z, rfl⟩ : ∃ z, groupCohomology.π _ q z = x :=
    groupCohomology_induction_on (C := fun x => ∃ z, groupCohomology.π _ q z = x) x fun z => ⟨z, rfl⟩
  obtain ⟨z1, hz1, -⟩ := hα'C z
  have hI1 : groupCohomology.π _ _ z1 ∈ IntegralDuality.InteriorCohomology 𝒜P (Rep.res m.φ (AutomorphicCohomology.coefficientModule aM (1 : Representation S ΓM (quotientByPow S p k)) ιM)) (b' + q) :=
    hN3 ΓM ΓP YM YP T T (ZMod (p ^ k)) 𝒜M 𝒜P (AutomorphicCohomology.coefficientModule aM (1 : Representation S ΓM (quotientByPow S p k)) ιM) (Rep.res m.φ (AutomorphicCohomology.coefficientModule aM (1 : Representation S ΓM (quotientByPow S p k)) ιM)) (Rep.trivial (ZMod (p ^ k)) ΓP (ZMod (p ^ k))) m
      (bil (vT aM)) b' q (mono y eP) z z1 (fun γ w v => by
        show zmodValCast T (p ^ k) w • (AutomorphicCohomology.coefficientModule aM (1 : Representation S ΓM (quotientByPow S p k)) ιM).ρ (m.φ γ) v = (AutomorphicCohomology.coefficientModule aM (1 : Representation S ΓM (quotientByPow S p k)) ιM).ρ (m.φ γ) (zmodValCast T (p ^ k) w • v)
        rw [map_smul]) (isCoc_trivial_mono y hy eP) hz1 hx
  obtain ⟨eN, heN⟩ := hu (b' + q)
  obtain ⟨z2, hz2, heNz1⟩ := heN z1
  have hI2 := hN1 ΓP ΓP YP YP T T 𝒜P 𝒜P (Rep.res m.φ (AutomorphicCohomology.coefficientModule aM (1 : Representation S ΓM (quotientByPow S p k)) ιM)) _
    (IntegralDuality.Mor.ofLe (𝒜 := 𝒜P) (ℬ := IntegralDuality.InvariantDownwardFamily.emp) (𝒜' := 𝒜P) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp) (fun _ h => h) fun _ _ h => h)
    u.hom.toLinearMap.toAddMonoidHom (b' + q) eN.toLinearMap.toAddMonoidHom
    (fun γ v => Rep.hom_comm_apply u γ v) heN _ hI1
  rw [heNz1] at hI2
  obtain ⟨βe, hβe, -, -⟩ := ArithmeticGroupCohomology.semiMap T T ΓP ΓP (MonoidHom.id ΓP)
    (AutomorphicCohomology.coefficientModule a' (1 : Representation S ΓP (quotientByPow S p k)) ιP) (AutomorphicCohomology.coefficientModule au 1 (ιu.comp i)) e (b' + q) fun γ f => heq γ f
  obtain ⟨z3, hz3, hβez2⟩ := hβe z2
  have hI3 := hN1 ΓP ΓP YP YP T T 𝒜P 𝒜P _ _
    (IntegralDuality.Mor.ofLe (𝒜 := 𝒜P) (ℬ := IntegralDuality.InvariantDownwardFamily.emp) (𝒜' := 𝒜P) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp) (fun _ h => h) fun _ _ h => h)
    e (b' + q) βe (fun γ f => heq γ f) (by exact hβe) _ hI2
  rw [show βe (groupCohomology.π (AutomorphicCohomology.coefficientModule a' (MonoidHom.comp 1 m.φ) ιP) (b' + q) z2) = groupCohomology.π _ _ z3
    from hβez2] at hI3
  have hZ := hβI _ hI3
  have hK : ∀ n, n = q + (b' + 1) → ∀ w ∈ IntegralDuality.InteriorCohomology 𝒜P (Rep.res i (AutomorphicCohomology.coefficientModule au ρA ιu)) n, (gS * gL * Q) • w = 0 := by
    rintro n rfl w hw
    obtain ⟨Y, hY⟩ := hS w hw
    rw [mul_assoc, mul_comm gS, mul_smul, hY, ← map_smul, hL, map_zero]
  have hc : (gS * gL * Q) • β (groupCohomology.π _ _ z3) = 0 := hK _ (by omega) _ hZ
  have hc2 : (gS * gL * Q) • ((2 : T) • αl (groupCohomology.π _ _ z3)) = 0 := by
    rw [← hβα, ← map_smul red, ← map_smul red, smul_comm (gS * gL * Q) (2 : T), hc, smul_zero, map_zero]
  obtain ⟨βr, hβr, hβrl, -⟩ := ArithmeticGroupCohomology.semiMap T T ΓP ΓP (MonoidHom.id ΓP) (AutomorphicCohomology.coefficientModule au 1 (ιu.comp i))
    (AutomorphicCohomology.coefficientModule a' (1 : Representation S ΓP (quotientByPow S p k)) ιP) r.hom.toLinearMap.toAddMonoidHom (1 + (b' + q))
    fun γ f => Rep.hom_comm_apply r γ f
  obtain ⟨z4, hz4, hαz3⟩ := hαC z3
  obtain ⟨z5, hz5, hβrz4⟩ := hβr z4
  have h5 : (gS * gL * Q * 2) • groupCohomology.π _ _ z5 = 0 := by
    rw [← hβrz4, ← hαz3]
    have := hβrl (gS * gL * Q * 2) (gS * gL * Q * 2) (fun v => map_smul r.hom _ v) (αl (groupCohomology.π _ _ z3))
    erw [← this, mul_smul, hc2, map_zero]
  obtain ⟨zF, hzF, hαFz⟩ := hαFC z
  obtain ⟨eN', heN'⟩ := hu (b' + 1 + q)
  obtain ⟨z6, hz6, heN'z⟩ := heN' zF
  apply hαFi
  apply eN'.injective
  rw [map_smul, map_smul, map_zero, map_zero]
  rw [show αF (groupCohomology.π _ _ z) = groupCohomology.π _ _ zF from hαFz,
    show eN' (groupCohomology.π _ _ zF) = groupCohomology.π _ _ z6 from heN'z]
  rw [show (2 : T) * gS * gL * Q = gS * gL * Q * 2 by ring]
  refine shift (AutomorphicCohomology.coefficientModule a' (1 : Representation S ΓP (quotientByPow S p k)) ιP) (show 1 + (b' + q) = b' + 1 + q by omega)
    _ z5 z6 (fun γ => ?_) h5
  refine Eq.trans (hz6 γ) (Eq.trans ?_ (hz5 _).symm)
  erw [hzF, hz4, hz3, hz2, hz1]
  simp only [MonoidHom.id_apply, LinearMap.toAddMonoidHom_coe, lamCup, scalarMulAddHom, DistribSMul.toAddMonoidHom_apply,
    AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply, MonoidHom.comp_apply, map_nsmul]
  have hr : ∀ (g : ΓP) (v : ArithmeticGroupCohomology.Fn a' (quotientByPow S p k)),
      r.hom.toLinearMap ((AutomorphicCohomology.coefficientRepresentation au 1 (ιu.comp i)) g (e v)) = (AutomorphicCohomology.coefficientRepresentation a' 1 ιP) g v := fun g v => by
    erw [Rep.hom_comm_apply r g (e v)]; exact congrArg _ (hre v)
  have hu2 : ∀ (g : ΓP) v, u.hom.toLinearMap ((AutomorphicCohomology.coefficientRepresentation aM 1 ιM) (m.φ g) v) =
      (AutomorphicCohomology.coefficientRepresentation a' 1 ιP) g (u.hom.toLinearMap v) := fun g v => Rep.hom_comm_apply u g v
  have hh : b' + 1 + q = b' + q + 1 := by omega
  have hh' : 1 + (b' + q) = b' + q + 1 := by omega
  rw [hr, headProd_split hh γ b', headProd_split hh' _ 0, headProd_zero, mul_one,
    mono_succ y eF, ((vT aM).2 _ _ _).2, map_mul, map_mul, Module.End.mul_apply, map_smul,
    ← map_smul ((AutomorphicCohomology.coefficientRepresentation aM 1 ιM) (m.φ (γ (Fin.cast hh.symm 0)))), hu2, hlam, ← Nat.cast_smul_eq_nsmul T]
  have hC : 1 + (b' + q) = b' + 1 + q := by omega
  have a1 : γ (Fin.cast hC (Fin.castAdd (b' + q) 0)) = γ (Fin.castAdd q 0) := congrArg γ (Fin.ext (by simp))
  have a2 : γ (Fin.cast hC (Fin.cast hh'.symm 0)) = γ (Fin.cast hh.symm 0) := congrArg γ (Fin.ext (by simp))
  have a3 : (fun j : Fin b' => γ (Fin.cast hC (Fin.natAdd 1 (Fin.castAdd q j)))) = fun j => γ (Fin.castAdd q j.succ) :=
    funext fun j => congrArg γ (Fin.ext (by simp; omega))
  have a4 : (fun j : Fin (b' + q) => γ (Fin.cast hC (Fin.natAdd 1 j))) = fun j => γ (Fin.cast hh.symm j.succ) :=
    funext fun j => congrArg γ (Fin.ext (by simp; omega))
  have a5 : (fun j : Fin q => m.φ (γ (Fin.cast hC (Fin.natAdd 1 (Fin.natAdd b' j))))) =
      fun j => m.φ (γ (Fin.natAdd (b' + 1) j)) :=
    funext fun j => congrArg (fun t => m.φ (γ t)) (Fin.ext (by simp; omega))
  rw [a1, a2, a3, a4, a5]
  rfl

end WeightedShifting

end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (IsCoc IsCob headProd)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
def MonoPerm : Prop := ∀ (H Λ M : Type) [Group H] [CommRing Λ] [AddCommGroup M] [Module Λ M] (R b : ℕ) (y : H → Fin R → Λ)
  (e : Fin b → Fin R) (σ : Equiv.Perm (Fin b)) (v : M), (∀ g h, y (g * h) = y g + y h) →
  IsCob (Rep.trivial Λ H M) b fun γ => (mono y (e ∘ σ) γ - ((Equiv.Perm.sign σ : ℤ) : Λ) * mono y e γ) • v
def chRep {Γ Λ : Type} [Group Γ] [CommRing Λ] (χ : Γ →* Λ) : Representation Λ Γ Λ where
  toFun γ := χ γ • LinearMap.id
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [mul_comm]
def TopDegreeLerayHirsch : Prop := ∀ (T Λ Γ Q : Type) [CommRing T] [CommRing Λ] [Group Γ] [Group Q] (π : Γ →* Q) (R q : ℕ) (c : ℤ)
  (y : Γ → Fin R → Λ) (χ : Q →* Λ) (ω : (Fin R → Γ) → Λ) (φ : Λ → T) (M M' : Rep.{0} T Q) (j : M.V ≃ₗ[T] M'.V),
  Function.Surjective π → HasMonomialCohomologyBasis Λ π.ker y → Via φ M.V → (∀ x v, M'.ρ x (j v) = φ (χ x) • j (M.ρ x v)) →
  IsCoc (Rep.of (chRep (χ.comp π))) R ω →
  IsCob (Rep.trivial Λ π.ker Λ) R (fun γ => ω (fun i => (γ i).1) - (c : Λ) * mono y id fun i => (γ i).1) →
  ∀ z : (Fin q → Q) → M.V, IsCoc M q z →
    IsCob (Rep.res π M') (R + q) (fun γ => φ (ω fun i => γ (Fin.castAdd q i)) •
      j (M.ρ (π (headProd γ R)) (z fun i => π (γ (Fin.natAdd R i))))) →
    IsCob M q ((c ^ 2) • z)
def determinantCochain {Γ Q Λ : Type} [Group Γ] [Group Q] [CommRing Λ] {R c : ℕ} (π : Γ →* Q) (y : Γ → Fin R → Λ)
    (A : Q →* Matrix (Fin R) (Fin R) Λ) (f : Fin c → Fin R) (γ : Fin c → Γ) : Λ :=
  (Matrix.of fun i i' : Fin c => (A (π (headProd γ i'.val))).mulVec (y (γ i')) (f i)).det
def DeterminantCochainIsCocycle : Prop := ∀ (Γ Q Λ : Type) [Group Γ] [Group Q] [CommRing Λ] (R c : ℕ) (π : Γ →* Q) (y : Γ → Fin R → Λ)
  (A : Q →* Matrix (Fin R) (Fin R) Λ) (f : Fin c → Fin R), Function.Injective f →
  (∀ g h, y (g * h) = y g + (A (π g)).mulVec (y h)) →
  (∀ x i i', (i ∉ Set.range f ∨ i' ∉ Set.range f) → A x i i' = if i = i' then 1 else 0) →
  IsCoc (Rep.of (chRep ((Matrix.detMonoidHom.comp A).comp π))) c (determinantCochain π y A f)
end WeightedShifting
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (IsCoc IsCob headProd)
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace BlockDeterminant

variable {Λ : Type} [CommRing Λ] {R c : ℕ}

def blk (A : Matrix (Fin R) (Fin R) Λ) (f : Fin c → Fin R) : Matrix (Fin c) (Fin c) Λ := fun i i' => A (f i) (f i')

theorem mulVec_f (A : Matrix (Fin R) (Fin R) Λ) (f : Fin c → Fin R) (hf : Function.Injective f)
    (hA : ∀ i i', (i ∉ Set.range f ∨ i' ∉ Set.range f) → A i i' = if i = i' then 1 else 0)
    (v : Fin R → Λ) (i : Fin c) : (A.mulVec v) (f i) = ∑ i', blk A f i i' * v (f i') := by
  rw [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
  · rw [Finset.sum_image (fun a _ b _ h => hf h)]; rfl
  · intro k _ hk
    have hk' : k ∉ Set.range f := fun ⟨j, hj⟩ => hk (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩)
    rw [hA _ _ (Or.inr hk'), if_neg (fun h => hk' ⟨i, h⟩), zero_mul]

theorem det_blk (A : Matrix (Fin R) (Fin R) Λ) (f : Fin c → Fin R) (hf : Function.Injective f)
    (hA : ∀ i i', (i ∉ Set.range f ∨ i' ∉ Set.range f) → A i i' = if i = i' then 1 else 0) :
    (blk A f).det = A.det := by
  rw [A.twoBlockTriangular_det (fun i => i ∈ Set.range f) (fun i hi j hj => by
    rw [hA _ _ (Or.inl hi), if_neg (fun h : i = j => hi (h ▸ hj))])]
  have h1 : (A.toSquareBlockProp fun i => i ∉ Set.range f) = 1 := by
    ext i j
    rw [Matrix.toSquareBlockProp_def, Matrix.of_apply, hA _ _ (Or.inl i.2), Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, if_neg (fun e => h (Subtype.ext e))]
  rw [h1, Matrix.det_one, mul_one]
  have h2 : blk A f = (A.toSquareBlockProp fun i => i ∈ Set.range f).submatrix (Equiv.ofInjective f hf)
      (Equiv.ofInjective f hf) := by
    ext i j; rfl
  have h3 : (blk A f).det = (A.toSquareBlockProp fun i => i ∈ Set.range f).det := by
    rw [h2, Matrix.det_submatrix_equiv_self]
  convert h3 using 2

end BlockDeterminant
end WeightedShifting
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (IsCoc IsCob headProd)
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace DeterminantCocycle
open BlockDeterminant

variable {Λ : Type} [CommRing Λ] {R c : ℕ}

def muDet (f : Fin c → Fin R) : MultilinearMap Λ (fun _ : Fin c => Fin R → Λ) Λ :=
  (Matrix.detRowAlternating (R := Λ) (n := Fin c)).toMultilinearMap.compLinearMap
    (fun _ => LinearMap.funLeft Λ Λ f)

theorem muDet_apply (f : Fin c → Fin R) (v : Fin c → Fin R → Λ) :
    muDet f v = (Matrix.of fun i' i => v i' (f i)).det := rfl

theorem muDet_eqv (A : Matrix (Fin R) (Fin R) Λ) (f : Fin c → Fin R) (hf : Function.Injective f)
    (hA : ∀ i i', (i ∉ Set.range f ∨ i' ∉ Set.range f) → A i i' = if i = i' then 1 else 0)
    (v : Fin c → Fin R → Λ) : muDet f (fun j => A.mulVec (v j)) = A.det * muDet f v := by
  rw [muDet_apply, muDet_apply]
  have h : (Matrix.of fun i' i => (A.mulVec (v i')) (f i)) = (Matrix.of fun i' i => v i' (f i)) * (blk A f).transpose := by
    ext i' i
    rw [Matrix.of_apply, mulVec_f A f hf hA, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.of_apply, Matrix.transpose_apply, mul_comm]
  rw [h, Matrix.det_mul, Matrix.det_transpose, det_blk A f hf hA, mul_comm]

variable {Γ Q : Type} [Group Γ] [Group Q]

def columnVectorRep₂ (π : Γ →* Q) (A : Q →* Matrix (Fin R) (Fin R) Λ) : Representation Λ Γ (Fin R → Λ) where
  toFun g := Matrix.mulVecLin (A (π g))
  map_one' := LinearMap.ext fun v => by simp
  map_mul' a b := LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec]

theorem columnVectorRep_apply (π : Γ →* Q) (A : Q →* Matrix (Fin R) (Fin R) Λ) (g : Γ) (v : Fin R → Λ) :
    columnVectorRep₂ π A g v = (A (π g)).mulVec v := rfl

theorem determinantCochainIsCocycle_holds : DeterminantCochainIsCocycle := by
  intro Γ Q Λ _ _ _ R c π y A f hf hy hA
  have hx : ∀ g h, y (g * h) = y g + DeterminantCocycle.columnVectorRep₂ π A g (y h) := fun g h => by rw [hy]; rfl
  have key := ArithmeticGroupCohomology.InitialProductCocycle.isCocycle_multilinear_translates (Rep.of (chRep ((Matrix.detMonoidHom.comp A).comp π))) (DeterminantCocycle.columnVectorRep₂ π A) y hx
    (DeterminantCocycle.muDet f) (fun g v => (DeterminantCocycle.muDet_eqv (A (π g)) f hf (hA (π g)) v).trans rfl)
  convert key using 1
  funext γ
  rw [DeterminantCocycle.muDet_apply, determinantCochain, ← Matrix.det_transpose]
  rfl

end DeterminantCocycle
end WeightedShifting
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (IsCoc IsCob headProd)
noncomputable section
namespace WeightedShifting
namespace CochainLeibnizRule

variable {H Λ : Type} [Group H] [CommRing Λ]

def dd {m : ℕ} (F : (Fin m → H) → Λ) (g : Fin (m + 1) → H) : Λ :=
  F (fun i => g i.succ) + ∑ j : Fin (m + 1), (-1 : Λ) ^ ((j : ℕ) + 1) * F (Fin.contractNth j (· * ·) g)

theorem d_triv {M : Type} [AddCommGroup M] [Module Λ M] {m : ℕ} (F : (Fin m → H) → Λ) (v : M) :
    (inhomogeneousCochains.d (Rep.trivial Λ H M) m).hom (fun δ => F δ • v) = fun g => dd F g • v := by
  funext g
  rw [inhomogeneousCochains.d_hom_apply]
  simp [dd, add_smul, Finset.sum_smul, smul_smul]

theorem contract_succ {m : ℕ} (g : Fin (m + 2) → H) (j : Fin (m + 1)) :
    (fun i : Fin m => Fin.contractNth j.succ (· * ·) g i.succ) = Fin.contractNth j (· * ·) (fun i => g i.succ) := by
  funext i
  simp only [Fin.contractNth, Fin.val_succ, add_lt_add_iff_right, add_left_inj, Fin.succ_castSucc]

theorem leib {m : ℕ} (ψ : H → Λ) (F : (Fin m → H) → Λ) (g : Fin (m + 2) → H) :
    dd (fun δ : Fin (m + 1) → H => ψ (δ 0) * F (fun i => δ i.succ)) g =
      (ψ (g 1) - ψ (g 0 * g 1) + ψ (g 0)) * F (fun i => g i.succ.succ) - ψ (g 0) * dd F (fun i => g i.succ) := by
  unfold dd
  rw [Fin.sum_univ_succ]
  have h0 : Fin.contractNth (0 : Fin (m + 2)) (· * ·) g 0 = g 0 * g 1 :=
    Fin.contractNth_apply_of_eq _ _ _ _ rfl
  have h1 : (fun i : Fin m => Fin.contractNth (0 : Fin (m + 2)) (· * ·) g i.succ) = fun i => g i.succ.succ := by
    funext i; exact Fin.contractNth_apply_of_gt _ _ _ _ (by simp)
  have h2 : ∀ j : Fin (m + 1), Fin.contractNth j.succ (· * ·) g 0 = g 0 := fun j =>
    Fin.contractNth_apply_of_lt _ _ _ _ (by simp)
  have h3 : ∑ j : Fin (m + 1), (-1 : Λ) ^ ((j.succ : ℕ) + 1) *
      (ψ (Fin.contractNth j.succ (· * ·) g 0) * F (fun i => Fin.contractNth j.succ (· * ·) g i.succ)) =
      -(ψ (g 0) * ∑ j : Fin (m + 1), (-1 : Λ) ^ ((j : ℕ) + 1) * F (Fin.contractNth j (· * ·) (fun i => g i.succ))) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h2 j, contract_succ g j, Fin.val_succ]
    ring
  rw [h3]
  beta_reduce
  rw [h0, h1]
  simp only [Fin.val_zero, zero_add, pow_one]
  change ψ (g 1) * _ + _ = _
  ring

end CochainLeibnizRule
end WeightedShifting
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace MonomialCocycle
open CochainLeibnizRule

variable {H Λ : Type} [Group H] [CommRing Λ] {R : ℕ}

theorem mono_succ {m : ℕ} (y : H → Fin R → Λ) (e : Fin (m + 1) → Fin R) (γ : Fin (m + 1) → H) :
    mono y e γ = y (γ 0) (e 0) * mono y (fun j => e j.succ) (fun i => γ i.succ) := Fin.prod_univ_succ _

theorem dd_mono_eq_zero (y : H → Fin R → Λ) (hy : ∀ g h, y (g * h) = y g + y h) :
    ∀ (m : ℕ) (e : Fin m → Fin R) (g : Fin (m + 1) → H), dd (mono y e) g = 0 := by
  intro m
  induction m with
  | zero => intro e g; simp [dd, mono]
  | succ m ih =>
    intro e g
    have hm : mono y e = fun δ => (fun h => y h (e 0)) (δ 0) * mono y (fun j => e j.succ) (fun i => δ i.succ) :=
      funext fun δ => mono_succ y e δ
    rw [hm, leib (fun h => y h (e 0)) (mono y (fun j => e j.succ)) g, ih, hy, Pi.add_apply]
    ring

theorem swap_zero (y : H → Fin R → Λ) (hy : ∀ g h, y (g * h) = y g + y h) (m : ℕ) (e : Fin (m + 2) → Fin R) :
    ∃ P : (Fin (m + 1) → H) → Λ, ∀ g, dd P g =
      mono y (e ∘ Equiv.swap (0 : Fin (m + 1)).castSucc (0 : Fin (m + 1)).succ) g + mono y e g := by
  refine ⟨fun δ => (fun h => -(y h (e 0) * y h (e 1))) (δ 0) * mono y (fun j : Fin m => e j.succ.succ)
    (fun i => δ i.succ), fun g => ?_⟩
  rw [leib (fun h => -(y h (e 0) * y h (e 1))) (mono y (fun j : Fin m => e j.succ.succ)) g, dd_mono_eq_zero y hy, hy]
  have hm2 : ∀ e' : Fin (m + 2) → Fin R, mono y e' g =
      y (g 0) (e' 0) * (y (g 1) (e' 1) * mono y (fun j : Fin m => e' j.succ.succ) (fun i => g i.succ.succ)) := by
    intro e'
    rw [mono_succ, mono_succ]; rfl
  have hs : (fun j : Fin m => (e ∘ Equiv.swap (0 : Fin (m + 1)).castSucc (0 : Fin (m + 1)).succ) j.succ.succ) =
      fun j => e j.succ.succ := by
    funext j
    simp only [Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
  rw [hm2, hm2, hs]
  have h0 : (e ∘ Equiv.swap (0 : Fin (m + 1)).castSucc (0 : Fin (m + 1)).succ) 0 = e 1 := by
    simp only [Function.comp_apply, Fin.castSucc_zero, Fin.succ_zero_eq_one, Equiv.swap_apply_left]
  have h1 : (e ∘ Equiv.swap (0 : Fin (m + 1)).castSucc (0 : Fin (m + 1)).succ) 1 = e 0 := by
    simp only [Function.comp_apply, Fin.castSucc_zero, Fin.succ_zero_eq_one, Equiv.swap_apply_right]
  rw [h0, h1, Pi.add_apply, Pi.add_apply]
  ring

end MonomialCocycle
end WeightedShifting
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (IsCob)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace AdjacentSwapCoboundary
open CochainLeibnizRule MonomialCocycle

variable {H Λ : Type} [Group H] [CommRing Λ] {R : ℕ}

theorem swap_adj (y : H → Fin R → Λ) (hy : ∀ g h, y (g * h) = y g + y h) :
    ∀ (m : ℕ) (k : Fin (m + 1)) (e : Fin (m + 2) → Fin R), ∃ P : (Fin (m + 1) → H) → Λ, ∀ g,
      dd P g = mono y (e ∘ Equiv.swap k.castSucc k.succ) g + mono y e g := by
  intro m
  induction m with
  | zero =>
    intro k e
    obtain rfl : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.2)
    exact swap_zero y hy 0 e
  | succ m ih =>
    intro k e
    refine Fin.cases ?_ (fun k' => ?_) k
    · exact swap_zero y hy (m + 1) e
    · obtain ⟨P', hP'⟩ := ih k' (fun j => e j.succ)
      refine ⟨fun δ => (fun h => -(y h (e 0))) (δ 0) * P' (fun i => δ i.succ), fun g => ?_⟩
      rw [leib (fun h => -(y h (e 0))) P' g, hP', hy, Pi.add_apply, mono_succ y (e ∘ _) g, mono_succ y e g]
      have h0 : (e ∘ Equiv.swap k'.succ.castSucc k'.succ.succ) 0 = e 0 := by
        have n1 : k'.succ.castSucc ≠ 0 := fun h =>
          absurd (congrArg Fin.val h) (by rw [Fin.val_castSucc, Fin.val_succ, Fin.val_zero]; omega)
        simp only [Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne n1.symm (Fin.succ_ne_zero _).symm]
      have hs : (fun j => (e ∘ Equiv.swap k'.succ.castSucc k'.succ.succ) j.succ) =
          (fun j => e j.succ) ∘ Equiv.swap k'.castSucc k'.succ := by
        funext j
        simp only [Function.comp_apply]
        rw [← Fin.succ_castSucc, (Fin.succ_injective _).swap_apply]
      rw [h0, hs]
      ring

variable {G : Type} [Group G]

theorem cob_zero (A : Rep Λ G) : ∀ n, IsCob A n 0
  | 0 => rfl
  | _ + 1 => ⟨0, map_zero _⟩

theorem cob_add (A : Rep Λ G) : ∀ n (f g : (Fin n → G) → A.V), IsCob A n f → IsCob A n g → IsCob A n (f + g)
  | 0, f, g, hf, hg => by
    change f = 0 at hf
    change g = 0 at hg
    change f + g = 0
    rw [hf, hg, add_zero]
  | _ + 1, f, g, ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b, by rw [map_add, ha, hb]⟩

theorem cob_smul (A : Rep Λ G) : ∀ n (c : Λ) (f : (Fin n → G) → A.V), IsCob A n f → IsCob A n (c • f)
  | 0, c, f, hf => by
    change f = 0 at hf
    change c • f = 0
    rw [hf, smul_zero]
  | _ + 1, c, f, ⟨a, ha⟩ => ⟨c • a, by rw [map_smul, ha]⟩

end AdjacentSwapCoboundary
end WeightedShifting
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (IsCob)
noncomputable section
namespace WeightedShifting
namespace MonomialPermutation
open CochainLeibnizRule MonomialCocycle AdjacentSwapCoboundary

theorem mono_perm : MonoPerm := by
  intro H Λ M _ _ _ _ R b y e σ v hy
  let Good : Equiv.Perm (Fin b) → Prop := fun τ => ∀ e' : Fin b → Fin R, IsCob (Rep.trivial Λ H M) b
    fun γ => (mono y (e' ∘ τ) γ - ((Equiv.Perm.sign τ : ℤ) : Λ) * mono y e' γ) • v
  have hone : Good 1 := fun e' => by
    convert cob_zero (Rep.trivial Λ H M) b using 1
    funext γ
    simp
  have hmul : ∀ τ₁ τ₂, Good τ₁ → Good τ₂ → Good (τ₁ * τ₂) := fun τ₁ τ₂ h₁ h₂ e' => by
    have h := cob_add _ b _ _ (h₂ (e' ∘ τ₁)) (cob_smul _ b (((Equiv.Perm.sign τ₂ : ℤ) : Λ)) _ (h₁ e'))
    convert h using 1
    funext γ
    simp only [Pi.add_apply, Pi.smul_apply, Equiv.Perm.coe_mul, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul,
      Function.comp_assoc, smul_smul, ← add_smul]
    congr 1
    ring
  suffices hall : ∀ τ, Good τ from hall σ e
  intro τ
  cases b with
  | zero =>
    obtain rfl : τ = 1 := Subsingleton.elim _ _
    exact hone
  | succ n =>
    have hsw : ∀ i : Fin n, Good (Equiv.swap i.castSucc i.succ) := by
      intro i e'
      cases n with
      | zero => exact i.elim0
      | succ m =>
        obtain ⟨P, hP⟩ := swap_adj y hy m i e'
        refine ⟨fun δ => P δ • v, ?_⟩
        rw [d_triv]
        funext g
        rw [hP, Equiv.Perm.sign_swap (Fin.castSucc_lt_succ (i := i)).ne]
        congr 1
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
        ring
    have hτ : τ ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top τ
    induction hτ using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hsw i
    | one => exact hone
    | mul x x' _ _ hx hx' => exact hmul x x' hx hx'

end MonomialPermutation
end WeightedShifting
end
end
section
namespace WeightedShifting

theorem monoPerm_holds : MonoPerm := MonomialPermutation.mono_perm

theorem determinantCochainIsCocycle_holds₂ : DeterminantCochainIsCocycle := DeterminantCocycle.determinantCochainIsCocycle_holds

end WeightedShifting

end
section
open CategoryTheory
open ArithmeticGroupCohomology (IsCoc IsCob)
open ArithmeticGroupCohomology.LerayHirschCup
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace TrivialTopDegreeCohomology
variable {Λ : Type} [CommRing Λ]

theorem cob_add {G A : Type} [Group G] [AddCommGroup A] [Module Λ A] (ρ : Representation Λ G A) (n : ℕ)
    (f g : (Fin n → G) → A) (hf : Cob ρ n f) (hg : Cob ρ n g) : Cob ρ n (f + g) := by
  cases n with
  | zero =>
    show f + g = 0
    rw [show f = 0 from hf, show g = 0 from hg, add_zero]
  | succ n =>
    obtain ⟨a, rfl⟩ := hf
    obtain ⟨b, rfl⟩ := hg
    exact ⟨a + b, groupCoboundary_add ρ n a b⟩

theorem cob_smul' {G A : Type} [Group G] [AddCommGroup A] [Module Λ A] (ρ : Representation Λ G A) (n : ℕ)
    (s : Λ) (f : (Fin n → G) → A) (hf : Cob ρ n f) : Cob ρ n (s • f) := by
  cases n with
  | zero =>
    show s • f = 0
    rw [show f = 0 from hf, smul_zero]
  | succ n =>
    obtain ⟨a, rfl⟩ := hf
    exact ⟨s • a, cochain_differential_smul ρ n s a⟩

theorem cob_sub {G A : Type} [Group G] [AddCommGroup A] [Module Λ A] (ρ : Representation Λ G A) (n : ℕ)
    (f g : (Fin n → G) → A) (hf : Cob ρ n f) (hg : Cob ρ n g) : Cob ρ n (f - g) := by
  rw [sub_eq_add_neg, ← neg_one_smul Λ g]
  exact cob_add ρ n _ _ hf (cob_smul' ρ n _ _ hg)

theorem cob_triv_map {G A B : Type} [Group G] [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B]
    (t : A →ₗ[Λ] B) (n : ℕ) (f : (Fin n → G) → A) (h : Cob (Representation.trivial Λ G A) n f) :
    Cob (Representation.trivial Λ G B) n (fun g => t (f g)) :=
  cob_map _ _ t (fun _ _ => rfl) n f h

theorem filt_id (R : ℕ) : Finset.univ.filter (fun e : Fin R → Fin R => StrictMono e) = {id} := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun h => h.eq_id, fun h => h ▸ strictMono_id⟩

theorem filt_empty (R k : ℕ) (hk : R < k) : Finset.univ.filter (fun e : Fin k → Fin R => StrictMono e) = ∅ := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  intro h
  have := Fintype.card_le_of_injective e h.injective
  simp at this
  omega

variable {Γ : Type} [Group Γ] (N : Subgroup Γ) {R : ℕ} (y : Γ → Fin R → Λ) (ω : (Fin R → Γ) → Λ) (c : Λ)

theorem sum_one {M : Type} [AddCommGroup M] [Module Λ M] (F : (Fin R → Fin R) → M) (γ : Fin R → N) :
    ∑ e ∈ Finset.univ.filter (fun e : Fin R → Fin R => StrictMono e), mono y e (fun i => (γ i).1) • F e =
      mono y id (fun i => (γ i).1) • F id := by
  rw [filt_id, Finset.sum_singleton]

theorem lin_one {M : Type} [AddCommGroup M] [Module Λ M] (f : Λ →ₗ[Λ] M) (a : Λ) : f a = a • f 1 := by
  rw [← map_smul, smul_eq_mul, mul_one]

theorem res_cob {M : Type} [AddCommGroup M] [Module Λ M]
    (hres : IsCob (Rep.trivial Λ N Λ) R (fun γ => ω (fun i => (γ i).1) - c * mono y id fun i => (γ i).1)) (m : M) :
    Cob (Representation.trivial Λ N M) R
      (fun γ => (ω (fun i => (γ i).1) - c * mono y id fun i => (γ i).1) • m) :=
  cob_triv_map (LinearMap.toSpanSingleton Λ M m) R _ ((isCob_iff _ _ _).1 hres)

theorem smul_eq_zero_of_coboundary_comp (hm : HasMonomialCohomologyBasis Λ N y)
    (hres : IsCob (Rep.trivial Λ N Λ) R (fun γ => ω (fun i => (γ i).1) - c * mono y id fun i => (γ i).1))
    (M : Type) [AddCommGroup M] [Module Λ M] (f : Λ →ₗ[Λ] M)
    (h : Cob (Representation.trivial Λ N M) R (fun ν => f (ω fun i => (ν i : Γ)))) : c • f = 0 := by
  have h2 := cob_sub _ R _ _ h (res_cob N y ω c hres (f 1))
  have h3 := (hm M R).1 (fun e => if e = id then c • f 1 else 0) (by
    refine (isCob_iff _ _ _).2 ?_
    convert h2 using 1
    funext γ
    rw [sum_one N y, if_pos rfl, Pi.sub_apply, lin_one f (ω fun i => (γ i : Γ)), sub_smul, sub_sub_cancel,
      mul_smul, smul_comm]) id strictMono_id
  rw [if_pos rfl] at h3
  refine LinearMap.ext_ring ?_
  rw [LinearMap.smul_apply, h3, LinearMap.zero_apply]

theorem exists_top_cocycle_cohomologous (hm : HasMonomialCohomologyBasis Λ N y)
    (hres : IsCob (Rep.trivial Λ N Λ) R (fun γ => ω (fun i => (γ i).1) - c * mono y id fun i => (γ i).1))
    (M : Type) [AddCommGroup M] [Module Λ M] (z : (Fin R → N) → M) (hz : dG (Representation.trivial Λ N M) R z = 0) :
    ∃ f : Λ →ₗ[Λ] M, Cob (Representation.trivial Λ N M) R (c • z - fun ν => f (ω fun i => (ν i : Γ))) := by
  obtain ⟨F, hF⟩ := (hm M R).2 z ((isCoc_iff (Rep.trivial Λ N M) R z).2 hz)
  have hF' := (isCob_iff _ _ _).1 hF
  refine ⟨LinearMap.toSpanSingleton Λ M (F id), ?_⟩
  have h := cob_sub _ R _ _ (cob_smul' _ R c _ hF') (res_cob N y ω c hres (F id))
  convert h using 1
  funext γ
  simp only [Pi.sub_apply, Pi.smul_apply, sum_one N y, LinearMap.toSpanSingleton_apply, smul_sub, sub_smul, mul_smul]
  abel

theorem coboundary_of_degree_gt (hm : HasMonomialCohomologyBasis Λ N y) (M : Type) [AddCommGroup M] [Module Λ M] (k : ℕ) (z : (Fin k → N) → M) (hk : R < k)
    (hz : dG (Representation.trivial Λ N M) k z = 0) : Cob (Representation.trivial Λ N M) k z := by
  obtain ⟨F, hF⟩ := (hm M k).2 z ((isCoc_iff (Rep.trivial Λ N M) k z).2 hz)
  rw [filt_empty R k hk] at hF
  simp only [Finset.sum_empty] at hF
  have e : (z - fun _ => (0 : M)) = z := by funext γ; simp
  rw [e] at hF
  exact (isCob_iff _ _ _).1 hF

end TrivialTopDegreeCohomology
end WeightedShifting
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (IsCoc IsCob)
open ArithmeticGroupCohomology.LerayHirschCup
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace CupCoboundaryPullback

theorem map_neg_one_pow_smul {T Λ A B : Type} [CommRing T] [CommRing Λ] [AddCommGroup A] [Module T A] [AddCommGroup B]
    [Module Λ B] (t : A →+ B) (k : ℕ) (a : A) : t ((-1 : T) ^ k • a) = (-1 : Λ) ^ k • t a := by
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_one_pow, h.neg_one_pow, one_smul, one_smul]
  · rw [h.neg_one_pow, h.neg_one_pow, neg_one_smul, neg_one_smul, map_neg]

theorem dG_comp_equivariant_addHom {T Λ G A B : Type} [CommRing T] [CommRing Λ] [Group G] [AddCommGroup A] [Module T A]
    [AddCommGroup B] [Module Λ B] (ρA : Representation T G A) (ρB : Representation Λ G B) (t : A →+ B)
    (ht : ∀ g a, t (ρA g a) = ρB g (t a)) (n : ℕ) (f : (Fin n → G) → A) :
    dG ρB n (fun g => t (f g)) = fun g => t (dG ρA n f g) := by
  funext g
  simp only [dG, map_add, map_sum, ht]
  congr 1
  exact Finset.sum_congr rfl fun k _ => (map_neg_one_pow_smul t _ _).symm

variable {T Λ : Type} [CommRing T] [CommRing Λ] (φ : Λ → T)

theorem via_j {V V' : Type} [AddCommGroup V] [Module T V] [AddCommGroup V'] [Module T V'] (j : V ≃ₗ[T] V')
    (hv : Via φ V) : Via φ V' := by
  refine ⟨fun x => ?_, fun a b x => ⟨?_, ?_⟩⟩ <;> obtain ⟨v, rfl⟩ := j.surjective x
  · rw [← map_smul, hv.1]
  · rw [← map_smul, ← map_smul, ← map_smul, ← map_add, (hv.2 a b v).1]
  · rw [← map_smul, ← map_smul, ← map_smul, (hv.2 a b v).2]

variable {Q : Type} [Group Q] (χ : Q →* Λ) (M M' : Rep.{0} T Q) (j : M.V ≃ₗ[T] M'.V) [Module Λ M'.V]
  (hs : ∀ (a : Λ) (x : M'.V), a • x = φ a • x)

def eAdd : M.V →+ ((Rep.of (chRep χ)).V →ₗ[Λ] (Rep.of (CoboundaryQuotientRestriction.repAlongScalarMap φ M' hs)).V) where
  toFun m := LinearMap.toSpanSingleton Λ M'.V (j m)
  map_zero' := by ext; simp
  map_add' m m' := by ext; simp

theorem eAdd_apply (m : M.V) (a : Λ) : eAdd φ χ M M' j hs m a = φ a • j m := by
  show a • j m = _
  exact hs a (j m)

theorem eAdd_inj (hv : Via φ M'.V) : Function.Injective (eAdd φ χ M M' j hs) := fun m m' h => by
  have h1 := LinearMap.congr_fun h 1
  rw [eAdd_apply, eAdd_apply, hv.1, hv.1] at h1
  exact j.injective h1

theorem eAdd_equiv (hv : Via φ M'.V) (hj : ∀ x v, M'.ρ x (j v) = φ (χ x) • j (M.ρ x v)) (x : Q) (m : M.V) :
    eAdd φ χ M M' j hs (M.ρ x m) =
      Representation.linHom (chRep χ) (CoboundaryQuotientRestriction.repAlongScalarMap φ M' hs) x (eAdd φ χ M M' j hs m) := by
  refine LinearMap.ext fun a => ?_
  rw [Representation.linHom_apply, LinearMap.comp_apply, LinearMap.comp_apply, eAdd_apply]
  show _ = M'.ρ x (eAdd φ χ M M' j hs m (χ x⁻¹ • a))
  rw [eAdd_apply, map_smul, hj, ← (hv.2 _ _ _).2]
  congr 2
  rw [smul_eq_mul, mul_comm (χ x⁻¹) a, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

theorem cup_eq {Γ : Type} [Group Γ] (π : Γ →* Q) (hv : Via φ M'.V)
    (hj : ∀ x v, M'.ρ x (j v) = φ (χ x) • j (M.ρ x v)) {R q : ℕ} (ω : (Fin R → Γ) → Λ) (z : (Fin q → Q) → M.V)
    (γ : Fin (R + q) → Γ) :
    cupHomCochain π (chRep χ) (CoboundaryQuotientRestriction.repAlongScalarMap φ M' hs) ω (fun g => eAdd φ χ M M' j hs (z g)) γ =
      φ (ω fun i => γ (Fin.castAdd q i)) • j (M.ρ (π (ArithmeticGroupCohomology.headProd γ R)) (z fun i => π (γ (Fin.natAdd R i)))) := by
  show M'.ρ _ (eAdd φ χ M M' j hs _ (χ (π (ArithmeticGroupCohomology.headProd γ R))⁻¹ • _)) = _
  rw [eAdd_apply, map_smul, hj, ← (hv.2 _ _ _).2]
  congr 2
  rw [LinearMap.id_apply, smul_eq_mul, mul_comm _ (ω _), mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

theorem cob_back (hv : Via φ M'.V) (hj : ∀ x v, M'.ρ x (j v) = φ (χ x) • j (M.ρ x v)) (n : ℕ)
    (F : (Fin n → Q) → M.V)
    (h : Cob (Representation.linHom (chRep χ) (CoboundaryQuotientRestriction.repAlongScalarMap φ M' hs)) n (fun g => eAdd φ χ M M' j hs (F g))) :
    IsCob M n F := by
  cases n with
  | zero =>
    show F = 0
    funext g
    apply eAdd_inj φ χ M M' j hs hv
    rw [Pi.zero_apply, map_zero]
    exact congrFun h g
  | succ k =>
    obtain ⟨U, hU⟩ := h
    have hUe : U = fun g => eAdd φ χ M M' j hs (j.symm (U g 1)) := by
      funext g
      refine LinearMap.ext_ring ?_
      rw [eAdd_apply, LinearEquiv.apply_symm_apply, hv.1]
    rw [hUe, dG_comp_equivariant_addHom M.ρ _ (eAdd φ χ M M' j hs) (eAdd_equiv φ χ M M' j hs hv hj)] at hU
    refine (isCob_iff M (k + 1) F).2 ⟨fun g => j.symm (U g 1), ?_⟩
    funext g
    exact eAdd_inj φ χ M M' j hs hv (congrFun hU g)

end CupCoboundaryPullback
end WeightedShifting
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (IsCoc IsCob)
open ArithmeticGroupCohomology.LerayHirschCup
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting

theorem topDegreeLerayHirsch_holds : TopDegreeLerayHirsch := by
  intro T Λ Γ Q _ _ _ _ π R q c y χ ω φ M M' j hπ hm hv hj hω hres z hz hS
  have hv' : Via φ M'.V := CupCoboundaryPullback.via_j φ j hv
  letI : Module Λ M'.V := CoboundaryQuotientRestriction.moduleAlongScalarMap φ hv'
  have hs : ∀ (a : Λ) (x : M'.V), a • x = φ a • x := fun _ _ => rfl
  have hZ : dG (Representation.linHom (chRep χ) (CoboundaryQuotientRestriction.repAlongScalarMap φ M' hs)) q
      (fun g => CupCoboundaryPullback.eAdd φ χ M M' j hs (z g)) = 0 := by
    rw [CupCoboundaryPullback.dG_comp_equivariant_addHom M.ρ _ _ (CupCoboundaryPullback.eAdd_equiv φ χ M M' j hs hv' hj), (isCoc_iff M q z).1 hz]
    funext g
    exact map_zero _
  have hS' : Cob ((CoboundaryQuotientRestriction.repAlongScalarMap φ M' hs).comp π) (R + q)
      (cupHomCochain π (chRep χ) (CoboundaryQuotientRestriction.repAlongScalarMap φ M' hs) ω (fun g => CupCoboundaryPullback.eAdd φ χ M M' j hs (z g))) := by
    have h2 := (isCob_iff _ _ _).1 ((CoboundaryQuotientRestriction.cob_res φ M' hs π (R + q) _).1 hS)
    convert h2 using 1
    funext γ
    exact CupCoboundaryPullback.cup_eq φ χ M M' j hs π hv' hj ω z γ
  have hC := LerayHirschInduction.core_holds Λ Γ Q π (Rep.of (chRep χ)) R ω (c : Λ) hπ inferInstance
    ((isCoc_iff _ _ _).1 hω)
    (fun M f h => TrivialTopDegreeCohomology.smul_eq_zero_of_coboundary_comp π.ker y ω c hm hres M.V f h)
    (fun M z hz => TrivialTopDegreeCohomology.exists_top_cocycle_cohomologous π.ker y ω c hm hres M.V z hz)
    (fun M k z hk hz => TrivialTopDegreeCohomology.coboundary_of_degree_gt π.ker y hm M.V k z hk hz)
    (Rep.of (CoboundaryQuotientRestriction.repAlongScalarMap φ M' hs)) q _ hZ hS'
  apply CupCoboundaryPullback.cob_back φ χ M M' j hs hv' hj q
  convert hC using 1
  funext g
  rw [Pi.smul_apply, Pi.smul_apply, map_zsmul, ← Int.cast_smul_eq_zsmul Λ, Int.cast_pow, sq]

end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (IsCoc IsCob headProd)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace CoboundaryFactorization

section cob
variable {k G : Type} [CommRing k] [Group G] (A : Rep.{0} k G)

theorem cob_zero' (n : ℕ) : IsCob A n (0 : (Fin n → G) → A.V) := by
  cases n with
  | zero => rfl
  | succ n => exact ⟨0, map_zero _⟩

theorem cob_add' {n : ℕ} (f g : (Fin n → G) → A.V) (hf : IsCob A n f) (hg : IsCob A n g) : IsCob A n (f + g) := by
  cases n with
  | zero =>
    show f + g = 0
    rw [show f = 0 from hf, show g = 0 from hg, add_zero]
  | succ n =>
    obtain ⟨u, hu⟩ := hf
    obtain ⟨v, hv⟩ := hg
    exact ⟨u + v, by rw [map_add, hu, hv]⟩

theorem cob_smul' {n : ℕ} (c : k) (f : (Fin n → G) → A.V) (hf : IsCob A n f) : IsCob A n (c • f) := by
  cases n with
  | zero =>
    show c • f = 0
    rw [show f = 0 from hf, smul_zero]
  | succ n =>
    obtain ⟨u, hu⟩ := hf
    exact ⟨c • u, by rw [map_smul, hu]⟩

theorem cob_sum' {ι : Type} {n : ℕ} (s : Finset ι) (F : ι → (Fin n → G) → A.V) (h : ∀ i ∈ s, IsCob A n (F i)) :
    IsCob A n (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using cob_zero' A n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact cob_add' A _ _ (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem cob_congr' {n : ℕ} {f g : (Fin n → G) → A.V} (hf : IsCob A n f) (h : f = g) : IsCob A n g := h ▸ hf

end cob

theorem perm_sum (hMP : MonoPerm) {H Λ : Type} [Group H] [CommRing Λ] {R c : ℕ} (y : H → Fin R → Λ)
    (hy : ∀ g h, y (g * h) = y g + y h) (f : Fin c → Fin R) (hf : Function.Injective f) (P : Equiv.Perm (Fin R))
    (E : Equiv.Perm (Fin c) → Fin R → Fin R) (hE : ∀ σ k, E σ k = σ.viaFintypeEmbedding ⟨f, hf⟩ (P k)) :
    IsCob (Rep.trivial Λ H Λ) R (fun γ => ∑ σ, ((Equiv.Perm.sign σ : ℤ) : Λ) * mono y (E σ) γ -
      (((Equiv.Perm.sign P : ℤ) * c.factorial : ℤ) : Λ) * mono y id γ) := by
  have key : ∀ σ : Equiv.Perm (Fin c), IsCob (Rep.trivial Λ H Λ) R (fun γ => ((Equiv.Perm.sign σ : ℤ) : Λ) *
      (mono y (E σ) γ - ((Equiv.Perm.sign (σ.viaFintypeEmbedding ⟨f, hf⟩ * P) : ℤ) : Λ) * mono y id γ)) := by
    intro σ
    have h := hMP H Λ Λ R R y id (σ.viaFintypeEmbedding ⟨f, hf⟩ * P) 1 hy
    have h2 := cob_smul' _ ((Equiv.Perm.sign σ : ℤ) : Λ) _ h
    have hE' : E σ = id ∘ ⇑(σ.viaFintypeEmbedding ⟨f, hf⟩ * P) := funext fun k => by rw [hE]; rfl
    rw [hE']
    refine cob_congr' _ h2 ?_
    funext γ
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
  have hcoef : ∑ σ : Equiv.Perm (Fin c), ((Equiv.Perm.sign σ : ℤ) : Λ) *
      ((Equiv.Perm.sign (σ.viaFintypeEmbedding ⟨f, hf⟩ * P) : ℤ) : Λ) =
      (((Equiv.Perm.sign P : ℤ) * c.factorial : ℤ) : Λ) := by
    have h1 : ∀ σ : Equiv.Perm (Fin c), ((Equiv.Perm.sign σ : ℤ) : Λ) *
        ((Equiv.Perm.sign (σ.viaFintypeEmbedding ⟨f, hf⟩ * P) : ℤ) : Λ) = ((Equiv.Perm.sign P : ℤ) : Λ) := by
      intro σ
      rw [Equiv.Perm.sign_mul, Equiv.Perm.viaFintypeEmbedding_sign, ← Int.cast_mul, ← Units.val_mul, ← mul_assoc,
        Int.units_mul_self, one_mul]
    rw [Finset.sum_congr rfl (fun σ _ => h1 σ), Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hsum := cob_sum' _ Finset.univ _ (fun σ _ => key σ)
  refine cob_congr' _ hsum ?_
  funext γ
  rw [Finset.sum_apply, ← hcoef, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun σ _ => by ring

section via
variable {R c : ℕ} (f : Fin c → Fin R) (hf : Function.Injective f) (σ : Equiv.Perm (Fin c))

theorem via_left {n : ℕ} (W : Fin n → Fin R) (hW : ∀ k, W k ∉ Set.range f) (k : Fin (c + n)) :
    σ.viaFintypeEmbedding ⟨f, hf⟩ (Fin.append f W k) = Fin.append (f ∘ σ) W k := by
  induction k using Fin.addCases with
  | left i =>
    rw [Fin.append_left, Fin.append_left]
    exact Equiv.Perm.viaFintypeEmbedding_apply_image σ ⟨f, hf⟩ i
  | right i =>
    rw [Fin.append_right, Fin.append_right]
    exact Equiv.Perm.viaFintypeEmbedding_apply_notMem_range σ ⟨f, hf⟩ (hW i)

theorem via_right {m n : ℕ} (U : Fin m → Fin R) (hU : ∀ k, U k ∉ Set.range f) (X X' : Fin n → Fin R)
    (hX : ∀ k, σ.viaFintypeEmbedding ⟨f, hf⟩ (X k) = X' k) (k : Fin (m + n)) :
    σ.viaFintypeEmbedding ⟨f, hf⟩ (Fin.append U X k) = Fin.append U X' k := by
  induction k using Fin.addCases with
  | left i =>
    rw [Fin.append_left, Fin.append_left]
    exact Equiv.Perm.viaFintypeEmbedding_apply_notMem_range σ ⟨f, hf⟩ (hU i)
  | right i =>
    rw [Fin.append_right, Fin.append_right]
    exact hX i

theorem via_left' {m n : ℕ} (X X' : Fin m → Fin R) (hX : ∀ k, σ.viaFintypeEmbedding ⟨f, hf⟩ (X k) = X' k)
    (W : Fin n → Fin R) (hW : ∀ k, W k ∉ Set.range f) (k : Fin (m + n)) :
    σ.viaFintypeEmbedding ⟨f, hf⟩ (Fin.append X W k) = Fin.append X' W k := by
  induction k using Fin.addCases with
  | left i =>
    rw [Fin.append_left, Fin.append_left]
    exact hX i
  | right i =>
    rw [Fin.append_right, Fin.append_right]
    exact Equiv.Perm.viaFintypeEmbedding_apply_notMem_range σ ⟨f, hf⟩ (hW i)

theorem via_f (k : Fin c) : σ.viaFintypeEmbedding ⟨f, hf⟩ (f k) = (f ∘ σ) k :=
  Equiv.Perm.viaFintypeEmbedding_apply_image σ ⟨f, hf⟩ k

end via
end CoboundaryFactorization
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (IsCoc IsCob)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace IncreasingSequenceBasis
variable {Λ Γ Q : Type} [CommRing Λ] [Group Γ] [Group Q] {R : ℕ}

abbrev IncreasingSeq (R b : ℕ) := {e : Fin b → Fin R // StrictMono e}

abbrev wRep (Λ Q : Type) [CommRing Λ] [Group Q] (R b : ℕ) : Rep.{0} Λ Q := Rep.trivial Λ Q (IncreasingSeq R b → Λ)

def omegaM (y : Γ → Fin R → Λ) (b : ℕ) (γ : Fin b → Γ) : IncreasingSeq R b → Λ := fun e => mono y e.1 γ

def increasingSeqBasisVector {b : ℕ} (s : IncreasingSeq R b) : IncreasingSeq R b → Λ := fun j => if s = j then 1 else 0

theorem proj_W (b : ℕ) : Module.Projective Λ (IncreasingSeq R b → Λ) := inferInstance

def monoMul (Λ : Type) [CommRing Λ] (R b : ℕ) : MultilinearMap Λ (fun _ : Fin b => Fin R → Λ) (IncreasingSeq R b → Λ) :=
  MultilinearMap.pi fun e : IncreasingSeq R b =>
    (MultilinearMap.mkPiAlgebra Λ (Fin b) Λ).compLinearMap fun j => LinearMap.proj (e.1 j)

theorem monoMul_apply (b : ℕ) (v : Fin b → Fin R → Λ) (e : IncreasingSeq R b) : monoMul Λ R b v e = ∏ j, v j (e.1 j) := by
  simp [monoMul]

theorem isCoc_omegaM (π : Γ →* Q) (y : Γ → Fin R → Λ) (hy : ∀ g h, y (g * h) = y g + y h) (b : ℕ) :
    IsCoc (Rep.res π (wRep Λ Q R b)) b (omegaM y b) := by
  have h := ArithmeticGroupCohomology.InitialProductCocycle.isCocycle_multilinear_translates (Rep.res π (wRep Λ Q R b)) (Representation.trivial Λ Γ (Fin R → Λ)) y
    (fun g h => by simp [hy]) (monoMul Λ R b) (fun g v => by simp)
  have e : (fun γ : Fin b → Γ => monoMul Λ R b fun j =>
      Representation.trivial Λ Γ (Fin R → Λ) (ArithmeticGroupCohomology.headProd γ j) (y (γ j))) = omegaM y b := by
    funext γ s
    simp [monoMul_apply, omegaM, mono]
  rwa [e] at h

theorem expand {b : ℕ} {M : Type} [AddCommGroup M] [Module Λ M] (f : (IncreasingSeq R b → Λ) →ₗ[Λ] M) (x : IncreasingSeq R b → Λ) :
    f x = ∑ s, x s • f (increasingSeqBasisVector s) := by
  rw [LinearMap.pi_apply_eq_sum_univ f x]; rfl

theorem sum_sub {b : ℕ} {M : Type} [AddCommGroup M] (g : (Fin b → Fin R) → M) :
    ∑ e ∈ Finset.univ.filter (fun e : Fin b → Fin R => StrictMono e), g e = ∑ s : IncreasingSeq R b, g s.1 :=
  Finset.sum_subtype _ (fun e => by simp) g

end IncreasingSequenceBasis
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (IsCoc IsCob)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace LerayHirschHypothesis
open IncreasingSequenceBasis
variable {Λ Γ Q : Type} [CommRing Λ] [Group Γ] [Group Q] {R : ℕ}

def linearMapOfBasisValues₂ {b : ℕ} {M : Type} [AddCommGroup M] [Module Λ M] (F : (Fin b → Fin R) → M) : (IncreasingSeq R b → Λ) →ₗ[Λ] M where
  toFun v := ∑ s, v s • F s.1
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, mul_smul]

theorem leray_hyp (π : Γ →* Q) (y : Γ → Fin R → Λ) (hm : HasMonomialCohomologyBasis Λ π.ker y) (M : Type) [AddCommGroup M] [Module Λ M]
    (b : ℕ) :
    (∀ f : (wRep Λ Q R b).V →ₗ[Λ] M,
      IsCob (Rep.trivial Λ π.ker M) b (fun γ => f (omegaM y b fun i => (γ i).1)) → f = 0) ∧
    ∀ z, IsCoc (Rep.trivial Λ π.ker M) b z → ∃ f : (wRep Λ Q R b).V →ₗ[Λ] M,
      IsCob (Rep.trivial Λ π.ker M) b (z - fun γ => f (omegaM y b fun i => (γ i).1)) := by
  refine ⟨fun f hf => ?_, fun z hz => ?_⟩
  · let F : (Fin b → Fin R) → M := fun e => if h : StrictMono e then f (increasingSeqBasisVector ⟨e, h⟩) else 0
    have key : (fun γ : Fin b → π.ker => f (omegaM y b fun i => (γ i).1)) = fun γ =>
        ∑ e ∈ Finset.univ.filter (fun e : Fin b → Fin R => StrictMono e), mono y e (fun i => (γ i).1) • F e := by
      funext γ
      rw [sum_sub, expand f]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [F, s.2, omegaM]
    rw [key] at hf
    have h0 := (hm M b).1 F hf
    have hb : ∀ s : IncreasingSeq R b, f (increasingSeqBasisVector s) = 0 := fun s => by
      have := h0 s.1 s.2
      simpa [F, s.2] using this
    apply LinearMap.ext
    intro x
    rw [expand f x]
    simp [hb]
  · obtain ⟨F, hF⟩ := (hm M b).2 z hz
    refine ⟨linearMapOfBasisValues₂ F, ?_⟩
    have key : (fun γ : Fin b → π.ker => linearMapOfBasisValues₂ F (omegaM y b fun i => (γ i).1)) = fun γ =>
        ∑ e ∈ Finset.univ.filter (fun e : Fin b → Fin R => StrictMono e), mono y e (fun i => (γ i).1) • F e := by
      funext γ
      rw [sum_sub]
      rfl
    rw [key]
    exact hF

end LerayHirschHypothesis
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (IsCoc IsCob headProd)
open ArithmeticGroupCohomology.LerayHirschCup (dG cupHomCochain)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace LerayHirschCupCochain
open IncreasingSequenceBasis
variable {Λ Γ Q : Type} [CommRing Λ] [Group Γ] [Group Q] {R b : ℕ} (M : Rep.{0} Λ Q) (s : IncreasingSeq R b)

def uCoch {q : ℕ} (z : (Fin q → Q) → M.V) : (Fin q → Q) → ((wRep Λ Q R b).V →ₗ[Λ] M.V) :=
  fun δ => LinearMap.toSpanSingleton Λ M.V (z δ) ∘ₗ LinearMap.proj s

theorem uCoch_apply {q : ℕ} (z : (Fin q → Q) → M.V) (δ : Fin q → Q) (w : IncreasingSeq R b → Λ) :
    uCoch M s z δ w = w s • z δ := rfl

theorem uCoch_zero {q : ℕ} : uCoch M s (0 : (Fin q → Q) → M.V) = 0 := by
  funext δ; apply LinearMap.ext; intro w
  show w s • (0 : M.V) = 0
  exact smul_zero _

theorem eval_d {q : ℕ} (v : (Fin q → Q) → ((wRep Λ Q R b).V →ₗ[Λ] M.V)) (δ : Fin (q + 1) → Q) (w : IncreasingSeq R b → Λ) :
    dG (Representation.linHom (wRep Λ Q R b).ρ M.ρ) q v δ w = dG M.ρ q (fun x => v x w) δ := by
  simp [dG, Representation.linHom_apply]

theorem d_uCoch {q : ℕ} (z : (Fin q → Q) → M.V) :
    dG (Representation.linHom (wRep Λ Q R b).ρ M.ρ) q (uCoch M s z) = uCoch M s (dG M.ρ q z) := by
  funext δ; apply LinearMap.ext; intro w
  rw [eval_d]
  show dG M.ρ q (fun x => w s • z x) δ = w s • dG M.ρ q z δ
  simp only [dG, smul_add, Finset.smul_sum, map_smul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

theorem uCoch_bvec {q : ℕ} (z : (Fin q → Q) → M.V) (δ : Fin q → Q) : uCoch M s z δ (increasingSeqBasisVector s) = z δ := by
  show (increasingSeqBasisVector (Λ := Λ) s s) • z δ = z δ
  simp [increasingSeqBasisVector]

def monomialCup (π : Γ →* Q) (y : Γ → Fin R → Λ) {q : ℕ} (z : (Fin q → Q) → M.V) (γ : Fin (b + q) → Γ) : M.V :=
  mono y s.1 (fun j => γ (Fin.castAdd q j)) • M.ρ (π (headProd γ b)) (z fun i => π (γ (Fin.natAdd b i)))

theorem cupF_omegaM_eq_monomialCup (π : Γ →* Q) (y : Γ → Fin R → Λ) {q : ℕ} (z : (Fin q → Q) → M.V) :
    cupHomCochain π (wRep Λ Q R b).ρ M.ρ (omegaM y b) (uCoch M s z) = monomialCup M s π y z := by
  funext γ
  simp only [cupHomCochain, monomialCup]
  exact map_smul (M.ρ _) _ _

theorem leray_eq (π : Γ →* Q) (y : Γ → Fin R → Λ) {q : ℕ} (z : (Fin q → Q) → M.V) :
    (fun γ : Fin (b + q) → Γ => Representation.linHom (wRep Λ Q R b).ρ M.ρ (π (headProd γ b))
      (uCoch M s z fun i => π (γ (Fin.natAdd b i))) (omegaM y b fun j => γ (Fin.castAdd q j))) = monomialCup M s π y z := by
  funext γ
  simp only [Representation.linHom_apply, monomialCup]
  exact map_smul (M.ρ _) _ _

end LerayHirschCupCochain
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (IsCoc IsCob headProd)
open ArithmeticGroupCohomology.LerayHirschCup (dG cupHomCochain)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace CupInjectivity
open IncreasingSequenceBasis LerayHirschCupCochain
variable {Λ Γ Q : Type} [CommRing Λ] [Group Γ] [Group Q] {R b : ℕ} (M : Rep.{0} Λ Q) (s : IncreasingSeq R b)
  (π : Γ →* Q) (y : Γ → Fin R → Λ) (hy : ∀ g h, y (g * h) = y g + y h)

theorem cob_zero {k G : Type} [CommRing k] [Group G] (A : Rep.{0} k G) (n : ℕ) :
    IsCob A n (0 : (Fin n → G) → A.V) := by
  cases n with
  | zero => rfl
  | succ n => exact ⟨0, map_zero _⟩

include hy in
theorem dG_omegaM_eq_zero₂ : ∀ g, dG (((wRep Λ Q R b).ρ).comp π) b (omegaM y b) g = 0 := fun g =>
  congrFun (isCoc_omegaM π y hy b) g

include hy in
theorem isCoc_monomialCup {q : ℕ} (z : (Fin q → Q) → M.V) (hz : IsCoc M q z) :
    IsCoc (Rep.res π M) (b + q) (monomialCup M s π y z) := by
  unfold IsCoc
  funext γ
  show dG (M.ρ.comp π) (b + q) (monomialCup M s π y z) γ = 0
  have h0 : dG M.ρ q z = 0 := hz
  rw [← cupF_omegaM_eq_monomialCup, ArithmeticGroupCohomology.LerayHirschCup.cup_d π _ _ _ (dG_omegaM_eq_zero₂ π y hy) _ γ, d_uCoch, h0, uCoch_zero]
  simp [cupHomCochain]

include hy in
theorem cup_cob {q : ℕ} (z : (Fin q → Q) → M.V) (hz : IsCob M q z) :
    IsCob (Rep.res π M) (b + q) (monomialCup M s π y z) := by
  cases q with
  | zero =>
    have e : z = 0 := hz
    subst e
    have e2 : monomialCup M s π y (0 : (Fin 0 → Q) → M.V) = 0 := by funext γ; simp [monomialCup]
    rw [e2]
    exact cob_zero _ _
  | succ q =>
    obtain ⟨v, hv⟩ := hz
    have hv' : dG M.ρ q v = z := hv
    show ∃ g, (inhomogeneousCochains.d (Rep.res π M) (b + q)).hom g = _
    refine ⟨((-1 : Λ) ^ b) • cupHomCochain π (wRep Λ Q R b).ρ M.ρ (omegaM y b) (uCoch M s v), ?_⟩
    rw [map_smul]
    funext γ
    show ((-1 : Λ) ^ b) • dG (M.ρ.comp π) (b + q) (cupHomCochain π (wRep Λ Q R b).ρ M.ρ (omegaM y b) (uCoch M s v)) γ = _
    rw [ArithmeticGroupCohomology.LerayHirschCup.cup_d π _ _ _ (dG_omegaM_eq_zero₂ π y hy) _ γ, d_uCoch, hv', cupF_omegaM_eq_monomialCup, smul_smul, ← mul_pow, neg_one_mul,
      neg_neg, one_pow, one_smul]

include hy in
theorem cup_inj (hπ : Function.Surjective π) (hm : HasMonomialCohomologyBasis Λ π.ker y) {q : ℕ} (z : (Fin q → Q) → M.V)
    (hz : IsCoc M q z) (hc : IsCob (Rep.res π M) (b + q) (monomialCup M s π y z)) : IsCob M q z := by
  have hzU : IsCoc (Rep.of (Representation.linHom (wRep Λ Q R b).ρ M.ρ)) q (uCoch M s z) := by
    show dG (Representation.linHom (wRep Λ Q R b).ρ M.ρ) q (uCoch M s z) = 0
    have h0 : dG M.ρ q z = 0 := hz
    rw [d_uCoch, h0, uCoch_zero]
  have h := ArithmeticGroupCohomology.lerayH Λ Γ Q π (fun b => wRep Λ Q R b) (fun b => omegaM y b) hπ (fun b => proj_W b)
    (fun b => isCoc_omegaM π y hy b) (fun M _ _ b => LerayHirschHypothesis.leray_hyp π y hm M b) M b q (uCoch M s z) hzU
    (by rw [leray_eq]; exact hc)
  cases q with
  | zero =>
    have h' : uCoch M s z = 0 := h
    show z = 0
    funext δ
    rw [← uCoch_bvec M s z δ, h']
    rfl
  | succ q =>
    obtain ⟨v, hv⟩ := h
    have hv' : dG (Representation.linHom (wRep Λ Q R b).ρ M.ρ) q v = uCoch M s z := hv
    refine ⟨fun x => v x (increasingSeqBasisVector s), ?_⟩
    funext δ
    show dG M.ρ q (fun x => v x (increasingSeqBasisVector s)) δ = z δ
    rw [← eval_d, hv', uCoch_bvec]

end CupInjectivity
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (IsCoc IsCob)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace CoboundaryRestriction
variable {T Λ : Type} [CommRing T] [CommRing Λ] (φ : Λ → T) {V : Type} [AddCommGroup V] [Module T V]

theorem phi_zero (h : Via φ V) (x : V) : φ 0 • x = 0 := by
  have e := (h.2 0 0 x).1
  rw [add_zero] at e
  have e2 := congrArg (· - φ 0 • x) e
  simpa using e2.symm

def psiEnd (h : Via φ V) : Λ →+* Module.End T V where
  toFun c := φ c • LinearMap.id
  map_one' := LinearMap.ext fun x => h.1 x
  map_mul' a b := LinearMap.ext fun x => (h.2 a b x).2
  map_zero' := LinearMap.ext fun x => phi_zero φ h x
  map_add' a b := LinearMap.ext fun x => (h.2 a b x).1

def scalarModuleVia (h : Via φ V) : Module Λ V := Module.compHom V (psiEnd φ h)

theorem scalarModuleVia_smul (h : Via φ V) (c : Λ) (x : V) :
    @HSMul.hSMul Λ V V (@instHSMul Λ V (scalarModuleVia φ h).toSMul) c x = φ c • x := rfl

variable {Q : Type} [Group Q]

def changeScalarsRep (M : Rep.{0} T Q) [Module Λ M.V] (hs : ∀ (c : Λ) (x : M.V), c • x = φ c • x) : Representation Λ Q M.V where
  toFun g := { toFun := M.ρ g, map_add' := map_add _,
               map_smul' := fun c x => by simp only [hs, RingHom.id_apply]; exact map_smul (M.ρ g) (φ c) x }
  map_one' := LinearMap.ext fun x => by simp
  map_mul' g g' := LinearMap.ext fun x => by simp

theorem dG_congr₂ {G : Type} [Group G] [Module Λ V] (ρ : Representation Λ G V) (ρ' : Representation T G V)
    (he : ∀ g x, ρ g x = ρ' g x) (n : ℕ) (f : (Fin n → G) → V) :
    ArithmeticGroupCohomology.LerayHirschCup.dG ρ n f = ArithmeticGroupCohomology.LerayHirschCup.dG ρ' n f := by
  funext g
  unfold ArithmeticGroupCohomology.LerayHirschCup.dG
  rw [he]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ArithmeticGroupCohomology.PolynomialOperatorMap₂.neg_pow_smul (k := T), ArithmeticGroupCohomology.PolynomialOperatorMap₂.neg_pow_smul (k := Λ)]

variable {Γ : Type} [Group Γ] (M : Rep.{0} T Q) [Module Λ M.V] (hs : ∀ (c : Λ) (x : M.V), c • x = φ c • x)

theorem d_q (n : ℕ) (f : (Fin n → Q) → M.V) :
    (inhomogeneousCochains.d M n).hom f = (inhomogeneousCochains.d (Rep.of (changeScalarsRep φ M hs)) n).hom f :=
  (dG_congr₂ (changeScalarsRep φ M hs) M.ρ (fun _ _ => rfl) n f).symm

theorem d_res (π : Γ →* Q) (n : ℕ) (f : (Fin n → Γ) → M.V) :
    (inhomogeneousCochains.d (Rep.res π M) n).hom f =
      (inhomogeneousCochains.d (Rep.res π (Rep.of (changeScalarsRep φ M hs))) n).hom f :=
  (dG_congr₂ ((changeScalarsRep φ M hs).comp π) (M.ρ.comp π) (fun _ _ => rfl) n f).symm

theorem isCoc_iff_changeScalarsRep (n : ℕ) (f : (Fin n → Q) → M.V) : IsCoc M n f ↔ IsCoc (Rep.of (changeScalarsRep φ M hs)) n f := by
  unfold IsCoc; rw [d_q φ M hs]

theorem isCoc_res_iff_changeScalarsRep (π : Γ →* Q) (n : ℕ) (f : (Fin n → Γ) → M.V) :
    IsCoc (Rep.res π M) n f ↔ IsCoc (Rep.res π (Rep.of (changeScalarsRep φ M hs))) n f := by
  unfold IsCoc; rw [d_res φ M hs]

theorem cob_q (n : ℕ) (f : (Fin n → Q) → M.V) : IsCob M n f ↔ IsCob (Rep.of (changeScalarsRep φ M hs)) n f := by
  cases n with
  | zero => rfl
  | succ n => exact exists_congr fun g => by rw [d_q φ M hs]

theorem cob_res (π : Γ →* Q) (n : ℕ) (f : (Fin n → Γ) → M.V) :
    IsCob (Rep.res π M) n f ↔ IsCob (Rep.res π (Rep.of (changeScalarsRep φ M hs))) n f := by
  cases n with
  | zero => rfl
  | succ n => exact exists_congr fun g => by rw [d_res φ M hs]

end CoboundaryRestriction
end WeightedShifting
end
end
