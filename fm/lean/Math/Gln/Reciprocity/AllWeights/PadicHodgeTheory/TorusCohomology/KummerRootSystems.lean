import Gln.Functoriality.SmallRank.PadicHodgeTheory.TopClass.AlternatingForms
import Gln.Functoriality.SmallRank.PadicHodgeTheory.ToricTower.Main

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory PadicHodge PerfectRingCohomology PerfectRingCohomology.K.CubeChainAlternatingForms

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Kummer

variable {p : ℕ} [Fact p.Prime]

theorem σF_eps (g : Γ p) (a : ℤ_[p]) :
    σF g (eps a) = eps ((cyclotomicCharacter (Qp p) p g.toRingEquiv).val * a) := Perfection.ext fun k => by
  have h : PreTilt.coeff k (σF g (ε₀ p)) = PreTilt.coeff k (ε₀ p) ^
      (PadicInt.toZModPow k (cyclotomicCharacter (Qp p) p g.toRingEquiv).val).val := by
    rw [← map_pow (PreTilt.coeff k), ← PadicHodge.mk_untilt_tiltRoot₂, ← PadicHodge.mk_untilt_tiltRoot₂, untilt_rt_galois_ep_pow_eq_cyclotomicCharacter]
  have h' : ∀ x : Fl p, PreTilt.coeff k (σF g x) = σP g (PreTilt.coeff k x) := fun _ => rfl
  change PreTilt.coeff k _ = PreTilt.coeff k _
  rw [h', coeff_eps, coeff_eps, map_pow (σP g), ← h', h, map_mul, ZMod.val_mul,
    ← pow_eq_pow_mod _ (L.coeff_epsilon_pow_eq_one k), pow_mul (PreTilt.coeff k (ε₀ p))]

variable {ι : ℤ_[p] →+* PadicComplexIntegers₃ p} {d : ℕ} {R : Type} [CommRing R] [Algebra ℤ_[p] R] {T : Fin d → R}

theorem exists_piece (tor : L.Tor ι T) (n K : ℕ) {a : ℕ} (c : TestObjectOver ι R) (z : Fin (a + 1) → (compatibleRootsFunctor ι T).obj c)
    (q : PrimeSpectrum c.1.A) : ∃ e : c.1.T, IsIdempotentElem e ∧ c.1.sh e ∉ q.asIdeal ∧
      ∃ (c' : TestObjectOver ι R) (A : c ⟶ c') (τ : (compatibleRootsFunctor ι T).obj c') (γ : Fin (a + 1) → Gam p d),
        (∀ w : c.1.A, (p : c'.1.A) ^ n ∣ A.1.g w → (p : c.1.A) ^ n ∣ c.1.sh e * w) ∧
        ∀ i, compatibleRootsFunctor.Cl K ((compatibleRootsFunctor ι T).map A (z i)) (compatibleRootsFunctor.act (γ i) τ) := by
  choose g hg using fun i => (tor.ex c (z 0) (z i)).exists
  choose ε he hq hn using fun (i : Fin (a + 1)) (m : Fin d) => hg i q K m
  let e : c.1.T := ∏ i, ∏ m, ε i m
  have he' : IsIdempotentElem e := idem_prod _ _ fun i _ => idem_prod _ _ fun m _ => he i m
  have hq' : c.1.sh e ∉ q.asIdeal := by
    intro h
    rw [show c.1.sh e = ∏ i, ∏ m, c.1.sh (ε i m) by simp [e, map_prod]] at h
    obtain ⟨i, -, h⟩ := (q.isPrime.prod_mem_iff).1 h
    obtain ⟨m, -, h⟩ := (q.isPrime.prod_mem_iff).1 h
    exact hq i m h
  have hd (i m) : ε i m ∣ e := (Finset.dvd_prod_of_mem _ (Finset.mem_univ m)).trans
    (Finset.dvd_prod_of_mem (fun i => ∏ m, ε i m) (Finset.mem_univ i))
  obtain ⟨c', A, ha, hp⟩ := piece_obj n c e he'
  have hA : A.1.g (c.1.sh e) = 1 := by rw [(basic c.1).hom_sh, ha, map_one]
  refine ⟨e, he', hq', c', A, (compatibleRootsFunctor ι T).map A (z 0), fun i => g i q, hp, fun i m => ?_⟩
  obtain ⟨f, hf⟩ := hd i m
  have h1 : c.1.sh e * c.1.sh (c.1.rt K ((z i).1 m)) =
      c.1.sh e * c.1.sh (c.1.rt K ((compatibleRootsFunctor.act (g i q) (z 0)).1 m)) := by
    rw [hf, map_mul, mul_comm (c.1.sh (ε i m)), mul_assoc, mul_assoc]
    exact congrArg (_ * ·) (hn i m)
  have h2 := congrArg A.1.g h1
  rw [map_mul, map_mul, hA, one_mul, one_mul] at h2
  change c'.1.sh (c'.1.rt K (A.1.f.f ((z i).1 m))) =
    c'.1.sh (c'.1.rt K ((compatibleRootsFunctor.act (g i q) ((compatibleRootsFunctor ι T).map A (z 0))).1 m))
  rw [act_map, sh_map, sh_map]
  exact h2

variable {g : Γ p} (hg : ∀ a, σO g (ι a) = ι a)

def twO (c : TestObjectOver ι R) : TestObjectOver ι R :=
  (ptR ι R).elementsMk (c.1.tw g) ⟨c.2.1, c.2.2.trans (RingHom.ext fun a => congrArg c.1.o (by rw [opaqueCopy_eq]; exact (hg a).symm))⟩

def twM {c c' : TestObjectOver ι R} (A : c ⟶ c') : twO hg c ⟶ twO hg c' :=
  ⟨(twF g).map A.1, Subtype.ext (congrArg (fun y : (ptR ι R).obj c'.1 => y.1) A.2)⟩

def tA {c : TestObjectOver ι R} {n : ℕ} (x : RelativeTestRingModPow ι (twO hg c) n) : RelativeTestRingModPow ι c n := x

def tR {c : TestObjectOver ι R} (τ : (compatibleRootsFunctor ι T).obj c) : (compatibleRootsFunctor ι T).obj (twO hg c) := ⟨τ.1, τ.2⟩

theorem tA_map_naturality {c c' : TestObjectOver ι R} (A : c ⟶ c') {n : ℕ} (x : RelativeTestRingModPow ι (twO hg c) n) :
    RelativeTestRingModPow.map ι A n (tA hg x) = tA hg (RelativeTestRingModPow.map ι (twM hg A) n x) := rfl

theorem tA_mk_twist (c : TestObjectOver ι R) (n : ℕ) (r : R) :
    tA hg (RelativeTestRingModPow.mk ι (twO hg c) n ((twO hg c).2.1 r)) = RelativeTestRingModPow.mk ι c n (c.2.1 r) := rfl

theorem tR_map {c c' : TestObjectOver ι R} (A : c ⟶ c') (τ : (compatibleRootsFunctor ι T).obj c) :
    (compatibleRootsFunctor ι T).map (twM hg A) (tR hg τ) = tR hg ((compatibleRootsFunctor ι T).map A τ) := Subtype.ext rfl

theorem tR_cl {c : TestObjectOver ι R} {K : ℕ} {τ τ' : (compatibleRootsFunctor ι T).obj c} (h : compatibleRootsFunctor.Cl K τ τ') :
    compatibleRootsFunctor.Cl K (tR hg τ) (tR hg τ') := fun m => by
  have e : ∀ x : c.1.T, c.1.rt K x = (c.1.toPf.tw g).rt K x :=
    c.1.toPf.map_iterateRoot (C := c.1.toPf.tw g) (RingHom.id _) K
  change c.1.sh ((c.1.toPf.tw g).rt K (τ.1 m)) = c.1.sh ((c.1.toPf.tw g).rt K (τ'.1 m))
  rw [← e, ← e]
  exact h m

theorem tR_act {c : TestObjectOver ι R} (γ : Gam p d) (τ : (compatibleRootsFunctor ι T).obj c) :
    compatibleRootsFunctor.act ((cyclotomicCharacter (Qp p) p g.toRingEquiv)⁻¹.val • γ) (tR hg τ) = tR hg (compatibleRootsFunctor.act γ τ) :=
  Subtype.ext (funext fun m => by
    change c.1.s (opaqueCopy (σF g) (eps ((cyclotomicCharacter (Qp p) p g.toRingEquiv)⁻¹.val * γ m))) * τ.1 m =
      c.1.s (eps (γ m)) * τ.1 m
    rw [opaqueCopy_eq, σF_eps, Units.mul_inv_cancel_left])

theorem family_twist (tor : L.Tor ι T) {n q K : ℕ} (φ : ∀ c, (cechNerveTuples (compatibleRootsFunctor.u ι T) q).obj c → RelativeTestRingModPow ι c n)
    (nat : ∀ c c' (A : c ⟶ c') z, φ c' ((cechNerveTuples (compatibleRootsFunctor.u ι T) q).map A z) = RelativeTestRingModPow.map ι A n (φ c z))
    (f : (Fin (q + 1) → Gam p d) → R)
    (val : ∀ c z τ γ, (∀ i, compatibleRootsFunctor.Cl K (z.1 i) (compatibleRootsFunctor.act (γ i) τ)) → φ c z = RelativeTestRingModPow.mk ι c n (c.2.1 (f γ)))
    (hom : ∀ (t : ℤ_[p]) γ, f (t • γ) = t ^ q • f γ) (c : TestObjectOver ι R) (y : (cechNerveTuples (compatibleRootsFunctor.u ι T) q).obj c)
    (y' : (cechNerveTuples (compatibleRootsFunctor.u ι T) q).obj (twO hg c)) (same : ∀ i, y'.1 i = tR hg (y.1 i)) :
    tA hg (φ _ y') =
      IntegralBaseChange.o ι R (ι ((cyclotomicCharacter (Qp p) p g.toRingEquiv)⁻¹.val ^ q)) • φ c y := by
  refine (lc c.1).ext (RelativeTestRingModPow ι c n) ((RelativeTestRingModPow.mk ι c n).comp c.1.θ) _ _ fun x => ?_
  obtain ⟨e, he, hx, c', A, τ, γ, hp, cl⟩ := exists_piece tor n K c y.1 x
  refine ⟨e, he, hx, near_of A e hp _ _ ?_⟩
  have e1 := val c' ((cechNerveTuples (compatibleRootsFunctor.u ι T) q).map A y) τ γ cl
  have e2 := val _ ((cechNerveTuples (compatibleRootsFunctor.u ι T) q).map (twM hg A) y') (tR hg τ)
    ((cyclotomicCharacter (Qp p) p g.toRingEquiv)⁻¹.val • γ) fun i => by
      change compatibleRootsFunctor.Cl K ((compatibleRootsFunctor ι T).map (twM hg A) (y'.1 i)) _
      rw [same, tR_map, Pi.smul_apply, tR_act]
      exact tR_cl hg (cl i)
  rw [tA_map_naturality, map_smul, ← nat, ← nat, e1, e2, tA_mk_twist, hom, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul]
  exact congrArg (fun w => RelativeTestRingModPow.mk ι c' n w * _) ((RingHom.congr_fun c'.2.2 _).trans (c'.ro_apply_o _).symm)

theorem ev_twist (tor : L.Tor ι T) {n q : ℕ} {j} (hj : (toricTowerModPowData ι T n).IsEvaluationCochainMap j) (x : (ToricTowerModPow.sm ι T n).HomogeneousLocallyConstantCochains q)
    (f : (Fin (q + 1) → Gam p d) → R) (hx : ∀ γ, x.1 γ = Ideal.Quotient.mk _ (ToricTowerRing.r ι T (f γ)))
    (hom : ∀ (t : ℤ_[p]) γ, f (t • γ) = t ^ q • f γ) (c : TestObjectOver ι R) (y : (cechNerveTuples (compatibleRootsFunctor.u ι T) q).obj c)
    (y' : (cechNerveTuples (compatibleRootsFunctor.u ι T) q).obj (twO hg c)) (same : ∀ i, y'.1 i = tR hg (y.1 i)) :
    tA hg (FunctorExtGroup.ev (h := cechNerveTuples (compatibleRootsFunctor.u ι T) q ⋙ uliftFunctor.{1}) (F := RelativeModPowFunctor ι R n) _ ⟨y'⟩ (j.f q x)) =
      IntegralBaseChange.o ι R (ι ((cyclotomicCharacter (Qp p) p g.toRingEquiv)⁻¹.val ^ q)) •
        FunctorExtGroup.ev (h := cechNerveTuples (compatibleRootsFunctor.u ι T) q ⋙ uliftFunctor.{1}) (F := RelativeModPowFunctor ι R n) c ⟨y⟩ (j.f q x) := by
  obtain ⟨K, hK⟩ := hj q x
  refine family_twist hg tor (K := K)
    (fun c z => FunctorExtGroup.ev (h := cechNerveTuples (compatibleRootsFunctor.u ι T) q ⋙ uliftFunctor.{1}) (F := RelativeModPowFunctor ι R n) c ⟨z⟩ (j.f q x))
    (fun c c' A z => FunctorExtGroup.ev_nat (h := cechNerveTuples (compatibleRootsFunctor.u ι T) q ⋙ uliftFunctor.{1}) (F := RelativeModPowFunctor ι R n) A ⟨z⟩ (j.f q x))
    f (fun c z τ γ h => (hK c z τ γ h).trans ?_) hom c y y' same
  exact (congrArg (ToricTowerModPow.ev n c τ) (hx γ)).trans
    (congrArg (RelativeTestRingModPow.mk ι c n) ((ToricTowerRing.ev_alg c τ _).trans (c.ro_apply_r _)))

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Kummer
