import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.ApproximateCodes.CosetSums
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit.Average
open Function Finset
open LinearMap (funLeft)
open scoped UpperHalfPlane BigOperators
variable {R V ι : Type} [Ring R] [AddCommGroup V] [Module R V] [Module ℂ V] [Algebra ℂ R] [IsScalarTower ℂ R V] [DecidableEq ι] {τ : Bool → ℍ} {ν : ℕ}
  {W : Presheaf R V τ ι} {P : Submodule ℚ ℂ}

theorem sum_eq_sum_update {Q Ω N : Type} [Fintype Q] [DecidableEq Q] [Fintype Ω] [DecidableEq Ω] [Zero Ω] [AddCommMonoid N] (q : Q) (F : (Q → Ω) → N) :
    ∑ ω, F ω = ∑ ω : Q → Ω with ω q = 0, ∑ a, F (update ω q a) := by
  rw [← sum_product']
  exact sum_nbij' (fun ω => (update ω q 0, ω q)) (fun p => update p.1 q p.2) (by simp) (by simp) (by simp) (by simp +contextual) (by simp)

section
variable (σ : ℍ) (b : ℕ) (d d' : ℤ) (y y' : ℂ) (a a' : Fin ν × Fin ν)

def joint : ℂ := weight σ d (2 * b * y') y a * weight σ d' (2 * b * y) y' a' * expUnit σ (smallPeriod σ a) (2 * b * smallPeriod σ a')

theorem joint_comm : joint σ b d d' y y' a a' = joint σ b d' d y' y a' a := by
  rw [joint, joint, mul_comm (weight ..), mul_eq_mul_left_iff]
  refine .inl (Complex.exp_eq_exp_iff_exists_int.2 ⟨2 * b * (a.1.1 * a'.2.1 - a.2.1 * a'.1.1), ?_⟩)
  have := period_pairing (τ := σ) (a.1.1, a.2.1) (a'.1.1, a'.2.1)
  unfold smallPeriod; push_cast at this ⊢
  linear_combination 2 * b * this

theorem joint_eq : joint σ b d d' y y' a a' =
    weight σ d' 0 y' a' * (weight σ d (2 * b * y' + 2 * b * smallPeriod σ a') y a * expUnit σ (2 * b * smallPeriod σ a') y) := by
  have k (d c z y) (a : Fin ν × Fin ν) : weight σ d (c + z) y a = weight σ d c y a * expUnit σ (smallPeriod σ a) z := by
    simp only [weight, multiplier_eq_exp, expUnit, mul_assoc ((ν : ℂ) ^ 2), ← Complex.exp_add, smallPeriod]
    congr 2; ring
  have : expUnit σ (2 * b * smallPeriod σ a') y = expUnit σ (smallPeriod σ a') (2 * b * y) := by
    simp only [expUnit, map_mul, map_natCast, map_ofNat]; congr 1; ring
  rw [joint, ← zero_add (2 * b * y), k, k, this]; ring

end
variable (T : Test τ) (e : Bool ↪ ι) (p : Bool × Bool → Fin T.side × Fin ν × Fin ν) (f i : Bool)

def half : ℂ := joint (τ f) (T.b f) (T.degree f i) (T.degree f !i) (T.grid f (p (f, i)).1) (T.grid f (p (f, !i)).1) (p (f, i)).2 (p (f, !i)).2

def whole : ℂ := half T p true true * half T p false true

def place : Bool → ι → ℂ := ∑ q, along q.1 (Pi.single (e q.2) 1) (spot (τ q.1) (T.grid q.1 (p q).1) (p q).2)

def base : Bool → ι → ℂ := ∑ q ∈ {(f, i)}ᶜ, along q.1 (Pi.single (e q.2) 1) (spot (τ q.1) (T.grid q.1 (p q).1) (p q).2)

def twist : ℂ := 2 * T.b f * T.grid f (p (f, !i)).1 + 2 * T.b f * smallPeriod (τ f) (p (f, !i)).2

theorem place_update (j) : place T e (update p (f, i) j) = base T e p f i + along f (Pi.single (e i) 1) (spot (τ f) (T.grid f j.1) j.2) := by
  rw [place, Fintype.sum_eq_sum_compl_add (f, i), update_self]
  exact congrArg (· + _) (sum_congr rfl fun q m => by rw [update_of_ne (by simpa using m)])

variable [NeZero ν]

theorem whole_update : ∃ g ∈ Sec (τ f) 0 (2 * T.b f * smallPeriod (τ f) (p (f, !i)).2),
    (fun y => (g y)⁻¹) ∈ Sec (τ f) 0 (-(2 * T.b f * smallPeriod (τ f) (p (f, !i)).2)) ∧
      ∀ j, whole T (update p (f, i) j) = weight (τ f) (T.degree f i) (twist T p f i) (T.grid f j.1) j.2 * g (T.grid f j.1) := by
  have m : 2 * T.b f * smallPeriod (τ f) (p (f, !i)).2 ∈ periods (τ f) := mod_cast int_mul_mem_periods (2 * T.b f) (smallPeriod_mem _)
  let K := weight (τ f) (T.degree f !i) 0 (T.grid f (p (f, !i)).1) (p (f, !i)).2 * half T p (!f) true
  refine ⟨_, Submodule.smul_mem _ K (expUnit_mem m), ?_, fun j => ?_⟩
  · simpa [expUnit_neg] using Sec.mul (expUnit_mem (neg_mem m)) (Sec.const K⁻¹)
  have a (p : _ → _ × Fin ν × Fin ν) f : half T p f false = half T p f true := joint_comm ..
  have b (p : _ → _ × Fin ν × Fin ν) : whole T p = half T p f i * half T p (!f) true := by cases f <;> cases i <;> simp [whole, a, mul_comm]
  have c : half T (update p (f, i) j) (!f) true = half T p (!f) true := by simp [half]
  rw [b, c, half, update_self, update_of_ne (by simp), joint_eq, twist, Pi.smul_apply, smul_eq_mul]; ring

variable {T e f i} {x : Bool → ι → ℂ} {Φ : Finset (Torus ι τ)} {u : (Bool × Bool → Fin T.side × Fin ν × Fin ν) → V}
  {v : (Bool × Bool → Fin T.side) → vectors W Φ}

theorem mem_axis : u ∈ W.axis e (T.probe ν) x f i ↔ ∀ p, ∃ ψ ∈ W.Γ f (x + base T e p f i) (Pi.single (e i) 1) (ν ^ 2 * T.degree f i) (ν * twist T p f i),
    ∀ j, ψ (spot (τ f) (T.grid f j.1) j.2) = u (update p (f, i) j) := by
  refine (Submodule.mem_iInf _).trans (forall_congr' fun p => exists_congr fun ψ => and_congr (SetLike.ext_iff.1 (congrArg₂ _ ?_ ?_) ψ) funext_iff)
  · simp [Test.degree]
  · have := NeZero.ne (ν : ℂ)
    simp only [twist]; push_cast; field_simp

theorem read_axis (h : v ∈ (mean ν W).axis (vectors W Φ) T e f i) :
    (fun p => whole T p • (v fun q => (p q).1).1 (pt τ (x + place T e p))) ∈ W.axis e (T.probe ν) x f i := mem_axis.2 fun p => by
  obtain ⟨φ, m, k⟩ := (Invariant.mem_code ..).1 ((Submodule.mem_iInf _).1 h fun q => (p q).1)
  obtain ⟨g, s, -, w⟩ := whole_update T p f i
  obtain ⟨ψ, m, l⟩ := exists_read ((mean ν W).mul s m) (x + base T e p f i)
  refine ⟨ψ, m, fun j => ?_⟩
  rw [l, w, place_update, k, add_assoc, mul_smul, show (fun q => (update p (f, i) j q).1) = _ from comp_update Prod.fst ..]; rfl

theorem write_axis (h : u ∈ W.axis e (T.probe ν) x f i) (k : ∀ p, (v p).1 = ∑ ω : Bool × Bool → Fin ν × Fin ν,
    (whole T fun q => (p q, ω q))⁻¹ • delta τ (x + place T e fun q => (p q, ω q)) (u fun q => (p q, ω q))) :
    v ∈ (mean ν W).axis (vectors W Φ) T e f i := (Submodule.mem_iInf _).2 fun p => by
  change (fun j => (v (update p (f, i) j)).1) ∈ Submodule.map _ _
  have up (ω : _ → Fin ν × Fin ν) j a : (fun q => (update p (f, i) j q, update ω (f, i) a q)) = update (fun q => (p q, ω q)) (f, i) (j, a) :=
    funext (apply_update₂ (fun _ => Prod.mk) p ω _ _ _)
  simp only [fun p => (k p).trans (sum_eq_sum_update (f, i) _), up]
  rw [← Finset.sum_fn]
  refine sum_mem fun ω _ => ?_
  obtain ⟨ψ, m, l⟩ := mem_axis.1 h fun q => (p q, ω q)
  obtain ⟨g, -, s, w⟩ := whole_update T (fun q => (p q, ω q)) f i
  refine ⟨_, mem_cast ((mean ν W).mul s (write_mem m)) (add_zero _) (add_neg_cancel_right ..) fun _ => rfl, funext fun j => ?_⟩
  simp only [LinearMap.funLeft_apply, fibreMean_eq, smul_sum, w, place_update, ← l, mul_inv_rev, mul_smul, add_assoc]

theorem Window.value_le [HasDim R] [EmbedsInFiniteFree R V] {r b : ℝ} (w : Window ι τ ν P) (rank : Even W P r)
    (holds : ∀ p : Bool × Bool → Fin T.side, w.Holds (∑ q, along q.1 (Pi.single (e q.2) 1) (T.grid q.1 (p q))))
    (bound : 𝔼 x : w.A, W.value e (T.probe ν) x.1.lift ≤ r * ν ^ 8 * b) :
    (mean ν W).value (vectors W w.Φ) T e ≤ (Nat.card (Bool × Bool → Fin T.side) * w.gap + b) * realDim (vectors W w.Φ) := by
  have cyc : Cycle τ ν fun ω : Bool × Bool → Fin ν × Fin ν => ∑ q, along q.1 (Pi.single (e q.2) 1) (spot (τ q.1) 0 (ω q)) := by
    refine ⟨fun _ _ => by simp only [map_sum, Pi.add_apply, pt_spot_add, sum_add_distrib], by simp [smul_sum, smul_pt_spot], fun ω h => funext fun ⟨f, i⟩ => ?_⟩
    refine eq_zero_of_spot (σ := τ f) isCoprime_one_right ?_
    simpa [Finset.sum_apply, along_apply, Fintype.sum_prod_type, Pi.single_apply, -Fintype.univ_bool] using h f (e i)
  refine w.excess_le rank cyc holds (fun p ω => place T e fun q => (p q, ω q))
    (fun p ω => by rw [smul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => along_spot _) (Equiv.arrowProdEquivProdArrow ..).symm
    (fun p ω => whole T fun q => (p q, ω q)) (by simp [whole, half, joint])
    (fun x => W.axis e (T.probe ν) x.1.lift true false ⊔ W.axis e (T.probe ν) x.1.lift false true)
    (fun x => W.axis e (T.probe ν) x.1.lift true true ⊓ W.axis e (T.probe ν) x.1.lift false false) (fun x _ m => ?_) (fun x u m p ω => ?_)
    (fun x u m v k => ⟨write_axis m.1 k, write_axis m.2 k⟩) (bound.trans_eq (by simp [← sq, ← pow_mul]))
  · obtain ⟨v, a, v', b, rfl⟩ := Submodule.mem_sup.1 m
    exact ⟨_, Submodule.add_mem_sup (read_axis a) (read_axis b), fun _ _ => (smul_add ..).symm⟩
  · obtain ⟨ψ, m, l⟩ := mem_axis.1 m.1 fun q => (p q, ω q)
    have := W.mem_fibre (spot (τ true) (T.grid true (p (true, true))) (ω (true, true))) m
    rwa [l (_, _), add_assoc, ← place_update T e _ _ _ (_, _), update_eq_self _ fun q => (p q, ω q)] at this
