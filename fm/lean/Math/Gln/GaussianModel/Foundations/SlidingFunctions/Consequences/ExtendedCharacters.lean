import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Purity.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Basic

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Set hiding unit
open Filter Topology Systems Matrix ComplexConjugate
open scoped Classical
open Motives (IsFrobMod inertia)
variable {G : Type} [Group G] [TopologicalSpace G] {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ p : ℕ} [Fact ℓ.Prime]
  {H H' : Subgroup GalQ} {f f' u u' : GalQ → ℂ} {φ φ' : G → ℂ} {w w' : ℤ} {g : G}

theorem radius_mul (h : p.Prime) : (radius p (w + w') : ℂ) = radius p w * radius p w' := by
  simp [radius, add_div, Real.rpow_add (Nat.cast_pos.2 h.pos)]

theorem radius_positive (h : p.Prime) (w) : 0 < radius p w := Real.rpow_pos_of_pos (mod_cast h.pos) _

theorem radius_even (j : ℤ) : (radius p (2 * j) : ℂ) = p ^ j := by simp [radius]

def matrices {n : ℕ} (π : G →ₜ* unitaryGroup (Fin n) ℂ) : G →* Matrix (Fin n) (Fin n) ℂ := (Submonoid.subtype _).comp π.toMonoidHom

@[simp] theorem matrices_apply {n : ℕ} (π : G →ₜ* unitaryGroup (Fin n) ℂ) : matrices π g = π g := rfl

theorem continuous_extend [IsTopologicalGroup G] {H : Subgroup G} (o : IsOpen (H : Set G)) (z : ∀ g ∉ H, φ g = 0) (c : Continuous fun g : H => φ g) :
    Continuous φ := continuous_iff_continuousAt.2 fun g => by
  by_cases m : g ∈ H
  exacts [(continuousOn_iff_continuous_domRestrict.2 c).continuousAt (o.mem_nhds m),
    EventuallyEq.continuousAt (eventually_of_mem ((H.isClosed_of_isOpen o).compl_mem_nhds m) z)]

namespace Lift
variable (𝒢 : Lift G) (ι : ℚ_[ℓ] →+* ℂ)

abbrev pre (H : Subgroup GalQ) : Subgroup G := H.comap 𝒢.galois.toMonoidHom

theorem isOpen_pre (o : IsOpen (H : Set GalQ)) : IsOpen (𝒢.pre H : Set G) := o.preimage 𝒢.galois.continuous

theorem index_pre : (𝒢.pre H).index = H.index := H.index_comap_of_surjective 𝒢.surjective

instance [h : H.FiniteIndex] : (𝒢.pre H).FiniteIndex := ⟨𝒢.index_pre ▸ h.1⟩

class IsDense : Prop where
  out (N : ℕ) : Dense {g | ∃ p ≥ N, p.Prime ∧ IsConj (𝒢.frob p) g}

class Carries : Prop where
  out {k : IntermediateField ℚ Qbar} [NumberField k] {S : System k ℓ} (U : Motive S ι) : ∃ π : 𝒢.above k →ₜ* unitaryGroup (Fin U.d) ℂ,
    𝒢.Matches U.ρ π ∧ IsIrreducible (matrices π) ∧ ∃ N : Subgroup GalQ, N ≤ k.fixingSubgroup ∧ IsPreconnected (char (matrices π) '' 𝒢.pre N)

def largePrimeFrobeniusFilter : Filter (ℕ × G) := comap Prod.fst atTop ⊓ 𝓟 {x | x.1.Prime ∧ IsConj (𝒢.frob x.1) x.2}

variable {𝒢 ι}

theorem eventually_frobs {P : ℕ × G → Prop} : (∀ᶠ x in 𝒢.largePrimeFrobeniusFilter, P x) ↔ ∀ᶠ p in atTop, p.Prime → ∀ g, IsConj (𝒢.frob p) g → P (p, g) := by
  rw [largePrimeFrobeniusFilter, eventually_inf_principal, eventually_comap]
  exact eventually_congr (.of_forall fun p => ⟨fun h a g b => h _ rfl ⟨a, b⟩, by rintro h ⟨_, g⟩ rfl m; exact h m.1 g m.2⟩)

theorem isFrobMod (h : p.Prime) (c : IsConj (𝒢.frob p) g) : IsFrobMod p (𝒢.galois g) := by
  obtain ⟨x, rfl⟩ := isConj_iff.1 c; simpa using IsFrobMod.conj (𝒢.isFrobenius h) (𝒢.galois x)

variable (𝒢) in
theorem large {Q : ℕ → Prop} (h : ∀ᶠ p in atTop, p.Prime → Q p) : ∀ᶠ x in 𝒢.largePrimeFrobeniusFilter, x.1.Prime ∧ Q x.1 ∧ IsFrobMod x.1 (𝒢.galois x.2) :=
  eventually_frobs.2 (h.mono fun _ h prime _ c => ⟨prime, h prime, isFrobMod prime c⟩)

variable (𝒢) in
theorem primes : ∀ᶠ x in 𝒢.largePrimeFrobeniusFilter, x.1.Prime := eventually_frobs.2 (.of_forall fun _ h _ _ => h)

theorem frobs_conj {P : ℕ × G → Prop} (h : ∀ᶠ x in 𝒢.largePrimeFrobeniusFilter, P x) : ∀ᶠ x in 𝒢.largePrimeFrobeniusFilter, ∀ g, P (x.1, g⁻¹ * x.2 * g) :=
  eventually_frobs.2 ((eventually_frobs.1 h).mono fun _ h prime _ c g => h prime _ (c.trans (isConj_iff.2 ⟨g⁻¹, by simp⟩)))

theorem at_frob {P : ℕ × G → Prop} (h : ∀ᶠ x in 𝒢.largePrimeFrobeniusFilter, P x) : ∀ᶠ p in atTop, p.Prime → P (p, 𝒢.frob p) :=
  (eventually_frobs.1 h).mono fun _ h prime => h prime _ (.refl _)

def graded (x : ℕ × G) : (ℤ →₀ C(G, ℂ)) →+ ℂ := Finsupp.liftAddHom fun w => .mk' (fun φ => radius x.1 w * φ x.2) fun _ _ => mul_add ..

omit [Group G] in
@[simp] theorem graded_single (x : ℕ × G) (φ) : graded x (.single w φ) = radius x.1 w * φ x.2 := Finsupp.liftAddHom_apply_single ..

theorem graded_injective [𝒢.IsDense] {Φ Ψ} (h : ∀ᶠ x in 𝒢.largePrimeFrobeniusFilter, graded x Φ = graded x Ψ) : Φ = Ψ := by
  simp only [← sub_eq_zero (a := graded _ Φ), ← map_sub] at h
  rw [← sub_eq_zero]; generalize Φ - Ψ = Φ at h; by_contra ne
  obtain ⟨w, m, top⟩ := Φ.support.exists_max_image id (Finsupp.support_nonempty_iff.2 ne)
  refine Finsupp.mem_support_iff.1 m (ContinuousMap.ext fun g => ?_)
  have : (𝒢.largePrimeFrobeniusFilter ⊓ comap Prod.snd (𝓝 g)).NeBot := inf_neBot_iff.2 fun s a t ⟨V, n, sub⟩ => by
    obtain ⟨N, h⟩ := eventually_atTop.1 (eventually_frobs.1 a)
    obtain ⟨x, ⟨p, l, prime, c⟩, i⟩ := (IsDense.out (𝒢 := 𝒢) N).inter_nhds_nonempty n
    exact ⟨(p, x), h p l prime x c, sub i⟩
  have lim (v) (i : v ∈ Φ.support) : Tendsto (fun p : ℕ => (radius p (v - w) : ℂ)) atTop (𝓝 (if v = w then 1 else 0)) := by
    split_ifs with e
    · simp [e, radius]
    have l : (v : ℝ) < w := mod_cast (top v i).lt_of_ne e
    simpa [radius, ← neg_div] using ((tendsto_rpow_neg_atTop (half_pos (sub_pos.2 l))).comp tendsto_natCast_atTop_atTop).ofReal
  have T := tendsto_finsetSum (x := 𝒢.largePrimeFrobeniusFilter ⊓ comap Prod.snd (𝓝 g)) Φ.support fun v i =>
    ((lim v i).comp (tendsto_inf_left (tendsto_inf_left tendsto_comap))).mul (((Φ v).continuous.tendsto g).comp (tendsto_inf_right tendsto_comap))
  refine Eq.trans (by simp [Finsupp.mem_support_iff.1 m]) (tendsto_nhds_unique_of_eventuallyEq T (tendsto_const_nhds (x := 0)) (.filter_mono ?_ inf_le_left))
  filter_upwards [h, 𝒢.primes] with x (h : ∑ v ∈ _, radius x.1 v * Φ v x.2 = 0) prime
  simp only [Function.comp, sub_eq_neg_add, radius_mul prime, mul_assoc, ← Finset.mul_sum, h, mul_zero]

variable (𝒢) in
theorem induce_comp [H.FiniteIndex] (c : f ∈ classes ℂ H) : induce H ⊤ f (𝒢.galois g) = induce (𝒢.pre H) ⊤ (f ∘ 𝒢.galois) g := by
  choose r hr uniq using fun σ => existsUnique_reps (relIndex_ne_zero H ⊤) (Subgroup.mem_top σ)
  have up (x : G) := existsUnique_reps (relIndex_ne_zero (𝒢.pre H) ⊤) (Subgroup.mem_top x)
  rw [induce_apply, induce_apply]
  refine (Finset.sum_nbij (fun x => r (𝒢.galois x)) (fun x _ => (hr _).1) (fun x a y b e => (up y).unique ⟨a, ?_⟩ ⟨b, by simp⟩) (fun σ m => ?_) fun x _ => ?_).symm
  · simpa [show r _ = r _ from e, mul_assoc] using H.mul_mem (H.inv_mem (hr (𝒢.galois x)).2) (hr (𝒢.galois y)).2
  · obtain ⟨y, rfl⟩ := 𝒢.surjective σ
    obtain ⟨x, a, b⟩ := (up y).exists
    exact ⟨x, a, (uniq _ _ ⟨m, by simpa using H.inv_mem b⟩).symm⟩
  · simpa [conjugate, mul_assoc] using congrFun (conjugate_of_mem c (hr (𝒢.galois x)).2) ((r (𝒢.galois x))⁻¹ * 𝒢.galois g * r (𝒢.galois x))

variable (𝒢) in
structure Gives (H : Subgroup GalQ) (f : GalQ → ℂ) (w : ℤ) (φ : G → ℂ) : Prop where
  isChar : IsChar (𝒢.pre H) φ
  continuous : Continuous φ
  eq : ∀ᶠ x in 𝒢.largePrimeFrobeniusFilter, ∀ j : ℕ, f (𝒢.galois x.2 ^ j) = radius x.1 w ^ j * φ (x.2 ^ j)

namespace Gives

theorem unique [𝒢.IsDense] (h : 𝒢.Gives H f w φ) (k : 𝒢.Gives H' f w' φ') : φ = φ' ∧ (φ ≠ 0 → w = w') := by
  obtain ⟨e, c⟩ | ⟨a, b⟩ := (Finsupp.single_eq_single_iff ..).1 <| graded_injective (Φ := .single w ⟨φ, h.2⟩) (Ψ := .single w' ⟨φ', k.2⟩) <|
    (h.eq.and k.eq).mono fun x e => by simpa using (e.1 1).symm.trans (e.2 1)
  exacts [⟨congr(⇑$c), fun _ => e⟩, ⟨congr(⇑$(a.trans b.symm)), absurd congr(⇑$a)⟩]

theorem mul (h : 𝒢.Gives H f w φ) (k : 𝒢.Gives H f' w' φ') : 𝒢.Gives H (f * f') (w + w') (φ * φ') := ⟨h.1.mul k.1, h.2.mul k.2, by
  filter_upwards [h.eq, k.eq, 𝒢.primes] with x h k prime j; simp only [Pi.mul_apply, h, k, radius_mul prime]; ring⟩

variable (ι) in
theorem twist [Calculus] (h : 𝒢.Gives H f w φ) (j : ℤ) : 𝒢.Gives H (⇑(cycloPow ι j) * f) (2 * j + w) φ := ⟨h.1, h.2, by
  filter_upwards [h.eq, 𝒢.large ((eventually_ne_atTop ℓ).mono fun _ h _ => h)] with x h ⟨prime, ne, m⟩ i
  rw [Pi.mul_apply, h, map_pow, cycloPow_apply, Operations.cyclo_frob prime ne m, radius_mul prime, radius_even]; ring⟩

variable [IsTopologicalGroup G]

variable (𝒢) in
protected theorem unit (o : IsOpen (H : Set GalQ)) : 𝒢.Gives H (unit H) 0 (unit (𝒢.pre H)) :=
  have e : (unit (𝒢.pre H) : G → ℂ) = unit H ∘ 𝒢.galois := by ext; simp [unit_apply]
  ⟨isChar_unit, e ▸ (continuous_unit o).comp 𝒢.galois.continuous, by simp [radius, e]⟩

theorem restrict (h : 𝒢.Gives ⊤ f w φ) (o : IsOpen (H : Set GalQ)) : 𝒢.Gives H (unit H * f) w (unit (𝒢.pre H) * φ) :=
  ⟨h.1.restrict le_top, (Gives.unit 𝒢 o).2.mul h.2, h.eq.mono fun x h j => by simp [unit_apply, h]⟩

protected theorem induce [H.FiniteIndex] (h : 𝒢.Gives H f w φ) (c : IsChar H f) : 𝒢.Gives ⊤ (induce H ⊤ f) w (induce (𝒢.pre H) ⊤ φ) := by
  refine ⟨h.1.induce le_top, (continuous_finsetSum _ fun g _ => h.2.comp (by fun_prop)).congr fun _ => induce_apply.symm, (frobs_conj h.eq).mono fun x h j => ?_⟩
  rw [← map_pow, 𝒢.induce_comp c.mem_classes, induce_apply, induce_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have : (g⁻¹ * x.2 * g) ^ j = g⁻¹ * x.2 ^ j * g := by simpa using conj_pow (a := g⁻¹) (b := x.2) (i := j)
  simpa only [← map_pow, this, Function.comp] using h g j

end Gives

variable [IsTopologicalGroup G] [Calculus] [Weights] {S : System k ℓ}

theorem Matches.gives {U : Motive S ι} {n} {π : 𝒢.above k →ₜ* unitaryGroup (Fin n) ℂ} (h : 𝒢.Matches U.ρ π) (pure : OfWeight U.char w) :
    𝒢.Gives k.fixingSubgroup U.char w (char (matrices π)) := by
  refine ⟨isChar_char (matrices π), continuous_extend (H := 𝒢.above k) (𝒢.isOpen_pre k.fixingSubgroup_isOpen) (fun _ => char_of_notMem _)
    (by simp only [char_coe, matrices_apply]; fun_prop), eventually_frobs.2 ?_⟩
  filter_upwards [h, Links.eventually_good (S := S)] with p h good prime g c j
  rw [← map_pow]
  by_cases m : g ^ j ∈ 𝒢.above k
  swap; rw [char_of_notMem _ m, Motive.char, char_of_notMem (σ := 𝒢.galois _) _ m, mul_zero]
  have norm := PureSystem.norm_eigen (j := j) U.char_mem pure (good prime) (isFrobMod prime c) (by rwa [← map_pow])
  rw [← map_pow, show eigen U.char (𝒢.galois (g ^ j)) = _ from eigen_char U.ρ ⟨_, m⟩] at norm
  rw [char_of_mem _ m, Motive.char, char_of_mem (σ := 𝒢.galois _) _ m, trace_eq_sum_roots_charpoly, trace_eq_sum_roots_charpoly, matrices_apply,
    h prime j _ (c.pow j), angles, ← Multiset.sum_map_mul_left, Multiset.map_congr rfl (g := id), Multiset.map_id]
  intro z i
  rw [norm z i, Complex.ofReal_pow]; exact mul_div_cancel₀ z (pow_ne_zero _ (mod_cast (radius_positive prime w).ne'))

variable (𝒢) in
theorem exists_gives [𝒢.Carries ι] (h : IsMotive ι H u) : ∃ w φ, 𝒢.Gives H u w φ ∧ IsIrr (𝒢.pre H) φ ∧ OfWeight u w ∧ 0 ≤ w := by
  obtain ⟨w, pos, pure⟩ := PureMotives.exists_weight h
  obtain ⟨f, ⟨k, _, S, rfl, rfl⟩, m⟩ := h
  obtain ⟨U, rfl⟩ := Links.mem_pieces.1 m
  obtain ⟨π, h, irr, -⟩ := Carries.out (𝒢 := 𝒢) U
  exact ⟨w, _, h.gives pure, ⟨_, matrices π, irr, rfl⟩, pure, pos⟩

theorem Gives.eq_iff [𝒢.IsDense] [𝒢.Carries ι] (h : 𝒢.Gives H u w φ) (k : 𝒢.Gives H u' w' φ') (m : IsMotive ι H u) (m' : IsMotive ι H u') :
    φ = φ' ↔ ∃ j, u' = ⇑(cycloPow ι j) * u := by
  refine ⟨?_, fun ⟨j, e⟩ => ((h.twist ι j).unique (e ▸ k)).1⟩
  rintro rfl
  have := m.finiteIndex
  have pure {u w} (h : 𝒢.Gives H u w φ) (m : IsMotive ι H u) : OfWeight u w := by
    obtain ⟨_, _, k, irr, pure, -⟩ := 𝒢.exists_gives m; exact (k.unique h).2 irr.ne_zero ▸ pure
  have mean {v n} (k : 𝒢.Gives H v n φ) (i : IsMotive ι H v) := (PureMotives.mean_mul m i (pure h m) (pure k i)).congr
    (b := fun p => induce (𝒢.pre H) ⊤ (φ * conj φ) (𝒢.frob p)) <| by
      have c := m.isChar.mul (i.isChar.map conj)
      filter_upwards [Motives.eventually_primes_iff.2 (at_frob ((frobs_conj (h.eq.and k.eq)).and
        ((𝒢.large m.eventually_good).and (𝒢.large i.eventually_good))))] with p ⟨e, ⟨_, a, f⟩, _, b, _⟩
      have := ((a.mul (b.comp conj)).induce (H := H) (H' := ⊤)).frob_pow (c.induce le_top).mem_classes (isFrobenius_frobOf p.2).mod f 1
      rw [pow_one, pow_one, 𝒢.induce_comp c.mem_classes] at this
      refine div_eq_of_eq_mul (mod_cast (radius_positive p.2 _).ne') (this.trans ?_)
      rw [induce_apply, induce_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      have e := And.intro ((e g).1 1) ((e g).2 1)
      simp only [pow_one] at e
      simp only [Function.comp, Pi.mul_apply, e, radius_mul p.2]; simp; ring
  have := (mean h m).unique (mean k m')
  rw [ite_eq_left ⟨0, by simp⟩] at this
  obtain ⟨j, e⟩ : Twists ι u u' := by_contra fun n => by simp [n] at this
  exact ⟨j, e.trans (mul_comm ..)⟩

end GaussianFoundations.SlidingFunctions.Consequences.Lift
