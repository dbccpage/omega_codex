import Gln.GaussianModel.QuaternionForms.GlobalCurve.Chart.Theorems
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Chart.CrossingBounds.JetLattice

noncomputable section
namespace QuaternionForms.Global.Charts.Bounds
open GaussianFoundations.Laurent Set Function Filter MeasureTheory MulOpposite Polys Gauge.Build
open GaussianFoundations (Flow)
open scoped ENNReal PowerSeries Pointwise
open PowerSeries (C)
variable {L E M N N' : Type} [CField L] [OpField E] {Z : Flow} {α : Translations L Z} {κ : Measure Z} {T : Kernels α} {b : Entire L} {g : 𝔖}
  {γ : Type*} [MulAction 𝔖 γ] {z : γ} [AddCommGroup M] [Module Eᵐᵒᵖ M] [AddCommGroup N] [Module E⟦X⟧ᵐᵒᵖ N] [AddCommGroup N'] [Module E⟦X⟧ᵐᵒᵖ N']

theorem exists_swap {ι : Type} [Countable ι] [Nonempty ι] (x : ι → Entire L) {f f' : Frame} (h : g • f = f) (k : g • f' = f') :
    ∃ θ : (Const L)ˣ, θ.1 ⫫ f ∧ θ.1 ⫫ f' ∧ ∀ i, (entire L).ofConst θ * x i = g • x i * (entire L).ofConst θ := by
  obtain ⟨n, s⟩ := exists_surjective_nat ι
  obtain ⟨_, ⟨θ, rfl⟩, l, e⟩ := (entire L).serves g (range f ∪ range f') (x ∘ n) ((countable_range _).union (countable_range _))
    (by rintro _ (⟨n, rfl⟩ | ⟨n, rfl⟩); exacts [Frame.smul_eq_iff.1 h n, Frame.smul_eq_iff.1 k n])
  exact ⟨θ, apart_frame_iff.2 (l.mono (by simp)), apart_frame_iff.2 (l.mono (by simp)), s.forall.2 e⟩

theorem corank_eq_of_conj {s t θ : E⟦X⟧} (u : IsUnit θ) (e : θ * s = t * θ) : SRk ⊤ (img t) = SRk ⊤ (img s) := by
  rw [← SRk.map_eq (f := DistribSMul.toLinearMap E⟦X⟧ᵐᵒᵖ E⟦X⟧ θ) u.mul_right_injective ⊤ (img s), ← img_one]
  change _ = SRk (θ • img 1) (θ • img s)
  rw [smul_img, smul_img, e, img_mul_unit u, mul_one, img_unit u, img_one]

theorem seriesRank_smul (g : 𝔖) (s : E⟦X⟧) : SRk ⊤ (img (g • s)) = SRk ⊤ (img s) :=
  let ⟨_, u, _, e⟩ := HasConst.serves E⟦X⟧ g ∅ (fun _ => s) (by simp) (by simp); corank_eq_of_conj u (e 0)

theorem corank_act_smul {A : Type} [NRing A] [HasConst A] (χ : Act A E⟦X⟧) [χ.Unital] (g : 𝔖) (a : A) : SRk ⊤ (img (χ (g • a))) = SRk ⊤ (img (χ a)) :=
  let ⟨_, u, _, e⟩ := HasConst.serves A g ∅ (fun _ => a) (by simp) (by simp); corank_eq_of_conj (u.map χ.toRingHom) (by simpa using congrArg χ (e 0))

theorem seriesRank_mul_le₂ (a s t : E⟦X⟧) : SRk (img (a * s)) (img (a * t)) ≤ SRk (img s) (img t) := by simpa using SRk.smul_le a (img s) (img t)

abbrev dn (Y : Submodule E⟦X⟧ᵐᵒᵖ N) := Y.comap (up (C (R := E)).op)

theorem seriesRank_eq_rankGauge (X Y : Submodule E⟦X⟧ᵐᵒᵖ N) : SRk X Y = Rk (dn X) (dn Y) := rfl

def toDn (f : M →ₛₗ[(C (R := E)).op] N) : M →ₗ[Eᵐᵒᵖ] Down (C (R := E)).op N := ⟨f.toAddHom, f.map_smulₛₗ⟩

def IsLimitOfCombinations (s : Set N) (Y : Submodule E⟦X⟧ᵐᵒᵖ N) (x : N) : Prop := 
  (x : Down (C (R := E)).op N) ∈ Rk.closure (.span Eᵐᵒᵖ (up (C (R := E)).op ⁻¹' s) ⊔ dn Y)

variable {s t : Set N} {X Y : Submodule E⟦X⟧ᵐᵒᵖ N} {x y : N}

theorem isLimitOfCombinations_iff {x : Down (C (R := E)).op N} : IsLimitOfCombinations s Y (up _ x) ↔ x ∈ Rk.closure (.span Eᵐᵒᵖ (up (C (R := E)).op ⁻¹' s) ⊔ dn Y) := .rfl

namespace IsLimitOfCombinations

theorem of_mem (m : x ∈ s) : IsLimitOfCombinations s Y x := isLimitOfCombinations_iff.2 (Rk.le_closure _ (Submodule.mem_sup_left (Submodule.subset_span m)))
theorem of_ideal (m : x ∈ Y) : IsLimitOfCombinations s Y x := isLimitOfCombinations_iff.2 (Rk.le_closure _ (Submodule.mem_sup_right m))
theorem add (h : IsLimitOfCombinations s Y x) (k : IsLimitOfCombinations s Y y) : IsLimitOfCombinations s Y (x + y) := isLimitOfCombinations_iff.2 (add_mem (isLimitOfCombinations_iff.1 h) (isLimitOfCombinations_iff.1 k))
theorem mul (h : IsLimitOfCombinations s Y x) (a : E) : IsLimitOfCombinations s Y (op (C a) • x) := isLimitOfCombinations_iff.2 (Submodule.smul_mem _ (op a) (isLimitOfCombinations_iff.1 h))

theorem sum {ι : Type*} {I : Finset ι} {x : ι → N} (h : ∀ i ∈ I, IsLimitOfCombinations s Y (x i)) : IsLimitOfCombinations s Y (∑ i ∈ I, x i) :=
  Finset.sum_induction _ _ (fun _ _ => add) (of_ideal Y.zero_mem) h

theorem of_near (h : ∀ ε > 0, ∃ p : E, ‖1 - p‖ < ε ∧ IsLimitOfCombinations s Y (op (C p) • x)) : IsLimitOfCombinations s Y x := by
  refine isLimitOfCombinations_iff.2 (Rk.closed_closure _ (le_zero_iff.1 (ENNReal.le_of_forall_pos_le_add fun ε o _ => ?_)) (Submodule.mem_span_singleton_self _))
  obtain ⟨p, l, m⟩ := h ε o
  refine (Bezout.Rk_span_le (a := p) (isLimitOfCombinations_iff.1 m)).trans ?_
  simpa using (norm_sub_norm_le 1 p).trans l.le

theorem map {t : Set N'} {Y' : Submodule E⟦X⟧ᵐᵒᵖ N'} (h : IsLimitOfCombinations s Y x) (f : N →ₗ[E⟦X⟧ᵐᵒᵖ] N') (k : ∀ y ∈ s, IsLimitOfCombinations t Y' (f y)) (l : ∀ y ∈ Y, f y ∈ Y') :
    IsLimitOfCombinations t Y' (f x) := by
  refine isLimitOfCombinations_iff.2 (((Rk.closed_closure _).comap (toDn (f.comp (up _)))).closure_eq.le (Rk.closure_mono ?_ (isLimitOfCombinations_iff.1 h)))
  exact sup_le (Submodule.span_le.2 fun y m => isLimitOfCombinations_iff.1 (k y m)) fun y m => isLimitOfCombinations_iff.1 (of_ideal (l y m))

theorem rk_eq {f : M →ₛₗ[(C (R := E)).op] N} {V : Submodule Eᵐᵒᵖ M} (h : ∀ x ∈ X, IsLimitOfCombinations (f '' V) Y x) : Rk (dn X) (V.map (toDn f) ⊔ dn Y) = 0 :=
  Rk.le_closure_iff.1 fun x m => (V.map (toDn f)).span_eq ▸ isLimitOfCombinations_iff.1 (h x m)

theorem seriesRank_le_of_dense {f : M →ₛₗ[(C (R := E)).op] N} {V : Submodule Eᵐᵒᵖ M} (h : ∀ x ∈ X, IsLimitOfCombinations (f '' V) Y x) : SRk X Y ≤ Rk V (Y.comap f) := by
  grw [seriesRank_eq_rankGauge, Rk.triangle _ (V.map (toDn f) ⊔ dn Y), rk_eq h, zero_add, Rk.sup_self, Rk.map_left]; rfl

end IsLimitOfCombinations

theorem rk_comap_le (f : M →ₛₗ[(C (R := E)).op] N) {V : Submodule Eᵐᵒᵖ M} (h : ∀ v ∈ V, f v ∈ X) : Rk V (Y.comap f) ≤ SRk X Y :=
  (Rk.map_left (toDn f) V (dn Y)).ge.trans (Rk.mono_left (X' := dn X) (Submodule.map_le_iff_le_comap.2 h))

theorem mul_mem_pow (a : E⟦X⟧) {n : ℕ} : ∀ s ∈ img (.X ^ n : E⟦X⟧), a * s ∈ img (.X ^ n) := (PowerSeries.commute_X_pow a n).mem_stab

theorem seriesRank_X_pow (n : ℕ) : SRk ⊤ (img (.X ^ n : E⟦X⟧)) = n := by simpa using seriesRank_C_X_pow (N := n) (1 : E)

attribute [local simp high] cs_apply

def expand (X : Expansion T b) : Poly (Const L) →ₛₗ[(C (R := Const L)).op] (Const L)⟦X⟧ := row (cs L) X.π

theorem expand_eq (X : Expansion T b) (φ) : expand X φ = row (cs L) X.π φ := rfl
theorem act_apart (X : Expansion T b) (h : z ⫫ T.frame) (k : z ⫫ X.extra) : z ⫫ X.act := (h.symm.of₂ k.symm fun _ a b => (X.fixed a b).1).symm
theorem pi_apart (X : Expansion T b) (h : z ⫫ T.frame) (k : z ⫫ X.extra) (n) : z ⫫ X.π n := ((h.symm.of₂ k.symm fun _ a b => (X.fixed a b).2).apply n).symm

theorem expand_left (X : Expansion T b) {a : Const L} (h : a ⫫ T.frame) (k : a ⫫ X.extra) (φ) : expand X (a • φ) = C a * expand X φ := by
  simp [expand_eq, row_left, mul_row, (Series.C_apart₁ (pi_apart X h k _)).comm.eq]

theorem expand_scale (X : Expansion T b) (φ) : expand X (X.q • φ) = expand X φ := by simp [expand_eq, row_left, X.scale]

theorem isLimitOfCombinations_range_series (X : Expansion T b) (c : Const L →ₒ E) (n : ℕ) (x : E⟦X⟧) : IsLimitOfCombinations (range fun m => c.toNHom.series (X.π m)) (img (.X ^ n : E⟦X⟧)) x := by
  have sub {s} {x y : E⟦X⟧} (d : .X ^ n ∣ x - y) (h : IsLimitOfCombinations s (img (.X ^ n : E⟦X⟧)) y) : IsLimitOfCombinations s (img (.X ^ n : E⟦X⟧)) x := by
    rw [← sub_add_cancel x y]; exact .add (.of_ideal (mem_img.2 d)) h
  refine sub (y := ∑ i ∈ .range n, op (C (x.coeff i)) • .X ^ i) (PowerSeries.X_pow_dvd_iff.2 fun m l => by simp [PowerSeries.coeff_X_pow, l])
    (.sum fun i _ => .mul (.of_near fun ε o => ?_) _)
  obtain ⟨φ, p, l, d⟩ := X.dense (.X ^ i) n o
  refine ⟨c p, by rwa [← map_one c, ← map_sub, c.rank_map], sub ?_ (.sum (I := φ.support) fun m _ => (IsLimitOfCombinations.of_mem (mem_range_self m)).mul (c (φ m)))⟩
  simpa [row_apply, Finsupp.sum] using map_dvd c.toNHom.series d

theorem isLimitOfCombinations_range_expand (X : Expansion T b) (n : ℕ) (x) : IsLimitOfCombinations (range (expand X)) (img (.X ^ n : (Const L)⟦X⟧)) x :=
  (isLimitOfCombinations_range_series X (.id _) n x).map .id (forall_mem_range.2 fun m => .of_mem ⟨.single m 1, by ext1; simp [expand_eq]⟩) fun _ => id

theorem isLimitOfCombinations_image_iInf_dom (R : Rules α κ) (X : Expansion R.T b) {m} {a : Fin (m + 1) → Entire L} (t : ∀ i, (a i : L) ∈ R.tame) (p : a ⫫ R.frame) (q : a ⫫ X.extra)
    (n : ℕ) (x) : IsLimitOfCombinations (expand X '' ↑(⨅ i, R.T.dom (a i))) (img (.X ^ n : (Const L)⟦X⟧)) x := by
  let K := (img (.X ^ n)).comap (expand X)
  let H (a : Fin (m + 1) → Entire L) := (⨅ i, R.T.dom (a i)) ⊔ K
  have key (k : ℕ) : ∃ (l : ℕ) (b : Fin l → L) (Y : _), (∀ i, b i ∈ R.tame ∧ b i ⫫ R.frame) ∧ ⨅ i, R.T.dom (b i) ≤ Y ∧ K ≤ Y ∧ k * Rk ⊤ (H a) ≤ Rk ⊤ Y := by
    induction k with
    | zero => exact ⟨0, Fin.elim0, ⊤, by simp⟩
    | succ k ih =>
      obtain ⟨l, b, Y, h, le, ker, r⟩ := ih
      obtain ⟨g, f, d⟩ := (apart_prod.2 ⟨p, q⟩).exists_away (R.frame, b)
      simp only [Prod.smul_mk, Prod.mk.injEq, apart_prod] at f d
      obtain ⟨θ, p₁, p₂, e⟩ := exists_swap (g • a) (inv_smul_eq_iff.2 f.1.symm) (inv_smul_eq_iff.2 f.2.symm)
      have copy : Rk ⊤ (H a) ≤ Rk ⊤ (H (g • a)) := by
        refine (Rk.comap_eq (f := DistribSMul.toLinearMap _ _ θ.1) (MulAction.surjective θ) ⊤ _).ge.trans (Rk.anti_right (sup_le ?_ ?_)) <;> intro φ m
        · refine Submodule.mem_sup_left (Submodule.mem_iInf _ |>.2 fun i => ?_)
          obtain ⟨ψ, h⟩ := mem_dom.1 ((Submodule.mem_iInf _).1 m i)
          have := congrArg CSubring.Ty.val (e i)
          simp at this
          exact mem_dom.2 ⟨θ.1 • ψ, (congrArg R.T.Vanishes (by ext; simp [mul_sub, ← mul_assoc, this])).mp (h.mul (Const.coe_apart p₁))⟩
        · exact Submodule.mem_sup_right (show expand X (θ.1 • φ) ∈ img _ from expand_left X p₁ p₂ φ ▸ mul_mem_pow _ _ m)
      have zero : Rk ⊤ (H (g • a) ⊔ Y) = 0 := le_zero_iff.1 <| (Rk.anti_right (sup_le_sup le_sup_left le)).trans
        (R.hidden (by simpa) (fun i => (h i).1) d.1 (GaussianFoundations.Laurent.pi_apart.2 fun i => (h i).2) d.2).le
      refine ⟨_, Fin.append (fun i => ((g • a) i : L)) b, H (g • a) ⊓ Y, Fin.addCases (fun i => ?_) (by simpa using h),
        le_inf (le_sup_of_le_left (iInf_mono' fun i => ⟨i.castAdd _, by simp⟩)) (le.trans' (iInf_mono' fun i => ⟨i.natAdd _, by simp⟩)), le_inf le_sup_right ker, ?_⟩
      · have := Rk.sup_add_inf_right (X := H (g • a)) (Y := Y) le_top
        rw [zero, zero_add] at this
        grw [this, ← r, ← copy]; simp [add_mul, add_comm]
      · rw [Fin.append_left]; exact ⟨by simpa using t i, CSubring.Ty.coe_apart (d.1.apply i)⟩
  have zero : Rk ⊤ (H a) = 0 := by_contra fun z => by
    obtain ⟨k, l⟩ := ENNReal.exists_nat_mul_gt z (ENNReal.natCast_ne_top n)
    obtain ⟨-, -, Y, -, -, ker, r⟩ := key k
    exact l.not_ge (r.trans ((Rk.anti_right ker).trans ((rk_comap_le (X := ⊤) _ (by simp)).trans (seriesRank_X_pow n).le)))
  refine (isLimitOfCombinations_range_expand X n x).map .id (forall_mem_range.2 fun φ => isLimitOfCombinations_iff.2 ?_) fun _ => id
  refine (Rk.closure_comap (toDn (expand X)) _).le (Rk.closure_mono ?_ (Rk.le_closure_iff.2 zero (x := φ) trivial))
  exact sup_le (fun φ m => Submodule.mem_sup_left (Submodule.subset_span ⟨φ, m, rfl⟩)) fun _ m => Submodule.mem_sup_right m

end QuaternionForms.Global.Charts.Bounds
