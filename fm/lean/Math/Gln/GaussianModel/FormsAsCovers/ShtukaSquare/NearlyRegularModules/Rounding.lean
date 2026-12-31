import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.LowPart
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.Defs
import Gln.GaussianModel.AllRanks.Complexes.FiniteComplexCubes

noncomputable section
namespace FormsAsCovers.Blur.Letters
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Descent Grand Grand.GradedComplexes ZeroObject
open scoped ModuleCat.Algebra

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {G' B' S' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜']
  {r r' e b : ℕ} {𝔸 : Axes 𝒜 r} {𝔸' : Axes 𝒜' r'} {R : Type} [Ring R] [BigLength R] {c C : ℝ}

theorem Rounding.pull {P' : GradedModule₂ 𝒜' R → Prop} (o : Rounding 𝔸' P' e b C) (l : 1 ≤ c) (Ψ : GradedModule₂ 𝒜 R ⥤ GradedModule₂ 𝒜' R) [Ψ.Additive]
    (Φ : 𝔸'.Large R ⥤ 𝔸.Large R) [Φ.CommShift ℤ] [Φ.IsTriangulated] {P : GradedModule₂ 𝒜 R → Prop} {n : ℕ} (le : n ≤ c)
    (size : ∀ X, esize (Φ.obj X) ≤ n * esize X) (iso : ∀ M, Φ.obj ((𝔸'.of R).obj (Ψ.obj M)) ≅ (𝔸.of R).obj M)
    (exact : ∀ {T : ShortComplex _}, T.ShortExact → (T.map Ψ).ShortExact) (mem : ∀ {M}, P M → P' (Ψ.obj M))
    (regular : ∀ {M}, IsRegular 𝔸 M → IsRegular 𝔸' (Ψ.obj M)) (near : ∀ {M N η} {f : M ⟶ N}, IsNear 𝔸 b f η → IsNear 𝔸' b (Ψ.map f) (c * η))
    (killed : ∀ {M} {y : Subring.center B}, y.1 ∈ 𝒜 (e • 𝔸.h) → Killed y (e • 𝔸.h) M → ∃ y' : Subring.center B', y'.1 ∈ 𝒜' (e • 𝔸'.h) ∧
      Killed y' (e • 𝔸'.h) (Ψ.obj M) ∧ ∀ X : 𝔸'.Large R, X.times y' (e • 𝔸'.h) = 0 → (Φ.obj X).times y (e • 𝔸.h) = 0) :
    ∃ o' : Rounding 𝔸 P e b (c * c * C), ∀ M, o'.irr M = o.irr (Ψ.obj M) := by
  have : KeepsFin Φ := ⟨fun h => (size _).trans_lt (ENNReal.mul_lt_top (by simp) h)⟩
  have size X : ‖(FinPart.map Φ).obj X‖ ≤ c * ‖X‖ := le_trans ((ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) X.property.ne) (size X.obj)).trans
    (by simp [FinPart.norm_def])) (mul_le_mul_of_nonneg_right le X.norm_nonneg)
  have := o.one_le
  have c0 : 0 < c := by linarith
  refine ⟨⟨fun M => (FinPart.map Φ).obj (o.round (Ψ.obj M)), fun M => o.irr (Ψ.obj M), one_le_mul_of_one_le_of_one_le (by nlinarith) o.one_le,
    fun _ => o.nonneg _, fun m h => (o.regular (mem m) (regular h)).imp_right (.map (Φ.mapIso · ≪≫ iso _)), fun {M N η _} m n h => ?_, fun m n i => ?_,
    fun t x y z => o.ext (exact t) (mem x) (mem y) (mem z), fun {t} h => ?_, fun m d k => ?_⟩, fun _ => rfl⟩
  · obtain ⟨a, K, t, k⟩ := o.near (mem m) (mem n) (near h)
    have := h.nonneg; have := o.nonneg (Ψ.obj M); have := o.nonneg (Ψ.obj N)
    refine ⟨a.trans ((le_mul_of_one_le_left (by positivity) l).trans_eq (by ring)), _, t.map (FinPart.map Φ), ?_⟩
    grw [size, k, show c * η + o.irr (Ψ.obj M) + o.irr (Ψ.obj N) ≤ c * (η + o.irr (Ψ.obj M) + o.irr (Ψ.obj N)) by nlinarith]
    exact le_of_eq (by ring)
  · have := preservesBinaryBiproducts_of_preservesBiproducts Ψ
    exact o.sum (mem m) (mem n) (Ψ.mapIso i ≪≫ Ψ.mapBiprod ..)
  · obtain ⟨ρ, a, sub, sum⟩ := o.rank (t := fun E => c⁻¹ * t ((FinPart.map Φ).obj E)) ⟨(h.additive.comp (FinPart.map Φ)).const_mul _, fun E => by
      rw [abs_mul, abs_inv, abs_of_pos c0, inv_mul_le_iff₀ c0]; exact (h.bound _).trans (size _)⟩
    refine ⟨fun M => c * ρ (Ψ.obj M), fun M m => ?_, fun T t x y z =>
      (mul_le_mul_of_nonneg_left (sub _ (exact t) (mem x) (mem y) (mem z)) c0.le).trans_eq (mul_add ..), fun l m n i =>
        have := preservesBinaryBiproducts_of_preservesBiproducts Ψ
        (congrArg (c * ·) (sum (mem l) (mem m) (mem n) (Ψ.mapIso i ≪≫ Ψ.mapBiprod ..))).trans (mul_add ..)⟩
    have k := mul_le_mul_of_nonneg_left (a _ (mem m)) (abs_nonneg c)
    rw [← abs_mul, mul_sub, mul_inv_cancel_left₀ c0.ne', abs_of_pos c0] at k
    have := o.nonneg (Ψ.obj M)
    exact k.trans ((le_mul_of_one_le_left (by positivity) l).trans_eq (by ring))
  · obtain ⟨y', d, k, h⟩ := killed d k
    exact h _ (o.killed (mem m) d k)

variable [Algebra ℚ R] {x y : Unit → Subring.center B} {g : G}

omit [BigLength R] in
theorem sepMod_iff {M : GradedModule₂ 𝒜 R} : SepMod (.X : Polynomial ℚ) x y g M ↔ Killed (y ()) g M := by
  simp only [SepMod, Polynomial.aeval_X, exists_eq_left]
  exact ⟨fun h a b e => (h () a b e).symm.trans zero_comp, fun h _ a b e => zero_comp.trans (h a b e).symm⟩

theorem sep_iff {X : 𝔸.Large R} : Sep (.X : Polynomial ℚ) x y g X ↔ X.times (y ()) g = 0 := by
  simp only [GradedComplexes.Sep, Polynomial.aeval_X, exists_eq_left]
  exact ⟨fun h => (h ()).symm.trans zero_comp, fun h _ => zero_comp.trans h.symm⟩

variable (𝔸) in
def Whole (M : GradedModule₂ 𝒜 R) : Prop := IsFinite M ∧ ∀ a : ℤ, 0 ≤ a → IsIso ((𝔸.toH₀ R (a • 𝔸.h)).app M)

set_option maxHeartbeats 600000 in
theorem nonempty_rounding [NeZero r] {s : Scale r} {σ : Stability (𝔸.Mod R)} (st : Standard s σ) (b₀ : s.b₀ = 0)
    (turn : σ.Raises σ.toSlicing (FinPart.map (𝔸.twist R (-(e • 𝔸.h)))).obj π) :
    ∃ o : Rounding 𝔸 (Whole 𝔸 (R := R)) e s.b₁.toNat (180 * κ * s.C ^ 3), ∀ M, o.irr M = irreg s ((𝔸.of R).obj M) := by
  have C1 := s.one_le_C; have κ1 := one_le_κ
  have hl {M : GradedModule₂ 𝒜 R} (m : Whole 𝔸 M) {a} (l : s.b₀ ≤ a) : ((𝔸.of R).obj M).hl (a • 𝔸.h) 0 = elen (M.obj (a • 𝔸.h)) :=
    have := m.2 a (b₀ ▸ l); cohomologyLength_of_zero_eq_elen ..
  have hr {M N : GradedModule₂ 𝒜 R} (m : Whole 𝔸 M) (n : Whole 𝔸 N) (f : M ⟶ N) {a} (l : s.b₀ ≤ a) := hrank_of_isIso f (m.2 a (b₀ ▸ l)) (n.2 a (b₀ ▸ l))
  have tame {M : GradedModule₂ 𝒜 R} (m : Whole 𝔸 M) : Descent.Tame s ((𝔸.of R).obj M) :=
    ⟨Finset.sum_eq_zero fun a _ => ENNReal.tsum_eq_zero.2 fun j => cohomologyLength_of_obj_eq_zero _ _ (.inl j.2), ENNReal.sum_ne_top.2 fun a l => by
      rw [tsum_singleton, hl m (Finset.mem_Icc.1 l).1]; exact m.1 _⟩
  have low {M : GradedModule₂ 𝒜 R} (m : Whole 𝔸 M) := ((tame m).nonempty_low st).some
  obtain ⟨A, eq⟩ : ∃ A : GradedModule₂ 𝒜 R → 𝔸.Mod R, ∀ {M} (m : Whole 𝔸 M), A M = (low m).A := by
    classical exact ⟨fun M => if m : Whole 𝔸 M then (low m).A else 0, fun m => by simp [m]⟩
  have nn (X : 𝔸.Large R) : 0 ≤ irreg s X := high_nonneg ..
  have big (a : ℝ) (i j : ℕ) (l : a ≤ 180 ∧ i ≤ 1 ∧ j ≤ 3) {x : ℝ} (p : 0 ≤ x) : a * κ ^ i * s.C ^ j * x ≤ 180 * κ ^ 1 * s.C ^ 3 * x := by
    obtain ⟨_, _, _⟩ := l; gcongr
  refine ⟨⟨A, fun M => irreg s ((𝔸.of R).obj M), by simpa using big 1 0 0 (by simp) zero_le_one, fun _ => nn _, fun {M} m h => ?_,
    fun {M N η f} m n h => ?_, fun m n i => ?_, fun {T} t x y z => high_le _ ?_, fun {t} h => ?_, fun {M y} m _ k => ?_⟩, fun _ => rfl⟩
  · let E : 𝔸.Mod R := ⟨_, fin_of_good (g := 0) (N := M) fun d => by rw [zero_add]; exact ⟨h d, m.1 _⟩⟩
    have z : E.obj.hsum s (Ioi 0) = 0 := Finset.sum_eq_zero fun a l => ENNReal.tsum_eq_zero.2 fun j => by
      lift a to ℕ using b₀ ▸ (Finset.mem_Icc.1 l).1
      rw [natCast_zsmul]; exact (cohomologyLength_of_good₂ (h a) _).trans (ite_eq_right j.2.ne')
    rw [eq m]
    exact ⟨irreg_eq_zero (E := E) z, ⟨@asIso _ _ _ _ (low m).i (isIso_low (E := E) st z (low m))⟩⟩
  · obtain ⟨p, q⟩ := low_near st (low m) (low n) (f := (𝔸.of R).map f) h.nonneg fun a ⟨l, u⟩ => by
      rw [hl m l, hl n l, hr m n f l]
      lift a to ℕ using b₀ ▸ l
      rw [natCast_zsmul]; exact h.le a (by omega)
    rw [eq m, eq n]
    exact ⟨by linarith [big 2 0 2 (by norm_num) h.nonneg], _, ext_cone ((low m).map (low n) ((𝔸.of R).map f)), by
      linarith [big 1 0 3 (by simp) h.nonneg, big 1 1 1 (by simp) (add_nonneg (nn ((𝔸.of R).obj M)) (nn ((𝔸.of R).obj N)))]⟩
  · have := preservesBinaryBiproducts_of_preservesBiproducts (𝔸.of R)
    exact irreg_biprod (tame m) (tame n) ((𝔸.of R).mapIso i ≪≫ (𝔸.of R).mapBiprod ..)
  · exact isExt_trunc (tame x) (tame y) (tame z) (𝔸.isTri_of t) fun a l => by have := t.epi_g; rw [hr y z _ l.1, hl z l.1, imageLength_of_epi]
  · have p : 0 < 20 * s.C := by linarith
    have test : Shear.IsTest σ (fun E => (20 * s.C)⁻¹ * t E) (1 / 20) := ⟨h.additive.const_mul _, fun E => by
      rw [abs_mul, abs_inv, abs_of_pos p, inv_mul_le_iff₀ p]; linarith [h.bound E, st.norm_le E]⟩
    obtain ⟨τ, z, -, turns, comp⟩ := test.exists_deform (isComplete st) (by norm_num)
    refine ⟨fun M => 20 * s.C * (τ.rk 0 (A M) - (s.lines R).proj 0 (trunc s ((𝔸.of R).obj M))), fun M m => ?_, fun T t x y z => ?_,
      fun l m n i => by
        have := preservesBinaryBiproducts_of_preservesBiproducts (𝔸.of R)
        replace i := (𝔸.of R).mapIso i ≪≫ (𝔸.of R).mapBiprod ..
        simp only [eq l, eq m, eq n]
        rw [τ.rk_iso (low_biprod (low m) (low n) (low l) i).some, τ.rk_biprod, ((s.lines R).proj_additive 0).iso (trunc_biprod (tame m) (tame n) i).some,
          ((s.lines R).proj_additive 0).biprod]; ring⟩
    · have k := mul_le_mul_of_nonneg_left (abs_rk_sub_le st turns.mono comp z (low m)) (abs_nonneg (20 * s.C))
      rw [← abs_mul, mul_sub, mul_inv_cancel_left₀ p.ne', abs_of_pos p, ← eq m] at k
      linarith [big 180 1 1 (by simp) (nn ((𝔸.of R).obj M))]
    have := (s.lines R).proj_additive 0 <| isExt_trunc (tame x) (tame y) (tame z) (𝔸.isTri_of t) fun a l => by
      have := t.epi_g; rw [hr y z _ l.1, hl z l.1, imageLength_of_epi]
    simp only [← mul_add, eq x, eq y, eq z]
    exact mul_le_mul_of_nonneg_left (by linarith [rk_low_le turns.mono (low x) (low y) (low z) (𝔸.isTri_of t).isExt]) p.le
  · exact eq m ▸ sep_iff.1 (((sepMod_iff (x := fun _ => y) (y := fun _ => y)).2 k).of.cut (low m).below (low m).upper turn)

end FormsAsCovers.Blur.Letters
