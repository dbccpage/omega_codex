import Gln.GaussianModel.Varieties.Contraction.KoszulExactness
import Gln.GaussianModel.Varieties.Contraction.CurveKernel

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 5
noncomputable section
namespace GaussianVarieties.Contract
open Filter Module RamanujanBound Function Finset TensorProduct Local Local.Value
open Jets (rlen kos Idx)

attribute [local irreducible] Value.eval Value.pure Value.map Mod.tensAct Value.sub Value.part Value.mark

variable {A Λ : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {G : Local A} [Ring Λ] {S : Blocks}

theorem Split.shear [BigLength Λ] {M σ τ : Type} [AddCommGroup M] [Module Λ M] {C : Subring (End Λ M)} {N : ℕ → ℤ → ℤ → _} {x y c f g}
    (s : Split (σ := σ) (σ' := τ) C (fun p a => N p a.1 a.2.1) x y c f g) : Split C (fun p a => N p a.1 (a.2.1 + a.2.2)) x y c f g ∧
      ∀ p, Axes (fun a : Deg => N p a.1 (a.2.1 + a.2.2)) y fun _ => (0, 0, 1) := by
  have sh {p q u} {d e : Deg} (h : Shifts (fun a : Deg => N p a.1 a.2.1) (fun a => N q a.1 a.2.1) d u) (k : d.1 = e.1 ∧ d.2.1 = e.2.1 + e.2.2) :
      Shifts (fun a : Deg => N p a.1 (a.2.1 + a.2.2)) (fun a => N q a.1 (a.2.1 + a.2.2)) e u := fun a b _ m r => by
    simpa [← r, k, add_add_add_comm] using @h (a.1, a.2.1 + a.2.2, 0) _ _ m rfl
  exact ⟨{ s with
    X p := ⟨fun j => sh ((s.X p).mem j) (by simp), (s.X p).comm⟩, Y p := ⟨fun j => sh ((s.Y p).mem j) (by simp), (s.Y p).comm⟩
    left := sh s.left (by simp), right := sh s.right (by simp)
    out i j := have ⟨u, m, v, n, a, b, e⟩ := s.out i j; ⟨u, m, v, n, sh a (by simp), sh b (by simp), fun a => e (a.1, a.2.1 + a.2.2, 0)⟩ },
    fun p => ⟨fun j => sh ((s.Y p).mem j) (by simp), (s.Y p).comm⟩⟩

namespace Layout
variable (L : Layout S G) (X : Variety A) [e : Embedded X S]

structure Plain : Type 1 where
  P : G.I → Type
  [group (i) : AddCommGroup (P i)] [base (i) : Module A (P i)] [module (i) : Module X.A (P i)] [tower (i) : IsScalarTower A X.A (P i)]
  frame : G.Frame
  [has : G.Has frame]
  deg : ℤ → ∀ i, Set (P i)
  mem (a n i) : ∀ f ∈ L.whole X n i, ∀ m ∈ deg a i, f • m ∈ deg (a + n) i

attribute [instance] Plain.group Plain.base Plain.module Plain.tower Plain.has

abbrev line : L.Plain X where
  P _ := X.A
  frame := L.frame
  deg a i := X.deg (e.degree fun k => ⌈(a * L.u i k : ℚ)⌉)
  mem a n i f m g k := X.mul_mem m k (by rw [degree_int, degree_int]; module)

variable {L X} in
def Plain.Regular (E : L.Plain X) (H : ℝ) (b : ℤ) : Prop :=
  (∃ (β : G.I → Idx) (_ : Based E.frame (e.bounds L.u) (E.deg b) β), ∀ i, Fintype.card (β i) ≤ H * Fintype.card (E.frame.w i)) ∧ (∀ i, 0 < Fintype.card (E.frame.w i)) ∧
  ∀ {Λ : Type} [Ring Λ] (Q : G.Value Λ) N, Q.Stable N → letI y := L.axes X ((Q.toMod.tens E.P E.frame (e.bounds L.u)).comap (Bounds.right ..))
    letI C := Submodule.pi .univ fun U : Finset _ => Q.sub _ _ _ N ⊓ Q.part _ _ (E.deg (b + #U))
    C ⊓ (kos y).ker ≤ C.map (kos y)

omit L in
theorem eventually_regular [Jets.Base X] : ∀ᶠ b in atTop, ∀ᶠ H in atTop, ∀ {G : Local A} (L : Layout S G), (L.line X).Regular H b := (eventually_exact X).mono fun b ex =>
  have ⟨C, h⟩ := exists_based X b
  (eventually_ge_atTop C).mono fun _ le _ L => have ⟨β, b, l⟩ := h L; ⟨⟨β, b, fun i => by grw [l, le]⟩, L.card_pos, ex L⟩

namespace Kernel
variable {L X} {tw : ℕ → ℤ} {c : ℕ} {C : ℕ → ℝ} (K : L.Kernel X tw c C) (M : G.Mod Λ (L.integral X)) (E : L.Plain X)

abbrev prod := K.full M E.P E.frame
def step (p : ℕ) : End Λ (K.prod M E) := (K.prod M E).smul (K.diff p)
def terms (N : ℤ → Submodule Λ M) (p : ℕ) (a b : ℤ) : Submodule Λ (K.prod M E) := K.term M E.frame N E.deg p a b

theorem step_mem {N : ℤ → _} (h : ∀ a n, M.Maps (L.whole X n) (N a) (N (a + n))) (p a b) : ∀ s ∈ K.terms M E N (p + 1) a b, K.step M E p s ∈ K.terms M E N p a b :=
  fun _ => (K.split E.frame h E.mem p).right.zero (a, b, 0)

@[elab_as_elim] theorem terms_induction {M : G.Mod Λ _} (E : L.Plain X) {N p a b s} {P : K.prod M E → Prop}
    (h : IsPiece E.frame (e.bounds L.u) (E.deg (b + tw p)) ∧ ∀ i, ↑(Submodule.span A (E.deg (b + tw p) i)) ⊆ E.deg (b + tw p) i) (m : s ∈ K.terms M E N p a b) (zero : P 0)
    (pure : ∀ u v, (∀ i u, v.1 i u ∈ E.deg (b + tw p) i) → ∀ q ∈ N (a + tw p), P ((K.half M).pure v (M.pure u q))) (add : ∀ s t, P s → P t → P (s + t)) : P s := by
  obtain ⟨_, u, k, -, su⟩ := (show IsPiece K.frame K.bounds _ from ⟨_, K.based p, _, K.card_le p⟩).exists_coords
  obtain ⟨_, v, l, mv, sv⟩ := h.1.exists_coords
  refine sv (K.half M).toValue s m.2 ▸ sum_induction _ P add zero fun j _ => ?_
  rw [← su M.toValue _ (mem_sub.1 m.1 (l j)).2]
  exact (map_sum ((K.half M).pure (v j)) ..).symm ▸ sum_induction _ P add zero fun _ _ => pure _ _ (fun i u => h.2 i (mv j i u)) _ (mem_sub.1 (mem_sub.1 m.1 _).1 _)

theorem step_step (p s) : K.step M E p (K.step M E (p + 1) s) = 0 := LinearMap.congr_fun (K.split (M := M) (N := ⊤) E.frame (fun _ _ _ _ _ _ _ => id) E.mem p).zero s

theorem sec_act {𝔣 : G.Frame} [G.Has 𝔣] {H m} (a : (e.bounds L.u).Adm H) (k : Entries H m) :
    (L.sec X (K.value M)).act (𝔣.ker m) = (K.free M).act (𝔣.ker fun i => (m i).map Algebra.TensorProduct.includeRight) := by
  refine (congrArg _ (Mod.map_ker ..)).trans (LinearMap.ext fun s => Tens.ext fun l => ?_)
  induction s using Tens.induction with
  | zero => exact congrArg _ ((map_zero _).trans (map_zero _).symm)
  | add _ _ a b => exact ((congrArg _ (map_add ..)).trans (map_add ..)).trans ((congrArg₂ _ a b).trans ((congrArg _ (map_add ..)).trans (map_add ..)).symm)
  | pure v q =>
    refine ((K.value M).toMod.eval_act ((Bounds.right ..).adm a) (k.map _) l v q).trans (.trans ?_ ((K.half M).eval_act ((Bounds.right ..).adm a) (k.map _) l v q).symm)
    refine LinearMap.congr_fun (((K.half M).act_scalar _).symm.trans (congrArg _ (congrArg _ ?_))) q
    ext; simp [coefs, Bounds.right, Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply]

theorem hom_δ (p) : (L.sec X (K.value M)).Hom _ (K.δ M p) := ⟨fun _ => K.linear_δ M p _, fun a k => by
  rw [K.sec_act M a k]
  refine LinearMap.congr_fun ((K.free M).smul_act (K.adm ..) ((Bounds.right ..).adm a) (K.diff_mem p) (k.map _) fun i x y => ?_)
  induction K.diff p i with
  | add _ _ a b => exact a.add_left b
  | tmul => simp [commute_iff_eq, Bounds.right, mul_comm]⟩

theorem δ_top (p) (x : ℚ) (b : ℤ) : ∀ s ∈ L.top X (K.value M) (K.part M ⊤ (p + 1)) (x + (b + tw (p + 1) : ℤ)), K.δ M p s ∈ L.top X (K.value M) (K.part M ⊤ p) (x + (b + tw p : ℤ)) :=
  K.step_mem M { L.line X with
    deg a i := X.deg (e.degree fun k => ⌈(x + a) * L.u i k⌉)
    mem a n i f m g k := X.mul_mem ((congrFun (L.between_add X (x + a) n) i).ge m) k (by rw [← map_add]; congr 1; ext; simp [add_assoc]) } (N := ⊤) (fun _ _ _ _ _ _ _ => id) p 0 b

variable [BigLength Λ] {M E} {z : G.O} [Central z] {N : ℤ → Submodule Λ M}

theorem axes_part (h : L.Sheaf X z M N) (p) : Axes (fun a => K.part M (N a) p) (K.axis M) fun _ => 1 :=
  have ev j l s : M.eval l (K.axis M j s) = L.axes X M j (M.eval l s) := (M.eval_smul (L.has_axis X j) Bounds.has_one l s).trans (by simp; rfl)
  ⟨fun j _ _ s m e => ⟨mem_sub.2 fun l => ev j l s ▸ h.axes.mem j (mem_sub.1 m.1 l) e, mem_part.2 fun l z => by rw [ev, mem_part.1 m.2 l z, map_zero]⟩,
    fun i j => LinearMap.ext fun s => Tens.ext fun l => (ev ..).trans (.trans (by rw [ev, ev]; exact LinearMap.congr_fun (h.axes.comm i j) _) (ev ..).symm)⟩

theorem exists_len {H b p} (r : E.Regular H (b + tw p)) : ∃ x ∈ Set.Icc 0 (H * C p), ∀ {Λ : Type} [Ring Λ] [BigLength Λ] {M : G.Mod Λ _} {N} (a), L.Sheaf X z M N →
    FinLen Λ (K.terms M E N p a b) ∧ rlen Λ (K.terms M E N p a b) = x * rlen Λ (N (a + tw p)) := by
  obtain ⟨⟨β, B, l⟩, pos, -⟩ := r
  obtain ⟨x, m, -, h⟩ := B.exists_ratio pos l
  obtain ⟨y, n, -, k⟩ := (K.based p).exists_ratio K.pos (K.card_le p)
  exact ⟨x * y, ⟨mul_nonneg m.1 n.1, mul_le_mul m.2 n.2 n.1 (m.1.trans m.2)⟩, fun a s =>
    (h (K.fine_piece (s.fine _) p)).imp_right fun e => e.trans ((congrArg _ (k (s.fine _)).2).trans (mul_assoc ..).symm)⟩

variable (X tw c C) in
theorem eventually_exact_le (p : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ {G : Local A} {z : G.O} [Central z] {L : Layout S G} (K : L.Kernel X tw c C) (E : L.Plain X) {Λ : Type} [Ring Λ] [BigLength Λ]
    {M : G.Mod Λ _} {N} {a b : ℤ} {H δ}, L.Sheaf X z M N → (∀ q a b, FinLen Λ (K.terms M E N q a b)) → (∀ g : ℤ, |g - a| ≤ n → L.degreeDefect X M N g ≤ δ) → 
    (∀ g : ℤ, |g - b| ≤ n → E.Regular H g) → 0 ≤ H →
    exc (K.terms M E N (p + 1) a b ⊓ (K.step M E p).ker) ((K.terms M E N (p + 2) a b).map (K.step M E (p + 1))) ≤ n * (H * δ) ∧
      koszulHomologyLength₄ (K.terms M E N (p + 1) a · ⊓ (K.step M E p).ker) (K.right M E.P E.frame) (fun _ => 1) b ≤ n * (H * δ) := by
  obtain ⟨K₁, p₁, h₁⟩ := Split.exists_exact (Fin (S.width + 1)) (Fin (S.width + 1)) c
  obtain ⟨K₂, p₂, h₂⟩ := Split.exists_regular (Fin (S.width + 1)) (Fin (S.width + 1)) (Fin (S.width + 1)) c
  obtain ⟨r, hr⟩ := exists_nat_ge (K₁ + K₂)
  obtain ⟨t, ht⟩ := ((Set.finite_le_nat 2).eventually_all.2 fun q _ => (tendsto_natCast_atTop_atTop.eventually_ge_atTop |tw (p + q)|).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (C (p + q)))).exists
  filter_upwards [eventually_ge_atTop (2 * r + t), eventually_ge_atTop (r * t)] with n n₁ n₂ G z _ L K E Λ _ _ M N a b H δ h fin fl reg H0
  obtain ⟨s, Z⟩ := Split.shear (N := fun q => K.terms M E N (p + q)) (K.split E.frame h.maps E.mem p)
  have := fun a => (h.fine a).fin
  have δ0 := h.axes.nonneg.trans (fl a (by simp))
  have key q (l : q ≤ 2) (g : Deg) (b' : ‖g‖ ≤ r) : koszulHomologyLength₄ (K.terms M E N (p + q) · (b + g.2.1 + (0 + g.2.2))) (K.left M E.P E.frame) (fun _ => 1) (a + g.1) ≤ t * (H * δ) ∧
      koszulHomologyLength₄ (K.terms M E N (p + q) (a + g.1)) (K.right M E.P E.frame) (fun _ => 1) (b + g.2.1 + (0 + g.2.2)) ≤ t * (H * δ) := by
    replace b' : |g.1| ≤ r ∧ |g.2.1| ≤ r ∧ |g.2.2| ≤ r := by simp only [norm_prod_le_iff, Int.norm_eq_abs] at b'; exact mod_cast b'
    obtain ⟨w, le⟩ := ht q l
    obtain ⟨⟨β, B, l⟩, pos, ex⟩ := reg (b + g.2.1 + (0 + g.2.2) + tw (p + q)) (by simp only [abs_le] at b' w ⊢; omega)
    constructor
    · refine (dfc_comp_add (N := fun a => (K.half M).sub _ _ _ (K.piece M (N a) (p + q)) ⊓ _) ..).trans_le ((B.dfc_sub_inf_part_le pos l (fun a => K.fine_piece (h.fine a) (p + q))
        (K.axes_part h _) (K.linear_axis M) (fun j l s => ((K.half M).eval_smul ((L.has_axis X j).tmul Bounds.has_one) Bounds.has_one l s).trans (by simp; rfl)) _).trans ?_)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((K.dfc_part_le_degreeDefect h _ _).trans (mul_le_mul le (fl _ (by simp only [abs_le] at b' w ⊢; omega)) h.axes.nonneg t.cast_nonneg)) H0
    have ax : Axes (K.terms M E N (p + q) (a + g.1)) (K.right M E.P E.frame) fun _ => 1 :=
      ⟨fun j x _ _ m e => e ▸ by simpa using @Axes.mem _ _ _ _ _ _ _ _ _ _ _ (s.Y q) j (a + g.1, x, 0) _ _ (by simpa using m) rfl, (s.Y q).comm⟩
    refine (ax.dfc_eq_zero_of_koszul_exact ?_).trans_le (by positivity)
    have : L.axes X (((K.half M).toValue.toMod.tens E.P E.frame (e.bounds L.u)).comap (Bounds.right ..)) = K.right M E.P E.frame := funext fun i => LinearMap.ext fun s => Tens.ext fun l =>
      (Value.eval_smul _ (L.has_axis' X i) l s).trans (((K.half M).eval_smul Bounds.has_one (L.has_axis' X i) l s).trans (by rw [Mod.smul_one]; rfl)).symm
    rw [← this]; simp only [terms, term, add_right_comm _ (#_ : ℤ) (tw (p + q))]
    exact ex _ _ (K.fine_piece (h.fine _) _).whole.stable
  have R (k : ℝ) (l : k ≤ r) q (m : q ≤ 2) : letI P (a : Deg) := K.terms M E N (p + q) a.1 (a.2.1 + a.2.2)
      Reg P (K.left M E.P E.frame) (1, 0, 0) (a, b, 0) k (t * (H * δ)) ∧ Reg P (K.right M E.P E.frame) (0, 1, 0) (a, b, 0) k (t * (H * δ)) ∧
        Reg P (K.right M E.P E.frame) (0, 0, 1) (a, b, 0) k (t * (H * δ)) :=
    ⟨fun g n => (defect_congr₂ (by simp)).trans_le (key q m g (n.trans l)).1, fun g n => (defect_congr₂ (by simp [add_right_comm])).trans_le (key q m g (n.trans l)).2,
      fun g n => (defect_congr₂ (by simp [add_assoc])).trans_le (key q m g (n.trans l)).2⟩
  replace h₁ := h₁ (a := (a, b, 0)) s fun q l => (R K₁ (by linarith only [hr, p₂]) q l).imp_right And.left
  replace h₂ := h₂ (a := (a, b, 0)) s Z s.cy (R K₂ (by linarith only [hr, p₁]))
  have le k (l : k ≤ (r : ℝ)) : k * (t * (H * δ)) ≤ n * (H * δ) := by clear * - l n₂ H0 δ0; grw [← n₂, l]; simp [mul_assoc]
  exact ⟨.trans (by simpa only [add_zero] using! h₁) (le K₁ (by linarith only [hr, p₂])), (defect_congr₂ (by simp [step])).trans_le (h₂.trans (le K₂ (by linarith only [hr, p₁])))⟩

end Kernel
end Layout
end GaussianVarieties.Contract
