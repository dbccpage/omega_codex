import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Extension.StarExtension
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Division
import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.Main

noncomputable section

namespace SteinbergRankThree.Lam.Extension

open GaussianFoundations Maass RankTwoForms Half Filter Function MulOpposite
open scoped NNReal

variable [Datum] {σ : Scale} {ι : Type} [Fintype ι] [DecidableEq ι] {𝕜 : Coef} {a b : ι} {B : Finset ι} {c t u : ℝ} {v : ι → ℝ} {k : ℕ}
  {S : Set (GL (Fin 3) ℚ_[ℓ])} {ρ τ : σ → (ι → Hs) → ℝ≥0} {γ : GL (Fin 3) ℚ_[ℓ]} {l : List ι}

def starTaylor (a : ι) (l : List ι) (n : ℕ) (f : (ι → Hs) → Cl) : (ι → Hs) → Cl := l.foldr (fun b => taylorAlong n b (· a)) f

theorem isLinear_starTaylor (𝕜) (a : ι) (l n) : IsLinear 𝕜 (starTaylor a l n) :=
  l.rec .id fun b _ h => (isLinear_taylorAlong (a := b) (isFn_apply a) n).comp h

theorem isOper_starTaylor (a : ι) (l t) : IsOper fun i : σ => starTaylor a l (expo t i) :=
  l.rec .id fun b _ h => (isOper_taylorAlong (𝕜 := ⊥) (a := b) (.expo t) (isFn_apply a)).comp h

theorem starTaylor_eq_zero {n f} (o : a ∉ l) (m : f ∈ starIdeal 𝕜 a l.toFinset n) : IsFn 𝕜 f ∧ starTaylor a l n f = 0 := by
  have lin := isLinear_starTaylor 𝕜 a
  induction m using Submodule.span_induction with
  | zero => exact ⟨isFn_zero, (lin ..).zero⟩
  | add f g _ _ h k => exact ⟨h.1.add k.1, by rw [(lin ..).add h.1 k.1, h.2, k.2, add_zero]⟩
  | smul c f _ h => exact ⟨(isFn_int c).mul h.1, ((lin ..).smul c.2.1 h.1).trans (by rw [h.2, smul_zero])⟩
  | mem f m =>
    obtain ⟨fn, b, m, ne, e⟩ := m
    let g (l) : Fn 𝕜 (ι → Hs) := ⟨_, mem_Fn.2 ((lin l n).isFn fn)⟩
    have G := isGraph ne 𝕜
    suffices g l ∈ G.ideal ^ n ∧ (b ∈ l → g l = 0) from ⟨fn, congrArg Subtype.val (this.2 (List.mem_toFinset.1 m))⟩
    clear m
    induction l with
    | nil => exact ⟨G.tay_eq_zero.1 (Subtype.ext e), nofun⟩
    | cons c l h =>
      rw [List.mem_cons, not_or] at o
      obtain ⟨h, k⟩ := h o.2
      rw [show g (c :: l) = (isGraph o.1 𝕜).tay n (g l) from rfl]
      obtain rfl | d := eq_or_ne b c
      · simp [G.tay_eq_zero.2 h]
      refine ⟨?_, fun m => by rw [k (List.mem_of_ne_of_mem d m), map_zero]⟩
      rw [← Ideal.mul_top (_ ^ n)] at h ⊢
      exact G.map_mem_mul _ (fun v => IsGraph.tay_mul _ (by simp [IsGraph.eqn, d, o.1]) n) (fun _ _ => trivial) h

theorem exists_error (o : a ∉ l) (t R c) : ∃ R' r, ∀ᶠ i : σ in σ.𝒰, ∀ 𝕜 τ,
    ∀ f ∈ Sec 𝕜 (region _ R') τ ⊔ starIdeal 𝕜 a l.toFinset (expo t i) ⊔ Sec 𝕜 (region _ R') fun _ => size r i,
      ∃ F ∈ Sec 𝕜 (region _ R) τ, ∀ z ∈ region _ R, ‖starTaylor a l (expo t i) (F - f) z‖₊ ≤ size c i := by
  obtain ⟨R', r, h⟩ := (isOper_starTaylor (σ := σ) a l t).bound R
  refine ⟨R ⊔ R', c - r, h.mono fun i h 𝕜 τ f m => ?_⟩
  obtain ⟨_, p, e, small, rfl⟩ := Submodule.mem_sup.1 m
  obtain ⟨F, s, g, k, rfl⟩ := Submodule.mem_sup.1 p
  obtain ⟨fn, k⟩ := starTaylor_eq_zero o k
  refine ⟨F, Sec_mono (region_mono le_sup_left) (by simp) s, fun z q => ?_⟩
  rw [show F - (F + g + e) = -e - g by abel, (isLinear_starTaylor ..).sub (neg_mem small).1 fn, k, sub_zero]
  exact (h 𝕜 (size (c - r) i) _ (Sec_mono (region_mono le_sup_right) (by simp) (neg_mem small)) z q).trans (by simp [← size_add])

theorem Extends.sequence (h : Extends 𝕜 a l.toFinset t ρ τ) (o : a ∉ l) {f : σ → _} (m : ∀ R, ∀ᶠ i in σ.𝒰, f i ∈ Sec 𝕜 (region _ R) (ρ i)) :
    ∃ F : σ → _, (∀ R, ∀ᶠ i in σ.𝒰, F i ∈ Sec 𝕜 (region _ R) (τ i)) ∧ IsNull fun i => starTaylor a l (expo t i) (F i - f i) := by
  choose R' r e using fun R : ℕ => exists_error (σ := σ) o t R (-R)
  obtain ⟨N, n, k⟩ := σ.exists_slow fun R => ((e R).and ((h (R' R)).and (m (R' R)))).mono fun i h => h.1 _ _ _ (h.2.1 _ (size_pos ..) h.2.2)
  obtain ⟨F, k⟩ := k.choice
  refine ⟨F, fun R => ?_, fun R c => ?_⟩
  · filter_upwards [k, n.eventually_ge_atTop R] with i k l using Sec_mono (region_mono l) (by simp) k.1
  · filter_upwards [k, n.eventually_ge_atTop R, n.eventually_ge_atTop ⌈-c⌉₊] with i k l p z m
    exact (k.2 z (region_mono l m)).trans (size_mono (neg_le.1 (Nat.ceil_le.1 p)))

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {L : Cuts K (ι → Hs) (ι → G)} {s : L.Fun} {μ ν : σ → (ι → G) → (ι → Hs) → ℝ≥0}

theorem app_starTaylor : L.app (fun i => starTaylor a l (expo t i)) = (l.map fun b => L.along b (· a) t).prod := by
  induction l with
  | nil => exact Jets.app_id
  | cons b l h =>
    rw [List.map_cons, List.prod_cons, ← h]
    exact Jets.app_comp (isOper_taylorAlong (𝕜 := ⊥) (a := b) (.expo t) (isFn_apply a)) (isOper_starTaylor a l t)

theorem sub_prod_mem (o : a ∉ l) (s) : s - (l.map fun b => L.along b (· a) t).prod s ∈ ⨆ b ∈ l, LinearMap.ker (L.along b (· a) t) := by
  induction l with
  | nil => simp
  | cons b l h =>
    rw [List.mem_cons, not_or] at o
    have p := isOper_taylorAlong (σ := σ) (P := fun _ => Hs) (𝕜 := ⊥) (a := b) (.expo t) (isFn_apply a)
    have e : L.along b (· a) t * L.along b (· a) t = L.along b (· a) t :=
      (Jets.app_comp p p).symm.trans (by simp only [taylorAlong_taylorAlong (P := fun _ => Hs) (φ := (· a)) (isGraph o.1 ⊥).indep, inf_idem, Cuts.along])
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ← sub_add_sub_cancel]
    refine add_mem (SetLike.le_def.1 (biSup_mono fun _ => List.mem_cons_of_mem b) (h o.2)) (Submodule.mem_iSup_of_mem b (Submodule.mem_iSup_of_mem (by simp) ?_))
    rw [LinearMap.sub_mem_ker_iff]; exact (LinearMap.congr_fun e _).symm

theorem exists_congruent_app {A} (n : a ∉ l) (o : IsOper A) (w : IsWeight μ) (w' : IsWeight ν) (m : L.Le s μ)
    (h : ∀ᶠ 𝕜 in atTop, ∀ R, ∃ R', ∀ᶠ i in σ.𝒰, ∀ g ∈ L.window, ∀ ε > 0, ∀ f ∈ Sec 𝕜 (region _ R') (μ i g),
      A i f ∈ Sec 𝕜 (region _ R) (ν i g) ⊔ starIdeal 𝕜 a l.toFinset (expo t i) ⊔ Sec 𝕜 (region _ R) fun _ => ε) :
    ∃ F, L.Le F ν ∧ (l.map fun b => L.along b (· a) t).prod (F - L.app A s) = 0 := by
  have M := Cuts.Models.var (L := L) ()
  have T := isOper_starTaylor (σ := σ) a l t
  refine (Cuts.transfer (s := fun _ => s) (fun _ : Unit => (M.app o).app T) (fun _ => M.app T) (fun _ => w) (fun _ => w') (fun _ => m)
    ((h.and o.eventually).mono fun 𝕜 ⟨h, lin, _⟩ => (L.shadow_obeys ..).mono fun x k _ R c ε p => ?_)).elim
      fun F h => ⟨F (), h.1 _, by rw [← app_starTaylor, map_sub, h.2 (), sub_self]⟩
  obtain ⟨R', r, e⟩ := exists_error (σ := σ) n t R c
  obtain ⟨R'', h⟩ := h R'
  filter_upwards [h, e, lin, k.2.2 () R''] with i h e lin m
  obtain ⟨F, q, e⟩ := e _ _ _ (h _ (k.1 i) _ (size_pos ..) _ m)
  rw [(isLinear_starTaylor ..).sub q.1 (lin.isFn m.1)] at e
  exact ⟨fun _ => F, fun _ => Sec_mono le_rfl (fun _ _ => le_mul_of_one_le_left' (one_le_size.2 p.le)) q, fun _ _ => e⟩

theorem exists_congruent (o : a ∉ l) (h : ∀ᶠ 𝕜 in atTop, ∀ g, Extends 𝕜 a l.toFinset t (μ · g) (ν · g)) (w : IsWeight μ) (w' : IsWeight ν)
    (m : L.Le s μ) : ∃ F, L.Le F ν ∧ (l.map fun b => L.along b (· a) t).prod (F - s) = 0 := by
  refine (exists_congruent_app (t := t) o .id w w' m (h.mono fun 𝕜 h R => ⟨R, ?_⟩)).imp (by simp +contextual)
  refine ((w.step R).prodMk (w'.step R)).uniform L.bounded subset_closure (fun i g g' e h => ?_) fun g _ => h g R
  rwa [Sec_congr (ρ := μ i g) (ρ' := μ i g') fun z r => congr(($e).1 i ⟨z, r⟩),
    Sec_congr (ρ := ν i g) (ρ' := ν i g') fun z r => congr(($e).2 i ⟨z, r⟩)] at h

theorem mul_mem_starIdeal {n f g} (m : f ∈ starIdeal 𝕜 a B n) (h : IsFn 𝕜 g) : f * g ∈ starIdeal 𝕜 a B n := by
  induction m using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h k => rw [add_mul]; exact add_mem h k
  | smul c _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
  | mem f m =>
    obtain ⟨k, b, m, ne, e⟩ := m
    have G := isGraph ne 𝕜
    have := G.tay_eq_zero.2 (Ideal.mul_mem_right (⟨g, mem_Fn.2 h⟩ : Fn 𝕜 _) _ ((G.tay_eq_zero (f := ⟨f, mem_Fn.2 k⟩)).1 (Subtype.ext e)))
    exact Submodule.subset_span ⟨k.mul h, b, m, ne, congrArg Subtype.val this⟩

theorem exists_labelled_mul {ρ' μ : σ → (ι → Hs) → ℝ≥0} (n : a ∉ l) (h : ∀ᶠ 𝕜 in atTop, Extends 𝕜 a l.toFinset t ρ τ)
    (w : IsWeight fun i (_ : ι → G) => ρ' i) (w' : IsWeight fun i (_ : ι → G) z => τ i z * μ i z) (m : L.Le s fun i _ => ρ' i) {A} (o : IsOper A)
    (k : ∀ᶠ 𝕜 in atTop, ∀ R, ∃ R', ∀ᶠ i in σ.𝒰, ∀ f ∈ Sec 𝕜 (region _ R') (ρ' i), A i f ∈ Sec 𝕜 (region _ R) (ρ i) * Sec 𝕜 (region _ R) (μ i)) :
    ∃ F, L.Le F (fun i _ z => τ i z * μ i z) ∧ (l.map fun b => L.along b (· a) t).prod (F - L.app A s) = 0 := by
  refine exists_congruent_app n o w w' m ((h.and k).mono fun 𝕜 ⟨h, k⟩ R => (k R).imp fun R' k => ?_)
  filter_upwards [h R, k] with i h k _ _ ε p f m
  refine Submodule.mul_le.2 (fun f m g q => ?_) (k f m)
  obtain ⟨C, le⟩ := exists_nef_le (R := R) q.1.nefOn
  obtain ⟨_, x, e, small, rfl⟩ := Submodule.mem_sup.1 (h (ε / (C + 1)) (by positivity) m)
  obtain ⟨F, y, d, z, rfl⟩ := Submodule.mem_sup.1 x
  rw [add_mul, add_mul]
  exact Submodule.add_mem_sup (Submodule.add_mem_sup (mul_mem_Sec y q) (mul_mem_starIdeal z q.1)) ⟨small.1.mul q.1, fun z r => by
    grw [Pi.mul_apply, nnnorm_mul, small.2 z r, (le z r).trans (le_self_add (b := 1))]; simp⟩

theorem exists_labelled (n : a ∉ l) (h : ∀ᶠ 𝕜 in atTop, Extends 𝕜 a l.toFinset t ρ τ) (w : IsWeight fun i (_ : ι → G) => ρ i)
    (w' : IsWeight fun i (_ : ι → G) => τ i) (m : L.Le s fun i _ => ρ i) :
    ∃ F, L.Le F (fun i _ => τ i) ∧ (l.map fun b => L.along b (· a) t).prod (F - s) = 0 := exists_congruent n (h.mono fun _ h _ => h) w w' m

omit [DecidableEq ι] in
theorem Distant.isWeight_moved {H : Type} [TopologicalSpace H] [MeasurableSpace H] (_ : Distant S) :
    IsWeight fun (i : σ) (_ : H) => moved k S a B t u v i := Extension.isWeight_moved ..

theorem Distant.along_eq_zero (h : Distant S) (n : a ≠ b) (m : b ∈ B) (c : γ ∈ S) (w : IsWeight ν)
    (l : L.Le s fun i g z => ν i g z * moved k S a B t u v i z) : L.along b (γ • · a) t s = 0 := by
  replace w := w.mul (Extension.isWeight_moved k ∅ a B t u v)
  refine Cuts.Le.eq_zero <| (l.mono fun R => .of_forall fun i g _ z _ => ?_).app (w.mul ((isWeight_gap a b γ).power (.expo t)))
    (isOper_taylorAlong (.expo t) (isGraph_smul n ⊥ γ).isFn) (.of_forall fun 𝕜 R ε _ => ?_)
  · grw [← h.otherGap_le c, ← Finset.prod_singleton (fun b => otherGap S (z a) (z b) ^ expo t i) b,
      ← Finset.prod_le_prod_of_subset_of_le_one (Finset.singleton_subset_iff.2 m) fun _ _ _ => pow_le_one' (otherGap_le_one ..) _]
    simp only [moved, mul_assoc, ← Finset.prod_mul_distrib, ← mul_pow, otherGap.eq_1 ∅, finprod_mem_empty, one_div_mul_eq_div, le_rfl]
  obtain ⟨R', e⟩ := exists_taylorAlong_eq_zero n γ R
  obtain ⟨c, l⟩ := (w.eventually_le R' L.bounded).exists
  refine ⟨R', l.mono fun i l g p f q z r => ?_⟩
  simp [e 𝕜 (size c i) (expo t i) f (Sec_mono le_rfl (fun z m => mul_le_mul' (l g (subset_closure p) z m) le_rfl) q) z r]

theorem exists_extension (h : Distant S) (n : a ∉ B) (p : 0 < t) (hu : B.card * (extensionWidthCost k * t) ≤ u) (hv : ∀ b ∈ B, extensionWidthCost k * t ≤ v b)
    (e : IsNef ν) (l : L.Le s fun i g z => size c i * (ν i g z * canon (z a) ^ expo (u + ∑ b ∈ B, v b) i)) :
    ∃ F, L.Le F (fun i g z => size c i * (ν i g z * moved k S a B t u v i z)) ∧ F - s ∈ ⨆ b ∈ B, LinearMap.ker (L.along b (· a) t) ∧
      ∀ b ∈ B, ∀ γ ∈ S, L.along b (γ • · a) t F = 0 := by
  obtain ⟨s, rfl⟩ : ∃ x, op (dilate K c) • x = s := ⟨op (dilate K (-c)) • s, by simp [smul_smul, ← op_mul, ← dilate_add]⟩
  have o := Finset.mem_toList.not.2 n
  obtain ⟨F, l, z⟩ := exists_congruent (t := t) o (e.eventually_seq.mono fun 𝕜 e g => B.toList_toFinset.symm ▸ extends_star h n p hu hv (e · g))
    (e.toIsWeight.mul ((nef_eval ⊥ a).isWeight.power (.expo _))) (e.toIsWeight.mul (isWeight_moved k S a B t u v)) (Cuts.le_dilate.1 l)
  refine ⟨_, Cuts.le_dilate.2 l, ?_, fun b m γ c => ?_⟩
  · rw [← smul_sub]; exact Submodule.smul_mem _ _ (by simpa only [z, sub_zero, Finset.mem_toList] using sub_prod_mem (t := t) o (F - s))
  · rw [map_smul, h.along_eq_zero (ne_of_mem_of_not_mem m n).symm m c e.toIsWeight l, smul_zero]

end SteinbergRankThree.Lam.Extension
