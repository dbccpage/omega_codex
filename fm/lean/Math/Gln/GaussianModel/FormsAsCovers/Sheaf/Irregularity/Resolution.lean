import Gln.GaussianModel.FormsAsCovers.Sheaf.Irregularity.KoszulLength
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.RoundingOnCones
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.GradedTests
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.ProjectiveSpaceAndLines

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Sheaf

open CategoryTheory Limits Real RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Lines RamanujanBound.Descent Grand Grand.GradedComplexes Blur.Letters ZeroObject
open scoped ENNReal

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {G' B' σ' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike σ' B'] [AddSubgroupClass σ' B'] {𝒜' : G' → σ'} [GradedRing 𝒜'] {r' : ℕ}
  {𝔸' : Axes 𝒜' r'} {R : Type} [Ring R] [BigLength R] {b l : ℕ} {C : ℝ}

variable (𝔸) in
structure Heights (P : GradedModule₂ 𝒜 R → Prop) (φ : ℕ → GradedModule₂ 𝒜 R → ℝ) (b l : ℕ) (C : ℝ) : Prop where
  quot (k) {T : ShortComplex (GradedModule₂ 𝒜 R)} : T.ShortExact → P T.X₁ → P T.X₂ → P T.X₃ → φ k T.X₃ ≤ φ k T.X₂ + φ (k + 1) T.X₁
  near (k) {M N η} {f : M ⟶ N} : P M → P N → IsNear 𝔸 b f η → φ k N ≤ φ k M + C * η
  regular (k) {M} : P M → IsRegular 𝔸 M → φ k M = 0
  top {M} : P M → φ l M = 0

theorem Heights.pull {P P' φ} {c : ℝ} (h : Heights 𝔸' P' φ b l C) (Ψ : GradedModule₂ 𝒜 R ⥤ GradedModule₂ 𝒜' R) [Ψ.Additive]
    (exact : ∀ {T : ShortComplex _}, T.ShortExact → (T.map Ψ).ShortExact) (mem : ∀ {M}, P M → P' (Ψ.obj M))
    (regular : ∀ {M}, IsRegular 𝔸 M → IsRegular 𝔸' (Ψ.obj M)) (near : ∀ {M N η} {f : M ⟶ N}, IsNear 𝔸 b f η → IsNear 𝔸' b (Ψ.map f) (c * η)) :
    Heights 𝔸 P (fun k M => φ k (Ψ.obj M)) b l (C * c) :=
  ⟨fun k _ t x y z => h.quot k (exact t) (mem x) (mem y) (mem z), fun k _ _ η _ x y n => mul_assoc C c η ▸ h.near k (mem x) (mem y) (near n),
    fun k _ x y => h.regular k (mem x) (regular y), fun x => h.top (mem x)⟩

variable (𝔸 R) in
theorem heights_trunc [NeZero r] (s : Scale r) (b₀ : s.b₀ = 0) :
    Heights 𝔸 (Whole 𝔸) (fun k M => high (s.lines R) ((trunc s ((𝔸.of R).obj M))⟦(k : ℤ)⟧)) s.b₁.toNat r (2 * s.C ^ 2) := by
  have := s.le; have := pi_pos; have := s.one_le_C
  have hl {M : GradedModule₂ 𝒜 R} (m : Whole 𝔸 M) {a} (l : s.b₀ ≤ a) : ((𝔸.of R).obj M).hl (a • 𝔸.h) 0 = elen (M.obj (a • 𝔸.h)) :=
    have := m.2 a (b₀ ▸ l); cohomologyLength_of_zero_eq_elen ..
  have hr {M N : GradedModule₂ 𝒜 R} (m : Whole 𝔸 M) (n : Whole 𝔸 N) (f : M ⟶ N) {a} (l : s.b₀ ≤ a) := hrank_of_isIso f (m.2 a (b₀ ▸ l)) (n.2 a (b₀ ▸ l))
  have tame {M : GradedModule₂ 𝒜 R} (m : Whole 𝔸 M) : Descent.Tame s ((𝔸.of R).obj M) :=
    ⟨Finset.sum_eq_zero fun a _ => ENNReal.tsum_eq_zero.2 fun j => cohomologyLength_of_obj_eq_zero _ _ (.inl j.2), ENNReal.sum_ne_top.2 fun a l => by
      rw [tsum_singleton, hl m (Finset.mem_Icc.1 l).1]; exact m.1 _⟩
  refine ⟨fun k T t x y z => ?_, fun k M N η f m n h => ?_, fun k M m h => high_eq_zero _ ?_, fun m => high_eq_zero _ ?_⟩
  · have e := isExt_trunc (tame x) (tame y) (tame z) (𝔸.isTri_of t) fun a l => by have := t.epi_g; rw [hr y z _ l.1, hl z l.1, imageLength_of_epi]
    exact (high_le _ (e.shift k).rot).trans_eq (congrArg _ (high_iso _ ((shiftFunctorAdd' _ (k : ℤ) 1 _ (by simp)).symm.app _)))
  · obtain ⟨V, ⟨i, _, t⟩, le, ge⟩ := isTrunc (tame m)
    obtain ⟨V', ⟨i', _, t'⟩, le', ge'⟩ := isTrunc (tame n)
    obtain ⟨u, e⟩ : ∃ u : trunc s _ ⟶ trunc s _, u.hom ≫ i' = i ≫ (𝔸.U R).map ((𝔸.of R).map f) := have ⟨u, e⟩ := exists_lift i t' le ge' _; ⟨⟨u⟩, e⟩
    have l : (s.lines R).mass (cone u) ≤ s.C * (s.C * η) := by
      grw [s.mass_lines_le, norm_cone_le (tame m) (tame n) h.nonneg ?_ t t' le le' ge ge' e]
      rintro a ⟨l, u⟩
      rw [hl m l, hl n l, hr m n f l]
      lift a to ℕ using b₀ ▸ l
      rw [natCast_zsmul]; exact h.le a (by omega)
    linarith [(abs_le.1 (abs_high_sub_le (s.lines R) ((ext_cone u).shift k))).1, (s.lines R).mass_shift (cone u) k]
  · let E : 𝔸.Mod R := ⟨_, fin_of_good (g := 0) (N := M) fun d => by rw [zero_add]; exact ⟨h d, m.1 _⟩⟩
    have z : E.obj.hsum s (.Ioi 0) = 0 := Finset.sum_eq_zero fun a l => ENNReal.tsum_eq_zero.2 fun j => by
      lift a to ℕ using b₀ ▸ (Finset.mem_Icc.1 l).1
      rw [natCast_zsmul]; exact (cohomologyLength_of_good₂ (h a) _).trans (ite_eq_right j.2.ne')
    have e := IsTrunc.iso (s := s) (X := E.obj) (L := (FinPart.map (𝔸.U R)).obj E)
      ⟨0, .id_zero _ (isZero_zero _), fun _ m _ => cohomologyLength_underlying_eq_zero s z (.inr rfl) m, fun _ _ _ _ => Large.isZero_iff.1 (isZero_zero _) ..⟩
    exact ((below_U s z).of_iso e.symm).shift k (by have : 0 ≤ k * π := (by positivity); push_cast; linarith)
  · obtain ⟨_, -, le, -⟩ := isTrunc (tame m)
    exact (le.below (z := s.point) (θ := r * π) (by grw [Complex.arg_le_pi]; simp)).shift r (by simp)

open Hall.Angles.Free (Fr Cells) in
theorem exists_heights_le (r b m : ℕ) : ∃ c : ℕ, ∀ {R : Type} [Ring R] [BigLength R] {φ k C}, Heights (R := R) (space r) Blur.Letters.IsFinite φ b (k + m) C →
    ∀ {N η}, Blur.Letters.IsFinite N → 0 ≤ η → (∀ a : ℤ, -m ≤ a → a ≤ b → defect (space r) N a (a + 1) (a + 1 + 1) ≤ .ofReal η) → φ k N ≤ C * (c * η) := by
  induction m with
  | zero => exact ⟨0, fun h _ _ n _ _ => by simpa using (h.top n).le⟩
  | succ m ih =>
  obtain ⟨c, ih⟩ := ih
  set q : ℕ := 1 + 2 ^ (r + 1) with hq
  have one : 1 ≤ q := Nat.le_add_right ..
  refine ⟨(c + 1) * q ^ (b + m + 2), fun {R} _ _ φ k C h N η fin pos small => ?_⟩
  set a : ℤ := -(m + 1 : ℕ) with ha
  let F := (Fr (fun _ : Fin (r + 1) => (1 : ℤ)) a).obj (N.obj a)
  let f : F ⟶ N := Hall.Angles.Free.lift (𝟙 _)
  have good {d} (l : a ≤ d + r) : (space r).Good F d := Cells.good _ l
  have exact {d} (l : a ≤ d) := kos_exact (𝔸 := space r) (M := F) (g := a - r) (n := d - a + r) (a := d) (b := d + 1) (c := d + 1 + 1)
    (fun n => good (by simp; omega)) (by omega) (by simp) rfl rfl
  have finF : Blur.Letters.IsFinite F := fun _ => by rw [Hall.Angles.Free.elength_free_eq_card_mul]; exact ENNReal.mul_ne_top (by simp) (fin _)
  have step {j : ℕ} (l : a + j ≤ b) (h : colength f (a + j) ≤ q ^ j * .ofReal η) :
      defect (space r) N (a + j) (a + j + 1) (a + j + 1 + 1) + 2 ^ (r + 1) * colength f (a + j) ≤ q ^ (j + 1) * .ofReal η := by
    grw [h, (small _ (by omega) l).trans (le_mul_of_one_le_left' (one_le_pow₀ (n := j) (Nat.one_le_cast.2 one)))]
    rw [pow_succ (q : ℝ≥0∞)]; nth_rw 4 [hq]; push_cast; exact le_of_eq (by ring)
  have col (j : ℕ) (l : a + j ≤ b) : colength f (a + j) ≤ q ^ j * .ofReal η := by
    induction j with
    | zero =>
      have : ⊤ ≤ (f.app a).hom.range := fun v _ => ⟨_, congr($(Hall.Angles.Free.gen_lift (M := N) (𝟙 (N.obj a))) v)⟩
      rw [Nat.cast_zero, add_zero, colength, (ParametrisedFamilies.gauge R).eq_zero this]; simp
    | succ j ih => rw [Nat.cast_succ, ← add_assoc]; exact (colength_le f).trans (step (by omega) (ih (by omega)))
  have big {j} (l : j ≤ b + m + 2) : q ^ j * ENNReal.ofReal η ≤ .ofReal ((q ^ (b + m + 2) : ℕ) * η) := by
    rw [ENNReal.ofReal_mul' pos, ENNReal.ofReal_natCast]; gcongr; exact_mod_cast Nat.pow_le_pow_right one l
  have finK := finF.of_mono (kernel.ι f)
  have finI := finF.of_epi (cokernel.π (kernel.ι f))
  have x := h.quot k (RamanujanBound.shortExact_cokernel (kernel.ι f)) finK finF finI
  have y := h.near k (f := Abelian.factorThruCoimage f) (η := (q ^ (b + m + 2) : ℕ) * η) finI fin ⟨by positivity, fun d l => by
    rw [show d • (space r).h = a + (d + m + 1 : ℕ) by simp; omega, two_mul, add_assoc (erank _)]
    refine add_le_add (imageLength_of_mono _).ge ((moduleLength_eq_add_quotient (f.app _).hom.range).trans_le (add_le_add ?_ ?_))
    · exact le_of_eq_of_le (congrArg (fun f : F ⟶ N => erank (f.app _)) (Abelian.coimage.fac f).symm) (imageLength_comp_le_right ..)
    · refine le_trans (le_of_eq ?_) ((col (d + m + 1) (by omega)).trans (big (by omega)))
      change _ = moduleLength R (Submodule.map _ ⊤)
      rw [Submodule.map_top, Submodule.range_mkQ, moduleLength_top]⟩
  have z := ih (k := k + 1) (by rwa [add_assoc, add_comm 1]) (η := (q ^ (b + m + 2) : ℕ) * η) finK (by positivity) fun d l u => by
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, a + j + 1 = d := ⟨(d - a - 1).toNat, by omega⟩
    refine (defect_kernel_le (i := kernel.ι f) (f := f) (fun d => ?_) ((ModuleCat.mono_iff_injective _).1 inferInstance) (exact (d := a + j) (by omega))
      (exact (by omega))).trans ((step (by omega) (col j (by omega))).trans (big (by omega)))
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 ((GrMod.exact_iff _).1 (ShortComplex.exact_kernel f) d)
  have w := h.regular k finF fun d => good (by simp; omega)
  push_cast at *
  linarith

end FormsAsCovers.Sheaf
