import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.GradedSubmodules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.SectionRanks

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset Submodule

section

variable {K V W ι : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W] {U U' : Submodule Kᵐᵒᵖ V} [Fintype ι]

variable (K V) in
abbrev Finite' : Prop := (Rk (A := K)).IsFinite V

theorem Finite'.of_injective [Finite' K W] (f : V →ₗ[Kᵐᵒᵖ] W) (i : Function.Injective f) : Finite' K V := ⟨(Rk.map_eq i ⊤ ⊥).symm.trans_ne (Rk.ne_top _ _)⟩

instance [Finite' K V] : Finite' K U := .of_injective U.subtype U.injective_subtype
instance [Finite' K V] : Finite' K (V ⧸ U) := ⟨by simp⟩
instance [Finite' K V] [Finite' K W] : Finite' K (V × W) := ⟨by rw [← prod_top, ← prod_bot, Rk.prod]; finiteness⟩

instance {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module Kᵐᵒᵖ (V i)] [∀ i, Finite' K (V i)] : Finite' K (∀ i, V i) :=
  ⟨by rw [← pi_top .univ, ← pi_univ_bot, Rk.pi]; simp⟩

abbrev ex (U U' : Submodule Kᵐᵒᵖ V) : ℝ := (Rk (A := K)).real U U'

abbrev dm (U : Submodule Kᵐᵒᵖ V) : ℝ := ex U ⊥

theorem ex_nonneg (U U' : Submodule Kᵐᵒᵖ V) : 0 ≤ ex U U' := ENNReal.toReal_nonneg

theorem ex_map (f : V →ₗ[Kᵐᵒᵖ] W) (U U') : ex (map f U) U' = ex U (comap f U') := Rk.real_map_left ..

theorem length_map_of_injective {f : V →ₗ[Kᵐᵒᵖ] W} (i : Function.Injective f) (U) : dm (map f U) = dm U := by
  rw [dm, ex_map, comap_bot, LinearMap.ker_eq_bot.2 i]

@[simp] theorem length_top_subtype (U : Submodule Kᵐᵒᵖ V) : dm (⊤ : Submodule Kᵐᵒᵖ U) = dm U := congrArg ENNReal.toReal (Rk.top_bot_subtype U)

theorem ex_pi {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module Kᵐᵒᵖ (V i)] [∀ i, Finite' K (V i)] (U U' : ∀ i, Submodule Kᵐᵒᵖ (V i)) :
    ex (.pi .univ U) (.pi .univ U') = ∑ i, ex (U i) (U' i) := (congrArg ENNReal.toReal (Rk.pi ..)).trans (ENNReal.toReal_sum (by simp))

variable [Finite' K V]

theorem ex_eq (U U' : Submodule Kᵐᵒᵖ V) : ex U U' = dm U - dm (U ⊓ U') := by
  have := Rk.real_add_of_le (inf_le_left : U ⊓ U' ≤ U) bot_le
  rw [Rk.real_self_inf] at this; exact eq_sub_of_add_eq this

theorem ex_of_le (l : U' ≤ U) : ex U U' = dm U - dm U' := by rw [ex_eq, inf_of_le_right l]

theorem ex_eq' (U U' : Submodule Kᵐᵒᵖ V) : ex U U' = dm (U ⊔ U') - dm U' := (Rk.real_sup_self ..).symm.trans (ex_of_le le_sup_right)

theorem ex_mono {A A' : Submodule Kᵐᵒᵖ V} (l : U ≤ U') (k : A' ≤ A) : ex U A ≤ ex U' A' := Rk.real_mono' l k

theorem dim_submodule_mono (l : U ≤ U') : dm U ≤ dm U' := ex_mono l le_rfl

theorem ex_triangle (U U' A : Submodule Kᵐᵒᵖ V) : ex U A ≤ ex U U' + ex U' A := Rk.real_triangle ..

theorem dim_map_eq_sub_dim_inf_ker (f : V →ₗ[Kᵐᵒᵖ] W) (U) : dm (map f U) = dm U - dm (U ⊓ f.ker) := (ex_map ..).trans (ex_eq ..)

theorem dim_range_eq_sub_dim_ker (f : V →ₗ[Kᵐᵒᵖ] W) : dm f.range = dm (⊤ : Submodule Kᵐᵒᵖ V) - dm f.ker := by simpa using dim_map_eq_sub_dim_inf_ker f ⊤

theorem ex_map_le (f : V →ₗ[Kᵐᵒᵖ] W) (U U') : ex (map f U) (map f U') ≤ ex U U' := (ex_map ..).trans_le (ex_mono le_rfl (le_comap_map ..))

theorem ex_comap_le (f : W →ₗ[Kᵐᵒᵖ] V) (U U') : ex (comap f U) (comap f U') ≤ ex U U' := ENNReal.toReal_mono (by simp) (Rk.comap_le ..)

theorem ex_iSup_le (U : ι → Submodule Kᵐᵒᵖ V) (U') : ex (⨆ i, U i) U' ≤ ∑ i, ex (U i) U' :=
  (ENNReal.toReal_mono (by simp) (Rk.iSup_le_sum ..)).trans (ENNReal.toReal_sum (by simp)).le

theorem ex_iInf_le (U') (U : ι → Submodule Kᵐᵒᵖ V) : ex U' (⨅ i, U i) ≤ ∑ i, ex U' (U i) :=
  (ENNReal.toReal_mono (by simp) (Rk.iInf_le_sum ..)).trans (ENNReal.toReal_sum (by simp)).le

def homol (D : V →ₗ[Kᵐᵒᵖ] V) (U : Submodule Kᵐᵒᵖ V) : ℝ := dm U - 2 * dm (U.map D)

variable {D : V →ₗ[Kᵐᵒᵖ] V} {E : W →ₗ[Kᵐᵒᵖ] W}

theorem homol_near (l : U' ≤ U) : |homol D U - homol D U'| ≤ ex U U' := by
  have := ex_map_le D U U'; have := ex_of_le (map_mono (f := D) l); have := ex_of_le l; have := ex_nonneg (U.map D) (U'.map D)
  unfold homol; rw [abs_le]; constructor <;> linarith

variable (dd : ∀ v, D (D v) = 0) (s : ∀ v ∈ U, D v ∈ U)
include dd s

theorem homol_eq : homol D U = ex (U ⊓ D.ker) (U.map D) := by
  rw [ex_of_le (U := U ⊓ D.ker) (U' := U.map D) (map_le_iff_le_comap.2 fun v m => ⟨s v m, dd v⟩), homol, dim_map_eq_sub_dim_inf_ker]; ring

variable [Finite' K W] (f : V →ₗ[Kᵐᵒᵖ] W) (comm : ∀ v, f (D v) = E (f v))
include comm

theorem homol_map : ∃ c, 0 ≤ c ∧ c ≤ homol D (U ⊓ f.ker) ∧ c ≤ homol E (U.map f) ∧ homol D U = homol D (U ⊓ f.ker) + homol E (U.map f) - 2 * c := by
  have e : (U.map f).map E = (U.map D).map f := by rw [← map_comp, ← map_comp]; exact congrArg (map · U) (LinearMap.ext fun v => (comm v).symm)
  have l : (U ⊓ f.ker).map D ≤ U.map D ⊓ f.ker := map_le_iff_le_comap.2 fun v ⟨m, (k : _ = _)⟩ => ⟨⟨v, m, rfl⟩, by simp [comm, k]⟩
  have st : U.map D ≤ U := map_le_iff_le_comap.2 s
  refine ⟨ex (U.map D ⊓ f.ker) ((U ⊓ f.ker).map D), ex_nonneg .., ?_, ?_, ?_⟩
  · rw [homol_eq (U := U ⊓ f.ker) dd fun v m => ⟨s v m.1, (l ⟨v, m, rfl⟩).2⟩]
    exact ex_mono (fun _ ⟨⟨v, m, e⟩, k⟩ => ⟨⟨e ▸ s v m, k⟩, e ▸ dd v⟩) le_rfl
  · have k : U ⊓ f.ker ⊔ U.map D ≤ U ⊓ (f ∘ₗ D).ker :=
      sup_le (fun v m => ⟨m.1, (l ⟨v, m, rfl⟩).2⟩) (map_le_iff_le_comap.2 fun v m => ⟨s v m, by simp [dd]⟩)
    refine (ex_mono (U := U.map D ⊓ f.ker) (U' := (U ⊓ (f ∘ₗ D).ker).map D) (fun _ ⟨⟨v, m, e⟩, k⟩ => ⟨v, ⟨m, by subst e; exact k⟩, e⟩) le_rfl).trans ?_
    rw [ex_map]
    refine (ex_mono le_rfl (sup_le (le_comap_map ..) (map_le_iff_le_comap (p := U) (f := D).2 fun v _ => by simp [dd]))).trans ?_
    have a := dim_map_eq_sub_dim_inf_ker (f ∘ₗ D) U; have b := ex_eq' (U.map D) (U ⊓ f.ker)
    rw [ex_eq, ← inf_assoc, inf_of_le_left st, sup_comm] at b
    rw [map_comp] at a
    rw [ex_of_le k, homol, e]; linarith [dim_map_eq_sub_dim_inf_ker f U, dim_map_eq_sub_dim_inf_ker f (U.map D)]
  · simp only [homol, e, ex_of_le l]; linarith [dim_map_eq_sub_dim_inf_ker f U, dim_map_eq_sub_dim_inf_ker f (U.map D)]

theorem homol_tail {F F' : Submodule Kᵐᵒᵖ V} (l : F ≤ U) (up : ∀ v ∈ F, D v ∈ F') :
    ex (F.map f ⊓ E.ker) ((U.map f).map E) ≤ ex (F' ⊓ f.ker ⊓ D.ker) ((U ⊓ f.ker).map D) + homol D U := by
  refine (ex_triangle _ ((U ⊓ ((U ⊓ f.ker).map D).comap D).map f) _).trans (add_le_add ?_ ?_)
  · refine (ex_mono (U' := (U ⊓ (F' ⊓ f.ker ⊓ D.ker).comap D).map f) ?_ le_rfl).trans ((ex_map_le ..).trans ((Rk.real_inf_inf ..).trans ?_))
    · rintro _ ⟨⟨v, m, rfl⟩, k⟩; exact ⟨v, ⟨l m, ⟨up v m, (comm v).trans k⟩, dd v⟩, rfl⟩
    · rw [Rk.real_self, zero_add]; exact ex_comap_le ..
  · rw [homol_eq dd s]
    refine le_trans (ex_mono ?_ ?_) (ex_map_le f ..)
    · rintro _ ⟨v, ⟨m, w, ⟨n, (z : _ = _)⟩, e⟩, rfl⟩; exact ⟨v - w, ⟨sub_mem m n, by simp [e]⟩, by simp [z]⟩
    · rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩; exact ⟨_, ⟨v, m, rfl⟩, (comm v).symm⟩

end

section

variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R]
  {M N : GrMod 𝒜 (ModuleCat.{0} R)} {a b c s : G}

omit [DecidableEq G] [AddSubgroupClass S B] [GradedRing 𝒜] in
theorem hom_act (f : M ⟶ N) (x v) : f.app b (M.act a b x v) = N.act a b x (f.app a v) := congr($(f.comm a b x) v)

theorem act_act {x} (m : x ∈ 𝒜 s) (e : a + s = b) (y v) : M.act b c y (M.act a b x v) = M.act a c (y * x) v :=
  congr($((M.act_mul c y m ((add_comm ..).trans e)).symm) v)

def pre (f : M ⟶ N) (Z : GradedSubmodules N) : GradedSubmodules M := ⟨fun a => (Z.1 a).comap (f.app a).hom, fun _ b x v m => show f.app b _ ∈ Z.1 b from hom_act f x v ▸ GradedSubmodules.act_mem Z m b x⟩

def twist (Z : GradedSubmodules M) (s : G) : GradedSubmodules (M.twist s) := ⟨fun a => Z.1 (a + s), fun _ _ x => Z.2 _ _ x⟩

theorem pre_apply (f : M ⟶ N) (Z a) : (pre f Z).1 a = (Z.1 a).comap (f.app a).hom := rfl

theorem map_apply (f : M ⟶ N) (Z a) : (GradedSubmodules.map f Z).1 a = (Z.1 a).map (f.app a).hom := rfl

theorem gc (f : M ⟶ N) : GaloisConnection (GradedSubmodules.map f) (pre f) := fun _ _ => forall_congr' fun _ => map_le_iff_le_comap

end

structure Budget (G : Type) where
  Γ : ℕ → Set G
  δ : ℝ
  anti : Antitone Γ
  nonneg : 0 ≤ δ

namespace Budget

variable {G ι : Type} (β : Budget G) {m n k : ℕ} {f g u : G → ℝ} {s : G}

def BoundedOnLevel (n : ℕ) (f : G → ℝ) : Prop := ∀ a ∈ β.Γ n, f a ≤ 2 ^ n * β.δ

variable {β}

theorem BoundedOnLevel.mono (h : β.BoundedOnLevel n f) (l : n ≤ m := by omega) : β.BoundedOnLevel m f :=
  fun a k => (h a (β.anti l k)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two l) β.nonneg)

theorem BoundedOnLevel.of_le (h : β.BoundedOnLevel n f) (l : ∀ a, g a ≤ f a) : β.BoundedOnLevel n g := fun a k => (l a).trans (h a k)

theorem BoundedOnLevel.zero (l : ∀ a ∈ β.Γ n, f a ≤ 0) : β.BoundedOnLevel n f := fun a m => (l a m).trans (mul_nonneg (by positivity) β.nonneg)

theorem BoundedOnLevel.add (h : β.BoundedOnLevel m f) (h' : β.BoundedOnLevel k g) (le : ∀ a, u a ≤ f a + g a) (l : m < n ∧ k < n := by omega) : β.BoundedOnLevel n u := fun a mem => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have := β.anti n.le_succ mem
  rw [pow_succ]; linarith [h.mono (m := n) (by omega) a this, h'.mono (m := n) (by omega) a this, le a]

theorem BoundedOnLevel.sum {s : Finset ι} {f : ι → G → ℝ} (h : ∀ i ∈ s, β.BoundedOnLevel m (f i)) (l : #s ≤ 2 ^ k) : β.BoundedOnLevel (m + k) fun a => ∑ i ∈ s, f i a := fun a mem => by
  have := β.nonneg
  refine (sum_le_card_nsmul _ _ _ fun i n => h i n a (β.anti (by omega) mem)).trans ?_
  grw [nsmul_eq_mul, l]; exact le_of_eq (by push_cast; ring)

variable [AddCommGroup G]

variable (β) in
def Allows (s : G) : Prop := ∀ n, ∀ a ∈ β.Γ (n + 1), a + s ∈ β.Γ n ∧ a - s ∈ β.Γ n

theorem Allows.mem (h : β.Allows s) {a} (m : a ∈ β.Γ (n + k)) {j : ℤ} (l : j.natAbs ≤ k) : a + j • s ∈ β.Γ n := by
  induction k generalizing a j with
  | zero => simpa [show j = 0 by omega]
  | succ k ih =>
    obtain p | rfl | p := lt_trichotomy j 0
    · convert ih (h _ a m).2 (j := j + 1) (by omega) using 1; module
    · simpa using β.anti (by omega) m
    · convert ih (h _ a m).1 (j := j - 1) (by omega) using 1; module

theorem BoundedOnLevel.shift (h : β.BoundedOnLevel m f) (p : β.Allows s) (j : ℤ) (l : m + j.natAbs ≤ n := by omega) : β.BoundedOnLevel n fun a => f (a + j • s) :=
  fun _ k => (h _ (p.mem (β.anti l k) le_rfl)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) β.nonneg)

theorem BoundedOnLevel.boundedOnLevel_shift (h : β.BoundedOnLevel m f) (p : β.Allows s) (j : ℕ) (l : m + j ≤ n := by omega) : β.BoundedOnLevel n fun a => f (a + j • s) := by
  simpa using h.shift (n := n) p j

theorem BoundedOnLevel.earlier {j : ℕ} (h : β.BoundedOnLevel m fun a => f (a + j • s)) (p : β.Allows s) (l : m + j ≤ n := by omega) : β.BoundedOnLevel n f := by
  simpa using h.shift (n := n) p (-j)

def rays (Γ : Set G) (s : G) (N : ℕ) {δ : ℝ} (p : 0 ≤ δ) : Budget G :=
  ⟨fun n => {a | ∃ c ∈ Γ, ∃ j : ℤ, j.natAbs + n ≤ N ∧ c + j • s = a}, δ, fun _ _ _ _ ⟨c, m, j, _, e⟩ => ⟨c, m, j, by omega, e⟩, p⟩

theorem allows_rays {Γ N δ} {p : 0 ≤ δ} : (rays Γ s N p).Allows s := by
  rintro n _ ⟨c, m, j, l, rfl⟩; exact ⟨⟨c, m, j + 1, by omega, by module⟩, c, m, j - 1, by omega, by module⟩

end Budget

end FormsAsCovers.Summit.Products.Rough
