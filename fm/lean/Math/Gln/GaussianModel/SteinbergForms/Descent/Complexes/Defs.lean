import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.Foundations.Classes.IntegerMatrices

noncomputable section

namespace SteinbergForms.Descent
open GaussianFoundations Lin.Sub Filter

variable {Ω Ω' : Lin} {J J' I : Type} [Preorder J] [Preorder J'] [DecidableEq I]

theorem app_eq_sum {ι κ M : Type} [AddCommGroup M] (f : Mat ι κ) (x : ι → M) (b) : f.app x b = ∑ a ∈ (f.row b).support, f.row b a • x a := rfl

theorem app_mem {ι ι' κ : Type} [Finite κ] {X : Ω.Sub κ} (f : Mat ι ι') {x : ι → κ → Ω.M} (h : ∀ i, x i ∈ X) (i) : (fun a => f.app (x · a) i) ∈ X := by
  convert sum_mem (t := (f.row i).support) fun j _ => zsmul_mem (h j) (f.row i j); simp [app_eq_sum]

theorem app_mem_pow {ι κ : Type} [Finite ι] [Finite κ] {X : Ω.Sub Unit} (f : Mat ι κ) {x} (h : x ∈ X.pow ι) : f.app x ∈ X.pow κ :=
  mem_pow.2 (app_mem f (mem_pow.1 h))

def keep {κ : Type} (p : κ → Prop) [DecidablePred p] : Mat κ κ := .of fun x a => if p a then x a else 0

@[simp] theorem keep_app {κ M : Type} [AddCommGroup M] (p : κ → Prop) [DecidablePred p] (x : κ → M) : (keep p).app x = fun a => if p a then x a else 0 :=
  Mat.of_app ..

variable (Ω J) in
structure Cx where
  ι : Type
  [finite : Finite ι]
  d : Mat ι ι
  sub : ℤ → J → Ω.Sub ι
  dd {M : Type} [AddCommGroup M] (x : ι → M) : d.app (d.app x) = 0
  mono (n) : Monotone (sub n)
  d_mem {n j x} : x ∈ sub n j → d.app x ∈ sub (n + 1) j
  bounded : ∀ᶠ n in cofinite, ∀ j, sub n j = ⊥

attribute [instance] Cx.finite
attribute [simp] Cx.dd

namespace Cx

variable (A E Q : Cx Ω J)

structure Hom where
  mat : Mat A.ι E.ι
  comm {M : Type} [AddCommGroup M] (x : A.ι → M) : E.d.app (mat.app x) = mat.app (A.d.app x)
  mem {n j x} : x ∈ A.sub n j → mat.app x ∈ E.sub n j

@[simps] def Hom.id : E.Hom E := ⟨1, by simp, by simp⟩

@[simps] def Hom.zero : A.Hom E := ⟨0, by simp, by simp⟩

variable {A E Q} in
@[simps] def Hom.comp (g : E.Hom Q) (f : A.Hom E) : A.Hom Q := ⟨g.mat.comp f.mat, by simp [f.comm, g.comm], fun h => by simpa using g.mem (f.mem h)⟩

def In (P : J → Class Ω) : Prop := ∀ n j, P j (E.sub n j)

abbrev single {ι : Type} [Finite ι] (X : J → Ω.Sub ι) (m : Monotone X) : Cx Ω J where
  ι := ι
  d := 0
  sub n j := if n = 0 then X j else ⊥
  dd := by simp
  mono n := by split; exacts [m, monotone_const]
  d_mem := by simp
  bounded := (eventually_cofinite_ne 0).mono fun _ h => by simp [h]

variable (Ω J) in
abbrev zero : Cx Ω J := single (fun _ => (⊥ : Ω.Sub Unit)) monotone_const

abbrev shift (m : ℤ := 1) : Cx Ω J where
  ι := E.ι
  d := -E.d
  sub n := E.sub (n + m)
  dd := by simp
  mono _ := E.mono _
  d_mem h := by simpa [add_right_comm _ 1 m] using E.d_mem h
  bounded := (add_left_injective m).tendsto_cofinite.eventually E.bounded

variable {A E} in
abbrev Hom.cone (f : A.Hom E) : Cx Ω J where
  ι := A.ι ⊕ E.ι
  d := .pair (-A.d.comp .fst) (f.mat.comp .fst + E.d.comp .snd)
  sub n j := (A.sub (n + 1) j).prod (E.sub n j)
  dd x := by ext (i | i) <;> simp [← Pi.neg_def, ← Pi.add_def, f.comm]
  mono _ _ _ l _ h := mem_prod.2 ⟨A.mono _ l (mem_prod.1 h).1, E.mono _ l (mem_prod.1 h).2⟩
  d_mem h := by
    obtain ⟨a, e⟩ := mem_prod.1 h
    simpa [← Pi.neg_def, ← Pi.add_def] using ⟨A.d_mem a, add_mem (f.mem a) (E.d_mem e)⟩
  bounded := by filter_upwards [A.shift.bounded, E.bounded] with n a e j; ext; simp [show A.sub _ j = ⊥ from a j, e, funext_iff]

abbrev comap (f : J' → J) (m : Monotone f) : Cx Ω J' :=
  { E with sub n j := E.sub n (f j), mono n := (E.mono n).comp m, d_mem := E.d_mem, bounded := E.bounded.mono fun _ h _ => h _ }

abbrev cut (X : Ω.Sub Unit) : Cx Ω J :=
  { E with
    sub n j := E.sub n j ⊓ X.pow _
    mono n _ _ l := inf_le_inf_right _ (E.mono n l)
    d_mem h := ⟨E.d_mem h.1, app_mem_pow _ h.2⟩
    bounded := E.bounded.mono fun _ h _ => by simp [h] }

abbrev map (φ : GaussianFoundations.Hom Ω Ω') : Cx Ω' J :=
  { E with
    sub n j := φ (E.sub n j)
    mono n _ _ l := φ.mono (E.mono n l)
    d_mem h := φ.le_comap (f := E.d) (fun _ => E.d_mem) h
    bounded := E.bounded.mono fun _ h _ => by simp [h] }

def cycles (n : ℤ) (j : J) : Ω.Sub E.ι := E.sub n j ⊓ ker E.d

def bounds (n : ℤ) (j : J) : Ω.Sub E.ι := (E.sub (n - 1) j).map E.d

section
variable [Ranked Ω]

def h (n : ℤ) (j : J) : ℝ := exc (E.cycles n j) (E.bounds n j)

def size (j : J) : ℝ := ∑ᶠ n, E.h n j

def below (n : ℤ) (j : J) : ℝ := ∑ᶠ i : ℕ, (-1) ^ i * E.h (n - 1 - i) j

def euler (j : J) : ℝ := ∑ᶠ n : ℤ, (-1) ^ n * E.h n j

variable {A E} in
def Hom.rank (f : A.Hom E) (n : ℤ) (j : J) : ℝ := exc ((A.cycles n j).map f.mat) (E.bounds n j)

end

variable (G : Cx Ω (Finset I))

def arrow (k : I) (x : Ω.Sub Unit) :
    ((G.comap (·.erase k) fun _ _ => Finset.erase_subset_erase k).cut x).Hom (G.comap (insert k) fun _ _ => Finset.insert_subset_insert k) :=
  ⟨1, by simp, fun h => by simpa using G.mono _ ((Finset.erase_subset ..).trans (Finset.subset_insert ..)) h.1⟩

def koszul (x : I → Ω.Sub Unit) (l : List I) : Cx Ω (Finset I) := l.foldr (fun k G => (G.arrow k (x k)).cone) G

end Cx

variable (Ω I) in
structure Test where
  κ : Type
  [finite : Finite κ]
  coins : Finset I
  deg : κ → ℤ
  corner : κ → Finset I
  d : Mat κ κ
  sub : Ω.Sub κ
  corner_subset (a) : corner a ⊆ coins
  dd {M : Type} [AddCommGroup M] (x : κ → M) : d.app (d.app x) = 0
  support {a b} : d.row b a ≠ 0 → deg b = deg a + 1 ∧ corner a ⊆ corner b
  d_mem {x} : x ∈ sub → d.app x ∈ sub
  graded {x} (n S) : x ∈ sub → (fun a => if deg a = n ∧ corner a = S then x a else 0) ∈ sub

attribute [instance] Test.finite
attribute [simp] Test.dd

namespace Test

variable (T : Test Ω I) {A E : Cx Ω (Finset I)}

def part (S : Finset I) : Ω.Sub T.κ := T.sub.map (keep (T.corner · = S))

def sign (a : T.κ) : ℤ := (T.deg a).negOnePow

theorem d_sign {M : Type} [AddCommGroup M] (x : T.κ → M) (b) : T.d.app (fun a => T.sign a • x a) b = -(T.sign b • T.d.app x b) := by
  simp only [app_eq_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a m => by simp [sign, (T.support (Finsupp.mem_support_iff.1 m)).1, Int.negOnePow_succ, smul_comm (T.d.row b a)]

abbrev act (G : Cx Ω (Finset I)) : Cx Ω (Finset I) where
  ι := G.ι × T.κ
  d := .of (fun x p => T.sign p.2 • G.d.app (fun i => x (i, p.2)) p.1 + T.d.app (fun a => x (p.1, a)) p.2) fun g _ _ => by simp [Mat.app_natural]
  sub n S := T.sub.right _ ⊓ inter fun a => (G.sub (n - T.deg a) (S \ T.coins ∪ T.corner a)).comap (.pull (·, a))
  dd x := by
    ext ⟨i, b⟩
    simp only [Mat.of_app, ← Pi.add_def, map_add]
    simp only [Pi.add_apply, T.d_sign, G.d.app_comm T.d fun i a => x (i, a)]
    simp [← Pi.smul_def, map_zsmul, -zsmul_eq_mul]
  mono n _ _ l _ h := ⟨h.1, mem_inter.2 fun a => G.mono _ (Finset.union_subset_union_left (Finset.sdiff_subset_sdiff l le_rfl)) (mem_inter.1 h.2 a)⟩
  d_mem {n S x} h := by
    simp only [mem_inf, mem_right, mem_inter, Lin.Sub.mem_comap, Mat.of_app, Mat.pull_app] at h ⊢
    refine ⟨fun i => add_mem (s := T.sub) ?_ (T.d_mem (h.1 i)), fun b => add_mem (s := G.sub _ _) ?_ ?_⟩
    · have m := app_mem G.d h.1 i
      have := Fintype.ofFinite T.κ
      convert sum_mem (t := Finset.univ.image fun a => (T.deg a, T.corner a)) fun p _ => zsmul_mem (T.graded p.1 p.2 m) p.1.negOnePow with a
      rw [Finset.sum_apply, Finset.sum_eq_single_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))] <;> aesop (add simp sign)
    · rw [add_sub_right_comm]; exact zsmul_mem (G.d_mem (h.2 b)) (T.sign b)
    · convert sum_mem (S := G.sub (n + 1 - T.deg b) (S \ T.coins ∪ T.corner b)) (t := (T.d.row b).support) (f := fun a => T.d.row b a • fun i => x (i, a))
        fun a m => zsmul_mem ?_ _
      · simp [app_eq_sum]
      obtain ⟨e, l⟩ := T.support (Finsupp.mem_support_iff.1 m)
      rw [e, add_sub_add_right_eq_sub]; exact G.mono _ (Finset.union_subset_union_right l) (h.2 a)
  bounded := by
    filter_upwards [eventually_all.2 fun a => (sub_left_injective (b := T.deg a)).tendsto_cofinite.eventually G.bounded] with n h S
    refine le_bot_iff.1 fun x m => mem_bot.2 (funext fun p => ?_)
    have := mem_inter.1 m.2 p.2
    simp only [h, Lin.Sub.mem_comap, Mat.pull_app, Lin.Sub.mem_bot] at this
    exact congrFun this p.1

def actHom (f : A.Hom E) : (T.act A).Hom (T.act E) where
  mat := .of (fun x p => f.mat.app (fun i => x (i, p.2)) p.1) fun g _ _ => by simp [Mat.app_natural]
  comm x := by
    ext ⟨i, b⟩
    simp only [Mat.of_app, ← Pi.add_def, map_add]
    simp [f.mat.app_comm T.d fun i a => x (i, a), ← Pi.smul_def, map_zsmul, f.comm, -zsmul_eq_mul]
  mem {n S x} h := by
    simp only [mem_inf, mem_right, mem_inter, Lin.Sub.mem_comap, Mat.of_app, Mat.pull_app] at h ⊢
    exact ⟨app_mem f.mat h.1, fun a => f.mem (h.2 a)⟩

abbrev map (φ : GaussianFoundations.Hom Ω Ω') : Test Ω' I :=
  { T with
    sub := φ T.sub
    d_mem h := φ.le_comap (f := T.d) (fun _ => T.d_mem) h
    graded n S h := by
      simpa using φ.le_comap (f := keep fun a => T.deg a = n ∧ T.corner a = S) (Y := T.sub) (fun _ m => by simpa using T.graded n S m) h }

end Test

end SteinbergForms.Descent
