import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.Ulrich.NearlyFree
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers.Ulrich
open Finset Function
variable {S ι α : Type} [Ring S] [Algebra ℂ S] [HasDim S] [Fintype ι] [Fintype α] {t : ℂ} {f : Bool} {j : ι} {a b d : ι →₀ ℕ}

def power (e : ι →₀ ℕ) (z : ι → ℂ) : ℂ := ∏ j, z j ^ e j

@[simp] theorem power_zero (z : ι → ℂ) : power 0 z = 1 := by simp [power]

@[simp] theorem power_add (z) : power (a + b) z = power a z * power b z := by simp [power, pow_add, prod_mul_distrib]

@[simp] theorem power_single (n z) : power (.single j n) z = z j ^ n := by rw [power, Fintype.prod_eq_single j] <;> simp +contextual

theorem eq_zero_of_power {M : Type} [AddCommGroup M] [Module ℂ M] {e : α → ι →₀ ℕ} {v : α → M} (inj : Injective e)
    (h : ∀ z, ∑ i, power (e i) z • v i = 0) (i) : v i = 0 := by
  classical
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_
  have : ∑ i, MvPolynomial.monomial (e i) (φ (v i)) = 0 :=
    MvPolynomial.funext fun z => by simpa [MvPolynomial.eval_monomial, power, mul_comm] using congr(φ $(h z))
  simpa [MvPolynomial.coeff_sum, inj.eq_iff] using congrArg (·.coeff (e i)) this

def twist (e a : ι →₀ ℕ) (f : Bool) (j : ι) : ℤ := bif f then e j else a j + 1 - e j

variable [DecidableEq ι] (N : ℕ)

variable (ι) in
def box : Finset (ι →₀ ℕ) := Iic (Finsupp.equivFunOnFinite.symm fun _ => N)

theorem mem_box : a ∈ box ι N ↔ ∀ j, a j ≤ N := mem_Iic

theorem card_box : #(box ι N) = (N + 1) ^ Fintype.card ι := by simp [box, card_Iic]

namespace Stage
variable (s : Stage S ι t)

abbrev Y := s.X × (ι → ℂ)

def Q (f : Bool) (j : ι) (y : s.Y) : Pt ℂ := (s.P f j y.1).scale (bif f then y.2 j else 1)

def mark (e : ι →₀ ℕ) : (s.X → s.M) →ₗ[S] s.Y → s.M := act S _ (fun y : s.Y => power e y.2) ∘ₗ .funLeft S _ Prod.fst

@[simp] theorem mark_apply (e Φ y) : s.mark e Φ y = power e y.2 • Φ y.1 := rfl

abbrev U := ∀ e : box ι N, s.W (twist e 0)

def sum : s.U N →ₗ[S] s.Y → s.M := ∑ e : box ι N, s.mark e ∘ₗ (s.W (twist e 0)).subtype ∘ₗ .proj e

@[simp] theorem sum_apply (u y) : s.sum N u y = ∑ e : box ι N, power e y.2 • (u e).1 y.1 := by simp [sum]

def HasDeg (f : Bool) (a : ι →₀ ℕ) (g : s.Y → ℂ) : Prop :=
  ∃ r, (∀ γ, ∀ Φ ∈ s.W γ, act S _ r Φ ∈ s.W (γ + step f a)) ∧ ∀ y, g y = power (bif f then a else 0) y.2 * r y.1

section
variable {s} {g g' : s.Y → ℂ}

theorem HasDeg.one : s.HasDeg f 0 1 := ⟨1, fun γ Φ m => by simpa [act], by simp⟩

theorem HasDeg.mul : s.HasDeg f a g → s.HasDeg f b g' → s.HasDeg f (a + b) (g * g')
  | ⟨r, m, e⟩, ⟨r', m', e'⟩ => ⟨r' * r, fun γ Φ h => by simpa [act, add_assoc, mul_smul] using m' _ _ (m _ _ h), fun y => by cases f <;> simp [e, e'] <;> ring⟩

theorem HasDeg.pow (h : s.HasDeg f a g) : ∀ n : ℕ, s.HasDeg f (n • a) (g ^ n)
  | 0 => by simpa using .one
  | n + 1 => by simpa only [pow_succ, succ_nsmul] using (h.pow n).mul h

theorem HasDeg.coord {n} (h : IsCoord (piPt (s.Q f j)) n g) : s.HasDeg f (.single j n) g := by
  cases h <;> [use (s.pt f j).x₀; use (s.pt f j).x₁; use (s.pt f j).η] <;>
    exact ⟨fun _ _ => s.act_mem (by constructor), by cases f <;> simp [Q, pt]⟩

theorem HasDeg.mono (h : d ≤ a) : s.HasDeg f a fun y => mono (s.Q f · y) a d := by
  have (u : Finset ι) : s.HasDeg f (∑ j ∈ u, .single j (a j)) (∏ j ∈ u, (piPt (s.Q f j)).x₀ ^ (a j - d j) * (piPt (s.Q f j)).x₁ ^ d j) := by
    induction u using cons_induction with
    | empty => exact .one
    | cons j u _ i =>
      rw [sum_cons, prod_cons]; refine .mul ?_ i
      convert ((coord (s := s) (f := f) (j := j) .x₀).pow (a j - d j)).mul ((coord (j := j) .x₁).pow (d j))
      rw [← add_smul, Nat.sub_add_cancel (h j)]; simp
  convert this univ <;> simp [Ulrich.mono]

end

theorem free (f a) : realDim (comb (s.sum N) fun (d : Iic a) y => mono (s.Q f · y) a d).ker ≤
    ∑ e : box ι N, realDim (comb (s.W (twist e 0)).subtype fun d : Iic a => mono (s.pt f) a d).ker := by
  let T : (∀ e : box ι N, Iic a → s.W (twist e 0)) →ₗ[S] Iic a → s.U N := ⟨⟨swap, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  rw [← realDim_pi]
  grw [← realDim_map_le T]
  refine realDim_mono fun u m => ⟨swap u, fun e _ => funext fun x => ?_, rfl⟩
  have (d : Iic a) (y : s.Y) : mono (s.Q f · y) a d = power (bif f then a else 0) y.2 * mono (s.P f · y.1) a d := by
    cases f; simp [Q]
    rw [mono, mono, power, ← prod_mul_distrib]; congr! 1 with j
    obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le (mem_Iic.1 d.2 j)
    simp [Q, e]; ring
  refine eq_zero_of_power (v := fun e : box ι N => comb (s.W (twist e 0)).subtype _ (u · e) x)
    ((add_right_injective (bif f then a else 0)).comp Subtype.val_injective) (fun z => .trans ?_ (congrFun m (x, z))) e
  simp only [comb_apply, sum_apply, smul_sum, smul_smul, this]; rw [sum_comm]; congr! 3
  simp [pt]; ring

theorem le_realDim_ker_comb {g : α → s.Y → ℂ} {k} (h : ∀ i, ∃ f, s.HasDeg f a (g i)) (l : ∀ j, a j ≤ k) :
    Fintype.card α * realDim (⊤ : Submodule S (s.U N)) - ∑ e : box ι (N + k), realDim (s.W (twist e a)) ≤ realDim (comb (s.sum N) g).ker := by
  have l : (comb (s.sum N) g).range ≤ ⨆ e : box ι (N + k), (s.W (twist e a)).map (s.mark e) := by
    rintro _ ⟨u, rfl⟩
    simp only [comb_eq, sum, LinearMap.sum_apply, map_sum]
    refine sum_mem fun i _ => sum_mem fun e _ => ?_
    obtain ⟨f, r, m, q⟩ := h i
    refine Submodule.mem_iSup_of_mem ⟨e.1 + bif f then a else 0, (mem_box _).2 fun j => add_le_add ((mem_box N).1 e.2 j) (by cases f <;> simp [l])⟩
      ⟨act S _ r (u i e).1, ?_, by ext; simp [q]; module⟩
    rw [SetLike.mem_coe]; convert m _ _ (u i e).2; ext g j; cases f <;> cases g <;> simp [twist] <;> ring
  have l := (realDim_mono l).trans ((realDim_iSup_le _).trans (sum_le_sum fun _ _ => realDim_map_le ..))
  rw [← Nat.card_eq_fintype_card, ← realDim_top_fun, ← realDim_range_add_ker (comb (s.sum N) g)]; linarith

theorem le_realDim_iInf_ker {m} (p : Fin m → Pencil ι) (a) : Fintype.card ((Fin m → Fin 2) × Iic a) * realDim (⊤ : Submodule S (s.U N)) -
    ∑ e : box ι N, realDim ((Submodule.pi .univ fun _ => s.W (twist e a)).map (s.segre p)) ≤
      realDim (⨅ r, (comb (s.sum N) fun (q : _ × Iic a) y => segreTensorMatrix .I (s.Q · · y) p r q.1 * mono (s.Q false · y) a q.2).ker) := by
  rw [← LinearMap.ker_pi]
  generalize hF : (LinearMap.pi _ : ((Fin m → Fin 2) × Iic a → s.U N) →ₗ[S] (Fin m → Fin 2) → s.Y → s.M) = F
  obtain ⟨w, e⟩ : ∃ w : s.Y → ℂ, ∀ y r c, segreTensorMatrix .I (s.Q · · y) p r c = w y * segreTensorMatrix .I (s.P · · y.1) p r c :=
    ⟨fun y => ∏ j, (bif (p j).flavour then y.2 (p j).a else 1) ^ 2 * (bif (p j).flavour then y.2 (p j).b else 1) ^ 2, fun y r c => by
      simp only [segreTensorMatrix, Q, Pt.turn_scale, Pt.segre_scale, prod_mul_distrib]⟩
  choose r m q using fun d : Iic a => HasDeg.mono (s := s) (f := false) (mem_Iic.1 d.2)
  have l : F.range ≤ ⨆ e : box ι N, ((Submodule.pi .univ fun _ => s.W (twist e a)).map (s.segre p)).map ((act S _ w ∘ₗ s.mark e).compLeft _) := by
    rintro _ ⟨u, rfl⟩
    have : F u = ∑ e : box ι N, (act S _ w ∘ₗ s.mark e).compLeft _ (s.segre p fun c => ∑ d, act S _ (r d) (u (c, d) e).1) := by
      ext c y
      simp only [← hF, LinearMap.pi_apply, comb_apply, sum_apply, smul_sum, Finset.sum_apply, e, q]; rw [sum_comm]; congr! 1
      simp [segre, Fintype.sum_prod_type, smul_sum, smul_smul]; congr! 3; ring
    refine this ▸ Submodule.sum_mem_iSup fun e => ⟨_, ⟨_, fun c _ => Submodule.sum_mem _ fun d _ => ?_, rfl⟩, rfl⟩
    convert m d _ _ (u (c, d) e).2; ext g j; cases g <;> simp [twist]; ring
  have l := (realDim_mono l).trans ((realDim_iSup_le _).trans (sum_le_sum fun _ _ => realDim_map_le ..))
  rw [← Nat.card_eq_fintype_card, ← realDim_top_fun, ← realDim_range_add_ker F]; linarith
