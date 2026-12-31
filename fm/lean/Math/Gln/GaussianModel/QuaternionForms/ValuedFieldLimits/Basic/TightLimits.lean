import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Basic.WeakConvergenceOfLaws

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology
open scoped ENNReal

variable {ι κ : Type} {l : Filter ι} {l' : Filter κ} {U : Ultrafilter ι} {E E' : ι → Type} [∀ i, VField (E i)] [∀ i, VField (E' i)]
  {F F' K : Type} [VField F] [VField F'] [VField K] {a b : ∀ i, E i} {a' : ∀ i, E' i} {x : F} {y : F'} {s s' r : ℝ}
  {A : Type} [Ring A] [MulSemiringAction 𝔖 A] [Nominal A] {β γ δ : Type*} [MulAction 𝔖 γ] [MulAction 𝔖 δ] {z : γ} {w : δ}

theorem Limit.rank_eq (h : ∀ s, rks s x = rks s y) : ‖x‖ = ‖y‖ := (rank_le_of_rks fun s => (h s).le).antisymm (rank_le_of_rks fun s => (h s).ge)
theorem Limit.v_eq (h : ∀ s, rks s x = rks s y) : v x = v y := (v_le_v_of_rks fun s => (h s).ge).antisymm (v_le_v_of_rks fun s => (h s).le)

theorem Tight.smul_iff (g : 𝔖) : Tight l (fun i => g • a i) ↔ Tight l a := ⟨fun h => by simpa using h.smul g⁻¹, (·.smul g)⟩

theorem Limit.tight_act {ρ : ∀ i, Act A (𝒪 (E i))} (h : Lies univ ρ) (c : A) : Tight l fun i => (ρ i c : E i) :=
  .int _ ((lies_pair h (Nominal.lies c)).of fun g e => funext fun i =>
    (Act.smul_eq_iff.1 (congrArg (·.1 i) e) c).symm.trans (congrArg (ρ i ·.2) e))

namespace Lim

variable (Λ : Lim U E F)

@[ext] theorem ext {Λ Λ' : Lim U E F} (h : ∀ a, Tight U a → Λ a = Λ' a) : Λ = Λ' := by
  have : Λ.toFun = Λ'.toFun := funext fun a => by_cases (h a) fun n => (Λ.junk n).trans (Λ'.junk n).symm
  cases Λ; congr

@[simp] protected theorem map_zero : Λ (fun _ => 0) = 0 := by simpa using Λ.map_add .zero .zero

@[simp] protected theorem map_neg (a : ∀ i, E i) : Λ (fun i => -a i) = -Λ a := by
  by_cases h : Tight U a
  · exact eq_neg_of_add_eq_zero_left (by simp [← Λ.map_add h.neg h])
  · rw [Λ.junk h, Λ.junk fun k => h (by simpa using k.neg), neg_zero]

protected theorem map_sub (h : Tight U a) (k : Tight U b) : Λ (fun i => a i - b i) = Λ a - Λ b := by
  simp [sub_eq_add_neg, Λ.map_add h k.neg]

protected theorem map_pow (h : Tight U a) (n : ℕ) : Λ (fun i => a i ^ n) = Λ a ^ n := by
  induction n with
  | zero => simp
  | succ n k => simp only [pow_succ, Λ.map_mul (h.pow n) h, k]

protected theorem map_sum {t : Finset β} {a : β → ∀ i, E i} (h : ∀ j ∈ t, Tight U (a j)) :
    Λ (fun i => ∑ j ∈ t, a j i) = ∑ j ∈ t, Λ (a j) := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons j t _ k => rw [Finset.forall_mem_cons] at h; simp only [Finset.sum_cons, Λ.map_add h.1 (.sum h.2), k h.2]

theorem eq_iff (h : Tight U a) (k : Tight U b) : Λ a = Λ b ↔ ∀ s, Tendsto (fun i => rks s (a i - b i)) U (𝓝 0) := by
  rw [← sub_eq_zero, ← Λ.map_sub h k, (Λ.lawTo (h.sub k)).eq_zero_iff]

protected theorem congr (e : ∀ᶠ i in U, a i = b i) (h : Lies univ a := by exact Nominal.lies _) (k : Lies univ b := by exact Nominal.lies _) :
    Λ a = Λ b := by
  by_cases t : Tight U a
  · exact (Λ.eq_iff t (t.congr e k)).2 fun _ => tendsto_nhds_of_eventually_eq (e.mono (by simp +contextual))
  · rw [Λ.junk t, Λ.junk fun u => t (u.congr (e.mono fun _ => .symm) h)]

theorem apart (h : a ⫫ z) : Λ a ⫫ z := h.of fun g e => (Λ.map_smul g a).symm.trans (congrArg _ e)
theorem lies {S : Set Site} (h : Lies S a) : Lies S (Λ a) := h.of fun g e => (Λ.map_smul g a).symm.trans (congrArg _ e)

theorem le_v {e : EReal} (k : ∀ᶠ i in U, e ≤ v (a i)) : e ≤ v (Λ a) :=
  by_cases (fun t => (Λ.lawTo t).le_v k) fun t => by simp [Λ.junk t]

theorem rank_le (k : ∀ᶠ i in U, ‖a i‖ ≤ r) : ‖Λ a‖ ≤ r :=
  by_cases (fun t => (Λ.lawTo t).rank_le k) fun t => by simpa [Λ.junk t] using (norm_nonneg _).trans k.exists.choose_spec

theorem commute (k : ∀ᶠ i in U, Commute (a i) (b i)) : Commute (Λ a) (Λ b) := by
  by_cases t : Tight U a; swap; · simp [Λ.junk t]
  by_cases u : Tight U b; swap; · simp [Λ.junk u]
  rw [commute_iff_eq, ← Λ.map_mul t u, ← Λ.map_mul u t]
  exact Λ.congr k (t.mul u).lies (u.mul t).lies

theorem map_inverse (h : Tight U a) (k : Tight U fun i => Ring.inverse (a i)) (u : ∀ᶠ i in U, IsUnit (a i)) :
    IsUnit (Λ a) ∧ Λ (fun i => Ring.inverse (a i)) = Ring.inverse (Λ a) := by
  have e : Λ a * Λ (fun i => Ring.inverse (a i)) = 1 := by
    rw [← Λ.map_mul h k, ← Λ.map_one]
    exact Λ.congr (u.mono fun _ => Ring.mul_inverse_cancel _) (h.mul k).lies (Tight.one (l := U)).lies
  exact ⟨.of_mul_eq_one _ e, (Ring.inverse_unit (.mkOfMulEqOne _ _ e)).symm⟩

theorem tight_of_isUnit (u : IsUnit (Λ a)) : Tight U a ∧ Tight U fun i => Ring.inverse (a i) := by
  have t : Tight U a := by_contra fun n => u.ne_zero (Λ.junk n)
  refine ⟨t, Family.lies_of t.lies (by simp +contextual), fun ε p => ?_⟩
  obtain ⟨s, h⟩ := (Λ.lawTo t).isUnit_iff.1 u (1 - ε) (by linarith)
  refine ⟨-s - 1, h.mono fun i h => ?_⟩
  by_cases u : IsUnit (a i)
  · linarith [rks_add_rks_inverse_le (Ring.mul_inverse_cancel _ u) (s := s) (r := -s - 1) (by linarith)]
  · simpa [Ring.inverse_non_unit _ u]

def int (a : ∀ i, 𝒪 (E i)) : 𝒪 F := .mk (Λ fun i => a i) (Λ.le_v (by simp))

@[simp] theorem coe_int (a : ∀ i, 𝒪 (E i)) : (Λ.int a : F) = Λ fun i => a i := rfl

def intHom [Countable ι] : (∀ i, 𝒪 (E i)) →+* 𝒪 F := ⟨⟨⟨Λ.int, 𝒪.ext Λ.map_one⟩, fun a b => 𝒪.ext (Λ.map_mul (.int a) (.int b))⟩,
  𝒪.ext Λ.map_zero, fun a b => 𝒪.ext (Λ.map_add (.int a) (.int b))⟩

@[simp] theorem intHom_apply [Countable ι] (a : ∀ i, 𝒪 (E i)) : Λ.intHom a = Λ.int a := rfl

def hom (φ : ∀ i, A →ᵣ 𝒪 (E i)) : A →ᵣ 𝒪 F := have := ‹Nominal A›; ⟨⟨⟨⟨fun c => Λ.int (φ · c), by ext; simp⟩,
  fun c d => by ext; simp [Λ.map_mul (.hom φ c) (.hom φ d)]⟩, by ext; simp,
  fun c d => by ext; simp [Λ.map_add (.hom φ c) (.hom φ d)]⟩, fun _ _ => by ext; simp⟩

@[simp] theorem coe_hom (φ : ∀ i, A →ᵣ 𝒪 (E i)) (c : A) : (Λ.hom φ c : F) = Λ fun i => φ i c := rfl
theorem lawTo_hom (φ : ∀ i, A →ᵣ 𝒪 (E i)) (c : A) : LawTo U (fun i => (φ i c : E i)) (Λ.hom φ c : F) := Λ.lawTo (.hom φ c)

theorem tendsto_pt {R : Type} [NRing R] (φ : ∀ i, R →ᵣ 𝒪 (E i)) : Tendsto (fun i => (φ i).pt) U (𝓝 (Λ.hom φ).pt) := by
  rw [nhds_induced, tendsto_comap_iff]
  exact tendsto_pi_nhds.2 fun s => tendsto_pi_nhds.2 fun c => (Λ.lawTo_hom φ c).tendsto_lenTo s

def tightHom {B : Type} [Ring B] [MulSemiringAction 𝔖 B] (φ : ∀ i, B →ᵣ E i) (h : ∀ c, Tight U (φ · c)) : B →ᵣ F :=
  ⟨⟨⟨⟨fun c => Λ (φ · c), by simp⟩, by simp [Λ.map_mul, h]⟩, by simp, by simp [Λ.map_add, h]⟩, by simp⟩

@[simp] theorem tightHom_apply {B : Type} [Ring B] [MulSemiringAction 𝔖 B] (φ : ∀ i, B →ᵣ E i) (h c) : Λ.tightHom φ h c = Λ (φ · c) := rfl

def emb (φ : ∀ i, K →ᵥ E i) : K →ᵥ F := ⟨⟨⟨⟨⟨fun c => Λ (φ · c), by simp⟩, by simp [Λ.map_mul, Tight.image]⟩, by simp,
  by simp [Λ.map_add, Tight.image]⟩, by simp, fun c => Limit.rank_eq ((Λ.lawTo (.image φ c)).rks_eq (.of_rks_eq (by simp)))⟩,
  fun c => Limit.v_eq ((Λ.lawTo (.image φ c)).rks_eq (.of_rks_eq (by simp)))⟩

theorem emb_apply (φ : ∀ i, K →ᵥ E i) (c : K) : Λ.emb φ c = Λ (φ · c) := rfl
@[simp] theorem hom_int (φ : ∀ i, K →ᵥ E i) : Λ.hom (fun i => (φ i).int) = (Λ.emb φ).int := rfl

def act (ρ : ∀ i, Act A (𝒪 (E i))) (h : Lies univ ρ := by exact Nominal.lies _) : Act A (𝒪 F) :=
  have := ‹Nominal A›; ⟨⟨⟨fun c => Λ.int (ρ · c), fun c d => by ext; simp [Λ.map_mul, Limit.tight_act h]⟩, by ext; simp,
    fun c d => by ext; simp [Λ.map_add, Limit.tight_act h]⟩,
    let ⟨S, _, c, e⟩ := h; ⟨S, c, fun g f a => 𝒪.ext <| (congrArg Λ.toFun <| funext fun i =>
      congrArg 𝒪.val (Act.smul_eq_iff.1 (congrFun (e g f) i) a)).trans (Λ.map_smul g fun i => ρ i a)⟩⟩

variable {ρ : ∀ i, Act A (𝒪 (E i))}

@[simp] theorem coe_act {h} (c : A) : (Λ.act ρ h c : F) = Λ fun i => ρ i c := rfl
theorem _root_.QuaternionForms.Tight.act (h : Lies univ ρ) (c : A) : Tight l fun i => (ρ i c : E i) := Limit.tight_act h c
theorem lawTo_act {h} (c : A) : LawTo U (fun i => (ρ i c : E i)) (Λ.act ρ h c : F) := Λ.lawTo (.act h c)

theorem act_apart {h} (k : ρ ⫫ z) : Λ.act ρ h ⫫ z :=
  k.of fun g e => Act.smul_eq_iff.2 fun a => by ext; simp [fun i => Act.smul_eq_iff.1 (congrFun e i)]

theorem lies_act {h} {S : Set Site} (k : Lies S ρ) : Lies S (Λ.act ρ h) :=
  k.of fun g e => Act.smul_eq_iff.2 fun a => by ext; simp [fun i => Act.smul_eq_iff.1 (congrFun e i)]

instance unital_act {h} [∀ i, (ρ i).Unital] : (Λ.act ρ h).Unital := ⟨by ext; simp⟩

def image (φ : F →ᵥ F') : Lim U E F' := ⟨fun a => φ (Λ a), by simp, fun h k => by simp [Λ.map_add h k],
  fun h k => by simp [Λ.map_mul h k], by simp, fun h => (Λ.lawTo h).congr (by simp) (by simp), fun h => by simp [Λ.junk h]⟩

def restrict (φ : ∀ i, E' i →ᵥ E i) : Lim U E' F := ⟨fun a => Λ fun i => φ i (a i), by simp,
  fun h k => by simp [Λ.map_add, h, k], fun h k => by simp [Λ.map_mul, h, k], by simp,
  fun h => (Λ.lawTo (h.map φ)).congr (by simp) (by simp), fun h => Λ.junk (by simpa)⟩

@[simp] theorem image_apply (φ : F →ᵥ F') : Λ.image φ a = φ (Λ a) := rfl
@[simp] theorem restrict_apply (φ : ∀ i, E' i →ᵥ E i) : Λ.restrict φ a' = Λ fun i => φ i (a' i) := rfl

theorem exists_reindex {V : Ultrafilter κ} {f : κ → ι} (Λ : Lim V (fun j => E (f j)) F) (t : Tendsto f V U) :
    ∃ Λ' : Lim U E F, ∀ a, Tight U a → Λ' a = Λ fun j => a (f j) := by
  classical
  refine ⟨⟨fun a => if Tight U a then Λ fun j => a (f j) else 0, by simp, fun h k => ?_, fun h k => ?_, by simp [Tight.smul_iff], fun {a} h => ?_,
    by simp +contextual⟩, by simp +contextual⟩
  · simp [h, k, h.add k, Λ.map_add (h.comp t) (k.comp t)]
  · simp [h, k, h.mul k, Λ.map_mul (h.comp t) (k.comp t)]
  · have k := Λ.lawTo (h.comp t)
    obtain rfl : V.map f = U := Ultrafilter.coe_le_coe.1 t
    simp only [h, ite_true]; exact ⟨k.lt, k.gt⟩

end Lim

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible first | apply Lim.apart | apply Lim.act_apart)

end QuaternionForms
