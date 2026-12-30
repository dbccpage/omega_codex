import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.SharpLaw.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Defs

noncomputable section

namespace FormsAsCovers.Blur.Thick.Ladder
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Volume Filter Topology
open Grand.Variety hiding Term
open Submodule (span subset_span)
open FormsAsCovers.Blur.True (Close)
open scoped Pointwise

variable {K F E J : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] [Module ℚ E] {𝓒 : Counter K F late} {U U' W N N' M : ℕ → Finset F} {v ε δ δ' : ℝ} {k k' : ℕ}

variable (F) in
structure Term where
  n : ℕ
  P : Finset F
  κ : ℝ

variable (𝓒) in
def terms : Filter (Term F) where
  sets := {S | ∃ s : List (ℕ → Finset F), ∀ P κ, s.Forall (Reads K late 𝓒.tail P κ) → ∀ᶠ n in late.toFilter, Term.mk n (P n) (κ n) ∈ S}
  univ_sets := ⟨[], by simp⟩
  sets_of_superset := fun ⟨s, h⟩ l => ⟨s, fun P κ r => (h P κ r).mono fun _ m => l m⟩
  inter_sets := fun ⟨s, h⟩ ⟨t, k⟩ => ⟨s ++ t, fun P κ r => (h P κ (List.forall_append.1 r).1).and (k P κ (List.forall_append.1 r).2)⟩

theorem eventually_sep (N : ℕ → Finset F) : ∀ᶠ j in terms 𝓒, 0 < j.κ ∧ Volume.Sep (N j.n) j.P := ⟨[N], fun _ _ r => .of_forall fun n => ⟨r.pos n, r.apart.1 n⟩⟩

theorem tendsto_term : Tendsto Term.n (terms 𝓒) late := fun _ h => ⟨[], fun _ _ _ => h⟩

theorem tendsto_tail (N) (p : 0 < v) : Tendsto (fun j => tail K (v * j.κ) (N j.n * j.P)) (terms 𝓒) (𝓝 (𝓒.tail N v)) := fun _ h => ⟨[N], fun _ _ r => r.tendsto p h⟩

def Term.pad (j : Term F) (σ : F) (N : ℕ → Finset F) : Set F := {σ} * (N j.n * j.P)

theorem Term.pad_sup (j : Term F) (σ) : j.pad σ (N ⊔ M) = j.pad σ N ∪ j.pad σ M := by
  simp only [pad, Pi.sup_apply, Finset.sup_eq_union, Finset.coe_union, Set.union_mul, Set.mul_union]

theorem Term.pad_mul (j : Term F) (σ) : j.pad σ (N * M) = {σ} * (N j.n : Set F) * (M j.n * j.P) := by simp only [pad, Pi.mul_apply, Finset.coe_mul, mul_assoc]

theorem Term.pad_single (j : Term F) (σ d) : j.pad σ (single d * M) = j.pad (σ * d j.n) M := by
  rw [pad_mul, single_apply, Finset.coe_singleton, Set.singleton_mul_singleton, pad]

variable (𝓒) (a : J → F) (ε) in
def Falls (U : ℕ → Finset F) (k : ℕ) (δ : ℝ) (N N' : ℕ → Finset F) : Prop := ∀ η > 0, ∀ᶠ j in terms 𝓒, ∀ ⦃e σ⦄ ⦃S : Set F⦄ ⦃k₀ δ₀ ρ⦄, Term.pad j σ U ⊆ span Kᵐᵒᵖ S →
  NearlyBoundedDimension K a 8 ε e S k₀ 1 δ₀ ρ (j.pad σ N') → NearlyBoundedDimension K a 8 ε e S (k₀ + k) 1 (δ₀ + δ + η) (ρ + j.κ * η) (j.pad σ N)

def balls (t t' : ℕ → F) : List 𝔖 → ℕ → ℕ → Finset F
  | [], _ => 1
  | g :: l, 0 => single (g • t') * balls t t' l 0
  | g :: l, r + 1 => single (g • t') * balls t t' l (r + 1) ⊔ single (g • t) * balls t t' l r

theorem coe_balls (t t' : ℕ → F) (l r n) : (balls t t' l r n : Set F) = ball (t n) (t' n) l r := by
  induction l generalizing r with
  | nil => simp [balls, ball]
  | cons g l ih => cases r <;> simp [balls, ball, ih]

namespace Falls
variable {a : J → F}

theorem refl : Falls 𝓒 ε a U 0 0 N N := fun η p => (eventually_sep N).mono fun _ z _ _ _ _ _ _ _ h => h.mono le_rfl le_rfl (by linarith) (by nlinarith [z.1])

theorem mono (h : Falls 𝓒 ε a U k δ N N') (l : k ≤ k') (l' : δ ≤ δ') : Falls 𝓒 ε a U k' δ' N N' :=
  fun η p => (h η p).mono fun _ h _ _ _ _ _ _ s f => (h s f).mono (by omega) le_rfl (by linarith) le_rfl

theorem trans (h : Falls 𝓒 ε a U k δ N M) (h' : Falls 𝓒 ε a U' k' δ' M N') : Falls 𝓒 ε a (U ⊔ U') (k + k') (δ + δ') N N' := fun η p => by
  filter_upwards [h _ (half_pos p), h' _ (half_pos p)] with j h h' e σ S k₀ δ₀ ρ s f
  rw [j.pad_sup, Set.union_subset_iff] at s
  exact (h s.1 (h' s.2 f)).mono (by omega) le_rfl (by linarith) (by linarith)

theorem mul (h : Falls 𝓒 ε a U k δ N N') (d) : Falls 𝓒 ε a (single d * U) k δ (single d * N) (single d * N') :=
  fun η p => (h η p).mono fun j h _ _ _ _ _ _ => by simp only [j.pad_single]; exact (h ·)

theorem close (w : 𝓒.HasMult W v) (le : 𝓒.StableHullLe N W) : Falls 𝓒 ε a N 0 0 N W := fun η p => ⟨[W, N ⊔ W], fun P κ r => by
  have z := w.nonneg
  refine (w.eventually_excess_lt (θ := η) le_sup_right r.1 r.2 one_pos (by rw [w.sup le _ (by linarith)]; simp [p])).mono fun n l e σ S k₀ δ₀ ρ s f => ?_
  refine (f.close ((Set.finite_singleton _).mul ((N n).finite_toSet.mul (P n).finite_toSet)) s (.of_excess (ε := η) (r.1.pos n).le ?_)).mono le_rfl le_rfl (by simp) le_rfl
  simp only [Term.pad, Set.singleton_mul, ← Finset.coe_mul]
  exact ((excess_lmul ..).trans (excess_mono (one_mul _).le (Finset.coe_subset.2 (Finset.mul_subset_mul_right Finset.subset_union_left)) le_rfl)).trans_lt l⟩

theorem trade (i : J) {t t' : ℕ → F} {l : List 𝔖} {r : ℕ} (near : ∀ᶠ n in late, ‖t n - t' n * a i‖ ≤ ε) (len : l.length = 8 * r)
    (pair : l.Pairwise fun g h => g • (t, t', a i) ⫫ h • (t, t', a i)) (off : ∀ g ∈ l, ∀ n, ∀ c ∈ W n, g • (t n, t' n, a i) ⫫ c) (X) :
    Falls 𝓒 ε a (balls t t' l l.length * W) l.length (2⁻¹ ^ r) (single (l.map (· • t)).prod * W ⊔ X) (balls t t' l r * W ⊔ X) := fun η p => by
  filter_upwards [tendsto_term.eventually near, eventually_sep W, l.finite_toSet.eventually_all.2 fun g _ => eventually_sep (𝓒 := 𝓒) fun n => {g • t n, g • t' n, g • a i}]
    with j near z sep e σ S k₀ δ₀ ρ s f
  rw [j.pad_mul, coe_balls] at s; rw [j.pad_sup, j.pad_mul, coe_balls] at f
  rw [j.pad_sup, j.pad_single, Pi.list_prod_apply, List.map_map]
  refine (f.trade i _ _ _ _ _ _ near len.le ((W _).finite_toSet.mul j.P.finite_toSet) (pair.imp fun {g h} k => ?_) (fun g m => ?_) s).mono le_rfl le_rfl (by linarith) (by nlinarith [z.1])
  · have e (g f : 𝔖) (e : f • g • (t, t', a i) = g • (t, t', a i)) : f • g • (t j.n, t' j.n, a i) = g • (t j.n, t' j.n, a i) := congrArg (fun x => (x.1 j.n, x.2.1 j.n, x.2.2)) e
    exact ((k.of (e g)).symm.of (e h)).symm
  rintro _ ⟨x, a, y, b, rfl⟩
  exact ((off g m _ x a).symm.of₂ (y := y) (by simpa [Volume.Sep, apart_comm (x := y)] using fun s k => (sep g m).2 s k y b) fun _ a b => by simp only [smul_mul', a, b]).symm

theorem finsetSup {ι : Type} {U N N' : ι → ℕ → Finset F} (h : ∀ i X, Falls 𝓒 ε a (U i) k δ (N i ⊔ X) (N' i ⊔ X)) (s : Finset ι) (X) :
    Falls 𝓒 ε a (s.sup U) (s.card * k) (s.card * δ) (s.sup N ⊔ X) (s.sup N' ⊔ X) := by
  induction s using Finset.cons_induction generalizing X with
  | empty => simpa using refl
  | cons i s _ ih =>
    simp only [Finset.sup_cons, sup_assoc, Finset.card_cons]
    exact ((h i _).trans (by simpa only [sup_left_comm _ (N' i)] using ih (N' i ⊔ X))).mono (by linarith) (by push_cast; linarith)

end Falls

theorem exists_copies {α β : Type} [MulAction 𝔖 α] [Nominal α] [MulAction 𝔖 β] [Nominal β] (x : α) (y : β) (k : ℕ) :
    ∃ l : List 𝔖, l.length = k ∧ l.Pairwise (fun g h => g • x ⫫ h • x) ∧ ∀ g ∈ l, g • x ⫫ y := by
  induction k with
  | zero => exact ⟨[], by simp⟩
  | succ k ih =>
    obtain ⟨l, e, p, o⟩ := ih
    obtain ⟨g, a⟩ := exists_apart_copy x (y, fun i => l.get i • x)
    rw [apart_prod] at a
    exact ⟨g :: l, by simp [e], p.cons (List.forall_mem_iff_get.2 fun i => (a.2.symm.apply i).symm), List.forall_mem_cons.2 ⟨a.1, o⟩⟩

theorem prod_copies {x y : ℕ → F} {l : List 𝔖} (p : l.Pairwise fun g h => g • y ⫫ h • x) : (l.map (· • (x * y))).prod = (l.map (· • x)).prod * (l.map (· • y)).prod := by
  induction p with
  | nil => simp
  | @cons g l h _ ih =>
    simp only [List.map_cons, List.prod_cons, ih]; rw [smul_mul']
    exact (Commute.list_prod_right _ _ (List.forall_mem_map.2 fun f m => funext fun n => (OpField.tensor (((h f m).apply n).symm.apply n).symm).1)).mul_mul_mul_comm _ _

namespace Rungs
variable {𝓜 : Monos E 𝓒} {P : Set E} {d : ℕ} (R : Rungs 𝓜 P d) {s : ℚ} {t t' : ℕ → F}
include R

theorem balls (h : 𝓜.Below (single t) ((9 / 8 : ℚ) • P)) (h' : 𝓜.Below (single t') ((8⁻¹ : ℚ) • P)) (w : 𝓜.Below W (s • P)) (p : 0 < s) (l : List 𝔖) (r : ℕ) :
    𝓜.Below (balls t t' l r * W) ((l.length / 8 + r + s) • P) := by
  induction l generalizing r with
  | nil => rw [Ladder.balls, one_mul]; exact R.mono w p.le (by simp)
  | cons g l ih =>
    replace h := h.copy fun _ => g; replace h' := h'.copy fun _ => g
    rw [copy_single] at h h'
    cases r <;> simp only [Ladder.balls, sup_mul', mul_assoc, List.length_cons]
    · exact R.mul h' (ih _) (by norm_num) (by positivity) (by push_cast; linarith)
    · exact (R.mul h' (ih _) (by norm_num) (by positivity) (by push_cast; linarith)).sup (R.mul h (ih _) (by norm_num) (by positivity) (by push_cast; linarith))

theorem prod (h : 𝓜.Below (single t) ((8⁻¹ : ℚ) • P)) (w : 𝓜.Below W (s • P)) (p : 0 < s) (l : List 𝔖) : 𝓜.Below (single (l.map (· • t)).prod * W) ((l.length / 8 + s) • P) := by
  induction l with
  | nil => simpa
  | cons g l ih =>
    replace h := h.copy fun _ => g
    rw [copy_single] at h; rw [List.map_cons, List.prod_cons, map_mul, mul_assoc, List.length_cons]
    exact R.mul h ih (by norm_num) (by positivity) (by push_cast; linarith)

variable [Serves K F]

theorem exists_halve (p : 0 < ε) : ∃ (J : Type) (_ : Fintype J) (a : J → F), ∀ r > (0 : ℕ), ∀ N N', 𝓜.Below N ((8 * r : ℚ) • P) → 𝓜.Fills N' ((4 * r : ℚ) • P) →
    ∃ D U, IsUnit D ∧ 𝓜.Below (single D) ((2 * r : ℚ) • P) ∧ 𝓜.Below U ((12 * r : ℚ) • P) ∧ Falls 𝓒 ε a U (Fintype.card J * (8 * r)) (Fintype.card J / r) (single D * N) N' := by
  obtain ⟨S, sub, net⟩ := R.exists_net
  obtain ⟨τ, unit, low, h⟩ := R.exists_common p S (t := 8⁻¹) (by norm_num)
  choose a U σ mono low' near using fun ψ : S => h ψ ψ.2
  refine ⟨S, inferInstance, a, fun r z N N' below fills => ?_⟩
  have r0 : (0 : ℚ) < r := mod_cast z
  obtain ⟨W, -, w, -⟩ := R.fills (t := 2 * r) (by positivity)
  obtain ⟨l, len, pair, off⟩ := exists_copies (τ, U, σ, a) (fun x : (n : ℕ) × W n => x.2.1) (8 * r)
  have deg (i : S) := R.balls (t := τ * U i) (map_mul (single (F := F)) τ (U i) ▸
    R.mul low (.of_mono (mono i) (Set.smul_mem_smul_set (a := (1 : ℚ)) (sub i.2) |> Set.mem_of_eq_of_mem (one_smul ..).symm)) (by norm_num) one_pos (by norm_num)) (low' i) w.below (by positivity) l
  have e (i) (g f : 𝔖) (e : f • g • (τ, U, σ, a) = g • (τ, U, σ, a)) : f • g • (τ * U i, σ i, a i) = g • (τ * U i, σ i, a i) := by
    simpa [-Prod.mk.injEq] using congrArg (fun x => (x.1 * x.2.1 i, x.2.2.1 i, x.2.2.2 i)) e
  have trades := Falls.finsetSup (fun i => Falls.trade (𝓒 := 𝓒) (t := τ * U i) (W := W) i (near i) len (pair.imp fun k => ((k.of (e i _)).symm.of (e i _)).symm)
    fun g m n c k => ((((off g m).of (e i g)).symm.apply ⟨n, c, k⟩).symm.of fun _ e => congrArg (fun x => (x.1 n, x.2.1 n, x.2.2)) e)) .univ ⊥
  have powers (i : S) (l : List 𝔖) : 𝓜.Mono (l.length • i.1) (l.map (· • U i)).prod := by
    induction l with
    | nil => simpa using 𝓜.one
    | cons g l ih => rw [List.length_cons, succ_nsmul']; exact 𝓜.mul (𝓜.copy (mono i) fun _ => g) ih
  have cover : 𝓜.Fills (Finset.univ.sup fun i : S => single (l.map (· • U i)).prod * W) ((8 * r : ℚ) • P) := by
    convert Monos.Fills.finsetSup fun i _ => w.mono_mul (powers i l) using 1
    conv_lhs => rw [net, smul_add, smul_smul, show (8 * r * 4⁻¹ : ℚ) = 2 * r by ring]
    ext x; simp [-Set.singleton_add, Set.mem_add, Set.mem_smul_set (t := (S : Set E)), len, ← Nat.cast_smul_eq_nsmul ℚ]
  have first := (Falls.close (a := a) (ε := ε) (R.hasMult (by positivity) cover) (below.sub cover.above).le).mul (l.map (· • τ)).prod
  have small : 𝓜.Below (Finset.univ.sup fun i => Ladder.balls (τ * U i) (σ i) l r * W) ((4 * r : ℚ) • P) :=
    .finsetSup fun i _ => R.mono (deg i r) (by positivity) (by rw [len]; push_cast; linarith)
  have split (i) := prod_copies (x := τ) (y := U i) (pair.imp fun k => ((k.of fun _ e => congrArg (·.2.1 i) e).symm.of fun _ e => congrArg (·.1) e).symm)
  rw [Finset.apply_sup_eq_sup_comp (single (l.map (· • τ)).prod * ·) (mul_sup' _) (funext fun _ => Finset.mul_empty _)] at first
  simp only [sup_bot_eq, split, map_mul, mul_assoc] at trades
  refine ⟨_, _, List.prod_isUnit (List.forall_mem_map.2 fun g _ => unit.map (MulDistribMulAction.toMonoidHom _ g)), ?_, .sup (.sup ?_ (.finsetSup fun i _ => ?_)) ?_,
    ((first.trans trades).trans (.close (R.hasMult (by positivity) fills) (small.sub fills.above).le)).mono (by simp [len]) ?_⟩
  · exact mul_one (single (F := F) _) ▸ R.mono (R.prod low (R.one _) r0 l) (by positivity) (by rw [len]; push_cast; linarith)
  · exact R.mono (R.prod low below (by positivity) l) (by positivity) (by rw [len]; push_cast; linarith)
  · exact R.mono (deg i _) (by positivity) (by rw [len]; push_cast; linarith)
  · exact R.mono small (by positivity) (by linarith)
  rw [zero_add, add_zero, Finset.card_univ, inv_pow, ← div_eq_mul_inv]
  gcongr; exact_mod_cast Nat.lt_two_pow_self.le

theorem exists_ladder (p : 0 < ε) : ∃ (J : Type) (_ : Fintype J) (a : J → F), ∃ r₀ > (0 : ℕ), ∀ (i : ℕ) (r), r = 2 ^ i * r₀ → ∀ N N', 𝓜.Below N ((4 * r : ℚ) • P) → 𝓜.Fills N' ((4 * r₀ : ℚ) • P) →
    ∃ D U, IsUnit D ∧ 𝓜.Below U ((8 * r : ℚ) • P) ∧ Falls 𝓒 ε a U (Fintype.card J * (8 * r)) (1 / 16) (single D * N) N' := by
  obtain ⟨J, _, a, halve⟩ := R.exists_halve p
  obtain ⟨r₀, z, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (Fintype.card J : ℝ)).eventually_le_const (u := 1 / 32) (by norm_num))).exists
  refine ⟨J, ‹_›, a, r₀, z, fun i r e N N' below fills => ?_⟩
  suffices ∃ D U, IsUnit D ∧ 𝓜.Below (single D) ((2 * r : ℚ) • P) ∧ 𝓜.Below U ((8 * r : ℚ) • P) ∧
      Falls 𝓒 ε a U (Fintype.card J * (8 * r)) (2 * (Fintype.card J / r₀ - Fintype.card J / r)) (single D * N) N' from
    let ⟨D, U, u, _, b, f⟩ := this; ⟨D, U, u, b, f.mono le_rfl (by linarith [show (0 : ℝ) ≤ Fintype.card J / r by positivity])⟩
  induction i generalizing r N with
  | zero =>
    obtain rfl : r = r₀ := by simpa using e
    refine ⟨1, N, isUnit_one, ?_⟩; rw [map_one, one_mul]
    exact ⟨R.one _, R.mono below (by positivity) (by gcongr; norm_num), (Falls.close (R.hasMult (by positivity) fills) (below.sub fills.above).le).mono (Nat.zero_le _) (by simp)⟩
  | succ i ih =>
    obtain ⟨s, e', rfl⟩ : ∃ s, s = 2 ^ i * r₀ ∧ r = 2 * s := ⟨_, rfl, by rw [e]; ring⟩
    have s0 : 0 < s := by rw [e']; positivity
    have s1 : (0 : ℚ) < s := mod_cast s0
    obtain ⟨W, -, w, -⟩ := R.fills (t := 4 * s) (by positivity)
    obtain ⟨D, U, u, low, b, f⟩ := ih s e' W w.below
    obtain ⟨D', U', u', low', b', f'⟩ := halve s s0 N W (R.mono below (by positivity) (by push_cast; linarith)) w
    refine ⟨D * D', single D * U' ⊔ U, u.mul u', ?_⟩; rw [map_mul, mul_assoc]; push_cast
    exact ⟨R.mul low low' (by positivity) (by positivity) (by linarith), (R.mul low b' (by positivity) (by positivity) (by linarith)).sup (R.mono b (by positivity) (by linarith)),
      ((f'.mul D).trans f).mono (by linarith) (le_of_eq (by ring))⟩

end Rungs
end FormsAsCovers.Blur.Thick.Ladder
