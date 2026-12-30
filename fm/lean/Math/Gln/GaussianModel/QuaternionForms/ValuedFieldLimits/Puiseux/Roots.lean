import Gln.GaussianModel.QuaternionForms.Specialisation.Subfield.Main
import Gln.GaussianModel.QuaternionForms.Specialisation.Scale.Main
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Subfield.Main
import Gln.GaussianModel.QuaternionForms.ValuedField.Main
import Gln.GaussianModel.Foundations.Laurent.Series.Substitution
import Gln.GaussianModel.Foundations.Laurent.Series.SmithForm
import Gln.GaussianModel.Foundations.Laurent.Series.Ultrapower

noncomputable section
namespace QuaternionForms.Puiseux
open GaussianFoundations.Laurent Set Function Filter Topology Ser
open UltraPower (mk_surjective)

variable {k : Type} [OpField k] {s r : ℝ}

theorem serves_C : (C (F := k)).toNHom.Serves := fun g T X n f => by
  choose Y m t using fun n => mem_closure_iff_seq_limit.1 (dense_series (X n))
  refine (exists_swap_of_countable g (fun p : ℕ × ℕ × ℤ => coeff p.2.2 (Y p.1 p.2.1)) n f).imp fun θ h => ⟨h.1, h.2.1, fun n => ?_⟩
  refine tendsto_nhds_unique ((t n).const_mul (C θ)) ((((t n).const_smul g).mul_const (C θ)).congr fun i => ?_)
  have := m n i
  refine Ser.ext (by is_series) (by is_series) fun j => ?_
  rw [coeff_C_mul this, coeff_mul_C (by is_series), coeff_smul this, h.2.2 (n, i, j)]

theorem eventually_resolvent (X : Ser k) : ∀ᶠ γ in generic (NHom.id k), ∃ W ∈ Val 0, (X - C γ) * W = 1 := by
  obtain ⟨Y, h⟩ := Ser.exists_smith 0 X
  have y : Y ∈ Val 1 := by simpa using h.inverse
  have p := h.image
  have q := h.coimage
  have r := h.rest
  obtain ⟨P, hP⟩ : ∃ P, P = coeff 0 (1 - X * Y) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = coeff 0 (1 - Y * X) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = coeff 0 (X - X * Y * X) := ⟨_, rfl⟩
  have e : P * R * Q = R := by
    rw [hP, hQ, hR, ← coeff_zero_mul (by val) r, ← coeff_zero_mul (by val) (by val)]
    congr 1; linear_combination (norm := noncomm_ring) X * h.outer * (2 * X - X * Y * X)
  have n : ‖Q‖ = ‖P‖ := by
    simp [hP, hQ, rank_one_sub (coeff_idem h.idem p), rank_one_sub (coeff_idem h.idem' q), rank_coeff_idem h.idem p,
      rank_coeff_idem h.idem' q, h.rank_image, h.rank_coimage]
  filter_upwards [eventually_generic (A := {P, Q}) (by simp), eventually_generic (A := {R, -P, Q}) (by simp)] with γ g g'
  obtain ⟨δ, d⟩ : P * ((R - γ) * Q) ∣ P := mul_dvd_of_rank <| by
    have : ‖P * γ * Q‖ = ‖P‖ := by simpa [n] using g.rank_mul
    rw [← this]
    convert g'.rank_le (R - γ) using 2 <;> simp only [NHom.id_apply, mul_sub] <;> linear_combination (norm := noncomm_ring) e
  obtain ⟨W, w, i, o⟩ : ∃ W ∈ Val 0, (X - C γ) * W ∈ Val 0 ∧ coeff 0 ((X - C γ) * W) = 1 := by
    refine ⟨(1 - Y * X) * C δ + Y * C (1 + γ * Q * δ), by val, ?_⟩
    rw [show (X - C γ) * _ = (X - X * Y * X - C γ * (1 - Y * X)) * C δ + (X * Y - C γ * Y) * C (1 + γ * Q * δ) by noncomm_ring]
    refine ⟨by val, ?_⟩
    rw [map_add, coeff_mul_C (by is_series), coeff_mul_C (by is_series), map_sub, ← hR, coeff_C_mul (by is_series), ← hQ, map_sub,
      coeff_C_mul (by is_series), (mem_val_one.1 y).2, show coeff 0 (X * Y) = 1 - P by simp [hP]]
    linear_combination (norm := noncomm_ring) -d - e * δ
  obtain ⟨Z, z, -, e⟩ := Val.exists_inverse i (o ▸ isUnit_one)
  exact ⟨W * Z, by val, by rwa [← mul_assoc]⟩

local notation "Big " k:max => UltraPower (Ser k) (hyperfilter ℕ)
local notation "seq" => UltraPower.mk (hyperfilter ℕ)

def stage (n : ℕ) : Ser k →ₒ Big k :=
  NHom.toOpHom ⟨(seq).comp (RingHom.pi fun m => (expand (2 ^ (m - n))).toRingHom), fun g X =>
    (congrArg seq (funext fun m => map_smul (expand (2 ^ (m - n))) g X)).trans (UltraPower.smul_mk ..).symm⟩

theorem stage_apply (n) (X : Ser k) : stage n X = seq fun m => expand (2 ^ (m - n)) X := rfl
theorem stage_C (n) (c : k) : stage n (C c) = seq fun _ => C c := by simp [stage_apply]

variable (k) in
def union : NSubring (Big k) where
  carrier := {a | ∀ᶠ n in atTop, a ∈ (stage n).toNHom.range}
  zero_mem' := .of_forall fun _ => zero_mem _
  one_mem' := .of_forall fun _ => one_mem _
  add_mem' h k := (Eventually.and h k).mono fun _ h => add_mem h.1 h.2
  mul_mem' h k := (Eventually.and h k).mono fun _ h => mul_mem h.1 h.2
  neg_mem' h := Eventually.mono h fun _ => neg_mem
  smul_mem' _ _ h := Eventually.mono h fun _ => NSubring.smul_mem_iff.2

theorem stage_mem (n) (X : Ser k) : stage n X ∈ union k := (eventually_ge_atTop n).mono fun m l =>
  ⟨expand (2 ^ (m - n)) X, UltraPower.mk_congr _ (Nat.hyperfilter_le_atTop ((eventually_ge_atTop m).mono fun i h =>
    show expand _ _ = expand _ X by rw [expand_expand (by simp) (by simp), ← pow_add, Nat.sub_add_sub_cancel h l]))⟩

def AtLeast (s : ℝ) (a : Big k) : Prop := ∃ X : ℕ → Ser k, (∀ m, X m ∈ Val (2 ^ m * s)) ∧ seq X = a

variable {a b : Big k}

theorem AtLeast.add : AtLeast s a → AtLeast s b → AtLeast s (a + b) :=
  fun ⟨X, h, e⟩ ⟨Y, k, f⟩ => ⟨X + Y, fun m => add_mem (h m) (k m), by rw [map_add, e, f]⟩

theorem AtLeast.neg : AtLeast s a → AtLeast s (-a) := fun ⟨X, h, e⟩ => ⟨-X, fun m => neg_mem (h m), by rw [map_neg, e]⟩
theorem AtLeast.smul (g : 𝔖) : AtLeast s a → AtLeast s (g • a) := fun ⟨X, h, e⟩ => ⟨_, fun m => Val.copy (g := g) (h m), by simp [← e]⟩

theorem AtLeast.mul {u} (l : u ≤ s + r) : AtLeast s a → AtLeast r b → AtLeast u (a * b) :=
  fun ⟨X, h, e⟩ ⟨Y, k, f⟩ => ⟨X * Y, fun m => Val.mul_le (h m) (k m) (by rw [← mul_add]; gcongr), by rw [map_mul, e, f]⟩

theorem atLeast_stage {n} {X : Ser k} (h : X ∈ Val (2 ^ n * s)) : AtLeast s (stage n X) := by
  refine ⟨fun m => if n ≤ m then expand (2 ^ (m - n)) X else 0, fun m => ?_,
    UltraPower.mk_congr _ (Nat.hyperfilter_le_atTop ((eventually_ge_atTop n).mono fun _ l => ite_eq_left l))⟩
  by_cases l : n ≤ m
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' l
    simpa [pow_add, mul_assoc]
  · simp [l]

theorem AtLeast.mono (l : s ≤ r) : AtLeast r a → AtLeast s a := fun ⟨X, h, e⟩ => ⟨X, fun m => Val.mono (h m) (by gcongr), e⟩

theorem exists_special {L : Type} [CField L] (j : L →ₒ Big k) (cs : j '' consts L = range fun c => stage 0 (C c)) :
    ∃ z : Special L (UltraPower k (hyperfilter ℕ)), ∀ s > 0, ∀ a, AtLeast s (j a) → z.Vanishes a := by
  have const {c} (m : c ∈ consts L) : AtLeast 0 (j c) := let ⟨_, e⟩ := cs.subset (mem_image_of_mem j m); e ▸ atLeast_stage (by simp)
  let R : CSubring L := {
    carrier := {a | AtLeast 0 (j a)}
    zero_mem' := const (zero_mem _)
    one_mem' := const (one_mem _)
    add_mem' h k := by simpa using AtLeast.add h k
    mul_mem' h k := by simpa using AtLeast.mul (u := 0) (by simp) h k
    neg_mem' h := by simpa using AtLeast.neg h
    const_le _ := const
    smul_mem' g _ h := by simpa using AtLeast.smul g h }
  have res : R.Resolves := fun a => by
    obtain ⟨X, e⟩ := mk_surjective _ (j a)
    have := (serves_id k).neBot_generic
    obtain ⟨γ, h⟩ := (eventually_countable_forall.2 fun m => eventually_resolvent (X m)).exists
    choose W w i using h
    obtain ⟨c, m, f⟩ := cs.superset (mem_range_self γ)
    replace i : j (a - c) * seq W = 1 := by
      rw [map_sub, ← e, f.trans (stage_C ..), ← map_sub, ← map_mul, ← map_one (seq : _ →+* Big k)]; exact congrArg _ (funext i)
    have u := IsUnit.of_mul_eq_one _ i
    have v := Ring.mul_inverse_cancel (a - c) (by rwa [isUnit_iff_rank, ← j.rank_map, ← isUnit_iff_rank])
    exact ⟨c, m, _, ⟨W, by simpa, u.mul_left_cancel (by rw [i, ← map_mul, v, map_one])⟩, v⟩
  choose X val e using fun a : R.Ty => (a.mem : AtLeast 0 (j a))
  simp only [mul_zero] at val
  have eq {a : R.Ty} (Y : ℕ → Ser k) (h : ∀ m, Y m ∈ Val 0) (f : seq Y = j a) : seq (coeff 0 ∘ X a) = seq (coeff 0 ∘ Y) :=
    (UltraPower.mk_eq_mk _).2 <| squeeze_zero (by simp) (fun m => by simpa [rk_one (sub_mem (val a m) (h m))] using rk_le_rank 1 (X a m - Y m))
      ((UltraPower.mk_eq_mk _).1 ((e a).trans f.symm))
  let x : R.Ty →ᵣ UltraPower k (hyperfilter ℕ) := ⟨.mk' ⟨⟨fun a => seq (coeff 0 ∘ X a), by rw [eq 1 (by simp) (by simp)]; simp [comp_def]⟩,
    fun a b => (eq (X a * X b) (fun m => Val.mul_left (val a m) (val b m)) (by simp [e])).trans
      ((congrArg _ (funext fun m => coeff_zero_mul (val a m) (val b m))).trans (map_mul seq (coeff 0 ∘ X a) (coeff 0 ∘ X b)))⟩
    fun a b => (eq (X a + X b) (fun m => add_mem (val a m) (val b m)) (by simp [e])).trans (by simp),
    fun g a => (eq (g • X a ·) (fun m => Val.copy (val a m)) (by simp [← e])).trans
      ((congrArg _ (funext fun m => coeff_smul (Val.series (val a m)))).trans (UltraPower.smul_mk ..).symm)⟩
  refine ⟨.extend res x, fun s p a h => ⟨Special.le_extend res x (h.mono p.le), (Special.extend_coe res x (.mk a (h.mono p.le))).trans ?_⟩⟩
  obtain ⟨Y, k, f⟩ := id h
  replace k (m) := mem_val_one.1 (Val.one_of_pos (k m) (by positivity))
  exact (eq (a := .mk a (h.mono p.le)) Y (fun m => (k m).1) f).trans (by simp [comp_def, k])

variable (k) in
theorem exists_roots : ∃ (L : Type) (_ : VField L) (ι : ℕ → Ser k →ₒ L), (∀ n, consts L = range fun c => ι n (C c)) ∧
    Dense (⋃ n, range (ι n)) ∧ ∀ n (s : ℝ), ∀ X ∈ Val (2 ^ n * s), s ≤ v (ι n X) := by
  let i (n) : Ser k →ᵣ union k := (stage n).toNHom.codRestrict _ (stage_mem n)
  have onto (a) : ∃ n X, i n X = a := (Eventually.exists a.2).imp fun _ => Exists.imp fun _ => Subtype.ext
  have iC (n c) : i n (C c) = i 0 (C c) := Subtype.ext ((stage_C ..).trans (stage_C ..).symm)
  obtain ⟨L, _, j, y, jy, cs, top⟩ := ConstSubfield.exists_generated_hom (c := (i 0).comp C.toNHom) (fun g T x c f => by
    choose n X e using fun n => onto (x n)
    exact (serves_C g T X c f).imp fun θ h => ⟨h.1, h.2.1, fun m => by simpa [e, iC (n m)] using congr(i (n m) $(h.2.2 m))⟩) (union k).incl
  let ι (n) := (y.comp (i n)).toOpHom
  have jι (n X) : j (ι n X) = stage n X := jy _
  have un : ⋃ n, range (ι n) = range y := subset_antisymm (iUnion_subset fun _ => range_comp_subset_range _ y)
    (range_subset_iff.2 fun a => mem_iUnion.2 ((onto a).imp fun _ => Exists.imp fun _ => congrArg y))
  have den : Dense (⋃ n, range (ι n)) := fun a => by
    rw [un]
    refine (ConstSubfield.coe_adjoin_eq_closure ⟨y.range.toSubring, fun c m => range_comp_subset_range _ y (cs.subset m), y.range.smul_mem'⟩ fun a m => ?_).subset
      (show a ∈ ConstSubfield.adjoin (range y) from top ▸ ConstSubfield.mem_top)
    obtain ⟨n, X, rfl⟩ := mem_iUnion.1 (un.superset m)
    exact ⟨_, Completing.map_inverse (ι n) X⟩
  replace cs (n) : consts L = range fun c => ι n (C c) := cs.trans (congrArg range (funext fun c => congrArg y (iC n c).symm))
  obtain ⟨z, van⟩ := exists_special j (by rw [cs 0, ← range_comp]; simp [comp_def, jι])
  have power (n) (m : ℤ) : IsUnit (ι n (t k ^ m • 1)) ∧ AtLeast (m / 2 ^ n) (j (ι n (t k ^ m • 1))) ∧
      AtLeast (-(m / 2 ^ n)) (j (Ring.inverse (ι n (t k ^ m • 1)))) := by
    have e : (t k ^ m • 1 : Ser k) * t k ^ (-m) • 1 = 1 := by rw [smul_mul_smul_comm, ← zpow_add₀ t_ne_zero]; simp
    have u := IsUnit.of_mul_eq_one _ e
    have h (m : ℤ) : AtLeast (m / 2 ^ n) (stage n (t k ^ m • 1)) :=
      atLeast_stage (by rw [mul_div_cancel₀ _ (by simp)]; simpa using Val.zpow_smul (F := k) (n := m) Val.one)
    rw [← Completing.map_inverse, jι, jι, u.mul_left_cancel ((Ring.mul_inverse_cancel _ u).trans e.symm), ← neg_div, ← Int.cast_neg]
    exact ⟨u.map _, h _, h _⟩
  let S : z.Scale := {
    Has s s' τ := IsUnit τ ∧ AtLeast s (j τ) ∧ AtLeast (-s') (j (Ring.inverse τ))
    isUnit h := h.1
    smul g h := ⟨by simpa using h.1, by simpa using h.2.1.smul g, by rw [← smul_inverse, map_smul]; exact h.2.2.smul g⟩
    mul h k p := ⟨h.1.mul k.1, by simpa using h.2.1.mul le_rfl k.2.1, by
      rw [Ring.mul_inverse_rev' p.commute, map_mul]; exact k.2.2.mul (by simp) h.2.2⟩
    inverse h := ⟨h.1.ringInverse, h.2.2, by simpa [Ring.inverse_inverse h.1] using h.2.1⟩
    exists_has {s s'} l := by
      obtain ⟨n, h⟩ := pow_unbounded_of_one_lt (1 / (s' - s)) one_lt_two
      rw [div_lt_iff₀ (sub_pos.2 l)] at h
      exact ⟨_, _, _, (le_div_iff₀ (by positivity)).2 (Int.le_ceil _),
        (div_le_iff₀ (by positivity)).2 (by linarith [Int.ceil_lt_add_one (s * 2 ^ n)]), power n ⌈s * 2 ^ n⌉⟩
    vanishes h p := van _ p _ h.2.1 }
  have le (n) (s : ℝ) (X) (h : X ∈ Val (2 ^ n * s)) : s ≤ S.val (ι n X) := S.le_val_iff.2 fun r _ τ k l _ =>
    (van (s + r) (by linarith) _ (by rw [map_mul, jι]; exact (atLeast_stage h).mul le_rfl k.2.1)).finite
  refine ⟨L, (S.isValuation fun a => den.induction (P := (· ∈ S.tight)) (fun a m => ?_) S.isClosed_tight a).vField, ι, cs, den, le⟩
  obtain ⟨n, X, rfl⟩ := mem_iUnion.1 m
  refine S.coe_tight.superset (map_mem_closure (ι n).continuous (dense_series X) fun Y h => ?_)
  obtain ⟨m, h⟩ := exists_val h
  exact (EReal.bot_lt_coe _).trans_le (le n (m / 2 ^ n) Y (by rwa [mul_div_cancel₀ _ (by simp)]))

end QuaternionForms.Puiseux
