import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.RepresentationVirtualLattice
import Gln.Motives.AbelianVarieties.Shtukas.Galois.Frobenius
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Adic
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Measure
import Gln.Motives.AbelianVarieties.Shtukas.Scaling.Defs

noncomputable section
namespace ShtukaTheory
open MeasureTheory Filter Topology Real

variable {R O : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O]

namespace Shtuka

theorem mul_mem_mults {n : ℕ} (a : O) {z : O} (h : z ∈ mults R O n) : a * z ∈ mults R O n :=
  map_mem_mults (.mulLeft R a) h

theorem mem_mults_mul {n : ℕ} {z : O} (h : z ∈ mults R O n) (a : O) : z * a ∈ mults R O n :=
  map_mem_mults (.mulRight R a) h

theorem place_p (W : HeightedPlaceSystem) (ω : W.Place) : (W.pri ω).p = W.char ω := AlgebraicPrime.base_p (W.char_spec ω)

theorem place_isFrob (W : HeightedPlaceSystem) {ω : W.Place} (h : (W.char ω).Prime) : (W.pri ω).IsFrob (W.frob ω) :=
  (AlgebraicPrime.isFrob_frob (by rwa [AlgebraicPrime.base_p (.inr h)])).conj _

theorem haar_translate (a b : GalQ) (A : Set GalQ) : haar.real {σ | a * σ * b ∈ A} = haar.real A :=
  congrArg ENNReal.toReal <|
    (measure_preimage_mul haar a ((· * b) ⁻¹' A)).trans (measure_preimage_mul_right haar b A)

theorem exp_half_le : exp (1 / 2) ≤ 2 := by
  rw [← le_log_iff_exp_le two_pos]
  linarith [log_two_gt_d9]

theorem window_bounds {S : Finset ℕ} {x : ℝ} {p : ℕ} (h : p ∈ Galois.window S x) : 1 ≤ x ∧ x ≤ p ∧ p ≤ 2 * x := by
  obtain ⟨hp, -, a, b⟩ := Galois.mem_window.1 h
  have two : (2 : ℝ) ≤ p := mod_cast hp.two_le
  have pos : 0 < x := pos_of_mul_pos_right (by linarith) (exp_pos (1 / 2)).le
  have := b.trans (mul_le_mul_of_nonneg_right exp_half_le pos.le)
  exact ⟨by linarith, a, this⟩

theorem weight_bounds {S : Finset ℕ} {x : ℝ} {p : ℕ} (h : p ∈ Galois.window S x) :
    1 / (4 * x) ≤ log p / p ∧ log p / p ≤ (1 + log x) / x := by
  obtain ⟨one, a, b⟩ := window_bounds h
  have two : (2 : ℝ) ≤ p := mod_cast (Galois.mem_window.1 h).1.two_le
  have l := log_le_log two_pos two
  have u := log_le_log (by linarith) b
  rw [log_mul two_ne_zero (by positivity)] at u
  constructor
  · calc 1 / (4 * x) = (1 / 2) / (2 * x) := by field_simp; norm_num
      _ ≤ _ := div_le_div₀ (by positivity) (by linarith [log_two_gt_d9]) (by linarith) b
  · exact div_le_div₀ (by linarith [log_nonneg one]) (by linarith [log_two_lt_d9]) (by linarith) a

end Shtuka

open Shtuka

namespace GalRep
variable (V : GalRep R O) {g h σ τ a b : GalQ} {n e : ℕ}

theorem mul_inv (hg : g ∈ V.G) : V.ρ g * V.ρ g⁻¹ = 1 := by
  rw [← V.map_mul _ hg _ (inv_mem hg), mul_inv_cancel, V.map_one]

theorem inv_mul (hg : g ∈ V.G) : V.ρ g⁻¹ * V.ρ g = 1 := by simpa using V.mul_inv (inv_mem hg)

theorem isUnit (hg : g ∈ V.G) : IsUnit (V.ρ g) := ⟨⟨_, _, V.mul_inv hg, V.inv_mul hg⟩, rfl⟩

protected theorem map_pow (hg : g ∈ V.G) (k : ℕ) : V.ρ (g ^ k) = V.ρ g ^ k := by
  induction k with
  | zero => simpa using V.map_one
  | succ k ih => rw [pow_succ, V.map_mul _ (pow_mem hg k) _ hg, ih, pow_succ]

theorem map_mul₃ (ha : a ∈ V.G) (hg : g ∈ V.G) (hb : b ∈ V.G) : V.ρ (a * g * b) = V.ρ a * V.ρ g * V.ρ b := by
  rw [V.map_mul _ (mul_mem ha hg) _ hb, V.map_mul _ ha _ hg]

theorem map_conj (hg : g ∈ V.G) (hσ : σ ∈ V.G) : V.ρ (g * σ * g⁻¹) = V.conj g (V.ρ σ) := V.map_mul₃ hg hσ (inv_mem hg)

@[simp] theorem conj_one : V.conj 1 = .id := by ext; simp [V.map_one]

theorem conj_mul (hg : g ∈ V.G) (hh : h ∈ V.G) : V.conj (g * h) = V.conj g ∘ₗ V.conj h := by
  ext
  simp [V.map_mul _ hg _ hh, V.map_mul _ (inv_mem hh) _ (inv_mem hg), mul_assoc]

theorem conj_inv_comp (hg : g ∈ V.G) : V.conj g⁻¹ ∘ₗ V.conj g = .id := by
  rw [← V.conj_mul (inv_mem hg) hg, inv_mul_cancel, conj_one]

theorem conj_comp_inv (hg : g ∈ V.G) : V.conj g ∘ₗ V.conj g⁻¹ = .id := by simpa using V.conj_inv_comp (inv_mem hg)

theorem conj_inv_conj (hg : g ∈ V.G) (z : O) : V.conj g⁻¹ (V.conj g z) = z := congr($(V.conj_inv_comp hg) z)

theorem conj_conj_inv (hg : g ∈ V.G) (z : O) : V.conj g (V.conj g⁻¹ z) = z := congr($(V.conj_comp_inv hg) z)

theorem conj_map_one (hg : g ∈ V.G) : V.conj g 1 = 1 := by simp [V.mul_inv hg]

theorem conj_map_mul (hg : g ∈ V.G) (y z : O) : V.conj g (y * z) = V.conj g y * V.conj g z := by
  have : V.conj g y * V.conj g z = V.ρ g * y * (V.ρ g⁻¹ * V.ρ g) * z * V.ρ g⁻¹ := by simp only [conj_apply, mul_assoc]
  rw [this, V.inv_mul hg]
  simp [mul_assoc]

def conjEquiv (hg : g ∈ V.G) : O ≃ₐ[R] O :=
  .ofLinearEquiv (.ofLinear _ _ (V.conj_comp_inv hg) (V.conj_inv_comp hg)) (V.conj_map_one hg) (V.conj_map_mul hg)

@[simp] theorem conjEquiv_apply (hg : g ∈ V.G) (z : O) : V.conjEquiv hg z = V.conj g z := rfl

@[simp] theorem conjEquiv_symm_apply (hg : g ∈ V.G) (z : O) : (V.conjEquiv hg).symm z = V.conj g⁻¹ z := rfl

theorem conj_eq_self (hg : g ∈ V.G) {z : O} : V.conj g z = z ↔ Commute (V.ρ g) z := by
  refine ⟨fun e => ?_, fun e => by rw [conj_apply, e.eq, mul_assoc, V.mul_inv hg, mul_one]⟩
  simpa [mul_assoc, V.inv_mul hg, Commute, SemiconjBy] using congr($e * V.ρ g)

theorem tr_conj {tr : O →ₗ[R] R} (t : IsTrace tr) (hg : g ∈ V.G) (z : O) : tr (V.conj g z) = tr z := by
  rw [conj_apply, t.comm, ← mul_assoc, V.inv_mul hg, one_mul]

def ker (n : ℕ) : Subgroup GalQ where
  carrier := {g | g ∈ V.G ∧ V.ρ g - 1 ∈ mults R O n}
  one_mem' := ⟨one_mem _, by simp [V.map_one]⟩
  mul_mem' {g h} a b := ⟨mul_mem a.1 b.1, by
    simpa [V.map_mul _ a.1 _ b.1, mul_sub] using add_mem (mul_mem_mults (V.ρ g) b.2) a.2⟩
  inv_mem' {g} a := ⟨inv_mem a.1, by simpa [mul_sub, V.inv_mul a.1] using neg_mem (mul_mem_mults (V.ρ g⁻¹) a.2)⟩

theorem mem_ker : g ∈ V.ker n ↔ g ∈ V.G ∧ V.ρ g - 1 ∈ mults R O n := Iff.rfl

theorem ker_le (n : ℕ) : V.ker n ≤ V.G := fun _ h => h.1

@[simp] theorem ker_zero : V.ker 0 = V.G := by ext; simp [mem_ker]

theorem ker_antitone : Antitone V.ker := fun _ _ le _ h => ⟨h.1, mults_antitone le h.2⟩

theorem isOpen_ker (n : ℕ) : IsOpen (V.ker n : Set GalQ) := Subgroup.isOpen_of_mem_nhds _ (V.cont n)

theorem isOpen_G : IsOpen (V.G : Set GalQ) := V.ker_zero ▸ V.isOpen_ker 0

instance finiteIndex_ker : (V.ker n).FiniteIndex := finiteIndex_of_isOpen (V.isOpen_ker n)

instance finiteIndex_G : V.G.FiniteIndex := finiteIndex_of_isOpen V.isOpen_G

theorem unram_ker (n : ℕ) : Galois.Unram V.S (V.ker n) := fun v hv σ i =>
  ⟨(V.unram v σ hv i).1, by simp [(V.unram v σ hv i).2]⟩

theorem unram_G : Galois.Unram V.S V.G := V.ker_zero ▸ V.unram_ker 0

theorem sub_mem_translate (ha : a ∈ V.G) (hb : b ∈ V.G) (hg : g ∈ V.G) (hh : h ∈ V.G)
    (m : V.ρ h - V.ρ g ∈ mults R O n) : V.ρ (a * h * b) - V.ρ (a * g * b) ∈ mults R O n := by
  rw [V.map_mul₃ ha hh hb, V.map_mul₃ ha hg hb, ← sub_mul, ← mul_sub]
  exact mem_mults_mul (mul_mem_mults _ m) _

theorem conj_mem_ker (hg : g ∈ V.G) (hh : h ∈ V.ker n) : g * h * g⁻¹ ∈ V.ker n :=
  ⟨mul_mem (mul_mem hg hh.1) (inv_mem hg), by
    simpa [V.map_one] using V.sub_mem_translate hg (inv_mem hg) (one_mem _) hh.1 (V.map_one ▸ hh.2)⟩

theorem inv_mul_mem_ker (hg : g ∈ V.G) : g⁻¹ * h ∈ V.ker n ↔ h ∈ V.G ∧ V.ρ h - V.ρ g ∈ mults R O n := by
  refine ⟨fun k => ⟨by simpa using mul_mem hg k.1, ?_⟩, fun k => ⟨mul_mem (inv_mem hg) k.1, ?_⟩⟩
  · simpa using V.sub_mem_translate hg (one_mem _) (one_mem _) k.1 (V.map_one ▸ k.2)
  · simpa [V.map_one] using V.sub_mem_translate (inv_mem hg) (one_mem _) hg k.1 k.2

theorem mul_ker_sub (hg : g ∈ V.G) (hh : h ∈ V.ker n) : V.ρ (g * h) - V.ρ g ∈ mults R O n :=
  ((V.inv_mul_mem_ker hg).1 (by simpa using hh)).2

theorem ker_mul_sub (hg : g ∈ V.G) (hh : h ∈ V.ker n) : V.ρ (h * g) - V.ρ g ∈ mults R O n := by
  simpa [mul_assoc] using V.mul_ker_sub hg (V.conj_mem_ker (inv_mem hg) hh)

theorem index_ker_le [Module.Free R O] [Module.Finite R O] (n : ℕ) :
    (V.ker n).index ≤ Adic.L R ^ (n * Module.finrank R O) * V.G.index := by
  rw [← Subgroup.relIndex_mul_index (V.ker_le n), ← Res.card R O n]
  refine Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective
    (fun q : V.G ⧸ (V.ker n).subgroupOf V.G => Res.mk R n (V.ρ q.out.1)) fun q q' e => ?_)
  rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
  exact (V.inv_mul_mem_ker q.out.2).2 ⟨q'.out.2, (Submodule.Quotient.eq _).1 e.symm⟩

theorem index_core_le (n : ℕ) : (V.ker n).normalCore.index ≤ (V.ker n).index ^ V.G.index := by
  let K (q : GalQ ⧸ V.G) := (V.ker n).comap (MulAut.conj q.out⁻¹).toMonoidHom
  have e (q) : (K q).index = (V.ker n).index := Subgroup.index_comap_of_surjective _ (MulEquiv.surjective _)
  let _ := Fintype.ofFinite (GalQ ⧸ V.G)
  have : (⨅ q, K q).FiniteIndex := Subgroup.finiteIndex_iInf fun q => ⟨e q ▸ Subgroup.FiniteIndex.index_ne_zero⟩
  have le : ⨅ q, K q ≤ (V.ker n).normalCore := fun g hg b => by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul V.G b⁻¹
    have := V.conj_mem_ker k.2 (Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hg (QuotientGroup.mk b⁻¹)))
    simpa [hk, mul_assoc] using this
  refine (Subgroup.index_antitone le).trans ((Subgroup.index_iInf_le K).trans_eq ?_)
  simp [e, Subgroup.index_eq_card V.G]

def level (n : ℕ) : Scaling.Level where
  H := ⟨⟨(V.ker n).normalCore, Galois.isOpen_normalCore (V.isOpen_ker n)⟩, (V.ker n).normalCore_normal⟩
  S := V.S
  unram v σ hv i := (V.unram_ker n).normalCore v hv σ i

@[simp] theorem level_S : (V.level n).S = V.S := rfl

theorem mem_level : g ∈ (V.level n).H ↔ ∀ b, b * g * b⁻¹ ∈ V.ker n := Iff.rfl

theorem ker_of_level (hg : g ∈ (V.level n).H) : g ∈ V.ker n := (V.ker n).normalCore_le hg

theorem level_good {p : ℕ} : (V.level n).Good p ↔ p.Prime ∧ p ∉ V.S :=
  ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.five_le_of_ne_two_of_ne_three (fun e => h.2 (e ▸ V.two))
    fun e => h.2 (e ▸ V.three), h.2⟩⟩

@[simp] theorem level_window (x : ℝ) : (V.level n).window x = Galois.window V.S x := by
  ext; simp [Scaling.Level.window, Galois.window, level_good]

theorem cost_level_bound_nonneg (n : ℕ) : 0 ≤ (V.level n).cost := add_nonneg (log_natCast_nonneg _) (Galois.logSum_nonneg V.S)

theorem cost_level_complexity_le [Module.Free R O] [Module.Finite R O] (n : ℕ) :
    (V.level n).cost ≤ V.G.index * (n * Module.finrank R O * log (Adic.L R) + V.G.index) + Galois.logSum V.S := by
  refine add_le_add (?_ : log (V.ker n).normalCore.index ≤ _) le_rfl
  have pos (H : Subgroup GalQ) [H.FiniteIndex] : (0 : ℝ) < H.index :=
    mod_cast Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have := (V.index_core_le n).trans (Nat.pow_le_pow_left (V.index_ker_le n) _)
  refine (log_le_log (pos _) (Nat.cast_le.2 this)).trans ?_
  push_cast
  rw [log_pow, log_mul (pow_pos (Adic.pos_real R) _).ne' (pos _).ne', log_pow, Nat.cast_mul]
  gcongr
  exact log_le_self (pos _).le

variable {v : AlgebraicPrime}

theorem isFrob_mem (hv : v.p ∉ V.S) (s : v.IsFrob σ) (t : v.IsFrob τ) : σ ∈ V.G ↔ τ ∈ V.G :=
  (V.unram_G.congr (f := (· ∈ V.G)) (fun _ _ k => propext (mul_mem_cancel_right k)) hv s t).to_iff

theorem isFrob_eq (hv : v.p ∉ V.S) (s : v.IsFrob σ) (t : v.IsFrob τ) (m : σ ∈ V.G) : V.ρ σ = V.ρ τ := by
  obtain ⟨k, e⟩ := V.unram v _ hv (s.isInertia t)
  simpa [e] using (V.map_mul _ m _ k).symm

theorem frob_smul_mem (hp : v.p.Prime) (hv : v.p ∉ V.S) (hg : g ∈ V.G) : (g • v).frob ∈ V.G ↔ v.frob ∈ V.G := by
  rw [V.isFrob_mem (v := g • v) hv (AlgebraicPrime.isFrob_frob hp) ((AlgebraicPrime.isFrob_frob hp).conj g),
    mul_mem_cancel_right (inv_mem hg), mul_mem_cancel_left hg]

theorem frob_smul (hp : v.p.Prime) (hv : v.p ∉ V.S) (hg : g ∈ V.G) (m : v.frob ∈ V.G) :
    V.ρ (g • v).frob = V.conj g (V.ρ v.frob) :=
  (V.isFrob_eq (v := g • v) hv (AlgebraicPrime.isFrob_frob hp) ((AlgebraicPrime.isFrob_frob hp).conj g)
    ((V.frob_smul_mem hp hv hg).2 m)).trans (V.map_conj hg m)

theorem frob_smul_sub (hp : v.p.Prime) (hv : v.p ∉ V.S) (hg : g ∈ V.ker n) (m : v.frob ∈ V.G) :
    V.ρ (g • v).frob - V.ρ v.frob ∈ mults R O n := by
  rw [V.frob_smul hp hv hg.1 m, ← V.map_conj hg.1 m]
  simpa using add_mem (V.mul_ker_sub (mul_mem hg.1 m) (inv_mem hg)) (V.ker_mul_sub m hg)

section Place
variable {W : HeightedPlaceSystem} {ω : W.Place} (hp : (W.char ω).Prime) (hS : W.char ω ∉ V.S)
include hp hS

theorem place_mem : (W.pri ω).frob ∈ V.G ↔ W.frob ω ∈ V.G :=
  V.isFrob_mem (by rwa [place_p]) (AlgebraicPrime.isFrob_frob (by rwa [place_p])) (place_isFrob W hp)

theorem place_eq (m : W.frob ω ∈ V.G) : V.ρ (W.pri ω).frob = V.ρ (W.frob ω) :=
  (V.isFrob_eq (by rwa [place_p]) (place_isFrob W hp) (AlgebraicPrime.isFrob_frob (by rwa [place_p])) m).symm

end Place

theorem anchored_frob {W : HeightedPlaceSystem} {ω : W.Place} (hp : v.p.Prime) (hv : v.p ∉ V.S) (hσ : σ ∈ V.G) (m : v.frob ∈ V.G)
    (e : W.pri ω = σ • v) : W.char ω = v.p ∧ W.frob ω ∈ V.G ∧ V.ρ (W.frob ω) = V.conj σ (V.ρ v.frob) := by
  have c : W.char ω = v.p := by rw [← place_p, e, AlgebraicPrime.smul_p]
  have k := (V.place_mem (c ▸ hp) (c ▸ hv)).1 (e ▸ (V.frob_smul_mem hp hv hσ).2 m)
  exact ⟨c, k, by rw [← V.place_eq (c ▸ hp) (c ▸ hv) k, e, V.frob_smul hp hv hσ m]⟩

structure Stable (n : ℕ) (A : Set GalQ) : Prop where
  sub : ∀ g ∈ A, g ∈ V.G
  right : ∀ g ∈ A, ∀ k ∈ V.ker n, g * k ∈ A

theorem stable_G (n : ℕ) : V.Stable n V.G := ⟨fun _ h => h, fun _ h _ k => V.G.mul_mem h k.1⟩

theorem stable_cls (e : ℕ) (g : GalQ) : V.Stable (e + 1) (V.cls e g) :=
  ⟨fun _ h => h.1, fun _ h _ k => ⟨mul_mem h.1 k.1, by simpa using add_mem (V.mul_ker_sub h.1 k) h.2⟩⟩

theorem stable_iUnion {ι : Type} (e : ℕ) (g : ι → GalQ) : V.Stable (e + 1) (⋃ j, V.cls e (g j)) := by
  constructor <;> simp only [Set.mem_iUnion]
  · exact fun _ ⟨_, h⟩ => h.1
  · exact fun _ ⟨j, h⟩ _ k => ⟨j, (V.stable_cls e _).right _ h _ k⟩

namespace Stable
variable {V} {A : Set GalQ} (s : V.Stable n A)
include s

theorem mono {n' : ℕ} (le : n ≤ n') : V.Stable n' A := ⟨s.sub, fun g h k m => s.right g h k (V.ker_antitone le m)⟩

theorem mul_mem_iff (k : h ∈ V.ker n) : g * h ∈ A ↔ g ∈ A := (Galois.mul_mem_eq s.right g h k).to_iff

theorem left (hg : g ∈ A) (k : h ∈ V.ker n) : h * g ∈ A := by
  simpa [mul_assoc] using s.right g hg _ (V.conj_mem_ker (inv_mem (s.sub g hg)) k)

theorem left_iff (k : h ∈ V.ker n) : h * g ∈ A ↔ g ∈ A := ⟨fun m => by simpa using s.left m (inv_mem k), (s.left · k)⟩

theorem translate (ha : a ∈ V.G) (hb : b ∈ V.G) : V.Stable n {σ | a * σ * b ∈ A} :=
  ⟨fun _ m => (mul_mem_cancel_left ha).1 ((mul_mem_cancel_right hb).1 (s.sub _ m)), fun _ m _ k => by
    simpa [mul_assoc] using s.right _ m _ (V.conj_mem_ker (inv_mem hb) k)⟩

theorem isOpen : IsOpen A := isOpen_iff_forall_mem_open.2 fun g hg =>
  ⟨(g⁻¹ * ·) ⁻¹' V.ker n, fun _ k => by simpa using s.right g hg _ k,
    (V.isOpen_ker n).preimage (continuous_const.mul continuous_id), by simp⟩

theorem isFrob (hv : v.p ∉ V.S) (x : v.IsFrob σ) (y : v.IsFrob τ) : σ ∈ A ↔ τ ∈ A :=
  ((V.unram_ker n).congr (f := (· ∈ A)) (Galois.mul_mem_eq s.right) hv x y).to_iff

theorem frob_smul (hp : v.p.Prime) (hv : v.p ∉ V.S) (g : GalQ) : (g • v).frob ∈ A ↔ g * v.frob * g⁻¹ ∈ A :=
  s.isFrob (v := g • v) hv (AlgebraicPrime.isFrob_frob hp) ((AlgebraicPrime.isFrob_frob hp).conj g)

theorem place {W : HeightedPlaceSystem} {ω : W.Place} (hp : (W.char ω).Prime) (hS : W.char ω ∉ V.S) :
    (W.pri ω).frob ∈ A ↔ W.frob ω ∈ A :=
  s.isFrob (by rwa [place_p]) (AlgebraicPrime.isFrob_frob (by rwa [place_p])) (place_isFrob W hp)

theorem locConst {P : ℕ → Prop} (hP : ∀ p, P p → p.Prime ∧ p ∉ V.S) : AlgebraicPrime.LocConst fun v => P v.p ∧ v.frob ∈ A :=
  (V.unram_ker n).locConst_mem (V.isOpen_ker n) s.right hP

theorem locConst_window (x : ℝ) : AlgebraicPrime.LocConst fun v => v.p ∈ Galois.window V.S x ∧ v.frob ∈ A :=
  s.locConst (P := (· ∈ Galois.window V.S x)) fun _ h => ⟨(Galois.mem_window.1 h).1, (Galois.mem_window.1 h).2.1⟩

end Stable

theorem mem_cls (hg : g ∈ V.G) : σ ∈ V.cls e g ↔ g⁻¹ * σ ∈ V.ker (e + 1) := (V.inv_mul_mem_ker hg).symm

theorem self_mem_cls (hg : g ∈ V.G) : g ∈ V.cls e g := ⟨hg, by simp⟩

theorem cls_eq (m : σ ∈ V.cls e g) : V.cls e σ = V.cls e g := Set.ext fun _ =>
  and_congr_right fun _ => ⟨fun k => by simpa using add_mem k m.2, fun k => by simpa using sub_mem k m.2⟩

theorem haar_cls (hg : g ∈ V.G) : haar.real (V.cls e g) = ((V.ker (e + 1)).index : ℝ)⁻¹ := by
  rw [← haar_subgroup (V.isOpen_ker _), ← haar_translate g⁻¹ 1 (V.ker (e + 1))]
  congr 1; ext; simp [V.mem_cls hg]

theorem cls_translate (ha : a ∈ V.G) (hb : b ∈ V.G) (hg : g ∈ V.G) : a * σ * b ∈ V.cls e (a * g * b) ↔ σ ∈ V.cls e g := by
  rw [V.mem_cls hg, V.mem_cls (mul_mem (mul_mem ha hg) hb)]
  exact ⟨fun m => by simpa [mul_assoc] using V.conj_mem_ker hb m,
    fun m => by simpa [mul_assoc] using V.conj_mem_ker (inv_mem hb) m⟩

namespace IsFrame
variable {V} {g g' : Fin (Module.finrank R O) → GalQ} (f : V.IsFrame e g)
include f

theorem mono {e' : ℕ} (le : e ≤ e') : V.IsFrame e' g := ⟨f.mem, (mults_antitone le).trans f.span⟩

theorem exists_coeff (z : O) : ∃ c : _ → R, ∑ j, c j • V.ρ (g j) = (Adic.L R : R) ^ e • z :=
  (Submodule.mem_span_range_iff_exists_fun R).1 (f.span (smul_mem_mults z))

theorem translate (ha : a ∈ V.G) (hb : b ∈ V.G) : V.IsFrame e fun j => a * g j * b := by
  refine ⟨fun j => mul_mem (mul_mem ha (f.mem j)) hb, fun _ m => ?_⟩
  obtain ⟨z, rfl⟩ := (mem_mults R O).1 m
  obtain ⟨c, hc⟩ := f.exists_coeff (V.ρ a⁻¹ * z * V.ρ b⁻¹)
  refine (Submodule.mem_span_range_iff_exists_fun R).2 ⟨c, ?_⟩
  have e : V.ρ a * (V.ρ a⁻¹ * z * V.ρ b⁻¹) * V.ρ b = z := by
    rw [← mul_assoc, ← mul_assoc, V.mul_inv ha, mul_assoc, V.inv_mul hb]; simp
  simpa only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, e, V.map_mul₃ ha (f.mem _) hb]
    using congr(V.ρ a * $hc * V.ρ b)

theorem of_mem_cls (m : ∀ j, g' j ∈ V.cls e (g j)) : V.IsFrame e g' := by
  refine ⟨fun j => (m j).1, f.span.trans (Submodule.le_of_le_smul_of_le_jacobson_bot (I := .span {(Adic.L R : R)})
    (Submodule.fg_span (Set.finite_range _)) ?_ (Submodule.span_le.2 ?_))⟩
  · exact (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_jacobson_bot.2 fun y => add_comm (1 : R) _ ▸ Adic.isUnit_one_add y)
  · rintro _ ⟨j, rfl⟩
    obtain ⟨y, hy⟩ := (mem_mults R O).1 (m j).2
    have : V.ρ (g j) = V.ρ (g' j) - (Adic.L R : R) • (Adic.L R : R) ^ e • y := by rw [smul_smul, ← pow_succ', hy]; simp
    simp only [SetLike.mem_coe]
    rw [this]
    exact Submodule.sub_mem_sup (Submodule.subset_span ⟨j, rfl⟩)
      (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) (f.span (smul_mem_mults y)))

theorem expo : V.expo ≤ e ∧ V.IsFrame V.expo (Classical.epsilon (V.IsFrame V.expo)) :=
  ⟨Nat.sInf_le ⟨g, f⟩, Classical.epsilon_spec (Nat.sInf_mem (s := {e | ∃ g, V.IsFrame e g}) ⟨e, g, f⟩)⟩

variable [Module.Free R O] [Module.Finite R O]

theorem independent : LinearIndependent R fun j => V.ρ (g j) := by
  let b := Module.finBasis R O
  choose B hB using fun k => f.exists_coeff (b k)
  let A : Matrix _ _ R := .of fun j k => b.repr (V.ρ (g j)) k
  have BA : Matrix.of B * A = (Adic.L R : R) ^ e • 1 := by
    ext k l
    simpa [A, Matrix.mul_apply, Matrix.one_apply, Finsupp.single_apply] using congr(b.repr $(hB k) l)
  refine Fintype.linearIndependent_iff.2 fun c hc j => ?_
  have z : Matrix.vecMul c A = 0 := by
    ext l
    simpa [A, Matrix.vecMul, dotProduct] using congr(b.repr $hc l)
  have d : A.det * c j = 0 := by
    simpa [Matrix.mul_adjugate, Matrix.vecMul_smul] using congr(Matrix.vecMul $z A.adjugate j)
  have D : (Matrix.of B).det * A.det = (Adic.L R : R) ^ (e * Module.finrank R O) := by
    simpa [pow_mul] using congr(Matrix.det $BA)
  exact (Adic.isRegular_pow R (e * Module.finrank R O)).left (by simp only [← D, mul_assoc, d, mul_zero])

theorem disjoint : Pairwise fun j k => Disjoint (V.cls e (g j)) (V.cls e (g k)) := fun j k ne =>
  Set.disjoint_left.2 fun σ x y => by
    obtain ⟨z, hz⟩ := (mem_mults R O).1 (sub_mem y.2 x.2)
    obtain ⟨c, hc⟩ := f.exists_coeff z
    have := Fintype.linearIndependent_iffₛ.1 f.independent (fun l => Adic.L R * c l) (Pi.single j 1 - Pi.single k 1) (by
      simp only [mul_smul, ← Finset.smul_sum, hc]
      rw [smul_smul, ← pow_succ', hz]
      simp [sub_smul, Pi.single_apply]) j
    have : Adic.L R ^ 1 ∣ 1 := (Adic.dvd_natCast (R := R)).1 ⟨c j, by simpa [ne] using this.symm⟩
    exact (Adic.one_lt (R := R)).ne' (by simpa using this)

theorem haar_eq : haar.real (⋃ j, V.cls e (g j)) = Module.finrank R O / (V.ker (e + 1)).index := by
  rw [measureReal_iUnion_fintype f.disjoint fun j => (V.stable_cls e _).isOpen.measurableSet]
  simp [V.haar_cls (f.mem _), div_eq_mul_inv]

end IsFrame

variable {A : Set GalQ} {x : ℝ}

theorem unnormalised_nonneg (A : Set GalQ) (x : ℝ) (v : AlgebraicPrime) : 0 ≤ V.raw A x v := by unfold raw; positivity

theorem primeWeight_eq (w : v.p ∈ Galois.window V.S x) (m : v.frob ∈ A) : V.raw A x v = log v.p / v.p := if_pos ⟨w, m⟩

theorem raw_ne_zero_iff_mem_window : V.raw A x v ≠ 0 ↔ v.p ∈ Galois.window V.S x ∧ v.frob ∈ A := by
  refine ⟨fun h => by_contra fun n => h (if_neg n), fun h => ?_⟩
  have := (window_bounds h.1).1
  rw [V.primeWeight_eq h.1 h.2]
  exact (lt_of_lt_of_le (by positivity) (weight_bounds h.1).1).ne'

theorem le_primeWeight (h : V.raw A x v ≠ 0) : 1 / (4 * x) ≤ V.raw A x v := by
  obtain ⟨w, m⟩ := V.raw_ne_zero_iff_mem_window.1 h
  exact V.primeWeight_eq w m ▸ (weight_bounds w).1

theorem primeWeight_le (h : 1 ≤ x) (v : AlgebraicPrime) : V.raw A x v ≤ (1 + log x) / x := by
  have := log_nonneg h
  unfold raw
  split_ifs with m
  exacts [(weight_bounds m.1).2, by positivity]

def weight (A : Set GalQ) (x : ℝ) : Weight := .normalize (V.raw A x)

namespace Stable
variable {V} (s : V.Stable n A)
include s

theorem primeWeight_smul (g : GalQ) (v : AlgebraicPrime) : V.raw A x (g • v) = V.raw {σ | g * σ * g⁻¹ ∈ A} x v := by
  classical
  exact if_congr (and_congr_right fun w =>
    s.frob_smul (v := v) (Galois.mem_window.1 w).1 (Galois.mem_window.1 w).2.1 g) rfl rfl

theorem raw_smul_of_mem_ker (k : g ∈ V.ker n) (v : AlgebraicPrime) : V.raw A x (g • v) = V.raw A x v := by
  simp [s.primeWeight_smul, s.mul_mem_iff (inv_mem k), s.left_iff k]

theorem simple (x : ℝ) : AlgebraicPrime.Simple (V.raw A x) :=
  ⟨⟨⟨V.ker n, V.isOpen_ker n⟩, fun _ k => s.raw_smul_of_mem_ker k⟩, Galois.window V.S x, fun _ h => if_neg fun m => h m.1⟩

theorem integral_raw_eq_sum_frobShare (x : ℝ) : ∫ v, V.raw A x v = ∑ p ∈ Galois.window V.S x, log p / p * Galois.frobShare A p := by
  have meas (p) (h : p ∈ Galois.window V.S x) : MeasurableSet {v : AlgebraicPrime | v.p = p ∧ v.frob ∈ A} :=
    (s.locConst (P := (· = p)) fun _ e => e ▸ ⟨(Galois.mem_window.1 h).1, (Galois.mem_window.1 h).2.1⟩).measurableSet
  have e (v) : V.raw A x v =
      ∑ p ∈ Galois.window V.S x, {v : AlgebraicPrime | v.p = p ∧ v.frob ∈ A}.indicator (fun _ => log p / p) v := by
    by_cases m : v.frob ∈ A <;> simp [raw, Set.indicator, m]
  simp only [e]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun p h => by rw [integral_indicator_const _ (meas p h), mul_comm]; rfl
  · exact fun p h => (integrable_indicator_iff (meas p h)).2 <| integrableOn_const <|
      ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono fun _ m => m.1).trans (AlgebraicPrime.volume_over_le p))

theorem weight_d (pos : 0 < ∫ v, V.raw A x v) (v : AlgebraicPrime) : (V.weight A x).d v = V.raw A x v / ∫ u, V.raw A x u :=
  Weight.normalize_d (V.unnormalised_nonneg A x) (s.simple x) pos v

end Stable
end GalRep
end ShtukaTheory
