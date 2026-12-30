import Gln.GaussianModel.RankTwo.Multipliers.Nagata.Defs
import Gln.GaussianModel.RankTwo.Multipliers.Nagata.HammingIdeal

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Lin.Sub Nagata SubsystemClass

variable {K L : Ground} {O : Origin K} {z : Centre K L} {B : Ball} {n : ℕ}

def Nagata.colength (X : SubsystemClass (Fun L.k)) : ℝ := (X.whole.size - X.sub.size) / X.whole.rank

@[simp] theorem Nagata.colength_subsystemClassMk (C N A : (Fun L.k).Sub Unit) : colength (subsystemClassMk C N A) = (rk N - rk C) / exc N A := by simp [colength]

namespace Origin

theorem exists_copy (O : Origin K) (z : Centre K L) (B n) {R : Set Site} (r : R.Countable) : ∃ b : O.Copy z B n, b.sites.Countable ∧ Disjoint R b.sites := by
  obtain ⟨V, D, e⟩ := (O.prod B.members ^ n).exists_rep
  have o := Sys.over_sys.1 (e ▸ ((O.fixed_prod B.members).pow n).isOver)
  obtain ⟨H, h⟩ := exists_part (X := O.ham z B n) (N := Fun.map z.emb V) (A := Fun.map z.emb D) (by simpa using congr((Fun.map z.emb).sysMap $e))
  obtain ⟨G, g, l, d, s, -⟩ := K.S.rich.exists_compl_in (K.S.rich.swaps_iff_le_exchangeable.1 K.S.V.swaps o.2.1) o.1
  obtain ⟨T, t, oh, og, ov, od⟩ := Site.exists_large ((eventually_on H).and ((eventually_on G).and ((eventually_on V).and (eventually_on D))))
  obtain ⟨p, q⟩ := Site.exists_disjoint t r
  exact ⟨⟨_, _, _, _, _, On.image oh p, On.image og p, On.image ov p, On.image od p, by simpa, by simpa, K.S.V.const.perm_mem _ g, by simpa,
    by rw [disjoint_iff, ← Hom.map_inf, inf_comm, d]; simp, by rw [← Hom.map_sup]; gcongr; order⟩, t.image p, q⟩

namespace Copy
section
variable (b : O.Copy z B n) (N A : (Fun L.k).Sub Unit) (p : ℝ)

local notation "σ" => Fun.map z.emb

def relations : (Fun L.k).Sub Unit := minimiser L.S.V.const p (N ⊓ σ b.source) (A ⊔ σ b.kernel)

abbrev within (C : (Fun L.k).Sub Unit) : SubsystemClass (Fun L.k) := subsystemClassMk C (N ⊓ σ b.source) (A ⊔ σ b.kernel)

def sections : SubsystemClass (Fun L.k) := subsystemClassMk (b.vanishing N (b.relations N A p)) (N ⊓ σ b.trivial) (A ⊔ σ b.kernel)

theorem fixed : K.S.Fixed (sys b.source b.kernel) := b.sys_eq ▸ (O.fixed_prod _).pow n

theorem exc_trivial_kernel : exc b.trivial b.kernel = rk b.trivial := by simp [excess_eq_rank_sub_rank_inf₂, b.disjoint.eq_bot]

theorem exc_source_kernel : exc b.source b.kernel = rk b.trivial := by
  rw [← b.exc_trivial_kernel, exc, exc, (sup_le b.generate le_sup_right).antisymm (sup_le_sup_right b.le _)]

theorem rk_pos : 0 < rk b.trivial := b.exc_source_kernel ▸ (Sys.over_sys.1 b.fixed.isOver).2.2

theorem over_trivial : (subsystemClassMk b.trivial b.source b.kernel).Over K.S.V.const K.S.V.field := over_subsystemClassMk.2 ⟨b.const, b.le, Sys.over_sys.1 b.fixed.isOver⟩

theorem null : K.S.Fixed (sys b.trivial b.kernel) ∧ K.S.cls (sys b.trivial b.kernel) = 0 := by
  have x : K.S.Fixed (sys b.trivial b.kernel) :=
    Surf.fixed_sys.2 ⟨b.const, (Sys.over_sys.1 b.fixed.isOver).2.1, b.exc_trivial_kernel ▸ b.rk_pos, b.disjoint.eq_bot ▸ Class.bot _⟩
  exact ⟨x, norm_le_zero_iff.1 ((Surf.nef_cls _).norm_le.trans (by simp [x.cls_fst_sys, b.disjoint.eq_bot]))⟩

variable {N A p} (x : (sys N A).Over L.S.V.const L.S.V.field) (off : On b.sitesᶜ N ∧ On b.sitesᶜ A)
include off

theorem within_eq {C} (c : On b.sites C) : b.within N A (N ⊓ C) = subsystemClassMk C (σ b.source) (σ b.kernel) * full (sys N A) := by
  rw [full_sys, subsystemClassMk_mul c (by simpa using b.on_source) (by simpa using b.on_kernel) off.1 off.1 off.2, within, inf_comm N, inf_comm N, sup_comm]

theorem within_inf_hamming : b.within N A (N ⊓ b.ham) = O.ham z B n * full (sys N A) := b.subsystem_eq ▸ b.within_eq off b.on_hamming

theorem within_trivial : b.within N A (N ⊓ σ b.trivial) = z.subsystemClassMap (subsystemClassMk b.trivial b.source b.kernel) * full (sys N A) := by
  rw [b.within_eq off (by simpa using b.on_trivial), SitedFieldEmbedding.subsystemMap_subsys]

theorem whole_sections : (b.sections N A p).whole = sys N A * (σ).sysMap (sys b.trivial b.kernel) := by
  simpa [sections, mul_comm] using congr(($(b.within_trivial off)).sub)

include x

theorem over_within_inf_hamming : (b.within N A (N ⊓ b.ham)).Over L.S.V.const L.S.V.field := b.within_inf_hamming off ▸ (O.fixed_hamming z B n).isOver.mul (over_full.2 x)

theorem over_within {C} (c : L.S.V.const C) (l : C ≤ N ⊓ σ b.source) : (b.within N A C).Over L.S.V.const L.S.V.field :=
  over_subsystemClassMk.2 ⟨c, l, (over_subsystemClassMk.1 (b.over_within_inf_hamming x off)).2.2⟩

variable (p0 : 0 ≤ p)
include p0

theorem isMinimiser : IsMinimiser L.S.V.const p (N ⊓ σ b.source) (A ⊔ σ b.kernel) (b.relations N A p) := Maass.isMinimiser (over_subsystemClassMk.1 (b.over_within_inf_hamming x off)).2.2.1 p0 _

theorem over_relations : (b.within N A (b.relations N A p)).Over L.S.V.const L.S.V.field := b.over_within x off (b.isMinimiser x off p0).mem (b.isMinimiser x off p0).le

theorem over_sections : (b.sections N A p).Over L.S.V.const L.S.V.field := by
  have o := x.mul (fixed_map z.toHom b.null.1).isOver
  rw [← b.whole_sections (p := p) off, sections, whole_subsystemClassMk, Sys.over_sys] at o
  exact over_subsystemClassMk.2 ⟨Class.inf _ o.1 (Class.sup _ (over_subsystemClassMk.1 (b.over_within_inf_hamming x off)).1 (b.isMinimiser x off p0).mem), inf_le_left, o⟩

theorem share_relations : p * (b.within N A (b.relations N A p)).share ≤ (sys N A * (O.ham z B n).whole).hull L.S.V.const p := by
  have e := congr(($(b.within_inf_hamming off)).whole)
  rw [whole_mul, whole_full, mul_comm] at e
  rw [← e, share_subsys, whole_subsystemClassMk, Sys.hull_sys, mul_div]
  exact div_le_div_of_nonneg_right (b.isMinimiser x off p0).mul_share_le (exc_nonneg ..)

theorem colength_sections : colength (b.sections N A p) ≤
    (sys N A * (O.ham z B n).whole).hull L.S.V.const p - (O.ham z B n).share * (sys N A * (O.ham z B n).sub).hull L.S.V.const p := by
  have e := b.within_inf_hamming off
  have m := b.isMinimiser x off p0
  obtain ⟨-, l, -, -, r⟩ := over_subsystemClassMk.1 (b.over_within_inf_hamming x off)
  have w := congr(($e).whole)
  have s := congr(($e).sub)
  have h := congr(($e).share)
  rw [whole_mul, whole_full, mul_comm] at w
  rw [SubsystemClass.sub_mul, sub_full, mul_comm] at s
  rw [share_mul, show (full (sys N A)).share = 1 by rw [share, sub_full, whole_full, div_self x.pos.ne'], mul_one] at h
  have t : (b.sections N A p).whole.rank = (b.within N A (N ⊓ σ b.trivial)).whole.rank := by
    rw [b.whole_sections off, b.within_trivial off]; simp [b.exc_trivial_kernel, b.exc_source_kernel, mul_comm]
  rw [← w, ← s, ← h, colength, t]
  simp only [sections, whole_subsystemClassMk, sub_subsystemClassMk, share_subsys, Sys.hull_sys, Sys.rank_sys, Sys.size_sys, vanishing, ← excess_eq_rank_sub_rank_inf₂]
  rw [div_mul_eq_mul_div, ← sub_div]
  refine div_le_div_of_nonneg_right ?_ r.le
  have : exc (N ⊓ σ b.trivial) (N ⊓ b.ham ⊔ b.relations N A p) ≤ _ := excess_mono₃ (inf_le_inf_left N (by simpa using b.le : σ b.trivial ≤ σ b.source)) (sup_comm ..).le
  rw [Hulls.exc_sup_eq_sub_of_le l] at this
  rw [mul_div_left_comm]
  grw [div_self_le_one]
  exacts [by linarith [m.eq, rawHull_le (N := N ⊓ b.ham) (A := A ⊔ σ b.kernel) p0 m.mem], unnormalisedHull_nonneg p0]

end

variable {u v : ℕ → ℕ} (b : ∀ n, O.Copy z B (v n)) {N A : ℕ → (Fun L.k).Sub Unit} {p κ : ℕ → ℝ} (h : O.Small B) (top : Tendsto v 𝒩 atTop)
  (x : (fam L u).Over fun n => sys (N n) (A n)) (off : ∀ n, On (b n).sitesᶜ (N n) ∧ On (b n).sitesᶜ (A n)) (p0 : ∀ n, 0 ≤ p n)
include h top x off p0

theorem error_sections : O.error z B v (fun n => (b n).sections (N n) (A n) (p n)) ≤ O.error z B v fun n => (b n).within (N n) (A n) ((b n).relations (N n) (A n) (p n)) := by
  have y : L.OverSub _ := x.mono fun n x => (b n).over_sections x (off n) (p0 n)
  have i : L.OverSub _ := x.mono fun n x => (b n).over_within_inf_hamming x (off n)
  have j : L.OverSub _ := x.mono fun n x => (b n).over_relations x (off n) (p0 n)
  have g (n) := z.change.overSub (b n).over_trivial
  refine (O.error_between z B v y (x.mono fun n x => (show ((b n).within ..).Over _ _ from (b n).within_trivial (off n) ▸ (g n).mul (over_full.2 x))) ?_).trans_le
    (le_trans ?_ ((O.error_sup_le z B v i j).trans ?_))
  · simp only [(b _).within_trivial (off _), O.error_mul_full z B v (.of_forall g) x]
    refine tendsto_nhds_unique (h.tendsto_share z top (.of_forall fun n => (b n).over_trivial) ?_) (by simp [exc_trivial_kernel, exc_source_kernel, (rk_pos _).ne'])
    simpa only [whole_subsystemClassMk, sys_eq] using rational_pow top (O.fixed_prod B.members)
  · refine O.error_mono z B v ?_ ?_ (.of_forall fun _ => subsystemClassMk_le inf_le_right) <;> filter_upwards [x, y, i, j] with n x y i j <;>
      simp only [sections, over_subsystemClassMk] at y i j
    · exact (b n).over_within x (off n) y.1 (y.2.1.trans (inf_le_inf_left _ (by simpa using (b n).le)))
    · exact (b n).over_within x (off n) (Class.sup _ i.1 j.1) (sup_le i.2.1 j.2.1)
  · simp only [(b _).within_inf_hamming (off _), O.error_mul_full z B v (.of_forall fun _ => (O.fixed_hamming ..).isOver) x]
    simpa using (h.error_hamming z top le_rfl one_pos).le

theorem eventually_colength {c D Λ : ℝ} (k : ∀ n, 0 < κ n) (l : 0 ≤ Λ)
    (hi : ∀ᶠ n in 𝒩, Λ * κ n ≤ p n ∧ (sys (N n) (A n) * (O.ham z B (v n)).whole).hull L.S.V.const (p n) ≤ D * κ n)
    (lo : D - c < (fam L u).hullIn ((fun n => sys (N n) (A n)) * fun n => (O.ham z B (v n)).sub) κ Λ) :
    ∀ᶠ n in 𝒩, colength ((b n).sections (N n) (A n) (p n)) ≤ c * κ n := by
  have t := ((h.proper.tendsto_share z).comp top).mul (Varieties.tendsto_hullIn (x.mul (h.proper.over_sub z top)) k l)
  rw [one_mul] at t
  filter_upwards [x, hi, t.eventually_const_lt lo] with n x hi lo
  rw [mul_div, lt_div_iff₀ (k n)] at lo
  grw [(b n).colength_sections x (off n) (p0 n), hi.2, ← Sys.hull_mono (mul_nonneg l (k n).le) hi.1]
  exacts [by linarith!, share_nonneg _]

end Copy
end Origin
end RankTwoForms
