import Gln.GaussianModel.Foundations.Nullstellensatz.DeFinetti.ConditionalStates

noncomputable section
namespace Maass.Remote.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Nullstellensatz.DeFinettiTheory Equiv GaussianFoundations.Flag Finset

variable {K L : Lin} [Tensor K] [Tensor L] {e : SitedFieldEmbedding K L} {P : Spins} {b c : ℝ} {v : ℕ} {σ : Finset ℕ → RankOneConstantFlag L} {A B : Finset ℕ} {y z w : RankOneConstantFlag L}

theorem le_smul_trans (b0 : 0 ≤ b) (c0 : 0 ≤ c) (l : y ≤ b • z) (k : z ≤ c • w) : y ≤ (b * c) • w :=
  Flag.smul_smul w b0 c0 ▸ l.trans (smul_mono b k)

theorem le_smul_self (h : IsWeight y) (l : 1 ≤ c) : y ≤ c • y := by
  refine fun t => (?_ : _ ≤ _).trans (Flag.smul_apply _ (by positivity) t).ge
  obtain t0 | t0 := le_total t 0
  exacts [le_top.trans (h.eq_top (div_nonpos_of_nonpos_of_nonneg t0 (by positivity))).ge, Flag.antitone _ (div_le_self t0 l)]

structure Within (c : ℝ) (y z : RankOneConstantFlag L) : Prop where
  pos : 0 < c
  le : y ≤ c • z
  ge : z ≤ c • y

namespace Within

theorem trans (h : Within b y z) (k : Within c z w) : Within (b * c) y w :=
  ⟨mul_pos h.pos k.pos, le_smul_trans h.pos.le k.pos.le h.le k.le, mul_comm c b ▸ le_smul_trans k.pos.le h.pos.le k.ge h.ge⟩

theorem inv (h : Within c y z) : c⁻¹ • z ≤ y := (smul_le_iff (inv_pos.2 h.pos)).2 (by simpa using h.ge)

theorem pow {f : ℕ → RankOneConstantFlag L} (h : ∀ j, Within c (f (j + 1)) (f j)) : ∀ j, Within (c ^ j) (f j) (f 0)
  | 0 => by constructor <;> simp
  | j + 1 => pow_succ' c j ▸ (h j).trans (pow h j)

end Within

variable (e P b c σ) in
structure System : Prop where
  one_le : 1 ≤ b ∧ 1 ≤ c
  state (A : Finset ℕ) : IsState (P.sites A) (σ A)
  mem (A : Finset ℕ) : ∃ y, img e.toEmb y = σ A
  symm (π : Perm ℕ) (A : Finset ℕ) : σ (image π A) = img (perm (P.move π)) (σ A)
  step {v : ℕ} {A : Finset ℕ} : v ∉ A → σ (insert v A) ≤ b • σ A ∧ Within c (σ (insert v A)) (σ A)

variable (P σ) in
def next (A : Finset ℕ) : RankOneConstantFlag L := shadow (P.sites A) (σ (insert (Nullstellensatz.DeFinettiTheory.fresh A) A))

namespace System
variable (h : System e P b c σ)
include h

theorem step' (v A) : σ (insert v A) ≤ b • σ A ∧ Within c (σ (insert v A)) (σ A) := by
  by_cases m : v ∈ A
  · have l := le_smul_self (h.state A).bounded h.one_le.2
    rw [insert_eq_of_mem m]; exact ⟨le_smul_self (h.state A).bounded h.one_le.1, one_pos.trans_le h.one_le.2, l, l⟩
  exact h.step m

theorem within (A j) : Within (c ^ j) (σ (range j ∪ A)) (σ A) := by
  simpa using Within.pow (f := fun j => σ (range j ∪ A)) (fun j => by simpa only [range_add_one, insert_union] using (h.step' ..).2) j

theorem le_pow (A j) : σ (range j ∪ A) ≤ b ^ j • σ A := by
  have := h.one_le.1
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', range_add_one, insert_union]; exact le_smul_trans (by positivity) (by positivity) (h.step' ..).1 ih

theorem pos (A) : Pos (σ A) := by
  induction A using Finset.induction with
  | empty =>
    have s := h.state ∅
    obtain ⟨x, q⟩ := eq_const (y := σ ∅) fun t => or_iff_not_imp_right.2 fun n =>
      eq_of_le_of_rk_le le_top (Eq.ge (by simpa [n] using (On.indep (s.on t) (s.on t) (by simp)).rk_inf))
    obtain rfl : x = 1 := by simpa [q] using s.mean
    exact ⟨1, one_pos, 1, lawSupportedIn_Icc_iff.2 (by simp only [q, const_apply]; grind)⟩
  | insert v A n ih =>
    obtain ⟨a, a0, _, s⟩ := ih; have w := (h.step n).2
    exact ⟨_, mul_pos (inv_pos.2 w.pos) a0, _, lawSupportedIn_of_le_of_le (lawSupportedIn_const_smul s (inv_pos.2 w.pos).le) (lawSupportedIn_const_smul s w.pos.le) w.inv w.le⟩

theorem entropy_eq (A) : entropy (σ A) = entropy (σ (range #A)) := by
  obtain ⟨g, q⟩ := exists_image_range (A := A) rfl
  conv_lhs => rw [← q, h.symm, entropy, (Map.isEmb_ofEmb _).law]
  rfl

variable [Complete L]

theorem next_state (A : Finset ℕ) : IsState (P.sites A) (next P σ A) := isState_shadow (h.state _) Set.inter_subset_left

theorem shadow_image {π : Perm ℕ} (n : v ∉ A.image π) : shadow (P.sites (A.image π)) (σ (insert v (A.image π))) = img (perm (P.move π)) (next P σ A) := by
  let u := Nullstellensatz.DeFinettiTheory.fresh A
  let k := swap (π u) v * π
  have q i (m : i ∈ A) : k i = π i := swap_apply_of_ne_of_ne (π.injective.ne (ne_of_mem_of_not_mem m (by simp [u])))
    (ne_of_mem_of_not_mem (mem_image_of_mem _ m) n)
  obtain ⟨_, s⟩ := (h.state (insert u A)).bounded
  rw [← image_congr q, ← show k u = v by simp [k], ← image_insert, h.symm, coe_image, ← P.image_move, shadow_perm s]
  exact GaussianFoundations.Flag.ext fun t => P.on_congr ((h.next_state A).on t) q

theorem shadow_eq (n : v ∉ A) : shadow (P.sites A) (σ (insert v A)) = next P σ A := by
  simpa [GaussianFoundations.Flag.ext_iff] using h.shadow_image (π := 1) (v := v) (A := A) (by simpa)

theorem shadow_le {x : ℝ} (x0 : 0 ≤ x) (l : σ A ≤ x • σ B) (T) : shadow T (σ A) ≤ x • shadow T (σ B) :=
  let ⟨_, s⟩ := (h.state A).bounded; let ⟨_, t⟩ := (h.state B).bounded; shadow_smul t x0 T ▸ shadow_mono s (lawSupportedIn_const_smul t x0) l T

theorem shadow_within (w : Within c (σ A) (σ B)) (T) : Within c (shadow T (σ A)) (shadow T (σ B)) :=
  ⟨w.pos, h.shadow_le w.pos.le w.le T, h.shadow_le w.pos.le w.ge T⟩

theorem cross_next (n : v ∉ A) : cross (σ (insert v A)) (next P σ A) = -entropy (next P σ A) := by
  obtain ⟨a, a0, _, k⟩ := h.pos (insert v A)
  have p : Pos (next P σ A) := ⟨a, a0, _, h.shadow_eq n ▸ lawSupportedIn_shadow k _⟩
  obtain ⟨φ, s, q, -⟩ := p.logFlag_spec.2
  rw [← DeFinettiTheory.cross_self, p.cross_eq, p.cross_eq, q, ← h.shadow_eq n, pair_shadow_comp k]

variable [Complete K]

protected theorem next : System e P b c (next P σ) := by
  refine ⟨h.one_le, h.next_state, fun A => ?_, fun π A => h.shadow_image (fresh_notMem _), fun {v A} n => ?_⟩
  · obtain ⟨y, q⟩ := h.mem (insert (Nullstellensatz.DeFinettiTheory.fresh A) A)
    obtain ⟨_, s⟩ := q ▸ (h.state _).bounded
    rw [LawSupportedIn, (Map.isEmb_ofEmb _).law] at s
    exact ⟨_, (shadow_img s e _).symm.trans (congrArg _ q)⟩
  obtain ⟨u, m⟩ := Infinite.exists_notMem_finset (insert v A)
  obtain ⟨o, ⟨_, s⟩, -⟩ := h.state (insert u A)
  rw [← h.shadow_eq m, ← h.shadow_eq (v := u) (A := A) (by grind), insert_comm,
    shadow_congr s o (T' := P.sites ↑(insert v A)) (by simp only [← P.sites_inter]; congr 1; grind)]
  exact ⟨h.shadow_le (zero_le_one.trans h.one_le.1) (h.step' ..).1 _, h.shadow_within (h.step' ..).2 _⟩

theorem iterate (n) : System e P b c ((next P)^[n] σ) := Function.Iterate.rec _ h (fun _ k => k.next) n

theorem within_iterate (A n j) : Within (c ^ j) ((next P)^[n - j] σ A) ((next P)^[n] σ A) := by
  refine Within.pow (f := fun j => (next P)^[n - j] σ A) (fun j => ?_) j
  rw [← Nat.sub_sub]
  obtain _ | i := n - j
  · have l := le_smul_self (h.state A).bounded h.one_le.2
    exact ⟨one_pos.trans_le h.one_le.2, l, l⟩
  have w := (h.iterate i).shadow_within ((h.iterate i).step (fresh_notMem A)).2 (P.sites A)
  rw [shadow_eq_self ((h.iterate i).state A).on] at w
  rw [Function.iterate_succ_apply']; exact ⟨w.pos, w.ge, w.le⟩

theorem meanOn_le {Z : L.Sub Unit} (d : Disjoint B A) (o : On (P.sites B)ᶜ Z) : (σ (B ∪ A)).meanOn Z ≤ ((next P)^[#B] σ A).meanOn Z := by
  induction B using Finset.induction generalizing σ with
  | empty => simp
  | insert v B n ih =>
    rw [disjoint_insert_left] at d
    rw [insert_union, card_insert_of_notMem n]
    refine le_trans ?_ (ih h.next d.2 (P.off_mono o))
    obtain ⟨o', ⟨_, s⟩, -⟩ := h.state (insert v (B ∪ A))
    rw [← h.shadow_eq (v := v) (by simp [n, d.1])]
    exact meanOn_le_shadow s o' o (by rw [← Set.sdiff_eq_compl_inter, ← P.sites_diff]; exact P.sites_mono (by grind))

end System
end Maass.Remote.DeFinettiTheory
